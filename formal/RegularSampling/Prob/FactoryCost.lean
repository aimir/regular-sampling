/-
  Cost of Huber's factory (`huber_cost`): a polynomial bound in `C/ε`, the bit sizes, and the base coin's cost.
  * `geometric_cost`: a geometric draw with `a ≥ 1/2` costs `O((bitSize a)^{e+1})`.
  * `huberWalk_cost`: the walk has upward drift `(1 − D p)/(D − 1)`, and an exponential potential `c' ρ^j` bounds
    its cost by `O(D (⌈k⌉ + 1) / δ²)` steps, where `1 − D p ≥ δ`.
  * `huberWalk_exit`: by memorylessness, the exit point is at most `max(i, ⌈k⌉)` plus a geometric overshoot.
  * Across phases, the cost grows by a factor `2` per phase while a phase continues with probability `≤ 10/33`.
-/
import RegularSampling.Prob.Factory
import RegularSampling.Prob.RatSize

open scoped ENNReal
namespace RegularSampling
namespace Rand

/-! ### Cost of a geometric draw -/

/-- `S_e = Σ_t 2^{-t} (t+1)^e`, a finite constant. -/
noncomputable def halfSum (e : ℕ) : ℝ≥0∞ := ∑' t : ℕ, (2⁻¹ : ℝ≥0∞) ^ t * (((t + 1 : ℕ) : ℝ≥0∞) ^ e)

theorem halfSum_ne_top (e : ℕ) : halfSum e ≠ ⊤ := tsum_half_pow_ne_top e

theorem geomBody_cost (e : ℕ) (a : ℚ) (g : ℕ) :
    (geomBody a g).cost e = ((Nat.log2 g + 1) ^ e : ℕ) + (bernoulli a).cost e := by
  unfold geomBody
  rw [cost_bind_work, cost_bind]
  simp only [cost_pure, mul_zero, tsum_zero, add_zero, one_mul]

/-- **Cost of `geometric`** for `a ≥ 1/2`: each round continues with probability `≤ 1/2`, and the counter's size
grows only logarithmically. -/
theorem geometric_cost (e : ℕ) (a : ℚ) (h0 : 1 / 2 ≤ a) (h1 : a ≤ 1) :
    (geometric a).cost e ≤ 2 * (4 * ((bitSize a + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) + halfSum e := by
  set cb : ℝ≥0∞ := (4 * ((bitSize a + 1) ^ (e + 1) : ℕ) : ℝ≥0∞)
  set f : ℕ → ℝ≥0∞ := fun x => ((Nat.log2 x + 1) ^ e : ℕ)
  set Φ : ℕ → ℝ≥0∞ := fun g => 2 * cb + ∑' t : ℕ, (2⁻¹ : ℝ≥0∞) ^ t * f (g + t)
  have ha0 : (0 : ℚ) ≤ a := by linarith
  have hq : ENNReal.ofReal (1 - (a : ℝ)) ≤ 2⁻¹ := by
    have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
    rw [h2]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ((1 / 2 : ℚ) : ℝ) ≤ (a : ℝ) := Rat.cast_le.2 h0
    norm_num at this ⊢; linarith
  have hsuper : ∀ g, costOp (fun s x => (geomBody a s).dist x) (fun s => (geomBody a s).cost e) Φ g ≤ Φ g := by
    intro g
    unfold costOp
    have hD : ∑' x, (geomBody a g).dist x * Sum.elim Φ (fun _ => 0) x = ENNReal.ofReal (1 - a) * Φ (g + 1) := by
      rw [tsum_sum_type]
      have h1' : ∀ m, (geomBody a g).dist (.inl m) * Φ m = if m = g + 1 then ENNReal.ofReal (1 - a) * Φ (g + 1) else 0 := by
        intro m
        have := geomD_eq a ha0 h1 g (.inl m)
        simp only [geomD, Sum.elim_inl] at this
        rw [this]; by_cases h : m = g + 1 <;> simp [h]
      simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, tsum_zero, add_zero]
      simp_rw [h1']
      simp
    rw [hD]; beta_reduce; rw [geomBody_cost]
    have hcb : (bernoulli a).cost e ≤ cb := bernoulli_cost e a
    calc (((Nat.log2 g + 1) ^ e : ℕ) : ℝ≥0∞) + (bernoulli a).cost e + ENNReal.ofReal (1 - a) * Φ (g + 1)
        ≤ f g + cb + 2⁻¹ * Φ (g + 1) := by gcongr
      _ = Φ g := by
        simp only [Φ]
        rw [tsum_eq_zero_add' (f := fun t => (2⁻¹ : ℝ≥0∞) ^ t * f (g + t)) CompleteLattice.summable]
        simp only [pow_zero, one_mul, add_zero, pow_succ]
        rw [mul_add, ← ENNReal.tsum_mul_left]
        have : ∀ t, 2⁻¹ * ((2⁻¹ : ℝ≥0∞) ^ t * f (g + 1 + t)) = (2⁻¹ : ℝ≥0∞) ^ t * 2⁻¹ * f (g + (t + 1)) := by
          intro t; rw [show g + 1 + t = g + (t + 1) by omega]; ring
        simp_rw [this]
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
        ring
  have h := iterCost_le_of_super _ _ Φ hsuper 1
  rw [geometric, cost_iter]
  refine h.trans ?_
  simp only [Φ, halfSum]
  gcongr with t
  simp only [f]
  rw [add_comm 1 t]
  have : Nat.log2 (t + 1) + 1 ≤ t + 1 := by
    have := (Nat.log2_lt (by omega : t + 1 ≠ 0)).2 (Nat.lt_two_pow_self (n := t + 1))
    omega
  exact_mod_cast Nat.pow_le_pow_left this e

/-! ### Cost of Huber's walk -/

theorem walkBody_cost_eq (e : ℕ) (base : Rand Bool) (hmass : base.mass = 1) (C k : ℚ) (sz i : ℕ) :
    (walkBody base C k sz i).cost e =
      ((sz + Nat.log2 i + 1) ^ e : ℕ) + (inflate (sz + Nat.log2 (max i ⌈k⌉₊)) base).cost e +
        (inflate (sz + Nat.log2 (max i ⌈k⌉₊)) (geometric ((C - 1) / C))).cost e := by
  unfold walkBody
  rw [cost_bind_work, cost_bind]
  simp only [cost_bind, cost_pure, mul_zero, tsum_zero, add_zero, one_mul]
  rw [ENNReal.tsum_mul_right, show ∑' B, (inflate (sz + Nat.log2 (max i ⌈k⌉₊)) base).dist B = 1 from
    (mass_inflate _ base).trans hmass, one_mul]
  simp only [add_assoc]

/-- The cost of a walk step: its own work, and the base coin and geometric draw inflated by the walk's size. -/
theorem walkBody_cost (e : ℕ) (base : Rand Bool) (hmass : base.mass = 1) (C k : ℚ) (sz i : ℕ) :
    (walkBody base C k sz i).cost e ≤
      ((sz + Nat.log2 i + 1) ^ e : ℕ) + 2 * (((sz + Nat.log2 (max i ⌈k⌉₊) + 1) ^ e : ℕ) : ℝ≥0∞) *
        (base.cost e + (geometric ((C - 1) / C)).cost e) := by
  rw [walkBody_cost_eq e base hmass, add_assoc, mul_add]
  gcongr
  · exact cost_inflate_le e _ base
  · exact cost_inflate_le e _ _

/-- The probability generating function of `Geo(a)`: `E[r^G] = a r / (1 − (1 − a) r)`. -/
theorem geometric_pgf (a : ℚ) (h0 : 0 < a) (h1 : a ≤ 1) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∑' G, (geometric a).dist G * ENNReal.ofReal r ^ G = ENNReal.ofReal (a * r / (1 - (1 - a) * r)) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast h0
  have ha1 : (a : ℝ) ≤ 1 := by exact_mod_cast h1
  have hq0 : 0 ≤ (1 - (a : ℝ)) * r := mul_nonneg (by linarith) hr0
  have hq1 : (1 - (a : ℝ)) * r < 1 := by nlinarith
  rw [tsum_eq_zero_add' CompleteLattice.summable, (geometric_mass a h0 h1).1, zero_mul, zero_add]
  have : ∀ g : ℕ, (geometric a).dist (g + 1) * ENNReal.ofReal r ^ (g + 1) =
      ENNReal.ofReal (a * r) * ENNReal.ofReal ((1 - (a : ℝ)) * r) ^ g := by
    intro g
    rw [geometric_dist a h0 h1 (g + 1) (by omega), Nat.add_sub_cancel, ← ENNReal.ofReal_pow hr0,
      ← ENNReal.ofReal_pow hq0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [mul_pow]; ring
  simp_rw [this]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hq0,
    ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]

/-- The real inequality behind the walk's exponential potential `c' ρ^j`: with drift `1 − D P ≥ δ`, the potential
drops by at least `1` per step from every `1 ≤ j ≤ m`. -/
theorem walk_potential_ineq (D P δ : ℝ) (m j : ℕ) (hD : 2 ≤ D) (hP : 0 ≤ P) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hDP : D * P ≤ 1 - δ) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    1 + 8 * D * (m + 1) / δ ^ 2 * (1 - δ / (2 * (m + 1))) ^ (j - 1) *
        (P + (1 - P) * ((D - 1) / D * (1 - δ / (2 * (m + 1))) /
          (1 - (1 - (D - 1) / D) * (1 - δ / (2 * (m + 1)))))) ≤
      8 * D * (m + 1) / δ ^ 2 * (1 - δ / (2 * (m + 1))) ^ j := by
  set η := δ / (2 * (m + 1)) with hη
  set ρ := 1 - η with hρ
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hη0 : 0 < η := by positivity
  have hηδ : η ≤ δ / 2 := by
    rw [hη, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ m + 1 := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
                                 linarith
    nlinarith
  have hηm : (m : ℝ) * η ≤ 1 / 2 := by
    rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ1 : ρ ≤ 1 := by linarith
  have hDρ : 0 < D - ρ := by linarith
  -- the generating-function term, simplified
  have hpgf : (D - 1) / D * ρ / (1 - (1 - (D - 1) / D) * ρ) = (D - 1) * ρ / (D - ρ) := by
    have hD0 : D ≠ 0 := by linarith
    have : 1 - (1 - (D - 1) / D) * ρ = (D - ρ) / D := by field_simp; ring
    rw [this]; field_simp
  rw [hpgf]
  set φ := P + (1 - P) * ((D - 1) * ρ / (D - ρ)) with hφ
  -- the one-step drop of `ρ^j`
  have hdrop : ρ - φ = η * (1 - D * P - η) / (D - ρ) := by
    rw [eq_div_iff hDρ.ne', hφ, sub_mul, add_mul]
    have key : (1 - P) * ((D - 1) * ρ / (D - ρ)) * (D - ρ) = (1 - P) * (D - 1) * ρ := by
      field_simp
    rw [key, hρ]; ring
  have hdrop' : η * δ / (2 * D) ≤ ρ - φ := by
    rw [hdrop, div_le_div_iff₀ (by positivity) hDρ]
    have h1 : δ / 2 ≤ 1 - D * P - η := by linarith
    have h2 : D - ρ ≤ D := by linarith
    have h3 : 0 ≤ η * δ := by positivity
    calc η * δ * (D - ρ) ≤ η * δ * D := by gcongr
      _ = η * (δ / 2) * (2 * D) := by ring
      _ ≤ η * (1 - D * P - η) * (2 * D) := by gcongr
  have hpow : 1 / 2 ≤ ρ ^ (j - 1) := by
    have h1 : ρ ^ m ≤ ρ ^ (j - 1) := pow_le_pow_of_le_one hρ0 hρ1 (by omega)
    have h2 : 1 + (m : ℝ) * (-η) ≤ (1 + -η) ^ m := one_add_mul_le_pow (by linarith) m
    have : (1 + -η) = ρ := by rw [hρ]; ring
    rw [this] at h2
    linarith
  have hj : ρ ^ j = ρ ^ (j - 1) * ρ := by rw [← pow_succ]; congr 1; omega
  rw [hj]
  have hc : 8 * D * (m + 1) / δ ^ 2 * (1 / 2) * (η * δ / (2 * D)) = 1 := by
    rw [hη]; field_simp; ring
  have hc0 : 0 ≤ 8 * D * (m + 1) / δ ^ 2 := by positivity
  nlinarith [mul_le_mul hpow hdrop' (by positivity) (by positivity), mul_nonneg hc0 (pow_nonneg hρ0 (j - 1))]

/-- **Cost of Huber's walk.** With drift `1 − D p ≥ δ` (and `D ≥ 2`), the walk from `i ≥ 1` costs at most its first
step plus `cw · 8 D (m + 1) / δ²`, where `m = ⌈k⌉` and `cw` bounds the cost of a step from any `j ≤ m`. -/
theorem huberWalk_cost (e : ℕ) (base : Rand Bool) (hmass : base.mass = 1) (D k : ℚ) (hD : 2 ≤ D) (sz : ℕ)
    (P δ : ℝ) (hp : base.dist true = ENNReal.ofReal P) (hP0 : 0 ≤ P) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hDP : (D : ℝ) * P ≤ 1 - δ) (i : ℕ) (hi : 1 ≤ i) :
    (huberWalk base D k sz i).cost e ≤ (walkBody base D k sz i).cost e +
      ((((sz + Nat.log2 ⌈k⌉₊ + 1) ^ e : ℕ) : ℝ≥0∞) + 2 * (((sz + Nat.log2 ⌈k⌉₊ + 1) ^ e : ℕ) : ℝ≥0∞) *
        (base.cost e + (geometric ((D - 1) / D)).cost e)) * ENNReal.ofReal (8 * D * (⌈k⌉₊ + 1) / δ ^ 2) := by
  classical
  set m := ⌈k⌉₊ with hm
  set cw : ℝ≥0∞ := (((sz + Nat.log2 m + 1) ^ e : ℕ) : ℝ≥0∞) + 2 * (((sz + Nat.log2 m + 1) ^ e : ℕ) : ℝ≥0∞) *
    (base.cost e + (geometric ((D - 1) / D)).cost e)
  set c' : ℝ := 8 * D * (m + 1) / δ ^ 2 with hc'
  set ρ : ℝ := 1 - δ / (2 * (m + 1)) with hρ
  set Kw : ℕ → ℝ≥0∞ := fun j => (walkBody base D k sz j).cost e
  set Φ : ℕ → ℝ≥0∞ := fun j => if j = 0 then ⊤ else Kw j + cw * ENNReal.ofReal (c' * ρ ^ j)
  have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hρ0 : 0 ≤ ρ := by
    rw [hρ, sub_nonneg, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hρ1 : ρ ≤ 1 := by rw [hρ]; have : 0 ≤ δ / (2 * (m + 1)) := by positivity
                         linarith
  have hc'0 : 0 ≤ c' := by positivity
  have hP1 : P ≤ 1 := by nlinarith
  have hpf : base.dist false = ENNReal.ofReal (1 - P) := by
    have h := hmass; rw [mass, tsum_bool] at h
    rw [ENNReal.ofReal_sub _ hP0, ENNReal.ofReal_one, ← hp]
    exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (h ▸ le_add_self)) h
  set a : ℚ := (D - 1) / D with ha
  have ha0 : 0 < a := div_pos (by linarith) (by linarith)
  have ha1 : a ≤ 1 := by rw [ha, div_le_one (by linarith)]; linarith
  have hKw : ∀ j, j ≤ m → Kw j ≤ cw := by
    intro j hj
    simp only [Kw, cw]
    refine (walkBody_cost e base hmass D k sz j).trans ?_
    rw [max_eq_right hj]
    gcongr
    exact log2_mono hj
  have hsuper : ∀ j, costOp (fun s x => (walkBody base D k sz s).dist x) Kw Φ j ≤ Φ j := by
    intro j
    by_cases hj0 : j = 0
    · simp [Φ, hj0]
    simp only [Φ, hj0, ↓reduceIte]
    unfold costOp
    refine add_le_add le_rfl ?_
    rw [walkBody_expect]
    by_cases hjm : j ≤ m
    · -- every continuing outcome `n` has `1 ≤ n < k ≤ m`
      have hF : ∀ B G, Sum.elim Φ (fun _ => 0) (walkBranch k j B G) ≤
          cw * (1 + ENNReal.ofReal (c' * ρ ^ (j - 1)) * ENNReal.ofReal ρ ^ (if B then 0 else G)) := by
        intro B G
        rw [show ENNReal.ofReal (c' * ρ ^ (j - 1)) * ENNReal.ofReal ρ ^ (if B then 0 else G) =
            ENNReal.ofReal (c' * ρ ^ (j - 1 + (if B then 0 else G))) by
          rw [pow_add, ← mul_assoc, ENNReal.ofReal_mul (p := c' * ρ ^ (j - 1)) (by positivity), ENNReal.ofReal_pow hρ0]]
        rw [walkBranch_eq]
        generalize (j - 1 + (if B = true then 0 else G)) = n
        by_cases h1 : n = 0
        · simp [h1]
        · by_cases h2 : k ≤ n
          · simp [h1, h2]
          · simp only [h1, h2, ↓reduceIte, Sum.elim_inl, Φ]
            have hnm : n ≤ m := by
              have : (n : ℚ) < m := lt_of_lt_of_le (not_le.1 h2) (Nat.le_ceil k)
              exact_mod_cast this.le
            rw [mul_add, mul_one]
            exact add_le_add (hKw n hnm) le_rfl
      set X := ENNReal.ofReal (c' * ρ ^ (j - 1))
      set R := ENNReal.ofReal ρ
      have hgm := (geometric_mass a ha0 ha1).2
      have hpgf := geometric_pgf a ha0 ha1 ρ hρ0 hρ1
      calc ∑' B, base.dist B * ∑' G, (geometric ((D - 1) / D)).dist G * Sum.elim Φ (fun _ => 0) (walkBranch k j B G)
          ≤ ∑' B, base.dist B * ∑' G, (geometric a).dist G * (cw * (1 + X * R ^ (if B then 0 else G))) := by
            gcongr with B G; exact hF B G
        _ = cw * (1 + X * (ENNReal.ofReal P + ENNReal.ofReal (1 - P) *
              ENNReal.ofReal (a * ρ / (1 - (1 - a) * ρ)))) := by
            rw [tsum_bool]
            simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one]
            have hg1 : ∑' G, (geometric a).dist G * (cw * (1 + X)) = cw * (1 + X) := by
              rw [ENNReal.tsum_mul_right, hgm, one_mul]
            have hg2 : ∑' G, (geometric a).dist G * (cw * (1 + X * R ^ G)) =
                cw * (1 + X * ENNReal.ofReal (a * ρ / (1 - (1 - a) * ρ))) := by
              calc ∑' G, (geometric a).dist G * (cw * (1 + X * R ^ G))
                  = ∑' G, (cw * (geometric a).dist G + cw * X * ((geometric a).dist G * R ^ G)) :=
                    tsum_congr fun G => by ring
                _ = cw * 1 + cw * X * ENNReal.ofReal (a * ρ / (1 - (1 - a) * ρ)) := by
                    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hgm, hpgf]
                _ = _ := by ring
            have hsum : ENNReal.ofReal (1 - P) + ENNReal.ofReal P = 1 := by
              rw [← ENNReal.ofReal_add (by linarith) hP0]; simp
            rw [hg1, hg2, hpf, hp]
            calc _ = cw * (ENNReal.ofReal (1 - P) + ENNReal.ofReal P) +
                  cw * X * (ENNReal.ofReal P + ENNReal.ofReal (1 - P) * ENNReal.ofReal (a * ρ / (1 - (1 - a) * ρ))) := by
                  ring
              _ = _ := by rw [hsum, mul_one]; ring
        _ = cw * ENNReal.ofReal (1 + c' * ρ ^ (j - 1) * (P + (1 - P) * (a * ρ / (1 - (1 - a) * ρ)))) := by
            have hq : 0 ≤ (a : ℝ) * ρ / (1 - (1 - a) * ρ) := by
              have ha1' : (a : ℝ) ≤ 1 := by exact_mod_cast ha1
              have ha0' : (0 : ℝ) < a := by exact_mod_cast ha0
              have : (1 - a) * ρ < 1 := by nlinarith
              exact div_nonneg (by positivity) (by linarith)
            rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
              ENNReal.ofReal_mul (p := c' * ρ ^ (j - 1)) (by positivity), ENNReal.ofReal_add hP0 (by nlinarith),
              ENNReal.ofReal_mul (p := 1 - P) (by linarith)]
        _ ≤ cw * ENNReal.ofReal (c' * ρ ^ j) := by
            gcongr
            have hcast : ((a : ℚ) : ℝ) = ((D : ℝ) - 1) / D := by rw [ha]; push_cast; ring
            rw [hcast, hc', hρ]
            exact walk_potential_ineq D P δ m j hD' hP0 hδ0 hδ1 hDP (by omega) hjm
    · -- from `j > m` every outcome stops
      have hF : ∀ B G, Sum.elim Φ (fun _ => 0) (walkBranch k j B G) = 0 := by
        intro B G
        rw [walkBranch_eq]
        have h2 : k ≤ ((j - 1 + (if B = true then 0 else G) : ℕ) : ℚ) :=
          (Nat.le_ceil k).trans (by exact_mod_cast (by split_ifs <;> omega))
        generalize (j - 1 + (if B = true then 0 else G)) = n at h2 ⊢
        by_cases h1 : n = 0
        · simp [h1]
        · simp only [h1, h2, ↓reduceIte, Sum.elim_inr]
      calc _ = ∑' B, base.dist B * ∑' G, (geometric ((D - 1) / D)).dist G *
              Sum.elim Φ (fun _ => 0) (walkBranch k j B G) := rfl
        _ = 0 := by simp only [hF, mul_zero, tsum_zero]
        _ ≤ _ := zero_le
  have h := iterCost_le_of_super _ Kw Φ hsuper i
  rw [huberWalk, cost_iter]
  refine h.trans ?_
  simp only [Φ, show i ≠ 0 by omega, ↓reduceIte]
  gcongr
  calc c' * ρ ^ i ≤ c' * 1 := by gcongr; exact pow_le_one₀ hρ0 hρ1
    _ = 8 * D * (⌈k⌉₊ + 1) / δ ^ 2 := by rw [mul_one]

/-! ### Where the walk exits -/

theorem geometric_succ_le_half (a : ℚ) (h0 : 1 / 2 ≤ a) (h1 : a ≤ 1) (g : ℕ) :
    (geometric a).dist (g + 1) ≤ (2⁻¹ : ℝ≥0∞) ^ g := by
  have ha : ((1 / 2 : ℚ) : ℝ) ≤ (a : ℝ) := Rat.cast_le.2 h0
  have ha1 : (a : ℝ) ≤ 1 := by exact_mod_cast h1
  norm_num at ha
  rw [geometric_dist a (by linarith) h1 _ (by omega), Nat.add_sub_cancel]
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  rw [h2, ← ENNReal.ofReal_pow (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (1 - (a : ℝ)) ^ g * a ≤ (2⁻¹) ^ g * 1 := by
        gcongr
        linarith
    _ = _ := mul_one _

theorem tsum_split (F : ℕ → ℝ≥0∞) (t : ℕ) : ∑' g, F g = ∑ g ∈ Finset.range t, F g + ∑' g, F (g + t) :=
  (ENNReal.summable.sum_add_tsum_nat_add').symm

theorem geometric_shift (a : ℚ) (h0 : 0 < a) (h1 : a ≤ 1) (g t : ℕ) :
    (geometric a).dist (g + t + 1) = ENNReal.ofReal (1 - (a : ℝ)) ^ t * (geometric a).dist (g + 1) := by
  have ha1 : (a : ℝ) ≤ 1 := by exact_mod_cast h1
  have ha0 : (0 : ℝ) < a := by exact_mod_cast h0
  rw [geometric_dist a h0 h1 _ (by omega), geometric_dist a h0 h1 _ (by omega), Nat.add_sub_cancel,
    Nat.add_sub_cancel, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity), pow_add]
  congr 1; ring

/-- **Exit value of the walk** (memorylessness of the geometric overshoot): for monotone `f`,
`E[f(i'); exit at some i'] ≤ Σ_g 2^{-g} f(max(i, ⌈k⌉) + g)`, when `D ≥ 2`. -/
theorem huberWalk_exit (base : Rand Bool) (hmass : base.mass = 1) (D k : ℚ) (hD : 2 ≤ D) (sz : ℕ)
    (f : ℕ → ℝ≥0∞) (hf : Monotone f) (i : ℕ) (hi : 1 ≤ i) :
    ∑' j, (huberWalk base D k sz i).dist (some j) * f j ≤ ∑' g, (2⁻¹ : ℝ≥0∞) ^ g * f (max i ⌈k⌉₊ + g) := by
  classical
  set m := ⌈k⌉₊ with hm
  set a : ℚ := (D - 1) / D with ha
  have ha0 : 0 < a := div_pos (by linarith) (by linarith)
  have ha1 : a ≤ 1 := by rw [ha, div_le_one (by linarith)]; linarith
  have ha2 : 1 / 2 ≤ a := by rw [ha, le_div_iff₀ (by linarith)]; linarith
  set W : ℕ → ℝ≥0∞ := fun M => ∑' g, (2⁻¹ : ℝ≥0∞) ^ g * f (M + g) with hW
  have hWmono : Monotone W := fun M M' hMM => by
    simp only [W]; gcongr with g; exact hf (by omega)
  have hW0 : ∀ M, f M ≤ W M := fun M => by
    have := ENNReal.le_tsum (f := fun g => (2⁻¹ : ℝ≥0∞) ^ g * f (M + g)) 0
    simpa using this
  set h : Option ℕ → ℝ≥0∞ := fun o => match o with | none => 0 | some j => f j with hh
  set V : ℕ → ℝ≥0∞ := fun j => W (max j m) with hV
  have hgm : ∑' g, (geometric a).dist (g + 1) = 1 := by
    have := (geometric_mass a ha0 ha1)
    rw [tsum_eq_zero_add' CompleteLattice.summable, this.1, zero_add] at this
    exact this.2
  have hstep : ∀ j, 1 ≤ j → stepPay (fun s x => (walkBody base D k sz s).dist x) h V j ≤ V j := by
    intro j hj
    rw [stepPay]
    show ∑' y, (walkBody base D k sz j).dist y * Sum.elim V h y ≤ V j
    rw [walkBody_expect, ← ha]
    have hB : ∀ B, ∑' G, (geometric a).dist G * Sum.elim V h (walkBranch k j B G) ≤ W (max j m) := by
      intro B
      cases B with
      | true =>
        have hval : ∀ G, Sum.elim V h (walkBranch k j true G) ≤ W (max j m) := by
          intro G
          rw [walkBranch_eq]
          have e : (if (true : Bool) = true then 0 else G) = 0 := rfl
          rw [e, add_zero]
          by_cases h1 : j - 1 = 0
          · simp [h1, h]
          · by_cases h2 : k ≤ ((j - 1 : ℕ) : ℚ)
            · simp only [h1, h2, ↓reduceIte, Sum.elim_inr, h]
              exact (hf (by omega)).trans (hW0 _)
            · simp only [h1, h2, ↓reduceIte, Sum.elim_inl, V]
              exact hWmono (by omega)
        calc ∑' G, (geometric a).dist G * Sum.elim V h (walkBranch k j true G)
            ≤ ∑' G, (geometric a).dist G * W (max j m) := by gcongr with G; exact hval G
          _ = W (max j m) := by rw [ENNReal.tsum_mul_right, (geometric_mass a ha0 ha1).2, one_mul]
      | false =>
        rw [tsum_eq_zero_add' CompleteLattice.summable, (geometric_mass a ha0 ha1).1, zero_mul, zero_add]
        have e : ∀ G, (if (false : Bool) = true then 0 else G) = G := fun G => rfl
        by_cases hjm : m ≤ j
        · -- every draw exits at `j + g ≥ m`
          have hval : ∀ g, Sum.elim V h (walkBranch k j false (g + 1)) = f (j + g) := by
            intro g
            rw [walkBranch_eq, e]
            have h1 : j - 1 + (g + 1) ≠ 0 := by omega
            have h2 : k ≤ ((j - 1 + (g + 1) : ℕ) : ℚ) :=
              (Nat.le_ceil k).trans (by exact_mod_cast (by omega : m ≤ j - 1 + (g + 1)))
            simp only [h1, h2, ↓reduceIte, Sum.elim_inr, h]
            congr 1; omega
          simp_rw [hval]
          rw [max_eq_left hjm]
          simp only [W]
          gcongr with g
          exact geometric_succ_le_half a ha2 ha1 g
        · -- below `m`: continue (value `W m`) for the first `m - j` draws, then exit at `m + g'`
          push Not at hjm
          rw [max_eq_right hjm.le]
          set t := m - j with ht
          have hval1 : ∀ g, g < t → Sum.elim V h (walkBranch k j false (g + 1)) = W m := by
            intro g hg
            rw [walkBranch_eq, e]
            have h1 : j - 1 + (g + 1) ≠ 0 := by omega
            have h2 : ¬ k ≤ ((j - 1 + (g + 1) : ℕ) : ℚ) := by
              rw [not_le]; exact Nat.lt_ceil.1 (by omega)
            simp only [h1, h2, ↓reduceIte, Sum.elim_inl, V]
            congr 1; omega
          have hval2 : ∀ g', Sum.elim V h (walkBranch k j false (g' + t + 1)) = f (m + g') := by
            intro g'
            rw [walkBranch_eq, e]
            have h1 : j - 1 + (g' + t + 1) ≠ 0 := by omega
            have h2 : k ≤ ((j - 1 + (g' + t + 1) : ℕ) : ℚ) :=
              (Nat.le_ceil k).trans (by exact_mod_cast (by omega : m ≤ j - 1 + (g' + t + 1)))
            simp only [h1, h2, ↓reduceIte, Sum.elim_inr, h]
            congr 1; omega
          have hsum : ∑' g, (geometric a).dist (g + 1) * Sum.elim V h (walkBranch k j false (g + 1)) =
              (∑ g ∈ Finset.range t, (geometric a).dist (g + 1)) * W m +
                ENNReal.ofReal (1 - (a : ℝ)) ^ t * ∑' g', (geometric a).dist (g' + 1) * f (m + g') := by
            rw [tsum_split _ t, Finset.sum_mul]
            congr 1
            · refine Finset.sum_congr rfl fun g hg => ?_
              rw [hval1 g (Finset.mem_range.1 hg)]
            · rw [← ENNReal.tsum_mul_left]
              refine tsum_congr fun g' => ?_
              rw [hval2, geometric_shift a ha0 ha1, mul_assoc]
          have hmass_t : (∑ g ∈ Finset.range t, (geometric a).dist (g + 1)) +
              ENNReal.ofReal (1 - (a : ℝ)) ^ t = 1 := by
            have hs := tsum_split (fun g => (geometric a).dist (g + 1)) t
            have hs2 : ∑' g, (geometric a).dist (g + t + 1) = ENNReal.ofReal (1 - (a : ℝ)) ^ t := by
              simp_rw [geometric_shift a ha0 ha1]
              rw [ENNReal.tsum_mul_left, hgm, mul_one]
            rw [hgm] at hs
            rw [hs, ← hs2]
          have hW' : ∑' g', (geometric a).dist (g' + 1) * f (m + g') ≤ W m := by
            simp only [W]
            gcongr with g'
            exact geometric_succ_le_half a ha2 ha1 g'
          rw [hsum]
          calc (∑ g ∈ Finset.range t, (geometric a).dist (g + 1)) * W m +
                ENNReal.ofReal (1 - (a : ℝ)) ^ t * ∑' g', (geometric a).dist (g' + 1) * f (m + g')
              ≤ (∑ g ∈ Finset.range t, (geometric a).dist (g + 1)) * W m +
                ENNReal.ofReal (1 - (a : ℝ)) ^ t * W m := by gcongr
            _ = W m := by rw [← add_mul, hmass_t, one_mul]
    calc ∑' B, base.dist B * ∑' G, (geometric a).dist G * Sum.elim V h (walkBranch k j B G)
        ≤ ∑' B, base.dist B * W (max j m) := by gcongr with B; exact hB B
      _ = V j := by rw [ENNReal.tsum_mul_right, show ∑' B, base.dist B = 1 from hmass, one_mul]
  have hgood : ∀ s s', 1 ≤ s → (walkBody base D k sz s).dist (.inl s') ≠ 0 → 1 ≤ s' := by
    intro s s' _ hD'
    by_contra h0
    refine hD' (walkBody_dist_eq_zero base D k sz s _ fun B G hc => ?_)
    have : s' = 0 := by omega
    subst this
    rw [walkBranch_eq] at hc
    generalize (s - 1 + (if B = true then 0 else G)) = n at hc
    by_cases h1 : n = 0
    · simp [h1] at hc
    · by_cases h2 : k ≤ n
      · simp [h1, h2] at hc
      · simp [h1, h2] at hc
  have hpay : ∑' o, (huberWalk base D k sz i).dist o * h o ≤ V i := by
    simp_rw [huberWalk_dist]
    rw [payoff_iSup]
    exact iSup_le fun N => payoff_le _ (fun s => 1 ≤ s) hgood h V hstep N i hi
  rw [tsum_option] at hpay
  simpa [h] using hpay

/-! ### The continuation weight of a phase against the next start's size -/

/-- With `k ε = 4.6` and `j ≥ k`, the continuation probability `q^j = (1 + ε/2)^{-j}` kills the logarithmic growth of
the next phase's start: `q^j (log₂ j + 2)^e ≤ 2 S_e (log₂ ⌈k⌉ + 2)^e`. -/
theorem qpow_log_le {ε k : ℚ} (hε : 0 < ε) (hkε : k * ε = 23 / 5) (e j : ℕ) (hj : k ≤ j) :
    ENNReal.ofReal ((((1 / (1 + ε / 2) : ℚ) : ℝ)) ^ j) * (((Nat.log2 j + 2) ^ e : ℕ) : ℝ≥0∞) ≤
      2 * halfSum e * (((Nat.log2 ⌈k⌉₊ + 2) ^ e : ℕ) : ℝ≥0∞) := by
  set m := ⌈k⌉₊ with hm
  have hk0 : 0 < k := by
    by_contra h
    have : k * ε ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hε.le
    linarith
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (by rw [hm]; exact (Nat.ceil_pos.2 hk0).ne')
  have hjm : m ≤ j := Nat.ceil_le.2 hj
  set L := Nat.log2 m
  set J := Nat.log2 j
  have hLJ : L ≤ J := log2_mono hjm
  set d := J - L
  -- the real bound `q^j ≤ 2 (1/2)^d`
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hkε' : (k : ℝ) * ε = 23 / 5 := by
    have := congrArg (fun x : ℚ => (x : ℝ)) hkε; push_cast at this; linarith
  have hkm : (k : ℝ) ≤ m := by exact_mod_cast Nat.le_ceil k
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (lt_of_lt_of_le hm1 hjm)
  have hq : (((1 / (1 + ε / 2) : ℚ) : ℝ)) ^ j ≤ 2 * (1 / 2) ^ d := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ ε / 2 by linarith) j
    have h1 : (j : ℝ) / m ≤ 1 + j * (ε / 2) := by
      have : (j : ℝ) / m ≤ j * (ε / 2) := by
        rw [div_le_iff₀ hm0]
        have : (2 : ℝ) ≤ ε * m := by nlinarith
        nlinarith
      linarith
    have h2 : (((1 / (1 + ε / 2) : ℚ) : ℝ)) ^ j ≤ m / j := by
      push_cast
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hj0]
      have : (j : ℝ) ≤ m * (1 + ε / 2) ^ j := by
        rw [div_le_iff₀ hm0] at h1; nlinarith
      linarith
    have h3 : (m : ℝ) < 2 ^ (L + 1) := by exact_mod_cast (Nat.lt_log2_self (n := m))
    have h4 : (2 : ℝ) ^ J ≤ j := by exact_mod_cast Nat.log2_self_le (by omega)
    have h5 : (2 : ℝ) ^ (L + 1) = 2 * (1 / 2) ^ d * 2 ^ J := by
      have hJ : J = L + d := by omega
      rw [hJ, pow_add, pow_add, one_div, inv_pow]; field_simp
    calc (((1 / (1 + ε / 2) : ℚ) : ℝ)) ^ j ≤ m / j := h2
      _ ≤ 2 ^ (L + 1) / 2 ^ J := by
          rw [div_le_div_iff₀ hj0 (by positivity)]
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) J]
      _ = 2 * (1 / 2) ^ d := by rw [h5]; field_simp
  have hq' : ENNReal.ofReal ((((1 / (1 + ε / 2) : ℚ) : ℝ)) ^ j) ≤ 2 * (2⁻¹ : ℝ≥0∞) ^ d := by
    refine (ENNReal.ofReal_le_ofReal hq).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num), one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  have hlog : (J + 2) ^ e ≤ (L + 2) ^ e * (d + 1) ^ e := by
    rw [← mul_pow]
    have hJ : J = L + d := by omega
    exact Nat.pow_le_pow_left (by rw [hJ]; nlinarith) e
  calc ENNReal.ofReal ((((1 / (1 + ε / 2) : ℚ) : ℝ)) ^ j) * (((J + 2) ^ e : ℕ) : ℝ≥0∞)
      ≤ 2 * (2⁻¹ : ℝ≥0∞) ^ d * ((((L + 2) ^ e * (d + 1) ^ e : ℕ)) : ℝ≥0∞) := by
        gcongr
    _ = 2 * (((L + 2) ^ e : ℕ) : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ d * (((d + 1 : ℕ) : ℝ≥0∞) ^ e)) := by
        push_cast; ring
    _ ≤ 2 * (((L + 2) ^ e : ℕ) : ℝ≥0∞) * halfSum e := by
        gcongr
        exact ENNReal.le_tsum (f := fun t : ℕ => (2⁻¹ : ℝ≥0∞) ^ t * (((t + 1 : ℕ) : ℝ≥0∞) ^ e)) d
    _ = 2 * halfSum e * (((L + 2) ^ e : ℕ) : ℝ≥0∞) := by ring


/-- A round of `Bernoulli(q^i)` run next to `a` bits of other data. -/
theorem inflate_powBody_round_cost (e a : ℕ) (q : ℚ) (r : ℕ) :
    (inflate a (powBody q (r + 1))).cost e ≤
      2 * (((a + 1) ^ e : ℕ) : ℝ≥0∞) * ((4 * (bitSize q + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) +
        ((Nat.log2 (r + 1) + a + 1) ^ e : ℕ) := by
  simp only [powBody, Nat.add_one_ne_zero, ↓reduceIte]
  simp only [inflate]
  rw [cost_bind_work, cost_bind]
  simp only [cost_pure, mul_zero, tsum_zero, add_zero, one_mul]
  rw [add_comm]
  gcongr
  exact (cost_inflate_le e a (bernoulli q)).trans (by gcongr; exact (bernoulli_cost e q).trans (by push_cast; exact le_rfl))

/-- **`Bernoulli(q^i)` run next to `a` bits of other data**: each round pays for the data and its counter. -/
theorem inflate_bernoulliPow_cost (e a : ℕ) (q : ℚ) (h0 : 0 ≤ q) (h1 : q < 1) (i : ℕ) :
    (inflate a (bernoulliPow q i)).cost e ≤
      (2 * (((a + 1) ^ e : ℕ) : ℝ≥0∞) * ((4 * (bitSize q + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) +
        ((Nat.log2 i + a + 1) ^ e : ℕ)) * (1 - ENNReal.ofReal q)⁻¹ := by
  classical
  set B : ℝ≥0∞ := 2 * (((a + 1) ^ e : ℕ) : ℝ≥0∞) * ((4 * (bitSize q + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) with hB
  set Q : ℝ≥0∞ := ENNReal.ofReal q with hQ
  have hQ1 : Q < 1 := by rw [hQ, ENNReal.ofReal_lt_one]; exact_mod_cast h1
  let L : ℕ → ℝ≥0∞ := fun r => ((Nat.log2 r + a + 1) ^ e : ℕ)
  have hL : ∀ {r r'}, r ≤ r' → L r ≤ L r' := fun h => by
    simp only [L]; exact_mod_cast Nat.pow_le_pow_left (by have := log2_mono h; omega) e
  let K : ℕ → ℝ≥0∞ := fun r => (inflate a (powBody q r)).cost e
  have h := iterCost_le_of_super (powD q) K (fun r => (B + L r) * (1 - Q)⁻¹) (fun r => ?_) i
  · have e1 : inflate a (bernoulliPow q i) = Rand.iter i (fun r => inflate a (powBody q r)) := rfl
    have hfun : (fun s x => (inflate a (powBody q s)).dist x) = powD q := by
      funext s x; exact dist_inflate a _ x
    rw [e1, cost_iter, hfun]
    exact h
  · unfold costOp
    rw [tsum_sum_type]
    cases r with
    | zero => simp [powD_zero, K, powBody, inflate, cost_pure]
    | succ r =>
      simp only [powD_succ, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, mul_zero, tsum_zero, add_zero]
      rw [tsum_eq_single r (fun s hs => by simp [hs])]
      simp only [↓reduceIte]
      rw [bernoulli_dist q h0 h1.le]; simp only [↓reduceIte]; rw [← hQ]
      have h1Q : (1 - Q) ≠ 0 := (tsub_pos_of_lt hQ1).ne'
      calc K (r + 1) + Q * ((B + L r) * (1 - Q)⁻¹) ≤ (B + L (r + 1)) + Q * ((B + L (r + 1)) * (1 - Q)⁻¹) := by
            gcongr
            · exact inflate_powBody_round_cost e a q r
            · exact hL (Nat.le_succ r)
        _ = (B + L (r + 1)) * ((1 - Q) * (1 - Q)⁻¹) + (B + L (r + 1)) * (Q * (1 - Q)⁻¹) := by
            rw [ENNReal.mul_inv_cancel h1Q (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self), mul_one]; ring
        _ = (B + L (r + 1)) * (((1 - Q) + Q) * (1 - Q)⁻¹) := by ring
        _ = (B + L (r + 1)) * (1 - Q)⁻¹ := by rw [tsub_add_cancel_of_le hQ1.le, one_mul]

theorem phaseBody_cost (e : ℕ) (base : Rand Bool) (s : HuberState) :
    (phaseBody base s).cost e = (huberWalk base s.C s.k s.size s.i).cost e +
      ∑' j, (huberWalk base s.C s.k s.size s.i).dist (some j) *
        (inflate (s.size + Nat.log2 j) (bernoulliPow (1 / (1 + s.ε / 2)) j)).cost e := by
  unfold phaseBody
  rw [cost_bind, tsum_option]
  congr 1
  simp only [cost_pure, mul_zero, zero_add]
  refine tsum_congr fun j => ?_
  congr 1
  rw [cost_bind, tsum_bool]
  simp [cost_pure]

theorem log2_add_le (M g : ℕ) (hM : 1 ≤ M) : Nat.log2 (M + g) ≤ Nat.log2 M + g := by
  have h1 : M < 2 ^ (Nat.log2 M + 1) := Nat.lt_log2_self
  have h2 : g + 1 ≤ 2 ^ g := Nat.lt_two_pow_self
  have h3 : M + g < 2 ^ (Nat.log2 M + g + 1) := by
    have : 2 ^ (Nat.log2 M + g + 1) = 2 ^ (Nat.log2 M + 1) * 2 ^ g := by rw [← pow_add]; ring_nf
    rw [this]; nlinarith
  have := (Nat.log2_lt (by omega)).2 h3
  omega

/-- The geometric average of `(log₂ (M + g) + 2)^e` is at most `S_e (log₂ M + 2)^e`. -/
theorem tsum_half_log_le (e M : ℕ) (hM : 1 ≤ M) :
    ∑' g, (2⁻¹ : ℝ≥0∞) ^ g * (((Nat.log2 (M + g) + 2) ^ e : ℕ) : ℝ≥0∞) ≤
      halfSum e * (((Nat.log2 M + 2) ^ e : ℕ) : ℝ≥0∞) := by
  rw [halfSum, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun g => ?_
  rw [mul_assoc]
  gcongr
  have := log2_add_le M g hM
  rw [← Nat.cast_pow, ← Nat.cast_mul]
  exact_mod_cast (show (Nat.log2 (M + g) + 2) ^ e ≤ (g + 1) ^ e * (Nat.log2 M + 2) ^ e by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith) e)

/-- The `i`-coefficient of a phase's cost bound. -/
noncomputable def phaseAlpha (e : ℕ) (s : HuberState) : ℝ≥0∞ :=
  ((s.size + 1) ^ e : ℕ) + (((s.size + 1) ^ e : ℕ) : ℝ≥0∞) *
    (2 * ((4 * (bitSize (1 / (1 + s.ε / 2)) + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) + 2 ^ e) *
    (1 - ENNReal.ofReal (((1 / (1 + s.ε / 2) : ℚ) : ℝ)))⁻¹ * halfSum e

/-- The constant part of a phase's cost bound. -/
noncomputable def phaseBeta (e : ℕ) (base : Rand Bool) (δ : ℝ) (s : HuberState) : ℝ≥0∞ :=
  2 * (((s.size + Nat.log2 ⌈s.k⌉₊ + 1) ^ e : ℕ) : ℝ≥0∞) * (base.cost e + (geometric ((s.C - 1) / s.C)).cost e) +
    ((((s.size + Nat.log2 ⌈s.k⌉₊ + 1) ^ e : ℕ) : ℝ≥0∞) + 2 * (((s.size + Nat.log2 ⌈s.k⌉₊ + 1) ^ e : ℕ) : ℝ≥0∞) *
      (base.cost e + (geometric ((s.C - 1) / s.C)).cost e)) * ENNReal.ofReal (8 * s.C * (⌈s.k⌉₊ + 1) / δ ^ 2) +
    (((s.size + 1) ^ e : ℕ) : ℝ≥0∞) * (2 * ((4 * (bitSize (1 / (1 + s.ε / 2)) + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) + 2 ^ e) *
      (1 - ENNReal.ofReal (((1 / (1 + s.ε / 2) : ℚ) : ℝ)))⁻¹ * (halfSum e * (((Nat.log2 ⌈s.k⌉₊ + 2) ^ e : ℕ) : ℝ≥0∞))

/-- The `i`-coefficient of a phase's cost bound, with the first walk step's base coin and geometric draw (inflated
by the start position's size). -/
noncomputable def phaseAlphaB (e : ℕ) (base : Rand Bool) (s : HuberState) : ℝ≥0∞ :=
  phaseAlpha e s + 2 * (((s.size + Nat.log2 ⌈s.k⌉₊ + 1) ^ e : ℕ) : ℝ≥0∞) *
    (base.cost e + (geometric ((s.C - 1) / s.C)).cost e)

/-- **Cost of one phase**: `K(s) ≤ α (log₂ i + 2)^e + β`. -/
theorem phaseBody_cost_le (e : ℕ) (base : Rand Bool) (hmass : base.mass = 1) (s : HuberState) (P δ : ℝ)
    (hp : base.dist true = ENNReal.ofReal P) (hP0 : 0 ≤ P) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hD : 2 ≤ s.C)
    (hDP : (s.C : ℝ) * P ≤ 1 - δ) (hε : 0 < s.ε) (hi : 1 ≤ s.i) :
    (phaseBody base s).cost e ≤ phaseAlphaB e base s * (((Nat.log2 s.i + 2) ^ e : ℕ) : ℝ≥0∞) + phaseBeta e base δ s := by
  set q : ℚ := 1 / (1 + s.ε / 2) with hq
  set m := ⌈s.k⌉₊ with hm
  set g : ℕ → ℝ≥0∞ := fun j => (((Nat.log2 j + 2) ^ e : ℕ) : ℝ≥0∞) with hg
  set Iq := (1 - ENNReal.ofReal (q : ℝ))⁻¹
  set c₁ : ℝ≥0∞ := ((4 * (bitSize q + 1) ^ (e + 1) : ℕ) : ℝ≥0∞)
  set cg := (geometric ((s.C - 1) / s.C)).cost e
  set W := huberWalk base s.C s.k s.size s.i
  have hq0 : (0 : ℚ) ≤ q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one (by positivity)]; linarith
  -- the walk
  have hwalk := huberWalk_cost e base hmass s.C s.k hD s.size P δ hp hP0 hδ0 hδ1 hDP s.i hi
  have hw1 := walkBody_cost e base hmass s.C s.k s.size s.i
  have hKi : ((((s.size + Nat.log2 s.i + 1) ^ e : ℕ)) : ℝ≥0∞) ≤ (((s.size + 1) ^ e : ℕ) : ℝ≥0∞) * g s.i := by
    simp only [g]; rw [← Nat.cast_mul, ← mul_pow]; gcongr; nlinarith
  have hKm : ((((s.size + Nat.log2 (max s.i m) + 1) ^ e : ℕ)) : ℝ≥0∞) ≤
      (((s.size + Nat.log2 m + 1) ^ e : ℕ) : ℝ≥0∞) * g s.i := by
    simp only [g]; rw [← Nat.cast_mul, ← mul_pow]; gcongr
    have : Nat.log2 (max s.i m) ≤ Nat.log2 s.i + Nat.log2 m := by
      rcases max_choice s.i m with h | h <;> rw [h] <;> omega
    nlinarith
  -- the coins `R`
  have hmono : Monotone g := fun x y hxy => by simp only [g]; gcongr; exact log2_mono hxy
  have hexit := huberWalk_exit base hmass s.C s.k hD s.size g hmono s.i hi
  have hexit' : ∑' j, W.dist (some j) * g j ≤ halfSum e * (g s.i + g m) := by
    refine hexit.trans ((tsum_half_log_le e _ (le_max_of_le_left hi)).trans ?_)
    gcongr
    rcases max_choice s.i m with h | h <;> rw [h]
    · exact le_self_add
    · exact le_add_self
  have hRj : ∀ j, (inflate (s.size + Nat.log2 j) (bernoulliPow q j)).cost e ≤
      (((s.size + 1) ^ e : ℕ) : ℝ≥0∞) * (2 * c₁ + 2 ^ e) * Iq * g j := by
    intro j
    refine (inflate_bernoulliPow_cost e _ q hq0 hq1 j).trans ?_
    have h1 : (((s.size + Nat.log2 j + 1) ^ e : ℕ) : ℝ≥0∞) ≤ (((s.size + 1) ^ e : ℕ) : ℝ≥0∞) * g j := by
      simp only [g]; rw [← Nat.cast_mul, ← mul_pow]; gcongr; nlinarith
    have h2 : (((Nat.log2 j + (s.size + Nat.log2 j) + 1) ^ e : ℕ) : ℝ≥0∞) ≤
        2 ^ e * ((((s.size + 1) ^ e : ℕ) : ℝ≥0∞) * g j) := by
      simp only [g]
      have h3 : Nat.log2 j + (s.size + Nat.log2 j) + 1 ≤ 2 * ((s.size + 1) * (Nat.log2 j + 2)) := by nlinarith
      have h4 := Nat.pow_le_pow_left h3 e
      rw [mul_pow, mul_pow] at h4
      exact_mod_cast h4
    calc (2 * (((s.size + Nat.log2 j + 1) ^ e : ℕ) : ℝ≥0∞) * c₁ +
          (((Nat.log2 j + (s.size + Nat.log2 j) + 1) ^ e : ℕ) : ℝ≥0∞)) * Iq
        ≤ (2 * ((((s.size + 1) ^ e : ℕ) : ℝ≥0∞) * g j) * c₁ +
          2 ^ e * ((((s.size + 1) ^ e : ℕ) : ℝ≥0∞) * g j)) * Iq := by gcongr
      _ = _ := by ring
  have hR : ∑' j, W.dist (some j) * (inflate (s.size + Nat.log2 j) (bernoulliPow q j)).cost e ≤
      (((s.size + 1) ^ e : ℕ) : ℝ≥0∞) * (2 * c₁ + 2 ^ e) * Iq * (halfSum e * (g s.i + g m)) := by
    calc ∑' j, W.dist (some j) * (inflate (s.size + Nat.log2 j) (bernoulliPow q j)).cost e
        ≤ ∑' j, W.dist (some j) * ((((s.size + 1) ^ e : ℕ) : ℝ≥0∞) * (2 * c₁ + 2 ^ e) * Iq * g j) := by
          gcongr with j; exact hRj j
      _ = (((s.size + 1) ^ e : ℕ) : ℝ≥0∞) * (2 * c₁ + 2 ^ e) * Iq * ∑' j, W.dist (some j) * g j := by
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun j => by ring
      _ ≤ _ := by gcongr
  rw [phaseBody_cost]
  set X : ℝ≥0∞ := (((s.size + Nat.log2 m + 1) ^ e : ℕ) : ℝ≥0∞)
  set b := base.cost e
  calc W.cost e + ∑' j, W.dist (some j) * (inflate (s.size + Nat.log2 j) (bernoulliPow q j)).cost e
      ≤ (((((s.size + 1) ^ e : ℕ) : ℝ≥0∞) * g s.i + 2 * (X * g s.i) * (b + cg)) +
          (X + 2 * X * (b + cg)) * ENNReal.ofReal (8 * s.C * (m + 1) / δ ^ 2)) +
          (((s.size + 1) ^ e : ℕ) : ℝ≥0∞) * (2 * c₁ + 2 ^ e) * Iq * (halfSum e * (g s.i + g m)) := by
        gcongr
        refine hwalk.trans ?_
        gcongr
        exact hw1.trans (add_le_add hKi (by gcongr))
    _ ≤ ((((((s.size + 1) ^ e : ℕ) : ℝ≥0∞) * g s.i + 2 * (X * g s.i) * (b + cg)) +
          (X + 2 * X * (b + cg)) * ENNReal.ofReal (8 * s.C * (m + 1) / δ ^ 2)) +
          (((s.size + 1) ^ e : ℕ) : ℝ≥0∞) * (2 * c₁ + 2 ^ e) * Iq * (halfSum e * (g s.i + g m))) +
          2 * X * (b + cg) :=
        le_self_add
    _ = phaseAlphaB e base s * g s.i + phaseBeta e base δ s := by
        simp only [phaseAlphaB, phaseAlpha, phaseBeta]
        ring

/-! ### The phases -/

/-- `ε` of phase `n`. -/
def phaseEps (ε₀ : ℚ) (n : ℕ) : ℚ := ε₀ / 2 ^ n
/-- `k` of phase `n`. -/
def phaseK (ε₀ : ℚ) (n : ℕ) : ℚ := 2.3 / (ε₀ / 2) * 2 ^ n
/-- `C` of phase `n`. -/
def phaseC (C ε₀ : ℚ) : ℕ → ℚ
  | 0 => C
  | n + 1 => phaseC C ε₀ n * (1 + phaseEps ε₀ n / 2)

/-- The parameters of phase `n` (with a placeholder exponent). -/
def phaseState (C ε₀ : ℚ) (n : ℕ) : HuberState := ⟨1, phaseC C ε₀ n, phaseEps ε₀ n, phaseK ε₀ n⟩

/-- The state `s` is a start of phase `n`. -/
def PhaseAt (C ε₀ : ℚ) (n : ℕ) (s : HuberState) : Prop :=
  s.C = phaseC C ε₀ n ∧ s.ε = phaseEps ε₀ n ∧ s.k = phaseK ε₀ n ∧ 1 ≤ s.i

theorem PhaseAt.next {C ε₀ : ℚ} {n : ℕ} {s : HuberState} (h : PhaseAt C ε₀ n s) (j : ℕ) (hj : 1 ≤ j) :
    PhaseAt C ε₀ (n + 1) (s.next j) := by
  obtain ⟨h1, h2, h3, _⟩ := h
  refine ⟨?_, ?_, ?_, hj⟩
  · simp [HuberState.next, h1, h2, phaseC]
  · simp only [HuberState.next, h2, phaseEps, pow_succ]; ring
  · simp only [HuberState.next, h3, phaseK, pow_succ]; ring

theorem phaseAlpha_congr {C ε₀ : ℚ} {n : ℕ} {s : HuberState} (h : PhaseAt C ε₀ n s) (e : ℕ) :
    phaseAlpha e s = phaseAlpha e (phaseState C ε₀ n) := by
  obtain ⟨h1, h2, h3, _⟩ := h
  simp [phaseAlpha, HuberState.size, phaseState, h1, h2, h3]

theorem phaseAlphaB_congr {C ε₀ : ℚ} {n : ℕ} {s : HuberState} (h : PhaseAt C ε₀ n s) (e : ℕ) (base : Rand Bool) :
    phaseAlphaB e base s = phaseAlphaB e base (phaseState C ε₀ n) := by
  obtain ⟨h1, h2, h3, _⟩ := h
  simp [phaseAlphaB, phaseAlpha, HuberState.size, phaseState, h1, h2, h3]

theorem phaseBeta_congr {C ε₀ : ℚ} {n : ℕ} {s : HuberState} (h : PhaseAt C ε₀ n s) (e : ℕ) (base : Rand Bool)
    (δ : ℝ) : phaseBeta e base δ s = phaseBeta e base δ (phaseState C ε₀ n) := by
  obtain ⟨h1, h2, h3, _⟩ := h
  simp [phaseBeta, HuberState.size, phaseState, h1, h2, h3]

section PhaseFacts

variable {C ε₀ : ℚ} (hC : 2 ≤ C) (hε₀ : 0 < ε₀)
include hC hε₀

theorem phaseEps_pos (n : ℕ) : 0 < phaseEps ε₀ n := by unfold phaseEps; positivity

theorem phaseK_mul_eps (n : ℕ) : phaseK ε₀ n * phaseEps ε₀ n = 23 / 5 := by
  unfold phaseK phaseEps
  have : (2 : ℚ) ^ n ≠ 0 := by positivity
  field_simp; norm_num

theorem two_le_phaseC : ∀ n, 2 ≤ phaseC C ε₀ n
  | 0 => hC
  | n + 1 => by
    have := two_le_phaseC n
    have h0 := phaseEps_pos hC hε₀ n
    simp only [phaseC]; nlinarith

theorem phaseC_exp_le : ∀ n, (phaseC C ε₀ n : ℝ) * Real.exp (phaseEps ε₀ n) ≤ C * Real.exp ε₀
  | 0 => by simp [phaseC, phaseEps]
  | n + 1 => by
    have ih := phaseC_exp_le n
    have hC0 : (0 : ℝ) ≤ phaseC C ε₀ n := by exact_mod_cast (by linarith [two_le_phaseC hC hε₀ n] : (0 : ℚ) ≤ _)
    have he : phaseEps ε₀ (n + 1) = phaseEps ε₀ n / 2 := by simp only [phaseEps, pow_succ]; ring
    simp only [phaseC, he]; push_cast
    have h1 : 1 + (phaseEps ε₀ n : ℝ) / 2 ≤ Real.exp ((phaseEps ε₀ n : ℝ) / 2) := by
      linarith [Real.add_one_le_exp ((phaseEps ε₀ n : ℝ) / 2)]
    calc (phaseC C ε₀ n : ℝ) * (1 + phaseEps ε₀ n / 2) * Real.exp (phaseEps ε₀ n / 2)
        ≤ phaseC C ε₀ n * Real.exp (phaseEps ε₀ n / 2) * Real.exp (phaseEps ε₀ n / 2) := by gcongr
      _ = phaseC C ε₀ n * Real.exp (phaseEps ε₀ n) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ C * Real.exp ε₀ := ih

theorem PhaseAt.good {n : ℕ} {s : HuberState} (h : PhaseAt C ε₀ n s) : PhaseGood C ε₀ s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h4, ?_, ?_, ?_, ?_⟩
  · rw [h1]; linarith [two_le_phaseC hC hε₀ n]
  · rw [h2]; exact phaseEps_pos hC hε₀ n
  · rw [h2, h3]; exact phaseK_mul_eps hC hε₀ n
  · rw [h1, h2]; exact phaseC_exp_le hC hε₀ n

/-- The drift bound: `C_n p ≤ 1 − ε₀³` whenever `C p ≤ 1 − ε` and `ε₀ ≤ min(ε, 1)`. -/
theorem phaseC_drift {ε P : ℝ} (hε₀ε : (ε₀ : ℝ) ≤ ε) (hε₀1 : ε₀ ≤ 1) (hP0 : 0 ≤ P) (hCP : (C : ℝ) * P ≤ 1 - ε)
    (n : ℕ) : (phaseC C ε₀ n : ℝ) * P ≤ 1 - (ε₀ : ℝ) ^ 3 := by
  have hx0 : (0 : ℝ) < ε₀ := by exact_mod_cast hε₀
  have hx1 : (ε₀ : ℝ) ≤ 1 := by exact_mod_cast hε₀1
  have hexp : Real.exp ε₀ ≤ 1 + ε₀ + (ε₀ : ℝ) ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := (ε₀ : ℝ)) (by rw [abs_of_pos hx0]; exact hx1)
    have := (abs_le.1 this).2
    linarith
  have h1 := phaseC_exp_le hC hε₀ n
  have hepos : (0 : ℝ) < phaseEps ε₀ n := by exact_mod_cast phaseEps_pos hC hε₀ n
  have h2 : (phaseC C ε₀ n : ℝ) ≤ C * Real.exp ε₀ := by
    have : 1 ≤ Real.exp (phaseEps ε₀ n : ℝ) := Real.one_le_exp hepos.le
    have hc : (0 : ℝ) ≤ phaseC C ε₀ n := by exact_mod_cast (by linarith [two_le_phaseC hC hε₀ n] : (0 : ℚ) ≤ _)
    nlinarith
  have hCP' : (C : ℝ) * P ≤ 1 - ε₀ := by linarith
  have hC0 : (0 : ℝ) ≤ C := by exact_mod_cast (by linarith : (0 : ℚ) ≤ C)
  calc (phaseC C ε₀ n : ℝ) * P ≤ C * Real.exp ε₀ * P := by gcongr
    _ = Real.exp ε₀ * (C * P) := by ring
    _ ≤ (1 + ε₀ + (ε₀ : ℝ) ^ 2) * (1 - ε₀) := by
        gcongr
    _ = 1 - (ε₀ : ℝ) ^ 3 := by ring

end PhaseFacts

/-! ### The potential across phases -/

/-- `Λ_n = 2 S_e (log₂ ⌈k_n⌉ + 2)^e` bounds `q^j (log₂ j + 2)^e` over the exits `j ≥ k_n`. -/
noncomputable def phaseLam (e : ℕ) (ε₀ : ℚ) (n : ℕ) : ℝ≥0∞ :=
  2 * halfSum e * (((Nat.log2 ⌈phaseK ε₀ n⌉₊ + 2) ^ e : ℕ) : ℝ≥0∞)

/-- The per-phase constant `γ_n = β_n + α_{n+1} Λ_n`. -/
noncomputable def phaseGam (e : ℕ) (base : Rand Bool) (C ε₀ : ℚ) (n : ℕ) : ℝ≥0∞ :=
  phaseBeta e base ((ε₀ : ℝ) ^ 3) (phaseState C ε₀ n) + phaseAlphaB e base (phaseState C ε₀ (n + 1)) * phaseLam e ε₀ n

/-- `W_n = Σ_t (10/33)^t γ_{n+t}`: the expected cost from phase `n` on, apart from its start's size. -/
noncomputable def phaseW (e : ℕ) (base : Rand Bool) (C ε₀ : ℚ) (n : ℕ) : ℝ≥0∞ :=
  ∑' t, ENNReal.ofReal (10 / 33) ^ t * phaseGam e base C ε₀ (n + t)

theorem phaseW_succ (e : ℕ) (base : Rand Bool) (C ε₀ : ℚ) (n : ℕ) :
    phaseW e base C ε₀ n = phaseGam e base C ε₀ n + ENNReal.ofReal (10 / 33) * phaseW e base C ε₀ (n + 1) := by
  unfold phaseW
  rw [tsum_eq_zero_add' CompleteLattice.summable, pow_zero, one_mul, add_zero, ← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun t => ?_
  rw [pow_succ, show n + (t + 1) = n + 1 + t by omega]; ring

/-- **Huber's cost, structurally**: the phase potential gives `cost ≤ W_0 + α_0 2^e`. -/
theorem huber_cost_le (e : ℕ) (base : Rand Bool) (hmass : base.mass = 1) (C ε : ℚ) (hC : 2 ≤ C) (hε0 : 0 < ε)
    (hε1 : ε < 1) (P : ℝ) (hp : base.dist true = ENNReal.ofReal P) (hP0 : 0 ≤ P) (hCP : (C : ℝ) * P ≤ 1 - ε) :
    (huber base C ε).cost e ≤ phaseW e base C (min ε (161 / 250)) 0 +
      phaseAlphaB e base (phaseState C (min ε (161 / 250)) 0) * 2 ^ e := by
  classical
  set ε₀ : ℚ := min ε (161 / 250) with hε₀def
  have hε₀ : 0 < ε₀ := lt_min hε0 (by norm_num)
  have hε₀ε : (ε₀ : ℝ) ≤ ε := by exact_mod_cast min_le_left _ _
  have hε₀1 : ε₀ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  set δ : ℝ := (ε₀ : ℝ) ^ 3 with hδ
  have hδ0 : 0 < δ := by have : (0 : ℝ) < ε₀ := by exact_mod_cast hε₀
                         positivity
  have hδ1 : δ ≤ 1 := by
    have h0 : (0 : ℝ) ≤ ε₀ := by exact_mod_cast hε₀.le
    have h1 : (ε₀ : ℝ) ≤ 1 := by exact_mod_cast hε₀1
    exact pow_le_one₀ h0 h1
  set r : ℝ≥0∞ := ENNReal.ofReal (10 / 33)
  set g : ℕ → ℝ≥0∞ := fun j => (((Nat.log2 j + 2) ^ e : ℕ) : ℝ≥0∞) with hg
  set W := phaseW e base C ε₀
  set α : ℕ → ℝ≥0∞ := fun n => phaseAlphaB e base (phaseState C ε₀ n)
  set Φ : HuberState → ℝ≥0∞ := fun s => ⨅ n, ⨅ (_ : PhaseAt C ε₀ n s), (W n + α n * g s.i)
  have hsuper : ∀ s, costOp (fun s x => (phaseBody base s).dist x) (fun s => (phaseBody base s).cost e) Φ s ≤ Φ s := by
    intro s
    refine le_iInf₂ fun n hn => ?_
    unfold costOp
    have hsC : 2 ≤ s.C := by rw [hn.1]; exact two_le_phaseC hC hε₀ n
    have hsε : 0 < s.ε := by rw [hn.2.1]; exact phaseEps_pos hC hε₀ n
    have hskε : s.k * s.ε = 23 / 5 := by rw [hn.2.1, hn.2.2.1]; exact phaseK_mul_eps hC hε₀ n
    have hsDP : (s.C : ℝ) * P ≤ 1 - δ := by rw [hn.1]; exact phaseC_drift hC hε₀ hε₀ε hε₀1 hP0 hCP n
    have hK := phaseBody_cost_le e base hmass s P δ hp hP0 hδ0 hδ1 hsC hsDP hsε hn.2.2.2
    rw [phaseAlphaB_congr hn, phaseBeta_congr hn] at hK
    have hS : ∑' x, (phaseBody base s).dist x * Sum.elim Φ (fun _ => 0) x ≤ r * W (n + 1) + α (n + 1) * phaseLam e ε₀ n := by
      rw [phaseBody_expect]
      have hterm : ∀ o, (huberWalk base s.C s.k s.size s.i).dist o * phaseVal s (Sum.elim Φ (fun _ => 0)) o ≤
          (huberWalk base s.C s.k s.size s.i).dist o * (r * W (n + 1) + α (n + 1) * phaseLam e ε₀ n) := by
        intro o
        cases o with
        | none => simp [phaseVal]
        | some j =>
          by_cases hk : s.k ≤ j
          · gcongr
            have hk0 : 0 < s.k := by
              by_contra h
              have : s.k * s.ε ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hsε.le
              linarith
            have hj1 : 1 ≤ j := by
              have : (0 : ℚ) < j := lt_of_lt_of_le hk0 hk
              exact_mod_cast this
            have hΦ : Φ (s.next j) ≤ W (n + 1) + α (n + 1) * g j :=
              iInf₂_le (f := fun n (_ : PhaseAt C ε₀ n (s.next j)) => W n + α n * g (s.next j).i) (n + 1)
                (hn.next j hj1)
            have hq1 : ENNReal.ofReal ((((1 / (1 + s.ε / 2) : ℚ) : ℝ)) ^ j) ≤ r :=
              ENNReal.ofReal_le_ofReal (phase_q_pow_le hsε hskε j hk)
            have hq2 : ENNReal.ofReal ((((1 / (1 + s.ε / 2) : ℚ) : ℝ)) ^ j) * g j ≤ phaseLam e ε₀ n := by
              have := qpow_log_le hsε hskε e j hk
              rw [hn.2.2.1] at this
              exact this
            simp only [phaseVal, Sum.elim_inl, Sum.elim_inr, mul_zero, add_zero]
            rw [(bernoulliPow_phase_true s.ε hsε.le j).1]
            calc ENNReal.ofReal ((((1 / (1 + s.ε / 2) : ℚ) : ℝ)) ^ j) * Φ (s.next j)
                ≤ ENNReal.ofReal ((((1 / (1 + s.ε / 2) : ℚ) : ℝ)) ^ j) * (W (n + 1) + α (n + 1) * g j) := by
                  gcongr
              _ = ENNReal.ofReal ((((1 / (1 + s.ε / 2) : ℚ) : ℝ)) ^ j) * W (n + 1) +
                    α (n + 1) * (ENNReal.ofReal ((((1 / (1 + s.ε / 2) : ℚ) : ℝ)) ^ j) * g j) := by ring
              _ ≤ r * W (n + 1) + α (n + 1) * phaseLam e ε₀ n := by gcongr
          · simp [huberWalk_dist_some base s.C s.k s.size s.i j hk]
      calc ∑' o, (huberWalk base s.C s.k s.size s.i).dist o * phaseVal s (Sum.elim Φ (fun _ => 0)) o
          ≤ ∑' o, (huberWalk base s.C s.k s.size s.i).dist o * (r * W (n + 1) + α (n + 1) * phaseLam e ε₀ n) :=
            tsum_le_tsum hterm
        _ = (huberWalk base s.C s.k s.size s.i).mass * (r * W (n + 1) + α (n + 1) * phaseLam e ε₀ n) := by
            rw [ENNReal.tsum_mul_right, mass]
        _ ≤ 1 * (r * W (n + 1) + α (n + 1) * phaseLam e ε₀ n) := by gcongr; exact mass_le_one _
        _ = _ := one_mul _
    calc (phaseBody base s).cost e + ∑' x, (phaseBody base s).dist x * Sum.elim Φ (fun _ => 0) x
        ≤ (α n * g s.i + phaseBeta e base δ (phaseState C ε₀ n)) +
            (r * W (n + 1) + α (n + 1) * phaseLam e ε₀ n) := add_le_add hK hS
      _ = W n + α n * g s.i := by
          rw [show W n = phaseW e base C ε₀ n from rfl, phaseW_succ]
          simp only [phaseGam, α]
          ring
  have h := iterCost_le_of_super _ _ Φ hsuper ⟨1, C, ε₀, 2.3 / (ε₀ / 2)⟩
  have h0 : PhaseAt C ε₀ 0 ⟨1, C, ε₀, 2.3 / (ε₀ / 2)⟩ := ⟨rfl, by simp [phaseEps], by simp [phaseK], le_rfl⟩
  have hcost : (huber base C ε).cost e = ⨆ N, iterCostAux (fun s x => (phaseBody base s).dist x)
      (fun s => (phaseBody base s).cost e) N ⟨1, C, ε₀, 2.3 / (ε₀ / 2)⟩ := by
    rw [← cost_iter]; rfl
  rw [hcost]
  refine h.trans ((iInf₂_le (f := fun n (_ : PhaseAt C ε₀ n ⟨1, C, ε₀, 2.3 / (ε₀ / 2)⟩) =>
    W n + α n * g 1) 0 h0).trans ?_)
  simp only [g, α, W]
  norm_num [Nat.log2]

/-! ### Polynomial bounds on the phase constants -/

theorem ratLen_const_le : ratLen (161 / 250 : ℚ) ≤ 413 ∧ ratLen (2.3 : ℚ) ≤ 35 ∧ ratLen (2 : ℚ) ≤ 3 ∧
    ratLen (1 : ℚ) ≤ 2 := by
  have h1 : (161 / 250 : ℚ) = ((161 : ℕ) : ℚ) / ((250 : ℕ) : ℚ) := by norm_num
  have h2 : (2.3 : ℚ) = ((23 : ℕ) : ℚ) / ((10 : ℕ) : ℚ) := by norm_num
  have h3 : (2 : ℚ) = ((2 : ℕ) : ℚ) := by norm_num
  have h4 : (1 : ℚ) = ((1 : ℕ) : ℚ) := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; refine (ratLen_div _ _).trans ?_
    have := ratLen_natCast_le 161; have := ratLen_natCast_le 250; omega
  · rw [h2]; refine (ratLen_div _ _).trans ?_
    have := ratLen_natCast_le 23; have := ratLen_natCast_le 10; omega
  · rw [h3]; exact ratLen_natCast_le 2
  · rw [h4]; exact ratLen_natCast_le 1

theorem ceil_le_ratHeight (k : ℚ) : ⌈k⌉₊ ≤ ratHeight k := by
  have h : k ≤ (k.num.natAbs : ℚ) := by
    rw [natAbs_num_eq]
    have : (1 : ℚ) ≤ k.den := by exact_mod_cast k.den_pos
    calc k ≤ |k| := le_abs_self k
      _ = |k| * 1 := (mul_one _).symm
      _ ≤ |k| * k.den := by gcongr
  exact (Nat.ceil_le.2 h).trans (by unfold ratHeight; omega)

section Sizes

variable {C ε : ℚ}

/-- **Bit sizes along the phases** grow polynomially: everything is at most `σ_t = 3000 (t+1)² (|C| + |ε|)`. -/
theorem phase_sizes (t : ℕ) :
    (phaseState C (min ε (161 / 250)) t).size ≤ 3000 * (t + 1) ^ 2 * (bitSize C + bitSize ε) ∧
      bitSize (1 / (1 + phaseEps (min ε (161 / 250)) t / 2)) ≤ 3000 * (t + 1) ^ 2 * (bitSize C + bitSize ε) ∧
      bitSize ((phaseC C (min ε (161 / 250)) t - 1) / phaseC C (min ε (161 / 250)) t) ≤
        3000 * (t + 1) ^ 2 * (bitSize C + bitSize ε) ∧
      Nat.log2 ⌈phaseK (min ε (161 / 250)) t⌉₊ ≤ 3000 * (t + 1) ^ 2 * (bitSize C + bitSize ε) := by
  set ε₀ := min ε (161 / 250) with hε₀
  set σ := 3000 * (t + 1) ^ 2 * (bitSize C + bitSize ε) with hσdef
  obtain ⟨c1, c2, c3, c4⟩ := ratLen_const_le
  have hbC : 2 ≤ bitSize C := by unfold bitSize; omega
  have hbε : 2 ≤ bitSize ε := by unfold bitSize; omega
  have hLC : ratLen C ≤ bitSize C := ratLen_le_bitSize C
  have hLε : ratLen ε₀ ≤ bitSize ε + 413 := by
    have h := ratLen_min_le ε (161 / 250); rw [← hε₀] at h
    have := ratLen_le_bitSize ε; omega
  have hLe : ∀ t, ratLen (phaseEps ε₀ t) ≤ bitSize ε + 415 + t := by
    intro t; have := ratLen_div ε₀ (2 ^ t); have := ratLen_two_pow t
    unfold phaseEps; omega
  have hLk : ratLen (phaseK ε₀ t) ≤ bitSize ε + 453 + t := by
    unfold phaseK
    have := ratLen_mul (2.3 / (ε₀ / 2)) (2 ^ t); have := ratLen_two_pow t
    have := ratLen_div (2.3 : ℚ) (ε₀ / 2); have := ratLen_div ε₀ 2
    omega
  have hLC' : ∀ t, ratLen (phaseC C ε₀ t) ≤ bitSize C + t * (bitSize ε + 420 + t) := by
    intro t
    induction t with
    | zero => simpa [phaseC] using hLC
    | succ t ih =>
      simp only [phaseC]
      have := ratLen_mul (phaseC C ε₀ t) (1 + phaseEps ε₀ t / 2)
      have := ratLen_add 1 (phaseEps ε₀ t / 2)
      have := ratLen_div (phaseEps ε₀ t) 2
      have := hLe t
      have h : t * (bitSize ε + 420 + t) + (bitSize ε + 420 + t) ≤ (t + 1) * (bitSize ε + 420 + (t + 1)) := by
        nlinarith
      omega
  have hσ : ∀ x : ℕ, x ≤ 4 * (bitSize C + t * (bitSize ε + 420 + t)) + 6 * (bitSize ε + 453 + t) + 40 → x ≤ σ := by
    intro x hx
    refine hx.trans ?_
    rw [hσdef]
    set bC := bitSize C
    set bε := bitSize ε
    have e1 : t * (bε + 420 + t) = t * bε + 420 * t + t * t := by ring
    have e2 : 3000 * (t + 1) ^ 2 * (bC + bε) = 3000 * (t * t * bC) + 6000 * (t * bC) + 3000 * bC +
        3000 * (t * t * bε) + 6000 * (t * bε) + 3000 * bε := by ring
    rw [e1, e2]
    have h1 : 2 * (t * t) ≤ t * t * bC := by nlinarith
    have h2 : 2 * t ≤ t * bC := by nlinarith
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hσ _ ?_
    simp only [HuberState.size, phaseState]
    have := bitSize_le_ratLen (phaseC C ε₀ t); have := bitSize_le_ratLen (phaseEps ε₀ t)
    have := bitSize_le_ratLen (phaseK ε₀ t); have := hLC' t; have := hLe t
    omega
  · refine hσ _ ?_
    have := bitSize_le_ratLen (1 / (1 + phaseEps ε₀ t / 2))
    have := ratLen_div 1 (1 + phaseEps ε₀ t / 2); have := ratLen_add 1 (phaseEps ε₀ t / 2)
    have := ratLen_div (phaseEps ε₀ t) 2; have := hLe t
    omega
  · refine hσ _ ?_
    have := bitSize_le_ratLen ((phaseC C ε₀ t - 1) / phaseC C ε₀ t)
    have := ratLen_div (phaseC C ε₀ t - 1) (phaseC C ε₀ t); have := ratLen_sub (phaseC C ε₀ t) 1
    have := hLC' t
    omega
  · refine hσ _ ?_
    have h1 := log2_mono (ceil_le_ratHeight (phaseK ε₀ t))
    have : Nat.log2 (ratHeight (phaseK ε₀ t)) < ratLen (phaseK ε₀ t) := by unfold ratLen; omega
    omega

end Sizes

section RealBounds

variable {C ε : ℚ} (hC : 2 ≤ C) (hε0 : 0 < ε) (hε1 : ε < 1)
include hC hε0 hε1

theorem eps0_ge : (ε : ℝ) / 2 ≤ ((min ε (161 / 250) : ℚ) : ℝ) := by
  have h1 : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have h0 : (0 : ℝ) < ε := by exact_mod_cast hε0
  push_cast
  rw [le_min_iff]; constructor <;> linarith

theorem phaseC_le_three (t : ℕ) : (phaseC C (min ε (161 / 250)) t : ℝ) ≤ 3 * C := by
  have hε₀ : 0 < min ε (161 / 250) := lt_min hε0 (by norm_num)
  have h1 := phaseC_exp_le hC hε₀ t
  have hx0 : (0 : ℝ) < (min ε (161 / 250) : ℚ) := by exact_mod_cast hε₀
  have hx1 : ((min ε (161 / 250) : ℚ) : ℝ) ≤ 1 := by
    have : min ε (161 / 250) ≤ (1 : ℚ) := (min_le_right _ _).trans (by norm_num)
    exact_mod_cast this
  have hexp : Real.exp ((min ε (161 / 250) : ℚ) : ℝ) ≤ 3 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := ((min ε (161 / 250) : ℚ) : ℝ)) (by rw [abs_of_pos hx0]; exact hx1)
    have := (abs_le.1 this).2
    nlinarith
  have he : 1 ≤ Real.exp (phaseEps (min ε (161 / 250)) t : ℝ) :=
    Real.one_le_exp (by exact_mod_cast (phaseEps_pos hC hε₀ t).le)
  have hc : (0 : ℝ) ≤ phaseC C (min ε (161 / 250)) t := by
    exact_mod_cast (by linarith [two_le_phaseC hC hε₀ t] : (0 : ℚ) ≤ _)
  have hC0 : (0 : ℝ) ≤ C := by exact_mod_cast (by linarith : (0 : ℚ) ≤ C)
  nlinarith

theorem phase_ceil_le (t : ℕ) : (⌈phaseK (min ε (161 / 250)) t⌉₊ : ℝ) + 1 ≤ 12 * 2 ^ t / ε := by
  have hε₀ : 0 < min ε (161 / 250) := lt_min hε0 (by norm_num)
  have h0 : (0 : ℝ) < ε := by exact_mod_cast hε0
  have h1 : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hge := eps0_ge hC hε0 hε1
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((min ε (161 / 250) : ℚ) : ℝ) := ⟨_, rfl⟩
  rw [← hx] at hge
  have hx0 : 0 < x := by rw [hx]; exact Rat.cast_pos.2 hε₀
  have hk0 : (0 : ℚ) ≤ phaseK (min ε (161 / 250)) t := by unfold phaseK; positivity
  have hceil : (⌈phaseK (min ε (161 / 250)) t⌉₊ : ℝ) < (phaseK (min ε (161 / 250)) t : ℝ) + 1 := by
    exact_mod_cast Nat.ceil_lt_add_one hk0
  have hk : (phaseK (min ε (161 / 250)) t : ℝ) = 4.6 * 2 ^ t / x := by
    simp only [phaseK, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    rw [← hx, show ((2.3 : ℚ) : ℝ) = 2.3 by norm_num]
    field_simp; norm_num
  have h2t : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have hkb : 4.6 * 2 ^ t / x ≤ 9.2 * 2 ^ t / ε := by
    rw [div_le_div_iff₀ hx0 h0]
    nlinarith [mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 2 ^ t)]
  have h2 : (2 : ℝ) ≤ 2 * 2 ^ t / ε := by
    rw [le_div_iff₀ h0]; nlinarith
  have h3 : 9.2 * 2 ^ t / ε + 2 * 2 ^ t / ε ≤ 12 * 2 ^ t / (ε : ℝ) := by
    rw [← add_div]; gcongr; linarith
  linarith

theorem phase_Iq_le (t : ℕ) :
    (1 - ENNReal.ofReal (((1 / (1 + phaseEps (min ε (161 / 250)) t / 2) : ℚ) : ℝ)))⁻¹ ≤
      5 * 2 ^ t * ENNReal.ofReal (C / ε) := by
  have hε₀ : 0 < min ε (161 / 250) := lt_min hε0 (by norm_num)
  have h0 : (0 : ℝ) < ε := by exact_mod_cast hε0
  have hε1' : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast (by linarith : (1 : ℚ) ≤ C)
  have hge := eps0_ge hC hε0 hε1
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ((min ε (161 / 250) : ℚ) : ℝ) := ⟨_, rfl⟩
  rw [← hy] at hge
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (phaseEps (min ε (161 / 250)) t : ℝ) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact Rat.cast_pos.2 (phaseEps_pos hC hε₀ t)
  have hxy : x = y / 2 ^ t := by
    rw [hx, hy]; simp only [phaseEps, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
  have hq : (((1 / (1 + phaseEps (min ε (161 / 250)) t / 2) : ℚ) : ℝ)) = 1 / (1 + x / 2) := by
    rw [hx]; push_cast; ring
  rw [hq]
  have hq1 : 1 / (1 + x / 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hsub : 1 - ENNReal.ofReal (1 / (1 + x / 2)) = ENNReal.ofReal (1 - 1 / (1 + x / 2)) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  rw [hsub, ← ENNReal.ofReal_inv_of_pos (by linarith)]
  have hxne : x ≠ 0 := hx0.ne'
  have hval : (1 - 1 / (1 + x / 2))⁻¹ = 1 + 2 / x := by
    have h1 : (1 : ℝ) + x / 2 ≠ 0 := by positivity
    have h2 : (2 : ℝ) + x ≠ 0 := by positivity
    have e1 : 1 - 1 / (1 + x / 2) = x / (2 + x) := by field_simp; ring
    rw [e1, inv_div, add_div, div_self hxne, add_comm]
  rw [hval]
  have h2t : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
  have hy0 : 0 < y := by linarith
  have h1 : 2 / x ≤ 4 * 2 ^ t / ε := by
    rw [hxy, div_div_eq_mul_div, div_le_div_iff₀ hy0 h0]
    nlinarith [mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 2 ^ t)]
  have h2 : 1 ≤ 2 ^ t / (ε : ℝ) := by
    rw [le_div_iff₀ h0]; linarith
  have h3 : 5 * 2 ^ t / (ε : ℝ) ≤ 5 * 2 ^ t * (C / ε) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by nlinarith) h0.le
  have h4 : 1 + 4 * 2 ^ t / (ε : ℝ) ≤ 5 * 2 ^ t / ε := by
    have : 5 * 2 ^ t / (ε : ℝ) = 2 ^ t / ε + 4 * 2 ^ t / ε := by ring
    linarith
  have hb : 1 + 2 / x ≤ 5 * 2 ^ t * (C / ε) := by linarith
  refine (ENNReal.ofReal_le_ofReal hb).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num)]
  norm_num

theorem phase_F_le (t : ℕ) :
    ENNReal.ofReal (8 * ((phaseState C (min ε (161 / 250)) t).C : ℝ) *
        (⌈(phaseState C (min ε (161 / 250)) t).k⌉₊ + 1) / ((((min ε (161 / 250) : ℚ) : ℝ)) ^ 3) ^ 2) ≤
      18432 * 2 ^ t * ENNReal.ofReal (C / ε) ^ 7 := by
  have hε₀ : 0 < min ε (161 / 250) := lt_min hε0 (by norm_num)
  have h0 : (0 : ℝ) < ε := by exact_mod_cast hε0
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast (by linarith : (1 : ℚ) ≤ C)
  have hge := eps0_ge hC hε0 hε1
  have hCt := phaseC_le_three hC hε0 hε1 t
  have hm := phase_ceil_le hC hε0 hε1 t
  simp only [phaseState]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((min ε (161 / 250) : ℚ) : ℝ) := ⟨_, rfl⟩
  rw [← hx] at hge ⊢
  have hx0 : 0 < x := by rw [hx]; exact Rat.cast_pos.2 hε₀
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = (⌈phaseK (min ε (161 / 250)) t⌉₊ : ℝ) := ⟨_, rfl⟩
  rw [← hmdef] at hm ⊢
  have hct0 : (0 : ℝ) ≤ phaseC C (min ε (161 / 250)) t := by
    have := two_le_phaseC hC hε₀ t
    exact_mod_cast (by linarith : (0 : ℚ) ≤ _)
  have hx6 : (ε : ℝ) ^ 6 / 64 ≤ (x ^ 3) ^ 2 := by
    rw [← pow_mul]
    calc (ε : ℝ) ^ 6 / 64 = (ε / 2) ^ 6 := by ring
      _ ≤ x ^ (3 * 2) := by gcongr
  have hb : 8 * (phaseC C (min ε (161 / 250)) t : ℝ) * (m + 1) / (x ^ 3) ^ 2 ≤ 18432 * 2 ^ t * (C / ε) ^ 7 := by
    rw [div_le_iff₀ (pow_pos (pow_pos hx0 3) 2)]
    have hC7 : (C : ℝ) ≤ C ^ 7 := le_self_pow₀ hC1 (by norm_num)
    have hε7 : (C : ℝ) ^ 7 = (C / ε) ^ 7 * ε ^ 7 := by field_simp
    have hm0 : 0 ≤ m + 1 := by rw [hmdef]; positivity
    calc 8 * (phaseC C (min ε (161 / 250)) t : ℝ) * (m + 1) ≤ 8 * (3 * C) * (12 * 2 ^ t / ε) := by gcongr
      _ = 288 * 2 ^ t * C / ε := by ring
      _ ≤ 288 * 2 ^ t * C ^ 7 / ε := by gcongr
      _ = 18432 * 2 ^ t * (C / ε) ^ 7 * (ε ^ 6 / 64) := by rw [hε7]; field_simp; ring
      _ ≤ 18432 * 2 ^ t * (C / ε) ^ 7 * (x ^ 3) ^ 2 := by gcongr
  refine (ENNReal.ofReal_le_ofReal hb).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_pow (by positivity)]
  norm_num

end RealBounds


/-- The polynomial size factor of phase `t`: `A_t = (2 σ_{t+1} + 2)^{e+1}`. -/
def phaseA (e : ℕ) (C ε : ℚ) (t : ℕ) : ℕ := (2 * (3000 * (t + 2) ^ 2 * (bitSize C + bitSize ε)) + 2) ^ (e + 1)

section Gamma

variable {C ε : ℚ} (hC : 2 ≤ C) (hε0 : 0 < ε) (hε1 : ε < 1)
include hC hε0 hε1

theorem geometric_cost_phase (e t : ℕ) :
    (geometric ((phaseC C (min ε (161 / 250)) t - 1) / phaseC C (min ε (161 / 250)) t)).cost e ≤
      8 * (phaseA e C ε t : ℝ≥0∞) + halfSum e := by
  have hε₀ : 0 < min ε (161 / 250) := lt_min hε0 (by norm_num)
  have hs := (phase_sizes (C := C) (ε := ε) t).2.2.1
  set D := phaseC C (min ε (161 / 250)) t
  have hD : 2 ≤ D := two_le_phaseC hC hε₀ t
  have ha2 : 1 / 2 ≤ (D - 1) / D := by rw [le_div_iff₀ (by linarith)]; linarith
  have ha1 : (D - 1) / D ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  refine (geometric_cost e _ ha2 ha1).trans ?_
  have hn : (bitSize ((D - 1) / D) + 1) ^ (e + 1) ≤ phaseA e C ε t := by
    unfold phaseA
    have : 3000 * (t + 1) ^ 2 * (bitSize C + bitSize ε) ≤ 3000 * (t + 2) ^ 2 * (bitSize C + bitSize ε) := by
      gcongr; omega
    exact Nat.pow_le_pow_left (by omega) _
  have hn' : (((bitSize ((D - 1) / D) + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) ≤ (phaseA e C ε t : ℝ≥0∞) := by
    exact_mod_cast hn
  refine add_le_add ?_ le_rfl
  calc (2 : ℝ≥0∞) * (4 * ((((bitSize ((D - 1) / D) + 1) ^ (e + 1) : ℕ) : ℝ≥0∞)))
    _ ≤ 2 * (4 * (phaseA e C ε t : ℝ≥0∞)) := by gcongr
    _ = 8 * (phaseA e C ε t : ℝ≥0∞) := by ring

theorem geometric_cost_phase_succ (e t : ℕ) :
    (geometric ((phaseC C (min ε (161 / 250)) (t + 1) - 1) / phaseC C (min ε (161 / 250)) (t + 1))).cost e ≤
      8 * (phaseA e C ε t : ℝ≥0∞) + halfSum e := by
  have hε₀ : 0 < min ε (161 / 250) := lt_min hε0 (by norm_num)
  have hs := (phase_sizes (C := C) (ε := ε) (t + 1)).2.2.1
  set D := phaseC C (min ε (161 / 250)) (t + 1)
  have hD : 2 ≤ D := two_le_phaseC hC hε₀ (t + 1)
  have ha2 : 1 / 2 ≤ (D - 1) / D := by rw [le_div_iff₀ (by linarith)]; linarith
  have ha1 : (D - 1) / D ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  refine (geometric_cost e _ ha2 ha1).trans ?_
  have hn : (bitSize ((D - 1) / D) + 1) ^ (e + 1) ≤ phaseA e C ε t := by
    unfold phaseA
    have : 3000 * (t + 1 + 1) ^ 2 * (bitSize C + bitSize ε) = 3000 * (t + 2) ^ 2 * (bitSize C + bitSize ε) := by
      ring_nf
    exact Nat.pow_le_pow_left (by omega) _
  have hn' : (((bitSize ((D - 1) / D) + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) ≤ (phaseA e C ε t : ℝ≥0∞) := by
    exact_mod_cast hn
  refine add_le_add ?_ le_rfl
  calc (2 : ℝ≥0∞) * (4 * ((((bitSize ((D - 1) / D) + 1) ^ (e + 1) : ℕ) : ℝ≥0∞)))
    _ ≤ 2 * (4 * (phaseA e C ε t : ℝ≥0∞)) := by gcongr
    _ = 8 * (phaseA e C ε t : ℝ≥0∞) := by ring

/-- **Per-phase constant**: `γ_t ≤ 10⁶ (b + 1) 2^t M_t³` with `M_t = (S_e + 1) A_t (C/ε)^7`. -/
theorem phaseGam_le (e : ℕ) (base : Rand Bool) (t : ℕ) :
    phaseGam e base C (min ε (161 / 250)) t ≤
      1000000 * (base.cost e + 1) * 2 ^ t *
        ((halfSum e + 1) * (phaseA e C ε t : ℝ≥0∞) * ENNReal.ofReal (C / ε) ^ 7) ^ 3 := by
  set b := base.cost e
  set H := halfSum e
  set N := H + 1
  set A : ℝ≥0∞ := (phaseA e C ε t : ℝ≥0∞)
  set Q := ENNReal.ofReal (C / ε)
  set R : ℝ≥0∞ := 2 ^ t
  set M := N * A * Q ^ 7
  -- basic facts
  have hA1 : 1 ≤ A := by
    simp only [A, phaseA]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hQ1 : 1 ≤ Q := by
    simp only [Q]; rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
    have h0 : (0 : ℝ) < ε := by exact_mod_cast hε0
    have h1 : (ε : ℝ) < 1 := by exact_mod_cast hε1
    have h2 : (2 : ℝ) ≤ C := by exact_mod_cast hC
    rw [le_div_iff₀ h0]; linarith
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hN1 : 1 ≤ N := le_add_self
  have hHN : H ≤ N := le_self_add
  have hQ7 : 1 ≤ Q ^ 7 := one_le_pow₀ hQ1
  have hAM : A ≤ M := by
    calc A = 1 * A * 1 := by ring
      _ ≤ N * A * Q ^ 7 := by gcongr
  have hNM : N ≤ M := by
    calc N = N * 1 * 1 := by ring
      _ ≤ N * A * Q ^ 7 := by gcongr
  have hHM : H ≤ M := hHN.trans hNM
  have hQ7M : Q ^ 7 ≤ M := by
    calc Q ^ 7 = 1 * 1 * Q ^ 7 := by ring
      _ ≤ N * A * Q ^ 7 := by gcongr
  have hQM : Q ≤ M := (le_self_pow₀ hQ1 (by norm_num)).trans hQ7M
  have hHAM : H * A ≤ M := by
    calc H * A = H * A * 1 := by ring
      _ ≤ N * A * Q ^ 7 := by gcongr
  have hM1 : 1 ≤ M := hN1.trans hNM
  -- the ingredients
  obtain ⟨s1, s2, _, s4⟩ := phase_sizes (C := C) (ε := ε) t
  have s1' := (phase_sizes (C := C) (ε := ε) (t + 1)).1
  have hσ : 3000 * (t + 1) ^ 2 * (bitSize C + bitSize ε) ≤ 3000 * (t + 2) ^ 2 * (bitSize C + bitSize ε) := by
    gcongr; omega
  have hσ' : 3000 * (t + 1 + 1) ^ 2 * (bitSize C + bitSize ε) = 3000 * (t + 2) ^ 2 * (bitSize C + bitSize ε) := by
    ring_nf
  have n2 : (((phaseState C (min ε (161 / 250)) (t + 1)).size + 1) ^ e : ℕ) ≤ phaseA e C ε t := by
    unfold phaseA
    calc ((phaseState C (min ε (161 / 250)) (t + 1)).size + 1) ^ e ≤ ((phaseState C (min ε (161 / 250)) (t + 1)).size + 1) ^ (e + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have n1 : (((phaseState C (min ε (161 / 250)) t).size + 1) ^ e : ℕ) ≤ phaseA e C ε t := by
    unfold phaseA
    calc ((phaseState C (min ε (161 / 250)) t).size + 1) ^ e ≤ ((phaseState C (min ε (161 / 250)) t).size + 1) ^ (e + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have n3 : (((phaseState C (min ε (161 / 250)) t).size + Nat.log2 ⌈(phaseState C (min ε (161 / 250)) t).k⌉₊ + 1) ^ e : ℕ) ≤ phaseA e C ε t := by
    unfold phaseA
    calc ((phaseState C (min ε (161 / 250)) t).size + Nat.log2 ⌈(phaseState C (min ε (161 / 250)) t).k⌉₊ + 1) ^ e
        ≤ ((phaseState C (min ε (161 / 250)) t).size + Nat.log2 ⌈(phaseState C (min ε (161 / 250)) t).k⌉₊ + 1) ^ (e + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left (by simp only [phaseState] at s1 ⊢; omega) _
  have n4 : (4 * (bitSize (1 / (1 + (phaseState C (min ε (161 / 250)) t).ε / 2)) + 1) ^ (e + 1) : ℕ) ≤ 4 * phaseA e C ε t := by
    unfold phaseA; exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by simp only [phaseState]; omega) _)
  have n5 : ((Nat.log2 ⌈(phaseState C (min ε (161 / 250)) t).k⌉₊ + 2) ^ e : ℕ) ≤ phaseA e C ε t := by
    unfold phaseA
    calc (Nat.log2 ⌈(phaseState C (min ε (161 / 250)) t).k⌉₊ + 2) ^ e ≤ (Nat.log2 ⌈(phaseState C (min ε (161 / 250)) t).k⌉₊ + 2) ^ (e + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left (by simp only [phaseState]; omega) _
  have n5' : ((Nat.log2 ⌈phaseK (min ε (161 / 250)) t⌉₊ + 2) ^ e : ℕ) ≤ phaseA e C ε t := n5
  have hIq : (1 - ENNReal.ofReal (((1 / (1 + (phaseState C (min ε (161 / 250)) t).ε / 2) : ℚ) : ℝ)))⁻¹ ≤ 5 * R * Q :=
    phase_Iq_le hC hε0 hε1 t
  have hIq' : (1 - ENNReal.ofReal (((1 / (1 + (phaseState C (min ε (161 / 250)) (t + 1)).ε / 2) : ℚ) : ℝ)))⁻¹ ≤ 10 * R * Q := by
    refine (phase_Iq_le hC hε0 hε1 (t + 1)).trans_eq ?_
    simp only [R, pow_succ]; ring
  have hF := phase_F_le hC hε0 hε1 t
  have hcg := geometric_cost_phase hC hε0 hε1 e t
  have hcg' := geometric_cost_phase_succ hC hε0 hε1 e t
  have s2' := (phase_sizes (C := C) (ε := ε) (t + 1)).2.1
  have n4' : (4 * (bitSize (1 / (1 + (phaseState C (min ε (161 / 250)) (t + 1)).ε / 2)) + 1) ^ (e + 1) : ℕ) ≤
      4 * phaseA e C ε t := by
    unfold phaseA; exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by simp only [phaseState] at s2' ⊢; omega) _)
  have hA2e : (2 : ℝ≥0∞) ^ e ≤ A := by
    have : 2 ^ e ≤ phaseA e C ε t := by
      unfold phaseA
      calc 2 ^ e ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
    show _ ≤ (phaseA e C ε t : ℝ≥0∞); exact_mod_cast this
  have s4' := (phase_sizes (C := C) (ε := ε) (t + 1)).2.2.2
  have n6 : (((phaseState C (min ε (161 / 250)) (t + 1)).size +
      Nat.log2 ⌈(phaseState C (min ε (161 / 250)) (t + 1)).k⌉₊ + 1) ^ e : ℕ) ≤ phaseA e C ε t := by
    unfold phaseA
    calc ((phaseState C (min ε (161 / 250)) (t + 1)).size +
          Nat.log2 ⌈(phaseState C (min ε (161 / 250)) (t + 1)).k⌉₊ + 1) ^ e
        ≤ ((phaseState C (min ε (161 / 250)) (t + 1)).size +
          Nat.log2 ⌈(phaseState C (min ε (161 / 250)) (t + 1)).k⌉₊ + 1) ^ (e + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := Nat.pow_le_pow_left (by simp only [phaseState] at s1' s4' ⊢; omega) _
  -- assemble
  have hγ : phaseGam e base C (min ε (161 / 250)) t ≤
      2 * A * (b + (8 * A + H)) + (A + 2 * A * (b + (8 * A + H))) * (18432 * R * Q ^ 7) +
        A * (2 * (4 * A) + A) * (5 * R * Q) * (H * A) +
        (A + A * (2 * (4 * A) + A) * (10 * R * Q) * H + 2 * A * (b + (8 * A + H))) * (2 * H * A) := by
    have c2' : ((4 * (bitSize (1 / (1 + (phaseState C (min ε (161 / 250)) (t + 1)).ε / 2)) + 1) ^ (e + 1) : ℕ) :
        ℝ≥0∞) ≤ 4 * A := by
      show _ ≤ 4 * (phaseA e C ε t : ℝ≥0∞); exact_mod_cast n4'
    have c6 : ((((phaseState C (min ε (161 / 250)) (t + 1)).size +
        Nat.log2 ⌈(phaseState C (min ε (161 / 250)) (t + 1)).k⌉₊ + 1) ^ e : ℕ) : ℝ≥0∞) ≤ A := by
      show _ ≤ (phaseA e C ε t : ℝ≥0∞); exact_mod_cast n6
    have c1 : ((((phaseState C (min ε (161 / 250)) t).size + Nat.log2 ⌈(phaseState C (min ε (161 / 250)) t).k⌉₊ + 1) ^ e : ℕ) : ℝ≥0∞) ≤ A := by
      show _ ≤ (phaseA e C ε t : ℝ≥0∞); exact_mod_cast n3
    have c2 : ((4 * (bitSize (1 / (1 + (phaseState C (min ε (161 / 250)) t).ε / 2)) + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) ≤ 4 * A := by
      show _ ≤ 4 * (phaseA e C ε t : ℝ≥0∞); exact_mod_cast n4
    have c3 : (((Nat.log2 ⌈(phaseState C (min ε (161 / 250)) t).k⌉₊ + 2) ^ e : ℕ) : ℝ≥0∞) ≤ A := by
      show _ ≤ (phaseA e C ε t : ℝ≥0∞); exact_mod_cast n5
    have c3' : (((Nat.log2 ⌈phaseK (min ε (161 / 250)) t⌉₊ + 2) ^ e : ℕ) : ℝ≥0∞) ≤ A := by
      show _ ≤ (phaseA e C ε t : ℝ≥0∞); exact_mod_cast n5'
    have c4 : ((((phaseState C (min ε (161 / 250)) (t + 1)).size + 1) ^ e : ℕ) : ℝ≥0∞) ≤ A := by
      show _ ≤ (phaseA e C ε t : ℝ≥0∞); exact_mod_cast n2
    have c5 : ((((phaseState C (min ε (161 / 250)) t).size + 1) ^ e : ℕ) : ℝ≥0∞) ≤ A := by
      show _ ≤ (phaseA e C ε t : ℝ≥0∞); exact_mod_cast n1
    unfold phaseGam phaseBeta phaseAlphaB phaseAlpha phaseLam
    have e1 : (phaseState C (min ε (161 / 250)) t).C = phaseC C (min ε (161 / 250)) t := rfl
    have e2 : (phaseState C (min ε (161 / 250)) (t + 1)).C = phaseC C (min ε (161 / 250)) (t + 1) := rfl
    rw [e1, e2]
    gcongr <;> first | assumption | exact hF | skip
  refine hγ.trans ?_
  -- dominate every term by `R M³`, linearly in `b`
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
  have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM1
  have hRM3 : 1 ≤ R * M ^ 3 := one_le_mul hR1 hM3
  have hAQ : A * Q ≤ M := by
    calc A * Q ≤ 1 * A * Q ^ 7 := by rw [one_mul]; gcongr; exact le_self_pow₀ hQ1 (by norm_num)
      _ ≤ N * A * Q ^ 7 := by gcongr
  have hMM : ∀ x : ℝ≥0∞, x ≤ M → x ≤ M ^ 3 := fun x hx => hx.trans (le_self_pow₀ hM1 (by norm_num))
  have hRM : ∀ x : ℝ≥0∞, x ≤ M ^ 3 → x ≤ R * M ^ 3 := fun x hx => hx.trans (le_mul_of_one_le_left' hR1)
  have u1 : 2 * A * (8 * A + H) ≤ 18 * (R * M ^ 3) := by
    calc 2 * A * (8 * A + H) ≤ 2 * M * (8 * M + M) := by gcongr
      _ = 18 * (M ^ 2 * 1) := by ring
      _ ≤ 18 * (M ^ 2 * M) := by gcongr
      _ = 18 * (M ^ 3) := by ring
      _ ≤ 18 * (R * M ^ 3) := by gcongr; exact le_mul_of_one_le_left' hR1
  have u2 : (A + 2 * A * (8 * A + H)) * (18432 * R * Q ^ 7) ≤ 18432 * 19 * (R * M ^ 3) := by
    calc (A + 2 * A * (8 * A + H)) * (18432 * R * Q ^ 7) ≤ (M + 2 * M * (8 * M + M)) * (18432 * R * M) := by
          gcongr
      _ = 18432 * R * (M ^ 2 + 18 * M ^ 3) := by ring
      _ ≤ 18432 * R * (M ^ 3 + 18 * M ^ 3) := by
          have : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM1 (by norm_num)
          gcongr
      _ = 18432 * 19 * (R * M ^ 3) := by ring
  have u3 : 2 * A * (18432 * R * Q ^ 7) ≤ 2 * 18432 * (R * M ^ 3) := by
    calc 2 * A * (18432 * R * Q ^ 7) = 2 * 18432 * R * (A * Q ^ 7) := by ring
      _ ≤ 2 * 18432 * R * (N * A * Q ^ 7) := by gcongr; exact le_mul_of_one_le_left' hN1
      _ = 2 * 18432 * (R * M) := by ring
      _ ≤ 2 * 18432 * (R * M ^ 3) := by gcongr; exact le_self_pow₀ hM1 (by norm_num)
  have hAH : A * H ≤ M := by rw [mul_comm]; exact hHAM
  have u4 : A * (2 * (4 * A) + A) * (5 * R * Q) * (H * A) ≤ 45 * (R * M ^ 3) := by
    calc A * (2 * (4 * A) + A) * (5 * R * Q) * (H * A) = 45 * R * (A * Q) * A * (H * A) := by ring
      _ ≤ 45 * R * M * M * M := by gcongr
      _ = 45 * (R * M ^ 3) := by ring
  have u5 : (A + A * (2 * (4 * A) + A) * (10 * R * Q) * H) * (2 * H * A) ≤ 182 * (R * M ^ 3) := by
    calc (A + A * (2 * (4 * A) + A) * (10 * R * Q) * H) * (2 * H * A)
        = 2 * (A * (H * A)) + 180 * R * ((A * Q) * (A * H) * (H * A)) := by ring
      _ ≤ 2 * (M * M) + 180 * R * (M * M * M) := by gcongr
      _ = 2 * (1 * (M ^ 2 * 1)) + 180 * (R * M ^ 3) := by ring
      _ ≤ 2 * (R * (M ^ 2 * M)) + 180 * (R * M ^ 3) := by gcongr
      _ = 182 * (R * M ^ 3) := by ring
  have tb : 2 * A + 2 * A * (18432 * R * Q ^ 7) ≤ 40000 * (R * M ^ 3) := by
    have : 2 * A ≤ 2 * (R * M ^ 3) := by gcongr; exact hRM _ (hMM _ hAM)
    calc 2 * A + 2 * A * (18432 * R * Q ^ 7) ≤ 2 * (R * M ^ 3) + 2 * 18432 * (R * M ^ 3) := add_le_add this u3
      _ = 36866 * (R * M ^ 3) := by ring
      _ ≤ 40000 * (R * M ^ 3) := by gcongr; norm_num
  have u7 : 2 * A * (2 * H * A) ≤ 4 * (R * M ^ 3) := by
    calc 2 * A * (2 * H * A) = 4 * (A * (H * A)) := by ring
      _ ≤ 4 * (M * M) := by gcongr
      _ = 4 * (M ^ 2 * 1) := by ring
      _ ≤ 4 * (M ^ 2 * M) := by gcongr
      _ = 4 * (1 * M ^ 3) := by ring
      _ ≤ 4 * (R * M ^ 3) := by gcongr
  have u8 : 2 * A * (8 * A + H) * (2 * H * A) ≤ 36 * (R * M ^ 3) := by
    calc 2 * A * (8 * A + H) * (2 * H * A) = 4 * (A * (8 * A + H) * (H * A)) := by ring
      _ ≤ 4 * (M * (8 * M + M) * M) := by gcongr
      _ = 36 * (1 * M ^ 3) := by ring
      _ ≤ 36 * (R * M ^ 3) := by gcongr
  calc 2 * A * (b + (8 * A + H)) + (A + 2 * A * (b + (8 * A + H))) * (18432 * R * Q ^ 7) +
        A * (2 * (4 * A) + A) * (5 * R * Q) * (H * A) +
        (A + A * (2 * (4 * A) + A) * (10 * R * Q) * H + 2 * A * (b + (8 * A + H))) * (2 * H * A)
      = b * (2 * A + 2 * A * (18432 * R * Q ^ 7) + 2 * A * (2 * H * A)) + (2 * A * (8 * A + H) +
          (A + 2 * A * (8 * A + H)) * (18432 * R * Q ^ 7) + A * (2 * (4 * A) + A) * (5 * R * Q) * (H * A) +
          (A + A * (2 * (4 * A) + A) * (10 * R * Q) * H) * (2 * H * A) + 2 * A * (8 * A + H) * (2 * H * A)) := by
        ring
    _ ≤ b * (40000 * (R * M ^ 3) + 4 * (R * M ^ 3)) + (18 * (R * M ^ 3) + 18432 * 19 * (R * M ^ 3) +
          45 * (R * M ^ 3) + 182 * (R * M ^ 3) + 36 * (R * M ^ 3)) := by gcongr
    _ ≤ (b + 1) * (1000000 * (R * M ^ 3)) := by
        have h1 : b * (40000 * (R * M ^ 3) + 4 * (R * M ^ 3)) ≤ b * (1000000 * (R * M ^ 3)) := by
          rw [← add_mul]; gcongr; norm_num
        have h2 : 18 * (R * M ^ 3) + 18432 * 19 * (R * M ^ 3) + 45 * (R * M ^ 3) + 182 * (R * M ^ 3) +
            36 * (R * M ^ 3) ≤ 1 * (1000000 * (R * M ^ 3)) := by
          rw [one_mul, ← add_mul, ← add_mul, ← add_mul, ← add_mul]; gcongr; norm_num
        calc _ ≤ b * (1000000 * (R * M ^ 3)) + 1 * (1000000 * (R * M ^ 3)) := add_le_add h1 h2
          _ = _ := by ring
    _ = 1000000 * (b + 1) * R * M ^ 3 := by ring

end Gamma

/-! ### Summing over the phases -/

theorem tsum_phase_poly_ne_top (d : ℕ) :
    ∑' t : ℕ, ENNReal.ofReal (10 / 33) ^ t * 2 ^ t * (((t + 2) ^ d : ℕ) : ℝ≥0∞) ≠ ⊤ := by
  set ρ : ℝ := 20 / 33
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) d (r := ρ) (by norm_num [ρ])
  have h2 := ((summable_nat_add_iff 2).2 h).mul_left (ρ⁻¹ ^ 2)
  have heq : ∀ t : ℕ, ENNReal.ofReal (10 / 33) ^ t * 2 ^ t * (((t + 2) ^ d : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal (ρ⁻¹ ^ 2 * (((t + 2 : ℕ) : ℝ) ^ d * ρ ^ (t + 2))) := by
    intro t
    have hρ0 : ρ ≠ 0 := by norm_num [ρ]
    have h1 : ρ⁻¹ ^ 2 * (((t + 2 : ℕ) : ℝ) ^ d * ρ ^ (t + 2)) = ρ ^ t * (((t + 2 : ℕ) : ℝ) ^ d) := by
      rw [pow_add]; field_simp
    have h2 : ρ ^ t = (10 / 33) ^ t * 2 ^ t := by rw [show ρ = 10 / 33 * 2 by norm_num [ρ], mul_pow]
    have : ρ⁻¹ ^ 2 * (((t + 2 : ℕ) : ℝ) ^ d * ρ ^ (t + 2)) = (10 / 33) ^ t * 2 ^ t * (((t + 2) ^ d : ℕ) : ℝ) := by
      rw [h1, h2]; push_cast; ring
    rw [this, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_natCast]
    norm_num
  simp_rw [heq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => by positivity) h2]
  exact ENNReal.ofReal_ne_top

theorem phaseA_le (e : ℕ) (C ε : ℚ) (t : ℕ) :
    phaseA e C ε t ≤ 6002 ^ (e + 1) * (t + 2) ^ (2 * e + 2) * (bitSize C + bitSize ε) ^ (e + 1) := by
  unfold phaseA
  have hY : 1 ≤ bitSize C + bitSize ε := by unfold bitSize; omega
  have ht : 1 ≤ (t + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  calc (2 * (3000 * (t + 2) ^ 2 * (bitSize C + bitSize ε)) + 2) ^ (e + 1)
      ≤ (6002 * ((t + 2) ^ 2 * (bitSize C + bitSize ε))) ^ (e + 1) := by
        refine Nat.pow_le_pow_left ?_ _
        have : 1 ≤ (t + 2) ^ 2 * (bitSize C + bitSize ε) := Nat.one_le_iff_ne_zero.2 (by positivity)
        nlinarith
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]; ring_nf

/-- **Huber's theorem, cost.** For every size exponent `e` there is a constant `K` such that Huber's factory costs at
most `K ((C/ε)·(|C| + |ε|))^K (cost(base) + 1)` in expectation. This is polynomial, not Huber's sharp `9.5 C/ε` coin
count: the walk's drift is only bounded below by `ε₀³/(3C)`, and the declared work also grows with the phase. -/
theorem huber_cost (e : ℕ) : ∃ K : ℕ, ∀ (base : Rand Bool) (p : ℝ≥0∞), base.dist true = p → base.mass = 1 →
    ∀ (C ε : ℚ), 2 ≤ C → 0 < ε → ε < 1 → ENNReal.ofReal C * p ≤ ENNReal.ofReal (1 - ε) →
      (huber base C ε).cost e ≤
        K * (ENNReal.ofReal (C / ε) * ((bitSize C + bitSize ε : ℕ) : ℝ≥0∞)) ^ K * (base.cost e + 1) := by
  obtain ⟨NH, hNH⟩ := ENNReal.exists_nat_gt (ENNReal.add_ne_top.2 ⟨halfSum_ne_top e, ENNReal.one_ne_top⟩)
  obtain ⟨NS, hNS⟩ := ENNReal.exists_nat_gt (tsum_phase_poly_ne_top (6 * e + 6))
  set K₁ : ℕ := 1000000 * NH ^ 3 * 6002 ^ (3 * e + 3) * NS
  set K₂ : ℕ := 46 * 2 ^ e * NH ^ 2 * 6002 ^ (2 * e + 2) * 4 ^ (2 * e + 2)
  set K₃ : ℕ := 20 * 2 ^ e * NH * 6002 ^ (2 * e + 2) * 4 ^ (2 * e + 2)
  refine ⟨K₁ + K₂ + K₃ + (3 * e + 24), ?_⟩
  intro base p hp hmass C ε hC hε0 hε1 hCp
  set K := K₁ + K₂ + K₃ + (3 * e + 24)
  set Q := ENNReal.ofReal (C / ε)
  set Yn := bitSize C + bitSize ε
  set Y : ℝ≥0∞ := (Yn : ℝ≥0∞)
  set B := base.cost e + 1
  set N := halfSum e + 1
  have hQ1 : 1 ≤ Q := by
    simp only [Q]; rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
    have h0 : (0 : ℝ) < ε := by exact_mod_cast hε0
    have h1 : (ε : ℝ) < 1 := by exact_mod_cast hε1
    have h2 : (2 : ℝ) ≤ C := by exact_mod_cast hC
    rw [le_div_iff₀ h0]; linarith
  have hY1 : 1 ≤ Y := by simp only [Y, Yn]; exact_mod_cast (by unfold bitSize; omega : 1 ≤ bitSize C + bitSize ε)
  have hB1 : 1 ≤ B := le_add_self
  -- the base coin as a real probability
  have hp1 : p ≤ 1 := hp ▸ dist_le_one base true
  set P := p.toReal
  have hpP : p = ENNReal.ofReal P := (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hp1)).symm
  have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
  have hCP : (C : ℝ) * P ≤ 1 - ε := by
    have hC0 : (0 : ℝ) ≤ C := by exact_mod_cast (by linarith : (0 : ℚ) ≤ C)
    rw [hpP, ← ENNReal.ofReal_mul hC0] at hCp
    have hε1' : (ε : ℝ) < 1 := by exact_mod_cast hε1
    have h1 : (0 : ℝ) ≤ 1 - ε := by linarith
    exact (ENNReal.ofReal_le_ofReal_iff h1).1 hCp
  have hstruct := huber_cost_le e base hmass C ε hC hε0 hε1 P (hp.trans hpP) hP0 hCP
  -- the phases
  have hW : phaseW e base C (min ε (161 / 250)) 0 ≤ (K₁ : ℝ≥0∞) * Q ^ 21 * Y ^ (3 * e + 3) * B := by
    unfold phaseW
    calc ∑' t, ENNReal.ofReal (10 / 33) ^ t * phaseGam e base C (min ε (161 / 250)) (0 + t)
        ≤ ∑' t, ENNReal.ofReal (10 / 33) ^ t *
            (1000000 * B * 2 ^ t * ((halfSum e + 1) * (phaseA e C ε t : ℝ≥0∞) * Q ^ 7) ^ 3) := by
          gcongr with t
          rw [zero_add]
          exact phaseGam_le hC hε0 hε1 e base t
      _ ≤ ∑' t, (1000000 * B * (NH : ℝ≥0∞) ^ 3 * (6002 : ℝ≥0∞) ^ (3 * e + 3) * Y ^ (3 * e + 3) * Q ^ 21) *
            (ENNReal.ofReal (10 / 33) ^ t * 2 ^ t * (((t + 2) ^ (6 * e + 6) : ℕ) : ℝ≥0∞)) := by
          refine tsum_le_tsum fun t => ?_
          have hA := phaseA_le e C ε t
          have hA' : (phaseA e C ε t : ℝ≥0∞) ≤
              (6002 : ℝ≥0∞) ^ (e + 1) * (((t + 2) ^ (2 * e + 2) : ℕ) : ℝ≥0∞) * Y ^ (e + 1) := by
            simp only [Y, Yn]; exact_mod_cast hA
          have hN : halfSum e + 1 ≤ (NH : ℝ≥0∞) := hNH.le
          calc ENNReal.ofReal (10 / 33) ^ t * (1000000 * B * 2 ^ t * ((halfSum e + 1) * (phaseA e C ε t : ℝ≥0∞) * Q ^ 7) ^ 3)
              ≤ ENNReal.ofReal (10 / 33) ^ t * (1000000 * B * 2 ^ t * ((NH : ℝ≥0∞) *
                  ((6002 : ℝ≥0∞) ^ (e + 1) * (((t + 2) ^ (2 * e + 2) : ℕ) : ℝ≥0∞) * Y ^ (e + 1)) * Q ^ 7) ^ 3) := by
                gcongr
            _ = _ := by
                push_cast
                ring
      _ = (1000000 * B * (NH : ℝ≥0∞) ^ 3 * (6002 : ℝ≥0∞) ^ (3 * e + 3) * Y ^ (3 * e + 3) * Q ^ 21) *
            ∑' t, ENNReal.ofReal (10 / 33) ^ t * 2 ^ t * (((t + 2) ^ (6 * e + 6) : ℕ) : ℝ≥0∞) :=
          ENNReal.tsum_mul_left
      _ ≤ (1000000 * B * (NH : ℝ≥0∞) ^ 3 * (6002 : ℝ≥0∞) ^ (3 * e + 3) * Y ^ (3 * e + 3) * Q ^ 21) * NS := by
          gcongr
          try exact hNS.le
      _ = (K₁ : ℝ≥0∞) * Q ^ 21 * Y ^ (3 * e + 3) * B := by simp only [K₁]; push_cast; ring
  -- the first phase's start
  have hα : phaseAlpha e (phaseState C (min ε (161 / 250)) 0) * 2 ^ e ≤ (K₂ : ℝ≥0∞) * Q ^ 21 * Y ^ (3 * e + 3) * B := by
    have hs := (phase_sizes (C := C) (ε := ε) 0).1
    have hIq := phase_Iq_le hC hε0 hε1 0
    have hA0 := phaseA_le e C ε 0
    have hsz : (((phaseState C (min ε (161 / 250)) 0).size + 1) ^ e : ℕ) ≤
        6002 ^ (e + 1) * (0 + 2) ^ (2 * e + 2) * Yn ^ (e + 1) := by
      refine le_trans ?_ hA0
      unfold phaseA
      calc ((phaseState C (min ε (161 / 250)) 0).size + 1) ^ e
          ≤ ((phaseState C (min ε (161 / 250)) 0).size + 1) ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
    have hsz' : ((((phaseState C (min ε (161 / 250)) 0).size + 1) ^ e : ℕ) : ℝ≥0∞) ≤
        (6002 : ℝ≥0∞) ^ (e + 1) * 4 ^ (e + 1) * Y ^ (e + 1) := by
      have : (6002 ^ (e + 1) * (0 + 2) ^ (2 * e + 2) * Yn ^ (e + 1) : ℕ) = 6002 ^ (e + 1) * 4 ^ (e + 1) * Yn ^ (e + 1) := by
        rw [show 2 * e + 2 = 2 * (e + 1) by ring, pow_mul]; norm_num
      rw [this] at hsz
      simp only [Y]; exact_mod_cast hsz
    have hYp : 1 ≤ Y ^ (e + 1) := one_le_pow₀ hY1
    have hX : (1 : ℝ≥0∞) ≤ (6002 : ℝ≥0∞) ^ (e + 1) * 4 ^ (e + 1) * Y ^ (e + 1) :=
      one_le_mul (one_le_mul (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))) hYp
    have hN1 : (1 : ℝ≥0∞) ≤ NH := le_trans le_add_self hNH.le
    have hH : halfSum e ≤ (NH : ℝ≥0∞) := le_trans le_self_add hNH.le
    unfold phaseAlpha
    set X : ℝ≥0∞ := (6002 : ℝ≥0∞) ^ (e + 1) * 4 ^ (e + 1) * Y ^ (e + 1)
    have hQN : 1 ≤ (NH : ℝ≥0∞) * Q := one_le_mul hN1 hQ1
    have ha : ((((phaseState C (min ε (161 / 250)) 0).size + 1) ^ e : ℕ) : ℝ≥0∞) ≤ X * ((NH : ℝ≥0∞) * Q) :=
      hsz'.trans (le_mul_of_one_le_right zero_le hQN)
    have hb : (1 - ENNReal.ofReal (((1 / (1 + (phaseState C (min ε (161 / 250)) 0).ε / 2) : ℚ) : ℝ)))⁻¹ * halfSum e ≤
        5 * Q * NH * X := by
      have h1 := mul_le_mul' hIq hH
      have h2 : 5 * 2 ^ 0 * Q * (NH : ℝ≥0∞) ≤ 5 * Q * NH * X := by
        rw [pow_zero, mul_one]; exact le_mul_of_one_le_right zero_le hX
      exact h1.trans h2
    set S : ℝ≥0∞ := ((((phaseState C (min ε (161 / 250)) 0).size + 1) ^ e : ℕ) : ℝ≥0∞)
    set Iq : ℝ≥0∞ := (1 - ENNReal.ofReal (((1 / (1 + (phaseState C (min ε (161 / 250)) 0).ε / 2) : ℚ) : ℝ)))⁻¹
    have hXNQ : 1 ≤ X * ((NH : ℝ≥0∞) * Q) := one_le_mul hX hQN
    have hc₁ : ((4 * (bitSize (1 / (1 + (phaseState C (min ε (161 / 250)) 0).ε / 2)) + 1) ^ (e + 1) : ℕ) :
        ℝ≥0∞) ≤ 4 * X := by
      have s2 := (phase_sizes (C := C) (ε := ε) 0).2.1
      have h4 : (4 * (bitSize (1 / (1 + (phaseState C (min ε (161 / 250)) 0).ε / 2)) + 1) ^ (e + 1) : ℕ) ≤
          4 * (6002 ^ (e + 1) * 4 ^ (e + 1) * Yn ^ (e + 1)) := by
        have h5 : (6002 ^ (e + 1) * (0 + 2) ^ (2 * e + 2) * Yn ^ (e + 1) : ℕ) =
            6002 ^ (e + 1) * 4 ^ (e + 1) * Yn ^ (e + 1) := by
          rw [show 2 * e + 2 = 2 * (e + 1) by ring, pow_mul]; norm_num
        rw [← h5]
        refine Nat.mul_le_mul_left 4 (le_trans ?_ hA0)
        unfold phaseA
        exact Nat.pow_le_pow_left (by simp only [phaseState] at s2 ⊢; omega) _
      simp only [X, Y]; exact_mod_cast h4
    have h2e : (2 : ℝ≥0∞) ^ e ≤ X := by
      have h6 : (2 : ℝ≥0∞) ^ e ≤ (6002 : ℝ≥0∞) ^ (e + 1) := by
        have : 2 ^ e ≤ 6002 ^ (e + 1) :=
          (Nat.pow_le_pow_left (by norm_num) e).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast this
      refine h6.trans ?_
      simp only [X, mul_assoc]
      exact le_mul_of_one_le_right zero_le (one_le_mul (one_le_pow₀ (by norm_num)) hYp)
    have hIq' : Iq ≤ 5 * Q := hIq.trans (le_of_eq (by rw [pow_zero, mul_one]))
    calc (S + S * (2 * ((4 * (bitSize (1 / (1 + (phaseState C (min ε (161 / 250)) 0).ε / 2)) + 1) ^ (e + 1) : ℕ) :
          ℝ≥0∞) + 2 ^ e) * Iq * halfSum e) * 2 ^ e
        ≤ (X * ((NH : ℝ≥0∞) * Q) + X * (2 * (4 * X) + X) * (5 * Q) * NH) * 2 ^ e := by
          gcongr
      _ ≤ (46 * (X * ((NH : ℝ≥0∞) * Q)) ^ 2) * 2 ^ e := by
          gcongr
          have h1 : X * ((NH : ℝ≥0∞) * Q) ≤ (X * ((NH : ℝ≥0∞) * Q)) ^ 2 := le_self_pow₀ hXNQ (by norm_num)
          have h2 : X * (2 * (4 * X) + X) * (5 * Q) * NH ≤ 45 * (X * ((NH : ℝ≥0∞) * Q)) ^ 2 := by
            calc X * (2 * (4 * X) + X) * (5 * Q) * NH = 45 * (X * X * Q * NH) * 1 * 1 := by ring
              _ ≤ 45 * (X * X * Q * NH) * NH * Q := by gcongr
              _ = 45 * (X * ((NH : ℝ≥0∞) * Q)) ^ 2 := by ring
          calc X * ((NH : ℝ≥0∞) * Q) + X * (2 * (4 * X) + X) * (5 * Q) * NH
              ≤ (X * ((NH : ℝ≥0∞) * Q)) ^ 2 + 45 * (X * ((NH : ℝ≥0∞) * Q)) ^ 2 := add_le_add h1 h2
            _ = 46 * (X * ((NH : ℝ≥0∞) * Q)) ^ 2 := by ring
      _ = (K₂ : ℝ≥0∞) * Q ^ 2 * Y ^ (2 * e + 2) := by
          simp only [K₂, X]; push_cast; ring
      _ ≤ (K₂ : ℝ≥0∞) * Q ^ 21 * Y ^ (3 * e + 3) * B := by
          calc (K₂ : ℝ≥0∞) * Q ^ 2 * Y ^ (2 * e + 2) = (K₂ : ℝ≥0∞) * Q ^ 2 * Y ^ (2 * e + 2) * 1 := by ring
            _ ≤ _ := mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_right₀ hQ1 (by norm_num)))
                  (pow_le_pow_right₀ hY1 (by omega))) hB1
  -- the first phase's first walk step
  have hα2 : 2 * ((((phaseState C (min ε (161 / 250)) 0).size +
      Nat.log2 ⌈(phaseState C (min ε (161 / 250)) 0).k⌉₊ + 1) ^ e : ℕ) : ℝ≥0∞) *
      (base.cost e + (geometric (((phaseState C (min ε (161 / 250)) 0).C - 1) /
        (phaseState C (min ε (161 / 250)) 0).C)).cost e) * 2 ^ e ≤
      (K₃ : ℝ≥0∞) * Q ^ 21 * Y ^ (3 * e + 3) * B := by
    obtain ⟨s1, -, -, s4⟩ := phase_sizes (C := C) (ε := ε) 0
    have hA0 := phaseA_le e C ε 0
    have hcg := geometric_cost_phase hC hε0 hε1 e 0
    have hsz : (((phaseState C (min ε (161 / 250)) 0).size +
        Nat.log2 ⌈(phaseState C (min ε (161 / 250)) 0).k⌉₊ + 1) ^ e : ℕ) ≤
        6002 ^ (e + 1) * 4 ^ (e + 1) * Yn ^ (e + 1) := by
      have h4 : (6002 ^ (e + 1) * (0 + 2) ^ (2 * e + 2) * Yn ^ (e + 1) : ℕ) =
          6002 ^ (e + 1) * 4 ^ (e + 1) * Yn ^ (e + 1) := by
        rw [show 2 * e + 2 = 2 * (e + 1) by ring, pow_mul]; norm_num
      rw [← h4]
      refine le_trans ?_ hA0
      unfold phaseA
      calc ((phaseState C (min ε (161 / 250)) 0).size + Nat.log2 ⌈(phaseState C (min ε (161 / 250)) 0).k⌉₊ + 1) ^ e
          ≤ ((phaseState C (min ε (161 / 250)) 0).size +
            Nat.log2 ⌈(phaseState C (min ε (161 / 250)) 0).k⌉₊ + 1) ^ (e + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ _ := Nat.pow_le_pow_left (by simp only [phaseState] at s1 s4 ⊢; omega) _
    set X : ℝ≥0∞ := (6002 : ℝ≥0∞) ^ (e + 1) * 4 ^ (e + 1) * Y ^ (e + 1) with hXdef
    have hsz' : ((((phaseState C (min ε (161 / 250)) 0).size +
        Nat.log2 ⌈(phaseState C (min ε (161 / 250)) 0).k⌉₊ + 1) ^ e : ℕ) : ℝ≥0∞) ≤ X := by
      simp only [X, Y]; exact_mod_cast hsz
    have hA0' : (phaseA e C ε 0 : ℝ≥0∞) ≤ X := by
      have h4 : (6002 ^ (e + 1) * (0 + 2) ^ (2 * e + 2) * Yn ^ (e + 1) : ℕ) =
          6002 ^ (e + 1) * 4 ^ (e + 1) * Yn ^ (e + 1) := by
        rw [show 2 * e + 2 = 2 * (e + 1) by ring, pow_mul]; norm_num
      rw [h4] at hA0
      simp only [X, Y]; exact_mod_cast hA0
    have hX1 : (1 : ℝ≥0∞) ≤ X :=
      one_le_mul (one_le_mul (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))) (one_le_pow₀ hY1)
    have hN1 : (1 : ℝ≥0∞) ≤ NH := le_trans le_add_self hNH.le
    have hH : halfSum e ≤ (NH : ℝ≥0∞) := le_trans le_self_add hNH.le
    have hb : base.cost e ≤ B := le_self_add
    have e0 : (phaseState C (min ε (161 / 250)) 0).C = phaseC C (min ε (161 / 250)) 0 := rfl
    rw [e0]
    calc 2 * ((((phaseState C (min ε (161 / 250)) 0).size +
          Nat.log2 ⌈(phaseState C (min ε (161 / 250)) 0).k⌉₊ + 1) ^ e : ℕ) : ℝ≥0∞) *
          (base.cost e + (geometric ((phaseC C (min ε (161 / 250)) 0 - 1) /
            phaseC C (min ε (161 / 250)) 0)).cost e) * 2 ^ e
        ≤ 2 * X * (B + (8 * X + NH)) * 2 ^ e := by
          gcongr
          exact hcg.trans (add_le_add (by gcongr) hH)
      _ ≤ 2 * X * (B * X * NH + (8 * (B * X * NH) + B * X * NH)) * 2 ^ e := by
          have hBX : 1 ≤ B * X := one_le_mul hB1 hX1
          have hXN : X ≤ B * X * NH := by
            calc X = 1 * X * 1 := by ring
              _ ≤ B * X * NH := by gcongr
          have hBN : B ≤ B * X * NH := by
            calc B = B * 1 * 1 := by ring
              _ ≤ B * X * NH := by gcongr
          have hNN : (NH : ℝ≥0∞) ≤ B * X * NH := by
            calc (NH : ℝ≥0∞) = 1 * NH := by ring
              _ ≤ B * X * NH := by gcongr
          gcongr
      _ = 20 * 2 ^ e * NH * (X * X) * B := by ring
      _ = (K₃ : ℝ≥0∞) * Q ^ 0 * Y ^ (2 * e + 2) * B := by
          simp only [K₃, X]; push_cast; ring
      _ ≤ (K₃ : ℝ≥0∞) * Q ^ 21 * Y ^ (3 * e + 3) * B :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_right₀ hQ1 (by norm_num)))
            (pow_le_pow_right₀ hY1 (by omega))) le_rfl
  -- combine
  have hαB : phaseAlphaB e base (phaseState C (min ε (161 / 250)) 0) * 2 ^ e ≤
      (K₂ : ℝ≥0∞) * Q ^ 21 * Y ^ (3 * e + 3) * B + (K₃ : ℝ≥0∞) * Q ^ 21 * Y ^ (3 * e + 3) * B := by
    unfold phaseAlphaB
    rw [add_mul]
    exact add_le_add hα hα2
  calc (huber base C ε).cost e
      ≤ phaseW e base C (min ε (161 / 250)) 0 + phaseAlphaB e base (phaseState C (min ε (161 / 250)) 0) * 2 ^ e :=
        hstruct
    _ ≤ (K₁ : ℝ≥0∞) * Q ^ 21 * Y ^ (3 * e + 3) * B + ((K₂ : ℝ≥0∞) * Q ^ 21 * Y ^ (3 * e + 3) * B +
          (K₃ : ℝ≥0∞) * Q ^ 21 * Y ^ (3 * e + 3) * B) := add_le_add hW hαB
    _ = ((K₁ + K₂ + K₃ : ℕ) : ℝ≥0∞) * (Q ^ 21 * Y ^ (3 * e + 3)) * B := by push_cast; ring
    _ ≤ (K : ℝ≥0∞) * (Q * Y) ^ K * B := by
        have hK : K₁ + K₂ + K₃ ≤ K := Nat.le_add_right (K₁ + K₂ + K₃) (3 * e + 24)
        have h21 : 21 ≤ K := by show 21 ≤ K₁ + K₂ + K₃ + (3 * e + 24); omega
        have h3 : 3 * e + 3 ≤ K := by show 3 * e + 3 ≤ K₁ + K₂ + K₃ + (3 * e + 24); omega
        have hcoef : ((K₁ + K₂ + K₃ : ℕ) : ℝ≥0∞) ≤ (K : ℝ≥0∞) := by exact_mod_cast hK
        have hpow : Q ^ 21 * Y ^ (3 * e + 3) ≤ (Q * Y) ^ K := by
          rw [mul_pow]; exact mul_le_mul' (pow_le_pow_right₀ hQ1 h21) (pow_le_pow_right₀ hY1 h3)
        exact mul_le_mul' (mul_le_mul' hcoef hpow) le_rfl

end Rand
end RegularSampling
