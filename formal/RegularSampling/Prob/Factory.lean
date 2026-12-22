/-
  Geometric draws, and Huber's linear Bernoulli factory
  (M. Huber, Nearly optimal Bernoulli factories for linear functions, CPC 25 (2016), arXiv:1308.1562, §2.2).
  Geometric draws and Huber's exactness are proved here; the cost theorem `huber_cost` is still a skeleton leaf.
-/
import RegularSampling.Prob.Basic

namespace RegularSampling

open scoped ENNReal

namespace Rand

/-- One round of `geometric` at count `g`: a Bernoulli(a) trial, declaring the size of the counter. -/
def geomBody (a : ℚ) (g : ℕ) : Rand (ℕ ⊕ ℕ) :=
  .bind (.work 1 (Nat.log2 g)) fun _ => .bind (bernoulli a) fun s => .pure (if s then .inr g else .inl (g + 1))

/-- Geometric(a) on `{1, 2, …}` (number of trials up to and including the first success), for rational `0 < a ≤ 1`. -/
def geometric (a : ℚ) : Rand ℕ := .iter 1 (geomBody a)

/-- State of Huber's factory at the start of a phase: the exponent `i` and the phase constants `C`, `ε`, `k`. -/
structure HuberState where
  i : ℕ
  C : ℚ
  ε : ℚ
  k : ℚ

/-- Bit size of the phase constants, declared as part of the size of each step's work. -/
def HuberState.size (s : HuberState) : ℕ := bitSize s.C + bitSize s.ε + bitSize s.k

/-- The outcome of one step of Huber's walk from `i` with base coin `B` and geometric draw `G`:
`i' = i − 1 + (B ? 0 : G)`; stop with `none` if `i' = 0`, with `some i'` if `i' ≥ k`, and continue otherwise. -/
def walkBranch (k : ℚ) (i : ℕ) (B : Bool) (G : ℕ) : ℕ ⊕ Option ℕ :=
  let i' := i - 1 + (if B then 0 else G)
  if i' = 0 then .inr none else if k ≤ i' then .inr (some i') else .inl i'

/-- One step of Huber's walk inside a phase (lines 4–5 of [H, §2.2]): a base coin `B` and `G ~ Geo((C − 1)/C)`. -/
def walkBody (base : Rand Bool) (C k : ℚ) (sz : ℕ) (i : ℕ) : Rand (ℕ ⊕ Option ℕ) :=
  .bind (.work 1 (sz + Nat.log2 i)) fun _ =>
  .bind base fun B => .bind (geometric ((C - 1) / C)) fun G => .pure (walkBranch k i B G)

/-- Huber's walk within one phase, from `i`. -/
def huberWalk (base : Rand Bool) (C k : ℚ) (sz i : ℕ) : Rand (Option ℕ) := .iter i (walkBody base C k sz)

/-- One phase of Huber's factory: run the walk; if it reaches `0`, return `true`; if it reaches `i ≥ k`, flip
`R ~ Bernoulli((1 + ε/2)^{−i})` (lines 7–10 of [H, §2.2]) and either return `false` or start the next phase with
`C(1 + ε/2)`, `ε/2`, `2k`. -/
def phaseBody (base : Rand Bool) (s : HuberState) : Rand (HuberState ⊕ Bool) :=
  .bind (huberWalk base s.C s.k s.size s.i) fun o =>
    match o with
    | none => .pure (.inr true)
    | some i' => .bind (bernoulliPow (1 / (1 + s.ε / 2)) i') fun R =>
        if R then .pure (.inl ⟨i', s.C * (1 + s.ε / 2), s.ε / 2, s.k * 2⟩) else .pure (.inr false)

/-- Huber's linear Bernoulli factory with `γ = 1/2` ([H, §2.2]), as an outer loop over phases. The coin `R` is drawn
as `i` coins of probability `1/(1 + ε/2)`, so that the numbers stay small. -/
def huber (base : Rand Bool) (C ε : ℚ) : Rand Bool :=
  let ε₀ := min ε (161 / 250)  -- min{ε, 0.644}
  .iter (⟨1, C, ε₀, 2.3 / (ε₀ / 2)⟩ : HuberState) (phaseBody base)

/-- The one-step law of `geometric`. -/
noncomputable def geomD (a : ℚ) : ℕ → ℕ ⊕ ℕ → ℝ≥0∞ := fun g x => (geomBody a g).dist x

theorem geomD_eq (a : ℚ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (g : ℕ) (x : ℕ ⊕ ℕ) :
    geomD a g x = Sum.elim (fun m => if m = g + 1 then ENNReal.ofReal (1 - a) else 0)
      (fun n => if n = g then ENNReal.ofReal a else 0) x := by
  classical
  unfold geomD geomBody
  rw [dist_bind_work, dist_bind, tsum_bool, bernoulli_dist a h0 h1, bernoulli_dist a h0 h1]
  cases x with
  | inl m => by_cases hm : m = g + 1 <;> simp [dist_pure, hm, eq_comm]
  | inr n => by_cases hn : n = g <;> simp [dist_pure, hn, eq_comm]

/-! ### Skeleton leaves (milestone M2) -/

theorem geometric_dist (a : ℚ) (h0 : 0 < a) (h1 : a ≤ 1) (g : ℕ) (hg : 1 ≤ g) :
    (geometric a).dist g = ENNReal.ofReal ((1 - a) ^ (g - 1) * a) := by
  classical
  have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast h0.le
  have ha1 : (a : ℝ) ≤ 1 := by exact_mod_cast h1
  let V : ℕ → ℕ → ℝ≥0∞ := fun n t => if n ≤ t then ENNReal.ofReal ((1 - a) ^ (t - n) * a) else 0
  have hV : ∀ n t, V n t = stepOp (geomD a) V n t := by
    intro n t
    unfold stepOp
    rw [tsum_sum_type]
    simp only [geomD_eq a h0.le h1, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul]
    rw [tsum_eq_single (n + 1) (fun m hm => by simp [hm]), tsum_eq_single n (fun m hm => by simp [hm])]
    simp only [↓reduceIte, V]
    by_cases hnt : n = t
    · subst hnt; simp
    · by_cases hlt : n < t
      · have h1' : n + 1 ≤ t := hlt
        simp only [h1', ↓reduceIte, hlt.le, hnt, mul_zero, add_zero]
        rw [← ENNReal.ofReal_mul (by linarith)]
        congr 1
        rw [show t - n = (t - (n + 1)) + 1 by omega, pow_succ]; ring
      · have : ¬ n ≤ t := by omega
        have : ¬ n + 1 ≤ t := by omega
        simp [*]
  have hVle : ∀ n t, V n t ≤ 1 := by
    intro n t
    simp only [V]
    split_ifs
    · rename_i h
      have hp1 : (1 - (a : ℝ)) ^ (t - n) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have hp0 : 0 ≤ (1 - (a : ℝ)) ^ (t - n) := pow_nonneg (by linarith) _
      exact ENNReal.ofReal_le_one.2 (by nlinarith)
    · exact zero_le
  have hrun : ∀ n, runAux (geomD a) 1 n ≤ ENNReal.ofReal (1 - a) := by
    intro n
    simp only [runAux]
    rw [tsum_sum_type]
    simp only [geomD_eq a h0.le h1, Sum.elim_inl, Sum.elim_inr, mul_zero, tsum_zero, add_zero, mul_one]
    rw [tsum_eq_single (n + 1) (fun m hm => by simp [hm])]; simp
  have hq : ENNReal.ofReal (1 - a) < 1 := by
    rw [ENNReal.ofReal_lt_one]; have : (0 : ℝ) < a := by exact_mod_cast h0
    linarith
  have hterm : ⨅ N, runAux (geomD a) N 1 = 0 := iInf_runAux_eq_zero (geomD a) 1 _ hq hrun 1
  have key : iterLim (geomD a) 1 g = V 1 g :=
    le_antisymm (iterLim_le_of_super _ V (fun n t => (hV n t).ge) 1 g)
      (le_iterLim_of_sub _ V 1 ENNReal.one_ne_top hVle (fun n t => (hV n t).le) 1 hterm g)
  rw [geometric, dist_iter]
  exact key.trans (by simp [V, hg])

/-! ### Huber's factory: exactness

The inner walk preserves `x^i` (`x = C p`) in expectation (Huber's martingale), ends almost surely, and only
stops at `none` or at `some i'` with `i' ≥ k`. Across phases, `(C_s p)^{i_s}` is harmonic, because the coin
`R ~ Bernoulli(q^{i'})` exactly undoes the raised constant, and each phase continues with probability at most
`1/3.3`. -/

theorem geometric_tail_sum (a : ℚ) (h0 : 0 < a) (h1 : a ≤ 1) :
    ∑' g : ℕ, ENNReal.ofReal ((1 - (a : ℝ)) ^ g * a) = 1 := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast h0
  have ha1 : (a : ℝ) ≤ 1 := by exact_mod_cast h1
  have heq : ∀ g : ℕ, ENNReal.ofReal ((1 - (a : ℝ)) ^ g * a) = ENNReal.ofReal (1 - a) ^ g * ENNReal.ofReal a := by
    intro g
    rw [ENNReal.ofReal_mul (pow_nonneg (by linarith) _), ENNReal.ofReal_pow (by linarith)]
  simp_rw [heq]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  rw [show (1 : ℝ≥0∞) - ENNReal.ofReal (1 - a) = ENNReal.ofReal a by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]; congr 1; ring]
  exact ENNReal.inv_mul_cancel (by simp; exact h0) ENNReal.ofReal_ne_top

theorem geometric_mass (a : ℚ) (h0 : 0 < a) (h1 : a ≤ 1) :
    (geometric a).dist 0 = 0 ∧ ∑' g, (geometric a).dist g = 1 := by
  have hsum : ∑' g : ℕ, (geometric a).dist (g + 1) = 1 := by
    rw [← geometric_tail_sum a h0 h1]
    refine tsum_congr fun g => ?_
    rw [geometric_dist a h0 h1 (g + 1) (by omega), Nat.add_sub_cancel]
  have htot : ∑' g, (geometric a).dist g = (geometric a).dist 0 + 1 := by
    rw [tsum_eq_zero_add' CompleteLattice.summable, hsum]
  have hle := mass_le_one (geometric a)
  rw [mass, htot] at hle
  have h00 : (geometric a).dist 0 = 0 := by
    by_contra hne
    have : 1 < (geometric a).dist 0 + 1 := by
      have := pos_iff_ne_zero.2 hne
      calc (1 : ℝ≥0∞) = 0 + 1 := by simp
        _ < (geometric a).dist 0 + 1 := ENNReal.add_lt_add_right ENNReal.one_ne_top this
    exact absurd hle (not_le.2 this)
  exact ⟨h00, by rw [htot, h00, zero_add]⟩

theorem tsum_dist_bind_mul {α β : Type} (p : Rand α) (k : α → Rand β) (F : β → ℝ≥0∞) :
    ∑' y, (bind p k).dist y * F y = ∑' x, p.dist x * ∑' y, (k x).dist y * F y := by
  simp_rw [dist_bind]
  calc ∑' y, (∑' x, p.dist x * (k x).dist y) * F y = ∑' y, ∑' x, p.dist x * ((k x).dist y * F y) := by
        simp_rw [← ENNReal.tsum_mul_right, mul_assoc]
    _ = ∑' x, ∑' y, p.dist x * ((k x).dist y * F y) := tsum_comm
    _ = _ := by simp_rw [ENNReal.tsum_mul_left]

theorem tsum_dist_bind_work_mul {β : Type} (c s : ℕ) (k : Unit → Rand β) (F : β → ℝ≥0∞) :
    ∑' y, (bind (work c s) k).dist y * F y = ∑' y, (k ()).dist y * F y := by
  simp_rw [dist_bind_work]

/-- Expectations against the walk step. -/
theorem walkBody_expect (base : Rand Bool) (C k : ℚ) (sz i : ℕ) (F : ℕ ⊕ Option ℕ → ℝ≥0∞) :
    ∑' y, (walkBody base C k sz i).dist y * F y =
      ∑' B, base.dist B * ∑' G, (geometric ((C - 1) / C)).dist G * F (walkBranch k i B G) := by
  unfold walkBody
  rw [tsum_dist_bind_work_mul, tsum_dist_bind_mul]
  refine tsum_congr fun B => ?_
  rw [tsum_dist_bind_mul]
  simp_rw [tsum_dist_pure_mul]

/-- The value of a walk outcome: `x^{i'}`, with `x^0 = 1` at `none`. -/
noncomputable def walkOut (X : ℝ≥0∞) : Option ℕ → ℝ≥0∞ := fun o => match o with | none => 1 | some j => X ^ j

noncomputable def walkVal (X : ℝ≥0∞) : ℕ ⊕ Option ℕ → ℝ≥0∞ := Sum.elim (fun j => X ^ j) (walkOut X)

theorem walkVal_branch (X : ℝ≥0∞) (k : ℚ) (i : ℕ) (B : Bool) (G : ℕ) :
    walkVal X (walkBranch k i B G) = X ^ (i - 1 + (if B then 0 else G)) := by
  cases B <;> simp only [walkBranch, walkVal, Bool.false_eq_true, ↓reduceIte, add_zero] <;>
    split_ifs with h1 h2 <;> simp [walkOut, h1]

/-- **Huber's martingale identity**: with `x = C p < 1`, the walk step preserves `x^i` in expectation. -/
theorem walk_harmonic (base : Rand Bool) (hmass : base.mass = 1) (C k : ℚ) (hC : 1 < C) (sz i : ℕ) (hi : 1 ≤ i)
    (hX : ENNReal.ofReal C * base.dist true < 1) :
    ∑' y, (walkBody base C k sz i).dist y * walkVal (ENNReal.ofReal C * base.dist true) y =
      (ENNReal.ofReal C * base.dist true) ^ i := by
  set p := base.dist true with hp
  set X := ENNReal.ofReal C * p with hXdef
  have hC0 : (0 : ℝ) < C := by exact_mod_cast (by linarith : (0 : ℚ) < C)
  have hC1 : (1 : ℝ) < C := by exact_mod_cast hC
  set a : ℚ := (C - 1) / C with ha
  have ha0 : 0 < a := div_pos (by linarith) (by linarith)
  have ha1 : a ≤ 1 := by rw [ha, div_le_one (by linarith)]; linarith
  have hpf : base.dist false = 1 - p := by
    have h := hmass; rw [mass, tsum_bool] at h
    rw [hp]; exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (h ▸ le_add_self)) h
  have hp1 : p < 1 := by
    refine lt_of_le_of_lt ?_ hX
    calc p = 1 * p := (one_mul p).symm
      _ ≤ ENNReal.ofReal C * p := by gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hC1.le
  have ha1r : (a : ℝ) ≤ 1 := by exact_mod_cast ha1
  have ha0r : (0 : ℝ) ≤ a := by exact_mod_cast ha0.le
  -- the geometric expectation of X^G
  have hQX : ENNReal.ofReal (1 - (a : ℝ)) * X = p := by
    rw [hXdef, ← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
    rw [show (1 - (a : ℝ)) * C = 1 by rw [ha]; push_cast; field_simp; ring]; simp
  have hgeomX : ∑' G, (geometric a).dist G * X ^ G = ENNReal.ofReal a * X * (1 - p)⁻¹ := by
    rw [tsum_eq_zero_add' CompleteLattice.summable, (geometric_mass a ha0 ha1).1, zero_mul, zero_add]
    have : ∀ g : ℕ, (geometric a).dist (g + 1) * X ^ (g + 1) =
        ENNReal.ofReal a * X * (ENNReal.ofReal (1 - (a : ℝ)) * X) ^ g := by
      intro g
      rw [geometric_dist a ha0 ha1 (g + 1) (by omega), Nat.add_sub_cancel,
        ENNReal.ofReal_mul (pow_nonneg (by linarith) _), ENNReal.ofReal_pow (by linarith), mul_pow]
      ring
    simp_rw [this]
    rw [ENNReal.tsum_mul_left, hQX, ENNReal.tsum_geometric]
  have hsplit : ∀ G, (geometric a).dist G * X ^ (i - 1 + G) = X ^ (i - 1) * ((geometric a).dist G * X ^ G) := by
    intro G; rw [pow_add]; ring
  rw [walkBody_expect, tsum_bool]
  simp_rw [walkVal_branch]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  rw [← ha]
  simp_rw [hsplit]
  rw [ENNReal.tsum_mul_left, hgeomX, ENNReal.tsum_mul_right, (geometric_mass a ha0 ha1).2, hpf, one_mul]
  have h1p : 1 - p ≠ 0 := by simpa [tsub_eq_zero_iff_le] using hp1
  have h1pt : 1 - p ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
  have hc : (1 - p) * (ENNReal.ofReal a * X * (1 - p)⁻¹) = ENNReal.ofReal a * X := by
    rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel h1p h1pt, mul_one]
  calc (1 - p) * (X ^ (i - 1) * (ENNReal.ofReal a * X * (1 - p)⁻¹)) + p * X ^ (i - 1)
        = X ^ (i - 1) * ((1 - p) * (ENNReal.ofReal a * X * (1 - p)⁻¹) + p) := by ring
    _ = X ^ (i - 1) * (ENNReal.ofReal a * X + ENNReal.ofReal (1 - (a : ℝ)) * X) := by rw [hc, hQX]
    _ = X ^ (i - 1) * X := by
        rw [← add_mul, ← ENNReal.ofReal_add ha0r (by linarith)]; simp
    _ = X ^ i := by rw [← pow_succ]; congr 1; omega

theorem walkBranch_eq (k : ℚ) (i : ℕ) (B : Bool) (G : ℕ) :
    walkBranch k i B G = if i - 1 + (if B then 0 else G) = 0 then .inr none
      else if k ≤ ((i - 1 + (if B then 0 else G) : ℕ) : ℚ) then .inr (some (i - 1 + (if B then 0 else G)))
      else .inl (i - 1 + (if B then 0 else G)) := rfl

theorem iterLim_eq_zero_of {σ α : Type} (D : σ → σ ⊕ α → ℝ≥0∞) (b : α) (hb : ∀ s, D s (.inr b) = 0) (s : σ) :
    iterLim D s b = 0 := by
  classical
  have : ∀ N s, iterDistAux D N s b = 0 := by
    intro N
    induction N with
    | zero => intro s; rfl
    | succ N ih =>
      intro s
      rw [iterDistAux_succ, stepOp]
      refine ENNReal.tsum_eq_zero.2 fun x => ?_
      cases x with
      | inl s' => simp [ih s']
      | inr a => by_cases h : a = b <;> simp [h, hb]
  simp [iterLim, this]

theorem walkBody_dist_eq_zero (base : Rand Bool) (C k : ℚ) (sz i : ℕ) (y : ℕ ⊕ Option ℕ)
    (hy : ∀ B G, walkBranch k i B G ≠ y) : (walkBody base C k sz i).dist y = 0 := by
  classical
  have h := walkBody_expect base C k sz i (fun y' => if y' = y then 1 else 0)
  rw [tsum_eq_single y (fun b hb => by simp [hb])] at h
  simpa [hy] using h

theorem walkBody_mass (base : Rand Bool) (hmass : base.mass = 1) (C k : ℚ) (hC : 1 < C) (sz i : ℕ) :
    ∑' y, (walkBody base C k sz i).dist y = 1 := by
  have ha0 : 0 < (C - 1) / C := div_pos (by linarith) (by linarith)
  have ha1 : (C - 1) / C ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h := walkBody_expect base C k sz i (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  simp_rw [(geometric_mass _ ha0 ha1).2, mul_one]
  exact hmass

/-- The walk step stops (with `none`, or by overshooting `k`) with probability at least `(1 − p) Q^⌈k⌉`. -/
theorem walk_runAux_one (base : Rand Bool) (hmass : base.mass = 1) (C k : ℚ) (hC : 1 < C) (sz : ℕ) (i : ℕ) :
    runAux (fun s x => (walkBody base C k sz s).dist x) 1 i ≤
      1 - (1 - base.dist true) * ENNReal.ofReal (1 - (((C - 1) / C : ℚ) : ℝ)) ^ ⌈k⌉₊ := by
  set a : ℚ := (C - 1) / C with ha
  set m := ⌈k⌉₊
  have ha0 : 0 < a := div_pos (by linarith) (by linarith)
  have ha1 : a ≤ 1 := by rw [ha, div_le_one (by linarith)]; linarith
  have ha1r : (a : ℝ) ≤ 1 := by exact_mod_cast ha1
  set F1 : ℕ ⊕ Option ℕ → ℝ≥0∞ := Sum.elim (fun _ => 1) (fun _ => 0)
  set F2 : ℕ ⊕ Option ℕ → ℝ≥0∞ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hrun : runAux (fun s x => (walkBody base C k sz s).dist x) 1 i = ∑' y, (walkBody base C k sz i).dist y * F1 y := by
    simp only [runAux]; rfl
  have htot : ∑' y, (walkBody base C k sz i).dist y * F1 y + ∑' y, (walkBody base C k sz i).dist y * F2 y = 1 := by
    rw [← tsum_add, ← walkBody_mass base hmass C k hC sz i]
    refine tsum_congr fun y => ?_
    rw [← mul_add]; cases y <;> simp [F1, F2]
  have hlow : (1 - base.dist true) * ENNReal.ofReal (1 - (a : ℝ)) ^ m ≤
      ∑' y, (walkBody base C k sz i).dist y * F2 y := by
    rw [walkBody_expect, tsum_bool, ← ha]
    refine le_trans ?_ le_self_add
    have hpf : base.dist false = 1 - base.dist true := by
      have h := hmass; rw [mass, tsum_bool] at h
      exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (h ▸ le_add_self)) h
    rw [hpf]
    refine mul_le_mul_right ?_ _
    refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective (m + 1)) _)
    have : ∀ g : ℕ, (geometric a).dist (g + (m + 1)) * F2 (walkBranch k i false (g + (m + 1))) =
        ENNReal.ofReal (1 - (a : ℝ)) ^ m * ENNReal.ofReal ((1 - (a : ℝ)) ^ g * a) := by
      intro g
      have h1 : i - 1 + (g + (m + 1)) ≠ 0 := by omega
      have h2 : k ≤ ((i - 1 + (g + (m + 1)) : ℕ) : ℚ) :=
        (Nat.le_ceil k).trans (by exact_mod_cast (by omega : m ≤ i - 1 + (g + (m + 1))))
      have hF : F2 (walkBranch k i false (g + (m + 1))) = 1 := by
        rw [walkBranch_eq]; simp only [Bool.false_eq_true, ↓reduceIte, h1, h2]; rfl
      rw [hF, mul_one, geometric_dist a ha0 ha1 _ (by omega), show g + (m + 1) - 1 = m + g by omega, pow_add,
        mul_assoc, ENNReal.ofReal_mul (pow_nonneg (by linarith) _), ENNReal.ofReal_pow (by linarith)]
    simp_rw [this]
    rw [ENNReal.tsum_mul_left, geometric_tail_sum a ha0 ha1, mul_one]
  rw [hrun]
  have hne : ∑' y, (walkBody base C k sz i).dist y * F2 y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (htot ▸ le_add_self)
  rw [ENNReal.eq_sub_of_add_eq hne htot]
  exact tsub_le_tsub_left hlow 1

theorem walk_term (base : Rand Bool) (hmass : base.mass = 1) (C k : ℚ) (hC : 1 < C) (sz : ℕ)
    (hp1 : base.dist true < 1) (i : ℕ) :
    ⨅ N, runAux (fun s x => (walkBody base C k sz s).dist x) N i = 0 := by
  set a : ℚ := (C - 1) / C with ha
  have ha1 : (a : ℝ) < 1 := by
    have : a < 1 := by rw [ha, div_lt_one (by linarith)]; linarith
    exact_mod_cast this
  refine iInf_runAux_eq_zero _ 1 _ ?_ (fun s => walk_runAux_one base hmass C k hC sz s) i
  refine ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ?_
  refine mul_ne_zero ?_ (pow_ne_zero _ ?_)
  · simpa [tsub_eq_zero_iff_le] using hp1
  · exact (ENNReal.ofReal_pos.2 (sub_pos.2 ha1)).ne'

theorem huberWalk_dist (base : Rand Bool) (C k : ℚ) (sz i : ℕ) (o : Option ℕ) :
    (huberWalk base C k sz i).dist o = iterLim (fun s x => (walkBody base C k sz s).dist x) i o := rfl

/-- The walk ends almost surely. -/
theorem huberWalk_mass (base : Rand Bool) (hmass : base.mass = 1) (C k : ℚ) (hC : 1 < C) (sz : ℕ)
    (hp1 : base.dist true < 1) (i : ℕ) : ∑' o, (huberWalk base C k sz i).dist o = 1 := by
  have h := payoff_eq (fun s x => (walkBody base C k sz s).dist x) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun _ => 1) (fun _ => 1) 1 ENNReal.one_ne_top (fun _ _ => le_rfl) (fun s _ => by
      rw [stepPay]
      have : ∀ x : ℕ ⊕ Option ℕ, Sum.elim (fun _ => (1 : ℝ≥0∞)) (fun _ => 1) x = 1 := fun x => by cases x <;> rfl
      simp_rw [this, mul_one]; exact (walkBody_mass base hmass C k hC sz s).symm) i trivial
    (walk_term base hmass C k hC sz hp1 i)
  simpa [huberWalk_dist] using h

/-- The walk only stops at `some i'` with `k ≤ i'`. -/
theorem huberWalk_dist_some (base : Rand Bool) (C k : ℚ) (sz i j : ℕ) (hj : ¬ k ≤ j) :
    (huberWalk base C k sz i).dist (some j) = 0 := by
  rw [huberWalk_dist]
  refine iterLim_eq_zero_of _ _ (fun s => walkBody_dist_eq_zero base C k sz s _ fun B G h => ?_) i
  rw [walkBranch_eq] at h
  generalize (s - 1 + (if B = true then 0 else G)) = n at h
  by_cases h1 : n = 0
  · simp [h1] at h
  · by_cases h2 : k ≤ n
    · simp [h1, h2] at h; subst h; exact hj h2
    · simp [h1, h2] at h

/-- **Walk payoff**: `P(none) + E[x^{i'}; some i'] = x^i`. -/
theorem huberWalk_payoff (base : Rand Bool) (hmass : base.mass = 1) (C k : ℚ) (hC : 1 < C) (sz i : ℕ) (hi : 1 ≤ i)
    (hX : ENNReal.ofReal C * base.dist true < 1) :
    ∑' o, (huberWalk base C k sz i).dist o * walkOut (ENNReal.ofReal C * base.dist true) o =
      (ENNReal.ofReal C * base.dist true) ^ i := by
  have hp1 : base.dist true < 1 := by
    refine lt_of_le_of_lt ?_ hX
    calc base.dist true = 1 * base.dist true := (one_mul _).symm
      _ ≤ ENNReal.ofReal C * base.dist true := by
        gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hC.le)
  set X := ENNReal.ofReal C * base.dist true
  simp_rw [huberWalk_dist]
  refine payoff_eq (fun s x => (walkBody base C k sz s).dist x) (fun s => 1 ≤ s) ?_ (walkOut X) (fun j => X ^ j) 1
    ENNReal.one_ne_top (fun s _ => pow_le_one₀ zero_le hX.le) (fun s hs => ?_) i hi
    (walk_term base hmass C k hC sz hp1 i)
  · intro s s' _ hD
    by_contra h0
    refine hD (walkBody_dist_eq_zero base C k sz s _ fun B G h => ?_)
    have : s' = 0 := by omega
    subst this
    rw [walkBranch_eq] at h
    generalize (s - 1 + (if B = true then 0 else G)) = n at h
    by_cases h1 : n = 0
    · simp [h1] at h
    · by_cases h2 : k ≤ n
      · simp [h1, h2] at h
      · simp [h1, h2] at h
  · exact (walk_harmonic base hmass C k hC sz s hs hX).symm

/-! #### Outer phases -/

/-- The state after a successful phase that ended at `j`. -/
def HuberState.next (s : HuberState) (j : ℕ) : HuberState := ⟨j, s.C * (1 + s.ε / 2), s.ε / 2, s.k * 2⟩

/-- The value of a phase given the walk's outcome, against a payoff `F` of the phase's result. -/
noncomputable def phaseVal (s : HuberState) (F : HuberState ⊕ Bool → ℝ≥0∞) : Option ℕ → ℝ≥0∞
  | none => F (.inr true)
  | some j => (bernoulliPow (1 / (1 + s.ε / 2)) j).dist true * F (.inl (s.next j)) +
      (bernoulliPow (1 / (1 + s.ε / 2)) j).dist false * F (.inr false)

theorem phaseBody_expect (base : Rand Bool) (s : HuberState) (F : HuberState ⊕ Bool → ℝ≥0∞) :
    ∑' x, (phaseBody base s).dist x * F x =
      ∑' o, (huberWalk base s.C s.k s.size s.i).dist o * phaseVal s F o := by
  unfold phaseBody
  rw [tsum_dist_bind_mul]
  refine tsum_congr fun o => ?_
  congr 1
  cases o with
  | none => exact tsum_dist_pure_mul _ _
  | some j =>
    rw [tsum_dist_bind_mul, tsum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, tsum_dist_pure_mul]
    rw [add_comm]; rfl

theorem dist_eq_tsum_ind {α : Type} (P : Rand α) (y : α) [DecidableEq α] :
    P.dist y = ∑' x, P.dist x * (if x = y then 1 else 0) := by
  rw [tsum_eq_single y (fun x hx => by simp [hx])]; simp

theorem phase_q_pow_le {ε k : ℚ} (hε : 0 < ε) (hkε : k * ε = 23 / 5) (j : ℕ) (hj : k ≤ j) :
    (((1 / (1 + ε / 2) : ℚ) : ℝ)) ^ j ≤ 10 / 33 := by
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hj' : (k : ℝ) ≤ j := by exact_mod_cast hj
  have hkε' : (k : ℝ) * ε = 23 / 5 := by
    have := congrArg (fun x : ℚ => (x : ℝ)) hkε; push_cast at this; linarith
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ ε / 2 by linarith) j
  have hjε : (k : ℝ) * ε ≤ j * ε := mul_le_mul_of_nonneg_right hj' hε'.le
  have h33 : (33 : ℝ) / 10 ≤ (1 + ε / 2) ^ j := by nlinarith
  push_cast
  rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
  linarith

theorem bernoulliPow_phase_true (ε : ℚ) (hε : 0 ≤ ε) (j : ℕ) :
    (bernoulliPow (1 / (1 + ε / 2)) j).dist true = ENNReal.ofReal ((((1 / (1 + ε / 2) : ℚ) : ℝ)) ^ j) ∧
      (bernoulliPow (1 / (1 + ε / 2)) j).dist false + (bernoulliPow (1 / (1 + ε / 2)) j).dist true = 1 := by
  have h0 : (0 : ℚ) ≤ 1 / (1 + ε / 2) := by positivity
  have h1 : 1 / (1 + ε / 2) ≤ (1 : ℚ) := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨ht, hm⟩ := bernoulliPow_dist _ h0 h1 j
  refine ⟨ht, ?_⟩
  rw [mass, tsum_bool] at hm; exact hm

/-- `q^j (C (1 + ε/2) p)^j = (C p)^j`: one phase's rejection step exactly undoes the raised constant. -/
theorem phase_power_identity (C ε : ℚ) (hε : 0 ≤ ε) (p : ℝ≥0∞) (j : ℕ) :
    ENNReal.ofReal ((((1 / (1 + ε / 2) : ℚ) : ℝ)) ^ j) * (ENNReal.ofReal ((C * (1 + ε / 2) : ℚ) : ℝ) * p) ^ j =
      (ENNReal.ofReal C * p) ^ j := by
  have hq : (0 : ℝ) ≤ (((1 / (1 + ε / 2) : ℚ) : ℝ)) := by exact_mod_cast (by positivity : (0 : ℚ) ≤ 1 / (1 + ε / 2))
  rw [ENNReal.ofReal_pow hq, ← mul_pow, ← mul_assoc, ← ENNReal.ofReal_mul hq]
  congr 3
  have : (1 : ℝ) + ε / 2 ≠ 0 := by have : (0 : ℝ) ≤ ε := by exact_mod_cast hε
                                   positivity
  push_cast; field_simp

section Phases

variable (base : Rand Bool) (C ε₀ : ℚ)

/-- The invariant of the phase states: `k ε = 4.6` and `C_s e^{ε_s} ≤ C e^{ε₀}`. -/
def PhaseGood (s : HuberState) : Prop :=
  1 ≤ s.i ∧ 1 < s.C ∧ 0 < s.ε ∧ s.k * s.ε = 23 / 5 ∧ (s.C : ℝ) * Real.exp s.ε ≤ C * Real.exp ε₀

theorem PhaseGood.k_pos {s : HuberState} (hs : PhaseGood C ε₀ s) : 0 < s.k := by
  obtain ⟨_, _, h0, hk, _⟩ := hs
  by_contra h
  have : s.k * s.ε ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) h0.le
  linarith

theorem PhaseGood.next {s : HuberState} (hs : PhaseGood C ε₀ s) (j : ℕ) (hj : s.k ≤ j) :
    PhaseGood C ε₀ (s.next j) := by
  have hk := hs.k_pos
  obtain ⟨_, hC, h0, hkε, hexp⟩ := hs
  refine ⟨?_, ?_, by simp [HuberState.next]; linarith, ?_, ?_⟩
  · have : (0 : ℚ) < j := lt_of_lt_of_le hk hj
    exact_mod_cast this
  · simp only [HuberState.next]; nlinarith
  · simp only [HuberState.next]; linarith [hkε]
  · simp only [HuberState.next]; push_cast
    have hC0 : (0 : ℝ) < s.C := by exact_mod_cast (by linarith : (0 : ℚ) < s.C)
    have h1 : 1 + (s.ε : ℝ) / 2 ≤ Real.exp ((s.ε : ℝ) / 2) := by linarith [Real.add_one_le_exp ((s.ε : ℝ) / 2)]
    calc (s.C : ℝ) * (1 + s.ε / 2) * Real.exp (s.ε / 2)
        ≤ s.C * Real.exp (s.ε / 2) * Real.exp (s.ε / 2) := by gcongr
      _ = s.C * Real.exp s.ε := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ C * Real.exp ε₀ := hexp

variable (hB : ENNReal.ofReal (C * Real.exp ε₀) * base.dist true < 1)
include hB

theorem PhaseGood.X_lt {s : HuberState} (hs : PhaseGood C ε₀ s) : ENNReal.ofReal s.C * base.dist true < 1 := by
  obtain ⟨_, hC, h0, _, hexp⟩ := hs
  refine lt_of_le_of_lt (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) hB
  have hC0 : (0 : ℝ) < s.C := by exact_mod_cast (by linarith : (0 : ℚ) < s.C)
  have : 1 ≤ Real.exp (s.ε : ℝ) := Real.one_le_exp (by exact_mod_cast h0.le)
  nlinarith

theorem PhaseGood.p_lt {s : HuberState} (hs : PhaseGood C ε₀ s) : base.dist true < 1 := by
  refine lt_of_le_of_lt ?_ (hs.X_lt base C ε₀ hB)
  calc base.dist true = 1 * base.dist true := (one_mul _).symm
    _ ≤ ENNReal.ofReal s.C * base.dist true := by
      gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hs.2.1.le)

omit hB in
theorem phase_hgood (s s' : HuberState) (hs : PhaseGood C ε₀ s) (hD : (phaseBody base s).dist (.inl s') ≠ 0) :
    PhaseGood C ε₀ s' := by
  classical
  by_contra hg
  refine hD ?_
  rw [dist_eq_tsum_ind, phaseBody_expect]
  refine ENNReal.tsum_eq_zero.2 fun o => ?_
  cases o with
  | none => simp [phaseVal]
  | some j =>
    by_cases hk : s.k ≤ j
    · have : s.next j ≠ s' := fun h => hg (h ▸ hs.next C ε₀ j hk)
      simp [phaseVal, this]
    · simp [huberWalk_dist_some base s.C s.k s.size s.i j hk]

theorem phase_harmonic (hmass : base.mass = 1) (s : HuberState) (hs : PhaseGood C ε₀ s) :
    (ENNReal.ofReal s.C * base.dist true) ^ s.i =
      stepPay (fun s x => (phaseBody base s).dist x) (fun b => if b then 1 else 0)
        (fun s => (ENNReal.ofReal s.C * base.dist true) ^ s.i) s := by
  rw [stepPay, phaseBody_expect]
  have hε : (0 : ℚ) ≤ s.ε := hs.2.2.1.le
  have : ∀ o, phaseVal s (Sum.elim (fun s => (ENNReal.ofReal s.C * base.dist true) ^ s.i)
      (fun b => if b then 1 else 0)) o = walkOut (ENNReal.ofReal s.C * base.dist true) o := by
    intro o
    cases o with
    | none => simp [phaseVal, walkOut]
    | some j =>
      simp only [phaseVal, walkOut, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
      rw [(bernoulliPow_phase_true s.ε hε j).1]
      exact phase_power_identity s.C s.ε hε _ j
  simp_rw [this]
  exact (huberWalk_payoff base hmass s.C s.k hs.2.1 s.size s.i hs.1 (hs.X_lt base C ε₀ hB)).symm

theorem phase_runAux_one (hmass : base.mass = 1) (s : HuberState) (hs : PhaseGood C ε₀ s) :
    runAux (fun s x => (phaseBody base s).dist x) 1 s ≤ ENNReal.ofReal (10 / 33) := by
  have hε : (0 : ℚ) ≤ s.ε := hs.2.2.1.le
  have hrun : runAux (fun s x => (phaseBody base s).dist x) 1 s =
      ∑' x, (phaseBody base s).dist x * Sum.elim (fun _ => (1 : ℝ≥0∞)) (fun _ => 0) x := by
    simp only [runAux]
  rw [hrun, phaseBody_expect]
  calc ∑' o, (huberWalk base s.C s.k s.size s.i).dist o * phaseVal s (Sum.elim (fun _ => 1) (fun _ => 0)) o
      ≤ ∑' o, (huberWalk base s.C s.k s.size s.i).dist o * ENNReal.ofReal (10 / 33) := by
        refine tsum_le_tsum fun o => ?_
        cases o with
        | none => simp [phaseVal]
        | some j =>
          by_cases hk : s.k ≤ j
          · refine mul_le_mul_right ?_ _
            simp only [phaseVal, Sum.elim_inl, Sum.elim_inr, mul_one, mul_zero, add_zero]
            rw [(bernoulliPow_phase_true s.ε hε j).1]
            exact ENNReal.ofReal_le_ofReal (phase_q_pow_le hs.2.2.1 hs.2.2.2.1 j hk)
          · simp [huberWalk_dist_some base s.C s.k s.size s.i j hk]
    _ = ENNReal.ofReal (10 / 33) := by
        rw [ENNReal.tsum_mul_right, huberWalk_mass base hmass s.C s.k hs.2.1 s.size (hs.p_lt base C ε₀ hB) s.i,
          one_mul]

theorem phase_mass (hmass : base.mass = 1) (s : HuberState) (hs : PhaseGood C ε₀ s) :
    (1 : ℝ≥0∞) = stepPay (fun s x => (phaseBody base s).dist x) (fun _ => 1) (fun _ => 1) s := by
  have hε : (0 : ℚ) ≤ s.ε := hs.2.2.1.le
  rw [stepPay]
  have h1 : ∀ x : HuberState ⊕ Bool, Sum.elim (fun _ => (1 : ℝ≥0∞)) (fun _ => 1) x = 1 := fun x => by cases x <;> rfl
  simp_rw [h1]
  have : ∑' x, (phaseBody base s).dist x * 1 = ∑' x, (phaseBody base s).dist x * (fun _ => (1 : ℝ≥0∞)) x := rfl
  rw [this, phaseBody_expect]
  have hv : ∀ o, phaseVal s (fun _ => 1) o = 1 := by
    intro o
    cases o with
    | none => rfl
    | some j =>
      simp only [phaseVal, mul_one]
      rw [add_comm]; exact (bernoulliPow_phase_true s.ε hε j).2
  simp_rw [hv, mul_one]
  exact (huberWalk_mass base hmass s.C s.k hs.2.1 s.size (hs.p_lt base C ε₀ hB) s.i).symm

end Phases

/-- Huber's theorem, exactness: if the base coin is a proper coin with heads probability `p` and `C p ≤ 1 - ε`,
the factory returns `true` with probability exactly `C p`. -/
theorem huber_dist (base : Rand Bool) (p : ℝ≥0∞) (hheads : base.dist true = p) (hmass : base.mass = 1)
    (C ε : ℚ) (hC : 1 < C) (hε0 : 0 < ε) (hε1 : ε < 1) (hp : ENNReal.ofReal C * p ≤ ENNReal.ofReal (1 - ε)) :
    (huber base C ε).dist true = ENNReal.ofReal C * p ∧
      (huber base C ε).dist false = 1 - ENNReal.ofReal C * p := by
  subst hheads
  set ε₀ : ℚ := min ε (161 / 250) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min hε0 (by norm_num)
  have hε₀ε : ε₀ ≤ ε := min_le_left _ _
  have hC0 : (0 : ℝ) ≤ C := by exact_mod_cast (by linarith : (0 : ℚ) ≤ C)
  -- the global bound `C e^{ε₀} p < 1`
  have hB : ENNReal.ofReal (C * Real.exp ε₀) * base.dist true < 1 := by
    have hr : Real.exp (ε₀ : ℝ) * (1 - ε) < 1 := by
      have hεr : (ε₀ : ℝ) ≤ ε := by exact_mod_cast hε₀ε
      have hε₀r : (0 : ℝ) < ε₀ := by exact_mod_cast hε₀0
      have h1 : (1 : ℝ) - ε ≤ 1 - ε₀ := by linarith
      have hne : (-(ε₀ : ℝ)) ≠ 0 := by linarith
      have h2 : 1 - (ε₀ : ℝ) < Real.exp (-ε₀) := by
        have := Real.add_one_lt_exp hne
        linarith
      have he : Real.exp (ε₀ : ℝ) * Real.exp (-ε₀) = 1 := by rw [← Real.exp_add]; simp
      have hpos := Real.exp_pos (ε₀ : ℝ)
      nlinarith
    calc ENNReal.ofReal (C * Real.exp ε₀) * base.dist true
        = ENNReal.ofReal (Real.exp ε₀) * (ENNReal.ofReal C * base.dist true) := by
          rw [ENNReal.ofReal_mul hC0]; ring
      _ ≤ ENNReal.ofReal (Real.exp ε₀) * ENNReal.ofReal (1 - ε) := mul_le_mul_right hp _
      _ = ENNReal.ofReal (Real.exp ε₀ * (1 - ε)) := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
      _ < 1 := ENNReal.ofReal_lt_one.2 hr
  set s0 : HuberState := ⟨1, C, ε₀, 2.3 / (ε₀ / 2)⟩ with hs0def
  have hs0 : PhaseGood C ε₀ s0 := by
    refine ⟨le_rfl, hC, hε₀0, ?_, le_rfl⟩
    show 2.3 / (ε₀ / 2) * ε₀ = 23 / 5
    field_simp; norm_num
  set PD := fun s x => (phaseBody base s).dist x
  have hdist : ∀ b, (huber base C ε).dist b = iterLim PD s0 b := fun b => rfl
  have hterm : ⨅ N, runAux PD N s0 = 0 :=
    iInf_runAux_eq_zero_on PD (PhaseGood C ε₀) (phase_hgood base C ε₀) 1 (ENNReal.ofReal (10 / 33))
      (ENNReal.ofReal_lt_one.2 (by norm_num)) (fun s hs => phase_runAux_one base C ε₀ hB hmass s hs) s0 hs0
  have htrue := payoff_eq PD (PhaseGood C ε₀) (phase_hgood base C ε₀) (fun b => if b then 1 else 0)
    (fun s => (ENNReal.ofReal s.C * base.dist true) ^ s.i) 1 ENNReal.one_ne_top
    (fun s hs => pow_le_one₀ zero_le (hs.X_lt base C ε₀ hB).le)
    (fun s hs => phase_harmonic base C ε₀ hB hmass s hs) s0 hs0 hterm
  have hmass1 := payoff_eq PD (PhaseGood C ε₀) (phase_hgood base C ε₀) (fun _ => 1) (fun _ => 1) 1
    ENNReal.one_ne_top (fun _ _ => le_rfl) (fun s hs => phase_mass base C ε₀ hB hmass s hs) s0 hs0 hterm
  rw [tsum_bool] at htrue hmass1
  simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, zero_add] at htrue hmass1
  have hs0C : s0.C = C := rfl
  have hs0i : s0.i = 1 := rfl
  rw [hs0C, hs0i, pow_one] at htrue
  rw [hdist, hdist]
  refine ⟨htrue, ?_⟩
  rw [← htrue]
  exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (hmass1 ▸ le_add_self)) hmass1

/-- Huber's theorem, cost: the expected number of base-coin calls is `O(C/ε)` ([H, Thm 1]: at most `9.5 C/ε`). The
other costs (geometric draws, the coins `R`, and the declared work on the growing state) are polynomial in `C/ε` and
the bit sizes, for every size exponent `e`, because the number of phases has a geometric tail. -/
theorem huber_cost (e : ℕ) : ∃ K : ℕ, ∀ (base : Rand Bool) (p : ℝ≥0∞), base.dist true = p → base.mass = 1 →
    ∀ (C ε : ℚ), 2 ≤ C → 0 < ε → ε < 1 → ENNReal.ofReal C * p ≤ ENNReal.ofReal (1 - ε) →
      (huber base C ε).cost e ≤
        K * ENNReal.ofReal (C / ε) * ((bitSize C + bitSize ε) ^ K : ℕ) * (base.cost e + 1) := by
  sorry

end Rand

end RegularSampling
