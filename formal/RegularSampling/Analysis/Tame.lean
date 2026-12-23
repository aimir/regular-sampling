/-
  Part II of full_proof.md: β-model estimates on the complete host `K_m`, stated as leaves.
  * II.1: [IM] Theorem 1.2 for tame sequences (`im1_tame`), with `F_p` real and positive;
  * II.2 QINV: the inverse of a weighted signless Laplacian of `K_m` (`qinv`);
  * II.3 MV: mean-value control of the β-model solution (`mv`), and uniqueness of solutions (`sol_unique`);
  * II.4 TAME-λ: near-regular sequences with few bounded outliers are tame (`tame_lambda`);
  * II.5 SWAP: the exact switching identity (`swap_identity`) and its asymptotic form (`swap_asymp`);
  * the Poisson-binomial mode bound used by RD (IV.2) (`pb_mode`, [Da]).
  The node-level lemmas TILT and RD are in `Full/Tilt.lean`.
-/
import RegularSampling.Analysis.IM

namespace RegularSampling.IM

open scoped BigOperators

variable {m : ℕ}

/-! ### Definitions -/

/-- The β-model degree map on `K_m`: `F_j(β) = Σ_{k ≠ j} λ(β_j + β_k)`. -/
noncomputable def degMap (β : Fin m → ℝ) (j : Fin m) : ℝ := ∑ k ∈ Finset.univ.erase j, logistic (β j + β k)

/-- `w(x) = λ′(x) = λ(x)(1 − λ(x))`. -/
noncomputable def logisticDeriv (x : ℝ) : ℝ := logistic x * (1 - logistic x)

/-- `y` is **`C`-tame**: `β*(y)` solves the degree equations on `K_m` and has spread at most `C`. -/
def Tame (C : ℝ) (y : Fin m → ℕ) : Prop :=
  (∀ j, delta (completeHost m) y (betaStar y) j = 0) ∧ ∀ j k, |betaStar y j - betaStar y k| ≤ C

/-- The hypotheses of II.1 on `K_m`: even sum, `C`-tame, density `≤ 3/5` and `Λ ≥ B m^{σ−1}`. (Positivity and
`y_j ≤ m − 1` follow from tameness.) -/
def IIone (σ B C : ℝ) (y : Fin m → ℕ) : Prop :=
  Even (∑ j, y j) ∧ Tame C y ∧ density (completeHost m) y ≤ 3 / 5 ∧
    B * (m : ℝ) ^ (σ - 1) ≤ bigLambda (completeHost m) y

/-- `F_p(y)` on `K_m` at `β*(y)` with [IM]'s truncation orders (real part; it is real, II.1). -/
noncomputable def FpSeq (p : ℕ) (σ : ℝ) (y : Fin m → ℕ) : ℝ :=
  (formulaF (completeHost m) y (betaStar y) (ell0 p σ) (ell0 p σ - 2)).re

/-- The weighted signless Laplacian of `K_m` with weights `w`: `Q_jk = w_jk` (`j ≠ k`), `Q_jj = Σ_{l ≠ j} w_jl`. -/
def slap (w : Fin m → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun j k => if j = k then ∑ l ∈ Finset.univ.erase j, w j l else w j k

/-- QINV's constant `Ξ(α) = 1 + 2/α + 3/α²` (for `m ≥ 6`). -/
noncomputable def xi (α : ℝ) : ℝ := 1 + 2 / α + 3 / α ^ 2

open Classical in
/-- The `y`-factors of `G` (so `count G y` is their number). -/
noncomputable def factors (G : Host m) (y : Fin m → ℕ) : Finset (Fin m → Fin m → Bool) :=
  Finset.univ.filter (fun A : Fin m → Fin m → Bool =>
    (∀ j k, A j k = A k j) ∧ (∀ j k, A j k = true → G.adj j k = true) ∧
      ∀ j, (Finset.univ.filter (fun k => A j k = true)).card = y j)

/-- The codegree of `a` and `b` in `A`. -/
def codeg (A : Fin m → Fin m → Bool) (a b : Fin m) : ℕ :=
  (Finset.univ.filter fun v => A a v = true ∧ A b v = true).card

/-- `x + e_a − e_b`. -/
def swapSeq (x : Fin m → ℕ) (a b : Fin m) : Fin m → ℕ :=
  Function.update (Function.update x a (x a + 1)) b (x b - 1)

/-- `P(Σ_i Bernoulli(p_i) = k)` for independent Bernoulli variables. -/
noncomputable def pbProb {N : ℕ} (p : Fin N → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => S.card = k),
    (∏ i ∈ S, p i) * ∏ i ∈ Sᶜ, (1 - p i)

/-! ### Leaves -/

/-- **II.1 (IM1)**: [IM] Theorem 1.2 on `K_m` at `β = β*(y)` (so `δ = 0`). `F_p` is real and positive (the
cumulants are real because `c_ℓ ∈ iˡℝ` and `Y`, `−Y` have the same law), and `N = F_p (1 + θ)` with
`|θ| ≤ c m^{−p}`. Follows from `count_formula`. -/
theorem im1_tame (p : ℕ) (hp : 1 ≤ p) (σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ y : Fin m → ℕ, IIone σ B C y →
      0 < FpSeq p σ y ∧ |(count (completeHost m) y : ℝ) - FpSeq p σ y| ≤ c * (m : ℝ) ^ (-(p : ℝ)) * FpSeq p σ y := by
  sorry

/-- **QINV (II.2).** A weighted signless Laplacian of `K_m` (`m ≥ 6`) with weights in `[w_min, w_max]` is invertible,
and `‖Q⁻¹‖_{∞→∞} ≤ Ξ(w_min/w_max) / ((m − 1) w_min)`. -/
theorem qinv (hm : 6 ≤ m) (w : Fin m → Fin m → ℝ) (wmin wmax : ℝ) (hmin : 0 < wmin)
    (hsymm : ∀ j k, w j k = w k j) (hw : ∀ j k, j ≠ k → wmin ≤ w j k ∧ w j k ≤ wmax) :
    IsUnit (slap w).det ∧
      ∀ j, ∑ k, |(slap w)⁻¹ j k| ≤ xi (wmin / wmax) / (((m : ℝ) - 1) * wmin) := by
  sorry

/-- **MV (II.3).** Let `w ∈ [w̲, w̄]` within `2T` of every pair sum `β_j + β_k`. If `‖Δ‖_∞ ≤ a` and
`ρ := a Ξ(w̲/w̄) / ((m − 1) w̲) < T`, then `F(β + η) = F(β) + Δ` for some `η` with `‖η‖_∞ ≤ ρ` and
`‖η‖₁ ≤ ‖Δ‖₁ Ξ / ((m − 1) w̲)`. (Continuation in `θ ∈ [0, 1]`, QINV for the averaged Jacobian.) -/
theorem mv (hm : 6 ≤ m) (β Δ : Fin m → ℝ) (a T wlo whi : ℝ) (hT : 0 < T) (hwlo : 0 < wlo)
    (hw : ∀ j k, j ≠ k → ∀ x, |x - (β j + β k)| ≤ 2 * T → wlo ≤ logisticDeriv x ∧ logisticDeriv x ≤ whi)
    (hΔ : ∀ j, |Δ j| ≤ a) (hρ : a * xi (wlo / whi) / (((m : ℝ) - 1) * wlo) < T) :
    ∃ η : Fin m → ℝ, (∀ j, degMap (β + η) j = degMap β j + Δ j) ∧
      (∀ j, |η j| ≤ a * xi (wlo / whi) / (((m : ℝ) - 1) * wlo)) ∧
      ∑ j, |η j| ≤ (∑ j, |Δ j|) * xi (wlo / whi) / (((m : ℝ) - 1) * wlo) := by
  sorry

/-- **Uniqueness of the β-model solution** on `K_m` (`m ≥ 3`): the Jacobian `Q_w` is positive definite, so `F` is
injective; hence any solution of `F(β) = y` is `β*(y)`. -/
theorem sol_unique (hm : 3 ≤ m) (y : Fin m → ℕ) (β : Fin m → ℝ) (h : ∀ j, degMap β j = y j) :
    betaStar y = β := by
  sorry

/-- **TAME-λ (II.4, two-sided form).** Let `D = λ(m − 1)` and `D̄ = (1 − λ)(m − 1)` with `0 < λ ≤ 1/2`. If a bulk
`Bk` of at least `(1 − δ)m` vertices has `|y_j − D| ≤ ηD`, every other vertex has `ε′ ≤ y_j/D ≤ K′` and
`(m − 1 − y_j)/D̄ ≥ ε′`, and `δ ≤ ε′/8`, `η ≤ 1/4`, `1/m ≤ ε′/16`, `ζ · 2¹⁰ e^{10C₁+10} < 1` with
`ζ = 2η + 2δ + 3δe^{2C₁}` and `C₁ = log(K′/ε′) + log(1/ε′) + 2`, then `y` is `(2C₁ + 2)`-tame. -/
theorem tame_lambda (hm : 6 ≤ m) (y : Fin m → ℕ) (lam ε' K' η δ : ℝ) (hlam0 : 0 < lam) (hlam : lam ≤ 1 / 2)
    (hε'0 : 0 < ε') (hε' : ε' ≤ 1 / 2) (hK' : 1 ≤ K') (Bk : Finset (Fin m))
    (hcard : (1 - δ) * m ≤ Bk.card)
    (hbulk : ∀ j ∈ Bk, |(y j : ℝ) - lam * ((m : ℝ) - 1)| ≤ η * (lam * ((m : ℝ) - 1)))
    (hout : ∀ j ∉ Bk, ε' ≤ (y j : ℝ) / (lam * ((m : ℝ) - 1)) ∧ (y j : ℝ) / (lam * ((m : ℝ) - 1)) ≤ K' ∧
      ε' ≤ (((m : ℝ) - 1) - y j) / ((1 - lam) * ((m : ℝ) - 1)))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε' / 8) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4) (hm' : 1 / (m : ℝ) ≤ ε' / 16)
    (hζ : (2 * η + 2 * δ + 3 * δ * Real.exp (2 * (Real.log (K' / ε') + Real.log (1 / ε') + 2))) * 2 ^ 10 *
      Real.exp (10 * (Real.log (K' / ε') + Real.log (1 / ε') + 2) + 10) < 1) :
    Tame (2 * (Real.log (K' / ε') + Real.log (1 / ε') + 2) + 2) y := by
  sorry

/-! ### SWAP (i): the switching `G ↦ G − bv + av` -/

theorem mem_factors_complete {A : Fin m → Fin m → Bool} {y : Fin m → ℕ} :
    A ∈ factors (completeHost m) y ↔ (∀ j k, A j k = A k j) ∧ (∀ j, A j j = false) ∧
      ∀ j, (Finset.univ.filter (fun k => A j k = true)).card = y j := by
  classical
  unfold factors
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, completeHost]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun j => ?_, fun j => by convert h3 j⟩
    by_contra h
    have := h2 j j (by simpa using h)
    simp at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun j k hjk => ?_, fun j => by convert h3 j⟩
    simp only [decide_eq_true_eq]
    rintro rfl
    rw [h2] at hjk; exact Bool.false_ne_true hjk

/-- Remove the edge `pv` and add the edge `qv`. -/
def sw (A : Fin m → Fin m → Bool) (p q v : Fin m) : Fin m → Fin m → Bool := fun i j =>
  if (i = p ∧ j = v) ∨ (i = v ∧ j = p) then false
  else if (i = q ∧ j = v) ∨ (i = v ∧ j = q) then true else A i j

section
variable {A : Fin m → Fin m → Bool} {p q v : Fin m}

theorem sw_symm (hs : ∀ j k, A j k = A k j) (i j : Fin m) : sw A p q v i j = sw A p q v j i := by
  unfold sw
  rw [hs i j]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem sw_loop (hl : ∀ j, A j j = false) (hvq : v ≠ q) (i : Fin m) : sw A p q v i i = false := by
  unfold sw
  split_ifs with h1 h2
  · rfl
  · exfalso
    rcases h2 with ⟨h1, h⟩ | ⟨h1, h⟩
    · exact hvq (h.symm.trans h1)
    · exact hvq (h1.symm.trans h)
  · exact hl i

theorem filter_sw_p (hpq : p ≠ q) (hvp : v ≠ p) :
    Finset.univ.filter (fun k => sw A p q v p k = true) = (Finset.univ.filter (fun k => A p k = true)).erase v := by
  ext k
  simp only [sw, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases hk : k = v
  · subst hk; simp [hvp.symm]
  · simp [hk, hpq, Ne.symm hvp]

theorem filter_sw_q (hpq : p ≠ q) (hvq : v ≠ q) :
    Finset.univ.filter (fun k => sw A p q v q k = true) = insert v (Finset.univ.filter (fun k => A q k = true)) := by
  ext k
  simp only [sw, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  by_cases hk : k = v
  · subst hk; simp [hpq.symm, Ne.symm hvq]
  · simp [hk, hpq.symm, Ne.symm hvq]

theorem filter_sw_v (hpq : p ≠ q) (hvp : v ≠ p) (hvq : v ≠ q) :
    Finset.univ.filter (fun k => sw A p q v v k = true) =
      insert q ((Finset.univ.filter (fun k => A v k = true)).erase p) := by
  ext k
  simp only [sw, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
  by_cases hkp : k = p
  · subst hkp; simp [hvp, hpq]
  · by_cases hkq : k = q
    · subst hkq; simp [hvq, hvp, hkp]
    · simp [hkp, hkq, hvp, hvq]

theorem filter_sw_other {i : Fin m} (hip : i ≠ p) (hiq : i ≠ q) (hiv : i ≠ v) :
    Finset.univ.filter (fun k => sw A p q v i k = true) = Finset.univ.filter (fun k => A i k = true) := by
  ext k
  simp [sw, hip, hiq, hiv]

theorem swapSeq_apply (y : Fin m → ℕ) (hpq : p ≠ q) (i : Fin m) :
    swapSeq y q p i = if i = p then y p - 1 else if i = q then y q + 1 else y i := by
  unfold swapSeq
  by_cases hip : i = p
  · subst hip; simp
  · by_cases hiq : i = q
    · subst hiq; simp [hip]
    · simp [hip, hiq]

theorem sw_mem_factors {y : Fin m → ℕ} (hA : A ∈ factors (completeHost m) y) (hpq : p ≠ q) (hvq : v ≠ q)
    (hpv : A p v = true) (hqv : A q v = false) : sw A p q v ∈ factors (completeHost m) (swapSeq y q p) := by
  rw [mem_factors_complete] at hA ⊢
  obtain ⟨hs, hl, hdeg⟩ := hA
  have hvp : v ≠ p := by
    rintro rfl; rw [hl] at hpv; exact Bool.false_ne_true hpv
  refine ⟨sw_symm hs, sw_loop hl hvq, fun i => ?_⟩
  rw [swapSeq_apply y hpq]
  by_cases hip : i = p
  · subst hip
    rw [filter_sw_p hpq hvp, Finset.card_erase_of_mem (by simp [hpv]), hdeg, ite_eq_left rfl]
  · by_cases hiq : i = q
    · subst hiq
      rw [filter_sw_q hpq hvq, Finset.card_insert_of_notMem (by simp [hqv]), hdeg, ite_eq_right hip, ite_eq_left rfl]
    · rw [ite_eq_right hip, ite_eq_right hiq]
      by_cases hiv : i = v
      · subst hiv
        have h1 : p ∈ Finset.univ.filter (fun k => A i k = true) := by simp [hs i p, hpv]
        have h2 : q ∉ (Finset.univ.filter (fun k => A i k = true)).erase p := by simp [hs i q, hqv]
        rw [filter_sw_v hpq hvp hvq, Finset.card_insert_of_notMem h2, Finset.card_erase_of_mem h1, hdeg]
        have : 0 < (Finset.univ.filter (fun k => A i k = true)).card := Finset.card_pos.2 ⟨p, h1⟩
        rw [hdeg] at this; omega
      · rw [filter_sw_other hip hiq hiv, hdeg]

theorem sw_sw (hs : ∀ j k, A j k = A k j) (hpv : A p v = true) (hqv : A q v = false) :
    sw (sw A p q v) q p v = A := by
  funext i j
  unfold sw
  split_ifs with h1 h2
  · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hqv.symm
    · rw [hs]; exact hqv.symm
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpv.symm
    · rw [hs]; exact hpv.symm
  all_goals rfl

theorem deg_split (hl : ∀ j, A j j = false) (p q : Fin m) :
    (Finset.univ.filter (fun k => A p k = true)).card = (if A p q = true then 1 else 0) + codeg A p q +
      (Finset.univ.filter (fun v => A p v = true ∧ A q v = false ∧ v ≠ q)).card := by
  unfold codeg
  simp only [Finset.card_filter]
  have h : ∀ v, (if A p v = true then 1 else 0 : ℕ) = (if v = q then (if A p v = true then 1 else 0) else 0) +
      (if A p v = true ∧ A q v = true then 1 else 0) + (if A p v = true ∧ A q v = false ∧ v ≠ q then 1 else 0) := by
    intro v
    by_cases hv : v = q
    · subst hv; simp [hl]
    · cases h1 : A p v <;> cases h2 : A q v <;> simp [hv]
  rw [Finset.sum_congr rfl fun v _ => h v, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

end

theorem swapSeq_swapSeq (x : Fin m → ℕ) {a b : Fin m} (hab : a ≠ b) (hb : 1 ≤ x b) :
    swapSeq (swapSeq x a b) b a = x := by
  funext i
  rw [swapSeq_apply _ hab]
  have e := swapSeq_apply x hab.symm
  by_cases hia : i = a
  · subst hia; rw [e, e, ite_eq_right hab, ite_eq_left rfl]; simp
  · by_cases hib : i = b
    · subst hib; rw [ite_eq_right hia, ite_eq_left rfl, e, ite_eq_left rfl]; omega
    · rw [ite_eq_right hia, ite_eq_right hib, e, ite_eq_right hib, ite_eq_right hia]

theorem swap_identity_aux (x : Fin m → ℕ) (a b : Fin m) (hab : a ≠ b) (hb : 1 ≤ x b) :
    ∑ A ∈ factors (completeHost m) x, ((x b : ℤ) - codeg A a b - if A a b = true then 1 else 0) =
      ∑ A ∈ factors (completeHost m) (swapSeq x a b),
        ((swapSeq x a b a : ℤ) - codeg A a b - if A a b = true then 1 else 0) := by
  classical
  set S : (Fin m → Fin m → Bool) → Finset (Fin m) :=
    fun A => Finset.univ.filter (fun v => A b v = true ∧ A a v = false ∧ v ≠ a) with hS
  set S' : (Fin m → Fin m → Bool) → Finset (Fin m) :=
    fun A => Finset.univ.filter (fun v => A a v = true ∧ A b v = false ∧ v ≠ b) with hS'
  have hF : ∀ A ∈ factors (completeHost m) x,
      ((x b : ℤ) - codeg A a b - if A a b = true then 1 else 0) = ((S A).card : ℤ) := by
    intro A hA
    obtain ⟨hs, hl, hdeg⟩ := mem_factors_complete.1 hA
    have h := deg_split hl b a
    rw [hdeg, hs b a] at h
    have hc : codeg A b a = codeg A a b := by unfold codeg; congr 1; ext v; simp [and_comm]
    rw [hc] at h
    rw [h]; push_cast; ring
  have hF' : ∀ A ∈ factors (completeHost m) (swapSeq x a b),
      ((swapSeq x a b a : ℤ) - codeg A a b - if A a b = true then 1 else 0) = ((S' A).card : ℤ) := by
    intro A hA
    obtain ⟨hs, hl, hdeg⟩ := mem_factors_complete.1 hA
    have h := deg_split hl a b
    rw [hdeg] at h
    rw [h]; push_cast; ring
  rw [Finset.sum_congr rfl hF, Finset.sum_congr rfl hF', ← Nat.cast_sum, ← Nat.cast_sum, ← Finset.card_sigma,
    ← Finset.card_sigma]
  congr 1
  refine Finset.card_nbij' (fun z => ⟨sw z.1 b a z.2, z.2⟩) (fun z => ⟨sw z.1 a b z.2, z.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨A, v⟩ hz
    rw [Finset.mem_coe, Finset.mem_sigma] at hz
    obtain ⟨hA, hv⟩ := hz
    dsimp only at hA hv
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hbv, hav, hva⟩ := hv
    obtain ⟨hs, hl, -⟩ := mem_factors_complete.1 hA
    have hvb : v ≠ b := by rintro rfl; rw [hl] at hbv; exact Bool.false_ne_true hbv
    rw [Finset.mem_coe, Finset.mem_sigma]
    refine ⟨sw_mem_factors hA hab.symm hva hbv hav, ?_⟩
    show v ∈ S' (sw A b a v)
    rw [hS']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, hvb⟩
    · simp [sw, hab, hva.symm]
    · simp [sw]
  · rintro ⟨A, v⟩ hz
    rw [Finset.mem_coe, Finset.mem_sigma] at hz
    obtain ⟨hA, hv⟩ := hz
    dsimp only at hA hv
    simp only [hS', Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hav, hbv, hvb⟩ := hv
    obtain ⟨hs, hl, -⟩ := mem_factors_complete.1 hA
    have hva : v ≠ a := by rintro rfl; rw [hl] at hav; exact Bool.false_ne_true hav
    have := sw_mem_factors hA hab hvb hav hbv
    rw [swapSeq_swapSeq x hab hb] at this
    rw [Finset.mem_coe, Finset.mem_sigma]
    refine ⟨this, ?_⟩
    show v ∈ S (sw A a b v)
    rw [hS]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, hva⟩
    · simp [sw, hab.symm, hvb.symm]
    · simp [sw]
  · rintro ⟨A, v⟩ hz
    rw [Finset.mem_coe, Finset.mem_sigma] at hz
    obtain ⟨hA, hv⟩ := hz
    dsimp only at hA hv ⊢
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hs, -, -⟩ := mem_factors_complete.1 hA
    simp only [sw_sw hs hv.1 hv.2.1]
  · rintro ⟨A, v⟩ hz
    rw [Finset.mem_coe, Finset.mem_sigma] at hz
    obtain ⟨hA, hv⟩ := hz
    dsimp only at hA hv ⊢
    simp only [hS', Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hs, -, -⟩ := mem_factors_complete.1 hA
    simp only [sw_sw hs hv.1 hv.2.1]

/-- **SWAP (i) (II.5), the exact identity.** For `x′ = x + e_a − e_b` (`x_b ≥ 1`), double counting the switchings
`G ↦ G − bv + av` gives `N(x) E_x[x_b − codeg(a, b) − 1{ab}] = N(x′) E_{x′}[x′_a − codeg(a, b) − 1{ab}]`. -/
theorem swap_identity (x : Fin m → ℕ) (a b : Fin m) (hab : a ≠ b) (hb : 1 ≤ x b) :
    ∑ A ∈ factors (completeHost m) x, ((x b : ℤ) - codeg A a b - if A a b = true then 1 else 0) =
      ∑ A ∈ factors (completeHost m) (swapSeq x a b),
        ((swapSeq x a b a : ℤ) - codeg A a b - if A a b = true then 1 else 0) :=
  swap_identity_aux x a b hab hb

/-- **SWAP (ii) (II.5), the asymptotic form.** If `x` and `x′ = x + e_a − e_b` both satisfy II.1, then
`N(x′)/N(x) = e^{β_b − β_a}(1 + θ)` with `|θ| ≤ c₁/(λ_res m)` and `β = β*(x)`. Uses [IM] Theorem 1.4 twice (at
`K_m` and at `K_m − av` with `β*(x)`) and MV (b). -/
theorem swap_asymp (σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ c₁ : ℝ, ∀ m ≥ m₀, ∀ x : Fin m → ℕ, ∀ a b : Fin m, a ≠ b → 1 ≤ x b →
      IIone σ B C x → IIone σ B C (swapSeq x a b) →
        |(count (completeHost m) (swapSeq x a b) : ℝ) / count (completeHost m) x -
            Real.exp (betaStar x b - betaStar x a)| ≤
          c₁ / (density (completeHost m) x * m) * Real.exp (betaStar x b - betaStar x a) := by
  sorry

/-- **Poisson-binomial mode bound** (used in RD, IV.2 (ii)). If `Σ p_i = μ ∈ ℕ`, then `μ` is a mode ([Da]), and
Chebyshev gives `P(X = μ) ≥ (3/4) / (4√V + 1)` with `V = Σ p_i (1 − p_i)`. -/
theorem pb_mode {N : ℕ} (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (μ : ℕ) (hμ : ∑ i, p i = μ) :
    (3 / 4) / (4 * Real.sqrt (∑ i, p i * (1 - p i)) + 1) ≤ pbProb p μ := by
  sorry

end RegularSampling.IM
