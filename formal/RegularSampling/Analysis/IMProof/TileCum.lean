/-
  The cumulants of `R̃_ℓ(T′X)`, `X ~ N(0, I/τ)`, as cumulants of a polynomial in linear forms ([IM] Theorem `maxcumcor`,
  §2; Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731): with the forms
  `b_p = τ^{1/2}(T′_{p₁·} + T′_{p₂·})` (so `b_p · X = τ^{1/2}((T′X)_{p₁} + (T′X)_{p₂})`) and the coefficients
  `c₁(j,j) = ℓ_j/(2τ^{1/2})`, `c₂(j,k) = (γ_jk + γ_kj)/τ` (`j < k`), `c₂(j,j) = γ_jj/τ`, `c_ℓ(j,k) = c_ℓ(μ_jk)/τ^{ℓ/2}`
  on the edges,
    `κ_r(R̃_ℓ(T′X)) = κ_r(linPoly b ℓ c)` under the covariance `I/τ` (`cum_polyRG_eq`).
-/
import RegularSampling.Analysis.IMProof.GenBox
import RegularSampling.Analysis.IMProof.LinCum

namespace RegularSampling.IM

namespace IBoundAux

open Finset Matrix MainAux CumAux FlCAux

variable {m : ℕ}

/-- The forms `b_p = τ^{1/2}(T′_{p₁·} + T′_{p₂·})`. -/
noncomputable def bT (T' : Matrix (Fin m) (Fin m) ℝ) (τ : ℝ) (p : Fin m × Fin m) : Fin m → ℂ :=
  fun k => ((Real.sqrt τ : ℝ) : ℂ) * ((T' p.1 k : ℂ) + T' p.2 k)

/-- The coefficients of `R̃_ℓ` against the forms `b_p`. -/
noncomputable def cRG (E : Finset (Fin m × Fin m)) (lin : Fin m → ℂ) (γ : Fin m → Fin m → ℂ)
    (μ : Fin m × Fin m → ℂ) (τ : ℝ) : ℕ → Fin m → Fin m → ℂ := fun ℓ j k =>
  if ℓ = 1 then lin j / (2 * ((Real.sqrt τ : ℝ) : ℂ))
  else if ℓ = 2 then (if j < k then (γ j k + γ k j) / (τ : ℂ) else if j = k then γ j j / (τ : ℂ) else 0)
  else if (j, k) ∈ E then tcC ℓ (μ (j, k)) / ((Real.sqrt τ : ℝ) : ℂ) ^ ℓ else 0

theorem evalR_linF (x : Fin m → ℝ) (a : Fin m → ℂ) : evalR x (linF a) = ∑ j, a j * x j := by
  unfold evalR linF
  simp

theorem evalR_linF_bT (T' : Matrix (Fin m) (Fin m) ℝ) (τ : ℝ) (x : Fin m → ℝ) (p : Fin m × Fin m) :
    evalR x (linF (bT T' τ p)) = ((Real.sqrt τ : ℝ) : ℂ) * (((T' *ᵥ x) p.1 : ℂ) + (T' *ᵥ x) p.2) := by
  rw [evalR_linF]
  simp only [bT, mulVec, dotProduct]
  push_cast
  rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

/-- Sum over ordered pairs of a symmetric-pair expression, folded onto `j ≤ k`. -/
theorem sum_pairs_fold (γ f : Fin m → Fin m → ℂ) (hf : ∀ j k, f j k = f k j) :
    ∑ p : Fin m × Fin m, γ p.1 p.2 * f p.1 p.2 =
      ∑ p : Fin m × Fin m, (if p.1 < p.2 then γ p.1 p.2 + γ p.2 p.1 else if p.1 = p.2 then γ p.1 p.1 else 0) *
        f p.1 p.2 := by
  have hsplit : ∀ p : Fin m × Fin m, γ p.1 p.2 * f p.1 p.2 =
      (if p.1 < p.2 then γ p.1 p.2 * f p.1 p.2 else 0) + (if p.1 = p.2 then γ p.1 p.2 * f p.1 p.2 else 0) +
        (if p.2 < p.1 then γ p.1 p.2 * f p.1 p.2 else 0) := fun p => by
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have hswap : ∑ p : Fin m × Fin m, (if p.2 < p.1 then γ p.1 p.2 * f p.1 p.2 else 0) =
      ∑ p : Fin m × Fin m, (if p.1 < p.2 then γ p.2 p.1 * f p.1 p.2 else 0) := by
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => ?_
    rcases p with ⟨a, b⟩
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [hf a b]
    by_cases hab : b < a <;> simp [hab]
  rw [sum_congr rfl fun p _ => hsplit p, sum_add_distrib, sum_add_distrib, hswap, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rcases lt_trichotomy p.1 p.2 with h | h | h
  · simp [h, h.ne, not_lt.2 h.le]; ring
  · simp [h]
  · simp [h, h.ne', not_lt.2 h.le]

theorem evalR_linPoly (x : Fin m → ℝ) (b : Fin m × Fin m → Fin m → ℂ) (ℓhat : ℕ) (c : ℕ → Fin m → Fin m → ℂ) :
    evalR x (linPoly b ℓhat c) =
      ∑ t : Fin (max ℓhat 2 + 1) × (Fin m × Fin m), coefW ℓhat c t.1 t.2 * evalR x (linF (b t.2)) ^ (t.1 : ℕ) := by
  unfold linPoly evalR
  simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_C]

/-- **`R̃_ℓ(T′x)` as `linPoly`** (evaluation identity), for any `u` with `b_p · x = τ^{1/2}(u_{p₁} + u_{p₂})`. -/
theorem linPoly_eval_core (E : Finset (Fin m × Fin m)) (hE : ∀ q ∈ E, q.1 < q.2) (lin : Fin m → ℂ)
    (γ : Fin m → Fin m → ℂ) (μ : Fin m × Fin m → ℂ) {τ : ℝ} (hτ : 0 < τ) (b : Fin m × Fin m → Fin m → ℂ)
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (x u : Fin m → ℝ)
    (e : ∀ p, evalR x (linF (b p)) = ((Real.sqrt τ : ℝ) : ℂ) * ((u p.1 : ℂ) + u p.2)) :
    evalR x (linPoly b ℓ (cRG E lin γ μ τ)) = evalR u (polyRG E lin γ μ ℓ) := by
  set st : ℂ := ((Real.sqrt τ : ℝ) : ℂ) with hst
  have hst0 : st ≠ 0 := by
    rw [hst]; exact_mod_cast (Real.sqrt_pos.2 hτ).ne'
  have hst2 : st ^ 2 = (τ : ℂ) := by
    rw [hst, ← Complex.ofReal_pow, Real.sq_sqrt hτ.le]
  have hmax : max ℓ 2 = ℓ := max_eq_left hℓ
  rw [evalR_polyRG, evalR_linPoly]
  simp only [e]
  rw [Fintype.sum_prod_type]
  -- reindex the degrees
  have hdeg : ∀ g : ℕ → ℂ, ∑ d : Fin (max ℓ 2 + 1), g d = g 0 + g 1 + g 2 + ∑ d ∈ Icc 3 ℓ, g d := fun g => by
    rw [Fin.sum_univ_eq_sum_range (fun d => g d), hmax, range_eq_Ico,
      ← sum_Ico_consecutive _ (by omega : 0 ≤ 3) (by omega : 3 ≤ ℓ + 1), Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero]
  rw [hdeg fun d => ∑ p : Fin m × Fin m, coefW ℓ (cRG E lin γ μ τ) d p * (st * ((u p.1 : ℂ) + u p.2)) ^ d]
  -- degree 0
  have h0 : ∑ p : Fin m × Fin m, coefW ℓ (cRG E lin γ μ τ) 0 p * (st * ((u p.1 : ℂ) + u p.2)) ^ 0 = 0 := by
    simp [coefW]
  -- degree 1
  have h1 : ∑ p : Fin m × Fin m, coefW ℓ (cRG E lin γ μ τ) 1 p * (st * ((u p.1 : ℂ) + u p.2)) ^ 1 =
      ∑ j, lin j * u j := by
    simp only [coefW_one, pow_one, ite_mul, zero_mul]
    rw [← sum_filter]
    have : (univ.filter fun p : Fin m × Fin m => p.1 = p.2) = univ.image fun j => (j, j) := by
      ext p; simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro h; exact ⟨p.1, by ext <;> simp [h]⟩
      · rintro ⟨j, rfl⟩; rfl
    rw [this, sum_image fun a _ b _ h => by simpa using h]
    refine sum_congr rfl fun j _ => ?_
    simp only [cRG, ↓reduceIte]
    field_simp
    ring
  -- degree 2
  have h2 : ∑ p : Fin m × Fin m, coefW ℓ (cRG E lin γ μ τ) 2 p * (st * ((u p.1 : ℂ) + u p.2)) ^ 2 =
      ∑ p : Fin m × Fin m, γ p.1 p.2 * ((u p.1 : ℂ) + u p.2) ^ 2 := by
    rw [sum_pairs_fold γ (fun j k => ((u j : ℂ) + u k) ^ 2) (fun j k => by ring)]
    refine sum_congr rfl fun p _ => ?_
    rw [coefW_two]
    simp only [cRG, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, mul_pow, hst2]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, h.le]; field_simp
    · simp [h]; field_simp
    · simp [h, not_le.2 h, not_lt.2 h.le, h.ne']
  -- degrees `3..ℓ`
  have h3 : ∑ d ∈ Icc 3 ℓ, ∑ p : Fin m × Fin m, coefW ℓ (cRG E lin γ μ τ) d p * (st * ((u p.1 : ℂ) + u p.2)) ^ d =
      ∑ q ∈ E, ∑ k ∈ Icc 3 ℓ, tcC k (μ q) * ((u q.1 : ℂ) + u q.2) ^ k := by
    rw [sum_comm]
    have hE' : ∀ d ∈ Icc 3 ℓ, ∀ p : Fin m × Fin m, coefW ℓ (cRG E lin γ μ τ) d p * (st * ((u p.1 : ℂ) + u p.2)) ^ d =
        if p ∈ E then tcC d (μ p) * ((u p.1 : ℂ) + u p.2) ^ d else 0 := fun d hd p => by
      have hd' := mem_Icc.1 hd
      rw [coefW_high _ hd]
      simp only [cRG, show d ≠ 1 by omega, show d ≠ 2 by omega, ↓reduceIte]
      by_cases hp : p ∈ E
      · have hlt := hE p hp
        simp only [hlt, ↓reduceIte, hp, mul_pow]
        field_simp
        rw [hst]
      · simp only [hp, ↓reduceIte]
        split_ifs <;> simp
    rw [sum_congr rfl fun p _ => sum_congr rfl fun d hd => hE' d hd p]
    simp only [sum_ite_irrel, sum_const_zero]
    rw [← sum_filter]
    congr 1
    ext p; simp
  rw [h0, h1, h2, h3, zero_add]

theorem evalR_linPoly_eq (E : Finset (Fin m × Fin m)) (hE : ∀ q ∈ E, q.1 < q.2) (lin : Fin m → ℂ)
    (γ : Fin m → Fin m → ℂ) (μ : Fin m × Fin m → ℂ) {τ : ℝ} (hτ : 0 < τ) (T' : Matrix (Fin m) (Fin m) ℝ)
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (x : Fin m → ℝ) :
    evalR x (linPoly (bT T' τ) ℓ (cRG E lin γ μ τ)) = evalR (T' *ᵥ x) (polyRG E lin γ μ ℓ) :=
  linPoly_eval_core E hE lin γ μ hτ (bT T' τ) ℓ hℓ x (T' *ᵥ x) (evalR_linF_bT T' τ x)

/-- **The cumulants of `R̃_ℓ(T′X)` as cumulants of `linPoly`**. -/
theorem cum_polyRG_eq (E : Finset (Fin m × Fin m)) (hE : ∀ q ∈ E, q.1 < q.2) (lin : Fin m → ℂ)
    (γ : Fin m → Fin m → ℂ) (μ : Fin m × Fin m → ℂ) {τ : ℝ} (hτ : 0 < τ) (T' : Matrix (Fin m) (Fin m) ℝ)
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (r : ℕ) :
    cumulant (fun s => Efull τ fun x => evalR (T' *ᵥ x) (polyRG E lin γ μ ℓ) ^ s) r =
      kappaPoly (τ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) (linPoly (bT T' τ) ℓ (cRG E lin γ μ τ)) r := by
  unfold kappaPoly
  congr 1
  funext s
  have hQ : (τ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := Matrix.PosDef.one.smul hτ
  have hT1 : (1 : Matrix (Fin m) (Fin m) ℝ).transpose * (τ⁻¹ • (τ • (1 : Matrix (Fin m) (Fin m) ℝ))) * 1 = 1 := by
    rw [smul_smul, inv_mul_cancel₀ hτ.ne', one_smul, transpose_one, Matrix.one_mul, Matrix.one_mul]
  have h := gaussExp_eq_Efull hQ hτ hT1 ((linPoly (bT T' τ) ℓ (cRG E lin γ μ τ)) ^ s)
  have hinv : (τ • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ = τ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul, Matrix.one_mul, inv_mul_cancel₀ hτ.ne', one_smul]
  rw [hinv] at h
  rw [h]
  congr 1
  funext x
  rw [one_mulVec]
  unfold evalR
  rw [map_pow]
  congr 1
  exact (evalR_linPoly_eq E hE lin γ μ hτ T' ℓ hℓ x).symm

end IBoundAux

end RegularSampling.IM
