/-
  Redistribution of the linear and quadratic parts of the shifted exponent ([IM] §4.3, Lemma `redistribution`;
  Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731). On the range of `T′ = T P` (`P` a coordinate
  projection), `Π = T P T⁻¹` fixes every point, so a linear form `A·u` equals `(ΠᵀA)·u`, and a quadratic form `uᵀBu`
  equals `uᵀ(ΠᵀBΠ)u`. Quadratic forms are written in pair form `Σ_{j,k} γ_jk (u_j + u_k)²` (as in `RG`):
  * `pairMat γ`: the symmetric matrix of a pair form;
  * `polar Γ`: a pair form with matrix `Γ`, for symmetric `Γ`.
-/
import RegularSampling.Analysis.IMProof.GenR

namespace RegularSampling.IM

namespace IBoundAux

open Finset Matrix

variable {m : ℕ}

/-- The pair form `Σ_{j,k} γ_jk (u_j + u_k)²`. -/
noncomputable def pairForm (γ : Fin m → Fin m → ℂ) (u : Fin m → ℝ) : ℂ :=
  ∑ p : Fin m × Fin m, γ p.1 p.2 * ((u p.1 : ℂ) + u p.2) ^ 2

/-- The matrix of a pair form: `(pairMat γ)_jk = γ_jk + γ_kj + 1[j = k] Σ_l (γ_jl + γ_lj)`. -/
noncomputable def pairMat (γ : Fin m → Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  fun j k => γ j k + γ k j + if j = k then ∑ l, (γ j l + γ l j) else 0

/-- The quadratic form `uᵀ Γ u`. -/
noncomputable def quad (Γ : Matrix (Fin m) (Fin m) ℂ) (u : Fin m → ℝ) : ℂ := ∑ j, ∑ k, Γ j k * u j * u k

theorem pairForm_eq_quad (γ : Fin m → Fin m → ℂ) (u : Fin m → ℝ) : pairForm γ u = quad (pairMat γ) u := by
  unfold pairForm quad pairMat
  rw [Fintype.sum_prod_type]
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ j, ∑ k, γ j k * (u j : ℂ) * u j := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ j, ∑ k, γ j k * (u k : ℂ) * u k := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ j, ∑ k, γ j k * (u j : ℂ) * u k := ⟨_, rfl⟩
  have hL : ∑ j, ∑ k, γ j k * ((u j : ℂ) + u k) ^ 2 = a + b + 2 * c := by
    rw [ha, hb, hc, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  have hR1 : ∑ j, ∑ k, γ k j * (u j : ℂ) * u k = c := by
    rw [hc, sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  have hdiag : ∀ j, ∑ k, (if j = k then ∑ l, (γ j l + γ l j) else 0) * (u j : ℂ) * u k =
      (∑ l, (γ j l + γ l j)) * u j * u j := fun j => by
    rw [sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (mem_univ j) h)]
    simp
  have hR2 : ∑ j, ∑ k, (if j = k then ∑ l, (γ j l + γ l j) else 0) * (u j : ℂ) * u k = a + b := by
    rw [sum_congr rfl fun j _ => hdiag j]
    simp only [sum_add_distrib, add_mul, sum_mul]
    rw [ha, hb]
    congr 1
    rw [sum_comm]
  have hsplit : ∑ j, ∑ k, (γ j k + γ k j + if j = k then ∑ l, (γ j l + γ l j) else 0) * (u j : ℂ) * u k =
      c + ∑ j, ∑ k, γ k j * (u j : ℂ) * u k +
        ∑ j, ∑ k, (if j = k then ∑ l, (γ j l + γ l j) else 0) * (u j : ℂ) * u k := by
    rw [hc, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [hL, hsplit, hR1, hR2]
  ring

/-- A pair form with matrix `Γ` (for symmetric `Γ`): `γ_jk = Γ_jk` for `j < k`, `γ_jj = (Γ_jj − Σ_{l≠j} Γ_jl)/4`. -/
noncomputable def polar (Γ : Matrix (Fin m) (Fin m) ℂ) : Fin m → Fin m → ℂ :=
  fun j k => if j < k then Γ j k else if j = k then (Γ j j - ∑ l ∈ univ.erase j, Γ j l) / 4 else 0

theorem polar_diag (Γ : Matrix (Fin m) (Fin m) ℂ) (j : Fin m) :
    polar Γ j j = (Γ j j - ∑ l ∈ univ.erase j, Γ j l) / 4 := by simp [polar]

theorem polar_off (Γ : Matrix (Fin m) (Fin m) ℂ) (hΓ : ∀ j k, Γ j k = Γ k j) {j l : Fin m} (h : l ≠ j) :
    polar Γ j l + polar Γ l j = Γ j l := by
  unfold polar
  rcases lt_or_gt_of_ne h with h' | h'
  · simp [h', not_lt.2 h'.le, h, Ne.symm h, hΓ l j]
  · simp [h', not_lt.2 h'.le, h, Ne.symm h]

theorem pairMat_polar (Γ : Matrix (Fin m) (Fin m) ℂ) (hΓ : ∀ j k, Γ j k = Γ k j) : pairMat (polar Γ) = Γ := by
  funext j k
  unfold pairMat
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    rw [← add_sum_erase _ _ (mem_univ j)]
    have h2 : ∑ l ∈ univ.erase j, (polar Γ j l + polar Γ l j) = ∑ l ∈ univ.erase j, Γ j l :=
      sum_congr rfl fun l hl => polar_off Γ hΓ (ne_of_mem_erase hl)
    rw [h2, polar_diag]
    ring
  · simp only [hjk, ↓reduceIte, add_zero]
    exact polar_off Γ hΓ (Ne.symm hjk)

theorem polar_eq (Γ : Matrix (Fin m) (Fin m) ℂ) (hΓ : ∀ j k, Γ j k = Γ k j) (u : Fin m → ℝ) :
    pairForm (polar Γ) u = quad Γ u := by
  rw [pairForm_eq_quad, pairMat_polar Γ hΓ]

theorem norm_polar_diag_le (Γ : Matrix (Fin m) (Fin m) ℂ) (j : Fin m) :
    ‖(Γ j j - ∑ l ∈ univ.erase j, Γ j l) / 4‖ ≤ (∑ k, ‖Γ j k‖) / 4 := by
  rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [← add_sum_erase _ _ (mem_univ j)]
  gcongr
  exact norm_sum_le _ _

/-- Row sums of `|polar Γ|` are at most twice those of `|Γ|`. -/
theorem polar_row_le (Γ : Matrix (Fin m) (Fin m) ℂ) (j : Fin m) :
    ∑ k, ‖polar Γ j k‖ ≤ 2 * ∑ k, ‖Γ j k‖ := by
  have h1 : ∀ k, ‖polar Γ j k‖ ≤ ‖Γ j k‖ + (if j = k then (∑ k, ‖Γ j k‖) / 4 else 0) := fun k => by
    unfold polar
    by_cases h : j < k
    · simp [h, h.ne]
    · by_cases h' : j = k
      · subst h'; simp only [lt_irrefl, ↓reduceIte]
        have := norm_polar_diag_le Γ j
        linarith [norm_nonneg (Γ j j)]
      · simp [h, h']
  refine (sum_le_sum fun k _ => h1 k).trans ?_
  rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ _)]
  have : 0 ≤ ∑ k, ‖Γ j k‖ := sum_nonneg fun _ _ => norm_nonneg _
  linarith

/-- Column sums of `|polar Γ|`, for symmetric `Γ`. -/
theorem polar_col_le (Γ : Matrix (Fin m) (Fin m) ℂ) (hΓ : ∀ j k, Γ j k = Γ k j) (k : Fin m) :
    ∑ j, ‖polar Γ j k‖ ≤ 2 * ∑ j, ‖Γ k j‖ := by
  have h1 : ∀ j, ‖polar Γ j k‖ ≤ ‖Γ k j‖ + (if j = k then (∑ j, ‖Γ k j‖) / 4 else 0) := fun j => by
    unfold polar
    by_cases h : j < k
    · simp [h, h.ne, hΓ j k]
    · by_cases h' : j = k
      · subst h'; simp only [lt_irrefl, ↓reduceIte]
        have := norm_polar_diag_le Γ j
        linarith [norm_nonneg (Γ j j)]
      · simp [h, h']
  refine (sum_le_sum fun j _ => h1 j).trans ?_
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)]
  have : 0 ≤ ∑ j, ‖Γ k j‖ := sum_nonneg fun _ _ => norm_nonneg _
  linarith

/-! ### Redistribution -/

/-- The complexification of a real matrix. -/
noncomputable def cplx (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℂ := fun j k => (M j k : ℂ)

theorem quad_eq_dot (Γ : Matrix (Fin m) (Fin m) ℂ) (u : Fin m → ℝ) :
    quad Γ u = dotProduct (fun j => (u j : ℂ)) (Γ *ᵥ fun j => (u j : ℂ)) := by
  unfold quad
  simp only [dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

theorem cplx_mulVec (M : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    cplx M *ᵥ (fun j => (u j : ℂ)) = fun j => ((M *ᵥ u) j : ℂ) := by
  funext j
  simp [cplx, mulVec, dotProduct]

/-- If `Π u = u`, then `(ΠᵀA)·u = A·u`. -/
theorem lin_redist (Pi : Matrix (Fin m) (Fin m) ℝ) (A : Fin m → ℂ) (u : Fin m → ℝ) (hu : Pi *ᵥ u = u) :
    ∑ j, (∑ l, (Pi l j : ℂ) * A l) * u j = ∑ l, A l * u l := by
  have e : ∀ l, ∑ j, (Pi l j : ℂ) * u j = u l := fun l => by
    have := congrFun hu l
    simp only [mulVec, dotProduct] at this
    rw [← this]; push_cast; rfl
  calc ∑ j, (∑ l, (Pi l j : ℂ) * A l) * u j = ∑ l, A l * ∑ j, (Pi l j : ℂ) * u j := by
        simp only [sum_mul, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring
    _ = ∑ l, A l * u l := sum_congr rfl fun l _ => by rw [e l]

/-- If `Π u = u`, then `uᵀ(ΠᵀBΠ)u = uᵀBu`. -/
theorem quad_redist (Pi : Matrix (Fin m) (Fin m) ℝ) (Bm : Matrix (Fin m) (Fin m) ℂ) (u : Fin m → ℝ)
    (hu : Pi *ᵥ u = u) : quad ((cplx Pi).transpose * Bm * cplx Pi) u = quad Bm u := by
  have hPu : cplx Pi *ᵥ (fun j => (u j : ℂ)) = fun j => (u j : ℂ) := by rw [cplx_mulVec, hu]
  rw [quad_eq_dot, quad_eq_dot, ← mulVec_mulVec, ← mulVec_mulVec, hPu, dotProduct_mulVec, vecMul_transpose, hPu]

end IBoundAux

end RegularSampling.IM
