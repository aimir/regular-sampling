/-
  `A^{−1/2}` for a positive definite `A` with dominant diagonal ([IM] Theorem A.1, [mother, Lemma 4.9], case
  `n_⊥ = 0`), via `A^{−1/2} = (2/π) ∫_0^∞ (t² + A)⁻¹ dt` and the entrywise resolvent bounds of `InvBounds.lean`:
  * `fm f = U diag(f(λ_i)) Uᵀ` (spectral theorem), multiplicative in `f`;
  * `∫_0^∞ (t² + λ)⁻¹ dt = (π/2) λ^{−1/2}`, so `T := fm (λ ↦ λ^{−1/2})` has `T_jk = (2/π) ∫_0^∞ ((t² + A)⁻¹)_jk dt`;
  * `|((t² + A)⁻¹)_jk| ≤ (ω'γ/m)/(t² + d)²` (`j ≠ k`) and the same for `((t² + A)⁻¹)_jj − 1/(t² + A_jj)`, so
    `|T_jk − δ_jk A_jj^{−1/2}| ≤ ω'γ d^{−3/2}/m`.
-/
import RegularSampling.Analysis.IMProof.InvBounds

namespace RegularSampling.IM

namespace SqrtAux

open Finset Matrix MeasureTheory

variable {m : ℕ}

theorem integrable_inv_sq_add {lam : ℝ} (hl : 0 < lam) : Integrable fun t : ℝ => (t ^ 2 + lam)⁻¹ := by
  refine (integrable_inv_one_add_sq.const_mul (1 + lam⁻¹)).mono'
    ((((continuous_pow 2).add continuous_const).inv₀ fun t =>
      ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg t) hl)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : 0 < t ^ 2 + lam := by positivity
  have h2 : 0 < 1 + t ^ 2 := by positivity
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h1 h2]
  have : 0 ≤ t ^ 2 * lam⁻¹ := by positivity
  have e : (1 + lam⁻¹) * (t ^ 2 + lam) = t ^ 2 + lam + t ^ 2 * lam⁻¹ + 1 := by field_simp; ring
  nlinarith

/-- `∫_0^∞ (t² + λ)⁻¹ dt = (π/2) λ^{−1/2}`. -/
theorem integral_inv_sq_add {lam : ℝ} (hl : 0 < lam) :
    ∫ t in Set.Ioi (0 : ℝ), (t ^ 2 + lam)⁻¹ = Real.pi / 2 * lam ^ (-(1 : ℝ) / 2) := by
  have hs := Real.sqrt_pos.mpr hl
  have h := integral_comp_mul_left_Ioi (fun t : ℝ => (t ^ 2 + lam)⁻¹) 0 hs
  simp only [mul_zero] at h
  have h2 : ∫ u in Set.Ioi (0 : ℝ), ((Real.sqrt lam * u) ^ 2 + lam)⁻¹ = lam⁻¹ * (Real.pi / 2) := by
    have e : ∀ u : ℝ, ((Real.sqrt lam * u) ^ 2 + lam)⁻¹ = lam⁻¹ * (1 + u ^ 2)⁻¹ := fun u => by
      rw [mul_pow, Real.sq_sqrt hl.le]; field_simp; ring
    simp_rw [e]
    rw [integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
  rw [h2, smul_eq_mul] at h
  have h3 : ∫ t in Set.Ioi (0 : ℝ), (t ^ 2 + lam)⁻¹ = Real.sqrt lam * (lam⁻¹ * (Real.pi / 2)) := by
    rw [h]; field_simp
  rw [h3, show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hl.le, ← Real.sqrt_eq_rpow]
  have hsq : lam = Real.sqrt lam ^ 2 := (Real.sq_sqrt hl.le).symm
  rw [hsq]
  field_simp
  rw [Real.sqrt_sq hs.le]

/-! ### Spectral calculus -/

section Spectral

variable (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.IsHermitian)

/-- `fm f = U diag(f(λ_i)) Uᵀ`. -/
noncomputable def fm (f : ℝ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) * diagonal (fun i => f (hA.eigenvalues i)) *
    (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ).transpose

theorem U_transpose_mul :
    (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ).transpose * (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
      = 1 := by
  have h := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h

theorem U_mul_transpose :
    (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) * (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ).transpose
      = 1 := by
  have h := Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h

theorem fm_apply (f : ℝ → ℝ) (j k : Fin m) :
    fm A hA f j k = ∑ i, (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) j i * f (hA.eigenvalues i) *
      (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) k i := by
  unfold fm
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

theorem fm_mul (f g : ℝ → ℝ) : fm A hA f * fm A hA g = fm A hA (fun x => f x * g x) := by
  unfold fm
  set U := (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  have hU := U_transpose_mul A hA
  calc U * diagonal (fun i => f (hA.eigenvalues i)) * U.transpose *
        (U * diagonal (fun i => g (hA.eigenvalues i)) * U.transpose)
      = U * diagonal (fun i => f (hA.eigenvalues i)) * (U.transpose * U) *
        diagonal (fun i => g (hA.eigenvalues i)) * U.transpose := by simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => f (hA.eigenvalues i) * g (hA.eigenvalues i)) * U.transpose := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]

theorem fm_congr {f g : ℝ → ℝ} (h : ∀ i, f (hA.eigenvalues i) = g (hA.eigenvalues i)) : fm A hA f = fm A hA g := by
  unfold fm
  rw [show (fun i => f (hA.eigenvalues i)) = (fun i => g (hA.eigenvalues i)) from funext h]

theorem fm_transpose (f : ℝ → ℝ) : (fm A hA f).transpose = fm A hA f := by
  unfold fm
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

theorem fm_id : fm A hA id = A := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h
  unfold fm
  exact h.symm

theorem fm_const_add (c : ℝ) : fm A hA (fun x => c + x) = c • 1 + A := by
  conv_rhs => rw [← fm_id A hA]
  unfold fm
  set U := (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  have hd : diagonal (fun i => c + hA.eigenvalues i) = c • 1 + diagonal (fun i => id (hA.eigenvalues i)) := by
    ext i j; by_cases h : i = j <;> simp [diagonal, h]
  rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, U_mul_transpose A hA]

theorem fm_one : fm A hA (fun _ => 1) = 1 := by
  unfold fm
  rw [show (diagonal fun _ : Fin m => (1 : ℝ)) = 1 from diagonal_one, Matrix.mul_one, U_mul_transpose A hA]

end Spectral

/-- **`A^{−1/2}` is near-diagonal**: for positive definite `A` with `xᵀAx ≥ μ|x|²`, `A_jj ≥ d` and
`|A_jk| ≤ ω'/m` (`j ≠ k`), there is a symmetric `T` with `TᵀAT = 1` and
`|T_jk − δ_jk A_jj^{−1/2}| ≤ ω'(1 + ω'/μ) d^{−3/2}/m`. -/
theorem sqrt_bounds (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) (hm : 0 < m) {μ ω' d : ℝ} (hμ : 0 < μ)
    (hω' : 0 ≤ ω') (hd : 0 < d) (hquad : ∀ x : Fin m → ℝ, μ * ∑ j, x j ^ 2 ≤ ∑ j, x j * (A *ᵥ x) j)
    (hdiag : ∀ j, d ≤ A j j) (hoff : ∀ j k, j ≠ k → |A j k| ≤ ω' / m) :
    ∃ T : Matrix (Fin m) (Fin m) ℝ, T.transpose * A * T = 1 ∧ T.transpose = T ∧
      ∀ j k, |T j k - (if j = k then A j j ^ (-(1 : ℝ) / 2) else 0)| ≤
        ω' * (1 + ω' / μ) / d * d ^ (-(1 : ℝ) / 2) / m := by
  have hH := hA.1
  have hev : ∀ i, 0 < hH.eigenvalues i := hA.eigenvalues_pos
  set U := (hH.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) with hU
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fm A hH (fun x => x ^ (-(1 : ℝ) / 2)), ?_, fm_transpose A hH _, ?_⟩
  · rw [fm_transpose]
    calc fm A hH (fun x => x ^ (-(1 : ℝ) / 2)) * A * fm A hH (fun x => x ^ (-(1 : ℝ) / 2))
        = fm A hH (fun x => x ^ (-(1 : ℝ) / 2)) * fm A hH id * fm A hH (fun x => x ^ (-(1 : ℝ) / 2)) := by
          rw [fm_id]
      _ = 1 := ?_
    rw [fm_mul, fm_mul]
    rw [fm_congr A hH (g := fun _ => 1) fun i => ?_, fm_one]
    have hx := hev i
    have h2 : hH.eigenvalues i ^ (-(1 : ℝ) / 2) * hH.eigenvalues i ^ (-(1 : ℝ) / 2) = (hH.eigenvalues i)⁻¹ := by
      rw [← Real.rpow_add hx]; norm_num; exact Real.rpow_neg_one _
    simp only [id]
    calc hH.eigenvalues i ^ (-(1 : ℝ) / 2) * hH.eigenvalues i * hH.eigenvalues i ^ (-(1 : ℝ) / 2)
        = (hH.eigenvalues i ^ (-(1 : ℝ) / 2) * hH.eigenvalues i ^ (-(1 : ℝ) / 2)) * hH.eigenvalues i := by ring
      _ = 1 := by rw [h2, inv_mul_cancel₀ hx.ne']
  -- the resolvent
  have hR : ∀ t : ℝ, (t ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) + A)⁻¹ = fm A hH (fun x => (t ^ 2 + x)⁻¹) :=
    fun t => by
      refine Matrix.inv_eq_right_inv ?_
      rw [← fm_const_add A hH, fm_mul]
      rw [fm_congr A hH (g := fun _ => 1) fun i =>
        mul_inv_cancel₀ (add_pos_of_nonneg_of_pos (sq_nonneg t) (hev i)).ne', fm_one]
  have hRval : ∀ j k, ∫ t in Set.Ioi (0 : ℝ), fm A hH (fun x => (t ^ 2 + x)⁻¹) j k =
      Real.pi / 2 * fm A hH (fun x => x ^ (-(1 : ℝ) / 2)) j k := fun j k => by
    simp only [fm_apply]
    rw [integral_finsetSum _ fun i _ =>
      (((integrable_inv_sq_add (hev i)).const_mul (U j i)).mul_const (U k i)).integrableOn, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_mul_const, integral_const_mul, integral_inv_sq_add (hev i)]
    ring
  have hRint : ∀ j k, Integrable (fun t : ℝ => fm A hH (fun x => (t ^ 2 + x)⁻¹) j k) := fun j k => by
    simp only [fm_apply]
    exact integrable_finsetSum _ fun i _ => ((integrable_inv_sq_add (hev i)).const_mul (U j i)).mul_const (U k i)
  set γ := 1 + ω' / μ with hγ
  have hγ0 : 0 ≤ γ := by have : 0 ≤ ω' / μ := div_nonneg hω' hμ.le; linarith
  set g : ℝ → ℝ := fun t => ω' * γ / d / m * (t ^ 2 + d)⁻¹ with hg
  have hgi : Integrable g := (integrable_inv_sq_add hd).const_mul _
  -- pointwise resolvent bounds
  have hpt : ∀ t : ℝ, ∀ j k, |fm A hH (fun x => (t ^ 2 + x)⁻¹) j k - (if j = k then (t ^ 2 + A j j)⁻¹ else 0)| ≤
      g t := fun t j k => by
    set At := t ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) + A with hAt
    have hAtd : ∀ j, At j j = t ^ 2 + A j j := fun j => by simp [hAt]
    have hAto : ∀ j k, j ≠ k → At j k = A j k := fun j k hjk => by simp [hAt, Matrix.one_apply_ne hjk]
    have hAtq : ∀ x : Fin m → ℝ, (t ^ 2 + μ) * ∑ j, x j ^ 2 ≤ ∑ j, x j * (At *ᵥ x) j := fun x => by
      have h := hquad x
      have e : ∑ j, x j * (At *ᵥ x) j = t ^ 2 * ∑ j, x j ^ 2 + ∑ j, x j * (A *ᵥ x) j := by
        rw [hAt, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e]; nlinarith
    have hμt : 0 < t ^ 2 + μ := by positivity
    have hdpos : ∀ j, 0 < At j j := fun j => by rw [hAtd]; linarith [hdiag j, sq_nonneg t]
    have hoff' : ∀ j k, j ≠ k → |At j k| ≤ ω' / m := fun j k hjk => by rw [hAto j k hjk]; exact hoff j k hjk
    obtain ⟨-, -, hoffb, hdiagb⟩ := InvAux.inv_bounds At hμt (div_nonneg hω' hmr.le) hAtq hdpos hoff'
    have hRt : At⁻¹ = fm A hH (fun x => (t ^ 2 + x)⁻¹) := hR t
    rw [hRt] at hoffb hdiagb
    have htd : 0 < t ^ 2 + d := by positivity
    have hnum : 1 + (m : ℝ) * (ω' / m) / (t ^ 2 + μ) ≤ γ := by
      rw [show (m : ℝ) * (ω' / m) = ω' by field_simp]
      have : ω' / (t ^ 2 + μ) ≤ ω' / μ := div_le_div_of_nonneg_left hω' hμ (by nlinarith [sq_nonneg t])
      linarith
    have hnum0 : 0 ≤ 1 + (m : ℝ) * (ω' / m) / (t ^ 2 + μ) := by
      have : 0 ≤ (m : ℝ) * (ω' / m) / (t ^ 2 + μ) := by positivity
      linarith
    have hkey : ∀ j k, ω' / m / At j j * ((1 + (m : ℝ) * (ω' / m) / (t ^ 2 + μ)) / At k k) ≤ g t := fun j k => by
      have h1 : ω' / m / At j j ≤ ω' / m / (t ^ 2 + d) :=
        div_le_div_of_nonneg_left (by positivity) htd (by rw [hAtd]; linarith [hdiag j])
      have h2 : (1 + (m : ℝ) * (ω' / m) / (t ^ 2 + μ)) / At k k ≤ γ / d :=
        div_le_div₀ hγ0 hnum hd (by rw [hAtd]; linarith [hdiag k, sq_nonneg t])
      calc ω' / m / At j j * ((1 + (m : ℝ) * (ω' / m) / (t ^ 2 + μ)) / At k k)
          ≤ ω' / m / (t ^ 2 + d) * (γ / d) :=
            mul_le_mul h1 h2 (div_nonneg hnum0 (hdpos k).le) (by positivity)
        _ = g t := by simp only [hg]; field_simp
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      have := (hdiagb j).trans (hkey j j)
      rw [hAtd j, one_div] at this
      exact this
    · simp only [hjk, ↓reduceIte, sub_zero]
      exact (hoffb j k hjk).trans (hkey j k)
  intro j k
  have hint2 : Integrable (fun t : ℝ => if j = k then (t ^ 2 + A j j)⁻¹ else 0) := by
    split_ifs with hjk
    · exact integrable_inv_sq_add (lt_of_lt_of_le hd (hdiag j))
    · exact integrable_zero _ _ _
  have hval2 : ∫ t in Set.Ioi (0 : ℝ), (if j = k then (t ^ 2 + A j j)⁻¹ else 0) =
      Real.pi / 2 * (if j = k then A j j ^ (-(1 : ℝ) / 2) else 0) := by
    split_ifs with hjk
    · exact integral_inv_sq_add (lt_of_lt_of_le hd (hdiag j))
    · simp
  have heq : fm A hH (fun x => x ^ (-(1 : ℝ) / 2)) j k - (if j = k then A j j ^ (-(1 : ℝ) / 2) else 0) =
      2 / Real.pi * ∫ t in Set.Ioi (0 : ℝ),
        (fm A hH (fun x => (t ^ 2 + x)⁻¹) j k - (if j = k then (t ^ 2 + A j j)⁻¹ else 0)) := by
    rw [integral_sub (hRint j k).integrableOn hint2.integrableOn, hRval, hval2]
    field_simp
  rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
  have hbound : |∫ t in Set.Ioi (0 : ℝ),
      (fm A hH (fun x => (t ^ 2 + x)⁻¹) j k - (if j = k then (t ^ 2 + A j j)⁻¹ else 0))| ≤
        ∫ t in Set.Ioi (0 : ℝ), g t := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hgi.integrableOn (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs]; exact hpt t j k)
  have hgval : ∫ t in Set.Ioi (0 : ℝ), g t = ω' * γ / d / m * (Real.pi / 2 * d ^ (-(1 : ℝ) / 2)) := by
    simp only [hg]
    rw [integral_const_mul, integral_inv_sq_add hd]
  calc 2 / Real.pi * |∫ t in Set.Ioi (0 : ℝ),
        (fm A hH (fun x => (t ^ 2 + x)⁻¹) j k - (if j = k then (t ^ 2 + A j j)⁻¹ else 0))|
      ≤ 2 / Real.pi * (ω' * γ / d / m * (Real.pi / 2 * d ^ (-(1 : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left (hbound.trans (le_of_eq hgval)) (by positivity)
    _ = ω' * γ / d * d ^ (-(1 : ℝ) / 2) / m := by field_simp

end SqrtAux

end RegularSampling.IM
