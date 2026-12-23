/-
  [IM] layer L3: the multivariate Gaussian integral and Isserlis' theorem, which tie the algebraic `wick`/`gaussExp`
  of `BetaModel.lean` (used in `formulaF`) to analysis. For a positive definite real symmetric `Q` on `Fin n → ℝ`:
  * `integral_gw`: `∫ e^{−xᵀQx/2} dx = (2π)^{n/2} det(Q)^{−1/2}`
    (spectral theorem `Q = U D Uᵀ`, the rotation `y ↦ Uy` preserves Lebesgue measure, then Fubini);
  * `stein`: `∫ m(x) ⟨v, Qx⟩ e^{−xᵀQx/2} = ∫ ∂_v m(x) e^{−xᵀQx/2}` for monomials `m`
    (integration by parts, `integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable`);
  * `isserlis`: `∫ ∏_{a∈l} x_a e^{−xᵀQx/2} = wick Q⁻¹ l · ∫ e^{−xᵀQx/2}`, by induction matching the `wick` recursion
    (take `v` = row `i` of `Q⁻¹`, so that `⟨v, Qx⟩ = x_i`);
  * `gaussExp_mul_integral`: `gaussExp Q⁻¹ P · ∫ e^{−xᵀQx/2} = ∫ P(x) e^{−xᵀQx/2}` for every complex polynomial `P`.
-/
import RegularSampling.Analysis.BetaModel

namespace RegularSampling.IM

namespace GaussAux

open Matrix MeasureTheory

variable {n : ℕ}


/-- The quadratic form `xᵀ Q x`. -/
def qf (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ (Q *ᵥ x)

/-- The orthogonal eigenvector matrix of a symmetric real matrix. -/
noncomputable def eU {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian) : Matrix (Fin n) (Fin n) ℝ :=
  (hQ.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)

lemma eU_spec {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian) :
    Q = eU hQ * diagonal hQ.eigenvalues * (eU hQ)ᵀ := by
  conv_lhs => rw [hQ.spectral_theorem]
  simp [eU, Matrix.star_eq_conjTranspose]

lemma eU_mul_transpose {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian) : eU hQ * (eU hQ)ᵀ = 1 := by
  have := Unitary.coe_mul_star_self hQ.eigenvectorUnitary
  simpa [eU, Matrix.star_eq_conjTranspose] using this

lemma transpose_mul_eU {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian) : (eU hQ)ᵀ * eU hQ = 1 := by
  have := Unitary.coe_star_mul_self hQ.eigenvectorUnitary
  simpa [eU, Matrix.star_eq_conjTranspose] using this

lemma qf_spectral {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian) (x : Fin n → ℝ) :
    qf Q x = ∑ i, hQ.eigenvalues i * ((eU hQ)ᵀ *ᵥ x) i ^ 2 := by
  have h := eU_spec hQ
  unfold qf
  conv_lhs => rw [h]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  apply Finset.sum_congr rfl; intro i _; ring

lemma sumsq_eU {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian) (x : Fin n → ℝ) :
    ∑ i, ((eU hQ)ᵀ *ᵥ x) i ^ 2 = ∑ i, x i ^ 2 := by
  have : ((eU hQ)ᵀ *ᵥ x) ⬝ᵥ ((eU hQ)ᵀ *ᵥ x) = x ⬝ᵥ x := by
    rw [dotProduct_mulVec, mulVec_transpose, vecMul_vecMul, eU_mul_transpose, vecMul_one]
  simpa [dotProduct, sq] using this

/-- Coercivity: `xᵀ Q x ≥ c |x|²` for a positive definite `Q`. -/
lemma coercive {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    ∃ c > 0, ∀ x, c * ∑ i, x i ^ 2 ≤ qf Q x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_pos, fun x => by simp [qf]⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ hQ.1.eigenvalues Finset.univ_nonempty
  refine ⟨hQ.1.eigenvalues i₀, hQ.eigenvalues_pos i₀, fun x => ?_⟩
  rw [qf_spectral hQ.1, ← sumsq_eU hQ.1 x, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ _)) (sq_nonneg _)


lemma abs_det_eU {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian) : |(eU hQ).det| = 1 := by
  have h := congrArg Matrix.det (transpose_mul_eU hQ)
  rw [det_mul, det_transpose, det_one] at h
  have : |(eU hQ).det| ^ 2 = 1 := by rw [sq_abs, sq, h]
  have h0 : 0 ≤ |(eU hQ).det| := abs_nonneg _
  nlinarith [sq_nonneg (|(eU hQ).det| - 1)]

/-- The rotation `y ↦ U y` as a measurable equivalence. -/
noncomputable def rot {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun y := eU hQ *ᵥ y
  invFun x := (eU hQ)ᵀ *ᵥ x
  left_inv y := by simp [mulVec_mulVec, transpose_mul_eU]
  right_inv x := by simp [mulVec_mulVec, eU_mul_transpose]
  measurable_toFun := (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  measurable_invFun := (Continuous.matrix_mulVec continuous_const continuous_id).measurable

lemma rot_mp {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian) : MeasurePreserving (rot hQ) := by
  refine ⟨(rot hQ).measurable, ?_⟩
  have hdet : (eU hQ).det ≠ 0 := by
    intro h; have := abs_det_eU hQ; rw [h, abs_zero] at this; exact zero_ne_one this
  have : (⇑(rot hQ) : (Fin n → ℝ) → (Fin n → ℝ)) = ⇑(eU hQ).mulVecLin := rfl
  rw [this, Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, abs_inv, abs_det_eU hQ]
  simp

lemma qf_rot {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian) (y : Fin n → ℝ) :
    qf Q (rot hQ y) = ∑ i, hQ.eigenvalues i * y i ^ 2 := by
  rw [qf_spectral hQ]
  have : (eU hQ)ᵀ *ᵥ (rot hQ y) = y := (rot hQ).left_inv y
  rw [this]

/-- The Gaussian weight `exp(−xᵀQx/2)`. -/
noncomputable def gw (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := Real.exp (-(qf Q x) / 2)

lemma integral_gw_prod {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    ∫ x, gw Q x = ∏ i, Real.sqrt (2 * Real.pi / hQ.1.eigenvalues i) := by
  rw [← (rot_mp hQ.1).integral_comp']
  have : ∀ y, gw Q (rot hQ.1 y) = ∏ i, Real.exp (-(hQ.1.eigenvalues i / 2) * y i ^ 2) := by
    intro y
    rw [gw, qf_rot, ← Real.exp_sum]
    congr 1
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  simp_rw [this]
  rw [integral_fintype_prod_volume_eq_prod (fun i t => Real.exp (-(hQ.1.eigenvalues i / 2) * t ^ 2))]
  apply Finset.prod_congr rfl; intro i _
  rw [integral_gaussian]
  congr 1
  have := hQ.eigenvalues_pos i
  field_simp

/-- **Gaussian normalization**: `∫ exp(−xᵀQx/2) dx = (2π)^{n/2} det(Q)^{−1/2}`. -/
theorem integral_gw {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    ∫ x, gw Q x = (2 * Real.pi) ^ ((n : ℝ) / 2) * Q.det ^ (-(1 : ℝ) / 2) := by
  rw [integral_gw_prod hQ, hQ.1.det_eq_prod_eigenvalues]
  have hpos := hQ.eigenvalues_pos
  have h2π : 0 < 2 * Real.pi := by positivity
  simp only [RCLike.ofReal_real_eq_id, id]
  rw [← Real.finsetProd_rpow _ _ (fun i _ => (hpos i).le)]
  have : (2 * Real.pi) ^ ((n : ℝ) / 2) = ∏ _i : Fin n, (2 * Real.pi) ^ ((1 : ℝ) / 2) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul h2π.le]
    congr 1; ring
  rw [this, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _
  rw [Real.sqrt_eq_rpow, Real.div_rpow h2π.le (hpos i).le, div_eq_mul_inv, ← Real.rpow_neg (hpos i).le]
  congr 2; ring


/-! ### Monomials and integrability -/

/-- The monomial `∏_{a ∈ l} x_a`. -/
def mono (l : List (Fin n)) (x : Fin n → ℝ) : ℝ := (l.map x).prod

@[simp] lemma mono_nil (x : Fin n → ℝ) : mono [] x = 1 := rfl
@[simp] lemma mono_cons (a : Fin n) (l : List (Fin n)) (x : Fin n → ℝ) : mono (a :: l) x = x a * mono l x := rfl

lemma continuous_mono (l : List (Fin n)) : Continuous (mono l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact (continuous_apply a).mul ih

lemma continuous_qf (Q : Matrix (Fin n) (Fin n) ℝ) : Continuous (qf Q) :=
  continuous_id.dotProduct (Continuous.matrix_mulVec continuous_const continuous_id)

lemma continuous_gw (Q : Matrix (Fin n) (Fin n) ℝ) : Continuous (gw Q) :=
  Real.continuous_exp.comp ((continuous_qf Q).neg.div_const 2)

lemma abs_mono_le (l : List (Fin n)) (x : Fin n → ℝ) :
    |mono l x| ≤ Real.exp (l.length * ∑ i, |x i|) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [mono_cons, abs_mul, List.length_cons, Nat.cast_succ, add_mul, one_mul, Real.exp_add, mul_comm (Real.exp _)]
    have h1 : |x a| ≤ ∑ i, |x i| :=
      Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ a)
    have h2 : ∑ i, |x i| ≤ Real.exp (∑ i, |x i|) := by linarith [Real.add_one_le_exp (∑ i, |x i|)]
    exact mul_le_mul (h1.trans h2) ih (abs_nonneg _) (Real.exp_pos _).le

lemma integrable_mono_gw {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (l : List (Fin n)) :
    Integrable (fun x => mono l x * gw Q x) := by
  obtain ⟨c, hc, hcQ⟩ := coercive hQ
  set L : ℝ := (l.length : ℝ) with hL
  have hc4 : 0 < c / 4 := by positivity
  have hdom : Integrable (fun x : Fin n → ℝ =>
      Real.exp (n * (L ^ 2 / c)) * ∏ i, Real.exp (-(c / 4) * x i ^ 2)) :=
    (Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq hc4)).const_mul _
  refine hdom.mono' ((continuous_mono l).mul (continuous_gw Q)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, gw, abs_of_pos (Real.exp_pos _), ← Real.exp_sum, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_right (abs_mono_le l x) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hq := hcQ x
  have key : ∀ i, L * |x i| ≤ L ^ 2 / c + c / 4 * x i ^ 2 := by
    intro i
    have h0 : 0 ≤ (c * |x i| - 2 * L) ^ 2 := sq_nonneg _
    have hsq : c ^ 2 * |x i| ^ 2 = c ^ 2 * x i ^ 2 := by rw [sq_abs]
    rw [div_add' _ _ _ hc.ne', le_div_iff₀ hc]
    nlinarith
  have hsum : L * ∑ i, |x i| ≤ n * (L ^ 2 / c) + c / 4 * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
    simpa [Finset.sum_add_distrib] using this
  have : ∑ i, -(c / 4) * x i ^ 2 = -(c / 4 * ∑ i, x i ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; simp
  rw [this]
  nlinarith


/-! ### Line derivatives and Stein's identity -/

/-- The derivative of `mono l` in direction `v`: `Σ_p v_{l_p} ∏_{q ≠ p} x_{l_q}`. -/
def dmono (l : List (Fin n)) (v x : Fin n → ℝ) : ℝ :=
  ∑ p : Fin l.length, v (l.get p) * mono (l.eraseIdx p) x

lemma dmono_cons (a : Fin n) (l : List (Fin n)) (v x : Fin n → ℝ) :
    dmono (a :: l) v x = v a * mono l x + x a * dmono l v x := by
  simp [dmono, Fin.sum_univ_succ, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro q _; ring

lemma hasLineDerivAt_mono (l : List (Fin n)) (v x : Fin n → ℝ) :
    HasLineDerivAt ℝ (mono l) (dmono l v x) x v := by
  induction l with
  | nil => simpa [HasLineDerivAt, dmono] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | cons a l ih =>
    unfold HasLineDerivAt at ih ⊢
    have ha : HasDerivAt (fun t : ℝ => (x + t • v) a) (v a) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (v a)).const_add (x a)
      simpa using this
    have := ha.mul ih
    simp only [zero_smul, add_zero] at this
    rw [dmono_cons]
    exact this

lemma qf_add_smul (Q : Matrix (Fin n) (Fin n) ℝ) (x v : Fin n → ℝ) (t : ℝ) :
    qf Q (x + t • v) = qf Q x + t * (v ⬝ᵥ (Q *ᵥ x) + x ⬝ᵥ (Q *ᵥ v)) + t ^ 2 * qf Q v := by
  simp only [qf, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  ring

lemma dot_symm {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian) (x v : Fin n → ℝ) :
    x ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Q *ᵥ x) := by
  have hT : Qᵀ = Q := by simpa [conjTranspose_eq_transpose_of_trivial] using hQ.eq
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hT]

lemma hasLineDerivAt_gw {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian) (v x : Fin n → ℝ) :
    HasLineDerivAt ℝ (gw Q) (-(v ⬝ᵥ (Q *ᵥ x)) * gw Q x) x v := by
  unfold HasLineDerivAt
  have hq : HasDerivAt (fun t : ℝ => qf Q (x + t • v)) (v ⬝ᵥ (Q *ᵥ x) + x ⬝ᵥ (Q *ᵥ v)) 0 := by
    simp_rw [qf_add_smul]
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (v ⬝ᵥ (Q *ᵥ x) + x ⬝ᵥ (Q *ᵥ v))).const_add (qf Q x)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (qf Q v))
    exact this.congr_deriv (by simp)
  have := (hq.neg.div_const 2).exp
  unfold gw
  convert this using 1
  simp only [Pi.neg_apply, zero_smul, add_zero]
  rw [dot_symm hQ]; ring

lemma dot_mulVec_eq_sum (Q : Matrix (Fin n) (Fin n) ℝ) (v x : Fin n → ℝ) :
    v ⬝ᵥ (Q *ᵥ x) = ∑ k, (v ᵥ* Q) k * x k := by
  rw [dotProduct_mulVec]; rfl

/-- **Stein's identity** for the Gaussian weight: `∫ m(x) ⟨v, Qx⟩ e^{−xᵀQx/2} = ∫ ∂_v m(x) e^{−xᵀQx/2}`. -/
theorem stein {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (v : Fin n → ℝ) (l : List (Fin n)) :
    ∫ x, mono l x * (v ⬝ᵥ (Q *ᵥ x)) * gw Q x = ∫ x, dmono l v x * gw Q x := by
  have h1 : Integrable (fun x => dmono l v x * gw Q x) := by
    have : (fun x => dmono l v x * gw Q x) =
        fun x => ∑ p : Fin l.length, v (l.get p) * (mono (l.eraseIdx p) x * gw Q x) := by
      funext x; simp [dmono, Finset.sum_mul, mul_assoc]
    rw [this]
    exact integrable_finsetSum _ fun p _ => (integrable_mono_gw hQ _).const_mul _
  have h2 : Integrable (fun x => mono l x * (-(v ⬝ᵥ (Q *ᵥ x)) * gw Q x)) := by
    have : (fun x => mono l x * (-(v ⬝ᵥ (Q *ᵥ x)) * gw Q x)) =
        fun x => ∑ k, (-(v ᵥ* Q) k) * (mono (k :: l) x * gw Q x) := by
      funext x; rw [dot_mulVec_eq_sum]; simp only [mono_cons, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, neg_mul, mul_neg]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [this]
    exact integrable_finsetSum _ fun k _ => (integrable_mono_gw hQ _).const_mul _
  have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := mono l) (f' := dmono l v) (g := gw Q)
    (g' := fun x => -(v ⬝ᵥ (Q *ᵥ x)) * gw Q x) (v := v) h1 h2 (integrable_mono_gw hQ l)
    (fun x _ => hasLineDerivAt_mono l v x) (fun x _ => hasLineDerivAt_gw hQ.1 v x)
  simp only [ContinuousLinearMap.mul_apply'] at this
  have e : ∀ x, mono l x * (-(v ⬝ᵥ (Q *ᵥ x)) * gw Q x) = -(mono l x * (v ⬝ᵥ (Q *ᵥ x)) * gw Q x) := by
    intro x; ring
  simp_rw [e, integral_neg] at this
  exact neg_injective this


/-! ### Isserlis' theorem and Gaussian expectations of polynomials -/


lemma wick_cons (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (rest : List (Fin n)) :
    wick S (i :: rest) = ∑ p : Fin rest.length, (S i (rest.get p) : ℂ) * wick S (rest.eraseIdx p) := by
  rw [wick]

lemma row_inv {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (i : Fin n) (x : Fin n → ℝ) :
    (fun k => Q⁻¹ i k) ⬝ᵥ (Q *ᵥ x) = x i := by
  have hdet : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
  show (Q⁻¹ *ᵥ (Q *ᵥ x)) i = x i
  rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]

lemma isserlis_aux {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    ∀ k (l : List (Fin n)), l.length = k →
      ((∫ x, mono l x * gw Q x : ℝ) : ℂ) = wick Q⁻¹ l * ((∫ x, gw Q x : ℝ) : ℂ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro l hl
    cases l with
    | nil => simp [wick]
    | cons i rest =>
      rw [wick_cons]
      have hx : ∀ x, mono (i :: rest) x * gw Q x =
          mono rest x * ((fun k => Q⁻¹ i k) ⬝ᵥ (Q *ᵥ x)) * gw Q x := by
        intro x; rw [mono_cons, row_inv hQ]; ring
      simp_rw [hx]
      rw [stein hQ]
      have hd : (fun x => dmono rest (fun k => Q⁻¹ i k) x * gw Q x) =
          fun x => ∑ p : Fin rest.length, Q⁻¹ i (rest.get p) * (mono (rest.eraseIdx p) x * gw Q x) := by
        funext x; simp [dmono, Finset.sum_mul, mul_assoc]
      rw [hd, integral_finsetSum _ (fun p _ => (integrable_mono_gw hQ _).const_mul _)]
      simp_rw [integral_const_mul]
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro p _
      have hlen : (rest.eraseIdx p).length < k := by
        rw [List.length_eraseIdx_of_lt p.2]; simp at hl; omega
      rw [ih _ hlen _ rfl]
      ring

/-- **Isserlis' theorem**: for positive definite `Q`, the Gaussian moments `∫ ∏_{a ∈ l} x_a e^{−xᵀQx/2}` are
`wick Q⁻¹ l` times the normalization `∫ e^{−xᵀQx/2}`. -/
theorem isserlis {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (l : List (Fin n)) :
    ((∫ x, mono l x * gw Q x : ℝ) : ℂ) = wick Q⁻¹ l * ((∫ x, gw Q x : ℝ) : ℂ) :=
  isserlis_aux hQ _ l rfl

/-- The list `[0, …, 0, 1, …, 1, …]` with `j` repeated `e j` times, as in `gaussExp`. -/
noncomputable def flat (e : Fin n →₀ ℕ) : List (Fin n) :=
  (Finset.univ : Finset (Fin n)).toList.flatMap fun j => List.replicate (e j) j

lemma mono_flatMap (e : Fin n →₀ ℕ) (x : Fin n → ℝ) (L : List (Fin n)) :
    mono (L.flatMap fun j => List.replicate (e j) j) x = (L.map fun j => x j ^ e j).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.map_cons, List.prod_cons, ← ih]
    simp [mono, List.prod_replicate]

lemma mono_flat (e : Fin n →₀ ℕ) (x : Fin n → ℝ) : mono (flat e) x = ∏ j, x j ^ e j := by
  rw [flat, mono_flatMap, Finset.prod_map_toList]

/-- The algebraic Gaussian expectation `gaussExp` agrees with the analytic one: for positive definite `Q`,
`gaussExp Q⁻¹ P · ∫ e^{−xᵀQx/2} = ∫ P(x) e^{−xᵀQx/2}`. -/
theorem gaussExp_mul_integral {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (P : MvPolynomial (Fin n) ℂ) :
    gaussExp Q⁻¹ P * ((∫ x, gw Q x : ℝ) : ℂ) =
      ∫ x, MvPolynomial.eval (fun j => (x j : ℂ)) P * (gw Q x : ℂ) := by
  have hterm : ∀ e : Fin n →₀ ℕ, ∀ x : Fin n → ℝ,
      P.coeff e * (∏ j, (x j : ℂ) ^ e j) * (gw Q x : ℂ) = P.coeff e *
        ((mono (flat e) x * gw Q x : ℝ) : ℂ) := by
    intro e x; rw [mono_flat]; push_cast; ring
  have hfun : (fun x : Fin n → ℝ => MvPolynomial.eval (fun j => (x j : ℂ)) P * (gw Q x : ℂ)) =
      fun x => ∑ e ∈ P.support, P.coeff e * ((mono (flat e) x * gw Q x : ℝ) : ℂ) := by
    funext x; rw [MvPolynomial.eval_eq', Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => hterm e x
  have hint : ∀ e ∈ P.support, Integrable (fun x : Fin n → ℝ => P.coeff e * ((mono (flat e) x * gw Q x : ℝ) : ℂ)) :=
    fun e _ => (Integrable.ofReal (integrable_mono_gw hQ (flat e))).const_mul _
  rw [hfun, integral_finsetSum _ hint]
  have hI : ∀ e, ∫ x : Fin n → ℝ, P.coeff e * ((mono (flat e) x * gw Q x : ℝ) : ℂ) =
      P.coeff e * (wick Q⁻¹ (flat e) * ((∫ x, gw Q x : ℝ) : ℂ)) := by
    intro e
    rw [integral_const_mul, integral_complex_ofReal, isserlis hQ]
  simp_rw [hI]
  rw [gaussExp, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro e _; rw [flat]; ring

end GaussAux

end RegularSampling.IM
