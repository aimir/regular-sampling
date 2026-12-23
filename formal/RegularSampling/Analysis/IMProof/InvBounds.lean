/-
  Entrywise bounds for the inverse of a symmetric matrix `A` with `xᵀAx ≥ μ|x|²`, positive diagonal and off-diagonal
  entries `|A_jk| ≤ ω` (used for `Q_w` in `covbounds_Qw` and for the resolvents `(t² + A)⁻¹` in `exists_goodT`):
  * `A y = b` gives `μ²|y|² ≤ |b|²` (Cauchy–Schwarz on `μ|y|² ≤ yᵀb`);
  * column `k` of `A⁻¹` minus `e_k/A_kk` solves `A y = e_k − Ae_k/A_kk`, whose right side has `|b|² ≤ m ω²/A_kk²`,
    so `Σ_l |A⁻¹_lk| ≤ (1 + mω/μ)/A_kk`;
  * row `j` of `A A⁻¹ = I` gives `|A⁻¹_jk| ≤ (ω/A_jj) Σ_l |A⁻¹_lk|` (`j ≠ k`) and the same for `A⁻¹_jj − 1/A_jj`.
-/
import Mathlib

namespace RegularSampling.IM

namespace InvAux

open Finset Matrix

variable {m : ℕ}

theorem sq_le_of_mulVec {A : Matrix (Fin m) (Fin m) ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hquad : ∀ x : Fin m → ℝ, μ * ∑ j, x j ^ 2 ≤ ∑ j, x j * (A *ᵥ x) j) {y b : Fin m → ℝ} (hyb : A *ᵥ y = b) :
    μ ^ 2 * ∑ j, y j ^ 2 ≤ ∑ j, b j ^ 2 := by
  have h1 := hquad y
  rw [hyb] at h1
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ y b
  have hY : 0 ≤ ∑ j, y j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
  rcases hY.lt_or_eq with hpos | hzero
  · have h2 : (μ * ∑ j, y j ^ 2) ^ 2 ≤ (∑ j, y j * b j) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (μ ^ 2 * ∑ j, y j ^ 2) * ∑ j, y j ^ 2 ≤ (∑ j, b j ^ 2) * ∑ j, y j ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right h3 hpos
  · rw [← hzero, mul_zero]; exact sum_nonneg fun j _ => sq_nonneg _

theorem isUnit_det_of_quad {A : Matrix (Fin m) (Fin m) ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hquad : ∀ x : Fin m → ℝ, μ * ∑ j, x j ^ 2 ≤ ∑ j, x j * (A *ᵥ x) j) : IsUnit A.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h := hquad v
  rw [hAv] at h
  simp only [Pi.zero_apply, mul_zero, sum_const_zero] at h
  have hpos : 0 < ∑ j, v j ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))
      (single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i))
  nlinarith

/-- **Inverse bounds.** -/
theorem inv_bounds (A : Matrix (Fin m) (Fin m) ℝ) {μ ω : ℝ} (hμ : 0 < μ) (hω : 0 ≤ ω)
    (hquad : ∀ x : Fin m → ℝ, μ * ∑ j, x j ^ 2 ≤ ∑ j, x j * (A *ᵥ x) j)
    (hdiag : ∀ j, 0 < A j j) (hoff : ∀ j k, j ≠ k → |A j k| ≤ ω) :
    IsUnit A.det ∧
      (∀ k, ∑ l, |A⁻¹ l k| ≤ (1 + m * ω / μ) / A k k) ∧
      (∀ j k, j ≠ k → |A⁻¹ j k| ≤ ω / A j j * ((1 + m * ω / μ) / A k k)) ∧
      (∀ j, |A⁻¹ j j - 1 / A j j| ≤ ω / A j j * ((1 + m * ω / μ) / A j j)) := by
  have hdet := isUnit_det_of_quad hμ hquad
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  -- column sums
  have hcol : ∀ k, ∑ l, |A⁻¹ l k| ≤ (1 + m * ω / μ) / A k k := fun k => by
    have hk := hdiag k
    set y : Fin m → ℝ := fun l => A⁻¹ l k - (if l = k then 1 / A k k else 0) with hy
    set b : Fin m → ℝ := fun l => (if l = k then 1 else 0) - A l k / A k k with hb
    have hyb : A *ᵥ y = b := by
      funext l
      have e1 : (A *ᵥ y) l = (A * A⁻¹) l k - A l k / A k k := by
        simp only [mulVec, dotProduct, hy, mul_sub, sum_sub_distrib, Matrix.mul_apply]
        congr 1
        rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (by simp)]
        simp [div_eq_mul_inv]
      rw [e1, hAA, Matrix.one_apply]
    have hbk : ∀ l, b l ^ 2 ≤ (ω / A k k) ^ 2 := fun l => by
      simp only [hb]
      by_cases hl : l = k
      · subst hl; rw [if_pos rfl, div_self hk.ne', sub_self]; simpa using sq_nonneg (ω / A l l)
      · rw [if_neg hl, zero_sub, neg_sq, div_pow]
        rw [div_pow]
        exact div_le_div_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hoff l k hl) 2)
          (by positivity)
    have hB : ∑ l, b l ^ 2 ≤ m * (ω / A k k) ^ 2 := by
      calc ∑ l, b l ^ 2 ≤ ∑ _l : Fin m, (ω / A k k) ^ 2 := sum_le_sum fun l _ => hbk l
        _ = m * (ω / A k k) ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hY := sq_le_of_mulVec hμ hquad hyb
    have hcs : (∑ l, |y l|) ^ 2 ≤ m * ∑ l, y l ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun l => |y l|)
      simpa [sq_abs] using this
    have hsumy : ∑ l, |y l| ≤ m * ω / (μ * A k k) := by
      have h1 : (∑ l, |y l|) ^ 2 ≤ (m * ω / (μ * A k k)) ^ 2 := by
        calc (∑ l, |y l|) ^ 2 ≤ m * ∑ l, y l ^ 2 := hcs
          _ ≤ m * (m * (ω / A k k) ^ 2 / μ ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              rw [le_div_iff₀ (by positivity), mul_comm]; exact hY.trans hB
          _ = (m * ω / (μ * A k k)) ^ 2 := by field_simp
      exact (pow_le_pow_iff_left₀ (sum_nonneg fun l _ => abs_nonneg _) (by positivity) two_ne_zero).mp h1
    calc ∑ l, |A⁻¹ l k| ≤ ∑ l, (|y l| + |if l = k then 1 / A k k else 0|) := sum_le_sum fun l _ => by
          have : A⁻¹ l k = y l + (if l = k then 1 / A k k else 0) := by simp [hy]
          rw [this]; exact abs_add_le _ _
      _ = ∑ l, |y l| + 1 / A k k := by
          rw [sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp)]
          simp [abs_of_pos hk]
      _ ≤ m * ω / (μ * A k k) + 1 / A k k := by linarith
      _ = (1 + m * ω / μ) / A k k := by field_simp; ring
  -- the row identity
  have hrow : ∀ j k, A j j * A⁻¹ j k + ∑ l ∈ univ.erase j, A j l * A⁻¹ l k = if j = k then 1 else 0 := fun j k => by
    have h := congrFun (congrFun hAA j) k
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [Finset.add_sum_erase univ (fun l => A j l * A⁻¹ l k) (mem_univ j)]
    exact h
  have hrest : ∀ j k, |∑ l ∈ univ.erase j, A j l * A⁻¹ l k| ≤ ω * ((1 + m * ω / μ) / A k k) := fun j k => by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ l ∈ univ.erase j, |A j l * A⁻¹ l k| ≤ ∑ l ∈ univ.erase j, ω * |A⁻¹ l k| := sum_le_sum fun l hl => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hoff j l (Ne.symm (ne_of_mem_erase hl))) (abs_nonneg _)
      _ ≤ ∑ l, ω * |A⁻¹ l k| := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun l _ _ => by positivity
      _ = ω * ∑ l, |A⁻¹ l k| := by rw [mul_sum]
      _ ≤ ω * ((1 + m * ω / μ) / A k k) := mul_le_mul_of_nonneg_left (hcol k) hω
  refine ⟨hdet, hcol, fun j k hjk => ?_, fun j => ?_⟩
  · have h := hrow j k
    rw [if_neg hjk] at h
    have hj := hdiag j
    have e : A⁻¹ j k = -(∑ l ∈ univ.erase j, A j l * A⁻¹ l k) / A j j := by
      field_simp; linarith
    rw [e, abs_div, abs_neg, abs_of_pos hj, div_le_iff₀ hj]
    calc |∑ l ∈ univ.erase j, A j l * A⁻¹ l k| ≤ ω * ((1 + m * ω / μ) / A k k) := hrest j k
      _ = ω / A j j * ((1 + m * ω / μ) / A k k) * A j j := by field_simp
  · have h := hrow j j
    rw [if_pos rfl] at h
    have hj := hdiag j
    have e : A⁻¹ j j - 1 / A j j = -(∑ l ∈ univ.erase j, A j l * A⁻¹ l j) / A j j := by
      field_simp; linarith
    rw [e, abs_div, abs_neg, abs_of_pos hj, div_le_iff₀ hj]
    calc |∑ l ∈ univ.erase j, A j l * A⁻¹ l j| ≤ ω * ((1 + m * ω / μ) / A j j) := hrest j j
      _ = ω / A j j * ((1 + m * ω / μ) / A j j) * A j j := by field_simp

end InvAux

end RegularSampling.IM
