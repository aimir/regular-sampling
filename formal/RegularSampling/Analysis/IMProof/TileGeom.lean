/-
  [IM] §4.3 (Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731): the geometry of a tile's base point.
  For `w` supported on `J` with `|w_j| > ρ/(9κ²)` on `J` and `Σ_J w_j² ≤ V`, within `ρ/3` of a point `x` of the basic
  cell `B` of the lattice `2πT⁻¹ℤ^m`, and `z = Tw`, `S₁ = Σ_J|w_j|`:
  * `|x_j| ≤ πK` and `|(Tx)_j| ≤ π`, hence `|z_j| ≤ π + Kρ/3`;
  * `|z_j| ≤ (K/m)S₁` off `J`, `Σ|z_j| ≤ KS₁`, and `|w_j| ≤ K|z_j| + K²S₁/m`;
  * `S₁ρ ≤ 9κ²V`, `S₁² ≤ |J|V`, `|J|ρ² ≤ 81κ⁴V`, `S₁ ≤ |J|(πK + ρ/3)`.
-/
import RegularSampling.Analysis.IMProof.TileKappa

namespace RegularSampling.IM

namespace IBoundAux

open Finset Matrix MainAux MishaAux

variable {m : ℕ}

theorem inv_two_pi_smul {T : Matrix (Fin m) (Fin m) ℝ} (hdet : T.det ≠ 0) :
    ((2 * Real.pi) • T⁻¹)⁻¹ = (2 * Real.pi)⁻¹ • T := by
  refine Matrix.inv_eq_left_inv ?_
  rw [smul_mul_smul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
    inv_mul_cancel₀ (by positivity : (2 * Real.pi) ≠ 0), one_smul]

section Geom

variable {Q : Matrix (Fin m) (Fin m) ℝ} {s K : ℝ} {T : Matrix (Fin m) (Fin m) ℝ}

/-- A point of the basic cell: `|(Tx)_j| ≤ π` and `|x_j| ≤ πK`. -/
theorem cellB_bounds (hT : GoodT Q s K T) (hdet : T.det ≠ 0) {x : Fin m → ℝ}
    (hx : x ∈ cellB ((2 * Real.pi) • T⁻¹)) : (∀ j, |(T *ᵥ x) j| ≤ Real.pi) ∧ ∀ j, |x j| ≤ Real.pi * K := by
  have ht : ∀ j, |(((2 * Real.pi)⁻¹ • T) *ᵥ x) j| ≤ 1 / 2 := fun j => by
    have := hx j
    rw [inv_two_pi_smul hdet] at this
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hTx : ∀ j, (T *ᵥ x) j = 2 * Real.pi * (((2 * Real.pi)⁻¹ • T) *ᵥ x) j := fun j => by
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have h1 : ∀ j, |(T *ᵥ x) j| ≤ Real.pi := fun j => by
    rw [hTx, abs_mul, abs_of_pos (by positivity)]
    have := ht j
    nlinarith [Real.pi_pos]
  refine ⟨h1, fun j => ?_⟩
  have hx' : x = T⁻¹ *ᵥ (T *ᵥ x) := by
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]
  rw [hx', mulVec, dotProduct]
  calc |∑ k, T⁻¹ j k * (T *ᵥ x) k| ≤ ∑ k, |T⁻¹ j k| * Real.pi :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h1 k) (abs_nonneg _))
    _ = (∑ k, |T⁻¹ j k|) * Real.pi := by rw [sum_mul]
    _ ≤ K * Real.pi := mul_le_mul_of_nonneg_right (hT.rowInv j) Real.pi_pos.le
    _ = Real.pi * K := by ring

/-- `z = Tw` for `w` supported on `J`. -/
theorem z_bounds (hT : GoodT Q s K T) (hdet : T.det ≠ 0) (hm : 0 < m) (J : Finset (Fin m)) {w : Fin m → ℝ}
    (hsupp : ∀ j, j ∉ J → w j = 0) :
    (∀ j, j ∉ J → |(T *ᵥ w) j| ≤ K / m * ∑ a ∈ J, |w a|) ∧ (∑ j, |(T *ᵥ w) j| ≤ K * ∑ a ∈ J, |w a|) ∧
      (∀ j, |w j| ≤ K * |(T *ᵥ w) j| + K / m * (K * ∑ a ∈ J, |w a|)) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (goodT_entry_le hT ⟨0, hm⟩ ⟨0, hm⟩)
  have hz : ∀ j, (T *ᵥ w) j = ∑ a ∈ J, T j a * w a := fun j => by
    rw [mulVec, dotProduct]
    exact (sum_subset (subset_univ J) fun a _ ha => by rw [hsupp a ha, mul_zero]).symm
  have hsum : ∑ j, |(T *ᵥ w) j| ≤ K * ∑ a ∈ J, |w a| := by
    calc ∑ j, |(T *ᵥ w) j| ≤ ∑ j, ∑ a ∈ J, |T j a| * |w a| := sum_le_sum fun j _ => by
          rw [hz]; exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun a _ => abs_mul _ _))
      _ = ∑ a ∈ J, (∑ j, |T j a|) * |w a| := by rw [sum_comm]; simp only [sum_mul]
      _ ≤ ∑ a ∈ J, K * |w a| := sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hT.col a) (abs_nonneg _)
      _ = K * ∑ a ∈ J, |w a| := by rw [mul_sum]
  refine ⟨fun j hj => ?_, hsum, fun j => ?_⟩
  · rw [hz]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun a ha => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (goodT_offdiag hT fun h => hj (h ▸ ha)) (abs_nonneg _)
  · have hw : w = T⁻¹ *ᵥ (T *ᵥ w) := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]
    have e : w j = T⁻¹ j j * (T *ᵥ w) j + ∑ k ∈ univ.erase j, T⁻¹ j k * (T *ᵥ w) k := by
      conv_lhs => rw [hw]
      rw [mulVec, dotProduct, ← add_sum_erase _ _ (mem_univ j)]
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (goodT_inv_entry_le hT j j) (abs_nonneg _)
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ univ.erase j, |T⁻¹ j k * (T *ᵥ w) k| ≤ ∑ k ∈ univ.erase j, K / m * |(T *ᵥ w) k| :=
            sum_le_sum fun k hk => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (goodT_inv_offdiag hT (Ne.symm (ne_of_mem_erase hk)))
                (abs_nonneg _)
        _ ≤ ∑ k, K / m * |(T *ᵥ w) k| :=
            sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
        _ = K / m * ∑ k, |(T *ᵥ w) k| := by rw [mul_sum]
        _ ≤ K / m * (K * ∑ a ∈ J, |w a|) := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- Sizes of a tile's base point. -/
theorem S1_bounds (J : Finset (Fin m)) {w : Fin m → ℝ} {ρ κ V : ℝ} (hρ : 0 < ρ) (hκ : 1 ≤ κ)
    (hbig : ∀ j ∈ J, ρ / (9 * κ ^ 2) < |w j|) (hV : ∑ j ∈ J, w j ^ 2 ≤ V) :
    (∑ j ∈ J, |w j|) * ρ ≤ 9 * κ ^ 2 * V ∧ (∑ j ∈ J, |w j|) ^ 2 ≤ J.card * V ∧
      J.card * ρ ^ 2 ≤ 81 * κ ^ 4 * V := by
  have hκ2 : 0 < 9 * κ ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have : ∀ j ∈ J, |w j| * ρ ≤ 9 * κ ^ 2 * w j ^ 2 := fun j hj => by
      have h := hbig j hj
      rw [div_lt_iff₀ hκ2] at h
      have := abs_nonneg (w j)
      nlinarith [sq_abs (w j)]
    calc (∑ j ∈ J, |w j|) * ρ = ∑ j ∈ J, |w j| * ρ := by rw [sum_mul]
      _ ≤ ∑ j ∈ J, 9 * κ ^ 2 * w j ^ 2 := sum_le_sum this
      _ = 9 * κ ^ 2 * ∑ j ∈ J, w j ^ 2 := by rw [mul_sum]
      _ ≤ 9 * κ ^ 2 * V := mul_le_mul_of_nonneg_left hV hκ2.le
  · calc (∑ j ∈ J, |w j|) ^ 2 ≤ J.card * ∑ j ∈ J, |w j| ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = J.card * ∑ j ∈ J, w j ^ 2 := by simp only [sq_abs]
      _ ≤ J.card * V := mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _)
  · have : ∀ j ∈ J, ρ ^ 2 ≤ 81 * κ ^ 4 * w j ^ 2 := fun j hj => by
      have h := hbig j hj
      rw [div_lt_iff₀ hκ2] at h
      have h2 : ρ ^ 2 ≤ (|w j| * (9 * κ ^ 2)) ^ 2 := pow_le_pow_left₀ hρ.le h.le 2
      calc ρ ^ 2 ≤ (|w j| * (9 * κ ^ 2)) ^ 2 := h2
        _ = 81 * κ ^ 4 * w j ^ 2 := by rw [mul_pow, sq_abs]; ring
    calc (J.card : ℝ) * ρ ^ 2 = ∑ _j ∈ J, ρ ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ J, 81 * κ ^ 4 * w j ^ 2 := sum_le_sum this
      _ = 81 * κ ^ 4 * ∑ j ∈ J, w j ^ 2 := by rw [mul_sum]
      _ ≤ 81 * κ ^ 4 * V := mul_le_mul_of_nonneg_left hV (by positivity)

theorem S1_le_card (J : Finset (Fin m)) {w : Fin m → ℝ} {W : ℝ} (hW : ∀ j, |w j| ≤ W) :
    ∑ j ∈ J, |w j| ≤ J.card * W := by
  calc ∑ j ∈ J, |w j| ≤ ∑ _j ∈ J, W := sum_le_sum fun j _ => hW j
    _ = J.card * W := by rw [sum_const, nsmul_eq_mul]

theorem abs_le_sqrt_sum (J : Finset (Fin m)) {w : Fin m → ℝ} (hsupp : ∀ j, j ∉ J → w j = 0) (j : Fin m) :
    w j ^ 2 ≤ ∑ a ∈ J, w a ^ 2 := by
  by_cases hj : j ∈ J
  · exact single_le_sum (f := fun a => w a ^ 2) (fun _ _ => sq_nonneg _) hj
  · rw [hsupp j hj]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sum_nonneg fun _ _ => sq_nonneg _

end Geom

end IBoundAux

end RegularSampling.IM
