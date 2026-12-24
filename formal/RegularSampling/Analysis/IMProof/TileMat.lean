/-
  Matrix facts for the tiles of [IM] §4.3 (Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731): entry and
  column-sum bounds for a good `T` and its inverse ([IM] Lemma `quadform` (c)), the coordinate projection `P = P_{J^c}`,
  `T′ = T P`, and `Π = T P T⁻¹`, which fixes the range of `T′`.
-/
import RegularSampling.Analysis.IMProof.TileAlg
import RegularSampling.Analysis.IMProof.Near0

namespace RegularSampling.IM

namespace IBoundAux

open Finset Matrix MainAux

variable {m : ℕ}

/-- Row sums of a product: `Σ_j |(AB)_ij| ≤ (Σ_k |A_ik|) · max_k Σ_j |B_kj|`. -/
theorem rowsum_mul_le (A B : Matrix (Fin m) (Fin m) ℂ) {b : ℝ} (hB : ∀ k, ∑ j, ‖B k j‖ ≤ b) (i : Fin m) :
    ∑ j, ‖(A * B) i j‖ ≤ (∑ k, ‖A i k‖) * b := by
  calc ∑ j, ‖(A * B) i j‖ ≤ ∑ j, ∑ k, ‖A i k‖ * ‖B k j‖ := sum_le_sum fun j _ => by
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun k _ => norm_mul _ _))
    _ = ∑ k, ‖A i k‖ * ∑ j, ‖B k j‖ := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ k, ‖A i k‖ * b := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hB k) (norm_nonneg _)
    _ = (∑ k, ‖A i k‖) * b := by rw [sum_mul]

section Good

variable {Q : Matrix (Fin m) (Fin m) ℝ} {s K : ℝ} {T : Matrix (Fin m) (Fin m) ℝ}

theorem goodT_entry_le (hT : GoodT Q s K T) (j k : Fin m) : |T j k| ≤ K :=
  (single_le_sum (f := fun k => |T j k|) (fun _ _ => abs_nonneg _) (mem_univ k)).trans (hT.row j)

theorem goodT_offdiag (hT : GoodT Q s K T) {j k : Fin m} (h : j ≠ k) : |T j k| ≤ K / m := by
  simpa [h] using hT.near j k

theorem goodT_inv_entry_le (hT : GoodT Q s K T) (j k : Fin m) : |T⁻¹ j k| ≤ K :=
  (single_le_sum (f := fun k => |T⁻¹ j k|) (fun _ _ => abs_nonneg _) (mem_univ k)).trans (hT.rowInv j)

theorem goodT_inv_offdiag (hT : GoodT Q s K T) {j k : Fin m} (h : j ≠ k) : |T⁻¹ j k| ≤ K / m := by
  simpa [h] using hT.nearInv j k

/-- Column sums of `T⁻¹` are at most `2K`. -/
theorem goodT_inv_col (hT : GoodT Q s K T) (k : Fin m) : ∑ j, |T⁻¹ j k| ≤ 2 * K := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (goodT_inv_entry_le hT k k)
  rw [← add_sum_erase _ _ (mem_univ k)]
  have h1 : ∑ j ∈ univ.erase k, |T⁻¹ j k| ≤ ∑ _j ∈ univ.erase k, K / m :=
    sum_le_sum fun j hj => goodT_inv_offdiag hT (ne_of_mem_erase hj)
  have h2 : ∑ _j ∈ univ.erase k, K / (m : ℝ) ≤ K := by
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; exact k.elim0
    · have hmr : (0 : ℝ) < m := by exact_mod_cast hm
      rw [mul_div_assoc', div_le_iff₀ hmr]
      have : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
      nlinarith
  linarith [goodT_inv_entry_le hT k k]

end Good

/-- The coordinate projection `P_{J^c}`. -/
noncomputable def Pm (J : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun j => if j ∈ J then 0 else 1

theorem Pm_mul_Pm (J : Finset (Fin m)) : Pm J * Pm J = Pm J := by
  unfold Pm
  rw [diagonal_mul_diagonal]
  congr 1; funext j; split_ifs <;> simp

theorem Pm_mulVec (J : Finset (Fin m)) (x : Fin m → ℝ) : Pm J *ᵥ x = fun j => if j ∈ J then 0 else x j := by
  funext j
  simp [Pm, mulVec_diagonal]

theorem mul_Pm_apply (T : Matrix (Fin m) (Fin m) ℝ) (J : Finset (Fin m)) (j k : Fin m) :
    (T * Pm J) j k = if k ∈ J then 0 else T j k := by
  simp [Pm, mul_diagonal]

theorem mul_Pm_row (T : Matrix (Fin m) (Fin m) ℝ) (J : Finset (Fin m)) (j : Fin m) :
    ∑ k, |(T * Pm J) j k| ≤ ∑ k, |T j k| :=
  sum_le_sum fun k _ => by rw [mul_Pm_apply]; split_ifs <;> simp

theorem mul_Pm_col (T : Matrix (Fin m) (Fin m) ℝ) (J : Finset (Fin m)) (k : Fin m) :
    ∑ j, |(T * Pm J) j k| ≤ ∑ j, |T j k| :=
  sum_le_sum fun j _ => by rw [mul_Pm_apply]; split_ifs <;> simp

/-- `Π = T P T⁻¹`. -/
noncomputable def PiM (T : Matrix (Fin m) (Fin m) ℝ) (J : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  T * Pm J * T⁻¹

/-- `Π` fixes the range of `T P`. -/
theorem PiM_fix {T : Matrix (Fin m) (Fin m) ℝ} (hdet : T.det ≠ 0) (J : Finset (Fin m)) (x : Fin m → ℝ) :
    PiM T J *ᵥ ((T * Pm J) *ᵥ x) = (T * Pm J) *ᵥ x := by
  rw [mulVec_mulVec]
  congr 1
  unfold PiM
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc T⁻¹, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul, Pm_mul_Pm]

end IBoundAux

end RegularSampling.IM
