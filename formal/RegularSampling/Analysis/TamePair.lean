/-
  Pair bounds from tameness: if `y` is `C`-tame on `K_m` with density `λ`, every `λ_jk = λ(β*_j + β*_k)` is in
  `e^{±2C} λ` and every `1 − λ_jk` in `e^{±2C}(1 − λ)` (the spread of `β*` moves pair sums by at most `2C`, and `λ` is
  their average).
-/
import RegularSampling.Analysis.TameDefs

namespace RegularSampling

open Finset

namespace TiltAux

theorem hostDeg_complete' {m : ℕ} (j : Fin m) : IM.hostDeg (IM.completeHost m) j = m - 1 := by
  unfold IM.hostDeg IM.completeHost
  rw [show (univ.filter fun k => decide (j ≠ k) = true) = univ.erase j by
    ext k; simp only [mem_filter, mem_univ, true_and, mem_erase, decide_eq_true_eq, and_true]; exact ne_comm]
  rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]

/-! ### Pair bounds from tameness -/

section Pure

variable {m : ℕ}

theorem pair_le (β : Fin m → ℝ) (C : ℝ) (hsp : ∀ j k, |β j - β k| ≤ C) (j k j' k' : Fin m) :
    IM.logistic (β j + β k) ≤ Real.exp (2 * C) * IM.logistic (β j' + β k') := by
  have h := IM.logistic_add_le (β j' + β k') ((β j + β k) - (β j' + β k'))
  rw [show β j' + β k' + (β j + β k - (β j' + β k')) = β j + β k by ring] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (IM.logistic_pos' _).le)
  calc |β j + β k - (β j' + β k')| = |(β j - β j') + (β k - β k')| := by ring_nf
    _ ≤ |β j - β j'| + |β k - β k'| := abs_add_le _ _
    _ ≤ C + C := add_le_add (hsp _ _) (hsp _ _)
    _ = 2 * C := by ring

theorem pair_le' (β : Fin m → ℝ) (C : ℝ) (hsp : ∀ j k, |β j - β k| ≤ C) (j k j' k' : Fin m) :
    1 - IM.logistic (β j + β k) ≤ Real.exp (2 * C) * (1 - IM.logistic (β j' + β k')) := by
  rw [IM.one_sub_logistic, IM.one_sub_logistic]
  have := pair_le (fun i => -β i) C (fun j k => by rw [show -β j - -β k = β k - β j by ring]; exact hsp k j)
    j k j' k'
  rw [neg_add, neg_add]
  exact this

theorem density_eq (hm : 2 ≤ m) (y : Fin m → ℕ) :
    IM.density (IM.completeHost m) y = (∑ j, (y j : ℝ)) / ((m : ℝ) * ((m : ℝ) - 1)) := by
  unfold IM.density
  congr 1
  rw [sum_congr rfl fun j _ => by rw [hostDeg_complete'], sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : 1 ≤ m := by omega
  rw [Nat.cast_sub this, Nat.cast_one]

theorem sum_pairs_const (c : ℝ) : ∑ _i : Fin m, ∑ _l ∈ univ.erase _i, c = (m : ℝ) * ((m : ℝ) - 1) * c := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega : 1 ≤ m)]
  push_cast
  ring

/-- **Pair bounds.** If `y` is `C`-tame on `K_m` (`m ≥ 2`) with density `λ`, then every `λ_jk = λ(β*_j + β*_k)` is in
`e^{±2C} λ` and every `1 − λ_jk` in `e^{±2C}(1 − λ)`. -/
theorem tame_pair (hm : 2 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : IM.Tame C y) (j k : Fin m) :
    Real.exp (-(2 * C)) * IM.density (IM.completeHost m) y ≤ IM.logistic (IM.betaStar y j + IM.betaStar y k) ∧
      IM.logistic (IM.betaStar y j + IM.betaStar y k) ≤ Real.exp (2 * C) * IM.density (IM.completeHost m) y ∧
      Real.exp (-(2 * C)) * (1 - IM.density (IM.completeHost m) y) ≤
        1 - IM.logistic (IM.betaStar y j + IM.betaStar y k) ∧
      1 - IM.logistic (IM.betaStar y j + IM.betaStar y k) ≤
        Real.exp (2 * C) * (1 - IM.density (IM.completeHost m) y) := by
  set β := IM.betaStar y
  set p := IM.logistic (β j + β k)
  have hsum : ∑ i, (y i : ℝ) = ∑ i, ∑ l ∈ univ.erase i, IM.logistic (β i + β l) := by
    refine sum_congr rfl fun i _ => ?_
    have := (IM.MVAux.delta_complete' y β i).symm.trans (ht.1 i)
    unfold IM.degMap at this
    linarith
  have hM : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  rw [density_eq hm, hsum]
  have hC := ht.2
  have he : Real.exp (2 * C) * Real.exp (-(2 * C)) = 1 := by rw [← Real.exp_add]; simp
  have hep : 0 < Real.exp (2 * C) := Real.exp_pos _
  have hen : 0 < Real.exp (-(2 * C)) := Real.exp_pos _
  -- lower and upper bounds of every term against `p`
  have hlo : ∀ i l, Real.exp (-(2 * C)) * p ≤ IM.logistic (β i + β l) := fun i l => by
    have := pair_le β C hC j k i l
    calc Real.exp (-(2 * C)) * p ≤ Real.exp (-(2 * C)) * (Real.exp (2 * C) * IM.logistic (β i + β l)) :=
          mul_le_mul_of_nonneg_left this hen.le
      _ = IM.logistic (β i + β l) := by rw [← mul_assoc, mul_comm (Real.exp _), he, one_mul]
  have hhi : ∀ i l, IM.logistic (β i + β l) ≤ Real.exp (2 * C) * p := fun i l => pair_le β C hC i l j k
  have hlo' : ∀ i l, Real.exp (-(2 * C)) * (1 - p) ≤ 1 - IM.logistic (β i + β l) := fun i l => by
    have := pair_le' β C hC j k i l
    calc Real.exp (-(2 * C)) * (1 - p) ≤ Real.exp (-(2 * C)) * (Real.exp (2 * C) * (1 - IM.logistic (β i + β l))) :=
          mul_le_mul_of_nonneg_left this hen.le
      _ = 1 - IM.logistic (β i + β l) := by rw [← mul_assoc, mul_comm (Real.exp _), he, one_mul]
  have hhi' : ∀ i l, 1 - IM.logistic (β i + β l) ≤ Real.exp (2 * C) * (1 - p) := fun i l =>
    pair_le' β C hC i l j k
  set Ss := ∑ i, ∑ l ∈ univ.erase i, IM.logistic (β i + β l)
  have hS1 : (m : ℝ) * ((m : ℝ) - 1) * (Real.exp (-(2 * C)) * p) ≤ Ss := by
    rw [← sum_pairs_const]; exact sum_le_sum fun i _ => sum_le_sum fun l _ => hlo i l
  have hS2 : Ss ≤ (m : ℝ) * ((m : ℝ) - 1) * (Real.exp (2 * C) * p) := by
    rw [← sum_pairs_const]; exact sum_le_sum fun i _ => sum_le_sum fun l _ => hhi i l
  have hS3 : (m : ℝ) * ((m : ℝ) - 1) * (Real.exp (-(2 * C)) * (1 - p)) ≤ (m : ℝ) * ((m : ℝ) - 1) - Ss := by
    have : ∑ i : Fin m, ∑ l ∈ univ.erase i, (1 - IM.logistic (β i + β l)) = (m : ℝ) * ((m : ℝ) - 1) - Ss := by
      simp only [sum_sub_distrib]; rw [show (∑ i : Fin m, ∑ l ∈ univ.erase i, (1 : ℝ)) =
        (m : ℝ) * ((m : ℝ) - 1) * 1 from sum_pairs_const 1, mul_one]
    rw [← this, ← sum_pairs_const]; exact sum_le_sum fun i _ => sum_le_sum fun l _ => hlo' i l
  have hS4 : (m : ℝ) * ((m : ℝ) - 1) - Ss ≤ (m : ℝ) * ((m : ℝ) - 1) * (Real.exp (2 * C) * (1 - p)) := by
    have : ∑ i : Fin m, ∑ l ∈ univ.erase i, (1 - IM.logistic (β i + β l)) = (m : ℝ) * ((m : ℝ) - 1) - Ss := by
      simp only [sum_sub_distrib]; rw [show (∑ i : Fin m, ∑ l ∈ univ.erase i, (1 : ℝ)) =
        (m : ℝ) * ((m : ℝ) - 1) * 1 from sum_pairs_const 1, mul_one]
    rw [← this, ← sum_pairs_const]; exact sum_le_sum fun i _ => sum_le_sum fun l _ => hhi' i l
  have hlam : Ss / ((m : ℝ) * ((m : ℝ) - 1)) * ((m : ℝ) * ((m : ℝ) - 1)) = Ss := div_mul_cancel₀ Ss hM.ne'
  have hlam1 : (m : ℝ) * ((m : ℝ) - 1) * (1 - Ss / ((m : ℝ) * ((m : ℝ) - 1))) = (m : ℝ) * ((m : ℝ) - 1) - Ss := by
    rw [mul_sub, mul_one, mul_comm _ (Ss / _), hlam]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : Ss / ((m : ℝ) * ((m : ℝ) - 1)) ≤ Real.exp (2 * C) * p := by
      rw [div_le_iff₀ hM]; linarith
    calc Real.exp (-(2 * C)) * (Ss / ((m : ℝ) * ((m : ℝ) - 1)))
        ≤ Real.exp (-(2 * C)) * (Real.exp (2 * C) * p) := mul_le_mul_of_nonneg_left h1 hen.le
      _ = p := by rw [← mul_assoc, mul_comm (Real.exp _), he, one_mul]
  · have h1 : Real.exp (-(2 * C)) * p ≤ Ss / ((m : ℝ) * ((m : ℝ) - 1)) := by rw [le_div_iff₀ hM]; linarith
    calc p = Real.exp (2 * C) * (Real.exp (-(2 * C)) * p) := by rw [← mul_assoc, he, one_mul]
      _ ≤ Real.exp (2 * C) * (Ss / ((m : ℝ) * ((m : ℝ) - 1))) := mul_le_mul_of_nonneg_left h1 hep.le
  · have h1 : 1 - Ss / ((m : ℝ) * ((m : ℝ) - 1)) ≤ Real.exp (2 * C) * (1 - p) := by
      have h2 : (m : ℝ) * ((m : ℝ) - 1) * (1 - Ss / ((m : ℝ) * ((m : ℝ) - 1))) ≤
          (m : ℝ) * ((m : ℝ) - 1) * (Real.exp (2 * C) * (1 - p)) := by rw [hlam1]; exact hS4
      exact le_of_mul_le_mul_left h2 hM
    calc Real.exp (-(2 * C)) * (1 - Ss / ((m : ℝ) * ((m : ℝ) - 1)))
        ≤ Real.exp (-(2 * C)) * (Real.exp (2 * C) * (1 - p)) := mul_le_mul_of_nonneg_left h1 hen.le
      _ = 1 - p := by rw [← mul_assoc, mul_comm (Real.exp _), he, one_mul]
  · have h1 : Real.exp (-(2 * C)) * (1 - p) ≤ 1 - Ss / ((m : ℝ) * ((m : ℝ) - 1)) := by
      have h2 : (m : ℝ) * ((m : ℝ) - 1) * (Real.exp (-(2 * C)) * (1 - p)) ≤
          (m : ℝ) * ((m : ℝ) - 1) * (1 - Ss / ((m : ℝ) * ((m : ℝ) - 1))) := by rw [hlam1]; exact hS3
      exact le_of_mul_le_mul_left h2 hM
    calc 1 - p = Real.exp (2 * C) * (Real.exp (-(2 * C)) * (1 - p)) := by rw [← mul_assoc, he, one_mul]
      _ ≤ Real.exp (2 * C) * (1 - Ss / ((m : ℝ) * ((m : ℝ) - 1))) := mul_le_mul_of_nonneg_left h1 hep.le

end Pure

end TiltAux

end RegularSampling
