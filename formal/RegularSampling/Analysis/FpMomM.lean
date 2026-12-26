/-
  Certified numerics: the moments of `F_p` as the machine computes them.

  * `owL_getD`: the owner of a position, `(owL ℓ s).getD x 0`, counts the blocks ending at or before `x`
    (`ownC`);
  * `lowB_count`: the lowest set bit of `Z ≠ 0` counts the `y` with `2^{y+1} ∣ Z`;
  * `wkM_eq_wickC`: the Wick sum of a tuple is `wickC` on the bitmask `2^L − 1`, which a table over masks computes
    by `wickC_bits`.
-/
import RegularSampling.Analysis.FpMach

namespace RegularSampling.Num

open Finset IM.CumAux

/-! ### Owners by counting -/

/-- The number of blocks ending at or before position `x`. -/
def ownC (ℓ : ℕ → ℕ) (s x : ℕ) : ℕ := ∑ i ∈ range s, if ∑ i' ∈ range (i + 1), ℓ i' ≤ x then 1 else 0

theorem owL_succ (ℓ : ℕ → ℕ) (s : ℕ) : owL ℓ (s + 1) = owL ℓ s ++ List.replicate (ℓ s) s := by
  unfold owL; rw [List.range_succ, List.flatMap_append]; simp

theorem ownC_succ (ℓ : ℕ → ℕ) (s x : ℕ) :
    ownC ℓ (s + 1) x = ownC ℓ s x + if ∑ i' ∈ range (s + 1), ℓ i' ≤ x then 1 else 0 := by
  unfold ownC; rw [sum_range_succ]

/-- **The owner of a position.** -/
theorem owL_getD (ℓ : ℕ → ℕ) : ∀ s x, (owL ℓ s).getD x 0 = if x < ∑ i ∈ range s, ℓ i then ownC ℓ s x else 0
  | 0, x => by simp [owL]
  | s + 1, x => by
    have hlen : (owL ℓ s).length = ∑ i ∈ range s, ℓ i := length_owL ℓ s
    have hS : ∑ i ∈ range (s + 1), ℓ i = ∑ i ∈ range s, ℓ i + ℓ s := sum_range_succ _ _
    rw [owL_succ, ownC_succ]
    by_cases h1 : x < ∑ i ∈ range s, ℓ i
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; exact h1), owL_getD ℓ s x, if_pos h1, if_pos (by omega),
        if_neg (by omega), add_zero]
    · by_cases h2 : x < ∑ i ∈ range (s + 1), ℓ i
      · rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, List.getD_eq_getElem?_getD,
          List.getElem?_replicate, if_pos (by omega), Option.getD_some, if_pos h2, if_neg (by omega)]
        have : ownC ℓ s x = s := by
          unfold ownC
          rw [sum_congr rfl fun i hi => if_pos (le_trans (sum_le_sum_of_subset (fun z hz => mem_range.2
            (lt_of_lt_of_le (mem_range.1 hz) (Nat.succ_le_of_lt (mem_range.1 hi))))) (not_lt.1 h1))]
          simp
        omega
      · rw [List.getD_eq_default _ _ (by rw [List.length_append, hlen, List.length_replicate]; omega), if_neg h2]

/-! ### The lowest set bit by counting -/

theorem dvd_iff_lt_lowB {Z : ℕ} (hZ : Z ≠ 0) (y : ℕ) : Z % 2 ^ (y + 1) = 0 ↔ y < lowB Z := by
  obtain ⟨h1, h2⟩ := lowB_spec hZ
  constructor
  · intro h
    by_contra hc
    have := Nat.testBit_mod_two_pow Z (y + 1) (lowB Z)
    rw [h, Nat.zero_testBit, h1] at this
    simp at this; omega
  · intro hy
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < y + 1
    · rw [h2 i (by omega)]; simp
    · simp [hi]

theorem lowB_lt {Z K : ℕ} (hZ : Z ≠ 0) (hK : Z < 2 ^ K) : lowB Z < K := by
  by_contra hc
  have := Nat.testBit_lt_two_pow (hK.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc)))
  rw [(lowB_spec hZ).1] at this; exact absurd this (by simp)

/-- **The lowest set bit by counting.** -/
theorem lowB_count {Z K : ℕ} (hZ : Z ≠ 0) (hK : Z < 2 ^ K) :
    ∑ y ∈ range K, (if Z % 2 ^ (y + 1) = 0 then 1 else 0) = lowB Z := by
  rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, mul_one]
  have : (range K).filter (fun y => Z % 2 ^ (y + 1) = 0) = range (lowB Z) := by
    ext y; simp only [mem_filter, mem_range, dvd_iff_lt_lowB hZ]
    have := lowB_lt hZ hK; omega
  rw [this, card_range]

/-! ### Wick sums on masks -/

theorem bset_two_pow_sub_one {K n : ℕ} (h : n ≤ K) : bset K (2 ^ n - 1) = range n := by
  ext j; simp only [mem_bset, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, mem_range]; omega

theorem toFinset_range (n : ℕ) : (List.range n).toFinset = range n := by ext; simp

/-- **The Wick sum of a tuple on a mask.** -/
theorem wkM_eq_wickC (m ℓ₀ s : ℕ) (A : ℕ → ℕ → ℤ) (τ : ℕ) {K : ℕ} (hK : tLs m ℓ₀ s τ ≤ K) :
    wkM m ℓ₀ s A τ = wickC (cvM m ℓ₀ s A τ) (bset K (2 ^ tLs m ℓ₀ s τ - 1)) := by
  unfold wkM
  have h := wickL_eq_sum (cvM m ℓ₀ s A τ) (List.range (tLs m ℓ₀ s τ))
  rw [List.length_range] at h
  rw [← h, bset_two_pow_sub_one hK, ← toFinset_range, wickC_eq_wickL _ _ List.pairwise_lt_range]

end RegularSampling.Num
