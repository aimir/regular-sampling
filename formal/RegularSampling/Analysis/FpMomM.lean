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

/-! ### Bounds -/

theorem bpc_abs_le : ∀ n t, |bpc n t| ≤ ((2 * (n + t) + 2 : ℕ) : ℤ) ^ n
  | 0, t => by simp only [bpc, pow_zero]; split_ifs <;> simp
  | n + 1, 0 => by simp only [bpc, abs_zero]; positivity
  | n + 1, t + 1 => by
    rw [bpc]
    have h1 := bpc_abs_le n (t + 1)
    have h2 := bpc_abs_le n t
    have hm1 : ((2 * (n + (t + 1)) + 2 : ℕ) : ℤ) ^ n ≤ ((2 * (n + 1 + (t + 1)) + 2 : ℕ) : ℤ) ^ n :=
      pow_le_pow_left₀ (by positivity) (by push_cast; linarith) n
    have hm2 : ((2 * (n + t) + 2 : ℕ) : ℤ) ^ n ≤ ((2 * (n + 1 + (t + 1)) + 2 : ℕ) : ℤ) ^ n :=
      pow_le_pow_left₀ (by positivity) (by push_cast; linarith) n
    have hB : (0 : ℤ) ≤ ((2 * (n + 1 + (t + 1)) + 2 : ℕ) : ℤ) ^ n := by positivity
    calc |((t : ℤ) + 1) * bpc n (t + 1) - t * bpc n t| ≤ ((t : ℤ) + 1) * |bpc n (t + 1)| + t * |bpc n t| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (t : ℤ) + 1),
            abs_of_nonneg (by positivity : (0 : ℤ) ≤ (t : ℤ))]
      _ ≤ ((t : ℤ) + 1) * ((2 * (n + 1 + (t + 1)) + 2 : ℕ) : ℤ) ^ n + t * ((2 * (n + 1 + (t + 1)) + 2 : ℕ) : ℤ) ^ n := by
          gcongr
          · exact h1.trans hm1
          · exact h2.trans hm2
      _ = (2 * t + 1) * ((2 * (n + 1 + (t + 1)) + 2 : ℕ) : ℤ) ^ n := by ring
      _ ≤ ((2 * (n + 1 + (t + 1)) + 2 : ℕ) : ℤ) * ((2 * (n + 1 + (t + 1)) + 2 : ℕ) : ℤ) ^ n := by
          gcongr; push_cast; linarith
      _ = _ := by rw [pow_succ]; ring

/-- **Wick sums are bounded** by `(|Z| M)^{|Z|}`. -/
theorem wickC_abs_le (cv : ℕ → ℕ → ℤ) {M : ℤ} (hM : 1 ≤ M) (hcv : ∀ x y, |cv x y| ≤ M) :
    ∀ Z : Finset ℕ, |wickC cv Z| ≤ (Z.card * M) ^ Z.card := by
  intro Z
  induction h : Z.card using Nat.strong_induction_on generalizing Z with
  | _ k ih =>
    by_cases hZ : Z.Nonempty
    · rw [wickC_nonempty _ hZ]
      have hk : 1 ≤ k := by rw [← h]; exact hZ.card_pos
      have hterm : ∀ y ∈ Z.erase (Z.min' hZ), |cv (Z.min' hZ) y * wickC cv ((Z.erase (Z.min' hZ)).erase y)| ≤
          M * (k * M) ^ (k - 1) := fun y hy => by
        have hc := card_erase_erase (Z.min'_mem hZ) hy
        have := ih _ (by omega) ((Z.erase (Z.min' hZ)).erase y) rfl
        rw [abs_mul]
        refine mul_le_mul (hcv _ _) (this.trans ?_) (abs_nonneg _) (by linarith)
        have h0 : (0 : ℤ) ≤ ((((Z.erase (Z.min' hZ)).erase y).card : ℕ) : ℤ) * M := by positivity
        calc ((((Z.erase (Z.min' hZ)).erase y).card : ℕ) * M) ^ ((Z.erase (Z.min' hZ)).erase y).card
            ≤ ((k : ℤ) * M) ^ ((Z.erase (Z.min' hZ)).erase y).card :=
              pow_le_pow_left₀ h0 (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega)) (by linarith)) _
          _ ≤ ((k : ℤ) * M) ^ (k - 1) := pow_le_pow_right₀ (by
              have : (1 : ℤ) ≤ k := by exact_mod_cast hk
              nlinarith) (by omega)
      calc |∑ y ∈ Z.erase (Z.min' hZ), cv (Z.min' hZ) y * wickC cv ((Z.erase (Z.min' hZ)).erase y)|
          ≤ ∑ y ∈ Z.erase (Z.min' hZ), |cv (Z.min' hZ) y * wickC cv ((Z.erase (Z.min' hZ)).erase y)| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y ∈ Z.erase (Z.min' hZ), M * (k * M) ^ (k - 1) := sum_le_sum hterm
        _ = ((k - 1 : ℕ) : ℤ) * (M * (k * M) ^ (k - 1)) := by
            rw [sum_const, card_erase_of_mem (Z.min'_mem hZ), h, nsmul_eq_mul]
        _ ≤ (k * M) * (k * M) ^ (k - 1) := by
            have : (0 : ℤ) ≤ M * (k * M) ^ (k - 1) := by positivity
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            push_cast [Nat.cast_sub hk]; nlinarith
        _ = (k * M) ^ k := by rw [← pow_succ']; congr 1; omega
    · rw [not_nonempty_iff_eq_empty] at hZ
      subst hZ
      rw [wickC_empty]
      simp at h; subst h; simp

/-- The pair weights are bounded by `4 B`. -/
theorem cvM_abs_le (m ℓ₀ s : ℕ) (A : ℕ → ℕ → ℤ) {B : ℤ} (hA : ∀ j k, j < m → k < m → |A j k| ≤ B) (hm : 0 < m)
    (τ x y : ℕ) : |cvM m ℓ₀ s A τ x y| ≤ 4 * B := by
  unfold cvM
  simp only
  set ox := (owL (tLf m ℓ₀ τ) s).getD x 0
  set oy := (owL (tLf m ℓ₀ τ) s).getD y 0
  set a1 := A (tJf m ℓ₀ τ ox) (tJf m ℓ₀ τ oy)
  set a2 := A (tJf m ℓ₀ τ ox) (tKf m ℓ₀ τ oy)
  set a3 := A (tKf m ℓ₀ τ ox) (tJf m ℓ₀ τ oy)
  set a4 := A (tKf m ℓ₀ τ ox) (tKf m ℓ₀ τ oy)
  have hJ : ∀ o, tJf m ℓ₀ τ o < m := fun o => Nat.mod_lt _ hm
  have hK : ∀ o, tKf m ℓ₀ τ o < m := fun o => Nat.mod_lt _ hm
  have h1 : |a1| ≤ B := hA _ _ (hJ _) (hJ _)
  have h2 : |a2| ≤ B := hA _ _ (hJ _) (hK _)
  have h3 : |a3| ≤ B := hA _ _ (hK _) (hJ _)
  have h4 : |a4| ≤ B := hA _ _ (hK _) (hK _)
  have e1 := abs_add_le (a1 + a2 + a3) a4
  have e2 := abs_add_le (a1 + a2) a3
  have e3 := abs_add_le a1 a2
  linarith

end RegularSampling.Num
