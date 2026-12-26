/-
  The FB and FB′ constants `c_FB`, `c_FB′` in closed form, as path sums over the strata.

  With `w_D(i) = b̲_D(i)/(4(i+1)M²)` and `w_L(t, j) = b̲_L(t, j)/(2(t+1)M²)` and the path sums
  `T_w(a, K) = Σ_{a ≤ j ≤ K} ∏_{a ≤ i < j} w(i)`:
  * `σ_FB(0) = T_{w_D}(0, J)/|pairings|` (`sigFBk_closed`);
  * `σ_FB′(0, 0) = Σ_{j ≤ J} ∏_{i<j} w_D(i) · T_{w_L(·, j)}(0, L₀)/|pairings|` (`sigP_closed`);
  and, with positive denominators, `T_{b/f}(0, K) = Σ_{j ≤ K} ∏_{i<j} b_i ∏_{j ≤ i < K} f_i / ∏_{i<K} f_i` (`Tg_frac`).
-/
import RegularSampling.Graph.SigmaExact

namespace RegularSampling

namespace DegSeq

open Finset

/-! ### Path sums -/

/-- `T_w(a, K) = Σ_{a ≤ j ≤ K} ∏_{a ≤ i < j} w(i)`. -/
def Tg (w : ℕ → ℚ) (a K : ℕ) : ℚ := ∑ j ∈ range (K + 1 - a), ∏ i ∈ range j, w (a + i)

theorem Tg_top (w : ℕ → ℚ) (K : ℕ) : Tg w K K = 1 := by
  simp [Tg]

theorem Tg_step (w : ℕ → ℚ) {a K : ℕ} (h : a < K) : Tg w a K = 1 + w a * Tg w (a + 1) K := by
  unfold Tg
  rw [show K + 1 - a = (K + 1 - (a + 1)) + 1 by omega, sum_range_succ', mul_sum]
  simp only [range_zero, prod_empty]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [prod_range_succ', add_zero, mul_comm]
  congr 1
  exact prod_congr rfl fun i _ => by rw [show a + (i + 1) = a + 1 + i by omega]

/-- **Path sums as fractions.** -/
theorem Tg_frac (b f : ℕ → ℕ) (K : ℕ) (hf : ∀ i < K, 0 < f i) :
    Tg (fun i => (b i : ℚ) / f i) 0 K =
      ((∑ j ∈ range (K + 1), (∏ i ∈ range j, b i) * ∏ t ∈ range (K - j), f (j + t) : ℕ) : ℚ) /
        ((∏ i ∈ range K, f i : ℕ) : ℚ) := by
  have hF : ((∏ i ∈ range K, f i : ℕ) : ℚ) ≠ 0 := by
    rw [Nat.cast_prod]; exact prod_ne_zero_iff.2 fun i hi => by exact_mod_cast (hf i (mem_range.1 hi)).ne'
  unfold Tg
  rw [Nat.sub_zero, eq_div_iff hF, sum_mul, Nat.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjK : j ≤ K := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hsplit : ∏ i ∈ range K, f i = (∏ i ∈ range j, f i) * ∏ t ∈ range (K - j), f (j + t) := by
    rw [← prod_range_add, Nat.add_sub_cancel' hjK]
  have hj0 : ((∏ i ∈ range j, f i : ℕ) : ℚ) ≠ 0 := by
    rw [Nat.cast_prod]
    exact prod_ne_zero_iff.2 fun i hi => by exact_mod_cast (hf i (by have := mem_range.1 hi; omega)).ne'
  have hj0' : ∏ x ∈ range j, ((f x : ℕ) : ℚ) ≠ 0 := by rw [← Nat.cast_prod]; exact hj0
  rw [hsplit, prod_div_distrib]
  simp only [zero_add]
  push_cast
  field_simp

variable {n : ℕ} (D : DegSeq n)

/-- The FB weights `w_D(i) = b̲_D(i)/(4(i+1)M²)`. -/
def wD (i : ℕ) : ℚ := (D.bloD i : ℚ) / ((4 * (i + 1) * D.M ^ 2 : ℕ) : ℚ)

/-- The FB′ weights `w_L(t, j) = b̲_L(t, j)/(2(t+1)M²)`. -/
def wL (j t : ℕ) : ℚ := (D.bloL t j : ℚ) / ((2 * (t + 1) * D.M ^ 2 : ℕ) : ℚ)

/-! ### FB -/

theorem sigFBk_eq (k : ℕ) (hk : k ≤ D.capJ) :
    D.sigFBk k = 1 / (D.pairings.card : ℚ) * Tg D.wD (D.capJ - k) D.capJ := by
  induction k with
  | zero => rw [Nat.sub_zero, Tg_top, mul_one]; rfl
  | succ k ih =>
    rw [sigFBk, ih (by omega), Tg_step D.wD (show D.capJ - (k + 1) < D.capJ by omega),
      show D.capJ - (k + 1) + 1 = D.capJ - k by omega, wD, show D.capJ - (k + 1) + 1 = D.capJ - k by omega]
    ring

/-- **`c_FB` as a path sum.** -/
theorem cFB_closed : D.cFB = 1 / (D.pairings.card : ℚ) * Tg D.wD 0 D.capJ * ∏ j ∈ D.R, ((D.y j).factorial : ℚ) := by
  rw [cFB_eq, sigFBk_eq D D.capJ le_rfl, Nat.sub_self]

/-! ### FB′ -/

theorem sigP_upper (j : ℕ) (hj : j ≤ D.capJ) :
    ∀ k, k + 1 ≤ D.capL → D.sigP (D.capL - k) j = 1 / (D.pairings.card : ℚ) * Tg (D.wL j) (D.capL - k) D.capL := by
  intro k
  induction k with
  | zero =>
    intro hL
    rw [Nat.sub_zero, sigP, if_pos ⟨le_rfl, hj⟩, if_neg (by omega), if_neg (by omega), Tg_top]; ring
  | succ k ih =>
    intro hL
    rw [sigP, if_pos ⟨by omega, hj⟩, if_pos (by omega), if_neg (by omega),
      show D.capL - (k + 1) + 1 = D.capL - k by omega, ih (by omega),
      Tg_step _ (show D.capL - (k + 1) < D.capL by omega), show D.capL - (k + 1) + 1 = D.capL - k by omega, wL,
      show D.capL - (k + 1) + 1 = D.capL - k by omega]
    ring

theorem sigP_bottom (j : ℕ) (hj : j ≤ D.capJ) :
    D.sigP 0 j = 1 / (D.pairings.card : ℚ) * Tg (D.wL j) 0 D.capL +
      (if j + 1 ≤ D.capJ then D.wD j * D.sigP 0 (j + 1) else 0) := by
  rw [sigP, if_pos ⟨Nat.zero_le _, hj⟩]
  have hD : (if 0 = 0 ∧ j + 1 ≤ D.capJ then D.sigP 0 (j + 1) * D.bloD j / (4 * (j + 1) * D.M ^ 2 : ℕ) else 0) =
      (if j + 1 ≤ D.capJ then D.wD j * D.sigP 0 (j + 1) else 0) := by
    by_cases h : j + 1 ≤ D.capJ
    · rw [if_pos ⟨rfl, h⟩, if_pos h, wD]; ring
    · rw [if_neg (fun h' => h h'.2), if_neg h]
  rw [hD, ← add_assoc]
  congr 1
  by_cases hL : 0 + 1 ≤ D.capL
  · rw [if_pos hL]
    have hu := sigP_upper D j hj (D.capL - 1) (by omega)
    rw [show D.capL - (D.capL - 1) = 1 by omega] at hu
    rw [hu, Tg_step _ (show 0 < D.capL by omega), wL]
    ring
  · rw [if_neg hL, show D.capL = 0 by omega, Tg_top]; ring

theorem sigP_col (k : ℕ) (hk : k ≤ D.capJ) :
    D.sigP 0 (D.capJ - k) = 1 / (D.pairings.card : ℚ) *
      ∑ t ∈ range (k + 1), (∏ i ∈ range t, D.wD (D.capJ - k + i)) * Tg (D.wL (D.capJ - k + t)) 0 D.capL := by
  induction k with
  | zero =>
    rw [sigP_bottom D _ (by omega), if_neg (by omega), add_zero]
    simp
  | succ k ih =>
    rw [sigP_bottom D _ (by omega), if_pos (by omega), show D.capJ - (k + 1) + 1 = D.capJ - k by omega,
      ih (by omega), sum_range_succ' _ (k + 1)]
    simp only [range_zero, prod_empty, one_mul, add_zero]
    rw [mul_add, add_comm]
    congr 1
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [prod_range_succ', add_zero, show D.capJ - (k + 1) + (t + 1) = D.capJ - k + t by omega]
    have : ∀ i, D.capJ - (k + 1) + (i + 1) = D.capJ - k + i := fun i => by omega
    simp only [this]
    ring

/-- **`c_FB′` as a path sum.** -/
theorem cFBp_closed : D.cFBp = 1 / (D.pairings.card : ℚ) *
    (∑ t ∈ range (D.capJ + 1), (∏ i ∈ range t, D.wD i) * Tg (D.wL t) 0 D.capL) *
      ∏ j ∈ D.R, ((D.y j).factorial : ℚ) := by
  rw [cFBp_eq]
  have h := sigP_col D D.capJ le_rfl
  rw [Nat.sub_self] at h
  simp only [zero_add] at h
  rw [h]

end DegSeq

end RegularSampling
