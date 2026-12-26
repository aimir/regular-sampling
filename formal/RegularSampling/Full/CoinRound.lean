/-
  M5, formula nodes: the clamped rounding of the coins' fractions.

  `aJ j XN XD = min(2^j, ⌊(2^{j+1} XN + XD)/(2 XD)⌋)` (or `0` when `XN ≤ 0`) is within `1` of `2^j x` whenever
  `x ∈ (0, 1]` and `lerr (XN/XD) x ≤ 2^{−j−3}` (`aJ_approx`, from `round_approx`), it lies in `[0, 2^j]`
  (`aJ_range`), and so has at most `j + 1` bits (`aJ_size`).
-/
import RegularSampling.Machine.RM.FpComb
import RegularSampling.Analysis.CBias

namespace RegularSampling

namespace RM

namespace HL

open Num

theorem aJ_nonpos (j : ℕ) {xN : ℤ} (xD : ℤ) (h : xN ≤ 0) : aJ j xN xD = 0 := by
  simp [aJ, not_lt.2 h]

theorem aJ_range (j : ℕ) (xN xD : ℤ) : 0 ≤ aJ j xN xD ∧ aJ j xN xD ≤ 2 ^ j := by
  unfold aJ
  split_ifs with h1 h2
  · refine ⟨le_min (by positivity) (Int.ediv_nonneg ?_ (by omega)), min_le_left _ _⟩
    exact add_nonneg (mul_nonneg (by positivity) h1.le) h2.le
  all_goals exact ⟨le_rfl, by positivity⟩

theorem aJ_size (j : ℕ) (xN xD : ℤ) : Nat.size (aJ j xN xD).natAbs ≤ j + 1 := by
  obtain ⟨h0, h1⟩ := aJ_range j xN xD
  rw [Nat.size_le]
  have : ((aJ j xN xD).natAbs : ℤ) ≤ 2 ^ j := by rw [Int.natAbs_of_nonneg h0]; exact h1
  have h2 : (aJ j xN xD).natAbs ≤ 2 ^ j := by exact_mod_cast this
  exact h2.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))

/-- **The clamped rounding approximates `2^j x`.** -/
theorem aJ_approx {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {xN xD : ℤ} (hN : 0 < xN) (hD : 0 < xD) (j : ℕ)
    (h : lerr ((xN : ℝ) / xD) x ≤ (1 / 2) ^ (j + 3)) : |(aJ j xN xD : ℝ) - 2 ^ j * x| ≤ 1 := by
  lift xN to ℕ using hN.le
  lift xD to ℕ using hD.le
  have hN' : 0 < xN := by exact_mod_cast hN
  have hD' : 0 < xD := by exact_mod_cast hD
  have h' : lerr ((xN : ℝ) / (xD : ℝ)) x ≤ (1 / 2) ^ (j + 3) := by simpa only [Int.cast_natCast] using h
  have hr := round_approx hx0 hx1 hD' hN' j h'
  set q := (2 ^ (j + 1) * xN + xD) / (2 * xD) with hqdef
  have hq : (2 * 2 ^ j * (xN : ℤ) + xD) / (2 * xD) = (q : ℤ) := by
    rw [hqdef, show (2 : ℤ) * 2 ^ j = 2 ^ (j + 1) by ring]; push_cast; rfl
  have ha : aJ j xN xD = min (2 ^ j) (q : ℤ) := by
    simp only [aJ, if_pos hN, if_pos hD, hq]
  rw [ha]
  have hx2 : 2 ^ j * x ≤ 2 ^ j := by
    have : (0 : ℝ) < 2 ^ j := by positivity
    nlinarith
  rcases le_total (q : ℤ) (2 ^ j) with hle | hle
  · rw [min_eq_right hle]; exact_mod_cast hr
  · rw [min_eq_left hle]
    have hle' : (2 : ℝ) ^ j ≤ q := by exact_mod_cast hle
    have := (abs_le.1 hr).2
    rw [abs_le]; push_cast; constructor <;> linarith

/-- At `x = 0`, a nonpositive numerator gives the exact value. -/
theorem aJ_zero (j : ℕ) {xN : ℤ} (xD : ℤ) (h : xN ≤ 0) : |(aJ j xN xD : ℝ) - 2 ^ j * 0| ≤ 1 := by
  rw [aJ_nonpos j xD h]; norm_num

end HL

end RM

end RegularSampling
