/-
  Certified numerics: the exponential and the logistic function in fixed point.

  Numbers are naturals read as multiples of `2^{−Q}`. The Taylor terms are computed with floor division,
  `T₀ = 2^Q`, `T_{i+1} = ⌊T_i z / (2^Q (i+1))⌋`, so `T_i` stays below `2^Q xⁱ/i!` (`x = z/2^Q`) by at most
  `Σ_{d<i} x^d/d!` (`expT_err`), and `expFix = Σ_{i<N} T_i` is within `N eˣ + 2^{Q+1} x^N/N!` of `2^Q eˣ`
  (`expFix_err`, the tail by Mathlib's `Complex.exp_bound'`). The logistic value
  `⌊2^Q E_s / (E_c + E_s)⌋` approximates `2^Q λ(s − c)` to within `δ + 1` units when both exponentials are within
  `δ ≤ 2^{Q−1}` of `2^Q e^s`, `2^Q e^c` (`lamFix_err`).
-/
import Mathlib

namespace RegularSampling.Num

open Finset

/-! ### Floor division -/

theorem cast_div_ge (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b - 1 ≤ ((a / b : ℕ) : ℝ) := by
  have h := Nat.div_add_mod a b
  have hm := Nat.mod_lt a hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_sub_one hb'.ne', div_le_iff₀ hb']
  have : ((a / b : ℕ) : ℝ) * b + (a % b : ℕ) = a := by exact_mod_cast (by rw [mul_comm]; exact h)
  have hm' : ((a % b : ℕ) : ℝ) < b := by exact_mod_cast hm
  linarith

theorem cast_div_le' (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := Nat.cast_div_le

/-! ### Taylor terms -/

/-- Fixed-point Taylor terms of `exp(z/2^Q)`. -/
def expT (Q z : ℕ) : ℕ → ℕ
  | 0 => 2 ^ Q
  | i + 1 => expT Q z i * z / (2 ^ Q * (i + 1))

/-- The fixed-point exponential: the first `N` Taylor terms. -/
def expFix (Q z N : ℕ) : ℕ := ∑ i ∈ range N, expT Q z i

section Taylor

variable (Q z : ℕ)

/-- The real number `z/2^Q`. -/
noncomputable def fx : ℝ := (z : ℝ) / 2 ^ Q

theorem fx_nonneg : 0 ≤ fx Q z := by unfold fx; positivity

theorem expT_succ_ge (i : ℕ) : (expT Q z i : ℝ) * fx Q z / (i + 1) - 1 ≤ expT Q z (i + 1) := by
  have h := cast_div_ge (expT Q z i * z) (2 ^ Q * (i + 1)) (by positivity)
  rw [expT]
  refine le_trans (le_of_eq ?_) h
  unfold fx; push_cast; field_simp

theorem expT_succ_le (i : ℕ) : (expT Q z (i + 1) : ℝ) ≤ (expT Q z i : ℝ) * fx Q z / (i + 1) := by
  rw [expT]
  refine (cast_div_le' _ _).trans (le_of_eq ?_)
  unfold fx; push_cast; field_simp

/-- `T_i ≤ 2^Q xⁱ/i!`. -/
theorem expT_le : ∀ i, (expT Q z i : ℝ) ≤ 2 ^ Q * fx Q z ^ i / i.factorial
  | 0 => by simp [expT]
  | i + 1 => by
    refine (expT_succ_le Q z i).trans ?_
    have ih := expT_le i
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have hx := fx_nonneg Q z
    calc (expT Q z i : ℝ) * fx Q z / (i + 1) ≤ 2 ^ Q * fx Q z ^ i / i.factorial * fx Q z / (i + 1) := by
          gcongr
      _ = 2 ^ Q * (fx Q z ^ i * fx Q z) / ((i + 1) * i.factorial) := by field_simp

/-- **The truncation error of the Taylor terms**: `2^Q xⁱ/i! − T_i ≤ Σ_{d<i} x^d/d!`. -/
theorem expT_err : ∀ i, 2 ^ Q * fx Q z ^ i / i.factorial - expT Q z i ≤
    ∑ d ∈ range i, fx Q z ^ d / d.factorial
  | 0 => by simp [expT]
  | i + 1 => by
    have ih := expT_err i
    have hge := expT_succ_ge Q z i
    have hx := fx_nonneg Q z
    rw [sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    -- e_{i+1} ≤ e_i x/(i+1) + 1
    have h1 : 2 ^ Q * fx Q z ^ (i + 1) / (i + 1).factorial - expT Q z (i + 1) ≤
        (2 ^ Q * fx Q z ^ i / i.factorial - expT Q z i) * fx Q z / (i + 1) + 1 := by
      have e : 2 ^ Q * fx Q z ^ (i + 1) / (i + 1).factorial =
          2 ^ Q * fx Q z ^ i / i.factorial * fx Q z / (i + 1) := by
        rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp
      rw [e]
      have : (2 ^ Q * fx Q z ^ i / i.factorial - expT Q z i) * fx Q z / (i + 1) =
          2 ^ Q * fx Q z ^ i / i.factorial * fx Q z / (i + 1) - expT Q z i * fx Q z / (i + 1) := by ring
      linarith
    refine h1.trans ?_
    have h2 : (2 ^ Q * fx Q z ^ i / i.factorial - expT Q z i) * fx Q z / (i + 1) ≤
        (∑ d ∈ range i, fx Q z ^ d / d.factorial) * fx Q z / (i + 1) := by gcongr
    have h3 : (∑ d ∈ range i, fx Q z ^ d / d.factorial) * fx Q z / (i + 1) ≤
        ∑ d ∈ range i, fx Q z ^ (d + 1) / (d + 1).factorial := by
      rw [sum_mul, sum_div]
      refine sum_le_sum fun d hd => ?_
      rw [mem_range] at hd
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      have hdf : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
      rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hdi : ((d : ℝ) + 1) ≤ (i : ℝ) + 1 := by exact_mod_cast (show d + 1 ≤ i + 1 by omega)
      have hp : 0 ≤ fx Q z ^ d * fx Q z := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hdi (mul_nonneg hp hdf.le)]
    linarith

theorem sum_exp_le (i : ℕ) : ∑ d ∈ range i, fx Q z ^ d / d.factorial ≤ Real.exp (fx Q z) :=
  Real.sum_le_exp_of_nonneg (fx_nonneg Q z) i

/-- **The Taylor tail** for `x/(N + 1) ≤ 1/2` (Mathlib's `Complex.exp_bound'`). -/
theorem exp_tail (x : ℝ) (hx : 0 ≤ x) (N : ℕ) (hN : x / (N + 1) ≤ 1 / 2) :
    |Real.exp x - ∑ i ∈ range N, x ^ i / i.factorial| ≤ x ^ N / N.factorial * 2 := by
  have h := Complex.exp_bound' (x := (x : ℂ)) (n := N) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]; push_cast; exact hN)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx] at h
  have e : Complex.exp (x : ℂ) - ∑ m ∈ range N, (x : ℂ) ^ m / (m.factorial : ℂ) =
      ((Real.exp x - ∑ i ∈ range N, x ^ i / i.factorial : ℝ) : ℂ) := by
    push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- **The fixed-point exponential.** -/
theorem expFix_err (N : ℕ) (hN : fx Q z / (N + 1) ≤ 1 / 2) :
    |(expFix Q z N : ℝ) - 2 ^ Q * Real.exp (fx Q z)| ≤
      N * Real.exp (fx Q z) + 2 ^ Q * (fx Q z ^ N / N.factorial * 2) := by
  have hx := fx_nonneg Q z
  have ht := exp_tail (fx Q z) hx N hN
  have hsum : (expFix Q z N : ℝ) = ∑ i ∈ range N, (expT Q z i : ℝ) := by unfold expFix; push_cast; rfl
  have hlo : ∑ i ∈ range N, (2 ^ Q * fx Q z ^ i / i.factorial - Real.exp (fx Q z)) ≤
      ∑ i ∈ range N, (expT Q z i : ℝ) :=
    sum_le_sum fun i _ => by linarith [expT_err Q z i, sum_exp_le Q z i]
  have hhi : ∑ i ∈ range N, (expT Q z i : ℝ) ≤ ∑ i ∈ range N, 2 ^ Q * fx Q z ^ i / i.factorial :=
    sum_le_sum fun i _ => expT_le Q z i
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hlo
  have e1 : ∑ i ∈ range N, 2 ^ Q * fx Q z ^ i / (i.factorial : ℝ) =
      2 ^ Q * ∑ i ∈ range N, fx Q z ^ i / i.factorial := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [e1] at hlo hhi
  rw [abs_le] at ht ⊢
  have h2 : (0 : ℝ) ≤ 2 ^ Q := by positivity
  have hE : 0 ≤ Real.exp (fx Q z) := (Real.exp_pos _).le
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left ht.2 h2]
  · nlinarith [mul_le_mul_of_nonneg_left ht.1 h2]

end Taylor

/-! ### The logistic function -/

/-- `⌊2^Q E_s / (E_c + E_s)⌋`, approximating `2^Q e^s/(e^c + e^s) = 2^Q λ(s − c)`. -/
def lamFix (Q Ec Es : ℕ) : ℕ := 2 ^ Q * Es / (Ec + Es)

/-- **The fixed-point logistic value** is within `δ + 1` units of `2^Q e^s/(e^c + e^s)` when the two exponentials
are within `δ ≤ 2^{Q−1}` of `2^Q e^s`, `2^Q e^c`, with `s, c ≥ 0`. -/
theorem lamFix_err (Q Ec Es : ℕ) (s c δ : ℝ) (hs : 0 ≤ s) (hc : 0 ≤ c) (hδ : δ ≤ 2 ^ Q / 2)
    (hEs : |(Es : ℝ) - 2 ^ Q * Real.exp s| ≤ δ) (hEc : |(Ec : ℝ) - 2 ^ Q * Real.exp c| ≤ δ) :
    |(lamFix Q Ec Es : ℝ) - 2 ^ Q * (Real.exp s / (Real.exp c + Real.exp s))| ≤ δ + 1 := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hes : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hec : 1 ≤ Real.exp c := Real.one_le_exp hc
  set a := 2 ^ Q * Real.exp s with ha
  set b := 2 ^ Q * Real.exp c with hb
  have ha1 : 2 ^ Q ≤ a := by rw [ha]; nlinarith
  have hb1 : 2 ^ Q ≤ b := by rw [hb]; nlinarith
  rw [abs_le] at hEs hEc
  have hsum : (2 : ℝ) ^ Q ≤ (Ec : ℝ) + Es := by linarith
  have hsum0 : (0 : ℝ) < (Ec : ℝ) + Es := lt_of_lt_of_le hQ hsum
  have hsum' : (0 : ℕ) < Ec + Es := by exact_mod_cast hsum0
  -- the exact quotient
  have e1 : 2 ^ Q * (Real.exp s / (Real.exp c + Real.exp s)) = 2 ^ Q * (a / (b + a)) := by
    rw [ha, hb]; field_simp
  rw [e1]
  set qq : ℝ := 2 ^ Q * (Es : ℝ) / ((Ec : ℝ) + Es) with hqq
  have hfl1 : (lamFix Q Ec Es : ℝ) ≤ qq := by
    unfold lamFix; refine (Num.cast_div_le' _ _).trans (le_of_eq ?_); push_cast; rfl
  have hfl2 : qq - 1 ≤ (lamFix Q Ec Es : ℝ) := by
    unfold lamFix
    have := Num.cast_div_ge (2 ^ Q * Es) (Ec + Es) hsum'
    push_cast at this; exact this
  have hab : 0 < b + a := by linarith
  have hdiff : |qq - 2 ^ Q * (a / (b + a))| ≤ δ := by
    rw [hqq, abs_le]
    have key : 2 ^ Q * (Es : ℝ) / ((Ec : ℝ) + Es) - 2 ^ Q * (a / (b + a)) =
        2 ^ Q * (((Es : ℝ) - a) * b - a * ((Ec : ℝ) - b)) / (((Ec : ℝ) + Es) * (b + a)) := by
      field_simp; ring
    rw [key]
    have hden : 0 < ((Ec : ℝ) + Es) * (b + a) := by positivity
    have hnum : |((Es : ℝ) - a) * b - a * ((Ec : ℝ) - b)| ≤ δ * (b + a) := by
      have h1 : |((Es : ℝ) - a) * b| ≤ δ * b := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < b)]
        exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
      have h2 : |a * ((Ec : ℝ) - b)| ≤ a * δ := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < a)]
        exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
      calc |((Es : ℝ) - a) * b - a * ((Ec : ℝ) - b)| ≤ |((Es : ℝ) - a) * b| + |a * ((Ec : ℝ) - b)| := abs_sub _ _
        _ ≤ δ * b + a * δ := add_le_add h1 h2
        _ = δ * (b + a) := by ring
    rw [abs_le] at hnum
    constructor
    · rw [le_div_iff₀ hden]
      nlinarith [mul_le_mul_of_nonneg_left hsum (show 0 ≤ δ * (b + a) from by
        have := abs_nonneg ((Es : ℝ) - a); nlinarith [hnum.1, hnum.2])]
    · rw [div_le_iff₀ hden]
      nlinarith [mul_le_mul_of_nonneg_left hsum (show 0 ≤ δ * (b + a) from by
        have := abs_nonneg ((Es : ℝ) - a); nlinarith [hnum.1, hnum.2])]
  rw [abs_le] at hdiff ⊢
  constructor <;> linarith

end RegularSampling.Num
