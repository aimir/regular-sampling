/-
  Certified numerics: bounds on the inputs of `F_p` — integer polynomials on `[−1, 1]`, the Taylor coefficients
  `c_ℓ(λ)`, and the logistic weights.

  * `poly_abs_le`, `poly_lip`: `|P(a)| ≤ Σ|p_i|` and `|P(a) − P(b)| ≤ (Σ i|p_i|) |a − b|` for `|a|, |b| ≤ 1`;
  * `taylorCoeff_le`, `taylorCoeff_lip`: the same for `c_ℓ = i^ℓ P_{ℓ−1}/ℓ!` on `(0, 1)`;
  * `logistic_abs_sub`, `wdiff_le`: `|λ(x) − λ(x′)| ≤ |x − x′|/4`, and the weight `λ(1 − λ)` moves by at most as much
    as `λ`.
-/
import RegularSampling.Analysis.TaylorPoly
import RegularSampling.Analysis.BetaIter

namespace RegularSampling.Num

open Finset Polynomial

/-- The sum of the moduli of the coefficients. -/
noncomputable def cabs (p : Polynomial ℤ) : ℝ := ∑ i ∈ p.support, |(p.coeff i : ℝ)|

/-- The sum of `i |p_i|`. -/
noncomputable def clip (p : Polynomial ℤ) : ℝ := ∑ i ∈ p.support, (i : ℝ) * |(p.coeff i : ℝ)|

theorem evalz_eq_sum (p : Polynomial ℤ) (a : ℝ) :
    p.eval₂ (Int.castRingHom ℝ) a = ∑ i ∈ p.support, (p.coeff i : ℝ) * a ^ i := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]; rfl

theorem poly_abs_le (p : Polynomial ℤ) {a : ℝ} (ha : |a| ≤ 1) : |p.eval₂ (Int.castRingHom ℝ) a| ≤ cabs p := by
  rw [evalz_eq_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ha)

theorem pow_sub_pow_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : ∀ i : ℕ, |a ^ i - b ^ i| ≤ i * |a - b|
  | 0 => by simp
  | i + 1 => by
    have ih := pow_sub_pow_le ha hb i
    have e : a ^ (i + 1) - b ^ (i + 1) = a * (a ^ i - b ^ i) + (a - b) * b ^ i := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow]
    have h1 : |a| * |a ^ i - b ^ i| ≤ |a ^ i - b ^ i| := mul_le_of_le_one_left (abs_nonneg _) ha
    have h2 : |a - b| * |b| ^ i ≤ |a - b| := mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hb)
    push_cast
    linarith

theorem poly_lip (p : Polynomial ℤ) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |p.eval₂ (Int.castRingHom ℝ) a - p.eval₂ (Int.castRingHom ℝ) b| ≤ clip p * |a - b| := by
  rw [evalz_eq_sum, evalz_eq_sum, ← sum_sub_distrib, clip, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul]
  calc |(p.coeff i : ℝ)| * |a ^ i - b ^ i| ≤ |(p.coeff i : ℝ)| * (i * |a - b|) :=
        mul_le_mul_of_nonneg_left (pow_sub_pow_le ha hb i) (abs_nonneg _)
    _ = (i : ℝ) * |(p.coeff i : ℝ)| * |a - b| := by ring

theorem cabs_nonneg (p : Polynomial ℤ) : 0 ≤ cabs p := sum_nonneg fun i _ => abs_nonneg _
theorem clip_nonneg (p : Polynomial ℤ) : 0 ≤ clip p := sum_nonneg fun i _ => by positivity

/-! ### Taylor coefficients -/

open IM IM.ElemAux in
theorem taylorCoeff_le {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (n : ℕ) :
    ‖taylorCoeff (n + 1) lam‖ ≤ cabs (bp n) / (n + 1).factorial := by
  rw [taylorCoeff_poly hl0 hl1 n, norm_div, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  gcongr
  exact poly_abs_le _ (by rw [abs_le]; constructor <;> linarith)

open IM IM.ElemAux in
theorem taylorCoeff_lip {lam lam' : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (hl0' : 0 < lam') (hl1' : lam' < 1) (n : ℕ) :
    ‖taylorCoeff (n + 1) lam - taylorCoeff (n + 1) lam'‖ ≤ clip (bp n) / (n + 1).factorial * |lam - lam'| := by
  rw [taylorCoeff_poly hl0 hl1 n, taylorCoeff_poly hl0' hl1' n, ← sub_div, ← mul_sub, norm_div, norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  exact poly_lip _ (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)

/-! ### Logistic weights -/

open IM IM.BetaIter in
theorem logistic_abs_sub (x x' : ℝ) : |logistic x - logistic x'| ≤ |x - x'| / 4 := by
  rcases le_total x x' with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (logistic_mono' h)), abs_of_nonpos (by linarith)]
    have := logistic_lip h; linarith
  · rw [abs_of_nonneg (sub_nonneg.2 (logistic_mono' h)), abs_of_nonneg (by linarith)]
    exact logistic_lip h

theorem wdiff_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |a * (1 - a) - b * (1 - b)| ≤ |a - b| := by
  have e : a * (1 - a) - b * (1 - b) = (a - b) * (1 - a - b) := by ring
  rw [e, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith)

end RegularSampling.Num
