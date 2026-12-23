/-
  The Taylor series of `f_λ(z) = log(1 + λ(e^{iz} − 1))` at `0` ([IM] §2): `f_λ(z) = Σ_ℓ c_ℓ(λ) z^ℓ` for `|z| < 1`, with
  `c₀ = 0`, `c₁ = iλ`, `c₂ = −λ(1 − λ)/2` (Mathlib's `Complex.hasSum_taylorSeries_on_ball`).
-/
import RegularSampling.Analysis.IMProof.Elementary
import Mathlib.Analysis.Complex.TaylorSeries

namespace RegularSampling.IM

namespace ElemAux

open Complex

/-- `f_λ(z) = Σ_ℓ c_ℓ(λ) z^ℓ` for `|z| < 1`. -/
theorem fl_hasSum {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => taylorCoeff k lam * z ^ k) (fl lam z) := by
  have hdiff : DifferentiableOn ℂ (fl lam) (Metric.ball 0 1) :=
    (differentiableOn_fl hl0 hl1).mono Metric.ball_subset_closedBall
  have h := Complex.hasSum_taylorSeries_on_ball hdiff (by simpa using hz)
  convert h using 1
  funext k
  rw [taylorCoeff_eq, sub_zero, smul_eq_mul, smul_eq_mul]
  unfold fl
  field_simp

/-- The factor `w(z) = 1 + λ(e^{iz} − 1)` and its derivative `λ i e^{iz}`. -/
theorem hasDerivAt_factor (lam : ℝ) (z : ℂ) :
    HasDerivAt (fun z : ℂ => 1 + (lam : ℂ) * (exp (I * z) - 1)) (lam * (I * exp (I * z))) z := by
  have h1 : HasDerivAt (fun z : ℂ => exp (I * z)) (exp (I * z) * I) z :=
    ((hasDerivAt_id z).const_mul I |>.cexp).congr_deriv (by simp)
  have := ((h1.sub_const 1).const_mul (lam : ℂ)).const_add 1
  convert this using 1; ring

theorem hasDerivAt_fl {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasDerivAt (fl lam) (lam * (I * exp (I * z)) / (1 + (lam : ℂ) * (exp (I * z) - 1))) z := by
  unfold fl
  exact (hasDerivAt_factor lam z).clog (Or.inl (re_factor_pos hl0 hl1 hz))

theorem taylorCoeff_zero (lam : ℝ) : taylorCoeff 0 lam = 0 := by
  simp [taylorCoeff]

theorem taylorCoeff_one {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) : taylorCoeff 1 lam = I * lam := by
  rw [taylorCoeff_eq, iteratedDeriv_one, (hasDerivAt_fl hl0 hl1 (by simp)).deriv]
  simp; ring

theorem taylorCoeff_two {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) :
    taylorCoeff 2 lam = -(lam * (1 - lam)) / 2 := by
  set g : ℂ → ℂ := fun z => lam * (I * exp (I * z)) / (1 + (lam : ℂ) * (exp (I * z) - 1)) with hg
  have hev : deriv (fl lam) =ᶠ[nhds 0] g := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
    exact (hasDerivAt_fl hl0 hl1 (le_of_lt (by simpa using hz))).deriv
  have hnum : HasDerivAt (fun z : ℂ => (lam : ℂ) * (I * exp (I * z))) (lam * (I * (exp (I * 0) * I))) 0 := by
    have h1 : HasDerivAt (fun z : ℂ => exp (I * z)) (exp (I * 0) * I) 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_mul I |>.cexp).congr_deriv (by simp)
    exact (h1.const_mul I).const_mul (lam : ℂ)
  have hden := hasDerivAt_factor lam 0
  have hg' : HasDerivAt g ((lam * (I * (exp (I * 0) * I)) * (1 + (lam : ℂ) * (exp (I * 0) - 1)) -
      lam * (I * exp (I * 0)) * (lam * (I * exp (I * 0)))) / (1 + (lam : ℂ) * (exp (I * 0) - 1)) ^ 2) 0 :=
    hnum.div hden (by simp)
  rw [taylorCoeff_eq, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hg'.deriv]
  simp only [mul_zero, Complex.exp_zero, sub_self, mul_zero, add_zero, one_pow, div_one]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

end ElemAux

end RegularSampling.IM
