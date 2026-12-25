/-
  Certified numerics: the Taylor coefficients `c_ℓ(λ)` of `f_λ(z) = log(1 + λ(e^{iz} − 1))` in closed form.

  With `g(z) = λe^{iz}/(1 + λ(e^{iz} − 1))` one has `f′ = i g` and `g′ = i g (1 − g)`, so
  `f^{(n+1)} = i^{n+1} P_n(g)` for the integer polynomials `P_0 = X`, `P_{n+1} = X(1 − X) P_n′` (the cumulants of a
  Bernoulli variable), and `c_{n+1}(λ) = i^{n+1} P_n(λ)/(n+1)!` (`taylorCoeff_poly`).
-/
import RegularSampling.Analysis.IMProof.Taylor

namespace RegularSampling.IM

namespace ElemAux

open Complex Polynomial

/-- `g(z) = λe^{iz}/(1 + λ(e^{iz} − 1))`. -/
noncomputable def gq (lam : ℝ) (z : ℂ) : ℂ := lam * exp (I * z) / (1 + (lam : ℂ) * (exp (I * z) - 1))

/-- `P_0 = X`, `P_{n+1} = X(1 − X)P_n′`. -/
noncomputable def bp : ℕ → Polynomial ℤ
  | 0 => X
  | n + 1 => X * (1 - X) * derivative (bp n)

theorem factor_ne {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 + (lam : ℂ) * (exp (I * z) - 1) ≠ 0 := fun h => by
  have := re_factor_pos hl0 hl1 hz
  rw [h] at this; simp at this

theorem gq_zero (lam : ℝ) : gq lam 0 = lam := by simp [gq]

theorem hasDerivAt_gq {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasDerivAt (gq lam) (I * gq lam z * (1 - gq lam z)) z := by
  have hD := factor_ne hl0 hl1 hz
  have h1 : HasDerivAt (fun z : ℂ => exp (I * z)) (exp (I * z) * I) z :=
    ((hasDerivAt_id z).const_mul I |>.cexp).congr_deriv (by simp)
  have hnum : HasDerivAt (fun z : ℂ => (lam : ℂ) * exp (I * z)) (lam * (exp (I * z) * I)) z := h1.const_mul _
  have hden := hasDerivAt_factor lam z
  have h := hnum.div hden hD
  have hfun : gq lam = (fun z : ℂ => (lam : ℂ) * exp (I * z)) / (fun z : ℂ => 1 + (lam : ℂ) * (exp (I * z) - 1)) := by
    funext w; rfl
  rw [hfun]
  convert h using 1
  simp only [Pi.div_apply]
  field_simp

theorem deriv_fl_eq {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    deriv (fl lam) z = I * gq lam z := by
  rw [(hasDerivAt_fl hl0 hl1 hz).deriv]
  unfold gq
  field_simp

/-- **The derivatives of `f_λ`** on the unit ball. -/
theorem iteratedDeriv_fl {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) :
    ∀ n : ℕ, ∀ z : ℂ, ‖z‖ < 1 → iteratedDeriv (n + 1) (fl lam) z = I ^ (n + 1) * aeval (gq lam z) (bp n)
  | 0, z, hz => by
    rw [zero_add, iteratedDeriv_one, deriv_fl_eq hl0 hl1 hz.le]
    simp [bp]
  | n + 1, z, hz => by
    have ih := iteratedDeriv_fl hl0 hl1 n
    have hev : iteratedDeriv (n + 1) (fl lam) =ᶠ[nhds z] fun w => I ^ (n + 1) * aeval (gq lam w) (bp n) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℂ) 1 by simpa using hz)] with w hw
      exact ih w (by simpa using hw)
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hp : HasDerivAt (fun w => aeval (gq lam w) (bp n))
        (aeval (gq lam z) (derivative (bp n)) * (I * gq lam z * (1 - gq lam z))) z := by
      have := (Polynomial.hasDerivAt (Polynomial.map (Int.castRingHom ℂ) (bp n)) (gq lam z)).comp z
        (hasDerivAt_gq hl0 hl1 hz.le)
      simp only [Polynomial.derivative_map, Function.comp_def] at this
      convert this using 1
      · funext w; rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]
      · rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]
    rw [(hp.const_mul (I ^ (n + 1))).deriv]
    simp only [bp, map_mul, map_sub, map_one, aeval_X]
    ring

/-- **The Taylor coefficients in closed form**: `c_{n+1}(λ) = i^{n+1} P_n(λ)/(n+1)!`. -/
theorem taylorCoeff_poly {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (n : ℕ) :
    taylorCoeff (n + 1) lam = I ^ (n + 1) * ((bp n).eval₂ (Int.castRingHom ℝ) lam : ℝ) / (n + 1).factorial := by
  rw [taylorCoeff_eq, iteratedDeriv_fl hl0 hl1 n 0 (by simp), gq_zero]
  congr 2
  rw [aeval_def]
  have : (algebraMap ℤ ℂ) = (Complex.ofRealHom.comp (Int.castRingHom ℝ)) := by ext; simp
  rw [this]
  exact (Polynomial.hom_eval₂ (bp n) (Int.castRingHom ℝ) Complex.ofRealHom lam).symm

end ElemAux

end RegularSampling.IM
