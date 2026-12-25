/-
  Certified numerics: `F_p` at a solution as a real product.

  At `δ = 0` the cumulants are real (`FpReal`), so
  `F_p = 2 M (2π)^{−m/2} |Q_w|^{−1/2} exp(Σ_{r=1}^{r₀} κ_r/r!)` with every factor a positive real (`formulaF_eq_real`).
-/
import RegularSampling.Analysis.FpReal
import RegularSampling.Analysis.IMProof.Box
import RegularSampling.Analysis.IM1Tame

namespace RegularSampling.IM

namespace CumAux

open Finset Complex

variable {m : ℕ}

/-- The moments of `R` at `β`. -/
noncomputable def muR (y : Fin m → ℕ) (β : Fin m → ℝ) (ℓ₀ : ℕ) (s : ℕ) : ℂ :=
  gaussExp (Qw (completeHost m) β)⁻¹ (polyR (completeHost m) y β ℓ₀ ^ s)

/-- The real exponent `Σ_{r=1}^{r₀} κ_r/r!`. -/
noncomputable def expoR (y : Fin m → ℕ) (β : Fin m → ℝ) (ℓ₀ r₀ : ℕ) : ℝ :=
  ∑ r ∈ Icc 1 r₀, (cumulant (muR y β ℓ₀) r).re / r.factorial

theorem muR_im (hm : 7 ≤ m) (y : Fin m → ℕ) (β : Fin m → ℝ) (ℓ₀ : ℕ)
    (hδ : ∀ j, delta (completeHost m) y β j = 0) (s : ℕ) : (muR y β ℓ₀ s).im = 0 :=
  gaussExp_polyR_pow_im (MainAux.Qw_posDef _ β hm (completeHost_nearComplete 2)).inv y β ℓ₀ s hδ

/-- **`F_p` at a solution is a positive real product.** -/
theorem formulaF_eq_real (hm : 7 ≤ m) (y : Fin m → ℕ) (β : Fin m → ℝ) (ℓ₀ r₀ : ℕ)
    (hδ : ∀ j, delta (completeHost m) y β j = 0) :
    formulaF (completeHost m) y β ℓ₀ r₀ =
      ((2 * bigM (completeHost m) y β * (2 * Real.pi) ^ (-(m : ℝ) / 2) *
        (Qw (completeHost m) β).det ^ (-(1 : ℝ) / 2) * Real.exp (expoR y β ℓ₀ r₀) : ℝ) : ℂ) := by
  have hκ := cumulant_im (muR y β ℓ₀) (muR_im hm y β ℓ₀ hδ)
  have hz : (∑ r ∈ Icc 1 r₀, cumulant (fun s => gaussExp (Qw (completeHost m) β)⁻¹ (polyR (completeHost m) y β ℓ₀ ^ s)) r /
      (r.factorial : ℂ)) = ((expoR y β ℓ₀ r₀ : ℝ) : ℂ) := by
    unfold expoR
    push_cast
    refine sum_congr rfl fun r _ => ?_
    have h := hκ r
    unfold muR at h
    rw [show cumulant (fun s => gaussExp (Qw (completeHost m) β)⁻¹ (polyR (completeHost m) y β ℓ₀ ^ s)) r =
      ((cumulant (fun s => gaussExp (Qw (completeHost m) β)⁻¹ (polyR (completeHost m) y β ℓ₀ ^ s)) r).re : ℂ) from
        Complex.ext (by simp) (by simpa using h)]
    rfl
  unfold formulaF
  simp only
  rw [hz, ← Complex.ofReal_exp]
  push_cast
  ring

end CumAux

end RegularSampling.IM
