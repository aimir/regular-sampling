/-
  [IM] layer L6 (§3 and §5.1): the integral inside the parallelepiped `𝓑₀ = T U_m(ρ)`.
  Leaves: `Qw_posDef` and `exists_goodT` ([IM] Lemma `quadform`, from Theorem A.1 = [mother, Lemma 4.9]) and
  `inbox` ([IM] Theorem `inbox`, from `genbox`: `applydaughter`, `truncatedsum`, `better`).
-/
import RegularSampling.Analysis.IMProof.Core
import RegularSampling.Analysis.IMProof.Fourier
import RegularSampling.Analysis.IMProof.Gauss

namespace RegularSampling.IM

namespace MainAux

open Finset MeasureTheory

variable {m : ℕ}

/-- `Q_w` is positive definite for `K_m` minus at most two edges, `m ≥ 5` (part of [IM] Lemma `quadform`). -/
theorem Qw_posDef (G : Host m) (β : Fin m → ℝ) (hm : 5 ≤ m) (hG : G.IsNearComplete 2) : (Qw G β).PosDef := by
  sorry

/-- **[IM] Lemma `quadform` (c)** (from Theorem A.1): for `m ≥ m₀` there is a good `T` with a constant `K`
depending only on the parameters. -/
theorem exists_goodT (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ K : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      ∃ T, GoodT (Qw G β) (bigLambda G y * m) K T := by
  sorry

/-- **[IM] Theorem `inbox`**: `∫_{𝓑₀} F_β = ∫ e^{−θᵀQ_wθ/2} dθ · exp(Σ_{r≤r₀} κ_r/r!) · e^θ` with `|θ| ≤ c m^{−p}`,
for every good `T` and every small enough `ε`. -/
theorem inbox (p : ℕ) (hp : 1 ≤ p) (a b σ B C K : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ),
      IMCore 2 a b σ B C G y β → ∀ T, GoodT (Qw G β) (bigLambda G y * m) K T →
        ∃ θ : ℂ, ‖θ‖ ≤ c * (m : ℝ) ^ (-(p : ℝ)) ∧
          ∫ t in B0 T (rho G y ε), FourierAux.Fbeta G y β t =
            ((∫ x, GaussAux.gw (Qw G β) x : ℝ) : ℂ) * Complex.exp (cumSum G y β (ell0 p σ) (ell0 p σ - 2)) *
              Complex.exp θ := by
  sorry

end MainAux

end RegularSampling.IM
