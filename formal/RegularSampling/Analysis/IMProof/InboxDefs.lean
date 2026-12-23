/-
  Definitions for [IM] Theorem `inbox` (§3 and §5.1): `r₁`, `ℓ₁`, the closed-form remainder `R(θ)` (`Rfull`), the cube
  `U_m(ρ)`, the truncated Gaussian expectation `Ehat`, its cumulants `cumHat`, and the combinator `BoxEv`.
-/
import RegularSampling.Analysis.IMProof.Box
import RegularSampling.Analysis.IMProof.Elementary
import RegularSampling.Analysis.IMProof.CumBounds

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MeasureTheory

variable {m : ℕ}

/-- `r₁ = ⌊4(p + 1)/σ⌋` ([IM] (sweak)): the number of cumulants kept by the daughter theorem. -/
noncomputable def r1 (p : ℕ) (σ : ℝ) : ℕ := ⌊4 * ((p : ℝ) + 1) / σ⌋₊

/-- `ℓ₁ = ⌊11(p + 1)/σ²⌋` ([IM] Lemma `truncatedsum`). -/
noncomputable def ell1 (p : ℕ) (σ : ℝ) : ℕ := ⌊11 * ((p : ℝ) + 1) / σ ^ 2⌋₊

/-- The part of order `≥ 3` of `f_λ(z) = log(1 + λ(e^{iz} − 1))`: `f_λ(z) − iλz + λ(1 − λ)z²/2`, which is
`Σ_{ℓ≥3} c_ℓ(λ) z^ℓ` for `|z| < 1`. -/
noncomputable def f3 (lamv : ℝ) (z : ℂ) : ℂ :=
  ElemAux.fl lamv z - Complex.I * lamv * z + lamv * (1 - lamv) * z ^ 2 / 2

/-- [IM]'s `R(θ) = i Σ_j δ_j θ_j + Σ_{jk∈G} Σ_{ℓ≥3} c_ℓ(λ_jk)(θ_j + θ_k)^ℓ`, with the series summed. On `𝓑₀`,
`F_β(θ) = exp(−θᵀQ_wθ/2 + R(θ))`. -/
noncomputable def Rfull (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (θ : Fin m → ℝ) : ℂ :=
  Complex.I * ∑ j, (delta G y β j : ℂ) * θ j +
    ∑ p ∈ FourierAux.edges G, f3 (lam β p.1 p.2) (θ p.1 + θ p.2)

/-- The cube `U_m(ρ) = [−ρ, ρ]^m`. -/
def cube (m : ℕ) (ρ : ℝ) : Set (Fin m → ℝ) := Set.univ.pi fun _ => Set.Icc (-ρ) ρ

/-- `e^{−τ|x|²/2}`. -/
noncomputable def gwt (τ : ℝ) (x : Fin m → ℝ) : ℝ := Real.exp (-(τ * ∑ j, x j ^ 2) / 2)

/-- `E h(X̂)`, where `X̂` has density `∝ e^{−τ|x|²/2}` on `U_m(ρ)` ([IM]'s truncated Gaussian, with `τ = Λm`). -/
noncomputable def Ehat (τ ρ : ℝ) (h : (Fin m → ℝ) → ℂ) : ℂ :=
  (∫ x in cube m ρ, h x * (gwt τ x : ℂ)) / ((∫ x in cube m ρ, gwt τ x : ℝ) : ℂ)

/-- The cumulants `κ_r(g(X̂))`, from the moments `E g(X̂)^s` by the moment–cumulant recursion. -/
noncomputable def cumHat (τ ρ : ℝ) (g : (Fin m → ℝ) → ℂ) : ℕ → ℂ :=
  cumulant fun s => Ehat τ ρ fun x => g x ^ s

/-- Uniform eventual statements about `𝓑₀`: for every `K` there is `ε₀ > 0` such that for every `ε ∈ (0, ε₀]` there
are `m₀` and `c` with `P G y β T ε (c m^{−p})` for all `m ≥ m₀`, all `IMCore 2` data and every good `T`. -/
def BoxEv (p : ℕ) (a b σ B C : ℝ)
    (P : ∀ {m : ℕ}, Host m → (Fin m → ℕ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ K : ℝ, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ)
    (β : Fin m → ℝ), IMCore 2 a b σ B C G y β → ∀ T, GoodT (Qw G β) (bigLambda G y * m) K T →
      P G y β T ε (c * (m : ℝ) ^ (-(p : ℝ)))

end MainAux

end RegularSampling.IM
