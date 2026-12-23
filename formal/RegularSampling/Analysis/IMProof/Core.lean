/-
  [IM] proof, shared definitions: the hypothesis bundle `IMCore` ([IM] Assumptions 1.1 for hosts `K_m` minus at most
  `e` edges), the cumulant sum of `formulaF`, the scale `ρ = Λ^{−1/2} m^{−1/2+ε}`, the matrices `T` of [IM] Lemma
  `quadform` (c) (`GoodT`), and the parallelepiped `𝓑₀ = T U_m(ρ)`.
-/
import RegularSampling.Analysis.IMDefs

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix

variable {m : ℕ}

/-- [IM] Assumptions 1.1 for hosts `K_m` minus at most `e` edges: `IMHyp` without the density cap. -/
structure IMCore (e : ℕ) (a b σ B C : ℝ) (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) : Prop where
  pos : ∀ j, 0 < y j
  even : Even (∑ j, y j)
  le_host : ∀ j, y j ≤ hostDeg G j
  host : G.IsNearComplete e
  spread : ∀ j k, |β j - β k| ≤ C
  delta_inf : ∀ j, |delta G y β j| ≤ a
  delta_one : ∑ j, |delta G y β j| ≤ b
  lam : B * (m : ℝ) ^ (σ - 1) ≤ bigLambda G y

theorem IMHyp.core {e : ℕ} {a b σ B C : ℝ} {G : Host m} {y : Fin m → ℕ} {β : Fin m → ℝ}
    (h : IMHyp e a b σ B C G y β) : IMCore e a b σ B C G y β :=
  ⟨h.pos, h.even, h.le_host, h.host, h.spread, h.delta_inf, h.delta_one, h.lam⟩

/-- The cumulants `κ_r` of `R_{ℓ₀}(Y)`, `Y ~ N(0, Q_w⁻¹)`, as in `formulaF`. -/
noncomputable def kappa (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (ℓ₀ : ℕ) : ℕ → ℂ :=
  cumulant (fun s => gaussExp (Qw G β)⁻¹ (polyR G y β ℓ₀ ^ s))

/-- The cumulant sum `Σ_{r=1}^{r₀} κ_r / r!`. -/
noncomputable def cumSum (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (ℓ₀ r₀ : ℕ) : ℂ :=
  ∑ r ∈ Icc 1 r₀, kappa G y β ℓ₀ r / r.factorial

theorem formulaF_eq (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (ℓ₀ r₀ : ℕ) :
    formulaF G y β ℓ₀ r₀ = (2 * bigM G y β * (2 * Real.pi) ^ (-(m : ℝ) / 2) * (Qw G β).det ^ (-(1 : ℝ) / 2) : ℝ) *
      Complex.exp (cumSum G y β ℓ₀ r₀) := rfl

theorem exists_rpow_ge {σ : ℝ} (hσ : 0 < σ) (K : ℝ) : ∃ m₀ : ℕ, ∀ m ≥ m₀, K ≤ (m : ℝ) ^ σ := by
  have h := (tendsto_rpow_atTop hσ).comp tendsto_natCast_atTop_atTop
  exact Filter.eventually_atTop.mp (h.eventually (Filter.eventually_ge_atTop K))

/-- `ρ = Λ^{−1/2} m^{−1/2+ε}` ([IM] (rhodef)). -/
noncomputable def rho (G : Host m) (y : Fin m → ℕ) (ε : ℝ) : ℝ :=
  bigLambda G y ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (-(1 : ℝ) / 2 + ε)

/-- [IM] Lemma `quadform` (c) for `Ã = Q/s` (with `s = Λm`, so `Ã` is [IM]'s `A`) and `D = diag(Ã)`:
`Tᵀ Ã T = I`, `‖T‖_∞, ‖T‖₁, ‖T⁻¹‖_∞ ≤ K` (row and column sums), and `T`, `T⁻¹` are within `K/m` of `D^{−1/2}`, `D^{1/2}` entrywise. -/
structure GoodT (Q : Matrix (Fin m) (Fin m) ℝ) (s K : ℝ) (T : Matrix (Fin m) (Fin m) ℝ) : Prop where
  diag : T.transpose * (s⁻¹ • Q) * T = 1
  row : ∀ j, ∑ k, |T j k| ≤ K
  col : ∀ k, ∑ j, |T j k| ≤ K
  rowInv : ∀ j, ∑ k, |T⁻¹ j k| ≤ K
  near : ∀ j k, |T j k - (if j = k then (Q j j / s) ^ (-(1 : ℝ) / 2) else 0)| ≤ K / m
  nearInv : ∀ j k, |T⁻¹ j k - (if j = k then (Q j j / s) ^ ((1 : ℝ) / 2) else 0)| ≤ K / m

/-- The parallelepiped `𝓑₀ = T U_m(ρ) = {θ : ‖T⁻¹θ‖_∞ ≤ ρ}`. -/
def B0 (T : Matrix (Fin m) (Fin m) ℝ) (ρ : ℝ) : Set (Fin m → ℝ) := {θ | ∀ j, |(T⁻¹ *ᵥ θ) j| ≤ ρ}

end MainAux

end RegularSampling.IM
