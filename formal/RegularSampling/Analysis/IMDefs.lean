/-
  Definitions shared by the statements of [IM] Theorems 1.2 and 1.4 (arXiv:2508.18731) and by their proofs:
  the truncation order `ℓ₀`, the hypothesis bundle `IMHyp`, and edge removal `G − uw`.
-/
import RegularSampling.Analysis.BetaModel

namespace RegularSampling.IM

variable {m : ℕ}

/-- [IM]'s truncation orders: `ℓ₀ = 2⌈(1 + p)/σ⌉` and `r₀ = ℓ₀ − 2`. -/
noncomputable def ell0 (p : ℕ) (σ : ℝ) : ℕ := 2 * ⌈((1 + p : ℕ) : ℝ) / σ⌉₊

/-- The hypotheses under which SAR-FULL applies [IM]: `y` is a positive sequence with even sum and `y_j ≤ g_j`
([IM] Assumptions 1.1, preamble and (a)), host = complete graph minus at most `e` edges, `β` has spread at most `C`,
`β` nearly solves the degree equations (`‖δ‖_∞ ≤ a`, `‖δ‖₁ ≤ b`), density at most `3/5`, and `Λ ≥ B m^{σ−1}`. -/
structure IMHyp (e : ℕ) (a b σ B C : ℝ) (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) : Prop where
  pos : ∀ j, 0 < y j
  even : Even (∑ j, y j)
  le_host : ∀ j, y j ≤ hostDeg G j
  host : G.IsNearComplete e
  spread : ∀ j k, |β j - β k| ≤ C
  delta_inf : ∀ j, |delta G y β j| ≤ a
  delta_one : ∑ j, |delta G y β j| ≤ b
  dens : density G y ≤ 3 / 5
  lam : B * (m : ℝ) ^ (σ - 1) ≤ bigLambda G y

/-- `G` with the edge `uw` removed. -/
def Host.remove (G : Host m) (u w : Fin m) : Host m where
  adj j k := G.adj j k && !((j = u ∧ k = w) ∨ (j = w ∧ k = u))
  symm j k := by rw [G.symm j k]; by_cases h1 : j = u <;> by_cases h2 : k = w <;> by_cases h3 : j = w <;>
    by_cases h4 : k = u <;> simp_all
  loopless j := by simp [G.loopless j]

end RegularSampling.IM
