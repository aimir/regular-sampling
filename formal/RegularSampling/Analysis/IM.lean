/-
  The analytic core: [IM] Theorems 1.2 and 1.4 (arXiv:2508.18731), specialised to the hosts SAR-FULL uses (the
  complete graph minus at most two edges), with existential constants. The main statement only asserts that a
  machine exists, so the proof may choose constants classically; notes/im_explicit.md makes them explicit.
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

/-! ### Skeleton leaves (the analytic core, milestone M4) -/

/-- **[IM] Theorem 1.2 (count formula).** For fixed `p`, `a`, `b`, `σ`, `B`, `C`, there are `m₀` and `c` such that
for `m ≥ m₀`, `N(G, y) = F_p(G, y, β) · e^θ` with `|θ| ≤ c m^{−p}`. -/
theorem count_formula (p : ℕ) (hp : 1 ≤ p) (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B)
    (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMHyp 2 a b σ B C G y β →
      ∃ θ : ℂ, ‖θ‖ ≤ c * (m : ℝ) ^ (-(p : ℝ)) ∧
        (count G y : ℂ) = formulaF G y β (ell0 p σ) (ell0 p σ - 2) * Complex.exp θ := by
  sorry

/-- `G` with the edge `uw` removed. -/
def Host.remove (G : Host m) (u w : Fin m) : Host m where
  adj j k := G.adj j k && !((j = u ∧ k = w) ∨ (j = w ∧ k = u))
  symm j k := by rw [G.symm j k]; by_cases h1 : j = u <;> by_cases h2 : k = w <;> by_cases h3 : j = w <;>
    by_cases h4 : k = u <;> simp_all
  loopless j := by simp [G.loopless j]

/-- **[IM] Theorem 1.4 (edge probability).** For fixed `a`, `b`, `σ`, `B`, `C`, there are `m₀` and `c` such that for `m ≥ m₀`
and every edge `uw` of a host with at most one missing edge, the probability that a uniform `y`-factor of `G`
contains `uw` is `λ_uw (1 + θ)` with `|θ| ≤ c / (Λ m)`. The probability is written as the ratio
`N(G − uw, y − e_u − e_w) / N(G, y)`. -/
theorem edge_probability (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMHyp 1 a b σ B C G y β →
      ∀ u w : Fin m, G.adj u w = true →
        |(count (G.remove u w) (fun j => if j = u ∨ j = w then y j - 1 else y j) : ℝ) / count G y - lam β u w| ≤
          c * lam β u w / (bigLambda G y * m) := by
  sorry

end RegularSampling.IM
