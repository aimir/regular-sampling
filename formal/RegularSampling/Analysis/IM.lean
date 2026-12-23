/-
  The analytic core: [IM] Theorems 1.2 and 1.4 (arXiv:2508.18731), specialised to the hosts SAR-FULL uses (the
  complete graph minus at most two edges), with existential constants. The main statement only asserts that a
  machine exists, so the proof may choose constants classically; notes/im_explicit.md makes them explicit.
-/
import RegularSampling.Analysis.IMDefs
import RegularSampling.Analysis.IMProof.Main

namespace RegularSampling.IM

variable {m : ℕ}

/-! ### [IM] Theorems 1.2 and 1.4

Both are proved in `IMProof/Main.lean` (layer L10) from four leaves: `Qw_posDef`, `integral_F_asymp`
(layers L4–L9), `core_remove` and `cum_diff`. -/

/-- **[IM] Theorem 1.2 (count formula).** For fixed `p`, `a`, `b`, `σ`, `B`, `C`, there are `m₀` and `c` such that
for `m ≥ m₀`, `N(G, y) = F_p(G, y, β) · e^θ` with `|θ| ≤ c m^{−p}`. -/
theorem count_formula (p : ℕ) (hp : 1 ≤ p) (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B)
    (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMHyp 2 a b σ B C G y β →
      ∃ θ : ℂ, ‖θ‖ ≤ c * (m : ℝ) ^ (-(p : ℝ)) ∧
        (count G y : ℂ) = formulaF G y β (ell0 p σ) (ell0 p σ - 2) * Complex.exp θ := by
  obtain ⟨m₀, c, h⟩ := MainAux.count_formula_main p hp a b σ B C hσ0 hσ1 hB hC
  exact ⟨m₀, c, fun m hm G y β hyp => h m hm G y β (MainAux.IMHyp.core hyp)⟩

/-- **[IM] Theorem 1.4 (edge probability).** For fixed `a`, `b`, `σ`, `B`, `C`, there are `m₀` and `c` such that for `m ≥ m₀`
and every edge `uw` of a host with at most one missing edge, the probability that a uniform `y`-factor of `G`
contains `uw` is `λ_uw (1 + θ)` with `|θ| ≤ c / (Λ m)`. The probability is written as the ratio
`N(G − uw, y − e_u − e_w) / N(G, y)`. -/
theorem edge_probability (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMHyp 1 a b σ B C G y β →
      ∀ u w : Fin m, G.adj u w = true →
        |(count (G.remove u w) (fun j => if j = u ∨ j = w then y j - 1 else y j) : ℝ) / count G y - lam β u w| ≤
          c * lam β u w / (bigLambda G y * m) :=
  MainAux.edge_probability_main a b σ B C hσ0 hσ1 hB hC

end RegularSampling.IM
