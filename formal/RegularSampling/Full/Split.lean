/-
  The split of `exists_params` (full_proof.md V.1, V.3, V.5) into three leaves:
  * `exact_of_design` (V.3): the exactness conditions (E1)–(E4) at every visitable node;
  * `visit_of_design` (V.3 (ii), used in V.5): `U ≤ A · N` at every visitable node, with `A < ∞` independent of `n`;
  * `pathCost_of_design` (V.5 with Part IV): the sum over all d-regular graphs of the cost along each graph's path
    is at most `poly(n) · N`.
  `Sampler/PathCost.lean` turns the last two into the weighted-cost bound of `exists_params`.

  The constants are chosen in the order of V.1. The *design* constants `(ε, K, η_Z, δ_Z, B)` are fixed first (`Design`).
  The fallback split `C_*` depends on the size exponent `e` (BASE costs `8^{m(e+1)}`). The literature constants
  (`c_p`, `B*`, `C_env`, `Γ`) and `m₁` come last. Every leaf asks only for *lower* thresholds on the later
  constants: by V.5′, raising them only weakens (E1)–(E4), and it changes the running time by a constant factor.
  The one coupling is `2 c_p ≤ m₁³`, which keeps the factors `1 − c_p (k − 1)⁻³` of `K_m` at least `1/2`.
-/
import RegularSampling.Full.Exact
import RegularSampling.Full.Design
import RegularSampling.Full.ExactDesign
import RegularSampling.Sampler.PathCost
import RegularSampling.Full.PathSum

namespace RegularSampling

open scoped ENNReal

namespace FullParams

/-! The design constants (`tameC1`, `Design`, `HasDesign`, `Above`, `exists_design`) are in `Full/Design.lean`.

### The three leaves -/

/-- **Exactness (V.3).** For design constants and a fallback split `C_* > 0`, there are thresholds for
`(c_p, B*, C_env, m₁)` above which (E1)–(E4) hold at every visitable node. The proof uses TAME-λ (formula nodes and
their children are tame), [IM] Theorem 1.2 through II.1 (E1), TILT (E2), FB-SUCC′(b) at hand-off children (E3) and
FB-SUCC′(a) with `C_D = 4K C_*` at FB-fallback children (E4). -/
theorem exact_of_design (ε K ηZ δZ B Cstar : ℚ) (hD : Design ε K ηZ δZ B) (hC : 0 < Cstar) :
    ∃ cp Bstar Cenv : ℚ, ∃ m₁ : ℕ, ∀ Θ : FullParams, Θ.HasDesign ε K ηZ δZ B Cstar → Θ.Above cp Bstar Cenv m₁ →
      ∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty →
        ∀ v, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → Θ.ExactConds n d v := by
  exact ExactDesign.exact_of_design_main ε K ηZ δZ B Cstar hD hC

/-- **Visit bound (V.3 (ii)).** Above the thresholds, `U ≤ A · N` at every visitable node, with `A < ∞` depending
only on `Θ` (`A = Γ K_∞ / (1 − c_p m₁⁻³)` in the paper): `U = N` at BASE and FALLBACK nodes, `U = 1/c ≤ 3N` at
HAND-OFF nodes (FB-SUCC′(b)), and `U = Γ F_p K_m` with `F_p ≤ N / (1 − c_p m⁻³)` at formula nodes (II.1). -/
theorem visit_of_design (ε K ηZ δZ B Cstar : ℚ) (hD : Design ε K ηZ δZ B) (hC : 0 < Cstar) :
    ∃ cp Bstar Cenv : ℚ, ∃ m₁ : ℕ, ∀ Θ : FullParams, Θ.HasDesign ε K ηZ δZ B Cstar → Θ.Above cp Bstar Cenv m₁ →
      ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty →
        ∀ v, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v →
          Θ.U n d v ≤ A * ((v.completions d).card : ℝ≥0∞) := by
  exact ExactDesign.visit_of_design_main ε K ηZ δZ B Cstar hD hC

/-- **Path costs (V.5).** For size exponent `e` and design constants there is `C_*⁰ > 0` such that for every
`C_* ≥ C_*⁰` and every choice of the literature constants, there is a BASE cutoff above which, if the exactness
conditions hold, the cost along the path of a uniform d-regular graph is polynomial on average. The proof sums over
the stages `m` and the node types: formula nodes without a possible fallback child cost `poly(m)`; the others are
near-severe or near-Z2 (or fallback nodes), which Part IV makes rare enough to pay for `8^{m(e+1)}` (BASE regime,
`D ≥ C_* √m`) or `e^{O(D)}` (FB regime); HAND-OFF and BASE are reached at most once per path. -/
theorem pathCost_of_design (e : ℕ) (ε K ηZ δZ B : ℚ) (hD : Design ε K ηZ δZ B) :
    ∃ Cstar₀ : ℚ, 0 < Cstar₀ ∧ ∀ Cstar, Cstar₀ ≤ Cstar → ∀ cp Bstar Cenv Γ : ℚ, 0 < cp → 2 ≤ Bstar → 0 ≤ Cenv →
      3 ≤ Γ → ∃ m₁₀ : ℕ, ∀ m₁ : ℕ, m₁₀ ≤ m₁ → 2 * cp ≤ (m₁ : ℚ) ^ 3 →
        ∀ Θ : FullParams, Θ = ⟨ε, K, ηZ, δZ, B, m₁, cp, Γ, Bstar, Cenv, Cstar⟩ →
          (∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty →
            ∀ v, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → Θ.ExactConds n d v) →
          ∃ r : Polynomial ℕ, ∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty →
            ∑ G ∈ regAdj n d, pathCost e (Θ.tree n d) (Θ.programs n d) G (RegNode.root n) ≤
              ((r.eval n : ℕ) : ℝ≥0∞) * (regAdj n d).card :=
  PathSumMain.pathCost_main e ε K ηZ δZ B hD

end FullParams

end RegularSampling
