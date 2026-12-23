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
import RegularSampling.Sampler.PathCost

namespace RegularSampling

open scoped ENNReal

namespace FullParams

/-! ### Design constants (V.1 (1)–(2)) -/

/-- TAME-λ's constant `C₁ = log(K′/ε′) + log(1/ε′) + 2` at `(ε′, K′) = (ε/4, 4K)` (II.4). Formula nodes and their
children are `(2C₁ + 2)`-tame. -/
noncomputable def tameC1 (ε K : ℚ) : ℝ := Real.log (16 * K / ε) + Real.log (4 / ε) + 2

/-- **Design constraints (V.1 (1)–(2)).** Bands `0 < ε ≤ 1/8` and `K ≥ 2`. The Z2 thresholds are
`(η_Z, δ_Z) = (η_T/2, δ_T/2)`, where `(η_T, δ_T)` satisfy TAME-λ's conditions at `(ε′, K′) = (ε/4, 4K)`:
`δ_T ≤ ε′/8`, `η_T ≤ 1/4` and `ζ · 2¹⁰ e^{10C₁+10} < 1` with `ζ = 2η_T + 2δ_T + 3δ_T e^{2C₁}`. The hand-off scale is
`B > 0`. -/
structure Design (ε K ηZ δZ B : ℚ) : Prop where
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 8
  K_ge : 2 ≤ K
  ηZ_pos : 0 < ηZ
  δZ_pos : 0 < δZ
  ηT_le : 2 * ηZ ≤ 1 / 4
  δT_le : 2 * δZ ≤ ε / 32
  zeta : (((4 * ηZ + 4 * δZ : ℚ) : ℝ) + 6 * (δZ : ℝ) * Real.exp (2 * tameC1 ε K)) * 2 ^ 10 *
    Real.exp (10 * tameC1 ε K + 10) < 1
  B_pos : 0 < B

/-- `Θ` has the given design constants and fallback split `C_*`. -/
def HasDesign (Θ : FullParams) (ε K ηZ δZ B Cstar : ℚ) : Prop :=
  Θ.ε = ε ∧ Θ.K = K ∧ Θ.ηZ = ηZ ∧ Θ.δZ = δZ ∧ Θ.B = B ∧ Θ.Cstar = Cstar

/-- `Θ`'s literature constants and BASE cutoff are at least the given thresholds, `Γ ≥ 3`, and `2 c_p ≤ m₁³`. -/
def Above (Θ : FullParams) (cp Bstar Cenv : ℚ) (m₁ : ℕ) : Prop :=
  cp ≤ Θ.cp ∧ Bstar ≤ Θ.Bstar ∧ Cenv ≤ Θ.Cenv ∧ 3 ≤ Θ.Γ ∧ m₁ ≤ Θ.m₁ ∧ 2 * Θ.cp ≤ (Θ.m₁ : ℚ) ^ 3

/-! ### The three leaves -/

/-- **Exactness (V.3).** For design constants and a fallback split `C_* > 0`, there are thresholds for
`(c_p, B*, C_env, m₁)` above which (E1)–(E4) hold at every visitable node. The proof uses TAME-λ (formula nodes and
their children are tame), [IM] Theorem 1.2 through II.1 (E1), TILT (E2), FB-SUCC′(b) at hand-off children (E3) and
FB-SUCC′(a) with `C_D = 4K C_*` at FB-fallback children (E4). -/
theorem exact_of_design (ε K ηZ δZ B Cstar : ℚ) (hD : Design ε K ηZ δZ B) (hC : 0 < Cstar) :
    ∃ cp Bstar Cenv : ℚ, ∃ m₁ : ℕ, ∀ Θ : FullParams, Θ.HasDesign ε K ηZ δZ B Cstar → Θ.Above cp Bstar Cenv m₁ →
      ∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty →
        ∀ v, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → Θ.ExactConds n d v := by
  sorry

/-- **Visit bound (V.3 (ii)).** Above the thresholds, `U ≤ A · N` at every visitable node, with `A < ∞` depending
only on `Θ` (`A = Γ K_∞ / (1 − c_p m₁⁻³)` in the paper): `U = N` at BASE and FALLBACK nodes, `U = 1/c ≤ 3N` at
HAND-OFF nodes (FB-SUCC′(b)), and `U = Γ F_p K_m` with `F_p ≤ N / (1 − c_p m⁻³)` at formula nodes (II.1). -/
theorem visit_of_design (ε K ηZ δZ B Cstar : ℚ) (hD : Design ε K ηZ δZ B) (hC : 0 < Cstar) :
    ∃ cp Bstar Cenv : ℚ, ∃ m₁ : ℕ, ∀ Θ : FullParams, Θ.HasDesign ε K ηZ δZ B Cstar → Θ.Above cp Bstar Cenv m₁ →
      ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty →
        ∀ v, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v →
          Θ.U n d v ≤ A * ((v.completions d).card : ℝ≥0∞) := by
  sorry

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
              ((r.eval n : ℕ) : ℝ≥0∞) * (regAdj n d).card := by
  sorry

/-! ### A design choice -/

/-- **Design constants exist:** `ε = 1/8`, `K = 2`, `η_Z = δ_Z = 10⁻⁸⁰`, `B = 1`. Here `C₁ = log 256 + log 32 + 2`,
so `e^{C₁} = 8192 e²`. -/
theorem exists_design : ∃ ε K ηZ δZ B : ℚ, Design ε K ηZ δZ B := by
  refine ⟨1 / 8, 2, 1 / 10 ^ 80, 1 / 10 ^ 80, 1, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, by norm_num⟩⟩
  have hX : Real.exp (tameC1 (1 / 8) 2) = 8192 * Real.exp 1 ^ 2 := by
    have h1 : tameC1 (1 / 8) 2 = Real.log 256 + Real.log 32 + 2 := by unfold tameC1; norm_num
    rw [h1, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num), Real.exp_one_pow]
    norm_num
  have hE : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hE0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2 : Real.exp (2 * tameC1 (1 / 8) 2) = (8192 * Real.exp 1 ^ 2) ^ 2 := by
    rw [← hX, ← Real.exp_natCast_mul]; norm_num
  have h10 : Real.exp (10 * tameC1 (1 / 8) 2 + 10) = (8192 * Real.exp 1 ^ 2) ^ 10 * Real.exp 1 ^ 10 := by
    rw [Real.exp_add, ← hX, ← Real.exp_natCast_mul, Real.exp_one_pow]; norm_num
  rw [h2, h10]
  calc (((4 * (1 / 10 ^ 80) + 4 * (1 / 10 ^ 80) : ℚ) : ℝ) + 6 * ((1 / 10 ^ 80 : ℚ) : ℝ) *
        (8192 * Real.exp 1 ^ 2) ^ 2) * 2 ^ 10 * ((8192 * Real.exp 1 ^ 2) ^ 10 * Real.exp 1 ^ 10)
      ≤ (((4 * (1 / 10 ^ 80) + 4 * (1 / 10 ^ 80) : ℚ) : ℝ) + 6 * ((1 / 10 ^ 80 : ℚ) : ℝ) *
        (8192 * 3 ^ 2) ^ 2) * 2 ^ 10 * ((8192 * 3 ^ 2) ^ 10 * 3 ^ 10) := by gcongr
    _ < 1 := by norm_num

end FullParams

end RegularSampling
