/-
  The three top-level leaves of SAR-FULL, from which `Main.lean` proves the main statement:
  * `exact_of_conds` (B4): the per-node conditions (E1)–(E4) give the SAR hypotheses (framework, milestone M2);
  * `exists_params` (D9 and E): for every size exponent `e` there are parameters for which (E1)–(E4) hold at every
    visitable node and the weighted cost is polynomial (analytic core M4, running time M3);
  * `exists_machine` (F4 with A2): for some size exponent `e`, every parameter choice is realized by a coin machine with
    a polynomial-time transition map (implementation M5).
  The quantifiers are ordered so that they combine: `exists_machine` fixes `e`, then `exists_params` picks the
  parameters for that `e` (the cost of BASE grows like `8^{m(e+1)}`, so the fallback split `C_*` depends on `e`).
-/
import RegularSampling.Full.Exact
import RegularSampling.Machine.Realize

namespace RegularSampling

open scoped ENNReal

namespace FullParams

/-- **Generic exactness of SAR-FULL (B4)**, from Lemmas SAR-BF, LEAF-COIN, HANDOFF, CPROB and BASE. -/
theorem exact_of_conds (Θ : FullParams) (n d : ℕ)
    (h : ∀ v, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → Θ.ExactConds n d v) :
    SARHyp (Θ.tree n d) (Θ.programs n d) (Θ.U n d) (RegNode.root n) :=
  Θ.exact_of_conds' n d h

/-- **Parameters (V.1) for which SAR-FULL is exact and runs in expected polynomial time**, in the range
`2d ≤ n − 1`. Exactness: [IM] Theorems 1.2 and 1.4 (`IM.count_formula`, `IM.edge_probability`) through TAME-λ,
SWAP and TILT, and FB-SUCC′ (`DegSeq.fb_succ`, `DegSeq.fbp_succ`). Running time: Part IV (HYP, RD, KFOLD-λ, JOINT-λ,
QUEUE, ORDER) and the summation of V.5, with the factory and sampler cost bounds. -/
theorem exists_params (e : ℕ) : ∃ Θ : FullParams,
    (∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty →
      ∀ v, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → Θ.ExactConds n d v) ∧
    ∃ r : Polynomial ℕ, ∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty →
      weightedCost e (Θ.tree n d) (Θ.programs n d) (Θ.U n d) (RegNode.root n) ≤
        ((r.eval n : ℕ) : ℝ≥0∞) * (regAdj n d).card := by
  sorry

/-- **Implementation**: one coin machine per parameter choice, with a polynomial-time transition map, realizing
SAR-FULL's output distribution with polynomial overhead over its declared cost (size exponent `e`). This needs
Turing-machine arithmetic, certified numerics for the coin biases (`β*`, `F_p`, counts, CPROB constants), and the
compilation of `Rand` programs (A2). -/
theorem exists_machine : ∃ e : ℕ, ∀ Θ : FullParams, ∃ (M : CoinMachine) (T S k : Polynomial ℕ),
    Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength M.step encBits encBits
      (fun ℓ => T.eval ℓ) (fun ℓ => S.eval ℓ) ∧
    ∀ n d, (regAdj n d).Nonempty →
      Realizes M (inputCode n d) n (Θ.sampler n d) (fun ℓ => T.eval (ℓ + 1) + 1) e ((k.eval n : ℕ) : ℝ≥0∞) := by
  sorry

end FullParams

end RegularSampling
