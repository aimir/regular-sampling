# Plan for proving `exists_exact_poly_time_regular_sampler`

The target is the complete proof, with no axioms beyond Lean's standard three (`propext`, `Classical.choice`,
`Quot.sound`). The mathematics follows `notes/full_proof.md` (Theorem FULL) with the explicit constants of
`notes/im_explicit.md`.

## Principles

1. **Skeleton first.**
   - Write every major intermediate result as a Lean statement with `sorry`, and prove the top-level theorem from
     them early.
   - That shows structural problems (a mismatched interface, a missing hypothesis) before any leaf is proved.
   - Each leaf statement is reviewed once and then frozen.
2. **Prove only what the algorithm needs.** The paper proofs are more general than we use. We need:
   - [IM] only on hosts K_m minus at most 2 edges;
   - switchings only in the regimes where SAR-FULL calls them.
3. **Only rational probabilities.** Every coin the algorithm flips has rational bias. The upper bounds U are rounded to
   rationals, and the slack m^{−2} in (E1) absorbs the rounding.
   - The factor (2π)^{−m/2} in F_p is absorbed by rescaling U per level, which is allowed because superadditivity is
     checked level by level. So π never has to be computed.
   - The remaining reals (e^{β}, |Q_w|^{−1/2}, exp of the cumulant sum) are replaced by certified rational bounds.
4. **Upstream what is general**, as libraries that could go to CSLib or Mathlib rather than one-off scaffolding:
   - Turing-machine arithmetic and certified numerics;
   - Bernoulli factories;
   - Gaussian cumulants.
5. **Pin versions** (Lean, Mathlib, CSLib) and update deliberately.

## Architecture (Lean module groups and their dependencies)

**A. Randomized-program semantics** (`Prob/`)
- A1: a free monad `Rand` with a fair-coin primitive. Its denotation is an ℝ≥0∞-valued subdistribution, together with
  an expected-cost functional.
- A2: compilation of `Rand` programs, with an explicit state encoding, to `CoinMachine`s. The theorem says that the
  counting semantics of the statement (`outputProb`, `expectedCost`) equals the denotation, with costs preserved up
  to a polynomial factor.
- A3: exact Bernoulli(a/b) and Geometric(a/b) from fair coins, each with O(1) expected rounds.
- A4: Huber's linear Bernoulli factory (arXiv:1308.1562): exactness by Huber's martingale, and a polynomial cost
  bound in `C/ε` and the bit sizes (proved; Huber's sharp `9.5 C/ε` is not needed).

**B. Exact-sampling framework** (`Sampler/`). These lemmas are generic over U, B̃ and Γ.
- B1: SAR. On the vertex-exposure tree, superadditive U gives every leaf probability 1/U(root).
- B2: a SAR-BF step. Proposal, factory and acceptance stage give child c probability U(c)/U(v).
- B3: LEAF-COIN, HAND-OFF, CPROB (the exact per-graph probability of the switching samplers FB and FB′), and BASE
  (exact counting by dynamic programming).
- B4: **generic exactness theorem.** If (E1)–(E4) hold at every node, SAR-FULL is exactly uniform.

**C. Combinatorics and the β-model** (`Combinatorics/`)
- C1: configuration model, pairings, and the switching counts FB-F, FB-B and FB-L.
- C2: Lu–Székely Theorems 1 and 3 (local lemma with negative dependence for matchings), or a simpler substitute
  sufficient for FB-INIT.
- C3: hypergeometric tails via Hoeffding's domination, and Chernoff bounds.
- C4: β-model lemmas: QINV, MV (mean-value continuation), TAME-λ, and SWAP (i) (an exact identity).

**D. Analytic core: explicit [IM] Theorems 1.2 and 1.4 on hosts K_m − ≤ 2 edges** (`Analysis/`)
- D1: Fourier representation N = (2π)^{−n}M∫F (the Cauchy formula on the torus).
- D2: the elementary bounds E1–E4 and the matrix bounds of [mother, Lem. 4.9] (T with TᵀAT = I).
- D3: Gaussian integrals, Wick/Isserlis, cumulants as connected pairings, and Lemmas EC and ECD.
- D4: truncated Gaussian moments [mother, Lem. 4.1].
- D5: **Isaev's complex-martingale theorem** (arXiv:2508.16952) and the derivative bound of Isaev–McKay–Zhang.
- D6: Theorem GB and Lemma J0.
- D7: the three cuts (CUT1, CUT2′, CUT3) and Lemma GP.
- D8: shifted boxes (LT, RD, FC, CD′, IB) and the Appendix B tiling with its explicit conditions.
- D9: Theorems EIM and EEP. Then SWAP (ii), TILT and the constants c₁, c₂ and K₃.

**E. Running time** (`RunningTime/`)
- E1: FB-SUCC′, and Γ = 3 at the hand-off.
- E2: Part IV (HYP, RD domination, KFOLD-λ, JOINT-λ, QUEUE, ORDER) and the expected-cost summation of V.5.

**F. Implementation** (`Impl/`)
- F1: arithmetic on CSLib multi-tape machines: binary add, subtract, multiply, divmod and compare, plus lists and
  arrays.
- F2: an intermediate language with a verified polynomial-overhead simulation on multi-tape machines. This could
  reuse CSLib's word-RAM model, or be a small custom language.
- F3: certified rational numerics: e^x, log, determinants, Newton's method for β*, and the cumulant sums. Each must run
  in polynomial time and come with proven error bounds.
- F4: SAR-FULL written as a program, with proofs of polynomial step time and the bound on state size.

**G. Assembly.** A2 + B4 (fed by C, D and E) + E + F give the main theorem.

## Milestones

| | Milestone | Contents | Exit criterion |
|---|---|---|---|
| M1 | Skeleton | statements of A2, B4, EIM, EEP, FB-SUCC′, Part IV and F4, all with `sorry`; the top-level theorem proved from them | you review and freeze the interfaces |
| M2 | Semantics + exactness framework | A and B fully proved | first sorry-free subtree |
| M3 | Combinatorics + running time | C and E | sorry-free |
| M4 | Analytic core | D, in the order D1 → D2 → D3 → D4 → D6 → D7 → D8 → D9, with D5 started early in parallel | sorry-free |
| M5 | Implementation | F, in parallel with M4 | sorry-free |
| M6 | Final | assembly, `#print axioms`, cleanup | only the standard axioms |

## Risks

- **R1: formalising [IM] exposes another gap.** The two review passes found two small ones, both closed with margins.
  The explicit constants leave room to fix local problems, and the statement only asserts that polynomials exist.
- **R2: D5 is a separate paper on complex-valued martingales,** with no Mathlib support. It is the hardest single piece
  and the main schedule risk, so start it early.
- **R3: implementation cost.** Certified numerics on Turing machines are heavy engineering. Keep the numerics minimal
  (rational interval arithmetic) and build F on a reusable intermediate language, not hand-made machines.
- **R4: scale.** This is a very large formalisation, likely tens of thousands of lines. Progress is tracked per module
  group, and leaf statements are frozen at M1 so the work can be parallelised.

## Next step

M2 is done. In M3, the exposure-tree leaves, every CPROB hypothesis of FB and FB′ (switching moves, slot counts,
FB-B, FB-L, and the `Π y_j!` count of simple pairings) and FB-SUCC′ (`fb_succ`, `fbp_succ`, through the Lu–Székely
local lemma for canonical matching events, [LS], [arXiv:0905.3983](https://arxiv.org/abs/0905.3983), Theorems 1 and 3)
are proved.

M3.4 has started with statements: `exists_params` is proved from three Part V leaves (`Full/Split.lean`: V.3
exactness, the visit bound `U ≤ A·N`, V.5 path costs), and the Part II and Part IV lemmas they rest on are stated
(`Analysis/Tame.lean`, `Full/Tilt.lean`, `Full/Rare.lean`). These statements are awaiting review. After that: prove
the leaves that need no [IM] (QINV, SWAP (i), `pb_mode`, HYP, QUEUE), then V.5 from Part IV, V.3 from Part II.
