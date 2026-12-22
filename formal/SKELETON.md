# M1 skeleton: status and leaves

`RegularSampling/Main.lean` proves `exists_exact_poly_time_regular_sampler : MainStatement` with no `sorry` of its
own. The remaining gaps are the leaves below. Each is a Lean theorem whose statement is meant to be frozen once you
have reviewed it.

## Frozen so far (M1a and part of M1b)

| Group | File | Leaf | Role |
|---|---|---|---|
| A. Semantics | `Prob/Rand.lean` | (definitions only) | `Rand` programs with `coin` and state-carrying `iter`; `dist` (sub-probability of each result) and `cost` (expected fair coins) |
| A. Factory | `Prob/Factory.lean` | `bernoulli_dist`, `bernoulli_cost`, `geometric_dist`, `huber_dist`, `huber_cost` | exact rational coins; Huber's linear factory (exactness, polynomial cost) |
| Bridge | `Machine/Realize.lean` | (definition only) | `Realizes M x n P c K`: the machine's output probabilities equal `P.dist`, and its expected running time (step cost `c`) is ≤ `K·(P.cost + 1)` |
| B. SAR | `Sampler/SAR.lean` | `attempt_dist`, `sampler_uniform`, `sampler_cost` | generic exactness and cost of SAR over any exposure tree, given exact step and terminal laws |
| B. SAR-BF | `Sampler/Step.lean` | `sarbfStep_dist`, `sarbfStep_cost` | one step = proposal + base coins + factory + acceptance stage gives the target law; its cost |
| Tree | `Concrete/RegTree.lean` | `completions_partition` | the exposure tree for d-regular graphs (children's completions partition the parent's) |
| D. [IM] | `Analysis/BetaModel.lean`, `Analysis/IM.lean` | `count_formula`, `edge_probability` | [IM] Thms 1.2 and 1.4 on hosts K_m minus ≤ 2 edges, with existential constants; `F_p` is defined algebraically (Wick sums, moment–cumulant recursion) |
| Concrete | `Concrete/Leaf.lean` | `exists_full_algorithm` | SAR-FULL's node programs and bounds exist, satisfy the SAR hypotheses and a cost bound, and are realized by a polynomial-time machine |

## Still to write in M1b

`exists_full_algorithm` is still a single leaf. M1b replaces it with a proof from the following, still to be written:
1. **Switching samplers**: FB and FB′ as `Rand` programs on the configuration model; their exact per-graph probability
   (CPROB) and their success probabilities (FB-SUCC).
2. **BASE**: an exact counting sampler for small residual sequences.
3. **β-model lemmas**: MV, TAME-λ, SWAP and TILT, stated against `count` and the conditional-Bernoulli proposal.
4. **SAR-FULL**: the concrete node programs and bounds (classification, `U`, proposal, base coins), defined from the
   above. The inequalities (E1)–(E4) are proved from `count_formula`, `edge_probability`, TILT and FB-SUCC.
5. **Running time**: the Part IV rare-event bounds, giving the weighted-cost bound.
6. **Implementation**: a coin machine realizing SAR-FULL with a polynomial-time step (CSLib multi-tape machines).

## A simplification the statement allows

`MainStatement` only asserts that a machine exists, so the proof may pick constants classically. The analytic leaves
are therefore stated with existential constants (as in [IM]), not the explicit ones of `notes/im_explicit.md`. Those
remain a guide to the proofs.
