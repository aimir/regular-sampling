# What we propose to formalise

Draft for review. The Lean version is `formal/RegularSampling/Statement.lean`. It typechecks against Mathlib v4.37.1:
`cd formal && lake build` (after `lake exe cache get`). The only `sorry` is the proof. Sanity checks of the
definitions are in `formal/RegularSampling/Sanity.lean`:
- `IsRegAdj` counts 1, 3, 3, 1, 0 labelled d-regular graphs on 4 vertices for d = 0, …, 4;
- a machine that halts at once has `expectedSteps` = 0;
- that machine outputs its fixed output with `outputProb` = 1.

## Informal statement

There is a single randomized algorithm M with the following properties.
- **Input:** n and d, written in unary.
- **Randomness:** only fair coin flips.
- **Guarantee:** for **all** n and d:
  - **Equal probabilities.** Any two labelled d-regular simple graphs on {0, …, n − 1} are output with the same
    probability.
  - **Total probability.** If a d-regular graph on n vertices exists, M outputs one with probability 1.
  - **Efficiency.** The expected running time on a multi-stack Turing machine is polynomial in the input length n + d.
    For d < n this is polynomial in n.

There are no hypotheses on n and d. When no d-regular graph exists (d ≥ n, or nd odd), the first two clauses hold
trivially. Together they are equivalent to exact uniformity whenever graphs exist (`Sanity.uniform_of_main`, proved).
The total-probability clause is needed: without it, a machine that never outputs a regular graph would satisfy "equal
probabilities" with every probability 0.

## How the Lean statement encodes this (points to check)

1. **Labelled graphs.** A graph is an n×n Boolean adjacency matrix that is symmetric, has a zero diagonal and has row
   sums d (`IsRegAdj`). These are exactly the labelled d-regular simple graphs on `Fin n`. Uniformity is over labelled
   graphs, not isomorphism classes.
2. **Range.** All n and d. There are no hypotheses; the degenerate cases are covered trivially.
3. **Exactness is exact.** The probabilities of any two regular graphs are equal, as an equality of extended reals,
   and they sum to exactly 1 when graphs exist. No approximation is involved. Halting with probability 1 and
   outputting only regular graphs follow.
4. **Randomness model.** The algorithm is a deterministic state machine. Each step receives one fresh fair coin and may
   ignore it (`CoinMachine`). Probabilities are defined by counting coin strings,
   P(event decided by step t) = #{good r ∈ {0,1}^t}/2^t, so no measure theory is needed. The algorithm may use
   unboundedly many coins. This is necessary, because the exact probability 1/R(n, d) is not a dyadic rational in
   general.
5. **Time model.**
   - `init` and `step` must each be computable in polynomial time by a single multi-stack Turing machine, using
     Mathlib's `Turing.TM2ComputableInPolyTime` (multi-stack Turing machines, bit strings encoded as themselves).
   - The state stays below q(n + d) bits, and the expected number of steps is at most r(n + d).
   - Together these give expected Turing-machine time at most r(n + d)·p(q(n + d) + 1), which is polynomial.
   - The input is unary, so the bounds are polynomial in the input length n + d. For d < n that is polynomial in n,
     as in the original goal.
6. **Uniformity of the algorithm.** There is one machine for all n and d. Neither the machine nor the polynomials may
   depend on n or d.
7. **Output convention.** On halting, bits 1, …, n² of the state hold the adjacency matrix in row-major order. Bit 0 is
   the halting flag.
8. **Expected, not worst-case.** The bound is on expected running time. Worst-case time is unbounded, as for any exact
   sampler with these probabilities.

**What the statement deliberately does not say.**
- It does not require the constants to be explicit. Lean proofs are constructive in practice, so the proof will
  exhibit them anyway.
- It says nothing about practicality.

## Notes on the proof (not part of the statement)

The proof follows notes/full_proof.md (Theorem FULL) with the constants of notes/im_explicit.md. The formalisation will
be very large. The analytic input alone, the explicit versions of [IM] Theorems 1.2 and 1.4, involves:
- Fourier integrals over [−π, π]^n;
- Gaussian cumulant expansions;
- Isaev's complex-martingale theorem and the matrix lemmas of Isaev–McKay 2018.

A staged plan:
- (i) prove the main theorem from explicitly stated analytic hypotheses (the explicit [IM] theorems, Huber's factory
  and Lu–Székely), each a precise Lean proposition;
- (ii) discharge those hypotheses one by one.

The next step depends on whether this statement is right.
