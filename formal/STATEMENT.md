# What we propose to formalise

Draft for review. The Lean version is `formal/RegularSampling/Statement.lean`. It typechecks against CSLib (commit
b4c4db6e, pinned in `lakefile.toml`) and Mathlib v4.38.0-rc2: `cd formal && lake build`, after `lake exe cache get`.
The statement is proved in `formal/RegularSampling/Main.lean` (`exists_exact_poly_time_regular_sampler`) with no
`sorry`; `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound`. Sanity checks of the definitions
are in `formal/RegularSampling/Sanity.lean`:
- `IsRegAdj` counts 1, 3, 3, 1, 0 labelled d-regular graphs on 4 vertices for d = 0, …, 4;
- a machine that halts after one step, from a state of length 1, has `expectedCost` = c(1) for every step cost c;
- that machine outputs its fixed output with `outputProb` = 1.

## Informal statement

There is a single randomized algorithm M with the following properties.
- **Input:** n and d, written in unary.
- **Randomness:** only fair coin flips.
- **Guarantee:** for all n ≥ 1 and d **such that a d-regular graph on n vertices exists**:
  - **Equal probabilities.** Any two labelled d-regular simple graphs on {0, …, n − 1} are output with the same
    probability.
  - **Total probability.** M outputs a d-regular graph with probability 1.
  - **Efficiency.** The expected running time on a multi-stack Turing machine is polynomial in n.

The hypotheses are n ≥ 1 and that a d-regular graph exists (equivalently d ≤ n − 1 and nd even). The two probability
clauses are equivalent to exact uniformity (`Sanity.uniform_of_main`, proved). The total-probability clause is needed:
without it, a machine that never outputs a regular graph would satisfy "equal probabilities" with every probability 0.

## How the Lean statement encodes this (points to check)

1. **Labelled graphs.** A graph is an n×n Boolean adjacency matrix that is symmetric, has a zero diagonal and has row
   sums d (`IsRegAdj`). These are exactly the labelled d-regular simple graphs on `Fin n`. Uniformity is over labelled
   graphs, not isomorphism classes.
2. **Range.** All n ≥ 1 and d for which some d-regular graph on n vertices exists (`0 < n` and
   `(regAdj n d).Nonempty`). The case n = 0 is excluded (revised): the empty graph is d-regular for every d
   (vacuously), and the unary input then has length d + 1, which no polynomial in n bounds, so the statement would be
   false there.
3. **Exactness is exact.** The probabilities of any two regular graphs are equal, as an equality of extended reals,
   and they sum to exactly 1. No approximation is involved. Halting with probability 1 and
   outputting only regular graphs follow.
4. **Randomness model.** The algorithm is a deterministic state machine. Each step receives one fresh fair coin and may
   ignore it (`CoinMachine`). Probabilities are defined by counting coin strings,
   P(event decided by step t) = #{good r ∈ {0,1}^t}/2^t, so no measure theory is needed. The algorithm may use
   unboundedly many coins. This is necessary, because the exact probability 1/R(n, d) is not a dyadic rational in
   general.
5. **Time model.**
   - The transition map `step` must be computable by a single multi-tape Turing machine over the alphabet `Bool`,
     with finitely many states, in polynomial time and polynomial space in the length of its input. This is CSLib's
     `Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength`, with bit strings encoded as themselves.
   - The expected running time is at most r(n). It is E[Σ over steps taken of (T(ℓ + 1) + 1)], where ℓ is the
     state's length before the step and T is the Turing machine's time bound (`expectedCost`). This is the expected
     time of the Turing machine that alternates reading a coin and applying `step`.
   - There is no worst-case bound on the state length (revised; see below). The state may grow on unlikely coin
     sequences, as long as the expected running time stays polynomial.
   - The input is unary, and d < n under the hypotheses (n ≥ 1 and a d-regular graph exists), so the time is
     polynomial in n, as in the original goal.
   - There is no separate initialisation map: the initial state is `false :: input`.
6. **Uniformity of the algorithm.** There is one machine for all n and d. Neither the machine nor the polynomials may
   depend on n or d.
7. **Output convention.** On halting, bits 1, …, n² of the state hold the adjacency matrix in row-major order. Bit 0 is
   the halting flag.
8. **Expected, not worst-case.** The bound is on expected running time. Worst-case time is unbounded, as for any exact
   sampler with these probabilities.

**Revision: why the worst-case state bound was dropped.** An earlier version also required the state to stay below
q(n) bits on every coin sequence, and bounded only the expected number of steps. The proof cannot meet that:
- SAR-FULL needs a linear Bernoulli factory (Huber's), which turns a coin of bias p into one of bias Cp.
- A factory that uses the p-coin as a black box with bounded memory is a finite Markov chain whose transition
  probabilities are polynomials in p. Its output probability is then a single rational function g(p) on (0, 1).
- If g(p) = Cp on an interval, then g ≡ Cp on all of (0, 1), which exceeds 1 for p > 1/C. So no such factory exists.
  This is the finite-automaton case of Mossel and Peres, "New coins from old: computing with unknown bias"
  ([arXiv:math/0304143](https://arxiv.org/abs/math/0304143)).
- Huber's factory indeed keeps counters and rationals whose size grows with the number of its phases. That number is
  unbounded, but geometrically distributed.
The expected-running-time form is the standard notion of expected polynomial time for Las Vegas algorithms. It still
charges every step its true Turing-machine time, so large states are paid for.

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
