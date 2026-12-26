# Writing plan (draft for discussion)

Status: Theorem FULL is proved in Lean 4 (Mathlib v4.38.0-rc2, CSLib b4c4db6e). The project builds with no `sorry`;
`#print axioms exists_exact_poly_time_regular_sampler` gives only `propext`, `Classical.choice`, `Quot.sound`.
The literature the human proof cites as black boxes ([IM] Theorems 1.2 and 1.4, Isaev's Theorem 1.2 behind them,
[H]'s Bernoulli factory, [LS]'s lemmas, Hoeffding, Darroch) is proved inside the formalization, not assumed.

## 1. What we have to draw from

| source | contents | state |
|---|---|---|
| `notes/full_proof.md` (998 lines) | the human proof, Parts I–V | four check passes; constant-level corrections since (im_explicit, §115) |
| `notes/im_explicit.md` (1188 lines) | explicit constants for [IM] on FULL's hosts; Corrections 1–9 | input to the formalization |
| `notes/full_theorem.md`, `notes/exact_sampling.md` | statement, history, failed routes, numerical checks | log, not prose |
| `formal/STATEMENT.md` | informal statement, model of computation, how the Lean statement encodes it | reviewed (M1 exit) |
| `formal/RegularSampling/` | 424 files, about 139k lines: Analysis 37k (of which the [IM] proof 26k), Full 41k, Machine 43k, Graph 10k, Prob 6k | complete |
| `regsamp/`, `experiments/`, `tests/` | Python reference implementation of SAR-FULL (toy sizes), harness | 84 tests |

## 2. Candidate documents (decision needed)

- **A. Mathematics paper**: the theorem and a human-readable proof, with the formal verification as a section and an
  artifact. Audience: probabilistic combinatorics / randomized algorithms.
- **B. Formalization paper**: how the statement is encoded (coin machines, TM time), the architecture of the proof
  (Rand semantics, LOOP/HL program layers, the [IM] formalization), the trust base. Audience: ITP/CPP-type venues.
- **C. Note to Isaev and McKay**: the constant-level corrections found while making their bounds explicit
  (im_explicit Corrections 1–9, including the two gaps in Appendix B closed by margins), before or alongside A.

Proposal: write A first, with a short formalization section and the repository as its artifact; decide on B once A
exists. C is short and independent; it is your call whether and when to send it.

## 3. Proposed outline of A (with sources)

1. **Introduction.** The problem; prior exact samplers and their ranges (McKay–Wormald 1990; Gao–Wormald
   [arXiv:1511.01175](https://arxiv.org/abs/1511.01175); Arman–Gao–Wormald
   [arXiv:1905.03446](https://arxiv.org/abs/1905.03446); Gao–Greenhill
   [arXiv:1807.00964](https://arxiv.org/abs/1807.00964), which states that d ≳ √n is open); the main theorem; the
   idea in one page; the formal verification in one paragraph. *Literature review still to be done and checked
   against the sources.*
2. **Model and statement.** Fair coins, expected time, exactness; the equivalence of "equal probabilities + total
   probability 1" with uniformity (`Sanity.uniform_of_main`). From STATEMENT.md.
3. **The exact-sampling framework** (full_proof Part I): exposure tree, Lemma SAR, nested exact coins, Bernoulli
   factory step (SAR-BF), CPROB, LEAF-COIN, BASE.
4. **β-model estimates** (Part II): the [IM] inputs (stated, cited), QINV, MV, TAME-λ, SWAP, TILT.
5. **Switching samplers FB and FB′** (Part III), via [LS].
6. **Rare events of the exposure process** (Part IV): HYP, RD, KFOLD, JOINT, QUEUE, adaptive order.
7. **Algorithm SAR-FULL and the proof** (Part V): constants, node types, exactness, running time; constructiveness.
8. **Formal verification.** What is checked; the trust base (Lean kernel, Mathlib, CSLib, the statement's encoding —
   STATEMENT.md "points to check"); size and structure; how to check it (`lake build`, `#print axioms`).
9. **Appendices.** Explicit constants for [IM] on K_m-type hosts (from im_explicit), with the corrections; possibly
   the machine-level details (coin machines, the polynomial-time bound on a TM).

Length estimate: 50–80 pages if Parts I–V are kept at full_proof's level of detail.

## 4. Work before drafting

- **Reconcile the human proof with the Lean proof.** The formalization changed constants and some arguments
  (e.g. F_p's orders (ℓ₀⁺, r₀⁺), the explicit-constant corrections, the precision/size bookkeeping of the coins).
  The paper should prove what the Lean proves; list each place where full_proof.md and the Lean differ.
- **Map each lemma of the paper to its Lean name** (a table in the paper or the artifact README), so a reader can
  check any step against the formal proof.
- **Literature review**, checked against the sources (with links), including recent work since 2025.
- **Credit and disclosure**: how to describe the role of AI assistance in the proof and the formalization, per the
  target venue's policy.
- **Repository**: decide what is public (the Lean project, the Python harness, the notes) and when.

## 5. Open decisions

1. Which documents (A, B, C), and in which order.
2. Target venue for A (journal vs. conference), which fixes length and style.
3. Level of detail: full proofs of everything in the paper, or rely on the formal proof for the most mechanical
   parts (e.g. explicit constants, machine-level implementation) and give proof sketches there.
4. Disclosure wording and repository timing.
