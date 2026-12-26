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

## 2. The document

One paper. Its job is to explain the work so that others can digest it, understand it, and build on it. The Lean
proof is a separate thing: it verifies the claim mechanically. The paper cites it as a correctness certificate and
does not explain it. Consequences:
- The paper is organised around the ideas, not around the formal proof's modules.
- Mechanical parts (machine-level implementation, bit-level numerics, constant bookkeeping) get a precise statement
  and, where it helps the reader, a proof sketch; the certificate covers the rest. Where the line falls is open
  (§5).
- Separately, and your call: a short note to Isaev and McKay with the constant-level corrections found while making
  their bounds explicit (im_explicit Corrections 1–9, including the two gaps in Appendix B closed by margins).

## 3. Proposed outline (with sources)

The detailed section-by-section outline is in [`paper_outline.md`](paper_outline.md); the list below is the summary.


1. **Introduction.** The problem; prior exact samplers and their ranges (McKay–Wormald 1990; Gao–Wormald
   [arXiv:1511.01175](https://arxiv.org/abs/1511.01175); Arman–Gao–Wormald
   [arXiv:1905.03446](https://arxiv.org/abs/1905.03446); Gao–Greenhill
   [arXiv:1807.00964](https://arxiv.org/abs/1807.00964), which states that d ≳ √n is open); the main theorem; the
   idea in one page; the formal verification in one paragraph. *Literature review still to be done and checked
   against the sources.*
2. **Model and statement.** Fair coins, expected time, exactness; the equivalence of "equal probabilities + total
   probability 1" with uniformity (`Sanity.uniform_of_main`). From STATEMENT.md.
2½. **Overview.** The algorithm and the proof at the level of ideas: exposing one vertex at a time, accepting a child
   with probability (its upper bound)/(parent's bound × proposal), why the bounds come from the β-model at most
   nodes and from switchings at the rest, why approximate numbers still give exact samples, and why the rare
   nodes do not cost much time. A figure of the exposure tree; a roadmap of Sections 3–7.
3. **The exact-sampling framework** (full_proof Part I): exposure tree, Lemma SAR, nested exact coins, Bernoulli
   factory step (SAR-BF), CPROB, LEAF-COIN, BASE.
4. **β-model estimates** (Part II): the [IM] inputs (stated, cited), QINV, MV, TAME-λ, SWAP, TILT.
5. **Switching samplers FB and FB′** (Part III), via [LS].
6. **Rare events of the exposure process** (Part IV): HYP, RD, KFOLD, JOINT, QUEUE, adaptive order.
7. **Algorithm SAR-FULL and the proof** (Part V): constants, node types, exactness, running time; constructiveness.
8. **Verification.** One paragraph (or a remark in the introduction): the theorem is checked in Lean 4, what the
   formal statement says, the trust base, where the artifact is.
9. **Appendices.** Explicit constants for [IM] on K_m-type hosts (from im_explicit), with the corrections, if the
   constructive form is stated.

Length estimate: 50–80 pages if Parts I–V are kept at full_proof's level of detail.

## 4. Work before drafting

- **Reconcile the human proof with the Lean proof.** The formalization changed constants and some arguments
  (e.g. F_p's orders (ℓ₀⁺, r₀⁺), the explicit-constant corrections, the precision/size bookkeeping of the coins).
  The paper should prove what the Lean proves; list each place where full_proof.md and the Lean differ.
- **Map each lemma of the paper to its Lean name** (in the artifact's README, not the paper), so a reader can check
  any step against the formal proof.
- **Literature review**, checked against the sources (with links), including recent work since 2025.
- **Credit and disclosure**: how to describe the role of AI assistance in the proof and the formalization, per the
  target venue's policy.
- **Repository**: decide what is public (the Lean project, the Python harness, the notes) and when.

## 5. Open decisions

1. Target venue, which fixes length and style.
2. Where the line falls between full proofs in the paper and statements backed by the certificate (e.g. explicit
   constants, implementation of the approximations on a machine).
3. Existence form (constants from [IM] exist) as the main theorem, with the constructive form as a remark, or the
   reverse.
4. Disclosure wording and repository timing.
