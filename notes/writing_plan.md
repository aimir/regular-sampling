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

- **Base text.** `full_proof.md` as it stands is the starting point. The paper uses whichever proof is most
  digestible for a human reader; it need not follow the Lean proof, and the differences are not tracked.
- **Literature review**, checked against the sources (with links), including recent work since 2025.
- **Credit and disclosure**: how to describe the role of AI assistance in the proof and the formalization, per the
  target venue's policy.
- **Repository**: decide what is public (the Lean project, the Python harness, the notes) and when.

## 5. Decisions

*Decided.*
- One explanatory paper; the Lean proof is cited as a certificate.
- The paper uses the most digestible proof, starting from full_proof.md; differences from the Lean proof are not
  tracked.
- The main theorem is stated in existence form; constants are named, not computed.

*Decided (round 2).*
- Venue: write the full paper first; choose the route afterwards.
- Length and detail: much shorter than first planned. Target about 30–35 arXiv pages (about 15–18k words), in line
  with comparable sampler papers (table below). Smooth over details that can clearly be made precise; state
  routine estimates with O(·) and "for n large"; sketch routine proofs.
- Numerics: a remark, not a section or appendix. The exact samplers closest to ours (Gao–Wormald, Arman–Gao–Wormald,
  Gao–Greenhill) do not discuss precision or the model of computation at all.
- Disclosure: one line at the end of the paper.
- Repository: a clean public repository with the Lean project.
- The paper cites Isaev–McKay as the source of the asymptotic counts.

*Comparable papers* (arXiv PDFs, letter size; words by pdftotext, including references):

| paper | pages | words |
|---|---|---|
| Gao–Wormald, uniform regular graphs, [arXiv:1511.01175](https://arxiv.org/abs/1511.01175) | 37 | 19k |
| Arman–Gao–Wormald, fast uniform generation, [arXiv:1905.03446](https://arxiv.org/abs/1905.03446) | 23 | 14k |
| Gao–Greenhill, spanning regular subgraphs, [arXiv:1807.00964](https://arxiv.org/abs/1807.00964) | 46 | 19k |
| Fu–Qin–Wang, swap chain spectral gap, [arXiv:2606.22636](https://arxiv.org/abs/2606.22636) | 26 | 10k |
| Amanatidis–Kleer, switch chain, [arXiv:1803.01338](https://arxiv.org/abs/1803.01338) | 46 | 28k |
| Erdős et al., switch chain unified, [arXiv:1903.06600](https://arxiv.org/abs/1903.06600) | 57 | 26k |
| Tikhomirov–Youssef, switch chain on regular bipartite graphs, [arXiv:2007.02729](https://arxiv.org/abs/2007.02729) | 68 | 44k |
| Isaev–McKay, graph factors by cumulant expansion, [arXiv:2508.18731](https://arxiv.org/abs/2508.18731) | 56 | 21k |

- Small degrees: cite McKay–Wormald 1990 for d ≤ n^{1/4}.
- **General rule: what others did before us is cited, not reproved.**

*Cite-instead-of-reprove candidates* (to check against the sources before drafting the technical sections):

| our component | possible prior source | status |
|---|---|---|
| exact sampler for d ≤ n^{1/4} | McKay–Wormald 1990 | decided: cite |
| FB′ at hand-off nodes (non-regular, D ≈ m^{1/8}) and its success probability | McKay–Wormald 1990 (degree sequences with small maximum degree) | check the range and whether the per-graph probability is explicit there |
| d- and l-switching counting bounds | McKay–Wormald 1990; Gao–Wormald | check |
| switching identity (SWAP (i)) | McKay's switching method | check for a citable form |
| tameness, existence of β*, stability of β* (TAME-λ, MV, QINV) | Barvinok–Hartigan; Chatterjee–Diaconis–Sly; Isaev–McKay | check |
| exact counting in 8^m·poly(m) (BASE) | exponential-time counting of graphs with given degrees | check |
| flipping a coin of computable bias by lazy comparison | folklore (exact sampling with computable probabilities) | find a citation |
| Bernoulli factory, Lovász local lemma for matchings, hypergeometric tails, Poisson-binomial mode | Huber; Lu–Székely; Hoeffding/Chvátal; Darroch | already cited |


1. **Venue and format.**
   - (a) A journal directly, with the full paper (about 55–60 pages).
   - (b) A theory conference: a short version (the Overview, Section 2, is close to what it needs) with the full
     version on arXiv, then the journal.
   - (c) arXiv first, route decided later.
   - Trade-off: a conference gives visibility and early feedback but needs a separate short version and a deadline; a
     journal referees the full proof but is slower.
   - Recommendation: write the full version first, since every route needs it; post it on arXiv; choose the route
     then. The outline does not depend on the choice.
2. **How much of the numerics to write out** (Section 6 "computing with reals", Appendix B).
   - What exactness needs: coins of probability w(S)/B̃, where w involves F_p, β̃ and q(S). Such a coin is flipped
     exactly by comparing a lazily generated uniform real with approximations of the number, so it suffices that each
     number is computable to precision 2^{−j} in time poly(m, j).
   - (a) One paragraph stating this, with a pointer to the certificate.
   - (b) A lemma with a proof sketch per quantity (about 2–3 pages): β* by an iteration with guaranteed convergence on
     tame sequences; F_p by exact determinants and cumulant sums plus series for exp and log; q(S) by the
     elementary-symmetric-polynomial recursion; c_FB and c_FB′ as exact rationals from the strata recursion.
   - (c) Full error analysis (about 10 pages).
   - Recommendation: (b). Readers accept standard numerics from a sketch. The one point that is not routine is
     computing β* to guaranteed precision, which uses the QINV/MV bounds and deserves a paragraph.
3. **Disclosure of AI assistance.** *(Decided: one line at the end.)* Wording and placement (an acknowledgement sentence, or a short paragraph
   describing who did what) depend on the venue's policy and on your preference.
4. **Repository.** *(Decided: clean public repository.)* (a) Make this repository public. (b) A separate, clean repository with only the Lean project
   (pinned toolchain, build instructions, the `#print axioms` check), tagged at arXiv posting; the notes stay
   private. Recommendation: (b), at arXiv posting.
5. **Note to Isaev and McKay.** Nothing found contradicts their theorems as stated: Correction 1 concerned only our
   explicit constant, and Corrections 8 and 10 are gaps in proofs, closed by small margins. A note is a courtesy,
   independent of the paper.

## Style

The paper follows the author's style guide, `publication/WRITING_STYLE.md` in the Erdős 1162 project (the author
uploads it on request; it is not kept in this repository). The LaTeX layout copies the Erdős 1162 paper's preamble
(article class, 11pt, Latin Modern, author-year citation labels). Following Section III of the guide, the overview
is the subsection "The idea of the proof" of the Introduction, so the outline's Sections 3–9 become Sections 2–8.
