# regular-sampling

Experiments on sampling uniformly random d-regular graphs (dense regime), in two parts:

1. **Porting Fu–Qin–Wang** ([arXiv:2606.22636](https://arxiv.org/abs/2606.22636)) from bipartite
   graphs to graphs. Write-up: [`notes/fqw_port.md`](notes/fqw_port.md).
2. **A test harness** for candidate samplers. It has exact enumeration for tiny n, a
   fixed-step switch chain as the baseline, Curveball, exact reference samplers, and
   chi-square and exact total-variation checks.
3. **Exact sampling** (current goal): an exactly uniform expected-polynomial-time sampler for all d.
   Route assessment and progress log: [`notes/exact_sampling.md`](notes/exact_sampling.md).
   Main partial result (exact, polynomial time for d ≤ C√n(log n)^{1/4}): [`notes/pc_b_theorem.md`](notes/pc_b_theorem.md).

Repository: `aimir/regular-sampling` (private).

## Setup

```
python3 -m venv ../.venv && ../.venv/bin/pip install -r requirements.txt
../.venv/bin/python -m pytest -q tests          # 82 tests, ~45–95 s
```

## Layout

| path | contents |
|---|---|
| `regsamp/enumerate.py` | labelled realizations of a degree sequence (backtracking), 0/1 matrices with margins, graphical sequences |
| `regsamp/chains.py` | exact transition matrices: switch chain (vertex-pair and standard normalisations), bipartite swap chain, block heat-bath operators (Curveball = vertex-pair heat bath) |
| `regsamp/spectral.py` | spectral gaps; the local/global decomposition constants behind FQW's Caputo-type reduction |
| `regsamp/three_vertex.py` | the conditional three-vertex model (graph analogue of FQW §5) |
| `regsamp/samplers.py` | vectorised samplers: `switch_chain` (fixed number of **attempted** switches), `curveball_chain`, `configuration_rejection` (exact), `enumeration_sampler` (exact), and `switch_jump_chain` (biased; demonstration only) |
| `regsamp/uniformity.py` | chi-square tests over all labelled graphs and over triangle/4-cycle/component counts; one-step transition-law tests; exact TV-distance curves |
| `experiments/fqw_port_checks.py` | port constants for every graphical sequence (n ≤ 7) and regular n = 8 |
| `experiments/three_vertex_scan.py` | scan of the three-vertex inequality |
| `experiments/check_three_vertex_reduction.py` | checks that each graph three-vertex model has the same spectrum as its FQW equivalent (Proposition T) |
| `experiments/cut_chain.py` | cut chain M: gap(M), and a check of Theorem C (Q ⪰ 4(I − M)) |
| `experiments/bipartite_couplings.py`, `experiments/cut_chain_w1.py` | coupling attempts for Conjecture M (both fail; see notes §6.3) |
| `experiments/cut_chain_degree_split.py`, `experiments/cut_chain_complement_modes.py`, `experiments/level1_bound.py` | spectral route to Conjecture M (notes §7) |
| `experiments/row_decorrelation.py`, `experiments/row_decorrelation_n8.py`, `experiments/check_lemma_I.py`, `experiments/check_R_prime.py` | leave-one-out route (notes §8): s(d), Lemma I, Hypothesis R′ |
| `experiments/garland_key.py`, `experiments/garland_key_vertex.py`, `experiments/check_xw_split.py` | weighted Garland recursion for R′ (notes §8.8) |
| `experiments/single_row_split.py`, `experiments/single_row_regular.py` | single-row case of R′ (notes §8.9; Theorem SR-reg) |
| `experiments/single_row_pieces.py`, `experiments/check_pstar.py` | non-regular single row: R1/P1 pieces, Lemma D, failure of P★ (notes §8.10) |
| `experiments/check_pair_profile.py`, `experiments/check_pstar.py ... 0` | multi-block conditioning no-go (notes §8.11) |
| `experiments/check_class_split.py` | degree-class decomposition of single-row R′ (notes §8.12, Theorem SR-class) |
| `experiments/check_star_flip.py` | star-flip lemma and Theorem SR-perp: single-row R′ off the class-count space (notes §8.13) |
| `experiments/check_h0_key.py` | class-count space H₀: per-vertex vs summed Key slack (notes §8.14) |
| `experiments/check_key_rowfn.py` | summed Key on single-row functions: identity KR, Lemmas DL and KC (notes §8.15) |
| `experiments/check_overlap_k2.py` | overlap bound K2 and the quadratic target (★★sum) for Conjecture O (notes §8.17) |
| `experiments/harness.py` | CLI: `test`, `curve`, `jump-demo` |
| `results/` | outputs of the runs quoted in the notes |

## Harness usage

```
PY=../.venv/bin/python
$PY experiments/harness.py test --n 8 --d 3 --sampler switch --steps 300 --samples 100000
$PY experiments/harness.py test --n 8 --d 3 --sampler curveball --steps 60 --samples 100000
$PY experiments/harness.py curve --n 8 --d 3          # exact TV to uniform vs steps
$PY experiments/harness.py jump-demo                  # 1/7 vs 1/5 on 6 vertices
```

To test a new sampler, write a function returning a `(K, n, n)` boolean adjacency array. Pass
it to `regsamp.uniformity.full_report(adj, realizations((d,)*n), n)`. If the sampler is a
Markov chain with a known transition matrix, also use `one_step_test` against a row of that
matrix: it catches implementation bugs that a long run would hide.

Reading the labelled test: with N states and S samples, its TV estimate is dominated by
sampling noise of order √(N/S). Judge it by the p-value, not the TV column.

Sample run (`results/harness_n8_d3.txt`, 3-regular graphs on 8 vertices, N = 19355, 10⁵ samples):

| sampler | labelled p | triangles p | 4-cycles p | verdict |
|---|---|---|---|---|
| switch, 300 steps | 0.17 | 0.17 | 0.12 | pass |
| curveball, 60 trades | 0.65 | 0.49 | 0.23 | pass |
| configuration + rejection (exact) | 0.30 | 0.24 | 0.65 | pass |
| jump chain, 100 successes (biased) | 0.04 | 7e-55 | 3e-30 | **fail** |
| switch, 5 steps (too short) | 0 | 0 | 0 | **fail** |

Route 1″ assembly checklist (target: exact sampling for d ≤ n^{3/5−δ}, not yet proved): [`notes/pc_c_theorem.md`](notes/pc_c_theorem.md).
PC-c write-up: [`notes/pc_c_full.md`](notes/pc_c_full.md). Its n^{3/5} horizon is withdrawn: as designed, route 1″ is polynomial
only for d = O(√n) (`notes/exact_sampling.md` §109).

Dense band d ≥ cn (route 4′, an assembled argument that has not been independently verified and is not claimed): [`notes/dense_theorem.md`](notes/dense_theorem.md).

Full range, every d — Theorem FULL (constructive form since iteration 138). The complete consolidated proof is
[`notes/full_proof.md`](notes/full_proof.md). The assembly history is in [`notes/full_theorem.md`](notes/full_theorem.md),
and the review findings are in `notes/exact_sampling.md` §104–§107.
- *The argument:* route 4′ (SAR with Isaev–McKay formulas), LEAF-COIN fallbacks, and the switching sampler FB′ at the
  hand-off and for d ≤ n^{1/4}.
- *Checks:* three self-check passes; the statements of every cited result checked against the source; every sampler
  component passes the exact or Monte Carlo harness tests.
- *Constants:* all explicit. Isaev–McKay Theorems 1.2 and 1.4 were redone with explicit constants for FULL's hosts in
  [`notes/im_explicit.md`](notes/im_explicit.md), and FB-SUCC in Lemma FB-SUCC′.
  [`experiments/im_thresholds.py`](experiments/im_thresholds.py) evaluates the thresholds: m₁ ≤ exp(2.32·10⁹). These are
  astronomically large but finite, and they do not affect polynomiality.
- *Status (iteration 142):* the proof is complete and written out.
  - The exactness chain has had four self-check passes, and the explicit-constant layer two (§112, §115).
  - The last pass found only constant-level corrections, closed by margins.
  - I believe it is correct, but **it has not been independently verified**. A referee-level check by someone else is the
    remaining step before it can be relied on.

**Priority (iteration 138):** Theorem FULL is constructive. Next: a second check pass over the explicit-constant layer
(notes/im_explicit.md), and a numerical evaluation of Part IV's running-time cutoffs. FULL-C (§111, §113) is an
alternative with much smaller constants. PC-c‴ is paused.

PC-c′ verification ledger: [`notes/pc_c_prime_check.md`](notes/pc_c_prime_check.md).
- Exactness is repaired and constructive. Since iteration 124 it uses design G: rates come first, then h by
  max-iteration of any valid lower bound (Lemma WA-max, exact_sampling.md §110). This replaces assume-and-verify,
  which was shown to lose ≈ d⁴/n² past √n.
- Efficiency is blocked at √n by the starved-chain obstruction (§109).
- The next step on this route is Tri-slicing (route 1‴), which is open. Its class-by-class audit is in
  [`notes/route1ppp_audit.md`](notes/route1ppp_audit.md). Consolidated proof in progress: [`notes/pc_c3_proof.md`](notes/pc_c3_proof.md).