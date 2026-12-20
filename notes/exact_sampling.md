# Exact uniform sampling of d-regular graphs: route assessment and progress log

Goal (set 2026-12-20): an exactly uniform sampler for d-regular graphs on n vertices, in expected
time polynomial in n, with a complete proof, for every 1 ≤ d ≤ n−1 (d ≤ (n−1)/2 by
complementation). Partial credit: any exact expected-polynomial sampler for a range beyond
d = o(√n). Approximate samplers and mixing bounds (notes/fqw_port.md) count only as tools.

## 1. Known exact results (checked against the sources)

| Range | Method | Expected time | Reference |
|---|---|---|---|
| d = O(n^{1/3}) | configuration model + switchings with rejection | O(n d³) | McKay–Wormald 1990; Gao–Wormald, [arXiv:1511.01175](https://arxiv.org/abs/1511.01175) |
| d = o(√n) | switchings with "boosters" (REG) | O(n d³) | Gao–Wormald, [arXiv:1511.01175](https://arxiv.org/abs/1511.01175) |
| d = o(√n) | incremental relaxation | O(nd + d⁴) | Arman–Gao–Wormald, [arXiv:1905.03446](https://arxiv.org/abs/1905.03446) |
| d-factors of a dense host, (d+Δ)dΔ = o(n) | switchings | poly | Gao–Greenhill, [arXiv:1807.00964](https://arxiv.org/abs/1807.00964). Its introduction says exact generation stays open for d of order at least √n. |
| bipartite / 0-1 matrices, bounded column sums | exact counting by DP, then sampling | poly only for bounded max column sum b: O(m(ab+c)(a+b)^{b−1}(b+c)^{b−1}(log c)³) | Miller–Harrison, [arXiv:1301.6635](https://arxiv.org/abs/1301.6635) |
| perfect matchings, dense regular bipartite (degree γn) | acceptance/rejection with a self-reducible Bregman-type bound | O(n^{1.5+0.5/γ}) | Huber, [arXiv:math/0310059](https://arxiv.org/abs/math/0310059) (Algorithmica 2006) |
| 2 × n contingency tables | monotone CFTP | O(n³ ln N) | Kijima–Matsui, RSA 2006, [doi:10.1002/rsa.20087](https://onlinelibrary.wiley.com/doi/10.1002/rsa.20087) |

No exact polynomial-time sampler for d-regular graphs with d ≥ c√n was found, including in
2024–2026 searches.

## 2. The framework all non-switching routes reduce to

**Lemma ES (exact sampling from a self-reducible upper bound; proved, standard).** Organise Ω
as the leaves of a rooted tree of partial states. Examples: fix N(v₁), then the rest of v₂'s
row, and so on; or fix one pair at a time. Let U ≥ 0 be computable on partial states with

1. U(x) ≥ Σ_{children y of x} U(y) for every internal x (super-additivity);
2. U(ℓ) ≥ 1 for every leaf ℓ ∈ Ω.

Algorithm: start at the root. At node x move to child y with probability U(y)/U(x), and restart
with the remaining probability. At a leaf ℓ, accept with probability 1/U(ℓ), otherwise restart.
Each round outputs each ℓ ∈ Ω with probability exactly 1/U(root). So the output is exactly
uniform, and the expected number of rounds is U(root)/|Ω|.

*Proof.* The probabilities telescope along the path: Π U(y_{i+1})/U(y_i) · 1/U(ℓ) = 1/U(root). ∎

So an exact expected-polynomial sampler on a range of d is the same thing as a self-reducible
upper bound U with **U(root)/|Ω| ≤ poly(n)**, computable in polynomial time at each node (Huber's
method). Rejection from any proposal with computable output probabilities Q(G) is the special
case U(x) = Q(x)/L.

## 3. Obstructions recorded (why the easy choices of U fail)

* **Independent edges (β-model / G(n,p)).** Conditioned on its degree sequence, G(n,p) is
  uniform, so rejection is exact. But the acceptance probability is P(G(n, d/(n−1)) is
  d-regular). By the dense asymptotics of McKay–Wormald 1990 this is (2πλ(1−λ)n)^{−n/2}·e^{O(1)},
  where λ = d/(n−1). Each of the n degree constraints costs a factor ≈ √n.
* **Product bounds that ignore some constraints.**
  - Shearer's lemma: each pair lies in exactly 2 of the n rows. This gives U = Π_v C(n−1,d_v)^{1/2},
    which is super-additive under row-by-row reduction.
  - Stirling with the McKay–Wormald dense formula gives U/|Ω| = (2πλ(1−λ)n)^{n/4}·e^{O(1)}.
    That is super-polynomial.
  - In the bipartite case, the row-independent bound C(n,d)^n has ratio (2πλ(1−λ)n)^{n/2}.
* **Tutte gadget plus Bregman (porting Huber).**
  - A d-factor of K_{n,n} corresponds to exactly Π_v (deg v − d)! perfect matchings of the
    (bipartite) Tutte gadget, so Huber's permanent sampler would apply.
  - But the gadget has about 2n² vertices per side and degrees ≈ n, so it is sparse. The Bregman
    bound divided by the multiplicity overcounts d-regular bipartite graphs by e^{Θ(n²)}: log-ratio
    245, 1331, 7043, 35882, 176380 for n = 20, 40, 80, 160, 320 with d = n/2 (computed against the
    Canfield–McKay asymptotics).
  - Dead.

**Lesson.** U must encode all n degree constraints *jointly*, with relative accuracy 1 + O(1/n)
per constraint. A product of per-row factors cannot do this unless the factors themselves carry
the local-CLT normalisation, as Bregman's (r!)^{1/r} does for permanents.

## 4. Chosen route H: a self-consistent local-CLT bound (dense case first)

**Bipartite warm-up: identity H1 (proved).** Count m′ × n 0-1 matrices with row sums d and
column sums c (Σ_j c_j = m′d), revealing one row at a time. Write N(m′, c) = Π_j C(m′, c_j)·π(m′, c).
Here π(m′, c) is the probability that independent uniform c_j-subsets of the m′ rows, one per
column, give every row sum equal to d. Then

  π(m′, c) = Σ_{|S|=d} Π_{j∈S} p_j Π_{j∉S} (1 − p_j) · π(m′−1, c − 1_S),  with p_j = c_j/m′.

*Proof.* C(m′−1, c−1)/C(m′, c) = c/m′ and C(m′−1, c)/C(m′, c) = 1 − c/m′. ∎

Note that Σ_j p_j = d exactly. So the one-step weight of a row has total mass
P(PB(p) = d): the point probability, at its mean, of a Poisson-binomial with mean exactly d.

**Target Lemma V (open).** Find an explicit V(m′, c) ≥ π(m′, c), computable in poly time, with

  V(m′, c) ≥ Σ_{|S|=d} Π p^S (1−p)^{S^c} V(m′−1, c − 1_S)  for every reachable (m′, c),

V(0, 0) ≥ 1, and V(n, d·1)/π(n, d·1) ≤ poly(n). Then U = Π_j C(m′, c_j)·V(m′, c) is self-reducible,
and Lemma ES gives an exact sampler for d-regular bipartite graphs.

*Why it is plausible in the dense regime.*
* A natural candidate is V = Π over remaining rows of local-CLT point probabilities,
  (2πσ²(c))^{−1/2}·exp(correction for the spread of c), with σ² = Σ_j p_j(1−p_j).
* The one-step requirement is then a local limit theorem upper bound for P(PB = mean) with relative
  error O(1/σ²) = O(1/(nλ(1−λ))) per row.
* Over n rows that multiplies to e^{O(1/(λ(1−λ)))}, which is O(1) for dense d.

*The real difficulty.* The inequality must hold at every reachable state, including atypical
residual vectors c (many p_j near 0 or 1, so σ² small), where Edgeworth-type errors are not
O(1/n). Handling those uniformly, for example by building the spread correction into V so that
atypical states only get larger bounds, is the main open step.

Graph version: the same with rows of a symmetric matrix revealed vertex by vertex. The reference
measure is then independent pairs, and the one-step mass is again a Poisson-binomial point
probability at the mean residual degree. To do after the bipartite case.

## 5. Status of the routes

* (1) Switchings beyond √n: not attempted. The known barrier is that the number of double edges
  and loops is Θ(d²), so for d ≥ √n the rejection probabilities of switching counts become
  exponentially small.
* (2) CFTP for the switch or Curveball chain: no monotone structure is known for graphs with
  fixed degrees. Bounding chains are untried.
* (3)/(4) Rejection or self-reducible sampling: reduced to Lemma ES. Obstructions in §3. Active
  route: H, Lemma V.

## Progress log

* Iteration 1 (2026-12-20):
  - literature table;
  - Lemma ES framework;
  - three obstructions: G(n,p) rejection, Shearer/product bounds, gadget + Bregman;
  - identity H1;
  - target Lemma V for dense bipartite, then graphs.
