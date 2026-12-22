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

## 6. Route (2): CFTP with a bounding chain for Curveball

**Structure of a Curveball move (from Lemma 1, fqw_port.md §2).** Take θ = {a,b}. For each
v ∉ θ, write r_v = x_va + x_vb ∈ {0,1,2}. A move on θ keeps every r_v, keeps x_ab, keeps
k = |N(a) ∩ T| with T = {v : r_v = 1}, and replaces N(a) ∩ T by a uniform k-subset of T.

*Grand coupling.* Draw a uniform random order σ of V and let S be the first k elements of T in
order σ. This is a valid update, the same randomness for every starting state.

*Bounding chain.* Each pair is either known (same value in every copy) or unknown ("?").
* After a move on θ, the pairs at θ are known exactly when the classification
  v ∈ T, v ∈ U = {r_v = 2}, or neither is known for every v ∉ θ, i.e. when every sum
  x_va + x_vb is known.
* In that case k = d_a − x_ab − |U| and x_ab = (d_a + d_b − |T|)/2 − |U| (Lemma 1) are known,
  and so is S.
* Otherwise the moved pairs at any v of unknown class stay unknown.

**Obstruction O2 (proved for this bounding chain).** Start from the all-unknown state. Then no
pair ever becomes known, so this bounding chain never coalesces.

*Proof.* Induction on time. The update rule decides only from known pairs. A move on θ can mark
the pairs at θ as known only if every sum x_va + x_vb (v ∉ θ) is known, i.e. both pairs at v are
known, or the rule has some other information about their sum. In the all-unknown state, no pair
is known and the rule has no other information, so the moved pairs stay unknown and the state
stays all-unknown. ∎

So route (2) needs a bounding chain that carries more than per-pair knowledge, for example the
known sums r_v^θ or degree-forced information. None is known for fixed-degree graphs. Until one
is found, route (2) is blocked at its first step.

## 7. Route H: why the uniform validity requirement is the whole difficulty

**Observation H2 (proved).** In the bipartite row-by-row tree, suppose a state (m′, c) has every
c_j ∈ {0, m′}. Then the next row is forced, P(PB(p) = d) = 1, and π(m′, c) = π(m′−1, c′).
So any valid V satisfies V(m′, c) ≥ V(m′−1, c′) along such forced steps. A V that depends on c
only through a bounded factor, i.e. V = A(m′)·e^{−Ψ(c)} with Ψ bounded, is forced to
A(m′) ≥ e^{−O(1)}·A(m′−1). Iterating, it is no better than the trivial column-independent
bound, which has ratio (2πλ(1−λ)n)^{n/2} at the root (§3). Hence V must depend on the
degeneracy of c in an unbounded way. Near-degenerate states must receive bounds close to 1
times the column binomials, while typical states receive the full Π_rows (2πσ²)^{−1/2}
discount.

The natural form is the maximum-entropy (Barvinok–Hartigan) approximation, with entropy e^{H(c)}
and Gaussian determinant det(Q(c))^{−1/2}, which interpolates correctly between these regimes.
Proving one-step super-additivity of that formula, uniformly over all margins and with relative
error O(1/n) per row, is the open core of route H. It is a research problem of its own; I have
no proof.

## 8. Next steps (iteration 3 onward)

1. Route (1): read Gao–Wormald (arXiv:1511.01175) and Arman–Gao–Wormald (arXiv:1905.03446) for
   the exact reason the method stops at o(√n). Decide whether d = Θ(√n), which already earns
   partial credit, is within reach of a sharper switching analysis.
2. Route H: look for an existing rigorous one-sided local-limit inequality for Poisson-binomial
   point probabilities, of the form P(X = μ) ≤ (2πσ²)^{−1/2}(1 + C/σ²) with explicit C. It is
   the building block for Lemma V at typical states.

## 9. Route (1): re-analysing REG (Gao–Wormald) beyond o(√n)

Source audited: the TeX source of [arXiv:1511.01175](https://arxiv.org/abs/1511.01175) v2
(`uniform_genreg_rev4.tex`). Every occurrence of an asymptotic simplification was located with
grep and read in context: lines 731–783, 803–848, 889, 966–973, 1105, 1143–1149, 1273, 1372.
The authors write (§1): "The same time complexity seems likely to apply under the weaker
assumption that d = O(√n) … However, this is not proved here, the difficulty being that the
generation method is different and the analysis is now much more intricate."

### 9.1 Correctness of REG does not need d = o(√n) (audit)

REG is exactly uniform whenever its parameters are valid. The parameter conditions are
explicit, non-asymptotic inequalities:

* Lemma 7 (their `lem:solution`): conditions (nLB1)–(nLB3) on n, d and γ;
* positivity of the lower bounds LB(i) in phases 1–3, used in their lines 1273 and 1372 ("for
  all sufficiently large n").

For fixed 0 < γ < 1, each of these reduces to n ≥ C·d for an absolute constant C:

* (nLB2) is dn − 7d² + 7d − 10 − 4γ(d−1)² > 0;
* (nLB3) is (d−2)(d−1)n > (2(1+γ)+3)d³ + 9d²;
* (nLB1) holds with ε ≈ 4(1+γ)d²/n² < 1;
* line 1273 needs 2d·(6B_D + …) < M₂/2, i.e. n > 6(1+γ)d + O(1);
* line 1372 needs 8d²·6B_D ≤ M₃, i.e. n > 12(1+γ)d + O(1).

The uniformity proof (their Section 3, Lemma `equalised`, and the phase-wise uniformity
lemmas) uses only these. **So REG is an exact sampler for every d ≤ n/C. Only its expected
running time is in question.**

### 9.2 Theorem PC-a (proved by audit): REG is efficient for d ≤ c₀√n

**Theorem PC-a.** Fix γ ∈ (0,1). There are absolute constants c₀ > 0 and n₀ such that for all
n ≥ n₀ and 1 ≤ d ≤ c₀√n, one run of REG is accepted (no initial, t-, f- or b-rejection) with
probability at least a constant p₀(γ) > 0. Hence REG generates an exactly uniform d-regular graph
in expected time O(nd³), which is O(n^{5/2}).

*Proof.* Three parts.

(i) *Initial acceptance, self-contained.* By Markov's inequality, P(initial rejection) is at most
the sum of the following:
* P(D > B_D) ≤ E D/B_D ≤ (1 + O(1/n))/(1+γ). Here E D = (n−1)(d−1)²/(4n)·M₁²/((M₁−1)(M₁−3)), as
  computed in their line 1147.
* P(L > B_L) ≤ E L/(4d) ≤ 1/8, since E L = n·C(d,2)/(M₁−1) ≤ d/2.
* P(T > B_T) ≤ E T·n/d³ ≤ 1/10 for M₁ ≥ 100, since E T = C(n,2)·C(d,3)²·3!/((M₁−1)(M₁−3)(M₁−5))
  ≤ d³/(10n).
* E[#edges of multiplicity ≥ 4] ≤ 1.2·d⁴/(48n²) ≤ c₀⁴/40.
* E[#loops of multiplicity ≥ 2] ≤ 1.1·d²/(8n) ≤ c₀²/7.

For γ = 0.9 and c₀ ≤ ½ the total is at most 0.53 + 0.125 + 0.1 + 0.04 + 0.002 < 0.8. So a run
passes initial rejection with probability ≥ 0.2.

(ii) *Phases 1–2, explicit.* The paper's own bounds are i₁(4i₁ + 8B_D + 12B_T + 4d + 3d²)/M₁ and
4i₁(3i₁ + 6B_D + 9B_T + 3d + d²)/((d−1)n) for phase 1, and 6i₁(2B_D + 3i₁ + 2d + d²)/M₁ plus the
matching b-term for phase 2. With B_L = max(⌈log dn⌉, 4d), B_T = max(⌈log dn⌉, ⌈d³/n⌉) and
B_D ≤ (1+γ)d²/4, each is at most K₁(c₀² + c₀⁴) + O(log² n·d/n) for an absolute K₁.

(iii) *Phase 3.* The paper's estimates are Lemma 8 (number of steps), Lemma 9
(t-rejection O(d⁴/n²)), Lemma 12 (f-rejection O(d²/n)) and Lemma 13 (b-rejection O(d²/n)).
They use d = o(√n) only in the following places, each of which survives under d² ≤ c₀²n:
* line 848: M₁ − O(d²) ~ M₁ becomes M₁ − O(d²) ≥ M₁/2;
* line 966: i = o(M₁) becomes i ≤ i₁ ≤ (1+γ)d²/4 ≤ M₁/(2d);
* line 968: O(i²dM₁/n) = o(idM₁) becomes ≤ K c₀² idM₁, whose ratio to UB_I is still O(1/n);
* line 971: "since d² = o(n)" is used only to absorb O(id⁴)/UB_I = O(d²/n²) into O(1/n), which
  holds for d² ≤ n;
* line 1105 already assumes only d² = O(n).
Every other O(·) in Lemmas 8–13 and in Lemmas `1edge` and `2double` comes from counting
switchings with excommunication, where the excluded fraction is O(d²/(dn)) + O(i/(dn)) ≤ 1/2.
So all phase-3 rejection probabilities are at most K₃(c₀² + c₀⁴) + O(1/n) for an absolute K₃.

Choose c₀ with (K₁ + K₃)(c₀² + c₀⁴) ≤ 0.05. Then one run succeeds with probability
≥ 0.2 − 0.05 − o(1) ≥ 0.1. The cost of a run is unchanged from the paper's Theorem 2, namely O(nd³)
to initialise plus O(d⁴) for the steps. ∎

*Status and honesty.*
* PC-a re-proves the paper's estimates in the regime d = Θ(√n) with a small constant. The
  constant c₀ is not explicit, because K₃ comes from the paper's O(·) terms.
* It reaches the d = Θ(√n) partial-credit level only for d ≤ c₀√n. This is the extension the
  authors anticipated.
* Empirical check pending: REG must still pass the harness's uniformity tests. At the n where the
  test can enumerate, REG degenerates (n < Cd forces i₁ = 0), so the check needs an
  implementation of REG and statistic-based tests at moderate n.

### 9.3 Theorem PC-b: exact sampling beyond √n (proved; checks in §9.4)

**Theorem PC-b.** For every constant C > 0 there are K = K(C) and n₀ = n₀(C) such that for all
n ≥ n₀ and 1 ≤ d ≤ C·√n·(log n)^{1/4}, the algorithm **REG⁺** below generates an exactly uniform
random d-regular graph on n vertices in expected time n^{K}. So exact sampling in expected
polynomial time holds beyond the d = o(√n) boundary, by a factor (log n)^{1/4}.

REG⁺ is REG with γ = 0.99 and two changes.
1. *Enlarged initial set.*
   A′ = {L ≤ B_L, L₂ ≤ B_{L2}, Q₄ ≤ B₄, T ≤ B_T, D ≤ B_D; no loop of multiplicity ≥ 3; no edge of
   multiplicity ≥ 5}.
   Here L₂ counts double loops and Q₄ counts quadruple edges, with
   B_{L2} = max(⌈log n⌉, 20⌈E L₂⌉) and B₄ = max(⌈log n⌉, 20⌈E Q₄⌉).
   B_L, B_T and B_D are as in REG.
2. *Phase 0*, run before REG's phases 1–3:
   - phase 0a switches away double loops;
   - phase 0b switches away quadruple edges.
   Each is a single-type, class-A phase of the framework in their §3, with ρ = 1.

*Phase 0a switching (double loop at v, points p₁,…,p₄ with pairs {p₁,p₂}, {p₃,p₄}).*
* Choose four ordered single non-loop pairs {a_j, b_j}, j = 1,…,4.
* Replace them by {p_j, a_j} (j = 1,…,4), {b₁, b₂} and {b₃, b₄}.
* Valid iff:
  - the nine vertices v, V(a_j), V(b_j) are distinct;
  - v ≁ V(a_j) for each j;
  - V(b₁) ≁ V(b₂) and V(b₃) ≁ V(b₄).
* It removes exactly one double loop and creates no loop or multi-edge.
* Parameters: UB(i) = 8iM₁⁴ and LB(i) = M₄M₁² − X_max, where X_max is the deterministic count of
  the excluded reverse configurations listed below.

*Phase 0b switching (quadruple edge uv, pairs {u_k, v_k}).*
* Choose four ordered single non-loop pairs {a_j, b_j}.
* Replace them by {u_j, a_j} and {v_j, b_j}.
* Valid iff:
  - the ten vertices are distinct;
  - u ≁ V(a_j) and v ≁ V(b_j).
* Parameters: UB(i) = 48iM₁⁴ and LB(i) = M₄² − X′_max.

In both phases every excluded configuration is one of:
* a chosen pair lies in a loop or multi-edge: at most (2B_L + 4B_{L2} + 4B_D + 6B_T + 8B₄)·d³ choices
  per remaining factor;
* a coincidence of vertices: O(d) per remaining factor;
* a forbidden adjacency: O(d²) per remaining factor.

Relative to the free factor M₁ (or n·d⁴ for a star), each is O((B_D + d²)/M₁) = O(d/n). So
deterministically, 1 − f/UB = O(d/n) and 1 − LB/b = O(d/n), for d ≤ n/C₀.

#### Survival lemmas (proved)

Write f̄(i) and b̄(i) for averages over a uniform P ∈ S_i.

**Lemma S1 (single-class phases).** Let a phase have strata S₀, …, S_m, ρ = 1 and class-A
switchings S_{i+1} → S_i, and let it start uniform on Φ = ∪S_i. Then for every J ≤ m,

  P(phase succeeds) ≥ (|S_J|/|Φ|)·Π_{j<J} (f̄(j+1)/UB(j+1))·(LB(j)/b̄(j)).

*Proof.*
* Their Remark after Lemma `equalised` gives σ(j) = 1/|Φ| + σ(j+1)·LB(j)/UB(j+1)
  ≥ σ(j+1)·LB(j)/UB(j+1), and σ(J) ≥ 1/|Φ|.
* Double-counting switchings between S_{j+1} and S_j gives |S_j|·b̄(j) = |S_{j+1}|·f̄(j+1).
* Every P ∈ S₀ is reached at most once, so success = |S₀|σ(0)
  ≥ |S_J|σ(J)·Π_{j<J} (|S_j|/|S_{j+1}|)·LB(j)/UB(j+1), which is the claim. ∎

**Lemma S3 (phase 3 with cycling).** With x_j = σ(j)|Φ₁|, ε = 1 − ρ_I and
β_j = (1−ε)·LB_B(j)/UB_I(j) < 1, for every J ≤ i₁,

  P(phase 3 succeeds) ≥ (|S_J|/|Φ₁|)·Π_{j<J} (1−ε)·(LB_A(j)/b̄_A(j))·(f̄_{IA}(j+1)/UB_I(j+1))/(1 − β_j).

Moreover, f̄_{IA}/UB_I ≥ 1 − δ_f − φ_B, where:
* δ_f(i) = E(1 − f_I/UB_I);
* φ_B = f̄_{IB}/UB_I;
* φ_B − β_j ≤ (b̄_B(j) − LB_B(j))/UB_I(j) + ε.

*Proof.*
* (recx), as read off their display, is x_j(1 − β_j) = 1 + x_{j+1}(1−ε)·LB_A(j)/UB_I(j+1). Hence
  x_j ≥ x_{j+1}(1−ε)·LB_A(j)/((1−β_j)·UB_I(j+1)).
* The paper proves LB_B < UB_I, so 1 − β_j > 0.
* Success = |S₀|x₀/|Φ₁|. Combine with |S_j|·b̄_A(j) = |S_{j+1}|·f̄_{IA}(j+1) (class-A double counting)
  and x_J ≥ 1.
* For φ_B: type-I class-B switchings map S_j to S_j, so double counting inside S_j gives
  f̄_{IB} = b̄_{IB} ≤ b̄_B. Hence φ_B − β_j ≤ (b̄_B − (1−ε)·LB_B)/UB_I. ∎

#### Per-stratum averages in the range d ≤ C√n(log n)^{1/4} (audit, §9.1–9.2)

* **Phases 0a, 0b, 1, 2.** Deterministically, 1 − f/UB = O(d/n) and 1 − LB/b = O(d/n) per
  stratum:
  - phase 1: their bounds (4i₁ + 8B_D + …)/M₁ and 4(3i₁ + 6B_D + …)/((d−1)n);
  - phase 2: 6(2B_D + …)/M₁ and 8d²(6B_D + …)/M₃;
  - phase 0: above.
  The number of strata is B_{L2}, B₄ = O(log n), B_L = O(d), and B_T = O(log n + d³/n).
* **Phase 3.** Their Lemmas `drejf` and `drejb` and Lemma 9 give, per stratum:
  - δ_f(i) = O(1/n + d²/n²);
  - (b̄_A − LB_A)/LB_A = O((d⁶ + M₂d²)/M₂²) = O(1/n + d²/n²);
  - (b̄_B − LB_B)/UB_I = O(id⁴/(iM₁²)) = O(d²/n²);
  - ε = O(d²/n²).
  Each of these uses only i ≤ i₁ = O(d²) and d ≤ n/C₀ (§9.3 audit of their lines 966–1105).

#### Proof of Theorem PC-b

* *Initial acceptance.* By Markov's inequality as in PC-a, plus
  E[loops of multiplicity ≥ 3] = O(d³/n²) and E[edges of multiplicity ≥ 5] = O(d⁵/n³), we get
  P(A′) ≥ 1 − 1/1.99 − 1/8 − 1/10 − 1/20 − 1/20 − o(1) ≥ 0.17.
* *Phase survival.* Each phase starts uniform on its Φ (their uniformity lemmas and Lemma
  `l:equalised`). Choose J to be the largest stratum, so |S_J|/|Φ| ≥ 1/(m+1). Using
  1 − x ≥ e^{−2x} for x ≤ ½, Lemmas S1 and S3 with the averages above give:
  - phase 0: ≥ exp(−O(d·log n/n))/O(log n);
  - phase 1: ≥ exp(−O(d²/n))/O(d);
  - phase 2: ≥ exp(−O(d·B_T/n))/O(B_T), where d·B_T/n = O(d⁴/n² + d log n/n);
  - phase 3: ≥ exp(−O(i₁·(1/n + d²/n²)))/O(d²) = exp(−O(d²/n + d⁴/n²))/O(d²).
* *Total.* Hence P(a run outputs) ≥ n^{−O(1)}·exp(−K₀(d²/n + d⁴/n²)). For d ≤ C√n(log n)^{1/4}
  we have d⁴/n² ≤ C⁴ log n and d²/n ≤ C²√(log n), so this is ≥ n^{−O(1) − K₀C⁴ − o(1)}.
* *Cost of a run.* A run costs poly(n): every f(P) and b(P′) can be computed by brute force in
  O(n³d⁸) time, and there are O(d² + log n) steps.
* *Correctness.* Exactness is their Theorem 1 argument, which needs only the parameter
  conditions (§9.1), together with the single-class uniformity lemma for phases 0a and 0b. ∎

*Limits of the method.* The bound is driven by the d⁴/n² term, which is ε, i.e. booster
switchings, times the i₁ ≈ d²/4 strata. The argument gives no improvement past
d = √n·(log n)^{1/4}. Going to d = n^{1/2+δ} would need the total loss Σ over the ≈ d²/4 strata to be O(log n), i.e.
per-stratum losses O(log n/d²) = O(n^{−1−2δ}·log n), far below the d²/n² = n^{2δ−1} of booster
switchings. That needs a genuinely different switching design, not a re-analysis.

*Remaining before claiming PC-b as final.*
1. (Partly done, §9.4.) Implement REG⁺ (or at least the framework with phases 0–3) and test exact uniformity at tiny
   n in the harness. At tiny n the paper's UB/LB formulas are negative, so use exact max f and
   min b computed by enumeration. This tests the uniformity mechanism, including Lemma S3's
   cycling phase.
2. (Done.) Re-read their Lemma `1edge` and Lemma `2double` proofs in the i₁ > n regime.
   - The subsidiary switchings need pairs that excommunicate the exposed set. The excluded
     choices are pairs in double edges (≤ 4i = O(d²) points, a fraction O(d/n) of M₁) and pairs
     near the O(1) exposed vertices (O(d²) points).
   - So Θ(M₁²) and Θ(M₂²), Ω(M₂⁴) hold for d ≤ n/C.
   - The producing counts are ≤ 1, O(i) and O(i²) by labelling, with no use of i = o(n).
   - The conclusions O(d²/n²) (for i ≤ i₁ = O(d²)) and O(i²/n) hold verbatim.

### 9.4 Exact uniformity check of the framework (harness)

`regsamp/reg_framework.py` implements phase 1 (type L) and phase 3 (type I d-switchings, classes A
and B) of REG on all pairings for tiny n, with UB = max f and LB = min b computed by enumeration.
It solves each phase's absorbing chain exactly; there is no sampling.

Results (`experiments/reg_exact_check.py`, `results/reg_exact_check.txt`; d = 2):

| n | graphs | P(a run outputs) | relative spread of output law over graphs |
|---|---|---|---|
| 5 | 12 | 0.406 | 0 |
| 6 | 70 | 0.512 | 9e-16 |
| 7 | 465 | 0.518 | 2e-16 |

Exactly uniform, as the framework predicts. The test is
`tests/test_harness.py::test_reg_framework_exact_uniformity`.

Lemmas S1 and S3 checked against the exact phase-success probabilities
(`experiments/reg_survival_check.py`, `results/reg_survival_check.txt`): the bound holds in all six
cases, and is tight when the best J is 0.

*Limitations of the check.*
* At d = 2, LB_B = 0 in every stratum, so class-B (cycling) switchings are always b-rejected.
  The cycling branch of Lemma S3 (β_j > 0) is therefore not exercised.
* Type II switchings need d ≥ 4, and phase 0 needs d ≥ 4 and n ≥ 10. Neither is enumerable.
* So the phase-0 switchings and the booster branch rest on the general framework lemma
  (`l:equalised`), not on a direct check.

### 9.5 Exact check of the cycling framework and Lemma S3 (abstract instances)

`experiments/framework_abstract_check.py` builds random abstract switching systems. Strata
S₀, …, S_m have 2–5 states each, and there are three kinds of switching:
* type I class A: S_i → S_{i−1};
* type I class B: S_i → S_i (cycling);
* type II class B: S_i → S_{i+1} (boosters).

Every state gets at least one class-A and one class-B arrival, so LB_A, LB_B > 0 and both the
cycling and the booster branches are active. ρ is set by the Lemma 7 procedure: ρ_I = 1 − ε, x
from (recx) solved backwards, and ρ_II from (recrho), with ε the smallest value on a grid making
ρ_I + ρ_II ≤ 1. The chain is solved exactly.

Result over 400 instances (`results/framework_abstract_check.txt`):
* the expected visit counts are constant on every stratum, with relative spread ≤ 7.4e-16;
* the exit law is uniform;
* Lemma S3's lower bound holds in every instance (minimum success/bound = 1.067).

### 9.6 Phase 0: explicit bounds and proofs

Notation: M_k = n[d]_k. Let Π(P) be the set of points in loops or multi-edges. In A′ we have
|Π| ≤ π_max := 2B_L + 4B_{L2} + 4B_D + 6B_T + 8B₄. Phase-0 switchings use only single non-loop
pairs and create no defects, so every count other than the one being reduced is constant during
phase 0.

**Phase 0a** (stratum i = number of double loops).

*Forward.* Choose a double loop at v with labelled points p₁p₂ | p₃p₄ (8 labellings), and four
ordered pairs (a_j, b_j). Replace the loops and the {a_j, b_j} by {p_j, a_j}, {b₁, b₂} and
{b₃, b₄}. The switching is valid iff:
* the {a_j, b_j} are single non-loop pairs;
* the nine vertices v, A_j = V(a_j), B_j = V(b_j) are distinct;
* v ≁ A_j for each j;
* B₁ ≁ B₂ and B₃ ≁ B₄.

*Lemma P0a-1.* A valid switching maps S_i into S_{i−1} and leaves every other defect count
unchanged.

*Proof.* The double loop and four single edges are removed. The six edges added (vA_j, B₁B₂, B₃B₄)
join distinct vertices, are pairwise distinct (their endpoints are nine distinct vertices), and
were absent before. So no loop or multi-edge is created. ∎

*Reverse rule.* Choose a loop-free vertex v and ordered points p₁, …, p₄ ∈ v, with a_j = mate(p_j),
and ordered pairs (b₁, b₂), (b₃, b₄). The reverse switching undoes a valid forward switching iff:
* each p_j a_j is a single non-loop pair;
* the A_j are distinct;
* {b₁b₂} and {b₃b₄} are single non-loop pairs;
* all nine vertices are distinct;
* A_j ≁ B_j for each j.

Mirroring the conditions shows that forward and reverse switchings are inverse bijections. This
is checked computationally on random pairings (`experiments/phase0_check.py`). The condition "v is
loop-free" is needed because a loop at v would become a triple loop, which is excluded from A′.

*Lemma P0a-2.* f(P) ≤ UB(i) = 8iM₁⁴, and for every P′ ∈ S_{i−1},

  b(P′) ≥ LB := M₄M₁² − [4π_max d³M₁² + 2π_max M₄M₁ + 36dM₄M₁ + 4d²M₄M₁ + B_L d⁴M₁²].

*Proof.* There are at most M₄M₁² reverse labellings. Subtract a union bound over the failure
modes:
* a star pair is defective: ≤ 4π_max d³M₁²;
* a b-pair is defective: ≤ 2π_max M₄M₁;
* a vertex coincidence involving a b-pair: ≤ 36 positions × d points × M₄M₁;
* A_j ~ B_j: ≤ 4·d²·M₄M₁, since b_j is one of ≤ d² points of the neighbours of A_j;
* v carries a loop: ≤ B_L·d⁴·M₁².
Coincident A_j's give a multi-edge at v and are already counted in the first case. ∎

For d ≤ n/C₀, each subtracted term is O(d/n)·M₄M₁², using π_max = O(d²), B_L = O(d), M₄ ≥ n(d−3)⁴.
Likewise UB − f(P) ≤ 8iM₁³(4π_max + 36d + 6d²), so 1 − f/UB = O(d/n). Hence each phase-0a
stratum costs a factor 1 − O(d/n) in Lemma S1.

**Phase 0b** (stratum i = number of quadruple edges).

*Forward.* Choose a quadruple edge uv with labelled pairs (u_k, v_k) (48 labellings) and four
ordered single pairs (a_j, b_j). Replace them by {u_j, a_j} and {v_j, b_j}. The switching is valid iff:
* the ten vertices are distinct;
* u ≁ A_j and v ≁ B_j for each j.

The edge uv has multiplicity exactly 4, because multiplicity ≥ 5 is excluded from A′. So the
image has u ≁ v, one fewer quadruple edge, and no new defect (Lemma P0b-1, same proof).

*Reverse rule.* Ordered points u₁, …, u₄ ∈ u and v₁, …, v₄ ∈ v such that:
* all star pairs are single;
* the ten vertices are distinct;
* u ≁ v;
* A_j ≁ B_j.

*Lemma P0b-2.* UB = 48iM₁⁴, and LB = M₄² − M₄(8π_max d³ + 5d⁴ + 25d⁵). The proof is the same
union bound:
* defective star pair: ≤ 8π_max d³M₄;
* v coinciding with one of the five u-side vertices: ≤ 5d⁴M₄;
* B_j coinciding with a u-side vertex: ≤ 20d⁵M₄;
* u ~ v: ≤ d⁵M₄;
* A_j ~ B_j: ≤ 4d⁵M₄, where b_j is one of ≤ d² points of neighbours of A_j, and v is then
  determined up to d³ further choices.

Again 1 − LB/b and 1 − f/UB are O(d/n).

Checks (`experiments/phase0_check.py`, `experiments/phase0b_check.py`, `results/phase0_check.txt`):
* *Phase 0a*, exhaustive forward enumeration on random pairings at n = 10, d = 5:
  - images in S_{i−1}, other counts unchanged;
  - every forward switching counted by the reverse rule;
  - reverse choices map back to valid forward switchings.
* *Phase 0b*, 200 random valid forward switchings at n = 12, d = 4: images correct, reverse valid,
  and b(Q) computed exactly.
* The LB formulas are vacuous at these n, so the asymptotic inequality b ≥ LB rests on the union
  bounds above.

## 10. Further obstructions (iteration 5)

**Route 5 (PDC): blocked.** DeSalvo–Zhao, [arXiv:1507.00070](https://arxiv.org/abs/1507.00070):
* Algorithm 1 is exact, but it samples *nonnegative integer* tables. Their Remark 2.2 says the
  bit-by-bit scheme is not equivalent to sampling binary tables.
* Each bit decision needs counts Σ(r, c, O) of tables with prescribed parities. Polynomial time
  is claimed only assuming Conjecture 2.6 (fast computation of the leading bits of Σ).
* DeSalvo, [arXiv:2612.00437](https://arxiv.org/abs/2612.00437), computes Σ exactly in
  O(mn·2^{mn} + C(n+2,2)^m·C(m+2,2)^{n−1}·log M) time, which is exponential in mn.
* There is no binary or symmetric version, and the core counting problem is as hard as our own.

**Matching gadgets + Bregman (route 4 via Huber): blocked as a family.**
* Two natural gadgets turn 0-1 matrices with given margins into perfect matchings with uniform
  multiplicity:
  - Tutte's gadget (§3);
  - the bipartite "cell" gadget, with row slots — x_ij — y_ij — column slots and multiplicity
    Π r_i!·Π c_j!.
* Both give Bregman bounds overcounting d-regular bipartite graphs by e^{Θ(n²)}: the log-ratio is
  245, 1331, 7043, 35882, 176380 for n = 20, …, 320 with d = n/2, identical for both gadgets.
* *Reason.* The gadget has Θ(n²) left vertices of degree Θ(n) but only Θ(n·d) "free" choices, so
  Bregman's per-vertex factor (r!)^{1/r} ≈ r/e overcounts by a constant per cell. Any gadget with
  Θ(n²) cell vertices of bounded "excess" degree has this defect.

**Route 1 beyond √n(log n)^{1/4}: where exactly it stops (corrected).** Per stratum, phase 3
loses:

* *Vertex coincidences* ((a) in f, (b)/(c) "shared vertex" in b_A): Θ(1/n) in the paper's crude
  bounds, but **not intrinsic**.
  - Given i, the number of non-distinct choices is a fixed function of Σ_w s_w², where
    s_w = d − 2k_w is the number of single-edge points at w and Σ_w k_w = 2i.
  - Σ_w s_w² = nd² − 8di + 4Σ_w k_w², and only Σ_w k_w² ∈ [2i, 2i + O(i²/n)] varies.
  - So a sharper UB_I(i) that subtracts the deterministic part (and similarly for LB_A) cuts this
    loss to O(1/n² + d²/n³) per stratum. That removes the e^{−d²/n} factor.
* *Adjacency coincidences* (f-rejection (b2), (c); b-rejection (d), (e)): Θ(d²/n²) per stratum.
  - They count short cycles through a double edge (u₁ ~ u₃ and v₁ ~ v₃ with u₃v₃ the chosen pair,
    i.e. a 4-cycle).
  - Their minimum over S_i can be 0 while their mean is Θ(d²/n²), so no deterministic UB or LB
    absorbs them.
  - Over i₁ ≈ d²/4 strata this gives e^{−Θ(d⁴/n²)}. This is the true barrier of the one-layer
    scheme, and it matches PC-b's (log n)^{1/4}.
* *t-rejection*: removable (choose ρ_I(j) = 1 − ρ_II(j) and solve (recx)–(recrho) backwards from
  i₁, with ρ_II(i₁) = 0).

**Route 1′ (heuristic programme, not proved).**
* Make the Θ(d²/n²) coincidence configurations valid switchings of a new class, with boosters that
  create them.
* Heuristically, each extra layer multiplies the residual per-stratum loss by another factor
  ≈ d²/n². That is the same mechanism by which the McKay–Wormald scheme (d = O(n^{1/3})) became
  Gao–Wormald (d = o(√n)).
* With k layers the loss would be ≈ (d²/n²)^k per stratum against ≈ d² strata. Polynomial time
  needs (d²/n²)^k·d² = O(log n), i.e. d ≲ n^{k/(k+1)}:
  - k = 1 gives √n, which is PC-b;
  - k = 2 gives n^{2/3};
  - the exponent tends to 1 as k grows.
* Each layer is a paper-scale design-and-analysis task (new switching classes, a multi-dimensional
  ρ system, b-counts by inclusion–exclusion). The first target would be k = 2: switchings that
  create two new double edges (4-cycle through a double edge), plus a type III booster.

**Inventory of the genuine Θ(d²/n²) loss terms (targets for a second layer).** "Genuine" means
the count fluctuates across S_i, with its minimum far below its mean, so no deterministic bound
absorbs it.

| Source | Configuration | Mean per stratum (relative) | Minimum over S_i |
|---|---|---|---|
| f-rejection (b2) | chosen pair u₃v₃ closes a 4-cycle u₁u₃v₃v₁ with the double edge (Lemma `1edge`) | Θ(d²/n²) | 0 |
| f-rejection (c) | u₁ already joined to u₂ by a double edge, so a triple would be created; driven by Σ_w k_w² − 2i | Θ(i/n²) = Θ(d²/n²) | 0, when doubles are vertex-disjoint |
| b_A (d), (e) | reverse 2-paths with u_i ~ v_i for two i, or containing a double edge and an adjacency | Θ(d²/n²) | — |
| b_B | the worst-case subtraction 16id(8id + 3d³) in LB_B against its mean | Θ(d²/n²) | can be ≈ the worst case |
| boosters | ρ_II ≈ i/n², harmless once the t-rejection is removed | — | — |

The vertex-coincidence terms and the leading parts of (b1), b_A(b), b_A(c) are deterministic given
i, up to O(i²/n) corrections, and are absorbed by sharper UB and LB.

**Dense end via degree-correcting switchings from G(n,p): blocked (heuristic count).**
* Start from G(n, d/(n−1)), which is uniform given its degree sequence. Switch away degree
  deviations by moving an edge end from a vertex of excess degree to one of deficit degree.
* The defects number Θ(n^{3/2}), the total deviation, so polynomial time needs per-step losses
  O(log n/n^{3/2}).
* But the forward count f(P) = Σ_{h excess} Σ_{l deficit} |N(h) ∖ N[l]| fluctuates by a relative
  Θ(1/n) across graphs with the same degree sequence, through codegree fluctuations. That gives
  survival e^{−Θ(√n)}.
* Same diagnosis as route 1: one layer of switchings tolerates about (relative fluctuation)^{−1}
  steps, and the dense end has far more defects than that.

## 11. State of the goal after iteration 5

* **Best partial-credit result proved:** Theorem PC-b. REG⁺ is an exact uniform sampler with
  expected polynomial running time for all d ≤ C√n·(log n)^{1/4}. This goes beyond the previous
  d = o(√n) by a (log n)^{1/4} factor, with constants depending on C.
  Its framework is checked exactly at tiny n (§9.4).
* **Routes and their status:**
  - (1) Switchings: done to √n(log n)^{1/4}. Beyond needs route 1′: k-layer switching hierarchies, heuristically reaching n^{k/(k+1)} (§10).
  - (2) CFTP: the naive bounding chain provably fails (O2). An informative bounding chain is
    open.
  - (3)/(4) Self-reducible bound: product bounds, Shearer, and every matching gadget with Bregman
    fail by n^{Θ(n)} or more. Route H (a max-entropy/local-CLT bound) is open at its core:
    uniform one-step super-additivity (§7).
  - (5) PDC: blocked (§10).
* Not every route is blocked, so the goal is not finished. The open, potentially full-range
  routes are H (dense end) and 1′ (from the sparse end).

## 12. Route H′: self-reducible bound on a typical domain, exact fallback outside (plan)

Lemma ES needs U to be super-additive only at the nodes where it is used, and
U(x) ≥ Σ_y U(y) can mix two kinds of children. Split the tree (bipartite warm-up, rows revealed
one at a time) into:

* *Typical states* T: at most n/log n columns with p_j = c_j/m′ ∈ {0, 1}; the column-sum spread
  satisfies Σ_j (c_j − c̄)² ≤ K·n·m′; and m′ ≥ m₀ = ⌈log n⌉. Here U = Π_j C(m′, c_j)·F(m′, c), with
  F an explicit local-CLT formula.
* *Atypical states and the end game* (m′ < m₀): U = the exact number of completions, computed by
  the Miller–Harrison column DP ([arXiv:1301.6635](https://arxiv.org/abs/1301.6635)) in time
  n^{O(m′)} for m′ rows. This is polynomial when m′ = O(1). For m′ ≤ log n it is n^{O(log n)}, so
  the end game must be shortened to m₀ = O(1) or handled by another exact method.

Sampling a child of a typical node x:
* with probability U_typ-children/U(x), a typical child, chosen proportionally to U;
* with probability U_at(x)/U(x), the atypical branch, where U_at(x) is a cheap upper bound on the
  atypical children's exact counts;
* otherwise restart.

The expected cost of the atypical branch is P(enter)·(exact-count cost). It is polynomial if
U_at(x)/U(x) ≤ e^{−Ω(n log n)} whenever the counting cost is e^{O(n log n)}.

**What must be proved.**
1. *Typical one-step inequality.* For x ∈ T,
   E_{S∼Bern(p)}[1{|S| = d}·F(m′−1, c − 1_S)] ≤ (1 + η_{m′})·F(m′, c) − (atypical mass), with
   Σ_{m′} η_{m′} = O(log n).
   - Candidate: the multivariate local CLT for R = Σ_j X_j, where X_j is a uniform c_j-subset of
     the m′ rows. That gives F(m′, c) ≈ √m′·(2π s m′/(m′−1))^{−(m′−1)/2}·exp(κ(c)), with
     s = Σ_j p_j(1−p_j) and κ a spread correction, the analogue of the Canfield–Greenhill–McKay
     exponential factor.
   - Since s′ fluctuates with S, the inequality is a second-order (Edgeworth) statement. The
     O(1/n)-per-row terms must cancel exactly, which fixes κ, and the remainder must be
     O(n^{−1−c}) per row, or O(1/n) with a summable constant.
2. *Atypical mass.* Under U-proportional sampling, the probability of ever leaving T is
   ≤ e^{−Ω(n log n)}. This needs large-deviation bounds for the column process.
3. *End game.* m₀ = O(1) rows remain, or an exact method for m′ ≤ log n rows that is polynomial
   in n.
4. *Graphs (symmetric case).* Redo with vertex-by-vertex rows, and independent pairs as the
   reference measure.

**Status.** Plan only. Item 1 is the analytic core. It is a quantitative local CLT with an
explicit, uniform error term along a Markov chain of margins. Items 2 and 3 are standard in
principle but need care. Nothing is proved yet.

**Lemma H′-1 (what an enumeration theorem gives; proved).** Let F be an explicit formula with
|F(x)/N(x) − 1| ≤ δ ≤ 1/10 at every state x of an r-step self-reduction tree, where N(x) is the
exact number of completions. Then U(x) = F(x)·(1+3δ)^{r(x)} is super-additive, where r(x) is the
number of remaining steps, and U(root)/N(root) ≤ (1+δ)(1+3δ)^r ≤ e^{4δr}.

*Proof.* Write r = r(x). Then
Σ_y U(y) = (1+3δ)^{r−1}·Σ_y F(y) ≤ (1+3δ)^{r−1}(1+δ)·Σ_y N(y) = (1+3δ)^{r−1}(1+δ)·N(x)
≤ (1+3δ)^{r−1}·(1+δ)/(1−δ)·F(x) ≤ (1+3δ)^r·F(x). ∎

So a polynomial-time exact sampler follows from an explicit F with δ = O(log n/r), i.e.
O(log n/n) for row-by-row reduction.

**Obstruction for H′ via existing asymptotic enumeration (precise).**
* Canfield–Greenhill–McKay, dense 0-1 matrices ([math/0606496](https://arxiv.org/abs/math/0606496),
  Theorem 1): relative error O(n^{−b}) with a + b < ½, so b < ½, with non-explicit constants.
* Liebenau–Wormald, graphs by degree sequence
  ([1702.08373](https://arxiv.org/abs/1702.08373), Theorem 1.4): relative error
  O(log²n/√n + d^{5α−3}) with 1/2 < α < 3/5, non-explicit constants, and μ ≤ μ₀ small.
* Both give δ ≈ n^{−1/2}, hence overcount e^{Θ(√n)} by Lemma H′-1. The non-explicit constants also
  mean U cannot even be written down.
* What would suffice: an asymptotic expansion carried to second order, including the 1/n
  corrections, with an explicit remainder O(n^{−1−c}). It must hold uniformly over all residual
  margins reachable on a typical domain (row-sum deviations up to ~√(n log n), all densities in
  [δ₀, 1−δ₀]). No such result is known to me. Producing one is a substantial analytic project
  (saddle-point integral with explicit third and fourth cumulant bounds).
* A way to reduce the required accuracy: reveal blocks of k rows per step, so r = n/k and the
  needed δ is O(k log n/n). But then each step must sample a k-row block in proportion to F,
  which is itself an exact-sampling problem on a k × n slab. With k = n^{1−b}, that slab is
  nearly as hard as the original. Open.

## 13. Route 1′, second layer: design sketch (in progress)

Goal: cut phase-3 per-stratum losses from Θ(d²/n²) to Θ((d²/n²)²), which would reach
d = n^{2/3−o(1)} heuristically.

**Option A: refine the strata.** Stratify phase 3 by (i, q), where i is the number of double
edges and q the number of *double-adjacent pairs*, i.e. vertices incident to two double edges,
counted as Σ_w C(k_w, 2).
* Term (c) of the f-count, triple creation, is then 4·(number of labelled choices with u₁ or v₁
  in a double-adjacent pair)·M₁, which is a deterministic function of (i, q) up to O(i·d·q/n).
  So (c) is absorbed into UB(i, q).
* The d-switching changes q by O(1) per step. The transitions (i, q) → (i−1, q + δ),
  δ ∈ {−2, …, +2}, give a 2-D equalising system of the GW kind; their Lemma `l:equalised` is
  stated for arbitrary strata.
* The 4-cycle term (b2) needs a further statistic c₄ = the number of 4-cycles through a double
  edge, or a new switching class C that makes those choices valid (net +1 double) plus a type III
  booster that makes the class-C targets reachable.

**Option B: new classes (the GW pattern).**
* Class C (the d-switching creates two new doubles): S_i → S_{i+1}.
* Class T (creates a triple edge): needs states with triples in phase 3, so 2-D strata (i, t).
* Each new class needs a booster whose b-count lower bound is Θ of the typical value.

**What has to be checked for either option.**
1. The new UB and LB have residual fluctuation O((d²/n²)²), relative, per stratum.
2. The equalising system has a solution with t-rejection O((d²/n²)²).
3. Lemma S3 generalises to 2-D strata: the survival is a product over a monotone path of strata,
   with the same double-counting identities.

Items 1–2 are not done. Item 3 is done (Lemma S3*, below).

**Lemma S3\* (level-aggregated survival bound for strata of any dimension; proved).**

*Setting.* A phase of the GW framework has strata s with a level ℓ(s) ∈ {0, …, m}; level 0 is
the exit. For each switching type τ and stratum s there are UB_τ(s) labelled slots and a
probability ρ_τ(s). Each class α changes the level by −1 (class A), 0 (class B: self or lateral),
or +1 (boosters). The parameters solve GW's (equaliseclass) and (sigmasGen), so σ is constant on
strata (GW Lemma `l:equalised`) and σ(s) = 1/|Φ| + Σ_α q_α(s)·LB_α(s). Here q_α(s) equals
σ(s′)ρ_τ(s′)/UB_τ(s′) for *every* source (s′, τ) of class-α arrivals into s.

*Statement.* Define, with bars denoting averages over a uniform element of the stratum:
* W_k = Σ_{ℓ(s)=k} |S_s|·σ(s);
* a_k = min_{ℓ(s)=k} Σ_τ ρ_τ(s)·f̄_{τ,A}(s)/UB_τ(s), the valid class-A share of slots;
* g_k = min_{ℓ(s)=k} LB_A(s)/b̄_A(s);
* c_k = min_{ℓ(s)=k} [LB_B(s)/b̄_B(s)] · min_{ℓ(s)=k} [Σ_τ ρ_τ(s)·f̄_{τ,B}(s)/UB_τ(s)], counting
  only same-level class-B targets.

Then c_k < 1 and W_k ≥ g_k·a_{k+1}·W_{k+1}/(1 − c_k). Hence, for every J,

  P(phase succeeds) = W₀ ≥ (|L_J|/|Φ|)·Π_{k<J} g_k·a_{k+1}/(1 − c_k),

where L_J is the union of the level-J strata.

*Proof.*
* Start from σ(s) ≥ q_A(s)·LB_A(s) + q_B(s)·LB_B(s), multiplied by |S_s|.
* *Class A.* Double-count class-A switchings into S_s: |S_s|·b̄_A(s) = Σ_{(s′,τ)} |S_{s′}|·f̄_{τ,A→s}(s′).
  With q_A(s) = σ(s′)ρ_τ(s′)/UB_τ(s′) for each source this gives
  |S_s|q_A(s)LB_A(s) ≥ g_k·Σ_{(s′,τ)} |S_{s′}|σ(s′)ρ_τ(s′)·f̄_{τ,A→s}(s′)/UB_τ(s′).
  All class-A targets of a level-(k+1) stratum are at level k, so Σ_{ℓ(s)=k} f̄_{τ,A→s}(s′) = f̄_{τ,A}(s′),
  and the sum over the level is ≥ g_k·a_{k+1}·W_{k+1}.
* *Class B.* The same double count, now keeping only same-level sources (the dropped sources
  contribute ≥ 0), gives Σ_{ℓ(s)=k} |S_s|q_B(s)LB_B(s) ≥ c_k·W_k.
* So W_k ≥ g_k·a_{k+1}·W_{k+1} + c_k·W_k.
* c_k ≤ min_s Σ_τ ρ_τ f̄_{τ,B}/UB_τ < 1 unless every slot is a valid class-B switching. In that
  case nothing ever leaves the level, and the claim is vacuous.
* Every exit element is visited at most once, so P(success) = W₀. Iterate down from J, using
  σ ≥ 1/|Φ| on level J. ∎

*Remarks.*
* In one dimension (GW phase 3), a/(1 − c) ≥ (1−ε)(1 − δ_f − φ_B)/(1 − (1−ε)φ_B(1 − θ)), with
  φ_B = f̄_{IB}/UB_I and θ = 1 − LB_B/b̄_B. The class-B share φ_B cancels up to φ_B·θ + ε, which is
  O(d²/n²), so S3\* reproduces S3's losses.
* For route 1′ (2-D strata (i, q) or (i, t)), the per-level loss is governed by the worst stratum in
  each level. It suffices that every stratum's residual fluctuations are O((d²/n²)²), plus
  t-rejection of the same order. That is item 3 of the second-layer checklist, now done.


*Check of S3\** (`experiments/framework_2d_check.py`, `results/framework_2d_check.txt`).
* Setup: 400 random abstract phases with up to 3 strata per level, a level-down class-A map, and a
  lateral class-B cycle. Exact solve.
* Visits are constant on strata (relative spread ≤ 1e-15), and S3\* holds in every instance
  (minimum success/bound = 1.02).
* A first version of the test let several source strata feed one class-A target, with ρ chosen
  freely. Visits were then *not* uniform (spread 0.75), as GW's equalising conditions predict.
  That observation is the next item.

**Obstruction for option A (refined strata), proved modulo the size of the spread.**
* Suppose class-A switchings from a level-(k+1) stratum can land in several level-k strata, as
  with (i, q) → (i−1, q+δ), δ ∈ {−2, …, 2}. GW's (equaliseclass) needs σ(s′)ρ_A(s′)/UB_A(s′) to
  be equal for all sources s′ of each target. When the source–target graph within a level is
  connected, as it is for δ-shifts of q, this forces ρ_A(s′) = c_{k+1}·UB_A(s′)/σ(s′) for one
  constant per level.
* Since ρ_A ≤ 1, the t-rejection at s′ is at least 1 − ρ_A(s′) − ρ_B(s′). Its average over the level
  is at least the relative spread of UB_A/σ across the level, minus the share taken by ρ_B.
* For q (adjacent double edges), UB_A(i, q) varies across the typical q-range by a relative
  Θ(q·d·M₁/UB_A) = Θ(i/n²) = Θ(d²/n²), while σ(i, q) ≈ c·LB_A(i, q) varies only at lower order.
* So the triple-creation loss reappears as t-rejection of the same order Θ(d²/n²): refining the
  strata alone gains nothing.
* Option B (new switching classes with boosters that tune σ, the GW mechanism) is not affected by
  this argument and remains open.

**Option B: what the second layer needs, term by term (analysis; no obstruction found).**

Why the option-A argument does not apply. In GW's (equaliseclass), q_α(s) must be equal across
sources. In option A, ρ_A ∝ UB_A/σ and σ ≈ c·LB_A is fixed, so nothing absorbs the spread. In
option B, the boosters add arrivals that raise σ on exactly the deficient targets: a booster type
τ′ from S_{j−1} into S_j with rate ρ_{τ′} tunes q_B(j) = σ(j−1)ρ_{τ′}(j−1)/UB_{τ′}(j−1) (GW
(recrho)). So the freedom that option A lacks is present.

The second layer, for each genuine Θ(d²/n²) term of the §10 inventory:

| Term | New switching | Booster needed so that its target LB is Θ(typical) | Residual order |
|---|---|---|---|
| f (b2): 4-cycle through a double edge | class C: d-switching creating 2 doubles, S_i → S_{i+1} | type III: creates the "two doubles at the ends of a 2-path" pattern, from S_i | (d²/n²)² |
| f (c): triple creation | class T: into states with a triple edge; strata (i, t) with t ≤ 1 | type IV: creates a triple from a double, from (i, 0) to (i, 1)-type states; plus a phase-3′ switching removing the triple | (d²/n²)² |
| b_A (d), (e): adjacency coincidences in reverse 2-paths | — (LB-side) | arrivals from class C/T reversals raise min b_A | (d²/n²)² |
| b_B worst case | — | GW type II already; a second-order booster for 2-paths whose second edge is double | (d²/n²)² |

Each new booster has frequency ρ ≈ UB_booster/LB_target ≈ (d²/n²) per step. It never rejects,
because ρ_I = 1 − Σ ρ_boosters is chosen exactly, but it adds O(d²/n²) extra steps per step,
which is harmless. The new switchings' own coincidence losses are their relative share,
Θ(d²/n²), times their internal coincidence rate, Θ(d²/n²).

Remaining checks, each a GW-scale computation:
1. Explicit UB and LB for classes C and T and boosters III and IV.
2. A proof that every target in every stratum is reached by some booster with LB = Θ(typical b).
3. Solvability of the multi-class (recx)-type system with ρ ∈ [0, 1].
4. Then Lemma S3\* with per-level loss O((d²/n²)² + 1/n²), which gives polynomial time up to
   d ≈ n^{2/3}/polylog.

Status: open. No obstruction found.

**Option B refined (iteration 8).**

* *Class C = the 4-cycle-closing d-switching (case (b2)).* Before the switching, u₁ ~ u₃ and
  v₁ ~ v₃ by single edges. After it, u₁u₃ and v₁v₃ are double, u₁ ≁ v₁, and S_i → S_{i+1}.
  - *Reverse rule.* Choose a labelled pair of the double edge u₁u₃ and a labelled pair of the
    double edge v₁v₃, the two doubles vertex-disjoint, and single pairs u₁u₂ and v₁v₂. The rule
    is valid iff the six vertices are distinct, u₁ ≁ v₁, u₂ ≁ v₂ and u₃ ≁ v₃.
  - *Lower bound, sketch.* Each double edge shares a vertex with at most d − 2 other doubles, so
    every P ∈ S_j has at least j(j − d) ordered pairs of vertex-disjoint doubles. The remaining
    choices ((d−2)² single pairs) lose a fraction O(d/n) to the adjacency and coincidence
    exclusions. Hence LB_C(j) ≥ b̄_C(j)·(1 − O(d/j + d/n)) for j > 2d. **No booster is needed.**
    Strata j ≤ 2d are O(d) in number, and class C can be disabled there at cost O(d·d²/n²).
  - **CORRECTION (iteration 9): the "no booster" claim is wrong.** LB_C(j) is a minimum over
    *all* P ∈ S_j. Take a pairing whose double edges are clustered inside a set of O(d)
    vertices. Then u₁ ~ v₁ or u₃ ~ v₃ for almost every disjoint pair (D₁, D₂), so b_C(P) can be
    close to 0, and LB_C(j) ≈ 0. A booster creating the class-C target pattern from S_{j−1} is
    needed after all. (Exact b_C on random pairings, n = 60, d = 12: b_C/(16 i²(d−2)²) ≈ 0.37–0.45,
    and the crude LB formula is vacuous at that size; `results/classC_check.txt`.)
  - **Second issue.** Class-C moves go *up* a level. Lemma S3\* drops upward arrivals, so it
    cannot credit class C with the mass it saves: in S3\*, a class-C slot counts against a_k
    exactly like an f-rejection. A survival lemma that credits upward-and-back flows is needed,
    for example one that tracks the exact (recx)-type system with up-moves, as GW do for type II,
    but at full strength rather than as an O(d²/n²) nuisance.
  - *Class (b1)* (two new doubles at u₁) stays invalid. Its f-count's leading part is a
    deterministic function of degrees and is absorbed into UB. The residual is O(d²/n²)·O(d/n).
* *Class T (triple creation, f-term (c)).*
  - Strata (i, t) with t ∈ {0, 1}. Class T maps (i, 0) → (i−2, 1). A triple-removal switching
    maps (i, 1) → (i, 0), with GW phase-2 type T counts.
  - Each (target, class) pair has a unique source stratum, so the option-A obstruction does not
    arise. Uniformity follows from GW Lemma `l:equalised` with per-class constants. Lemma S3\*
    applies with levels ℓ = i + 2t.
* *b-side residuals (b_A terms (d), (e)).*
  - These reverse configurations have u_i ~ v_i in the target. They correspond to forward
    d-switchings that use a pair taken from a double edge, which GW forbid.
  - Admitting such forward switchings as a new **class D** (net −2 doubles) turns the deficient
    reverse configurations into counted arrivals. That would cut the residual to second order,
    at the price of D's own coincidence terms, which are again of share d²/n².
* *Net effect, if all three are carried out:* per-level loss O((d²/n²)² + d/n² + 1/n²), which
  gives polynomial time for d ≤ n^{2/3}/polylog(n) with the same survival machinery (S3\*).
  Everything here is a sketch: the explicit UB/LB for C, T and D, the deterministic absorption of
  (b1), and the proof that the residuals are second order all remain to be written and checked.

**Lemma S4 (survival bound crediting up-moves; proved).**

*Setting.* A 1-D phase of the GW framework with type-I switchings of three classes:
* A: S_{j+1} → S_j;
* B: S_j → S_j;
* C: S_{j−1} → S_j, the up-move.

ρ_I(j) = ρ is fixed. Each (target, class) pair has a single source stratum, so (equaliseclass)
holds. Visits then satisfy x_j = σ(j)|Φ|, with

  x_j(1 − β_j) = 1 + a′_j·x_{j+1} + c′_j·x_{j−1}  (j ≥ 1),  x₀ = 1 + a′₀·x₁,

where a′_j = ρ·LB_A(j)/UB(j+1), β_j = ρ·LB_B(j)/UB(j) and c′_j = ρ·LB_C(j)/UB(j−1). Put y_j = |S_j|·x_j
and

  α_j = ρ·(LB_A(j)/b̄_A(j))·(f̄_A(j+1)/UB(j+1)),  γ_j = ρ·(LB_C(j)/b̄_C(j))·(f̄_C(j−1)/UB(j−1)).

Define θ₀ = α₀ and θ_j = α_j/(1 − β_j − γ_jθ_{j−1}), as long as the denominators are positive.

*Statement.* y_j ≥ θ_j·y_{j+1} for all j < J. Hence P(success) = y₀/|Φ| ≥ (|S_J|/|Φ|)·Π_{j<J} θ_j.

*Proof.*
* By the double counts |S_j|·b̄_A(j) = |S_{j+1}|·f̄_A(j+1) and |S_j|·b̄_C(j) = |S_{j−1}|·f̄_C(j−1),
  we get |S_j|a′_j x_{j+1} = α_j y_{j+1} and |S_j|c′_j x_{j−1} = γ_j y_{j−1}.
* Base case: y₀ ≥ α₀y₁.
* Step: y_j(1−β_j) ≥ α_j y_{j+1} + γ_j y_{j−1} ≥ α_j y_{j+1} + γ_jθ_{j−1}·y_j, using the induction
  hypothesis y_{j−1} ≥ θ_{j−1}y_j. Rearrange.
* Finally x_J ≥ 1. ∎

*Why this is the right credit.* α_j loses the class-C share φ_C(j+1) = f̄_C(j+1)/UB(j+1), and
γ_jθ_{j−1} returns ≈ φ_C(j−1)·(LB_C(j)/b̄_C(j)). Over consecutive levels the class-C shares
telescope, so the net loss is ≈ Σ_j φ_C(j)·(1 − LB_C(j+1)/b̄_C(j+1)) plus boundary terms. That is
(share of class C) × (class-C b-deficiency), which is second order once boosters make LB_C close
to b̄_C. This is the credit that Lemma S3\* could not give (iteration 9).

*Check* (`experiments/framework_upmoves_check.py`, `results/framework_upmoves_check.txt`): 400
random phases with classes A, B and C, solved exactly.
* Visits are uniform (spread ≤ 7e-16).
* S4 holds in every instance.
* Started from the top level J = m, S4 improves the up-move-blind bound by up to 1.52×
  (median 1.05).

**Class-C booster: the complementation principle (iteration 10, analysis).**

* *How GW's type II booster works.* It does not merely make LB_B positive. Its reverse
  configurations are exactly the class-B reverse configurations whose pair {1,5} lies in a double
  edge, the case type I cannot produce. So b_IB(P) + b_IIB(P) ≈ 16i(d−2)M₂ for every P ∈ S_i,
  nearly constant, and the deficiency (b̄_B − LB_B)/b̄_B is O(d/n) instead of Θ(1).
* *Without complementation, a booster does nothing.* Suppose a booster adds roughly constant b_III
  on top of a fluctuating b_IC. Then the class-C share grows by the factor (1 + b_III/b_IC) while the
  deficiency shrinks by the same factor, and in Lemma S4 the loss, (share) × (deficiency), is
  unchanged. Only complementation reduces the relative variation itself.
* *Applied to class C.* Take the reverse configurations (D₁ = u₁u₃ double, D₂ = v₁v₃ double,
  vertex-disjoint, labelled pairs, single pairs u₁u₂ and v₁v₂). Type I class C produces exactly
  those with u₁ ≁ v₁, u₂ ≁ v₂, u₃ ≁ v₃. Each failing condition corresponds to a forward switching
  of a different kind:
  - u₂ ~ v₂ in P′: the pre-image used a pair of a *double* edge u₂v₂ as a free pair. This is a
    lateral move S_j → S_j ("class D").
  - u₃ ~ v₃: the same, with the pair from a double edge.
  - u₁ ~ v₁: the pre-image had u₁v₁ as a *triple* edge, so it comes from a triple state
    (strata (i, t)).
  Admitting these as valid forward switchings makes the total count
  b_C^tot(P′) = #(ordered vertex-disjoint pairs of doubles, labelled) × (single points at u₁)
  × (single points at v₁). That still varies with the placement of the double edges:
  - typically, by O(q/j²) = O(1/n), where q = Σ_w C(k_w, 2);
  - in the worst case (clustered doubles), by O(d/j).
* *Why the worst case is acceptable.* In Lemma S4 the loss is (class-C share Θ(d²/n²)) ×
  (deficiency ≤ O(d/j + 1/n)), which is O(d/n² + d²/n³) per level for j ≳ d². Summed over d²
  levels this is O(d³/n² + d⁴/n³), fine for d ≤ n^{2/3}/polylog.
* *Consequence.* The second layer is the closure of the switching set under "use a pair from a
  double or triple edge as a free pair". That is GW's switchings plus classes C, D and T, with
  strata (i, t), t ≤ O(1), and no separate boosters: the complementary switchings play the
  booster role.
* *Still needed for a proof.* For each of the five or so switching kinds:
  - explicit UB and LB;
  - a proof that each class's total arrival count is nearly constant (relative variation
    O(d/j + 1/n));
  - solvability of the equalising system on (i, t);
  - the residual third-order terms.
  The survival lemmas S3\* and S4 cover the rest.

## 14. Structural explanation of the switching barrier near √n (iteration 17)

* *Doubles per vertex.* In the configuration model, the number of double edges is
  i ≈ (d−1)²/4, and the number k_w at a vertex is ≈ Poisson(λ) with λ = 2i/n ≈ d²/(2n).
  - For d ≪ √n (the McKay–Wormald / GW regime), double edges are vertex-disjoint whp, so
    q = Σ_w C(k_w, 2) = 0 typically.
  - For d ≫ √n, every vertex carries ≈ λ ≫ 1 doubles and q ≈ 2i²/n ≫ i.
* *Where q enters.* In every first-order (relative d²/n²) term of the f- and b-counts of a
  d-switching, q enters with a slope that no deterministic bound can absorb, because q ranges
  over [0, ≈ iλ] within a stratum. This holds on the f-side (triple creation) and on the b-side
  (the overlap through Σ_w k_w² = 2i + 2q in the count of all-single 2-paths).
* *Remedies tried, and why each fails* (notes/reg2_spec.md §7–§9):
  - complementation boosters affine in disjoint double pairs need frequency ≈ d²/(2n), so they
    fail for d > √(2n);
  - mixed-2-path boosters deliver class-B (lateral) arrivals, and merging A and B is infeasible;
  - (i, q)-strata hit the equalising obstruction (option A);
  - hard windows on q create edge strata with a Θ(1) deficit;
  - localising an edge booster needs exact-Δ types, which add Θ(1/d) fluctuation losses through
    the k-histogram;
  - forbidding double adjacency (q ≡ 0) costs e^{−Θ(d⁴/n)} in initial acceptance, or ≈ d⁴/n
    switching steps to remove adjacencies first.
* *Reading.* The √n·polylog barrier of switching-based exact samplers (PC-b) coincides with the
  onset of *vertex-sharing* among double edges. Going beyond it needs a way to handle the
  double-adjacency statistic q at first order. This is a sharper problem statement for route 1′
  than "more switching classes". It is not a proof that route 1′ is blocked: other designs (for
  example a different initial model with fewer doubles, or a phase structure that tracks the full
  k-histogram) are not excluded.

## 15. Route 2 variants without bounding chains (iteration 18)

* **Partial rejection sampling** (Guo–Jerrum–Liu; survey
  [arXiv:2106.07744](https://arxiv.org/abs/2106.07744)): blocked for degree constraints.
  - PRS resamples the variables of violated constraints, plus an unblocking boundary.
  - Here the variables are the C(n,2) pair indicators, and each degree constraint involves the
    n−1 pairs at a vertex. A violated degree constraint forces resampling of all pairs at that
    vertex. Those pairs touch every other vertex's constraint, so the resampling set spreads to
    everything after one round.
  - The method then reduces to plain rejection from the product measure G(n, p), whose acceptance
    probability is (2πλ(1−λ)n)^{−n/2}·e^{O(1)} (§3).
  - PRS's efficiency needs bounded-dependency constraints, which degree constraints are not.
* **Randomness recycler** (Fill–Huber,
  [arXiv:math/0009242](https://arxiv.org/abs/math/0009242); colorings
  [arXiv:2004.08716](https://arxiv.org/abs/2004.08716)): no application to degree-constrained
  structures found.
  - The method grows a partial configuration while keeping its law exact. The natural partial
    object here is a graph on a vertex subset with residual degrees. Extending it is the same
    self-reducible step as route H (§4, §12), which needs completion counts to relative accuracy
    O(log n/n).
  - So the recycler inherits route H′'s obstruction: no explicit enumeration with that accuracy
    is known (Lemma H′-1). Not independent of route H.

## 16. Route 1′: removing double adjacency first (phase 2.5), cost analysis (iteration 19)

*Design.*
* Insert a phase 2.5 before phase 3. It reduces q to 0 by d-switchings that remove a double edge
  at a vertex carrying ≥ 2 doubles.
* Phase 3 then runs on Φ₃ ∩ {q = 0}. Moves that would create a double adjacency are invalid.

*Phase 3 gains.*
* With q ≡ 0, Σ_w k_w² = 2i exactly. The q-slack (b-side) and the triple-creation term (f-side)
  vanish.
* The f-loss from invalid adjacency-creating moves has a leading part that is deterministic given
  i: the 2i double-vertices form a fixed-size set. It can be absorbed into UB, leaving a
  second-order residual.
* Remaining first-order terms: C4D, which needs class C, and tr A⁶, handled by Lemma Sp.

*Phase 2.5 costs.*
* Its number of steps is the initial q ≈ 2i₁²/n ≈ d⁴/(8n).
* Each step is a d-switching, so its own first-order losses are ≈ d²/n², unless phase 2.5 gets
  its own second layer.
* Total ≈ d⁶/n³, which is polynomial only for d ≤ √n·(log n)^{1/6}.
* That is *worse* than PC-b's (log n)^{1/4}. Phase ordering moves the q-problem into a phase with
  more steps.

*Verdict.*
* Phase ordering helps only if phase 2.5's per-step losses are second order. That is the same
  first-order problem, one phase earlier, with more steps.
* Not a solution. Recorded as a design tried.
* What would be needed overall: per-step losses of order (d²/n²)² in *every* phase with ≈ d⁴/n
  or ≈ d² steps.

## 17. Incremental relaxation (Arman–Gao–Wormald) and the q term (iteration 20)

**Source audit.** I checked the TeX source of Arman–Gao–Wormald, [arXiv:1905.03446](https://arxiv.org/abs/1905.03446),
§3 (Relaxation Lemma) and §5 (regular case).
- Incremental relaxation splits b-rejection into stages. At stage i the acceptance is LB(i)/b(F_i), where b(F_i)
  is the number of ways to extend the current partial anchoring, and LB(i) is a lower bound on b over *all*
  partial anchorings at that level (Corollary `cor:Deanchor`).
- For REG they keep GW's constants unchanged: "the constants LB_α(j) are still lower bounds for b_α(P, OV(S))".
  For example, LB_A(j) = M₂² − M₂(d−1)(16j + 3d² + d + 6).
- The gain is in running time (O(nd + d⁴)), not in range. The regular case stays at d = o(√n).

So incremental relaxation does not extend the range by itself. What it adds here is that the q-dependence
becomes an explicit factor.

**Lemma IR-0 (stage-0 count).**
- *Setting.* Let G′ be a d-regular multigraph with no loops or triple edges. Let j be its number of double
  edges, k_v the number of doubles at v, and q = Σ_v C(k_v, 2).
- *Claim.* The number of simple ordered 2-paths (AGW's b_d(G′, ∅)) is
  F(j, q) = n d(d−1) − 8jd + 12j + 8q.
- *Proof.* v has d − 2k_v single-edge neighbours, so it is the middle of (d−2k_v)(d−2k_v−1) ordered simple
  2-paths. Summing over v and using Σk_v = 2j and Σk_v² = Σk_v + 2q = 2j + 2q gives
  nd(d−1) − (2d−1)·4j + 4(2j + 2q) = nd(d−1) − 8jd + 12j + 8q. ∎
- *Check.* experiments/stage0_q_check.py, results/stage0_q_check.txt: 80 random multigraphs,
  n ∈ {30, 40, 50, 60}, d ≤ 15, exact equality.

**Consequence (heuristic cost of the q term).**
- F is increasing in q, so any valid stage-0 bound satisfies LB₀(j) ≤ F(j, q_min) ≤ F(j, 0). The relative
  stage-0 loss is therefore at least ≈ 8q/(nd²).
- In phase 3 the 2j double endpoints are spread roughly like Poisson(2j/n) per vertex, so q ≈ 2j²/n. With
  J ≈ d²/4 initial doubles, the expected cumulative log-loss is
  Σ_{j ≤ J} 16 j² / (n² d²) ≈ d⁴ / (12 n²).
- The q term alone therefore costs a factor exp(Θ(d⁴/n²)). That is polynomial exactly when
  d ≤ C√n (log n)^{1/4}, which is the endpoint of Theorem PC-b.
- This is a heuristic expected-value computation, not a lower bound for every possible design. It does
  confirm, independently of §14, that q is the term fixing the PC-b endpoint.

**Can relaxation localise q by splitting b according to source stratum? Blocked.**
- *Idea.* Stratify by (j, q). Relaxation lets the first anchor determine the source stratum, since the source
  has q = q′ + k′_u + k′_w for the endpoints u, w of the double being re-created. Then each source s gets its own
  stage-0 bound LB_s ≤ min_{P′} b_s(P′). Arrival density from s is π_s·LB_s/UB_s, and the sum over s is constant
  on the target stratum, so uniformity holds. This removes the "one source per target" design rule of
  reg2_spec §3.
- *Obstruction.* b_s(P′) counts first anchors whose endpoint k-values sum to s. It depends on the whole
  k-histogram (n₀, n₁, n₂, …), not only on (j′, q′), which fix just Σ a·n_a and Σ a²·n_a.
- For d = n^{1/2+ε} the mean k is 2j/n ≈ n^{2ε}/2. Many histogram entries are then free given (j′, q′), and the
  minimum of b_s over the stratum is attained at extreme histograms. For example, a class s can have
  b_s = 0 in some P′.
- So Σ_s min b_s falls short of min Σ_s b_s by a constant fraction per step, rather than the O(d²/n²) we are
  trying to remove. Even restricting to typical histograms leaves relative fluctuations of order n^{-1/2} per
  step, which over d² steps is far worse than d⁴/n².
- Stratifying by the full histogram needs n^{Θ(K)} strata with K → ∞. Status: blocked, for this precise reason.

**Net.** Incremental relaxation is a correct and useful tool: it makes b-factors explicit functions of local
statistics. It does not remove the q term. The q problem is unchanged: route 1′ still needs a first-order remedy
for F(j, q) − F(j, 0) = 8q, either an arrival source whose count decreases in q with frequency o(d²/n)
(§13, §7 show the natural ones fail) or a stratification by q whose multi-source splitting does not depend on
the finer histogram.

## 18. Weighted acceptance: strata with non-uniform densities (iteration 21)

This is a modification of the GW framework that removes the "one source stratum per target" design rule
(reg2_spec §3). It also gets around the per-source obstruction of §17.

**Setting.**
- Ω is a finite state space with a level function lev: Ω → {0, …, H}, partitioned into strata. Each stratum
  lies within one level. Write σ(x) for the stratum of x.
- Start: X₀ = x with probability m(σ(x)), a sub-probability that is constant on strata (an initial set with
  uniform mass).
- From x with lev(x) > 0: choose type τ with probability ρ_τ(σ(x)) (with Σ_τ ρ_τ ≤ 1, remainder = reject).
  Choose a uniformly random switching S among the f_τ(x) switchings of type τ from x. Reject with
  probability 1 − f_τ(x)/UB_τ(σ(x)), where UB_τ(σ) ≥ max_{x∈σ} f_τ(x). Every switching strictly lowers the level.
- So each particular switching S of type τ out of x is performed with probability
  w(S) := ρ_τ(σ(x))/UB_τ(σ(x)), which depends only on the source stratum.
- On arriving at y by S: accept with probability a(S) = L(σ(y))/W(y), where
  W(y) := Σ_{(x, τ, S): S of type τ takes x to y} h(σ(x))·w(S),
  and h and L are numbers attached to strata, defined below. On rejection, restart.
- Output: a state of level 0, accepted at the end with probability h_min/h(σ(y)).

**Definition of h and L**, by decreasing level:
- For a stratum σ at level H, h(σ) := m(σ).
- For a stratum σ′ at level ℓ < H, the values h(σ) for strata above ℓ are already known, so W(y) is a
  determined number for every y ∈ σ′. Let L(σ′) be any number with 0 ≤ L(σ′) ≤ min_{y∈σ′} W(y), and set
  h(σ′) := m(σ′) + L(σ′).
- Since L(σ′) ≤ W(y), every a(S) ≤ 1.

**Lemma WA.**
- *Claim.* For every state y, P(the process visits y) = h(σ(y)). Consequently the output is exactly uniform on
  level 0, and it is produced with probability |Ω₀|·h_min.
- *Proof.* Induction on decreasing level. At level H nothing arrives, so P(visit y) = m(σ(y)) = h(σ(y)).
  At level ℓ < H, a state y is visited either initially (probability m(σ(y))) or by a single accepted arrival.
  Levels strictly decrease, so these events are disjoint, and every source x has a higher level. By
  induction P(visit x) = h(σ(x)), so
  P(visit y) = m(σ(y)) + Σ_{(x,τ,S)→y} h(σ(x))·w(S)·L(σ(y))/W(y) = m(σ(y)) + L(σ(y)) = h(σ(y)).
  At level 0, output y with probability h(σ(y))·h_min/h(σ(y)) = h_min. ∎
- *Checks.*
  - Abstract: experiments/weighted_acceptance_check.py, results/weighted_acceptance_check.txt. 300 random
    instances with multi-source targets and two types, some skipping levels, in exact Fraction arithmetic.
    Visit probability equals h(stratum) in all 300. The GW-style rule (uniform bookkeeping, unweighted
    per-type LB/b) is non-uniform in all 300.
  - Real chain: experiments/weighted_acceptance_real.py, results/weighted_acceptance_real.txt. The phase-3
    class-A d-switchings on all pairings for (n, d) = (6, 2) and (7, 2), with strata (j, #components, which
    of vertices 0, 1 lie on doubles). At n = 7, 59,520 targets are fed by more than one source stratum.
    Visit = h exactly, and the output is exactly uniform over simple pairings after the final equalisation
    (spread before it: 0.27–0.44).
  - Tests: test_lemma_WA_weighted_acceptance_abstract and test_lemma_WA_real_switching_chain.

**What it changes.**
1. GW is the special case with one stratum per level and per-type bounds. The design rule "at most one
   source stratum per (type, target, class)" comes from uniform densities with unweighted per-source
   b-rejection; it is not intrinsic. Under WA, any number of source strata may feed a target.
2. The §17 obstruction (per-source bounds Σ_s min b_s ≪ min Σ_s b_s) does not apply. WA needs a lower
   bound on the weighted total W(y), not on each source's share.
3. f-side terms that depend on the source stratum are removed by letting UB depend on that stratum.
4. Remaining requirements:
   - a computable L(σ′) close to min W, and polynomially many strata;
   - the number of levels may be large, since the process simply runs downward.
   - Cycling moves (GW class B, or up-moves) are not covered: Lemma WA as proved needs strictly decreasing
     levels. Extending it to cycles turns h = m + L(h) into a fixed-point problem. Open; the analogue of
     GW's Lemma `l:equalised` should go through, since L is monotone in h, but it is not written.

**Application to q (heuristic; not proved).**
- Take phase-3 strata (j, q) with the per-vertex double cap K of reg2_spec §6.
- f side: UB(j, q) removes the f-side q dependence.
- b side: W(y) = Σ_S h(j, q′ + Δ_S)/UB(j, q′ + Δ_S), where Δ_S = k′_u + k′_w ≤ 2K for the endpoints u, w
  of the double that S re-creates.
- Write g = h/UB. Its log-slope in q builds up from the stage-0 tilt F(j, q)/F(j, 0) = 1 + 8q/(nd²)
  (Lemma IR-0), at most about 8J/(nd²) ≈ 2/n in total. So
  W(y) = g(j, q′)·[b(y) + β·Σ_S Δ_S + O(β²K²)·b(y)], where β is the current slope.
- The mean of Δ over inverse anchors is a function of (j, q) up to the neighbour term
  −2Σ_{vx single} k_v k_x, whose relative size is at most K/d.
- So per step the q term goes from relative 8q/(nd²) (§17, cumulative d⁴/(12n²)) to
  O(β·(j/n)·K/d), with cumulative O(d⁴K/(n²d)).
- With K = O(d²/n + log n) this is O(d⁵/n³ + d³ log n/n²). That would make the q term polynomial up to
  about d ≈ n^{3/5}, not n^{1/2}(log n)^{1/4}.
- C4D (reg2_spec §8) should demote the same way with strata (j, q, C4D), still polynomially many. tr A⁶ is
  handled by Lemma Sp.

**What a proof of a range n^{1/2+ε} by this route still needs** (so route 1′ is reopened, not finished):
- (a) explicit L(j, q, c) and UB(j, q, c) valid over each stratum at second-order precision, including the
  linear Σ_S Δ_S correction and an a-priori bound on the slopes of log h in q and c, proved by induction
  from h = m + L;
- (b) phases 0–2 for d up to n^{1/2+ε}, where edge multiplicities up to about 1/(1/2 − ε) occur;
- (c) class B and other cycling moves: either the fixed-point version of WA, or a redesign that
  strictly decreases a level;
- (d) the remaining second-order terms of the §10 inventory, which the heuristic of route 1′ (§10,
  n^{k/(k+1)}) puts at n^{2/3} for two layers.

## 19. Weighted acceptance with cycling moves (iteration 22): step (c) of §18 done

**Setting.** As in §18, but switchings may keep the level (lateral moves, e.g. GW class B) or raise it
(up-moves, as in Lemma S4).
- r(x → y) := Σ_{S: x→y} w(S) is the probability that a switching from x to y is performed before
  b-rejection.
- W_h(y) := Σ_x h(σ(x))·r(x → y).
- ℓ is any map from nonnegative stratum vectors to nonnegative stratum vectors that is monotone
  (h ≤ h′ ⇒ ℓ(h) ≤ ℓ(h′)) and satisfies ℓ(h)(σ) ≤ min_{y∈σ} W_h(y). Examples: the exact minimum, or any
  explicit formula lower bound that is monotone in h.
- R is the kernel x → y with entries r (no b-rejection), and Q the kernel with acceptance,
  Q(x, y) = r(x → y)·L(σ(y))/W_h(y).

**Lemma WA-cyc.**
- *Hypothesis.* h ≥ 0 and L ≥ 0 are stratum vectors with
  (i) h = m + L, and
  (ii) L(σ) ≤ min_{y∈σ} W_h(y) for every σ.
  Acceptance is a(S) = L(σ(y))/W_h(y), taken as 0 if W_h(y) = 0. Assume
  (A) ρ(Q) < 1, which holds for instance if ρ(R) < 1, since 0 ≤ Q ≤ R entrywise.
- *Claim.* The expected number of visits to y is V(y) = h(σ(y)). After the final equalisation
  h_min/h(σ(y)) at level 0 (over strata with h > 0), the output is exactly uniform.
- *Proof.* By (A), V = Σ_k m̃Q^k is the unique solution of V = m̃ + VQ, where m̃(y) = m(σ(y)). Set
  h̃(y) = h(σ(y)). If W_h(y) > 0 then
  (h̃Q)(y) = Σ_x h(σ(x))·r(x→y)·L(σ(y))/W_h(y) = L(σ(y)).
  If W_h(y) = 0 then (h̃Q)(y) = 0 = L(σ(y)) by (ii). So h̃ = m̃ + h̃Q by (i), and uniqueness gives
  V = h̃. The output step is as in §18, using expected visits to level-0 states, which are absorbing,
  so expected visits there equal visit probabilities. ∎

**Lemma WA-iter (exact parameters from finitely many iterations).**
- *Claim.* Let h₀ = m and h_{t+1} = m + ℓ(h_t). Then h₀ ≤ h₁ ≤ ⋯. For every t ≥ 1, the pair
  (h, L) = (h_t, h_t − m) satisfies (i) and (ii).
- *Proof.* Monotonicity of the sequence: h₁ − h₀ = ℓ(m) ≥ 0, and if h_t ≥ h_{t−1} then
  h_{t+1} − h_t = ℓ(h_t) − ℓ(h_{t−1}) ≥ 0. Property (i) holds by definition. For (ii),
  L = ℓ(h_{t−1}) ≤ ℓ(h_t) ≤ min_{y∈σ} W_{h_t}(y). ∎
- *So no limit and no fixed-point solve is needed.* Any finite iterate gives an exactly uniform sampler,
  computable in exact rational arithmetic if ℓ is rational. Running longer only increases L, and hence
  the success probability (bounded below by |Ω₀|·h_min).
- *Convergence (for success-probability bounds only).* ℓ(h) ≤ Āh, where
  Ā(σ, σ′) = |σ|⁻¹ Σ_{y∈σ, x∈σ′} r(x → y). Ā is similar, via diag(|σ|), to the stratum-averaged kernel
  P̄(σ′ → σ) = |σ′|⁻¹ Σ_{x∈σ′} r(x → σ). So if ρ(P̄) < 1 then h_t ≤ Σ_k Āᵏm, and h_t increases to a fixed
  point h* = m + ℓ(h*) when ℓ is continuous (e.g. the exact minimum).

**Checks.** experiments/weighted_acceptance_cyclic.py, results/weighted_acceptance_cyclic.txt. Random
abstract phases with down, lateral and up moves, with V from an exact sparse solve:
- fixed point: 200 instances, max |V − h|/h = 8e-16, output spread 5e-16;
- finite iterates t = 1, 2, 4, 8: 200 instances, max 7e-16 and 4e-16.

The test is test_lemma_WA_cyclic_fixed_point_and_finite_iterates.

A real-chain check with lateral moves is not possible at enumerable sizes. Class-B d-switchings need
d ≥ 3 and six distinct vertices, and n = 6, d = 3 already has 17!! ≈ 3.4·10⁷ pairings. That case is covered
by the abstract instances only.

**Consequence for route 1′.**
- Step (c) of §18 is done. GW's class-B lateral moves, boosters, and up-moves can all be kept under
  weighted acceptance with (j, q, C4D)-strata, and no equalising system is needed. The densities h_t
  come from a monotone recursion over polynomially many strata.
- Open: (a) explicit second-order bounds ℓ and UB, with slope control of h in q and C4D; (b) phases 0–2
  for d up to n^{1/2+ε}; (d) the second-order inventory.

## 20. Pointwise potentials, the class-A count, and a missing first-order term (C4) (iteration 23)

**Lemma WA-pt (one stratum per state).** Lemma WA-cyc holds for any partition into strata, including
singletons. So let h: Ω → ℝ_{>0} be any function computable in polynomial time at a single state, for example
h(y) = g(j(y))·exp(Σ_k θ_k(j)·φ_k(y)) for local or global statistics φ_k. Suppose
- (I) 0 ≤ h(y) − m(y) ≤ (hR)(y) = Σ_x h(x)·r(x → y) for every y, and
- (A) ρ(Q) < 1.

Accepting with probability (h(y) − m(y))/(hR)(y), and equalising with h_min/h(y) at level 0, gives exactly
uniform output.
- *Proof.* This is Lemma WA-cyc with singleton strata and L(y) = h(y) − m(y). ∎
- *Runtime.* Each step costs one enumeration of the inverse switchings into y, with h evaluated at each
  source.
- *Check.* test_lemma_WA_pointwise_singleton_strata: 30 abstract instances with cycling moves, using the
  limit and finite iterates.
- *Consequence.* Step (a) of §18 is now a *local inequality* (I) for an explicit potential, rather than a
  minimum over strata. Strata are no longer needed. The per-step loss is 1 − (h − m)/(hR), which is the
  relative error of the potential as an approximate solution of h = m + hR.

**Lemma IR-2 (exact decomposition of the class-A inverse count).**
- *Setting.* G is a multigraph with no loops or triple edges. T is the set of simple ordered 2-paths (u, v, w)
  (both edges single), F = |T|, and A is the 0/1 adjacency matrix of G (any multiplicity). Let
  - N_T(x) = #paths in T containing x,
  - π(x) = #paths in T starting at x,
  - μ(x) = #paths in T centred at x.
- *Claim.* The AGW/GW class-A count is
  b(G) = #{(P₁, P₂) ∈ T² : six distinct vertices, uu′, vv′, ww′ non-adjacent}.
  It satisfies b = F² − S₁ + R, where
  S₁ = Σ_x N_T(x)² + 2·πᵀAπ + μᵀAμ and 0 ≤ R ≤ S₂,
  with S₂ the sum over (P₁, P₂) of C(#bad events, 2).
- *Proof.* Fix P₁. P₂ is excluded exactly when at least one of six events holds: P₂ ∋ u, P₂ ∋ v, P₂ ∋ w,
  A_{uu′} = 1, A_{vv′} = 1, A_{ww′} = 1. Summing indicator counts over P₁:
  - the three meeting events give Σ_x N_T(x)², because #{P₁ ∋ x} = N_T(x);
  - A_{uu′} gives Σ_{u,u′} π(u)·A_{uu′}·π(u′), and A_{ww′} gives the same by reversal symmetry of T;
  - A_{vv′} gives μᵀAμ.

  So S₁ is the sum of the single-event counts. The number of excluded P₂ equals (sum of event indicators)
  minus (overcount) and lies between the sum minus the pair count and the sum. Summing over P₁ gives
  0 ≤ R ≤ S₂. ∎
- *Check.* experiments/classA_decomposition_check.py, results/classA_decomposition_check.txt: 12 random
  multigraphs, n ≤ 60, exact identity, bounds hold.
  - Sizes: S₁/F² matches the heuristic 3d/n + 9/n to within 0.05 (e.g. 0.642 against 0.650 at n = 60,
    d = 10). The heuristic comes from two end-adjacency events of probability about d/n each, one middle
    event, and overlaps 9/n.
  - R/F² ≈ (S₁/F²)²/2 at these small sizes.

**Consequence 1: R matters at first order, as much as q.**
- R's leading part is the pairwise coincidence of adjacency events, about 3d²/n² of F² per step under an
  independence heuristic.
- GW's LB_A drops R entirely (b ≥ F² − S₁), losing about (3d²/n²)·(d²/4) ≈ ¾·d⁴/n² cumulatively. This is the
  same order as the q term (§17, d⁴/(12n²)).
- So the PC-b endpoint C√n(log n)^{1/4} is set jointly by q and R. Going past it requires recovering the
  leading part of R, not only q.

**Consequence 2: a first-order statistic missing from the inventory (reg2_spec §8): the global 4-cycle
count.**
- R splits by pairs of adjacency events:
  - (uu′, ww′) closes a 6-cycle u v w w′ v′ u′. This is the tr A⁶ term already handled by Lemma Sp, with
    slack ≈ 5n/d³ of a d²/n² term. That is 5/(nd) per step, ≈ 5d/(4n) cumulatively: fine.
  - (uu′, vv′) and (vv′, ww′) close a **4-cycle** u v v′ u′. They have weight about 2d²/n² per step and are
    proportional to #C4 of the single-edge graph.
- Worst-case lower bounds on #C4 within a stratum lose relative order n/d²:
  - Cauchy–Schwarz on codegrees gives #C4 ≥ d⁴/8 − nd²/8.
  - The spectral bound 8#C4 ≥ s̄⁴ − Σ_v(2s_v² − s_v) gives d⁴/8 − nd²/4.
  - The random value is ≈ (d−1)⁴/8.
  - Graphs with near-constant codegrees (strongly-regular-like) attain the Cauchy–Schwarz bound, so this
    gap is real for worst-case bounds. That it is attained *within a stratum* is heuristic.
- So a stratum-worst-case treatment of the C4 part loses about 2d²/n² · n/d² ≈ 2/n per step, ≈ d²/(2n)
  cumulatively. That is polynomial only for d ≤ √(2n log n)-ish, which is only a log-factor improvement over
  PC-b.
- **Remedy (by WA):** include #C4 of the single-edge graph as a coordinate of the strata, or as a feature φ
  of the potential h. A switching changes #C4 by a locally computable O(d²) amount, so the demotion argument
  of §18 applies. The per-step weight is 2d²/n² over a range of about d⁴/8. The slope of log h in #C4 is
  O(d²/n² · 1/d⁴) per step, and the local variation of Δ#C4 across inverse switchings is O(d²). That gives a
  residual of O(J·d²/n²·d²/d⁴) = O(d²/n²) per step, and O(d⁴/n²) cumulatively. This is a crude bound. The
  refinement through the distribution of Δ#C4 has not been done.

**Updated first-order inventory** (corrects reg2_spec §8). Under WA all of these become strata coordinates
or potential features:

| statistic | where it enters | under WA |
|---|---|---|
| q | F² (stage 0), f side | feature, demoted (§18) |
| C4D | f side | feature |
| #C4 (single-edge graph) | b side, R pairs (uu′, vv′), (vv′, ww′) | feature; the spectral bound alone is insufficient (above) |
| tr A⁶ | b side, R pair (uu′, ww′) | Lemma Sp suffices |
| products of single events | b side, R "independent" part | function of (j, q, Σk³, …) at leading order |

**Open, refined.**
- (a′) Choose the potential h = g(j)·exp(θ₁q + θ₂·C4D + θ₃·#C4) and prove inequality (I) with a
  second-order explicit error. This needs two-sided bounds on S₁ and on the leading part of R in terms of
  these features plus second-order remainders. The leading part of R requires Bonferroni to third order,
  since R ≤ S₂ is not tight at first order; the next term is S₃ = O(d³/n³) per step, cumulatively
  O(d⁵/n³).
- (b) and (d) as before.

## 21. An intrinsic limit for any fixed switching family (iteration 24)

**Setting.**
- Fix a switching family: for each non-output state x, a multiset of moves x → y, possibly of several types.
- Consider any scheme that, from x, performs each available move with probability at most the
  rejection-free value. That value is 1/f(x) for a single family with a uniform choice of move. With types
  chosen with fixed probabilities ρ_τ it is ρ_τ/f_τ(x).
- After the move the scheme may reject, then continue. This covers GW/REG, REG⁺ (PC-b), and all weighted
  acceptance schemes (§18–§20), whatever their f-, b-, t- or final rejections.
- Let V_max be the expected visits of the rejection-free walk, started from the same initial law m.

**Lemma FB (flow bound).** If the scheme outputs each y ∈ Ω₀ with the same probability, then
P(success) ≤ |Ω₀|·min_{y∈Ω₀} V_max(y). Equivalently,
P(success) ≤ P_max(reach Ω₀)·κ, where κ := min_{y∈Ω₀} V_max(y)/mean_{y∈Ω₀} V_max(y).
- *Proof.* The scheme's sub-stochastic kernel Q is entrywise at most the rejection-free kernel Q_max, so
  V = Σ_k mQᵏ ≤ Σ_k mQ_maxᵏ = V_max entrywise. The output probability at y is at most V(y) ≤ V_max(y).
  Since it is the same for every y, it is at most min_y V_max(y). ∎
- *Attainment.* Weighted acceptance with one stratum per state, h = V_max, and UB = f(x) has no rejection
  until the final equalisation, so it attains the bound. The only obstacle is that V_max is not computable
  in general.
- *Check.* experiments/flow_bound_check.py, results/flow_bound_check.txt (class-A d-switchings, n = 6, 7,
  d = 2). The WA sampler of §18 has success 0.5118 and 0.5175, equal to the flow bound to printed
  precision. κ = 0.899 and 0.924. Test: test_lemma_FB_flow_bound.

**What this says about route 1.** Route 1 is "compute good lower approximations to V_max". It can never beat
κ, the min/mean ratio of the output law of the *rejection-free* switching walk. Losses split as follows:
- **Bound slack** (GW's worst-case LB, the q term of §17, the C4 bound slack of §20) is removable in
  principle by WA potentials.
- **Intrinsic imbalance** (κ ≪ 1) is not removable by any rejection design. Only a different switching
  family, i.e. different types, boosters or ρ, can change it.

**Correction to §20.**
- There I claimed that putting #C4 into the potential h removes the 4-cycle loss. That is wrong as stated.
  Potentials only remove bound slack.
- #C4 is a property of the simple graph, and it largely persists to the output.

**Heuristic C4 imbalance for type-I d-switchings (not proved; steps listed).**
1. b_A(y) depends on #C4(y) through R with relative weight about 2d²/n² per unit relative change of #C4
   (§20). b_A increases with #C4.
2. f(x) depends on C4D(x), not on global #C4. The sum Σ_{u,v} e(N(u), N(v)) = 1ᵀA³1 = nd³ is fixed, so the
   forward side does not compensate at first order.
3. A switching changes #C4 by O(d²) per step. Removing edges lowers #C4 roughly in proportion to its
   current value, so the *relative* deviation δ of #C4 from typical is roughly preserved along ancestor
   chains. Ancestors of an atypical y stay atypical.
4. Hence log V_max(y) − log(typical) ≈ J·(2d²/n²)·δ(y) ≈ δ(y)·d⁴/(2n²), with J ≈ d²/4.
5. Codegree-uniform d-regular graphs have #C4 ≈ d⁴/8 − nd²/8 (Cauchy–Schwarz extremal), so δ ≈ −n/d². That is a b-deficit of about 2d²/n² · n/d² = 2/n per step, and log V_max(y) − log(typical) ≈ −d²/(2n). Such graphs exist along subsequences: strongly regular graphs, e.g. Paley, Latin-square and finite-geometry graphs, at suitable (n, d).
6. Conclusion: κ ≲ exp(−c·d²/n) for the pure type-I family. Any exact scheme using only these switchings
   (with any rejections) then has success ≤ exp(−c·d²/n). It is polynomial only for d = O(√(n log n)).

If steps 3 and 5 hold, this is an **obstruction for route 1 with GW's switching family** just past PC-b
(up to the log factor √(log n) against (log n)^{1/4}). It **supersedes the heuristic n^{k/(k+1)} of §10**,
which assumed balanced flow.

**Remedy direction (route 1″): change the family.**
- Add a booster type B* whose inverse count *decreases* with #C4, with relative sensitivity s_B per unit δ,
  and share σ_B of arrivals, with σ_B·s_B ≈ 2/n.
- Example: arrivals anchored on 3-paths u–a–b–v with u ≁ v. Their number is ≈ nd³ − 8#C4, so s_B ≈ 1/d, and
  the share needed is σ_B ≈ 2d/n. That is < 1, so feasible in frequency for d ≤ n/C, unlike the q boosters of
  §7, which needed frequency d²/(2n).
- Requirements:
  - (i) a valid switching (j+1 → j) with this inverse anchor;
  - (ii) its own f- and b-fluctuations at second order;
  - (iii) re-checking κ for the mixed family against every first-order statistic that persists to the
    output: #C4, and possibly cycle counts of other lengths. tr A⁶ persists too, but its b-weight is
    d²/n² × relative deviation, and extreme graphs have relative tr A⁶ deviation O(n/d³), so its effect is
    O(d/n) cumulatively. Fine.

**Status.**
- Route 1 with GW's family: heuristically blocked at d ≈ √(n log n) (steps 3 and 5 to be made rigorous).
- Route 1″ (add a #C4-compensating booster) is the live continuation.
- Lemma FB is a rigorous tool for proving such obstructions. Making them rigorous needs a lower bound on
  V_max at typical graphs and an upper bound at codegree-uniform graphs.

## 22. Numerical check of step 1 of the C4 imbalance (iteration 25)

**Exact fast count.** For a simple d-regular G the class-A inverse count b(G) of Lemma IR-2 equals
Σ_{u≠w} Σ_{v∈N(u)∩N(w)} [G_{uw} − (A g_{uw})_v − g_{uw}(v)]. Here, with N′ = N(v′) and the notation of the
code,
- g_{uw}(v′) = a·c − e, the number of ordered (u′, w′) with u′ ∈ N′ ∖ (N(u) ∪ {u, w}),
  w′ ∈ N′ ∖ (N(w) ∪ {u, w}), and u′ ≠ w′;
- G_{uw} = Σ_{v′} g_{uw}(v′).

The condition v′ ≁ v removes v from N(v′) automatically, which is why only u and w enter g. The formula
costs O(n⁴) and was checked against brute force (test_classA_count_fast_formula).

**Observation.** For simple regular graphs S₁ (Lemma IR-2) is the same for every graph, so b varies only
through R.

**Data** (experiments/c4_imbalance_check.py, results/c4_imbalance_check.txt; random regular graphs from a long
switch chain, approximately uniform, mean of 3):

| graph | n | d | #C4 vs random | b vs random − 1 | naive prediction 2d²δ/n² |
|---|---|---|---|---|---|
| Paley(61) | 61 | 30 | −1.83% | −3.17e-2 | −8.9e-3 |
| Paley(89) | 89 | 44 | −1.24% | −2.22e-2 | −6.1e-3 |
| Paley(101) | 101 | 50 | −1.04% | −1.89e-2 | −5.1e-3 |
| L₃(11) | 121 | 30 | +0.98% | +1.80e-2 | +1.2e-3 |
| L₄(13) | 169 | 48 | −1.09% | +4.33e-3 | −1.8e-3 |
| L₄(17) | 289 | 64 | +2.84% | +9.61e-3 | +2.8e-3 |

**Reading.**
- *Paley graphs* (all codegrees ≈ d²/n, the Cauchy–Schwarz extremal case) have a b deficit of about
  1.9/n per step: 1.93/n, 1.98/n and 1.91/n. This is exactly the order 2/n used in step 5 of §21.
  The naive coefficient underestimates it about 3.6× here, as expected in the dense regime, where
  higher Bonferroni orders and (1 − d/n) factors are Θ(1).
- *Latin-square graphs* (rows and columns are cliques, so many triangles) have *higher* b even when their
  #C4 is lower. So the persistent statistics include triangle-type counts, not #C4 alone. The b-sensitivity
  is a combination of several cycle statistics, and the inventory of §21 must include triangles. (Triangle
  counts also persist from ancestors to the output.)
- Only the last step (targets at j = 0) is tested here. Persistence along ancestor chains (step 3 of §21) is
  not tested.

**Consequence.** Step 1 of the §21 heuristic is supported in order of magnitude: about 2/n per step for the
codegree-uniform extremal family. If deficits of order c/n per step persist along ancestor chains
(step 3), any scheme on GW's switching family has success ≤ exp(−c′d²/n) by Lemma FB. The remedy (route 1″)
must compensate a combination of persistent cycle statistics (#C4, triangles, …), not only #C4.

## 23. Route 1″: the completed switching family (iteration 26)

**Idea.** By Lemma FB, the intrinsic imbalance of GW's family (§21–§22) comes from the non-adjacency
constraints of the class-A inverse (u₁ ≁ v₁, u₂ ≁ v₂, u₃ ≁ v₃). An inverse anchor (P₁, P₂) that violates a
constraint is not impossible; it is the inverse of a switching from a *different kind of source*:
- if u₂ ∼ v₂ (single in y), the source has u₂v₂ double, so it has two more doubles (a "jump-2" source);
- if u₁ ∼ v₁, the source has a triple u₁v₁ (a triple source).

The *completed family* allows all of these as switching types, so the inverse anchors at a target are all
pairs of vertex-disjoint simple 2-paths. Under weighted acceptance (Lemmas WA-cyc and WA-iter) sources of any
level or stratum are allowed. If every anchor carries the same weight h(src)·ρ_τ/UB_τ, then W(y) is a constant
times the free count B(y).

**Lemma B-free.**
- *Setting.* G is simple and d-regular, F = nd(d−1) is the number of ordered 2-paths, Tri the number of
  triangles, c_{xy} the codegrees, and Q₂ = Σ_{x≠y} c_{xy}² = 8·#C4 + nd(d−1).
- *Claim.* The number of ordered pairs of vertex-disjoint ordered 2-paths is
  B = F² − F(9d² − 17d + 10) + 24(2d − 3)·Tri + 2Q₂.
- *Proof.* Fix P₁ = (u, v, w) and let T_x be the set of 2-paths through x.
  - Single sets: |T_x| = 3d(d−1), counting x as middle, first or last.
  - Pairs: for x ≠ y, |T_x ∩ T_y| = 4(d−1)·A_{xy} + 2c_{xy}. The first term counts x, y consecutive (four
    position patterns, d − 1 choices for the third vertex); the second counts x, y at the two ends.
  - The triple: |T_u ∩ T_v ∩ T_w| = 2 + 4A_{uw}. Only orderings of {u, v, w} that are paths count; v can
    always be the middle, and u or w can be the middle iff u ∼ w.

  By inclusion–exclusion,
  #{P₂ meeting P₁} = 9d(d−1) − [8(d−1) + 2c_{uv} + 2c_{vw}] − [4(d−1)A_{uw} + 2c_{uw}] + 2 + 4A_{uw}.
  Sum over P₁ ∈ T using:
  - Σ_{P₁} c_{uv} = (d−1)·Σ_{ordered edges} c = 6(d−1)·Tri, and the same for c_{vw};
  - Σ_{P₁} A_{uw} = 6·Tri;
  - Σ_{P₁} c_{uw} = Σ_{u≠w} c_{uw}² = Q₂.

  Then B = F² − Σ_{P₁} #{meeting} gives the formula. ∎
- *Check.* experiments/complete_family_check.py, results/complete_family_check.txt: formula = brute force
  (test_lemma_B_free_complete_family_count).

**Graph dependence is second order.**
- The only graph statistics in B are Tri and #C4, with weights 48d·Tri/F² ≈ 8/n² × (Tri/typical) and
  16·#C4/F² ≈ 2/n² × (#C4/typical).
- At the Cauchy–Schwarz extremal deviation δ(#C4) ≈ n/d², the C4 effect is O(1/(nd²)) per step, which is
  O(1/n) cumulatively.
- Measured relative B difference against random regular graphs:

| graph | n | d | constrained b (GW family) | completed family B |
|---|---|---|---|---|
| Paley(61) | 61 | 30 | −3.2e-2 | −2.0e-5 |
| Paley(89) | 89 | 44 | −2.2e-2 | −4.0e-6 |
| Paley(101) | 101 | 50 | −1.9e-2 | −2.5e-6 |
| L₃(11) | 121 | 30 | — | +3.4e-4 |
| L₄(13) | 169 | 48 | — | +8.5e-5 |

  So the Paley deficit falls from ≈ 2/n to ≈ 1/(nd²), which is 1000–7000× smaller.

**Can the weights be equalised? (heuristic, first order)**
- With unequal weights c_τ, W(y) = c_main·B(y) + Σ_τ (c_τ − c_main)·N_τ(y). The imbalance is the GW
  imbalance (≈ 2/n per step) times |1 − c_τ/c_main|. So we need c_τ = c_main, by tuning ρ_τ ≤ 1 at each source
  stratum.
- *Jump-2 sources* (level j+2, one double edge u₂v₂ used as one of its pairs):
  - UB₂ ≈ 16(j+2)²·M against UB₁ ≈ 4(j+1)·M², where M ~ nd is the number of pairs.
  - h(j+2)/h(j+1) ≈ (π_{j+2}/π_{j+1})·(j+2)/μ with μ ≈ (d−1)²/4 (Poisson-like level sizes), where π_j is
    the mass passing through level j.
  - The largest attainable c₂/c₁ (with ρ₂ = 1) is ≈ M/(4μρ₁) ≈ n/d. The factor (j+2) cancels, so this holds
    at every level, and equality needs only ρ₂ ≈ (d/n)·ρ₁ ≤ 1.
- *Triple sources* (one triple, mean count τ ≈ d³/(12n) in the configuration model): the largest attainable
  c_T/c_main ≈ 4μ/τ ≈ 12n/d, so ρ_T ≈ d/(12n) suffices.
- The same works for combinations of two coincidences (second order). Exception: levels far above the
  typical range, where π is small; they carry little mass.

**Consequence (heuristic).**
- With the completed family and equal weights, the first-order persistent imbalance disappears. The flow
  bound κ is limited only by second-order terms: B's O(1/(nd²)) per step, and the weight mismatch from
  bound slack, which WA potentials remove (§18).
- Forward side: the completed family also allows moves that create new doubles (lateral or up moves, as GW
  class B), at rate ≈ 4d/n. That is harmless for survival when d ≤ n/C (Lemma S4-type).
- So route 1″ has no visible first-order obstruction for d ≤ n/C. This is the first design that does not
  stall heuristically near √n.

**To be proved for a theorem (route 1″ plan):**
1. Precise definition of the completed family on pairings with loops, doubles, triples and higher
   multiplicities, since for d = n^{1/2+ε} multiplicities up to about 4 are typical (§20), and the
   bijection between anchors and (source, switching).
2. Explicit UB_τ and potentials h with second-order error (WA-pt inequality (I)), including the
   equal-weight ρ_τ ≤ 1 conditions with explicit constants.
3. Survival: a polynomial bound on expected visits with up and lateral moves (Lemma S4).
4. Exact uniformity checks of a concrete completed-family implementation at small n, for at least the
   jump-2 types. This needs d ≥ 3, which exact enumeration cannot reach (§19). An abstract or partial check
   is possible.

## 24. Exact uniformity of a completed-family sampler (iteration 27): step 4 of §23, partly done

**Implementation.** experiments/complete_family_exact.py.
- *Moves.* GW d-switchings (remove the double u₁v₁ and two further pairs, add u₁u₂, u₁u₃, v₁v₂, v₁v₃), where
  the two further pairs may now also be *one pair of a double edge* (jump-2 moves). Coincidences created by
  the new edges are allowed as long as the result has no loop or triple, which covers GW classes A and B.
- *Sampler.* Weighted acceptance (Lemmas WA-cyc and WA-iter) with strata = number of doubles,
  UB = max f per stratum, ρ = 0.95, and L = exact minimum of W over the stratum.
- *Law.* The exact output law comes from a sparse linear solve.

**Result** (results/complete_family_exact.txt):

| n, d | family | moves (jump-2) | max \|V−h\|/h | output spread | success |
|---|---|---|---|---|---|
| 6, 2 | GW (A+B) | 92,160 (0) | 8e-16 | 7e-16 | 0.5077 |
| 6, 2 | completed | 138,240 (46,080) | 5e-16 | 7e-16 | 0.5205 |
| 7, 2 | GW (A+B) | 2,580,480 (0) | 1e-15 | 1e-15 | 0.5137 |
| 7, 2 | completed | 3,870,720 (1,290,240) | 4e-16 | 4e-16 | 0.5442 |

- Exactly uniform output in both families, with jump-2 moves present. The sampler passes the harness's
  exact uniformity requirement (test_completed_family_exact_uniformity).
- Success is higher with the completed family even without weight tuning (ρ is not equalised here). This is
  consistent with Lemma FB: a richer family has larger V_max.
- *Not covered.* Triple sources (they need d ≥ 3, which is not enumerable exactly) and the
  equal-weight ρ tuning.

**Remaining plan (§23):**
- 1: definition on general multiplicities;
- 2: explicit second-order bounds;
- 3: survival.

## 25. Lemma B-range: the completed family is balanced at the last step for every graph (iteration 28)

**Lemma B-range.**
- *Setting.* d ≥ 2 and n(d−1) > 9d. B is the completed-family anchor count of Lemma B-free.
- *Claim.* For any two simple d-regular graphs G, G′ on n vertices,
  B(G)/B(G′) ≤ 1 + (10d − 14)/(nd(d−1) − 9d²) = 1 + (10 + o(1))/(nd).
- *Proof.* Write B = F² − F·a + 24(2d−3)·Tri + 2Q₂ with a = 9d² − 17d + 10 (Lemma B-free).
  - Lower bound: Tri ≥ 0, and Q₂ = Σ_{u≠w} c_{uw}² ≥ Σ_{u≠w} c_{uw} = nd(d−1), since c² ≥ c for integers. So
    B ≥ F² − F·a + 2nd(d−1) ≥ F(F − 9d²) > 0.
  - Upper bound: every vertex lies in at most C(d, 2) triangles, so Tri ≤ nd(d−1)/6. Also c_{uw} ≤ d, so
    Q₂ ≤ d·Σ c_{uw} = d·nd(d−1).
  - Hence max B − min B ≤ 4(2d−3)·nd(d−1) + 2(d−1)·nd(d−1) = nd(d−1)(10d − 14).
  - Dividing by min B ≥ F(F − 9d²) with F = nd(d−1) gives the claim. ∎
- *Check.* Results appended to results/complete_family_check.txt; test test_lemma_B_range.
  - Observed max/min − 1: 8.2e-6 (Paley(61) against random), 3.3e-4 (L₃(11) against random), and
    8.6e-5 (L₄(13) against random).
  - The bounds are 6.4e-3, 2.9e-3 and 1.3e-3.

**Contrast with GW's family.**
- The constrained class-A count already differs by ≈ 2/n between Paley and random graphs (§22), and by far
  more between clique-rich and clique-free graphs.
- For the completed family, the worst case over *all* simple d-regular graphs is ≈ 10/(nd). That is a factor
  d smaller than the typical per-step imbalance of the GW family.

**Consequence.**
- At the final level (targets are simple graphs), weighted acceptance over the completed family with equal
  anchor weights loses at most a factor 1 − (10 + o(1))/(nd) in the b-rejection. This is rigorous, given
  equal weights.
- If the analogous statement holds at every level, namely that the variation of the free count B over a
  stratum (j, k-profile statistics) is O(1/(nd)) after the first-order q-type terms are absorbed by
  potentials, the cumulative b-side loss over J ≈ d²/4 levels would be O(d/n), bounded for all d ≤ n.
- **Conjecture B-range′:** within each stratum fixed by (j, q, and the count of loops, triples and higher
  multiplicities), the completed-family anchor count of a multigraph target varies by O(1/(nd) + K²/(nd²))
  relative. Its proof is the multigraph analogue of Lemma B-free: inclusion–exclusion over overlaps only, with
  multiplicity weights. This is the next target.

## 26. Lemma B-range′: the multigraph (phase-3) version (iteration 29)

**Setting.**
- y is a target with no loops and edge multiplicities M_{uv} ∈ {0, 1, 2}. k_v is the number of doubles at v,
  j = Σk_v/2, q = Σ C(k_v, 2).
- Count at point level, i.e. in the pairing: a 2-path (x, v, z) with x ≠ z has weight M_{xv}M_{vz}, the
  number of choices of the two pairs.
- The completed-family inverse count at y (up to a constant orientation factor) is
  B(y) = Σ_{(P₁,P₂) vertex-disjoint} w(P₁)w(P₂).
- Notation: N = M∘M (entrywise square), F = Σ w = nd² − nd − 4j (since Σ_x M_{xv}² = d + 2k_v), and
  W_x = 3(d² − d − 2k_x), the weight of 2-paths through x.

**Lemma (exact formula).** B = Φ + G, where
- Φ = F² − 9Σ_x(d² − d − 2k_x)² + 8Σ_{u,v} M_{uv}²(d − M_{uv})² − 2Σ_v[(d + 2k_v)² − d − 14k_v] depends only on
  (n, d, j, q);
- G = 8Σ_{u≠v} M_{uv}(d − M_{uv})(M²)_{uv} + 2Σ_{u≠w} (M²)_{uw}² − 2Σ_{u≠w} M_{uw}[(NM)_{uw} + (MN)_{uw}].

*Proof.* Weighted inclusion–exclusion over the vertices of P₁ = (u, v, w), as in Lemma B-free.
- Pair weights: W_{xy} = 4M_{xy}(d − M_{xy}) + 2(M²)_{xy}. The first term covers the four consecutive
  patterns, with Σ_{z≠x} M_{yz} = d − M_{xy}; the second covers the two end patterns.
- Triple weight: W_{uvw} = 2(M_{uv}M_{vw} + M_{uv}M_{uw} + M_{uw}M_{vw}), the three choices of middle vertex.
- So B = F² − Σ_{P₁} w₁[W_u + W_v + W_w − W_{uv} − W_{vw} − W_{uw} + W_{uvw}]. Summing over P₁:
  - Σ w₁(W_u + W_v + W_w) = Σ_x W_x².
  - The W_{uv} and W_{vw} terms each give Σ_{u,v} M_{uv}(d − M_{uv})W_{uv}.
  - The W_{uw} term gives Σ_{u≠w}(M²)_{uw}W_{uw}.
  - The triple term gives 2[Σ_{u≠w}(N²)_{uw} + Σ_{u≠w}M_{uw}((NM)_{uw} + (MN)_{uw})].
  - Σ_{u≠w}(N²)_{uw} = Σ_v[(Σ_u N_{uv})² − Σ_u N_{uv}²] = Σ_v[(d + 2k_v)² − d − 14k_v].
  - Σ_{u,v} M²(d − M)² counts singles and doubles, which are fixed by j.

  Collecting terms gives Φ + G. ∎

*Check.* experiments/b_range_multigraph.py, results/b_range_multigraph.txt: formula = brute force on 12
random multigraphs, n ≤ 14 (test_lemma_B_range_prime_multigraph_formula).

**Lemma B-range′.** If y, y′ have the same (n, d, j, q) and n is large enough that B_min > 0, then
B(y)/B(y′) ≤ 1 + (20nd³ + 16nd²)/B_min, where
B_min := F² − 9n(d² − d)² − 24nd² + 2F ≥ n²d²(d−2)²(1 − O(1/n)).
In particular B(y)/B(y′) ≤ 1 + (20 + o(1))/(nd) for d ≥ 3 as n → ∞.

*Proof.* Φ is the same for y and y′. Bound G using (M²)_{uv} ≤ 2(d − M_{uv}) ≤ 2d, N ≤ 2M entrywise,
Σ M_{uv} = nd and tr(M³) = Σ M_{uv}(M²)_{uv} ≤ 2nd²:
- term 1 lies in [0, 8d·tr M³] ⊆ [0, 16nd³];
- term 2 lies in [2F, 2·2d·F], since (M²)² ≥ M² for integers and Σ_{u≠w}(M²)_{uw} = F;
- term 3 lies in [−2·2·2tr M³, 0] ⊆ [−16nd², 0].

So G varies by at most 16nd³ + (4d − 2)F + 16nd² ≤ 20nd³ + 16nd² (using F ≤ nd²). For the lower bound,
B ≥ Φ + 2F − 16nd², and Φ ≥ F² − 9n(d² − d)² − 2n(2d)² (using k ≤ d/2). Finally F ≥ nd(d−2), since j ≤ nd/4. ∎

**Consequence for route 1″ (b side, phase 3).**
- With strata, or potential features, (j, q), every phase-3 level of the completed family has b-side
  variation at most (20 + o(1))/(nd). That is rigorous, given equal anchor weights.
- Over J ≈ d²/4 levels the cumulative b-side loss is ≤ exp((5 + o(1))·d/n). This is bounded for every
  d ≤ n.
- The first-order q dependence sits entirely in Φ(j, q), where weighted acceptance absorbs it.

**What now separates route 1″ from a theorem for d ≤ n/C (all other parts are heuristic):**
1. **f side:** the forward counts of the completed family also free up to O(1/(nd)) given (j, q). This
   should be the mirror image of the b side; to do.
2. **Equal weights:** rates ρ_τ ≤ 1 achieving h(src)ρ_τ/UB_τ = c_ℓ for every source type. The §23
   heuristic needs ratio bounds ≈ n/d, which must be proved from bounds on h across strata. Alternatively,
   the unequal-weight error must be bounded directly by the anchor-type counts.
3. **Sources with triples** (the anchors with u₁ ∼ v₁ or with u₂v₂ already double): those strata, and the
   phases handling loops and triples, need their own completed analysis; multiplicities ≤ 4 at
   d = n^{1/2+ε}.
4. **Survival** with lateral and up moves (rate O(d/n)).
5. **Initial phase / initial set:** the configuration model with bounded multiplicities, with polynomial
   acceptance in the target range.

## 27. Lemma F-free: the forward side of the completed family (iteration 30): item 1 of §26 done

**Setting.** x is a pairing with no loops and multiplicities ≤ 2 (j doubles, q = Σ C(k_v, 2)). A
completed-family forward move from x consists of:
- an oriented pair (p₁, p₂) of a double u₁v₁ (4 choices per double);
- two further oriented pairs (p₅, p₆), (p₇, p₈), subject only to the six vertices u₁, v₁, v(p₅), …, v(p₈)
  being distinct.

There is no non-adjacency condition. New coincidences give targets in other strata (lateral or up moves, or
triples), which weighted acceptance allows.

**Lemma F-free.** With A = nd − 4d + 4 and S = Σ_{doubles uv} (M²)_{uv},
f(x) = 4j·[A² − 4(n−2)d² + 16d(d−2) − 16d + 48 + 2nd + 8j] − 64(2j + 2q) − 32S.
Since 0 ≤ S ≤ 2(d−2)j, two pairings with the same (j, q) have f-values within relative
64(d−2)j/f_min = (16 + o(1))/(n²d).

*Proof.* Fix the oriented double pair at (u₁, v₁).
- *Available pairs.* The pairs avoiding u₁ and v₁ number nd/2 − (2d − 2), so there are A oriented ones.
  Vertex x ∉ {u₁, v₁} lies on a_x = 2(d − M_{xu₁} − M_{xv₁}) of them.
- *Ordered pairs of available oriented pairs that share a vertex* number Σ_x a_x² − Σ_{{x,y}} (2M_{xy})².
  Pairs sharing both vertices are counted twice in the first sum.
- *Evaluating the sums.* Use Σ_{x≠v₁} M_{xu₁} = d − 2, Σ_{x≠v₁} M_{xu₁}² = d + 2k_{u₁} − 4 and
  Σ_x M_{xu₁}M_{xv₁} = (M²)_{u₁v₁}. Over unordered edges avoiding u₁ and v₁,
  Σ M² = nd/2 + 2j − (2d + 2k_{u₁} + 2k_{v₁} − 4). This gives
  C(u₁, v₁) = A² − 4(n−2)d² + 16d(d−2) − 16d + 48 + 2nd + 8j − 16(k_{u₁} + k_{v₁}) − 8(M²)_{u₁v₁}.
- *Summing over doubles.* f = 4Σ_{doubles} C, and Σ_{doubles}(k_u + k_v) = Σ_v k_v² = 2j + 2q.
- *Bound on S.* (M²)_{uv} = Σ_w M_{uw}M_{wv} ≤ 2·(d − 2) for a double uv. ∎

*Check.* experiments/f_free_check.py, results/f_free_check.txt: direct enumeration = formula on 12 random
pairings, (n, d) ∈ {(10, 3), (9, 4), (12, 3), (12, 5)}. Test: test_lemma_F_free_forward_count. (A first run
failed only because I used n = 9, d = 3, which has an odd number of points.)

**Consequence.**
- For the completed family in phase 3, f-rejection with UB(j, q) = max f loses at most (16 + o(1))/(n²d)
  per step.
- The b side loses at most (20 + o(1))/(nd) per step (Lemma B-range′, given equal weights).
- Both are rigorous. Their cumulative effect over d²/4 steps is O(d/n). In the GW family, by contrast,
  first-order (Θ(d²/n²) per step) f- and b-terms required the whole REG apparatus.

**Remaining for a theorem via route 1″ (items 2–5 of §26):**
- 2: equal weights;
- 3: triple sources and the loop and triple phases;
- 4: survival;
- 5: the initial set.

Item 2 is now the crux. The anchor types at a target come from sources in different strata, namely
(j+1, q′) or (j+2, …), or with a triple. Their weights h·ρ/UB must coincide, so we need control of the
density ratios h(j+2, ·)/h(j+1, ·) and of their q-dependence.

## 28. Equal weights are achievable without loss (level model) (iteration 31): item 2 of §26

**Level model.**
- Strata are the levels s = 0..H (number of doubles), and the initial mass at level s is m_s.
- Mass M_s at level s leaves by main moves (amount x_s, to level s−1), by jump moves (y_s, to s−2), or is
  rejected (z_s).
- Write N_main(ℓ) and N_jump(ℓ) for the total main and jump anchors into level ℓ. By double counting they
  equal the totals of the forward counts from levels ℓ+1 and ℓ+2. Let κ_ℓ := N_jump(ℓ)/N_main(ℓ) (≈ 2d/n).
- *Equal weights at target level ℓ* means the per-anchor weights x_{ℓ+1}/N_main(ℓ) and y_{ℓ+2}/N_jump(ℓ)
  coincide, i.e. y_{ℓ+2} = κ_ℓ·x_{ℓ+1}.
- At the level of individual anchors, every type-τ switching out of a stratum σ has weight h(σ)ρ_τ(σ)/UB_τ(σ),
  so weights are uniform within a type. The aggregate condition therefore fixes the type rates
  ρ_τ(σ) = (outflow of type τ)/M_σ, with f-rejection to UB_τ.
- Rates are normalised (Σ_τ ρ_τ = 1). By the self-loop argument, a type distribution that does not sum to 1
  is equivalent to re-drawing, which loses no mass.

**Lemma EW-flow.** Let T_s = Σ_{t≥s} m_t. Suppose that for 2 ≤ s ≤ H,
T_s ≥ (κ_{s−2}/(1 + κ_{s−2}))·T_{s−1}.     (★)
Then there are flows x, y ≥ 0 with z ≡ 0 (no rejection at all) that satisfy equal weights at every target
level ℓ ≤ H − 2. All mass reaches level 0.
- *Proof.* Every unit of mass that starts at a level ≥ s crosses the cut between s and s−1 exactly once,
  since moves only go down, by 1 or 2. The crossing flows are x_s, y_s and y_{s+1}, so
  x_s + y_s + y_{s+1} = T_s. With y_{t} = κ_{t−2}x_{t−1} this reads
  x_s = (T_s − κ_{s−2}x_{s−1})/(1 + κ_{s−1}), with x₀ = 0.
  - Define x by this recurrence and y_s := κ_{s−2}x_{s−1}.
  - *Claim:* 0 ≤ x_s ≤ T_s/(1 + κ_{s−1}). For s = 1 we have x₁ = T₁/(1 + κ₀). Inductively,
    x_s ≤ T_s/(1 + κ_{s−1}) is clear, and
    x_s ≥ (T_s − κ_{s−2}T_{s−1}/(1 + κ_{s−2}))/(1 + κ_{s−1}) ≥ 0 by (★).
  - Subtracting consecutive cut equations gives x_s + y_s = m_s + x_{s+1} + y_{s+2} = M_s, so z ≡ 0.
  - The only unmet equal-weight condition is at target H−1, whose jump sources would be at level H+1. It
    costs at most a b-rejection of the jump share at level H−1, which is mass ≤ T_{H−1}. That is negligible
    when H is past the bulk of the initial distribution. ∎
- *When (★) holds.* With the configuration model's j distribution (≈ Poisson(μ), μ ≈ (d−1)²/4) restricted to
  j ≤ H ≤ 2μ, we have T_s/T_{s−1} ≥ 1/3 for s ≤ H. So (★) holds if κ/(1 + κ) ≤ 1/3, i.e. if the jump-anchor
  fraction φ ≈ 2d/n is at most 1/3. That is d ≤ n/6 (approximately; constants to be made explicit with the
  exact κ_ℓ).
- *Check.* experiments/equal_weight_lp.py, results/equal_weight_lp.txt. I solved the equivalent tridiagonal
  system for n = 10⁴, d ∈ {50, 100, 400, 1000, 2500}, and n = 4·10⁴, d = 3000 (up to 2.3·10⁶ levels).
  x ≥ 0 throughout, and the mass reaching level 0 equals the total mass to 10⁻⁹.
  Test: test_lemma_EW_flow_level_model. A first attempt as an LP failed numerically in HiGHS; the cut
  argument made the LP unnecessary.

**Status of item 2.** Equal weights cost nothing in the level model, where strata are the levels j alone.
Open:
- (2a) the refinement to (j, q)-strata, where jump sources sit in (j+2, q″) with several q″, so the cut
  argument must be done per stratum. Alternatively, keep strata = j and absorb q by potential features (§20);
  then per-anchor weights depend on q through h, which must be bounded as in §18;
- (2b) the exact κ_ℓ, and (★) with explicit constants;
- (2c) lateral and up moves, which create doubles at rate ≈ 4d/n. They add flows within and upward between
  levels, and the cut argument must count multiple crossings (an S4-type survival argument).

## 29. Equal weights with lateral and up moves; a caveat on per-type rates (iteration 32)

**Setting.** Completed-family moves from level s can be main (→ s−1), jump (→ s−2), lateral (→ s, when one
new edge coincides with an existing single edge) or up (→ s+1, two coincidences). With a common per-anchor
weight c_ℓ at each target level ℓ:
- The lateral flows into and out of a level cancel in the level balance.
- Up moves cross the cut (s | s−1) upward. So the *net* crossing identity is
  c_{s−1}(A_s + J_{s+1}) + c_{s−2}J_s − c_s·U_{s−1} = T_s   (s = 1..H),
  where A, J, U are the aggregate main, jump and up anchor totals.

**Lemma EW-flow′.** Consider the banded system a_s γ_{s−1} + b_s γ_{s−2} − e_s γ_s = T_s (s = 1..H), with
γ_{−1} = γ_H = 0, a_s > 0, b_s, e_s ≥ 0 and T nonincreasing and nonnegative. Suppose that for all s,
- (C2) 2b_s T_{s−1}/a_{s−1} ≤ T_s,
- (C3) 2e_s T_{s+1}/a_{s+1} ≤ T_s,
- (C4) β + ε < 1, where β = max_s b_s/a_s and ε = max_s e_s/a_s.

Then the system has a unique solution with 0 ≤ γ_{s−1} ≤ 2T_s/a_s.
- *Proof.* Let K = {γ : 0 ≤ γ_{s−1} ≤ 2T_s/a_s}. Define Φ(γ) by the forward recurrence
  γ′_{s−1} = (T_s − b_s γ′_{s−2} + e_s γ_s)/a_s.
  - *Φ maps K into K.* The upper bound uses (C3) and T_{s+1} ≤ T_s; the lower bound uses (C2).
  - *Φ is a contraction in sup norm.* For two inputs with difference δ,
    |δ′_{s−1}| ≤ β|δ′_{s−2}| + ε‖δ‖, so ‖δ′‖ ≤ (ε/(1 − β))‖δ‖, and ε/(1 − β) < 1 by (C4).
  - Banach's fixed-point theorem on the closed set K gives the solution. The level balances hold by
    differencing consecutive cut equations, so no rejection is needed. ∎
- *The model's values.* In variables γ_ℓ = c_ℓ|S_{ℓ+1}|, with first-order rates p_j = 8(s−1)/(nd),
  p_lat = 4d/n and p_up = 6d²/n²:
  - a_s ≈ 1, b_s ≈ (μ/s)p_j(s) ≈ 2d/n, and e_s ≈ (s/μ)²·p_up ≤ 24d²/n² for s ≤ 2μ;
  - (C2) holds when T_s/T_{s−1} ≥ 1/3 and 4d/n ≤ 1/3;
  - (C3) and (C4) hold trivially for d ≤ n/12.
- *Check.* experiments/equal_weight_updown.py, results/equal_weight_updown.txt. For n = 10⁴, d up to 1500,
  and n = 4·10⁴, d = 3000 (up to 2.3·10⁶ levels): γ ≥ 0, cut residual ≤ 4e-16, and all mass reaches level 0.
  Test: test_lemma_EW_flow_prime_with_up_and_lateral_moves. (A first solve was numerically singular through
  underflow of |S_s|; rescaling fixed it.)

**Caveat found this iteration (affects item 2).** The algorithm must realise the rates per state. The type
rates are ρ_τ(s) = c_{target(τ)}·UB_τ(s)/h_s, so they need *per-type* forward counts f_τ(x) with
f-rejection to UB_τ.
- Only the *total* f is free (Lemma F-free). The split is not.
- In particular f_lat(x), which counts moves with exactly one coincidence, has a second-order part driven
  by C4D(x) (4-cycles through a double). Its relative fluctuation is O(d/n), on a share of 4d/n. That gives
  ≈ d²/n² per step and d⁴/n² cumulatively: first order again.
- This is *bound slack*, not intrinsic imbalance: C4D is local to the doubles and does not persist to the
  output. So by §21 it is removable in principle with a C4D feature in the potential or strata (§20). But
  it is not free.
- *A tempting shortcut fails.* Using one rate for all types from s forces c_ℓ to be constant across levels.
  Then ρ_s ≤ 1 for s > μ caps c at ≈ m/(f(s) − B(s)), and success drops to ≈ d·e^{−μ}. So per-type rates
  are necessary.

**Status.**
- Equal weights are lossless at the level of aggregate flows, including lateral and up moves.
- Realising them per state needs per-type f-rejection, whose lateral-type slack is a C4D-driven first-order
  term that must be absorbed by a potential.
- So route 1″'s inventory of first-order *bound-slack* terms is now: q (absorbed, §18) and C4D (lateral-type
  f-split, to absorb).
- There are no first-order *intrinsic* terms (Lemmas B-range′ and EW-flow′).

## 30. Per-type rates: why construction types fail, and what outcome types need (iteration 33)

**Problem (from §29).** Equal anchor weights need different rates for main, jump, lateral and up moves.
With outcome-defined types, the per-type forward counts f_τ(x) are not free.

**Attempt: construction types.** Define a type by which coincidences are *forced* in the construction:
a set C′ of new edges chosen to coincide with existing edges (e.g. pick u₂ via a pair at u₁), and a set D′
of removed pairs chosen to be halves of doubles. Construction counts are products of degrees and
multiplicities, so they are free (computable exactly per state, with no f-rejection slack).

**Lemma CT (the obstruction).**
- *Setup.* An anchor whose source has actual coincidence set C and double-half set D is produced by every
  construction (C′, D′) with C′ ⊆ C and D′ ⊆ D, from the same source level s. It lands at level
  ℓ = s − 1 − |D| + |C|.
- *Claim.* Equal weights require Σ_{C′⊆C, D′⊆D} w_{C′,D′}(s) = c_{s−1−|D|+|C|} for every pattern. By Möbius
  inversion on the Boolean lattice the unique solution is
  w_{C′,D′}(s) = Σ_{C″⊆C′, D″⊆D′} (−1)^{|C′∖C″|+|D′∖D″|} c_{s−1−|D″|+|C″|}.
- *Examples.* w_{{e},∅}(s) = c_s − c_{s−1}, and w_{∅,{p}}(s) = c_{s−2} − c_{s−1}.
- *Why this fails.* In the bulk, c_ℓ ≈ γ_ℓ/|S_{ℓ+1}| with γ roughly constant and |S_ℓ| ∝ μ^ℓ/ℓ!, so
  c_{ℓ+1}/c_ℓ ≈ (ℓ+1)/μ.
  - For s < μ, w_{{e},∅}(s) = c_{s−1}(s/μ − 1) < 0.
  - For s > μ + 1, w_{∅,{p}}(s) < 0.

  Rates cannot be negative, so construction types cannot realise equal weights. ∎
- *Check* (experiments/ct_sign_check.py, results/ct_sign_check.txt), using the solved equal-weight flows of
  §29: c_ℓ is decreasing on *every* bulk level. Above μ, γ also decreases, so the heuristic "w_p < 0 for
  s > μ + 1" is not what happens; instead w_{{e}} < 0 holds throughout the bulk. It is negative on
  520/520 bulk levels for (n, d) = (10⁴, 100), and on 2623/2623 for (10⁴, 500). (The inversion is
  exact, so this is a proved obstruction for this sub-design, not a heuristic.)

**Outcome types: what is needed.** Use outcome types (lateral = exactly one coincidence with a single edge,
and so on), with f-rejection to UB_τ per source stratum.
- *Lateral count.* By inclusion–exclusion over the four new edges,
  f_lat(x) = E₁ − 2E₂ + 3E₃ − 4E₄, where E_k = Σ_moves C(#coincidences, k).
  - *E₁* is free up to relative O(1/(nd)). Per double it is ≈ 4d²·A, plus terms in (M²)_{u₁v₁} and
    (M³)_{u₁v₁}, which are bounded by 2d and 2d², hence relatively O(1/(nd)).
  - *E₂* contains, per double u₁v₁, the count e(N(u₁), N(v₁)) (4-cycles through the double) times about A.
    So E₂ ≈ Σ_{doubles} e(N(u₁), N(v₁))·A·O(1) =: C4D(x)·A·O(1). Typically this is ≈ (d/n)·E₁. In the worst
    case it can be comparable to E₁, when e(N(u₁), N(v₁)) ≈ d².
- *Consequence.* Within (j, q) strata, f_lat can vary by relative O(1) in the worst case. That costs
  (lateral share 4d/n) × O(1) per step, ≈ d³/n cumulatively, unless C4D(x) is a stratum coordinate.
- With strata (j, q, C4D), the residual comes from E₃: three coincidences, relatively O(d/n) of E₂ in
  typical states. Its worst-case behaviour given (j, q, C4D) is not yet bounded.
- Equal weights per stratum then need the cut and flow argument of §28–§29 on the strata graph
  (j, q, C4D). That graph is no longer a line, since C4D changes under moves. Lemma EW-flow′ does not cover
  it directly. Open.

**Status of route 1″ after this iteration.**
- Proved pieces: Lemmas FB, WA, WA-cyc, WA-iter, WA-pt, B-free, B-range, B-range′, F-free, EW-flow,
  EW-flow′ and CT.
- Remaining:
  - (i) outcome-type f-bounds with a C4D coordinate, and worst-case E₃ control;
  - (ii) equal-weight flows on multi-dimensional strata;
  - (iii) triple and loop phases;
  - (iv) survival;
  - (v) the initial set.

## 31. Route 1″, revised design: rates by removal pattern only (iteration 34)

**Design.** Split moves by the *removal pattern* D:
- whether the removed "double" is a genuine double or two pairs of a triple;
- which of the two further removed pairs are halves of doubles (D = ∅ is main, |D| = 1 is jump, …).

D is decided at construction time: choose a single pair, or deliberately a half of a double. So the
construction set equals the outcome set, D′ = D, and there is no Möbius inversion (contrast Lemma CT).
*Created* coincidences (lateral and up outcomes) are not differentiated. Each D-type gets its own rate
ρ_D(σ) and f-rejection to UB_D.

**Forward side: free.** The D-typed forward counts are product counts. For D = ∅: 4j choices of oriented
double, then ordered pairs of single-edge oriented pairs avoiding u₁ and v₁, vertex-disjoint. As in Lemma
F-free, inclusion–exclusion gives Σ_x a_x² with a_x = 2(s_x − [x ∼_s u₁] − [x ∼_s v₁]), where s_x = d − 2k_x
is the single degree. Hence the count is a function of (j, q, k_{u₁}, k_{v₁}) plus single-edge codegree terms
bounded by 2d. Summed over doubles this is a function of (j, q) up to relative O(1/(n²d)). The same holds for
|D| ≥ 1 (pairs that are halves of doubles are counted via k). *An exact formula and check are to do; the
derivation is the same as F-free.*

**Backward side: weights.**
- D-types feeding a target level ℓ get equal weight c_ℓ by tuning ρ_D (Lemmas EW-flow and EW-flow′). The
  aggregate flow argument is unchanged: lateral flows cancel, and up flows enter the cut equations with
  their natural weights.
- Anchors of the created-coincidence types ("C-anchors": some anchor edge u₁u₂, u₁u₃, v₁v₂ or v₁v₃ is
  half of a double in y) come from sources at level ℓ (lateral) or ℓ−1 (up). Their weight is
  g = h·ρ_D/UB_D of that source, which is not c_ℓ. In the bulk below μ the mismatch g_ℓ/c_ℓ ≈ μ/ℓ.
- So W(y) = c_ℓ·(B(y) − N_C(y)) + g·N_C(y) + (second order). The b-rejection loss comes only from the
  variation of B (free; Lemma B-range′) and of N_C, weighted by the mismatch.

**Lemma NC (to prove; heuristic estimate).**
- *Claim.* N_C(y) = B(M) − B(M_s), where M_s is the single-edge graph (degrees s_v = d − 2k_v). It is a
  function of (j, q) up to a relative error ε_C ≈ K²/(dℓ), where K is the per-vertex double cap.
- *Estimate.* B(M_s) for the non-regular single-edge graph follows from the same inclusion–exclusion, now
  with W_x = s_x(s_x − 1) + 2Σ_{y∼x}(s_y − 1) and W_{xy} = 2(s_x + s_y − 2)A_{xy} + 2c_{xy}.
  - The non-(j, q) parts are neighbour-correlation statistics, e.g. Z = Σ_x(Σ_{y∼_s x}k_y)² with
    coefficient 16, and Σ_{x∼y} k_x k_y.
  - Their worst-case variation relative to F² is ≲ 16K²/(nd²).
  - Divided by N_C ≈ (16ℓ/(nd))·F², this gives ε_C ≈ K²/(dℓ).
- *Loss.* The weight-adjusted C-share is (μ/ℓ)·(16ℓ/(nd)) = 4d/n. So the per-step loss is
  ≈ (4d/n)·K²/(dℓ) = 4K²/(nℓ), and the cumulative loss is Σ_ℓ 4K²/(nℓ) ≈ 4K²·ln μ/n. With
  K = O(log n + d²/n), this is O(log³n/n + d⁴ log n/n³), which is o(1) for d ≤ n^{1/2+1/4}.
- For larger d the cap K ≈ d²/n grows. A finer stratification by the k-histogram moments Σk_v³ … would be
  needed, and these are again functions entering Φ.

**Consequence.**
- The §29–§30 caveat (C4D in per-type f-splits) disappears in this design. C4D only ever entered through
  splitting f by *created* coincidences, and those are no longer split.
- The remaining first-order items of route 1″ are all "free-count" lemmas of the B-free/F-free kind (exact
  inclusion–exclusion plus crude worst-case bounds), plus the structural items:
  - triple and loop phases;
  - survival with lateral and up moves (rates 4d/n and 6d²/n²);
  - the initial set.

**To do next (in order):**
- (a) exact formula and check for the D-typed forward counts;
- (b) a proof of Lemma NC with explicit constants;
- (c) the triple-source analogue: the removal pattern "two pairs of a triple" and its anchors u₁ ∼ v₁.

## 32. Lemma F-main: the D-typed forward count is free (iteration 34, continued): item (a) of §31

**Setting.**
- Main-type (D = ∅) forward moves from x: an oriented pair of a double uv (4 per double), then two oriented
  *single* pairs avoiding u and v, with six distinct vertices.
- Notation: s_x = d − 2k_x is the single degree, ∼ is single-edge adjacency, c_s is the single-edge
  codegree, and A_s = 2(nd/2 − 2j − s_u − s_v).

**Lemma F-main (exact).** f_main(x) = 4Σ_{doubles uv} C(u, v), where
C = A_s² − 4[Σ_x s_x² − s_u² − s_v² − 2(Σ_{x∼u}s_x + Σ_{x∼v}s_x) + s_u + s_v + 2c_s(u, v)] + 2A_s.
- *Proof.* Inclusion–exclusion as in Lemma F-free, restricted to single pairs:
  - vertex x ∉ {u, v} lies on a_x = 2(s_x − [x∼u] − [x∼v]) available oriented pairs;
  - Σ_x [x∼u][x∼v] = c_s(u, v);
  - ordered pairs on the same single edge number 4 per edge, giving 2A_s in total. ∎
- *Check.* experiments/f_main_check.py, results/f_main_check.txt: enumeration = formula on 12 random pairings,
  (n, d) ∈ {(10, 3), (9, 4), (12, 4), (12, 5)}. Test: test_lemma_F_main_forward_count.

**Corollary (freeness).**
- Write A_s = A₀ + 4(k_u + k_v) with A₀ = nd − 4j − 4d, and Σ_x s_x² = nd² − 8dj + 8j + 8q. Then
  C(u, v) = (terms linear in k_u + k_v, whose sum over doubles is 2j + 2q) + (functions of (n, d, j, q)) + E,
  where
  E = 16(k_u + k_v)² + 16(k_u² + k_v²) − 16(Σ_{x∼u}k_x + Σ_{x∼v}k_x) − 8c_s(u, v).
- With per-vertex double cap K, we have −32dK − 8d ≤ E ≤ 96K². Hence two pairings with the same (j, q) have
  f_main within relative (96K² + 32dK + 8d)/A₀² = O(K/(n²d) + K²/(n²d²)). ∎
- So D-typed f-rejection costs O(K/(n²d)) per step, and O(K/n²)·d cumulatively. It is negligible for every
  d ≤ n.

The jump type (|D| = 1) is analogous (one pair is a half of a double, counted through k). Its formula has
not been written; it is the same computation with a_x replaced by double-half counts 2·[x has doubles].

## 33. Lemma NC: the C-anchor count is free (iteration 35): item (b) of §31

**Lemma B_s (exact, non-regular).**
- *Setting.* G_s is a simple graph with degrees s_x, F_s = Σ s(s−1), π_x = Σ_{y∼x}(s_y − 1),
  W_x = s_x(s_x − 1) + 2π_x, c the codegrees, and Tri_s the number of triangles.
- *Claim.* The number of ordered pairs of vertex-disjoint ordered 2-paths is
  B_s = F_s² − Σ_x W_x² + 2Σ_{(u,v) ordered edge}(s_v − 1)[2(s_u + s_v − 2) + 2c_{uv}]
        + Σ_{u≠w}[2c_{uw}(s_u + s_w − 2)A_{uw} + 2c_{uw}²] − 2F_s − 24Tri_s.
- *Proof.* This is the inclusion–exclusion of Lemma B-free with non-constant degrees:
  - |T_x| = W_x (x as middle, or as an end through a neighbour y);
  - |T_x ∩ T_y| = 2(s_x + s_y − 2)A_{xy} + 2c_{xy};
  - |T_u ∩ T_v ∩ T_w| = 2 + 4A_{uw}.

  Summing over P₁ = (u, v, w): Σ_{P₁} c_{uv} weights each ordered edge by s_v − 1, Σ_{P₁} c_{uw} = Σ c², and
  Σ_{P₁} A_{uw} = 6Tri_s. ∎
- *Check.* experiments/nc_check.py, results/nc_check.txt: brute force on 12 single-edge graphs of random
  multigraphs (test_lemma_NC_single_edge_count_formula).

**Lemma NC.**
- *Setting.* y is a phase-3 target with j doubles and per-vertex double cap K. N_C(y) = B(M) − B_s(G_s) counts
  anchors that use at least one half of a double.
- *Claim.* N_C(y) = Ψ_C(n, d, j, q) + E(y), with |E(y)| ≤ C₀·j·(d²K + dK² + K³ + d²), C₀ an absolute
  constant. Since N_C ≍ 16j·nd³, the relative variation within a (j, q) stratum is
  O(K/(nd) + K²/(nd²) + 1/(nd)).
- *Proof (term list; the constant C₀ is not yet written out).* Substitute s_x = d − 2k_x and
  κ_x = Σ_{y∼_s x}k_y into B_s, and use Lemma B-range′ for B(M). The terms that are not functions of
  (j, q) are:
  1. Moments Σk³ and Σk⁴. They enter Σ_x s_x²(s_x + 2d − 3)², with coefficients O(d) and O(1). They satisfy
     Σk³ ≤ 2jK² and Σk⁴ ≤ 2jK³.
  2. Neighbour correlations. From W_x = s_x(s_x + 2d − 3) − 4κ_x:
     - Σ_x s_x(s_x + 2d − 3)κ_x = 3d²Σ_y k_y s_y + O(d)·R₂, with R₂ = Σ_{x∼y}k_x k_y ≤ 2jdK;
     - 16Σκ_x², with Σκ_x² ≤ dK·Σ_y k_y s_y ≤ 2jd²K;
     - the edge sum Σ_{(u,v)} s_u s_v contributes R₂ again.
  3. Cycle terms. The single-graph terms Q₂,s = Σc², Tri_s and Σ_{(u,v)}(s_v − 1)c_{uv} appear in B_s.
     Their full-multigraph analogues, built from M², appear in G of B(M) with the same coefficients. The
     differences come only from 2-paths through doubles, of which there are at most 4·2j·d, each changing a
     codegree by at most 2. So these terms contribute O(j d²).
  4. B(M)'s own non-(j, q) part G varies by at most 20nd³ + 16nd² (Lemma B-range′). That part is common to
     every anchor type, so it is counted in B's variation, not in N_C's.

  Each term is at most C·j·(d²K + dK² + K³ + d²). Dividing by N_C ≍ 16jnd³ gives the claim.
- *Numerical check of the order* (results/nc_check.txt; random multigraphs grouped by (j, q)):
  - n = 60, d = 8: relative spread of N_C is 1.4e-3 to 5.0e-3, against K/(nd) + K²/(nd²) = 2.3e-3 to 5.2e-3;
  - n = 100, d = 10: 4.6e-4 to 9.1e-4, against 2.4e-3 to 3.9e-3;
  - the naive 1/√j is 0.24 to 0.41.

  So the order is confirmed, with constant ≈ 1–2.

**Consequence for route 1″.**
- The C-anchor weight mismatch (μ/ℓ, §31) costs (weighted C-share 4d/n) × O(K/(nd) + K²/(nd²)) per step.
  That is O(K/n² + K²/(n²d)).
- Over μ ≈ d²/4 steps this totals O(d²K/n² + dK²/n²). With K = O(log n + d²/n) that is
  O(d² log n/n² + d⁴/n³ + d⁵/n⁴): bounded for d ≤ n^{3/4}, and o(1) for d ≤ n^{3/4−ε}. The cap K costs
  O(1) in the initial set.
- So the b side of the revised design is under control up to n^{3/4} (Lemmas B-range′ and NC), as is the
  f side (Lemmas F-free and F-main). Beyond n^{3/4} the d⁴/n³ term from the cap K ≈ d²/n needs Σk³-type
  features in the potential.

**Remaining for route 1″ (toward a theorem for d ≤ n^{1/2+ε}, ε < 1/4):**
- the explicit constant C₀ in Lemma NC;
- the jump-type forward formula (|D| = 1);
- triple-part removals and the triple and loop phases;
- survival with lateral and up moves;
- the initial set with caps K and bounded multiplicities, with polynomial acceptance;
- assembling all of it into one algorithm with a proof.

## 34. Lemma F-jump: the jump-type forward count is free (iteration 36)

**Setting.** Jump moves (|D| = 1) from a phase-3 pairing x: an oriented pair of a double uv (4 per double),
then two further oriented pairs avoiding u and v, with six distinct vertices, *exactly one* of which is a
half of a double.

**Lemma F-jump (exact).** f_jump(x) = 4Σ_{doubles uv} C_J(u, v), where
C_J = 2[D_s·A_s − Σ_{x∉{u,v}} a^D_x a^S_x], with
- D_s = 4(j − k_u − k_v + 1), the oriented double-halves avoiding u and v;
- A_s = 2(nd/2 − 2j − s_u − s_v);
- a^D_x = 4(k_x − Dbl_{xu} − Dbl_{xv}) and a^S_x = 2(s_x − S_{xu} − S_{xv}).
- *Proof.* Ordered (double-half, single) pairs, times 2 for the order. Vertex-disjointness is subtracted
  through Σ_x a^D_x a^S_x. A vertex pair cannot carry both a single and a double, so there is no
  double-overlap term. ∎
- *Check.* experiments/f_jump_check.py, results/f_jump_check.txt: enumeration = formula on 12 pairings
  (test_lemma_F_jump_forward_count).
  - *Recorded mistake:* the first run disagreed at d = 4. The cause was a bug in the *enumeration*:
    numpy bool + bool is logical OR, so "exactly one double-half" also counted pairs where both were.
    It is fixed with int(). The formula was correct.

**Freeness.**
- Σ_x k_x s_x = 2jd − 2Σk² is a function of (j, q). The remaining terms are local at u and v:
  k_u s_u, κ_u = Σ_{x∼u} k_x, Σ_x Dbl_{xu} s_x, and (k_u + k_v)². Each is at most O(dK + K²) per double.
- C_J ≈ 8(j+1)·nd, so within a (j, q) stratum f_jump varies by relative O(K/(jn)).
- With the boosted jump rate ρ_J ≈ 2d/n of §28, the f-rejection loss is ≈ (2d/n)·O(K/(jn)) per step, which
  sums over j ≤ μ to O(dK log μ/n²). That is negligible for d ≤ n.

**f side of the revised route 1″, phase 3: complete.** Lemmas F-free, F-main and F-jump cover it.
Triple-part removals (the source has a triple) are analogous but not written.

## 35. Lemma SV: survival and running time with lateral and up moves (iteration 37)

**Setting.**
- The revised route 1″, double-edge phase: states have multiplicities ≤ 3 and no loops, with j doubles and
  t triples.
- Potential Λ := j + 2t.
- A performed move removes one double or a triple-part (ΔΛ = −1 or −2), plus |D| double-halves (−1 each),
  and creates four new edges u₁u₂, u₁u₃, v₁v₂, v₁v₃. A new edge that coincides with an existing edge raises
  Λ by exactly 1: single → double gives +1; double → triple gives −1 + 2 = +1.
- So ΔΛ ≤ −1 + X, where X is the number of coincidences.

**Lemma SV.** Suppose j ≤ nd/8 (true for the initial cap H ≤ 2μ when d ≤ n/4, and Λ only decreases in
expectation). Suppose also the jump rate satisfies ρ_J ≤ 6d/n (in the EW-flow solution ρ_J(s) = y_s/M_s ≤ 3κ,
because T_{s−1}/T_s ≤ 3 on the range). Then, for every state, conditional on a move being performed,
E[ΔΛ] ≤ −1 + 8d/n·(1 + o(1)) + 24d/n. Hence for d ≤ n/64, E[ΔΛ] ≤ −1/2. By the additive drift theorem
(He–Yao 2001), the expected number of performed moves before Λ = 0 or rejection is at most 2Λ₀. Every move
costs polynomial time (the forward and inverse counts are explicit formulas), so the expected running time of
the phase is polynomial.

*Proof.*
- *Uniformity of the performed move.* Conditional on being performed, a move of D-type τ from x is uniform
  over the f_τ(x) valid moves. This holds because f-rejection to UB_τ is applied to a uniform choice.
- *Main type.* Fix the oriented double (u₁, v₁). The new edge u₁v(p₅) is a coincidence only if
  v(p₅) ∈ N(u₁). At most d·d oriented pairs have their first endpoint in N(u₁). The valid (P, Q) number at
  least A_s(A_s − 4d), where A_s ≥ nd − 4d − 4j ≥ nd/2 − 4d. So
  P(coincidence at u₁v(p₅)) ≤ d²/(A_s − 4d) ≤ 2d/n·(1 + O(1/n)). The four new edges give E[X] ≤ 8d/n·(1 + o(1)).
- *Jump type.* Bound crudely by X ≤ 4. It is chosen with probability ≤ ρ_J ≤ 6d/n, contributing ≤ 24d/n.
- *Triple-part types.* These have ΔΛ ≤ −2 + X; bound them like jumps. Their rate is even smaller, d/(12n)
  (§23).
- *Combining.* E[ΔΛ] ≤ −1 + 8d/n(1 + o(1)) + 24d/n ≤ −1/2 for d ≤ n/64 and n large.
- *Drift theorem.* Λ ≥ 0, and rejection stops the process; treat it as jumping to an absorbing state with
  Λ = 0. The additive drift theorem gives E[T] ≤ Λ₀/(1/2). ∎

**Remarks.**
- The constant 64 is crude. It comes from the worst-case X ≤ 4 for jumps. A per-type bound like the main
  type's would improve it to about n/16.
- Lemma SV bounds the running time *per attempt*. The success probability per attempt is the separate
  quantity controlled by the flow and rejection lemmas: B-range′, NC, F-* and EW-flow′.

**Status of route 1″, double-edge phase, for d ≤ min(n/64, n^{3/4−ε}).**
- *Exactness:* any parameters (Lemmas WA-cyc and WA-iter).
- *Per-attempt time:* polynomial (Lemma SV).
- *Success-probability loss:*
  - f side: O(K/(n²d)) per step (Lemmas F-free, F-main, F-jump);
  - b side: O(1/(nd)) per step (B-range′), plus the C-mismatch O(K/n² + K²/(n²d)) (Lemma NC; constant C₀
    not explicit);
  - equal weights: lossless (EW-flow′; aggregate model).
- *Gap between the aggregate model and the algorithm:* the EW-flow solution uses aggregate counts N_τ(ℓ),
  which the algorithm cannot compute (they involve |S_ℓ|). Per-state, the algorithm needs ρ_τ(σ) from h and
  per-state UB and B bounds (WA-iter). Showing that the per-state version achieves the aggregate flow up to
  the same small losses is a bridging lemma still to prove (item (vi)).

**Remaining:**
- (i) C₀ in Lemma NC;
- (ii) triple-part removals and the triple and loop phases, plus the initial set and caps;
- (vi) the bridging lemma from aggregate flows to per-state rates;
- (vii) final assembly.

## 36. Lemma BR: from aggregate flows to computable per-state rates (iteration 37, continued): item (vi)

**Setting.**
- Strata are the levels s. Per-state quantities are explicit:
  - UB_m(s), UB_J(s): forward bounds (Lemmas F-main and F-jump);
  - B_min(s): a lower bound, over targets y at level s, of W(y)/c_s, counting all arriving anchors
    (main, jump, and lateral and up with their mismatched weights) as in §31 and Lemma NC;
  - m: the initial mass per state, 1/#pairings.
- Unknowns: per-anchor weights c_ℓ. Densities are h_s = m + c_s·B_min(s) (Lemma WA-iter with
  L = c_s·B_min(s) ≤ min W).
- Rates are ρ_m(s) = c_{s−1}UB_m(s)/h_s and ρ_J(s) = c_{s−2}UB_J(s)/h_s. Requiring them to sum to 1 (no
  slack) gives the per-state balance
  m + c_s·B_min(s) = c_{s−1}UB_m(s) + c_{s−2}UB_J(s)   (s = 1..H).       (PS)

**Lemma BR.** Define R_s := B_min(s+1)·UB_J(s+2)/(UB_m(s+1)·UB_m(s+2)), and set
- κ_{H−1} = κ_H = 0 and κ_s := R_s/(1 + κ_{s+1}) for s < H−1 (downward recursion, so κ_s ∈ [0, R_s]);
- σ₀ := 1 and σ_{s+1} := σ_s·B_min(s)/(UB_m(s+1)·(1 + κ_s)) > 0.

Then (PS) is equivalent to the level-model system of Lemma EW-flow with initial masses m_s := m·σ_s, jump
ratios κ_s, and flows x_s := c_{s−1}σ_s UB_m(s), y_s := c_{s−2}σ_s UB_J(s). Hence, if (★) holds for
T_s := Σ_{t≥s} mσ_t, (PS) has a nonnegative solution, computable in O(H) arithmetic operations. With it the
algorithm's rates are valid (ρ ≥ 0, Σρ = 1), and the only losses are the b- and f-slacks already bounded.

- *Proof.* Multiply (PS) by σ_s. The left side becomes mσ_s + c_sσ_sB_min(s).
  - By the definition of σ_{s+1}: σ_sB_min(s) = (1 + κ_s)σ_{s+1}UB_m(s+1).
  - By the definition of κ_s and σ_{s+2}: κ_sσ_{s+1}UB_m(s+1) = σ_{s+2}UB_J(s+2).
  - So c_sσ_sB_min(s) = x_{s+1} + y_{s+2}.

  The right side is x_s + y_s. Hence (PS)·σ_s reads m_s + x_{s+1} + y_{s+2} = x_s + y_s, the level-model
  conservation law. Moreover
  y_s/x_{s−1} = (c_{s−2}σ_sUB_J(s))/(c_{s−2}σ_{s−1}UB_m(s−1)) = σ_sUB_J(s)/(σ_{s−1}UB_m(s−1)) = κ_{s−2},
  which is the equal-weight relation. Lemma EW-flow then applies verbatim. Lateral and up arrivals are
  inside B_min. Their outflows are part of the D-typed outflows, so they cancel in the balance as in §29. ∎
- *Size of the parameters.* From the formulas, R_s ≈ (n²d⁴)·32(s+2)(s+1)nd/(16(s+1)(s+2)n⁴d⁴) = 2d/n, so
  κ_s ≈ 2d/n. Also σ_{s+1}/σ_s ≈ B/UB_m ≈ n²d⁴/(4(s+1)n²d²) = d²/(4(s+1)) ≈ μ/(s+1). So T_s is Poisson-like,
  and (★) holds on the range for d ≲ n/6, as in §28.
- *Check.* experiments/br_check.py, results/br_check.txt: 200 random instances (random positive UB_m, UB_J,
  B_min, with jump/main ratio 0.001–0.05). All have nonnegative flows, and the (PS) residual is ≤ 9e-16
  (test_lemma_BR_per_state_balance).
- *Status.* This removes the gap identified in §35: everything the algorithm needs is computable from
  explicit per-state formulas. The aggregate counts were only an analysis device. The constants in (★),
  R_s and B_min must still be made explicit from the formulas.

## 37. Loop phase in the completed style: Lemma F-loop (iteration 38)

**Setting.**
- Completed loop switching (GW's type L, whose new pairs are (p₁, p₃), (p₄, p₆), (p₂, p₅)), with all
  coincidences allowed.
- A move is an oriented loop pair (p₁, p₂) at v (2 per loop pair), then two oriented *non-loop* pairs
  P = (p₃, p₄) and Q = (p₅, p₆), with v, v(p₃), …, v(p₆) distinct.
- Notation: ℓ_x is the number of loop pairs at x, M the non-loop multiplicity matrix, L_tot = Σℓ_x, and
  N₁ = nd/2 − L_tot.

**Lemma F-loop (exact).** f_loop = Σ_v 2ℓ_v·C(v), where
C(v) = A² − Σ_{x≠v} a_x² + Σ_{x<y; x,y≠v} (2M_{xy})², with A = 2(N₁ − (d − 2ℓ_v)) and a_x = 2(d − 2ℓ_x − M_{xv}).
- *Proof.* Inclusion–exclusion over vertex-sharing, as in Lemma F-free. Oriented non-loop pairs avoiding v
  number A; those at x avoiding v number a_x; pairs sharing both vertices number (2M_{xy})². ∎
- *Check.* experiments/f_loop_check.py, results/f_loop_check.txt: enumeration = formula on 12 pairings with
  loops, (n, d) ∈ {(8, 3), (10, 3), (9, 4), (12, 5)} (test_lemma_F_loop_forward_count).

**Freeness.**
- Σ_{x≠v} a_x² = 4[Σ_x (d − 2ℓ_x)² − (d − 2ℓ_v)² − 2Σ_x (d − 2ℓ_x)M_{xv} + Σ_x M_{xv}²].
  - Σ_x (d − 2ℓ_x)² is a function of the loop profile (L_tot, Σℓ²).
  - The rest is local at v and O(d²), with the neighbour-loop term 2Σ_x ℓ_x M_{xv} ≤ 2dK_ℓ.
- The share-both term is 4[Σ_{all} M² − Σ_x M_{xv}²], where Σ_{all} M² = (singles) + 4(doubles) + 9(triples)
  depends on (j, t). Its weight relative to A² is O(1/(n²d²)) per unit of j or t. So even the changes of j
  and t during the loop phase (coincidences create doubles) alter f_loop by relative O(d²/(n²d²)) = O(1/n²).
- Hence f_loop is a function of the loop profile (L_tot, Σℓ²) up to relative O(1/(nd)). Strata for the loop
  phase can therefore be (L_tot, number of double loops), with j and t riding along.

**Next for the loop phase:**
- the inverse anchor count (2-path v₃–v–v₅ plus an oriented pair v₄v₆, with 5 distinct vertices). It should
  be free by the B-free method;
- D-types (removed pairs that are double-halves or loop pairs) and their equal weights via Lemma BR;
- the analogous drift lemma (ΔL ≤ −1 + coincidences).

## 38. Lemma B-loop: the loop-phase inverse count is free (iteration 38, continued)

**Setting.**
- The inverse of a completed loop switching at a target y consists of:
  - a weighted non-loop 2-path (x, v, z), x ≠ z, with weight M_{xv}M_{vz} (the two pairs at v that become
    the loop);
  - an oriented non-loop pair (a, b) (it becomes x–a and z–b in the source);
  - five distinct vertices.
- Notation: s_u = d − 2ℓ_u, F = Σ_v [s_v² − Σ_y M_{vy}²], and N₁ = nd/2 − L_tot.

**Lemma B-loop (exact).** B_L = 2N₁F − [t₁ − 2(t₂ + t₃)], where
- t₁ = 2Σ_u s_u W_u, with W_u = s_u² − Σ_y M_{uy}² + 2Σ_y M_{uy}(s_y − M_{uy}) (weighted 2-paths through u);
- t₂ = 2Σ_{x,v} M_{xv}²(s_v − M_{xv});
- t₃ = tr(M³).
- *Proof.* For each P = (x, v, z), the oriented pairs meeting P number Σ_{u∈P} 2s_u − 2(M_{xv} + M_{vz} + M_{xz})
  (inclusion–exclusion; a pair cannot meet three vertices). Weighted summation over P:
  Σ_P w(P)·[u ∈ P] = W_u, Σ_P w(P)M_{xv} = Σ_{x,v} M_{xv}²(s_v − M_{xv}), and Σ_P w(P)M_{xz} = tr(M³). ∎
- *Check.* experiments/b_loop_check.py, results/b_loop_check.txt: formula = brute force on 12 targets with
  loops (test_lemma_B_loop_inverse_count).

**Freeness.**
- F and N₁ are functions of the loop profile and of Σ M² (that is, of j and t).
- t₁ involves Σ_u s_u Σ_y M_{uy}ℓ_y (neighbour-loop correlation, ≤ 2d²K_ℓ·L_tot) and Σ_u s_u Σ_y M_{uy}²
  (≤ 3d²·n, but equal to d·Σ M² up to loop corrections).
- t₃ = tr(M³) ≤ 2nd² is the only persistent statistic (triangles). It enters at relative weight
  ≤ 4nd²/(2N₁F) ≈ 4/(nd).
- So B_L varies within a stratum (L_tot, Σℓ², j, t) by relative O(1/(nd) + K_ℓ/(n²)). Over the ≈ d/2 + O(1)
  loop steps the cumulative loss is O(1/n + dK_ℓ/n²).

**Loop phase status.** Both the f and b counts are free (Lemmas F-loop and B-loop). Still to do:
- D-types for the loop switching (removed pairs that are double-halves or further loop pairs) and equal
  weights via Lemma BR;
- the drift lemma, which is easy: ΔL ≤ −1 + coincidences, and coincidences create doubles, not loops,
  unless v(p₄) = v(p₆), which is excluded;
- the double-loop phase (phase 0 of PC-b) in completed form.

## 39. Triple phase: Lemma F-triple, and an intrinsic imbalance unless loops are allowed (iteration 39)

**Phase structure (proposal).** Each phase is stratified only by its own defect count, and the other
defects ride along. Riding is harmless when the counts depend on the other defects only at tiny relative
weight. For the loop phase, j and t enter f_loop at O(1/n²) per unit and B_loop at O(1/(nd)) over the
typical range of j (§37–§38). The order is open; see below.

**Lemma F-triple (exact; no loops present).**
- *Move.* An ordered choice of two distinct pairs (p₁, p₂), (p₃, p₄) of a triple u₁v₁ with p₁, p₃ at u₁
  (12 choices per triple), then two oriented pairs P, Q avoiding u₁ and v₁, with six distinct vertices.
- *Claim.* f_triple = 12Σ_{triples} C, with C = A² − Σ_{x∉{u,v}} a_x² + Σ_{x<y; x,y∉{u,v}} (2M_{xy})²,
  A = 2(nd/2 − (2d − M_{uv})) and a_x = 2(d − M_{xu} − M_{xv}).
- *Check.* experiments/f_triple_check.py, results/f_triple_check.txt: enumeration = formula on 9 pairings
  with triples (test_lemma_F_triple_forward_count).
- *Freeness.* Free given t, exactly as in Lemma F-free; the local terms are O(d²) per triple.

**Obstruction found (b side, intrinsic, heuristic constants).**
- The inverse of a triple switching at y consists of: a single edge u₁v₁ (the surviving pair), an ordered
  2-path u₂–u₁–u₃ and an ordered 2-path v₂–v₁–v₃. The centres are *adjacent*.
- Anchors with u₂ = v₂ (a common neighbour of u₁ and v₁) correspond to sources whose pair (u₂, v₂) is a
  *loop*. With loops removed earlier, these anchors cannot be completed.
- Their share is ≈ 2c(u₁, v₁)/d² per edge. Averaged over edges it is ≈ 2c̄/d², where
  c̄ = 6Tri/(nd/2) is the mean codegree over edges.
  - Typical graphs: c̄ ≈ d²/n, so the share is 2/n.
  - Clique-rich graphs (e.g. near-disjoint unions of K_{d+1}): c̄ ≈ d, so the share is ≈ 2/d.
- Tri persists to the output, so by Lemma FB this is an *intrinsic* imbalance. Over the ≈ d³/(12n) triple
  steps it compounds to κ ≲ exp(−c·d²/n) for clique-rich graphs. That is superpolynomial for d ≫ √(n log n).
- Contrast with phase 3: there the centres u₁, v₁ range over *all* pairs, so the overlap term is Σ_{u≠w} c²,
  of relative weight O(1/n²) (Lemma B-free). Adjacency of the centres is what makes the triple phase worse.

**Remedy.** Allow loop-carrying sources in the triple phase. A forward triple move may use a *loop pair* as
P (a D-type "P is a loop"), which completes the u₂ = v₂ anchors. Concretely: run the triple phase *before*
the loop phase, with loops riding along. Then the u₂ = v₂ anchors come from sources with one more loop.
They carry the D-type weight, equalised by Lemma BR in the same way as jump moves.
- *Rate check.* The loop-type anchor share is ≈ 2c̄/d², up to 2/d. Its natural forward share is about
  (#loop pairs)/(nd/2) ≈ 1/n. So the boost factor needed is up to n/d. It is feasible (share ≤ 1) when
  2/d·(…) ≤ 1. The exact bound must come from Lemma BR's κ recursion.
- *New issue.* Loop-phase moves later create triples by coincidence (a new edge on an existing double). The
  loop and triple defects interact in both orders. This needs either a merged phase with 2-D strata
  (L, t), whose flow analysis would need a 2-D version of Lemma BR, or a proof that the cross-creations
  can be handled as rare D-types.

**Status.**
- Triple phase: f side free (Lemma F-triple).
- b side: needs loop-carrying sources to avoid a triangle-driven intrinsic imbalance; heuristic,
  recorded with its reason.
- Phase ordering and the interaction of loops and triples are open.

## 40. Triples during the double phase: 2-D strata needed; equal-weight flows on (j, t) open (iteration 40)

**Fact (first-order rates).** In the double-edge phase, a new edge lands on an existing double with
probability ≈ k/n ≈ 2j/n², so ≈ 8j/n² per move. Over the ≈ μ ≈ d²/4 moves this creates ≈ d⁴/(2n²) triples,
which is ≫ 1 for d ≫ √n. They are removed again by triple-part moves (forward share 12t/(4j + 12t)). The
steady-state t ≈ d⁴/(6n²) (n^{0.4}/6 at d = n^{0.6}).
- So triples cannot be excluded by rejection in phase 3. Rejection does work in the loop phase, where only
  ≈ 3d³/(4n²) triples are created, which is o(1) for d ≪ n^{2/3}.
- Strata must therefore be (j, t). Equal weights between the D-types main (→ (j−1, t)), jump (→ (j−2, t))
  and triple-part (→ (j, t−1)) need a 2-D analogue of Lemmas EW-flow and BR.

**Attempts this iteration (recorded honestly).**
1. Square linear system for c on the (j, t) grid: singular. Top strata have outflow but no inflow, so their
   c columns are empty, and |S_{j,t}| underflows.
2. LP: maximise the mass absorbed at (0, 0), subject to conservation with rejection slack z ≥ 0.
   - With raw scaling it returned loss 1.0 even in the near-1-D limit, where Lemma EW-flow guarantees
     loss 0. The cause: coefficients near (0, 0) are ≈ 10⁻⁹⁰ (|S| spans 90 orders of magnitude), below
     HiGHS's tolerance.
   - After the change of variables γ_w = c_w·|S_{main source of w}|, HiGHS failed with status "Not Set".
3. *Conclusion:* no numerical evidence either way. The script is kept as experiments/ew_2d_check.py, marked
   INCONCLUSIVE.

**What to try next (proof first).**
- *2-D cut argument.* Order the strata by Λ = j + 2t. Every D-typed move lowers Λ by 1 or 2, so cuts
  {Λ ≥ s} are crossed once, as in Lemma EW-flow. Within a Λ-level the strata differ in t, and the
  equal-weight conditions couple neighbouring t. A recurrence over Λ with vector unknowns (c_{·,t}) may
  work. Positivity needs a matrix version of condition (★), plausible because the t-couplings are weak:
  shares 12t/(4j) and 8j/n².
- *Alternatively,* keep strata = j with t as a coordinate of the potential h (WA-pt), and absorb the
  t-dependence of f and B as bound slack. The f dependence on t is first order (12tA² vs 4jA²), so this
  needs UB per (j, t) anyway.

**Status:** open. Route 1″ for d ≫ √n needs this 2-D equal-weight result, besides the items already listed.

## 41. 2-D equal weights: zero-loss is overdetermined; slack only near j = 0 (iteration 41)

**Per-state balance on (j, t)** (Lemma BR's (PS), extended). For non-absorbing states,
m + c_{j,t}·B(j,t) = c_{j−1,t}·UB_m(j,t) + c_{j−2,t}·UB_J(j,t) + c_{j,t−1}·UB_T(j,t).
- Unknowns: c_{j,t}, for all strata that receive inflow. In the truncated grid, the top row's weight is
  pinned to 0, as in Lemma BR.
- Equations: one per non-absorbing stratum, i.e. all strata except (0, 0).

**Structural fact (counting, proved).** In 1-D the system is square: H unknowns c₀..c_{H−1} and equations
s = 1..H. In 2-D, the strata (0, t) with t ≥ 1 are non-absorbing (they have triple-part outflow), so they add
T_max equations, while the unknowns stay one per stratum below the top row. So exact equal weights with *no
rejection at all* is overdetermined by T_max equations. Some slack (rejection) is unavoidable in 2-D.

**Where the slack goes (heuristic estimate).** The extra equations sit at j = 0 (and, in effect, at small j).
Near the end of phase 3, triples are created at rate ≈ 8j/n² per move, which tends to 0, and removed with
probability 12t/(4j + 12t), which tends to 1. So the mass reaching (0, t ≥ 1), or (j small, t ≥ 1), is small.
Equivalently, by the time doubles run out, triples have essentially been removed. Concentrating the slack
there costs ≈ P(the process reaches j ≤ j₀ with t ≥ 1), which is O(j₀²/n²)·(…) small. *Not yet quantified
rigorously.*

**Numerical attempts this iteration (recorded honestly).**
1. A slice-by-slice solve (t = 0, 1, … using Lemma BR per slice, with the triple-part obligations as
   negative masses) gives negative flows. The slice decomposition is mis-specified: each slice's equations
   treat the inflow from the slice above as if it were generated inside the slice.
2. A global sparse solve of (PS) *including* the absorbing row (0, 0) gives all c < 0. Its equation
   m + c_{0,0}B = 0 forces c₀ < 0. The setup was wrong, not the method.

So these runs are not evidence against 2-D feasibility. experiments/ew_slices_check.py is marked
exploratory.

**Corrected plan.**
- *Design:* exact equal weights (Lemma BR on each t-slice, coupled through the c_{j,t−1}·UB_T terms) for
  j ≥ j₀. Below j₀, either accept b-rejection slack or switch to a short dedicated triple-removal stage.
  Its triangle issue (§39) costs at most (#remaining triples)·O(1/d), which is small because few triples
  remain.
- *Required lemma (EW-2D):* the coupled (PS) system restricted to j ≥ j₀ has a nonnegative solution, by a
  contraction or perturbation argument around the t = 0 slice. The coupling coefficients are
  UB_T/UB_m ≈ 3t/j ≤ 3t/j₀ and the triple-creation rate is 8j/n². This needs j₀ ≫ t_max, where
  t_max ≈ d⁴/(6n²) is the steady-state triple count. Mass below j₀ is handled by the short stage.

## 42. Why the slice solve fails, and what it costs (iteration 42)

**Diagnosis (from the per-state numbers, n = 400, d = 30).**
- Slice t = 0 solves exactly by Lemma BR: the (PS) residuals are at the 1e-16 level, and c_{j,0} grows from
  ≈ 1e-11 at the top to ≈ 1e75 at j = 0, because all mass funnels into few states.
- In slice 1 the state (0, 1) can leave only by triple-part moves into (0, 0). Under equal weights these
  anchors must carry c_{0,0}, the same weight as the heavily loaded main anchors. That forces
  h_{0,1} = c_{0,0}·UB_T(0,1), i.e. h_{0,1}/h_{0,0} ≈ 12A²/B ≈ 12/d².
- The natural ratio is (M_{0,1}/M_{0,0})/τ. Here M_{0,1}/M_{0,0}, the chance that a triple survives until
  the doubles are gone, is tiny, ≈ (creation rate near the end) = O(1/n²). So the required density cannot
  be supplied.
- *Conclusion:* exact equal weights are infeasible at small j, consistent with the counting fact of §41.
  This is a real property of the scheme, not a solver artefact.

**What the alternative costs (heuristic, worst case).**
- Below some j₀, let the triple-source anchors carry their natural weight, which is ≈ 0 relative to c.
  Then W(y) ≈ c·(B(y) − N_T(y)), where N_T(y) counts the completed anchors whose centres are *adjacent*,
  i.e. whose sources have a triple.
- N_T is a sum over edges of products of 2-path counts, minus overlaps through common neighbours. Its
  relative variation is ≤ c̄/d² ≤ 1/(6d) in the worst (clique-rich) case. Its share of B is ≈ d/n.
- So the per-step b-loss in this region is ≲ (d/n)·(1/(6d)) = 1/(6n).
- *Where equal weights fail.* At level j the triple mass fraction is about t(j) ≈ (creation 8j/n²)/(removal
  share 3/j) = 8j²/(3n²). Equal weights are feasible only where this fraction is at least comparable to the
  anchor share d/n, i.e. for j ≳ j₀ := √(3nd/8). So the lossy region has ≈ √(nd) steps.
- *Cumulative loss:* ≲ √(nd)/(6n) = O(√(d/n)), which is bounded for every d ≤ n.
- Above j₀, equal weights are needed. The perturbative EW-2D (coupling of the t-slices through T-type
  obligations of relative size ≈ 12A²c/(cB) = 12/d²) is the remaining proof task. The obstruction shown
  above (starved (0, t) states) does not arise there, because the triple mass is plentiful.

**Status.**
- The 2-D equal-weight question is reduced to:
  - (a) a perturbative lemma for j ≥ j₀ ≈ √(nd);
  - (b) the lossy end region, with heuristic cost O(√(d/n)).
- Both are consistent with the n^{3/4} horizon of the double phase.

## 43. Under-weighting principle: triple-part anchors need no equal weights (iteration 43)

**Numerics (results/ew_threshold.txt; per-state slice model of §42 with triple creation).** Bisecting the
smallest j₀ for which exact equal weights (main, jump *and* triple-part) are feasible on j ≥ j₀:
- d = 30: j₀/μ = 0.53, 0.66, 0.70, 0.71 for n = 400, 1600, 6400, 25600;
- d = √n: j₀/μ ≈ 0.60–0.64 for d = 16..48.

So exact equal weights for triple-part anchors are infeasible on a *constant fraction* of the phase. A
worst-case accounting (≤ 1/(6n) per step) would then give ≈ d²/(34n), back to the √n barrier. My §42
threshold √(3nd/8) was wrong; it ignored the depletion of triple mass below the bulk.

**The correct accounting (Lemma UW).**
- *Setting.* Under weighted acceptance the visit density is *constant on each stratum* (Lemma WA-cyc).
  So the mass passing through a stratum is uniform over its states, and the b-rejection loss at a step is
  E_unif[(W(y) − L)/W(y)] with L = min_y W(y). Only *min versus mean* of W matters, not the full range.
- *Lemma UW.* Suppose a class of anchors with per-target count N(y) carries weight r·c instead of c, with
  r ≤ 1 ("under-weighted"). Then W(y) = c·(B(y) − (1 − r)N(y)), and the extra loss over the equal-weight
  case is at most (1 − r)·(max_y N(y) − E_unif N(y))/min B. If instead r > 1 ("over-weighted"), the extra
  loss is (r − 1)·(E_unif N − min_y N)/min B.
  - *Proof.* L ≥ c·(min B − (1 − r)max N), and E W ≤ c·(E B − (1 − r)E N). The B part is the equal-weight
    loss already accounted for. ∎
- *Application to triple-part anchors.* Always choose r ≤ 1, which is feasible: lowering the triple-part
  rate is always allowed. The leftover rate goes to self-loop normalisation, which loses no mass.
  - The completed triple-source anchors N_T(y) are maximised by triangle-free targets, because the
    overlaps through common neighbours of the adjacent centres are excluded.
  - So max N_T − E N_T ∝ E_unif[Tri]·d² ≈ (d³/6)·d², a first moment over uniform states of the stratum,
    which is essentially a configuration-model calculation.
  - Relative to B ≈ n²d⁴ this is O(d/n²) per step. Cumulatively it is O(μ·d/n²) = O(d³/n²), bounded for
    d ≤ n^{2/3}.
- Clique-rich graphs, which §39–§42 worried about, sit on the *high* side of W. They lose only their own
  excess, which by uniformity is a negligible share of the mass.

**Consequences.**
1. No 2-D equal-weight lemma is needed for triple-part types. Within each t-slice, only main and jump need
   exact equal weights (Lemma BR, 1-D). Triple-part rates are set at or below the equal-weight level and
   computed by WA-iter. Exactness holds for any choice.
2. This principle also corrects §21 and §42 bookkeeping. An intrinsic obstruction (Lemma FB) arises only
   when the *low* side of W is far from the mean. For GW's family the low side was Paley-like (few 4-cycles,
   −2/n per step), hence the obstruction. For under-weighted triple anchors the low side is triangle-free,
   which is close to typical.
3. The horizon of route 1″ becomes min(n^{2/3} (from the d³/n² term), n^{3/4} (Lemma NC), n/64 (Lemma SV)),
   so n^{2/3} up to log factors, *heuristically*. The remaining rigorous items are the first-moment bound
   E_unif[Tri] for the relevant strata and the items listed before.

## 44. Lemma TRI: triangles under the uniform law on a stratum (iteration 44)

**Setting.** S is a stratum: pairings on n vertices of degree d with prescribed defect data (j doubles,
t triples, no loops), possibly with per-vertex caps on doubles. P is the uniform law on S. Tri is the number
of triangles of the underlying simple graph.

**Lemma TRI.** Let F_lo := nd − 4j − 6t − 4d − 4d², and assume F_lo > 0. Then
E_P[Tri] ≤ C(n, 3)·(d²/F_lo)³ + (j + t)·d = (d³/6)(1 + O(d/n + j/(nd) + t/(nd))) + (j + t)·d.

*Proof.*
- *Triangles using a multi-edge.* A multi-edge ab lies in at most codeg(a, b) ≤ d triangles. There are
  j + t multi-edges, so these triangles number at most (j + t)d, deterministically.
- *All-single triangles.* Fix distinct a, b, c. Let X be the pairings in S in which ab, bc and ca are single
  edges, and Y those in which bc and ca are single and ab is absent.
  - *Switching X → Y.* Take the pair (p, q) forming ab (p at a, q at b). Take an oriented single pair (r, s)
    with v(r), v(s) ∉ {a, b} and v(r) ≠ v(s), such that a ≁ v(r) and b ≁ v(s). Replace {pq, rs} with
    {pr, qs}.
  - *It stays in S and in Y.* Only single edges are removed and added, so the multiplicities, j, t and the
    caps are unchanged. ab becomes absent. bc and ca survive, because rs avoids a and b, and the new edges
    are not ca or cb (they would be doubles, which are excluded by a ≁ v(r) and b ≁ v(s), as c ∼ a, b).
  - *Forward count* from any x ∈ X is at least F_lo:
    - the oriented single pairs avoiding a and b number at least 2(nd/2 − 2j − 3t − 2d);
    - those with v(r) ∈ N(a) or v(s) ∈ N(b) number at most 4d².
  - *Reverse count* into any y ∈ Y is at most d²: choose the pair at a giving the new edge a–v(r) (at most
    d) and the pair at b (at most d).
  - Hence |X|·F_lo ≤ |Y|·d², i.e. P(ab single | bc, ca single) ≤ d²/F_lo.
  - The same switching, conditioned on fewer edges, gives P(bc single | ca single) ≤ d²/F_lo and
    P(ca single) ≤ d²/F_lo.
  - Multiplying, P(abc is an all-single triangle) ≤ (d²/F_lo)³.
- *Conclusion.* Summing over the C(n, 3) triples gives the claim. ∎

**Check.** experiments/tri_stratum_check.py, results/tri_stratum_check.txt. Configuration-model samples
(uniform over pairings) grouped by j:
- n = 100, d = 8: mean Tri ≈ 51–55 for every j;
- n = 150, d = 12: ≈ 194–210 for every j.

These sit at about 0.64·d³/6 and are far below the bound (683 and 2304), with no trend in j.

**Consequence (Lemma UW + TRI).** For under-weighted triple-source anchors in phase 3:
- max N_T − E N_T ≤ C·d²·E[Tri] + (non-triangle terms of relative size O(1/(nd)), as in Lemma B-range′).
- The per-step extra loss is therefore O(d²·d³/(n²d⁴)) = O(d/n²). Over μ steps it is O(d³/n²).
- This is now rigorous up to the explicit constant C in the N_T-versus-Tri bound. That bound is a direct
  inclusion–exclusion like Lemma B-free, restricted to adjacent centres, with the overlap term
  Σ_{edges} c(u, v) = 6Tri; it is not yet written out.

## 45. Lemma NT: the triple-source anchor count against triangles (iteration 45)

**Lemma NT (simple d-regular targets).** The number of completed triple-source anchors is
N_T = Σ_{ordered edges uv} [((d−1)(d−2))² − 4c_{uv}(d−2)² + 2c_{uv}(c_{uv} − 1)].
Each anchor consists of an ordered edge (u, v), ordered 2-paths u₂–u–u₃ (u₂, u₃ ∈ N(u)∖{v}) and v₂–v–v₃
(v₂, v₃ ∈ N(v)∖{u}), with six distinct vertices.

*Proof.* Per ordered edge, the unrestricted count is ((d−1)(d−2))². Remove the overlaps
E₁: u₂ = v₂, E₂: u₂ = v₃, E₃: u₃ = v₂ and E₄: u₃ = v₃. Each needs a common neighbour of u and v, and there
are c = c_{uv} of them.
- |E_i| = c(d−2)².
- The only nonempty pairwise intersections are E₁ ∩ E₄ and E₂ ∩ E₃, each of size c(c − 1). The others force
  u₂ = u₃ or v₂ = v₃.
- There are no triple intersections.

So the union has size 4c(d−2)² − 2c(c − 1). ∎

*Check.* experiments/nt_check.py, results/nt_check.txt: formula = brute force on rand(12, 4), rand(14, 6),
L₃(5) and Paley(13) (test_lemma_NT_triple_source_anchor_count).

**Corollary.** Write A₀ := nd((d−1)(d−2))². Use Σ_{ordered edges} c = 6Tri and Σ c² ≤ d·Σ c = 6d·Tri. Then
N_T(y) = A₀ − (24(d−2)² + 12)Tri + 2Σc², and so for d ≥ 3:
- max_y N_T ≤ A₀, since −24(d−2)²Tri + 12d·Tri ≤ 0;
- A₀ − N_T(y) ≤ (24(d−2)² + 12)·Tri(y).

Hence, by Lemmas UW and TRI, the per-step extra loss from under-weighting triple-source anchors is at most
(24d² + 12)·E[Tri]/min B ≤ (24d²)(d³/6)(1 + o(1))/(n²d⁴(1 − o(1))) = (4 + o(1))·d/n².
Over μ ≈ d²/4 steps this totals ≤ (1 + o(1))·d³/n². That is O(1) for d ≤ n^{2/3}, now with an explicit
constant (simple-graph targets). For multigraph targets the same inclusion–exclusion holds with
multiplicity weights. The corrections are local to doubles and of relative size O(K/d); not written.

## 46. Phase structure of route 1″ settled: no separate triple phase (iteration 46)

**Observation.** The triple-phase obstruction of §39 came from a *dedicated* triple phase. There every
anchor is a triple-source anchor, so W(y) ∝ N_T(y). By Lemma NT, N_T is smallest on clique-rich targets, so
the low side of W lay far below the mean, an intrinsic imbalance by Lemma FB. If instead triples are removed
*inside* the multi-edge phase by triple-part moves, their anchors are a small class (share ≈ d/n) within the
free total B. With under-weighting (r ≤ 1, Lemma UW), clique-rich targets lie on the *high* side of W, and
the cost is ≤ (1 + o(1))·d³/n² (Lemmas NT and TRI). So no separate triple phase is needed.

**Phase structure.**
- *Phase L (loops).*
  - Stratum: the loop profile (L_tot, number of vertices with ℓ_v = 2). Double loops are simply ℓ_v = 2, and
    the loop switching removes one loop pair at a time (Lemma F-loop counts 2ℓ_v·C(v)).
  - Doubles, triples and quadruples ride along. Coincidences may create them, which is harmless: they
    enter f_loop at O(1/n²) and B_loop at O(1/(nd)) (§37–§38).
  - Removal-pattern types (removed pairs that are double-halves, or loop pairs) are either equalised by
    Lemma BR in 1-D, or under-weighted where Lemma UW applies.
- *Phase M (multi-edges).*
  - Strata (j, t, w) for doubles, triples and quadruples, with t, w small.
  - Main and jump moves are exactly equal-weighted within each (t, w)-slice (Lemma BR).
  - Triple-part and quadruple-part removals are under-weighted (Lemma UW). Their anchor classes are
    triangle- or codegree-driven with high-side extremes (Lemma NT and its analogues).
  - Created coincidences are not differentiated (§31, Lemma NC).
  - Drift: Lemma SV with Λ = j + 2t + 3w.

**Initial set.** Take configuration-model pairings with:
- no loop of multiplicity ≥ 3;
- no edge of multiplicity ≥ 5;
- per-vertex double cap K;
- Λ ≤ H and loop and triple counts within their bulk ranges.

The excluded events have probabilities ≈ d³/(48n²) (triple loops), d⁵/(240n³) (5-fold edges), and e^{−Ω(K)}.
So for d ≤ n^{3/5−δ} the initial set has probability 1 − o(1) under the configuration model, and its
acceptance costs O(1). The standard first-moment computation gives this; it is to be written out.
- Horizon of this design: min(n^{3/5} (multiplicities ≤ 4), n^{2/3} (Lemmas NT and TRI), n^{3/4} (Lemma NC),
  n/64 (Lemma SV)) = n^{3/5}.
- So route 1″ is aimed at **d ≤ n^{3/5−δ}**: partial credit beyond √n, not the full range.

**Remaining work for a theorem at d ≤ n^{3/5−δ}:**
1. Multiplicity-weighted versions of Lemmas NT and NC for phase-M targets (local corrections, O(K/d)),
   and quadruple-part analogues.
2. Phase L: removal-pattern types and Lemma BR there, a drift lemma, and the 5-vertex completability
   check (no adjacent-centre issue, since the loop inverse has a single centre).
3. The initial-set first-moment bounds (above).
4. Explicit constants: C₀ in Lemma NC, (★) and R_s in Lemma BR, B_min.
5. Assembly: a single algorithm statement and a proof that combines Lemmas WA-iter, BR, UW and SV with the
   count lemmas and the loss bounds into an expected polynomial running time.

## 47. Lemma INIT: the initial set has probability 1 − o(1) for d ≤ n^{3/5−δ} (iteration 46, continued)

**Setting.** The configuration model with M = nd points; P is the uniform law over pairings. The first-moment
bound uses the fact that a fixed set of k disjoint point-pairs appears with probability
1/((M−1)(M−3)⋯(M−2k+1)) ≤ (M − 2k)^{−k}.

**Lemma INIT.** For d ≤ n^{3/5−δ} and n large:
1. E[#loops of multiplicity ≥ 3] ≤ n·C(d, 6)·15/(M − 6)³ ≤ (1 + o(1))·d³/(48n²) = o(1).
2. E[#vertex pairs with multiplicity ≥ 5] ≤ C(n, 2)·C(d, 5)²·5!/(M − 10)⁵ ≤ (1 + o(1))·d⁵/(240n³) = o(1).
3. With λ := (d − 1)²/n (an upper bound on the mean number of doubles at a vertex), K := ⌈e²λ + 2 log n⌉ and
   any vertex v, P(v lies in ≥ K doubles) ≤ C(d, 2)^K·C(n, 1)^K·2^K/(K!·(M − 4K)^{2K})·(…) ≤ (eλ'/K)^K with
   λ' = λ(1 + o(1)). Hence E[#vertices with k_v ≥ K] ≤ n·e^{−K} = o(1).
4. The numbers of doubles, triples, quadruples and loops are concentrated, with standard deviations
   O(√mean), by second-moment bounds. So the caps Λ ≤ H := μ + C√(μ log n) and the analogous caps for t, w
   and L_tot hold with probability 1 − o(1).

*Proof.*
- (1) A triple loop at v uses 6 of v's d points, matched into 3 pairs in 15 ways. Each configuration has
  probability ≤ (M − 6)^{−3}. Multiply by n and simplify:
  n·d⁶/720·15/(nd)³ = d³/(48n²).
- (2) A 5-fold edge between u and w chooses 5 points at each and matches them in 5! ways. The probability
  is ≤ (M − 10)^{−5}, so the count is ≤ (n²/2)·(d⁵/120)²·120/(nd)⁵ = d⁵/(240n³).
- (3) Being in ≥ K doubles requires K disjoint double edges at v. Choose 2K points of v and K partners; each
  configuration has probability ≤ (M − 4K)^{−2K}. Bounding the number of choices by (d²n/2)^K·2^K/K! gives
  ≤ (e·d²n/(M²)·(1 + o(1))/K)^K ≤ (eλ'/K)^K ≤ e^{−K}, since K ≥ e²λ'.
- (4) Standard: for d = o(n^{2/3}) the counts of doubles and triples have variances of order their means,
  by the second-moment computation for disjoint pairs of structures. Chebyshev, or Janson's inequality,
  then gives the caps. ∎

(This is standard configuration-model bookkeeping, recorded here so the assembly can cite it. Item (4) is
stated at the precision needed, but its second-moment details are not written out.)

**Consequence.** Restricting the initial pairing to the initial set costs a factor 1 − o(1) in success
probability. Item 3 of §46 is done, except for the details of (4).

## 48. Lemma LP: the loop phase needs no equal-weight lemma (iteration 47): item 2 of §46

**Move types in phase L.**
- *Main:* the loop pair (p₁, p₂) at v plus two non-loop pairs P, Q. This lowers L_tot by 1.
- *Loop-jump:* P or Q is itself a loop pair (at w). This lowers L_tot by 2. In the target the anchor is the
  overlap configuration a = x of Lemma B-loop: the 2-path (w, v, z) and the pair (w, b).
- *Removed pairs that are double-halves* change j, which only rides along. They are not a separate type
  w.r.t. L, since source and target levels are the same as for main.
- *No lateral or up moves in L.* The three new edges join distinct vertices, so no coincidence creates a
  loop. Hence ΔL_tot ≤ −1 for every performed move.

**Lemma LP.** In phase L, run weighted acceptance (Lemmas WA-cyc and WA-iter) with:
- strata = (L_tot, number of double loops);
- main rate ρ_m(L) = c_{L−1}·UB_m(L)/h_L;
- loop-jump rate ρ_J(L) ≤ c_{L−2}·UB_J(L)/h_L (under-weighted, r ≤ 1);
- the rest of the rate as self-loop, normalised away.

Then:
- (i) the output of phase L is exactly uniform on each stratum of the next phase's initial distribution (any
  parameters);
- (ii) the number of moves is at most L₀ ≤ (d − 1)/2 + O(√(d log n)) on the initial set;
- (iii) the success-probability loss over the phase is O(L₀·(1/(nd) + K_ℓ/n²)) = O(1/n + d^{1/2}/n²) = o(1).

*Proof.*
- (i) This is Lemma WA-cyc with these rates. h_L = m + c_L·B_min(L) is computed top-down (L decreases
  strictly, so WA-iter with one pass is exact).
- (ii) This follows from ΔL ≤ −1 together with Lemma INIT (4).
- (iii) The per-step losses are:
  - f-slack, O(1/(nd)), by Lemma F-loop (free given the loop profile; j and t enter at O(1/n²));
  - b-slack of the main anchors, O(1/(nd)), by Lemma B-loop (the only persistent statistic, tr M³, has
    relative weight ≤ 4/(nd));
  - the loop-jump under-weighting term from Lemma UW, (1 − r)(max N_LJ − E N_LJ)/min B.

  The loop-jump count is N_LJ(y) = Σ_{(x,v,z)} w·(oriented non-loop pairs at x avoiding v, z). It is a sum of
  local degree and multiplicity products, like the t₁ term of Lemma B-loop. So max − mean is
  O(d²K_ℓ + d²)·F, and relative to min B ≈ n²d³ this is O(K_ℓ/n²). No persistent cycle statistic enters,
  because a = x is a *vertex* identity, not an adjacency. Summing over L₀ steps gives (iii). ∎

**Contrast with phase M.** In phase M, jump anchors (u₂ ∼ v₂) *are* adjacency-driven (4-cycles), so their
weights must be equalised (Lemma BR). An extreme of either sign would otherwise sit at atypical graphs. In
phase L the only alternative type is vertex-identity-driven, so under-weighting suffices.

**Status.** Item 2 of §46 is done, modulo writing out the N_LJ formula; the bound above uses the same
inclusion–exclusion as Lemma B-loop. Remaining items: 1 (multigraph versions of Lemmas NT and NC, and
quadruple analogues), 3 (the INIT concentration details), 4 (constants), 5 (assembly).

## 49. End-to-end exact check of the route-1″ pipeline (iteration 47, continued)

**Implementation** (experiments/pipeline_exact.py).
- *Start:* uniform over *all* pairings (configuration model, loops and doubles included, no initial
  restriction at d = 2).
- *Phase L:* completed loop switchings (loop pair at v plus two non-loop pairs, five distinct vertices, all
  coincidences allowed).
- *Phase M:* the completed d-switching family with jump moves (§24).
- Strata (L, j); weighted acceptance with exact minima (Lemma WA-cyc); UB = max f per stratum; rate 0.95.
- The exact law is computed by a sparse linear solve.

**Result** (results/pipeline_exact.txt):

| n, d | states | loop moves | max \|V − h\|/h | output spread | success |
|---|---|---|---|---|---|
| 6, 2 | 10,395 | 345,600 | 1.7e-15 | 2.9e-15 | 0.8452 |
| 7, 2 | 135,135 | 8,467,200 | 4.1e-15 | 3.1e-15 | 0.8915 |

- The whole pipeline, from the raw configuration model to simple graphs, is *exactly uniform*. It passes
  the harness requirement (test_route1pp_pipeline_exact_uniformity, n = 6).
- The success probability is *per attempt from all pairings*; it is not restricted to an initial set.
- *Limits of this check.* d = 2 has no triples or quadruples, and no lateral coincidences of the
  adjacent-centre kind. The sizes are far from asymptotic. It confirms exactness and correct wiring of the
  phases, not the efficiency bounds.

## 50. Lemma COMB: from per-stratum losses to the success probability (iteration 48): step 14 of PC-c

**Setting.**
- A weighted-acceptance scheme (Lemma WA-cyc) has strata 𝒮 and a uniform initial mass m on the initial
  set 𝒜.
- For each stratum s define:
  - the *offered* inflow density W(y), y ∈ s;
  - the acceptance level L_s ≤ min_{y∈s} W(y);
  - the *f-pass* E_unif[f]/UB_s.
- Let ε_s := 1 − L_s/E_{y∼unif(s)}[W(y)] and φ_s := 1 − E_{x∼unif(s)}[f(x)]/UB_s, where f and UB are taken
  per type and averaged with the rates.

**Lemma COMB.** Let T be the number of moves of the *lumped offered chain* defined below. If
sup_s (ε_s + φ_s) ≤ ε, then P(success per attempt) ≥ P(𝒜)·(1 − ε)^{E[T]}. If moreover E[T] ≤ τ, then
P(success) ≥ P(𝒜)·e^{−2ετ} for ε ≤ 1/2.

*Proof.*
- *Mass is uniform within strata.* By Lemma WA-cyc the expected visits are h_s on every state of s. So the
  mass that leaves s by each move type, and the offered mass it sends to each target stratum s′, depend only
  on s.
- *The lumped offered chain.* Define a killed Markov chain on 𝒮. From s it is killed with probability φ_s
  (f-rejection). Otherwise it moves to s′ with probability equal to the fraction of offered outflow from s
  that goes to s′. On arrival at s′ it is killed with probability ε_{s′}, the b-rejection fraction:
  accepted inflow |S_{s′}|L_{s′} over offered inflow |S_{s′}|·E W.
- *Equality of laws.* The chain's absorption probability at the output stratum equals the scheme's success
  probability, by induction over the mass balance h_s = m + L_s.
- *Bounding the absorption probability.* It is P(𝒜)·E[Π_i (1 − κ_i)], where κ_i ≤ ε are the kill
  probabilities met along the unkilled path of the lumped chain. This is at least P(𝒜)·E[(1 − ε)^T], which
  by Jensen's inequality (x ↦ (1 − ε)^x is convex) is at least P(𝒜)(1 − ε)^{E[T]}. ∎

**Bounding E[T].** The unkilled lumped chain moves as the *offered* moves, averaged over uniform states. By
Lemma SV its potential satisfies E[ΔΛ] ≤ −1/2 from every state, hence also from every stratum average. So
E[T] ≤ 2Λ₀,max. For phase L, ΔL ≤ −1 gives T ≤ L₀.

**Plugging in (route 1″, phase M).** From the lemmas:
- φ_s = O(K/(n²d)) (Lemmas F-main and F-jump, f free);
- ε_s = O(1/(nd)) (Lemma B-range′) + O(K/n² + K²/(n²d)) (Lemma NC) + O(d/n²) (Lemmas UW, TRI and NT).

With E[T] ≤ 2H ≈ d²/2: ε·E[T] = O(d/n + d²K/n² + d³/n²) = O(1) for d ≤ n^{2/3}/polylog. Phase L contributes
O(L₀/(nd) + L₀K/n²) = o(1). So per-attempt success is Ω(1) and the expected number of attempts is O(1).

**Exact check** (experiments/comb_check.py, results/comb_check.txt). Completed-family phase, d = 2:
- n = 6: exact success 0.5205 ≥ COMB bound 0.4982;
- n = 7: exact success 0.5442 ≥ COMB bound 0.5277.

In both cases sup(ε_s + φ_s) = 0.050, which is exactly the 5% rate slack: at d = 2 the completed counts are
constant on strata. Test: test_lemma_COMB_success_bound.

**Effect on the PC-c checklist.** Step 14 is proved *conditional* on the per-stratum bounds (steps 3, 7, 9,
10 and 12). Note that ε_s is a *min-versus-mean* quantity, which is exactly what Lemma UW and the count lemmas
bound. Worst-case-over-states bounds are never needed; that is the role of uniformity.

## 51. Lemma B-range″: inverse counts for any multiplicities (iteration 49): step 9 of PC-c

**Exact formula (any loopless multiplicities).** With σ_v := Σ_x M_{xv}², N := M∘M and
F := Σ_v (d² − σ_v):

B = F² − 9Σ_x (d² − σ_x)² + 2Σ_{u,v} M_{uv}(d − M_{uv})[4M_{uv}(d − M_{uv}) + 2(M²)_{uv}]
  + Σ_{u≠w} (M²)_{uw}[4M_{uw}(d − M_{uw}) + 2(M²)_{uw}]
  − 2[Σ_v (σ_v² − Σ_u M_{uv}⁴) + Σ_{u≠w} M_{uw}((NM)_{uw} + (MN)_{uw})].

- *Proof.* This is the weighted inclusion–exclusion of Lemma B-range′, written without assuming
  M ≤ 2. The weighted 2-paths through x number W_x = 3(d² − σ_x): d² − σ_x as the middle, and
  Σ_v M_{xv}(d − M_{xv}) = d² − σ_x as each end. The pair and triple overlap weights are unchanged. ∎
- *Check.* experiments/b_range_general.py, results/b_range_general.txt: formula = brute force on 12
  multigraphs with triples (test_lemma_B_range_general_multiplicity).

**Lemma B-range″.** Let m be the maximum multiplicity (m ≤ 4 on the initial set of §47). Split B = Φ + G,
where Φ collects the terms that depend only on the *vertex multiplicity profile*. With
σ_v − d = 2k_v + 6t_v + 12w_v (doubles, triples and quadruples at v), Φ is a function of (j, t, w) and of
q′ := Σ_v (σ_v − d)², which generalises q. The terms in Φ are F, Σ(d² − σ)², Σσ², Σ_u M⁴ and
Σ M²(d − M)². Then, within a stratum (j, t, w, q′), B varies by at most
10m·nd³ + 4m²nd² = (10m + o(1))·nd³, i.e. relatively by ≤ (10m + o(1))/(nd) (≤ 40/(nd) for m = 4).

*Proof.* Using (M²)_{uv} ≤ m·d, N ≤ mM entrywise and tr(M³) = Σ M_{uv}(M²)_{uv} ≤ m·d·nd:
- 4Σ M(d − M)(M²) ∈ [0, 4d·tr M³] ⊆ [0, 4mnd³];
- Σ_{u≠w}(M²)·4M(d − M) ∈ [0, 4mnd³];
- 2Σ_{u≠w}(M²)² ∈ [2F, 2md·F], with F ≤ nd², so its range is ≤ 2mnd³;
- 2Σ M(NM + MN) ∈ [0, 4m·tr M³] ⊆ [0, 4m²nd²].

Adding the ranges gives the claim. Here min B ≥ F² − 9n d⁴ − O(m²nd²) ≈ n²d⁴. ∎

**Consequence.** Step 9 of PC-c is proved for all multiplicities up to 4. Phase-M strata use q′ in place of
q; the q-potential arguments of §18 apply verbatim, since q′ enters Φ exactly as q did.

## 52. Lemma F-multi: forward count for removing part of any multi-edge (iteration 49, continued): step 8 of PC-c

**Lemma F-multi.** The moves "remove two (ordered) pairs of a multiplicity-m edge uv, with p₁, p₃ at u, plus
two further oriented pairs, with six distinct vertices" number Σ_{edges of multiplicity m} 2m(m−1)·C(u, v),
where C(u, v) = A² − Σ_{x∉{u,v}} a_x² + Σ_{x<y; x,y∉{u,v}} (2M_{xy})², A = 2(nd/2 − (2d − M_{uv})) and
a_x = 2(d − M_{xu} − M_{xv}).
- *Proof.* There are m(m−1) ordered choices of (p₁, p₃) among the m pairs at u, times 2 orientations. C is
  the inclusion–exclusion of Lemma F-free, unchanged since it depends on uv only through M_{uv}. ∎
- *Checks.* m = 2 is Lemma F-free; m = 3 is Lemma F-triple (9 pairings); m = 4 by enumeration on 4 pairings
  with quadruples, (n, d) ∈ {(7, 4), (8, 5)} (experiments/f_multi_check.py, results/f_multi_check.txt).
- *Freeness.* As in Lemma F-free, C is a function of (j, t, w) up to local O(d²) terms, so the relative
  variation is O(1/(n²d)) within a stratum.

**Effect on the PC-c checklist.** Step 8 is proved for all removal patterns up to multiplicity 4. (The jump
type with a triple- or quadruple-half as the further pair is covered the same way as Lemma F-jump, with
D_s counting the oriented halves of each multiplicity class.)

## 53. Lemma N-LJ: the loop-jump anchor count (iteration 50): step 7 of PC-c

**Lemma N-LJ (exact).** At a phase-L target with non-loop multiplicities M and loop counts ℓ, define
s_x = d − 2ℓ_x. The loop-jump anchors are a weighted 2-path (x, v, z), x ≠ z, with weight M_{xv}M_{vz}, times
a further non-loop pair (x, b) with b ∉ {v, z}, with weight M_{xb}. In the source, the two pairs at x formed
a loop. Their number is
N_LJ = Σ_{x,v} M_{xv}(s_x − M_{xv})(s_v − M_{xv}) − tr(M³).
- *Proof.* For fixed (x, v): Σ_{z≠x} M_{vz} = s_v − M_{xv}. The pairs at x avoiding v and z number
  s_x − M_{xv} − M_{xz}. Expanding gives Σ_{x,v} M_{xv}[(s_x − M_{xv})(s_v − M_{xv}) − (M²)_{xv}], and
  Σ_{x,v} M_{xv}(M²)_{xv} = tr(M³). ∎
- *Check.* experiments/nlj_check.py, results/nlj_check.txt: formula = brute force on 12 targets with loops
  (test_lemma_NLJ_loop_jump_anchor_count).

**Bound for Lemma LP (iii).**
- The first sum is a function of the loop and multiplicity profiles up to neighbour-loop correlations
  Σ_{x,v} M_{xv}ℓ_xℓ_v ≤ dK_ℓ·L_tot·2.
- The persistent part tr(M³) ∈ [0, 2nd²] (m ≤ 2 in phase L at the relevant scale; in general
  tr M³ ≤ m·nd²).
- So max N_LJ − E N_LJ ≤ m·nd² + O(dK_ℓL_tot).
- Divided by min B_L ≈ 2N₁F ≈ n²d³, the per-step under-weighting cost (Lemma UW) is
  O(m/(nd) + K_ℓL_tot/(n²d²)) = O(1/(nd)).
- Over L₀ ≈ d/2 steps this totals O(1/n).

**Effect on the PC-c checklist.** Step 7 is proved.

## 54. Lemma NT′: triple-source anchors on multigraph targets (bounds) (iteration 50, continued): step 12 of PC-c

**Setting.**
- y is a phase-M target with multiplicities M ≤ m (m ≤ 4).
- A triple-source (more generally, multi-part) anchor at y consists of:
  - an ordered vertex pair (u, v) with M_{uv} ≥ 1 (the surviving pairs of the source's multi-edge);
  - weighted ordered 2-paths u₂–u–u₃ avoiding v and v₂–v–v₃ avoiding u, with six distinct vertices;
  - a multiplicity factor g(M_{uv}) ≤ 2(m+2)(m+1), which matches the forward choice count of Lemma F-multi.
- Notation: P_u(v) := Σ_{u₂≠u₃; u₂,u₃≠v} M_{uu₂}M_{uu₃}, the weighted 2-paths at u avoiding v, and
  A(y) := Σ_{(u,v): M_{uv}≥1} g(M_{uv})·P_u(v)·P_v(u).

**Lemma NT′.**
- A(y) − 4g_max·d²·Σ_{(u,v): M_{uv}≥1} (M²)_{uv} ≤ N_T(y) ≤ A(y).
- Σ_{(u,v): M_{uv}≥1} (M²)_{uv} ≤ m²·(6Tri(y) + 2(j + t + w)d).
- Hence max_y N_T − E_unif N_T ≤ (max A − E A) + 4g_max·m²·d²·(6E[Tri] + 2(j + t + w)d).

*Proof.*
- *Upper bound.* Drop the distinctness between the two 2-paths. A(y) then counts a superset, with the same
  weights.
- *Lower bound.* The excluded configurations share a vertex between {u₂, u₃} and {v₂, v₃}, which must then be
  a common neighbour w of u and v. There are four ways to place w. Each has weight at most
  M_{uw}M_{vw}·(d·m)·(d·m)/m² for the other two endpoints, so the total is ≤ 4d²·(M²)_{uv}·g(M_{uv}).
- *Codegree sum.* Σ_{(u,v): M_{uv}≥1} (M²)_{uv} counts weighted 2-paths u–w–v between adjacent u, v. Each
  is a triangle of the underlying simple graph (≤ m² weight), or uses a multi-edge as uv. The latter number
  ≤ m²·2(j + t + w)d. ∎

**Variation of A.** A(y) is a sum over adjacent pairs of products of vertex-profile functions. With
P_u(v) = (s′_u)² − σ′_u ± O(m·d), its non-profile part involves correlations of the profiles k, t, w
across edges (Σ_{u∼v} k_uk_v and similar), as in Lemma NC. Hence (max A − E A) ≤ C·m²·d⁴·(j + t + w)·K.
Relative to min B ≈ n²d⁴ times the anchor share, this is O(m²K(j + t + w)/n²·(1/(nd))·nd) =
O(m²K·(j + t + w)/(n²)) per unit share. Over a step the contribution is O(m²K/n²), and over μ steps
O(m²Kd²/n²), which is o(1) for d ≤ n^{2/3}/polylog.

**Consequence.** With Lemma TRI (E[Tri] ≤ d³/6(1 + o(1)) + (j + t + w)d), the per-step under-weighting cost
of multi-part anchors is O(m⁴d/n² + m²K/n²). The total is O(m⁴d³/n² + m²Kd²/n²) = o(1) for
d ≤ n^{3/5−δ}. The overlap part of step 12 is proved. The "variation of A" bound relies on the same profile-correlation
argument as Lemma NC, which is only partial (C₀ not computed). So step 12 is **partial**, with the same gap
as step 10. (Correction: an earlier wording of this paragraph said "proved".)

## 55. Lemma NC*: a crude but rigorous bound closes the C-anchor gap (iteration 51): steps 10 and 12 of PC-c

**Idea.** Lemma UW needs only r·(variation of N_C within a stratum)/min B, where r is the weight mismatch of
C-anchors. Since N_C = B(M) − B_s(G_s), we have var N_C ≤ var B(M) + var B_s. Each is bounded *separately*,
so the delicate cancellations of Lemma NC's term list are not needed. The cost is a log factor from summing
r ≲ μ/ℓ over levels.

**(a) var B(M).** By Lemma B-range″ (m ≤ 2 in phase M before triples, m ≤ 4 in general),
var B(M) ≤ (10m + o(1))·nd³.

**(b) var B_s** (simple graph G_s with degrees s_x = d − 2k_x, Lemma B_s). Write κ_x := Σ_{y∼_s x} k_y and
R₂ := Σ_{u∼_s v} k_uk_v. Note Σ_x κ_x = Σ_y k_y s_y ≤ 2jd and R₂ ≤ K·Σ_u k_u s_u ≤ 2jdK. Extract the
profile part (a function of the k-profile, hence of the stratum) term by term:
- F_s: profile.
- Σ_x W_x², with W_x = p_x − 4κ_x and p_x := s_x(s_x + 2d − 3) ≤ 3d²:
  - Σ p_x² is profile;
  - −8Σ_x p_xκ_x = −8Σ_y k_y Σ_{x∼y} p_x. Since |p_x − p(d)| ≤ 6dk_x, this equals −8p(d)Σ_y k_y s_y (profile)
    plus a correlation part of size ≤ 48d·R₂ ≤ 96jd²K;
  - 16Σ_x κ_x² ≤ 16dK·Σ_x κ_x ≤ 32jd²K.
- 2Σ_{(u,v)} (s_v − 1)·2(s_u + s_v − 2): profile, plus a correlation part 8Σ_{u∼v}(d-dependent)·k_uk_v of size
  ≤ 16d·R₂ ≤ 32jd²K.
- Cycle terms:
  - 4Σ_{(u,v)} (s_v − 1)c_{uv} ≤ 4d·6Tri_s ≤ 4nd³;
  - Σ 2c(s_u + s_w − 2)A ≤ 4d·6Tri_s ≤ 4nd³;
  - 2Σ c² ∈ [2nd(d−1)(1 − o(1)), 2nd³];
  - 24Tri_s ≤ 4nd².
- Total: var B_s ≤ 10nd³ + 160jd²K + O(nd²).

**(c) The mismatch r.** From the per-state balance (PS), c_{ℓ−1}UB_m(ℓ) ≤ h_ℓ = m + c_ℓB. So
r_ℓ := c_{ℓ−1}/c_ℓ ≤ (B + m/c_ℓ)/UB_m(ℓ).
- Below the bulk, m/c_ℓ ≪ B, so r_ℓ ≤ (1 + o(1))B/UB_m(ℓ) = (1 + o(1))·μ/ℓ.
- Above it, c_ℓ ≥ (1 − o(1))m/UB_m(ℓ+1), so r_ℓ ≤ (1 + o(1))(B + UB_m)/UB_m ≤ 2 for ℓ ≥ μ.
- Hence r_ℓ ≤ 2 + 2μ/ℓ.

**Lemma NC*.** The per-step loss from C-anchor weight mismatch at level ℓ is at most
r_ℓ·(var B(M) + var B_s)/min B ≤ (2 + 2μ/ℓ)·[(10m + 10)nd³ + 160jd²K + O(nd²)]/(n²d⁴(1 − o(1))).
- Since j = ℓ at level ℓ, the jd²K term contributes (2μ/ℓ)·160ℓd²K/(n²d⁴) = 320μK/(n²d²) ≤ 80K/n² per step.
- The nd³ term contributes ≤ (2 + 2μ/ℓ)·(10m + 10)/(nd).
- Summing over ℓ = 1..H gives a total ≤ (10m + 10)(2H + 2μ ln H)/(nd) + 80KH/n² = O(d log n/n + d²K/n²).
- This is o(1) for d ≤ n^{1−ε}/polylog. ∎

**Lemma NT′, variation of A (step 12).** A(y) = Σ_{(u,v): M_{uv}≥1} g·P_u(v)P_v(u), with
P_u(v) = (s′_u)² − σ′_u ± O(md) and s′_u = d − O(m·k_u).
- The correlation part is 16d²·g·Σ_{u∼v}k_uk_v + O(md³(k_u + k_v)) (the latter being profile).
- So max A − E A ≤ 16d²g·2jdK = 32g·jd³K.
- Relative to min B, this is 32gjK/(n²d) per step. With r ≤ 1 for multi-part anchors, summing over j ≤ H
  gives 16gH²K/(n²d) = O(gKd³/n²) = o(1) for d ≤ n^{2/3}/polylog.

**Effect on the PC-c checklist.** Steps 10 and 12 are proved with explicit (crude) constants:
- step 10 ≤ (10m + 10)(2H + 2μ ln H)/(nd) + 80KH/n²;
- step 12 ≤ the triangle bound of §54 plus 16gH²K/(n²d).

Lemma NC's finer term list (§33) is no longer needed.

## 56. Closing PC-c steps 3 and 11; COMB with level-dependent losses (iteration 52)

**Lemma COMB′ (refinement of §50).** In the lumped offered chain, let V_s be the expected number of visits
to stratum s. If every ε_s + φ_s ≤ 1/2, then
P(success) ≥ P(𝒜)·exp(−(1 + 2ε_max)·Σ_s (ε_s + φ_s)V_s).
- *Proof.* As in §50, P(success) = P(𝒜)·E[Π_i (1 − κ_i)]. Use log(1 − x) ≥ −x(1 + 2x) for x ≤ 1/2, then
  Jensen in the form E[e^X] ≥ e^{E X}, with E[Σ_i κ_i] = Σ_s (ε_s + φ_s)V_s. ∎
- *Visits per level.* In phase M a performed move leaves the level unchanged (lateral) or raises it (up) with
  probability ≤ q := 8d/n·(1 + o(1)) (Lemma SV's coincidence bound). The number of visits to a given Λ-level
  is therefore dominated by a geometric variable with return probability ≤ q, so Σ_{s at level ℓ} V_s ≤
  1/(1 − q) ≤ 2 for d ≤ n/16. In phase L, levels strictly decrease, so the visits per level are ≤ 1.
- *Consequence.* Σ_s ε_sV_s ≤ 2Σ_ℓ max_{s at level ℓ} ε_s. This is exactly the level sums used in §55
  (Lemma NC*) and §54–§45 (multi-part anchors). The sup-based bound of §50 is not needed.

**Lemma INIT′ (step 3, without concentration).** Take the cap H := ⌊nd/16⌋ on Λ = j + 2t + 3w, and keep the
caps of Lemma INIT items 1–3. Then for d ≤ n^{3/5−δ} and n large, P(𝒜) ≥ 1/2.
- *Proof.* By Lemma INIT (1)–(3), the excluded multiplicity events and the K-cap failures have total
  probability o(1). For Λ:
  E[j₀] ≤ C(n, 2)·C(d, 2)²·2/(M − 3)² ≤ (1 + o(1))(d − 1)²/4,
  and similarly E[t₀], E[w₀] = o(d²). So E[Λ₀] ≤ (1 + o(1))d²/4, and by Markov
  P(Λ₀ > nd/16) ≤ 4d/n·(1 + o(1)) = o(1). ∎
- With H = nd/16 every stratum has j ≤ nd/16. So A_s ≥ nd − 4d − 4j ≥ (3/4)nd − 4d, and all per-stratum
  bounds (§27–§55) hold with constants changed by at most a factor 2. The step counts are governed by E[T]
  via COMB′, not by H.

**Step 11: condition (★) of Lemma BR, explicitly.** In BR's level model, (★) at s reads T_s ≥ κ_{s−2}·mσ_{s−1}
(equivalently T_s ≥ (κ/(1+κ))T_{s−1}). Since T_s ≥ mσ_s, it suffices that σ_s/σ_{s−1} ≥ κ_{s−2} for all
s ≤ H.
- *Upper bound on κ.* κ_s ≤ R_s = B(s+1)·UB_J(s+2)/(UB_m(s+1)UB_m(s+2)). By Lemmas F-main and F-jump:
  - UB_m(s) ≥ 4s(A₀² − 4nd² − O(d³)), with A₀ = nd − 4j − 4d ≥ (3/4)nd;
  - UB_J(s) ≤ 2·4s·4(s − 1)·A₀;
  - and B ≤ F² ≤ (nd²)².

  Hence R_s ≤ (nd²)²·32(s+2)(s+1)A₀/(16(s+1)(s+2)A₀⁴(1 − o(1))) = 2n²d⁴/A₀³·(1 + o(1)) ≤ (128/27)·d/n·(1 + o(1)).
- *Lower bound on σ_s/σ_{s−1}.* σ_s/σ_{s−1} = B_min(s−1)/(UB_m(s)(1 + κ_{s−1})).
  - B_min ≥ F(F − 9d²) − O(nd³) with F ≥ nd(d − 2) − 4j ≥ (15/16)nd(d − 2)·(1 − o(1)) for j ≤ nd/16;
  - UB_m(s) ≤ 4s(nd)²(1 + o(1)).

  Hence σ_s/σ_{s−1} ≥ (15/16)²(d − 2)²/(4s)·(1 − o(1)) ≥ (15/16)²·4(d − 2)²/(nd)·(1 − o(1)) for s ≤ nd/16,
  i.e. ≈ 3.5·d/n.
- *Comparison.* With H = nd/16 the lower bound ≈ 3.5·d/n is *below* the upper bound 128/27 ≈ 4.74·d/n at the
  very top of the range, so the cap H := ⌊nd/24⌋ is taken instead. Then σ_s/σ_{s−1} ≥ (15/16)²·6(d − 2)²/(nd) ≈ 5.3·d/n > 4.74·d/n ≥ κ, and (★) holds for every
  s ≤ H. The INIT′ Markov bound still gives P(Λ₀ > nd/24) ≤ 6d/n·(1 + o(1)) = o(1). ∎

**Effect on the PC-c checklist.** Step 3 is proved (INIT′, with H = nd/24). Step 11 is proved ((★) explicit
for s ≤ nd/24). Step 14 is refined to COMB′. Every step of the checklist is now marked proved. What remains
is the **consistency review** of the assembled proof (§57).

## 57. Consistency review of the PC-c assembly (iteration 52, continued)

I re-read the assembled argument (pc_c_theorem.md together with §18–§56) for hidden assumptions. Findings:

**(a) q′ is not needed as a stratum coordinate. Resolved, and simplifies the design.**
- The completed family counts at the *point* level. There the weighted 2-path count is
  F = nd² − nd − 4j, with no q at all.
  - The q-dependence of §17 came from GW's *simple* 2-paths, which exclude double edges.
- In Lemma B-range″, q′ enters Φ only through −9Σ_x(σ_x − d)² = −9q′ (and −2Σσ²). Relative to F² ≈ n²d⁴
  this is ≤ 9q′/(n²d⁴) ≤ 144K²/(nd⁴), which is negligible.
- In Lemma F-main, q enters as −128q, relative O(q/(jn²d²)) = O(1/(n³d²)).
- So strata (j, t, w) suffice. The q-variation is absorbed into B_min at negligible cost. The §51 remark
  ("phase-M strata use q′") is superseded. This matters: with q′ as a coordinate, equal weights would need
  c to depend on q′, and the per-source rates could not match several targets' c. With strata (j, t, w)
  the slice structure that Lemma BR assumes is exactly right.

**(b) Phase L strata ignore j, t and w. Acceptable, at an O(1) cost.**
- B_loop depends on j through F_L = Σ_v [s_v² − Σ_y M_{vy}²], with relative slope 4/(nd²) per unit of j.
- Within the cap j ≤ H = nd/24, mean − min ≤ 4(H − μ)/(nd²) ≤ 1/(6d) per step. Over L₀ ≤ d/2 + o(d) steps
  this is ≤ 1/12 + o(1), an O(1) factor in the success probability.
- Including a coarse j-coordinate would remove it, but this is not needed for polynomial time.

**(c) Rare removal patterns. Small gap, now closed.**
- A further removed pair may be a half of a *triple* or *quadruple* (not just a double). These patterns
  change Λ by −2 or −3 and are assigned under-weighted rates (r ≤ 1).
- Lemma UW needs max − mean of their anchor counts. The anchors are 2-path pairs in which a target edge
  u₂v₂ is a double (the source had a triple there). Their count is Σ_{doubles u₂v₂}(local 2-path products),
  which is a function of (j, t, w) plus local correlation terms bounded like Lemma NC* (b), by ≤ C·jd³K.
  This is relative O(jK/(n²d)) per step, and O(Kd³/n²) in total.
- It is the same order as §55's NT′ term.

**(d) Lemma SV's hypothesis ρ_J ≤ 6d/n, from the per-state rates. Closed.**
- The per-state jump rate is ρ_J(s) = c_{s−2}UB_J(s)/h_s.
- From (PS), h_s ≥ c_{s−1}UB_m(s) and c_{s−2}/c_{s−1} = r_{s−1} ≤ 2 + 2μ/(s − 1) (§55 (c)).
- So ρ_J ≤ r_{s−1}·UB_J(s)/UB_m(s) ≤ (2 + 2μ/(s−1))·(8(s − 1)/A₀)·(1 + o(1)) ≤ (16(s−1) + 16μ)/A₀·(1 + o(1)).
- For s ≤ H = nd/24 and A₀ ≥ (3/4)nd this is ≤ (16/(3·24)·4 + 16μ·4/(3nd))(1 + o(1)) ≤ (0.9 + 5.4d/n)… The
  first term is a *constant*, not O(d/n).

**So (d) is a real gap.** Near the top of the range (s ≈ nd/24), r is bounded but UB_J/UB_m ≈ 8s/(nd) is
constant. The jump rate is then Θ(1), not O(d/n), and Lemma SV's coincidence bound for jumps (X ≤ 4 with
probability ρ_J) no longer gives drift −1/2.
- *Repair.* Use the jump type's own coincidence bound instead of the crude X ≤ 4. A jump's two new edges at
  u₁ and v₁ coincide with probability ≤ 2d/n each, exactly as for main moves, since the computation of
  Lemma SV applies to any removal pattern whose further pairs are uniform in their class. This holds when
  the class (double-halves) is large, i.e. j ≫ d. At small j the jump rate is ≤ r·8(j−1)/A₀ = O(μ/(nd)) =
  O(d/n), and the crude bound suffices.
- *Conclusion.* E[ΔΛ] ≤ −1 + 8d/n·(1 + o(1)) + O(d/n), so d ≤ n/64 still gives drift −1/2. (Sketch; the
  per-class coincidence bound for double-half pairs is a short computation like Lemma SV's.)

**Review verdict.**
- (a) is resolved, and simplifies the design.
- (b) is an O(1) factor.
- (c) and (d) are closed by short arguments, given here in sketch form. They should be written as full
  lemmas, with the per-class coincidence bound in (d) computed explicitly, before PC-c is claimed.

So PC-c is **not yet claimed**. It now rests on two short write-ups ((c) and (d)), and on a second review
pass after them.

## 58. Second review: drop the double cap K; write-ups of (c) and (d) (iteration 53)

### 58.1 The cap K is harmful and unnecessary

**Problem (found in the second review pass).** With a per-vertex cap k_v ≤ K, an anchor whose source would
give u₁ or v₁ more than K doubles is not completable. At a target with N_cap vertices at the cap, about
2N_cap/n of the anchors are lost. Within a stratum (j, t, w), N_cap can be as large as 2j/K, while
E_unif N_cap ≈ 0. By Lemma COMB′ the min-versus-mean loss is ≈ 4j/(Kn) per step, which totals ≈ d⁴/(8Kn).
Since K ≤ d/2, this is fatal for d ≫ n^{1/3}. Caps on per-vertex counts must *not* be used.

**Removing K: the bounds that used it, redone with the trivial k_v ≤ d/2.**
1. *Lemma NT′, variation of A, corrected.* §54–§55 expanded P_u with the *simple-graph* degree d − 2k_u, which
   gave a d²k_uk_v correlation. At the point level,
   P_u(v) = (d − M_{uv})² − (σ_u − M_{uv}²) = p₀(M_{uv}) − (2k_u + 6t_u + 12w_u),
   so k enters *linearly* with coefficient 2, not 4d.
   - The correlation part of A is Σ g·(2k_u + …)(2k_v + …) ≤ 4g·Σ_{u∼v}k_uk_v + O(g(j + t + w)d).
   - Σ_{u∼v}k_uk_v ≤ Σ_u k_u·d·(d/2) ≤ jd².
   - So max A − E A ≤ 4g·jd² + O(gjd), which is relative 4gj/(n²d²) per step and ≈ 2gμ²/(n²d²) = g·d²/(8n²)
     in total. No cap is needed. (This replaces the §55 bound 32g·jd³K, which rested on the wrong expansion.)
2. *Lemma NC* with K = d/2.* var B_s ≤ 10nd³ + 80jd³ + O(nd²). The per-step loss at level ℓ = j is
   ≤ (2 + 2μ/ℓ)(10(m + 1)nd³ + 80ℓd³)/(n²d⁴)(1 + o(1)). Summed over the levels visited (≤ 2 visits per level,
   Lemma COMB′, levels ≲ μ + O(√(μ log n)) up to negligible mass), this is
   O(d log n/n) + 160μ²/(n²d) = O(d log n/n + d³/n²). Fine for d ≤ n^{2/3}/polylog.
3. *Lemmas F-main, F-jump and F-multi.* Their local terms (≤ 96K² + 32dK + 8d per double) become O(d²), which
   is relative O(1/n²) per step. Fine.
4. *Lemma B-range″.* It depends only on m. *Lemma TRI.* No K. *Lemma SV.* No K. *Lemma INIT′.* Item (3) is
   dropped.

**Remaining caps, and why they are harmless.**
- Multiplicity ≤ 4: the quadruple count w is a stratum coordinate, so cap-boundary anchors (sources with a
  5-fold edge) are a fixed-count class within each stratum, up to local terms. Moves that would create a
  5-fold edge are excluded on the f side; their count is ≤ 4·(quadruple adjacencies)·A, which is relative
  O(w/(nd)) per step.
- Λ ≤ H = nd/24: only the top levels lose anchors from above, and the mass there is ≤ P(Λ₀ ≥ H − 2) = o(1).
- No triple loops: phase L never creates loops, so this is an initial-set condition only.

### 58.2 Lemma RP (rare removal patterns), item (c)

**Statement.** Patterns in which a further removed pair is a half of a triple or a quadruple are
under-weighted (r ≤ 1), or excluded (r = 0). Their anchors at a target are the anchors in which the target
edge u₂v₂ (or u₃v₃) has multiplicity ≥ 2. Their count satisfies
N_R(y) = Σ_{(u₂,v₂): M_{u₂v₂}≥2} (weights)·(2-path products at u₁ ∈ N(u₂), v₁ ∈ N(v₂)),
with max − mean ≤ C·m⁴·(j + t + w)·d³. Hence the per-step loss is O(m⁴(j + t + w)/(n²d)), and the total is
O(m⁴d³/n²).

*Proof.* The 2-path products are point-level P-values as in 58.1 (1). Their non-profile parts are linear in
k with bounded coefficients, so the variation over a stratum is ≤ C·d³ per multi-edge u₂v₂. There are
≤ j + t + w multi-edges. Divide by min B ≈ n²d⁴ and sum over levels. ∎

### 58.3 Lemma SV′ (jump-rate drift), item (d)

**Setting.** From (PS), r_ℓ ≤ 2 + 2μ/ℓ (§55 (c)), so at level s
ρ_J(s) ≤ r_{s−1}·UB_J(s)/UB_m(s) ≤ (2 + 2μ/(s − 1))·8(s − 1)/A₀·(1 + o(1)).

**Per-class coincidence bound.** A jump's further pair P is a uniform oriented double-half avoiding u₁ and
v₁. The new edge u₁–v(p₅) coincides with an existing edge only if v(p₅) ∈ N(u₁). Oriented double-halves with
first endpoint in N(u₁) number ≤ Σ_{x∈N(u₁)} 2k_x ≤ 2·min(dK′, 2j), with K′ = max k. The class has
D_s = 4(j − k_{u₁} − k_{v₁} + 1) members. So the probability is ≤ min(1, dK′/(2(j − d))) for j > d. The
single pair Q and the other two new edges coincide with probability ≤ 2d/n each, as for main moves.

**Lemma SV′.** For d ≤ n/64 and every state, E[ΔΛ | move performed] ≤ −1/2.
*Proof.*
- Main moves contribute E[X] ≤ 8d/n(1 + o(1)) and ΔΛ = −1 + X.
- Jump moves have ΔΛ = −2 + X with X ≤ 4. So E[ΔΛ] ≤ −1 + 8d/n(1 + o(1)) + ρ_J·max(0, E[X | jump] − 1).
- Bounding max(0, E[X | jump] − 1):
  - If ρ_J ≤ 1/8, it contributes ≤ 3/8. Combined with the main term, E[ΔΛ] ≤ −1 + 8d/n + 3/8 ≤ −1/2 for
    d ≤ n/64.
  - If ρ_J > 1/8, then (2 + 2μ/(s − 1))·8(s − 1)/A₀ > 1/8, which forces s − 1 ≥ A₀/(128·(1 + μ/(s − 1)))
    ≥ nd/400 (using A₀ ≥ (3/4)nd and μ ≤ d² ≪ nd). Then j ≥ nd/400 ≫ dK′, so the per-class coincidence
    probability is ≤ dK′/(2(j − d)) ≤ 200d²/(2nd)·… = O(d/n). Hence E[X | jump] ≤ 1/2 + O(d/n), and
    max(0, E[X | jump] − 1) = 0.
- In both cases E[ΔΛ] ≤ −1/2. ∎

### 58.4 Status after the second review

- The caps K are removed (58.1), which also fixes the NT′ expansion.
- Items (c) and (d) are written (58.2, 58.3).
- PC-c horizon: d ≤ n^{3/5−δ}. The limiting terms are the multiplicity ≤ 4 initial set (n^{3/5}),
  d³/n² (n^{2/3}) and d log n/n (n^{1−ε}).
- Every checklist item now has a written proof, with crude explicit constants.
- **I still do not claim PC-c.** Two review passes have each found a substantive issue: the jump-rate
  drift, then the cap boundary. So a third, independent and careful pass over the whole chain
  (pc_c_theorem.md together with §18–§58) is warranted before claiming it, ideally with explicit numeric
  constants verified by script.

## 59. Third review: Lemma RP corrected, Lemma CODEG, explicit constants evaluated (iteration 54)

**Checked and found consistent.**
- W(y) is computable at run time: enumerate the B-many inverse anchors (≤ n²d⁴), and identify each source's
  stratum and type.
- The phase L → M handoff: the L = 0 stratum is a single stratum, so the phase-M initial density is uniform.
- Anchors whose source would violate the multiplicity cap (target triple at u₁v₁, or quadruple at u₂v₂)
  form a class whose count is a function of (t, w) up to local terms, so it is RP-type.
- The strata number O(H³) = O(n³d³), so all parameters are computable in polynomial time.
- B_lo(s) is computed from Φ at the worst q′ (q′ ≤ nd²), costing relative O(1/(nd²)).

**Lemma RP corrected (error in §58.2).**
- The RP class is the anchors whose target pair u₂v₂ is a *double*, i.e. the source had a triple there.
- Per double, the count is ≈ (Σ_{u₁∼u₂} P_{u₁})(Σ_{v₁∼v₂} P_{v₁}), minus overlaps through common neighbours of
  the double's endpoints. In the worst case it varies by O(1) relative, not by "C·d³" as §58.2 claimed.
- But the class is *under-weighted*, so by Lemma UW only max − mean matters. The max is the no-overlap value.
  The mean falls short of it by the expected overlap fraction ≈ E[codeg(u₂, v₂) | u₂v₂ double]/d, plus the
  k-linear terms of P, which are O(λ/d²). So
  max N_R − E N_R ≤ C_RP·m⁴·(j + t + w)·d⁴·(E[codeg]/d + O(λ/d²)) ≤ C_RP·m⁴·(j + t + w)·d⁵/n·(1 + o(1)),
  using Lemma CODEG below.
- Per step this is relative O(m⁴(j + t + w)d/n³). The total is O(m⁴d⁵/n³), which is bounded exactly up to
  d ≤ n^{3/5}. That coincides with the multiplicity horizon.

**Lemma CODEG.** On any stratum S (as in Lemma TRI), for fixed u ≠ v,
E_P[codeg_s(u, v) | uv is a double] ≤ n·(d²/F_lo)² = (1 + o(1))·d²/n.
- *Proof.* This is the switching of Lemma TRI applied to the single edges uw and vw for a fixed w, conditioned
  on uv being a double. The switching only removes and adds *single* edges, so the double uv is untouched
  and the stratum is preserved. So P(uw, vw both single | uv double) ≤ (d²/F_lo)². Sum over w. ∎

**Explicit constants evaluated** (experiments/pcc_constants.py, results/pcc_constants.txt). The table gives
the total log-loss bound, summing B-range″, NC*, NT′ (overlap and A parts), RP (C_RP = 4), the f side and
phase L, with ≤ 2 visits per level:

| d | n = 10⁶ | n = 10⁸ | n = 10¹⁰ | dominant term |
|---|---|---|---|---|
| n^0.52 | 1.41 | 0.28 | 0.11 | NC*, then phase L |
| n^0.55 | 3.98 | 1.04 | 0.34 | RP |
| n^0.58 | 19.7 | 11.0 | 6.65 | RP |
| n^0.60 | 70.1 | 65.6 | 64.5 | RP (constant in n) |
| n^0.62 | 266 | 408 | 642 | RP (growing) |

So the per-attempt success is ≥ ½e^{−total}. That is bounded below by a positive constant for d ≤ n^{3/5}
(at a = 0.6 the constant is tiny, e^{−65}), and decays for a > 0.6, consistent with the analysis. The
arithmetic of the assembled bounds is consistent.

**Third-review verdict.**
- No new structural issue was found. One error in my own write-up (the form of RP's bound) is corrected,
  and the auxiliary Lemma CODEG is added.
- *Remaining honest caveats.*
  1. Several steps are written at "term-by-term crude bound" rigour (NC* (b), NT′ multi-edge terms, RP's
     overlap expansion), not line-by-line.
  2. Nothing has been independently checked, and three review passes each found something.
  3. Exact uniformity is verified only at d = 2 (n ≤ 7); the efficiency bounds have no large-size test,
     because exact enumeration is impossible there.
- **Status of PC-c:** every step is written with explicit crude constants. I regard it as a *complete proof
  sketch*, not yet a verified theorem. The best result I *claim as proved* remains PC-b.

## 60. Fourth review: the C-anchor count depends on q at first order. A gap in PC-c (iteration 58)

**Exact decomposition of B_s (proved, machine-checked).** For the single-edge graph G_s with degrees
a_x = d − 2k_x:
B_s = Prof({k_x}) + Corr + Cyc, with Corr = −8R_a − 16R_b + 16R₂.
- R_a = Σ_{(x,y)} (p(d) − p_x)k_y, with 0 ≤ R_a ≤ 8d·R₂.
- R_b = Σ_{y≠y′} k_yk_{y′}c_{yy′}, with R_b ≤ 2jd²k_max.
- R₂ = Σ_{(u,v)} k_uk_v ≤ 2jd·k_max.
- Cyc consists of the cycle terms, with var ≤ 10nd³ + 4nd².

Checked: experiments/bs_decomp_check.py, results/bs_decomp_check.txt (40 graphs, exact identity; the worst
|Corr|/bound is 0.875).

**The gap.** Prof depends on the *whole multiset* {k_x}, not only on the stratum (j, t, w).
- Its dominant non-stratum part is F_s² with F_s = nd(d−1) − 4j(2d−1) + 4Σk² + …, i.e. ∂B_s/∂q ≈ 16F_s ≈ 16nd².
- So ∂N_C/∂q ≈ −16nd², a relative slope of ≈ −16/(nd²) per unit q.
- *Numerical confirmation* (experiments/nc_q_slope.py, results/nc_q_slope.txt): at fixed j,
  dN_C/dq ≈ −5.2·10⁴ (n = 60, d = 10; predicted −9.6·10⁴) and ≈ −1.5·10⁵ (n = 100, d = 12; predicted
  −2.3·10⁵). The sign and order match.
- *Consequence.* C-anchors are over-weighted by r_ℓ ≈ μ/ℓ, so Lemma UW's cost at level ℓ = j is
  r·(E N_C − min N_C)/min B. Within a stratum (j, t, w), q ranges from ≈ 0 up to ≈ j·k_max ≲ jd/2, with
  min N_C at the largest q. So the cost is ≈ (μ/j)·(16/(nd²))·(jd/2) = 8μ/(nd) = 2d/n per step, and
  ≈ d³/(2n) in total.
- This is fatal for d ≫ n^{1/3}. Lemma NC* (§55, §58.1 (2)) treated Prof as a stratum function, which is
  wrong. §57 (a)'s conclusion "q′ is not needed" is correct for the *equal-weight* part (point-level B is
  q-free) but *false* for the mismatched C-anchor part.

**Status change.** PC-c (pc_c_full.md, pc_c_theorem.md) is downgraded from "complete proof sketch" to
"sketch with an identified first-order gap". The best proved result remains PC-b.

**Candidate repair (the q-demotion of §18 inside the completed family).**
- Make q a stratum coordinate: strata (j, t, w, q). Then min W is taken at fixed q, and the q-slope of N_C
  no longer enters the b-loss.
- Let the equal weights depend smoothly on q, c = c_{j,t,w}(q). A main move from (j, q″) reaches (j − 1, q″ − Δ)
  with Δ = k_{u₁} + k_{v₁} ≤ d, so one per-source rate cannot match every target's c exactly.
  - The mismatch is relative ≈ (slope of log c in q)·Δ.
  - The slope is ≈ r·16/(nd²) ≈ 16μ/(jnd²).
  - So the mismatch is ≈ 16μΔ/(jnd²) ≤ 16μ/(jn), and the cost per step is ≲ 16μ/(jnd)·(variation of the
    Δ-composition), which sums to O(d log n/n).
- Other moments (Σk³, Σk⁴) enter Prof with coefficients O(d) and O(1). Their within-stratum variation costs
  O(d³/n²) in total, which is fine.
- *What must be proved:*
  - (i) a 2-D (j, q) version of Lemma BR with q-tilted c: the per-source balance and positivity;
  - (ii) the Δ-composition bound;
  - (iii) the q-stratified analogues of COMB′'s visit bound (q changes every move, so the strata graph is
    2-D, but Λ-levels still decrease).
- This is the same structural problem as the original route-1′ q-obstruction (§17–§18), now isolated to the
  C-anchor mismatch.

**Lesson recorded.** In four review passes, three structural issues surfaced: the jump drift, the cap
boundary, and now the q-dependence through the C-anchor mismatch. Each passed earlier "complete" write-ups.
The heuristic layer of route 1″ has not been reliable enough to call anything proved without line-by-line
verification.

## 61. Repair R1: q-sliced equal weights (iteration 59)

**Design change.** Phase-M strata become (j, t, w, q), with q = Σ_v C(k_v, 2). Equal-weight constants are
c_j(q) (for fixed t, w), one value per *q-slice*. A source at (j, q″) sets its main and jump rates using its
own slice:
ρ_m = c_{j−1}(q″)·UB_m/h, ρ_J = c_{j−2}(q″)·UB_J/h.

**Observation 1 (decoupling).** With these rates, the per-source balance at (j, q) involves only c_·(q):
m + c_j(q)·B_lo(j, q) = c_{j−1}(q)·UB_m(j, q) + c_{j−2}(q)·UB_J(j, q) (+ multi-part terms).
So Lemma BR (with condition (★)) runs *independently on each q-slice*. Positivity and computability are as
in §36 and §56, slice by slice. No 2-D flow lemma is needed.

**Observation 2 (cross-slice mismatch is small and mostly a stratum function).**
- A main move from (j, q″) lands at q′ = q″ − Δ, where Δ is determined by the move (Δ = k_{u₁} + k_{v₁} − 2 for
  the removed double, plus changes from created coincidences). The target's own constant is c_{j−1}(q′), so
  each anchor carries the factor e_a := c_{j−1}(q′ + Δ_a)/c_{j−1}(q′).
- *Slope estimate.* In slice q, c_j(q) is built from the per-level ratios W/UB. The q-dependence of W comes
  only from the over-weighted C-anchors: ∂ln W/∂q ≈ (r_ℓ − 1)·∂N_C/∂q/B ≈ −(μ/ℓ)·16/(nd²) (§60). Hence
  |∂ ln c_j/∂q| ≲ Σ_{ℓ≥j} (μ/ℓ)·16/(nd²) ≈ 16μ ln(μ/j)/(nd²) = 4 ln(μ/j)/n.
- So e_a = 1 + s_j·Δ_a + O(s_j²Δ_a²), with s_j = O(log n/n) and Δ_a ≤ d.
- *Mean part.* W(y)/c_{j−1}(q′) = Σ_a e_a·(weights) = B(y)·[1 + s_j·Δ̄(y) + O(s_j²d²)], where Δ̄(y) is the
  anchor-weighted mean of Δ. Because anchors weight the centres u₁, v₁ by point-level 2-path counts
  P_u = d² − d − 2k_u (§58.1 (1)), Δ̄(y) = 2Σ_u k_uP_u/Σ_u P_u + (disjointness corrections). This is a
  function of (j, q) up to a residual of relative size O(1/(nd)).
- *Cost.* Expand ln(W/(c·B)) = s_j·Δ̄(y) + ½s_j²·(Δ²)‾(y) + O(s_j³d³), where (Δ²)‾ is the
  anchor-weighted mean of Δ².
  - Both means are functions of the stratum (j, q), via the moments Σk², Σk³ and the disjointness
    corrections, plus residuals of relative size O(1/(nd)) and O(d/(nd)) = O(1/n) respectively.
  - Only the residuals, and the O(s_j³d³) remainder, vary within a stratum. By Lemma UW they cost
    O(s_j·d/(nd) + s_j²d²/n + s_j³d³) = O(log n/n² + d² log² n/n³ + d³ log³ n/n³) per step.
  - Summed over μ ≈ d²/4 levels this is O(d² log n/n² + d⁴ log² n/n³ + d⁵ log³ n/n³).
  - That is o(1) for d ≤ n^{3/5}/polylog, the same horizon as before.

**Observation 3 (other classes are unaffected).**
- Under-weighted classes (multi-part, RP) use max − mean at fixed (j, t, w, q). Fixing q only helps.
- The C-anchor within-slice variation now comes only from the higher moments Σk³ and Σk⁴. By the B_s
  decomposition (§60) their coefficients are O(d) and O(1), giving O(d³/n²) in total.
- COMB′: Λ-levels still decrease, so the visits-per-level bound holds; q is a sub-coordinate. The number of
  strata is O(H³·nd²), still polynomial.

**What R1 still needs written as proofs.**
- (R1-a) Lemma BR per q-slice. This is immediate from §36 and §56 once B_lo(j, q) and UB(j, q) are written;
  both are the existing formulas restricted to fixed q.
- (R1-b) The slope bound |∂ ln c_j/∂q| ≤ C·log n/n, proved from the BR recursion together with the explicit
  q-derivative of the C-anchor term. This is a discrete derivative in q, which requires comparing
  neighbouring slices.
- (R1-c) Δ̄(y) = function(j, q) + O(1/(nd)) relative, by the B_s-type decomposition applied to the
  Δ-weighted anchor count.
- (R1-d) Re-run the explicit-constant evaluation (§59) with the new terms.

**Status.** PC-c (with R1) is again a sketch, and the gap of §60 has a concrete repair. Given the track
record (§60 lesson), (R1-a) to (R1-d) must be written line by line, and the §59 table re-run, before any
claim.

## 62. R1-c: the anchor-weighted mean shift is a (j, q)-function (iteration 60)

**Exact identity.** For a phase-M target with M ≤ 2,
Σ_{(P₁,P₂) disjoint} w₁w₂(k_{c₁} + k_{c₂}) = 2Σ_{P₁} w₁ k_{c(P₁)}·(F − meet(P₁)),
with meet(P₁) = W_u + W_c + W_w − W_{uc} − W_{cw} − W_{uw} + W_{ucw} (the point-level weights of Lemma B-range′).
The identity summed without the factor k reproduces B exactly (assertion in the script).

**Leading term.** The weighted 2-paths centred at c number d² − σ_c = d² − d − 2k_c. So the leading part of the
numerator is
2F·Σ_c k_c(d² − d − 2k_c) = 2F·[2j(d² − d) − 2(2j + 2q)],
a function of (j, q) only. Hence Δ̄(y) = 4[j(d² − d) − 2j − 2q]/F·(1 + R(y)), where R comes from the meet terms.
- Σ_{P₁} w₁k_c·meet(P₁) is a sum of local products, of size ≤ 9d⁴·Σ_c k_c·(d²)/…, i.e. relative O(1/n)
  overall.
- Its non-(j, q) part involves k-correlations and codegrees, and is relative O(1/(nd)) (as in Lemma NC* (b)).
- *Not written line by line:* the full expansion of the meet-term correlations.

**Numerical check** (experiments/delta_bar_check.py, results/delta_bar_check.txt; random multigraphs grouped
by (j, q)):

| n, d | relative spread of Δ̄ overall | within (j, q): median | within (j, q): max | 1/(nd) |
|---|---|---|---|---|
| 50, 8 | 1.45 | 8.6e-4 | 2.0e-3 | 2.5e-3 |
| 80, 10 | 1.24 | 2.8e-4 | 4.6e-4 | 1.3e-3 |

Δ̄ is determined by (j, q) up to relative O(1/(nd)), as R1-c requires. R1-c is supported numerically and
proved at leading order; the meet-term residual is bounded at the same rigour as NC* (b).

**R1 status.**
- R1-a (BR per q-slice) is immediate.
- R1-b (slope bound) is open.
- R1-c is done at leading order, with a numerical check.
- R1-d (re-evaluate constants) is open.

## 63. R1-b: the q-slope of c_j(q) (iteration 60, continued)

**Lemma SLOPE (proof sketch).** In the per-q-slice balance, with the over-weighted C-anchors folded in,
m + c_jB_eq(j, q) = c_{j−1}(UB_m(j) − N_C(j, q)) + c_{j−2}UB_J(j),
where N_C(j, q) = N₀(j) − 16nd²q·(1 + o(1)) (§60) and B_eq = B − N_C. Then
|∂_q ln c_j(q)| ≤ (4 + o(1))·ln(μ/j)/n + O(1/(nd)) for j ≤ μ.
- *Sketch.* Neglecting the jump term (relative O(d/n)) and m (relevant only above the bulk), the per-level
  ratio is c_{j−1}/c_j = B_eq/(UB_m − N_C). Its q-derivative is
  ∂_q ln(c_{j−1}/c_j) = ∂_q ln B_eq − ∂_q ln(UB_m − N_C) = 16nd²·(1/B_eq − 1/(UB_m − N_C))
                      ≈ 16nd²/B − 16nd²/(4jA²) ≈ −4/(jn),
  using A = nd and B ≫ 4jA².
  Summing from the top of the slice down to level j gives −4Σ_{ℓ=j}^{μ} 1/(ℓn) ≈ −4 ln(μ/j)/n. The jump and
  m terms perturb each level by relative O(d/n + m/(c·UB)). Their q-derivatives are bounded by the same
  16nd²/UB factor times O(d/n), so they add O(1/(nd)) per level, summing to O(1/(nd)). *Not written line by
  line:* the induction controlling these perturbations.

**Model check** (experiments/slope_check.py, results/slope_check.txt). Lemma BR is solved on neighbouring
q-slices with the first-order N_C(j, q):

| n, d | j/μ | d ln c/dq | bound 4 ln(μ/j)/n |
|---|---|---|---|
| 400, 30 | 0.9 | −4.8e-5 | 1.1e-3 |
| 400, 30 | 0.5 | −2.0e-3 | 6.9e-3 |
| 400, 30 | 0.2 | −8.2e-3 | 1.6e-2 |
| 400, 30 | 0.05 | −2.0e-2 | 3.1e-2 |
| 1600, 40 | 0.9 | −1.9e-5 | 2.7e-4 |
| 1600, 40 | 0.5 | −5.2e-4 | 1.7e-3 |
| 1600, 40 | 0.2 | −2.1e-3 | 4.0e-3 |
| 1600, 40 | 0.05 | −5.1e-3 | 7.5e-3 |

The slope is negative, as predicted, and within the bound at every level, approaching it from below as
j → 0.

**R1 status.**
- R1-a is immediate.
- R1-b and R1-c are proved at leading order with numerical support; the perturbation inductions are not
  written line by line.
- R1-d (re-run constants) is open.

## 64. R1-d: explicit constants with the q-sliced design (iteration 61)

experiments/pcc_constants.py now includes R1's terms (results/pcc_constants_R1.txt):
- the NC* correlation and Σk³ terms from the exact B_s decomposition (§60): |Corr| ≤ 96ℓd³ and Σk³-term
  ≤ 16ℓd³, with k_max ≤ d/2;
- the cross-slice mismatch s·d/(nd) + s²d²/n + s³d³ per level, with s_ℓ = 4 ln(μ/ℓ)/n (§61, §63).

Total log-loss bound (the success probability per attempt is ≥ ½e^{−total}):

| d | n = 10⁶ | n = 10⁸ | n = 10¹⁰ | dominant term |
|---|---|---|---|---|
| n^0.52 | 2.32 | 0.42 | 0.13 | NC* cycle, then R1, then phase L |
| n^0.55 | 11.1 | 3.29 | 1.05 | R1 mismatch |
| n^0.58 | 76.1 | 46.5 | 29.0 | R1 mismatch |
| n^0.60 | 294 | 289 | 288 | R1 mismatch (flat) |
| n^0.62 | 1.2e3 | 1.8e3 | 2.9e3 | R1 mismatch (growing) |

**Reading.**
- The horizon is unchanged: the total decreases in n for every exponent below 3/5 and grows above it.
- The dominant term is now the *crude* third-order remainder s³d³ of the cross-slice mismatch, of order
  d⁵ log³ n/n³. This is the same order as RP, with a worse constant and log³ n.
- So at moderate n the guaranteed success probability is astronomically small (e.g. e^{−76} at d = n^0.58,
  n = 10⁶). The constants are crude. The remainder could be improved by absorbing the third-order *mean*
  into the stratum as was done for the first two orders.
- Asymptotically: for d ≤ n^{3/5−δ} the total is o(1).

**Status of PC-c (with R1).**
- Back to a *complete proof sketch*. The §60 gap is repaired by R1 (§61–§63).
- Not written line by line:
  - the perturbation inductions in R1-b and R1-c;
  - the meet-term residual;
  - the NC* and NT′ crude bounds noted in §59.
- Not claimed as a theorem. The best result claimed as proved remains PC-b.

## 65. Lemma SLOPE, line-by-line version (R1-b) (iteration 62)

**Setting.**
- Fix t, w. In q-slice q, Lemma BR is applied with
  - B(s, q) := B_eq(s, q) = B₀(s) + β·q·(1 + ε_B(s, q)),
  - U(s, q) := UB_m(s) − N_C(s, q) = U₀(s) + β·q·(1 + ε_U(s, q)),
  - J(s) := UB_J(s), which is independent of q,

  where β = 16nd² and |ε_B|, |ε_U| ≤ η = O(1/(nd)) (§60, first-order slopes with their residual).
- All quantities are rational in q. Write Δ_q f := f(q + 1) − f(q) and δ_q g := ln g(q + 1) − ln g(q).

**Lemma SLOPE.** Assume Lemma BR's condition (★) holds with margin κ_s ≤ κ := 5d/n (§56) in both slices q
and q + 1. Then for 1 ≤ s ≤ H,
|δ_q c_{s−1}| ≤ (1 + 4κ)·[(4 + 5η·nd)/n·ln(H/s) + 2/(sn)] + 16(H − s)/(nd²)·(1 + η).
In particular |δ_q c_j| ≤ (8 + o(1))·ln n/n for all j.

*Proof.*
- **Step 1 (one-level differences).** Write b_s := δ_q B(s) and u_s := δ_q U(s). Then
  - 0 ≤ b_s ≤ β(1 + η)/B₀(s) ≤ 16(1 + η)/(nd²), since B₀ ≥ n²d⁴(1 − o(1));
  - 0 ≤ u_s ≤ β(1 + η)/U₀(s) ≤ 4(1 + η)/(sn)·(1 + o(1)), since U₀(s) ≥ 4s·A₀²(1 − o(1)) and A₀ ≥ (3/4)nd.
  - (Both B and U *increase* with q, by §60's sign: N_C decreases with q.)
- **Step 2 (κ differences).** κ_s = R_s/(1 + κ_{s+1}) with R_s = B(s+1)J(s+2)/(U(s+1)U(s+2)). So
  |δ_q R_s| ≤ b_{s+1} + u_{s+1} + u_{s+2}, and by induction downward |δ_q(1 + κ_s)| ≤ κ·(b + 2u)_max,local.
  Write k_s := |δ_q(1 + κ_s)| ≤ κ·(16/(nd²) + 8/(sn))(1 + η).
- **Step 3 (σ differences).** ln σ_{s+1} − ln σ_s = ln B(s) − ln U(s+1) − ln(1 + κ_s), so
  δ_q ln σ_s = Σ_{v<s} (b_v − u_{v+1} − δ_q ln(1 + κ_v)) =: D_s.
  Each summand lies in [−u_{v+1} − k_v, b_v + k_v]. Hence for s ≤ t,
  |D_t − D_s| ≤ Σ_{v=s}^{t−1} (u_{v+1} + b_v + 2k_v) ≤ (1 + 2κ)(1 + η)·[4 ln(t/s)/n + 16(t − s)/(nd²)] + O(1/(sn)).
- **Step 4 (x differences).** T_s = Σ_{t≥s} mσ_t, so δ_q ln T_s is a convex-combination average of
  δ_q ln σ_t = D_t over t ≥ s. (This holds for finite differences in the form
  ln(Σ a_t e^{D_t}/Σ a_t) ∈ [min D_t, max D_t].) Hence
  δ_q ln T_s ∈ [min_{t≥s} D_t, max_{t≥s} D_t].
  The cut recurrence x_s = (T_s − κ_{s−2}x_{s−1})/(1 + κ_{s−1}), with κ x_{s−1} ≤ κ·T_s·(1 + o(1)) (§28 bound
  x ≤ T), gives
  |δ_q ln x_s − δ_q ln T_s| ≤ 2κ·max_t |D_t − D_s| + k_{s−1} + k_{s−2}.
- **Step 5 (c differences).** c_{s−1} = x_s/(σ_sU(s)), so
  δ_q ln c_{s−1} = δ_q ln x_s − D_s − u_s.
  By Step 4, |δ_q ln x_s − D_s| ≤ (1 + 2κ)·max_{t∈[s,H]} |D_t − D_s| + 2k_{max}. Adding |u_s| ≤ 4(1 + η)/(sn)
  and using Step 3 with t ≤ H gives the claim.
- **Final bound.** ln(H/s) ≤ ln(nd/24) ≤ 2 ln n, and 16H/(nd²) = 2/(3d). The first gives the stated
  (8 + o(1))·ln n/n. The term 16(H − s)/(nd²) ≤ 2/(3d) is *not* O(ln n/n) when d < n/ln n. ∎

**Correction to the bound used in §61.** Step 5 shows that the b_v terms (16/(nd²) per level, coming from
B_eq's q-dependence) accumulate over the range [s, H] and contribute up to 16(H − s)/(nd²) ≈ 2/(3d). This
exceeds the §61 estimate O(log n/n) when d < n/ln n.
- *Effect on R1's mismatch cost.* With s_j ≈ 2/(3d) instead of 4 ln n/n, the third-order term s³d³ is
  O(1) per level, not small. That would break R1.
- *But the b_v accumulation runs over all t ≥ s weighted by mσ_t,* and mσ_t is negligible for t beyond the
  bulk (t > μ + C√(μ log n)). Restricting Step 4's average to the bulk range, at the cost of an additive
  e^{−C log n} error in δ_q ln T_s, replaces H by t* := μ + C√(μ log n). Then 16(t* − s)/(nd²) ≤ 16μ/(nd²)
  ·(1 + o(1)) = 4/n·(1 + o(1)), and s_j = O(ln n/n) as in §61. Steps 3–5 go through with H → t*.
- *So the refined statement is:* |δ_q c_{s−1}| ≤ (1 + 4κ)[4 ln(t*/s)/n + 2/(sn)] + 4(1 + η)/n + O(n^{−C}) for
  s ≤ t*. This is consistent with the model check of §63, where the measured slopes approach 4 ln(μ/j)/n.

**Status.** R1-b is proved, modulo the bulk-restriction step (Step 4 restricted to t ≤ t*). That step needs
the tail mass bound mσ_t ≤ e^{−C log n}·T_s for t > t*, which follows from σ_{t+1}/σ_t ≤ μ/t·(1 + o(1))
(the Poisson-like decay of §56). A short computation remains to be written.

## 66. Lemma TAIL (closes R1-b) (iteration 62, continued)

**Lemma TAIL.** In Lemma BR's construction, let t* := μ + C√(μ ln n) with C ≥ 4. Then for every s ≤ t*,
Σ_{t>t*} σ_t ≤ n^{−C²/4}·σ_{⌊μ⌋} ≤ n^{−C²/4}·T_s/m.
Hence restricting Step 4 of Lemma SLOPE to t ≤ t* changes δ_q ln T_s by at most 2n^{−C²/4}.

*Proof.*
- *Ratio bound.* σ_{t+1}/σ_t = B(t)/(U(t+1)(1 + κ_t)) ≤ B_max/U(t+1). We have B_max ≤ (nd²)², and
  U(t+1) ≥ 4(t+1)(A₀² − 4nd² − O(d³)) with A₀ = nd − 4t − 4d.
  - For t ≤ 4μ ≤ d², A₀ ≥ nd(1 − 5d/n), so σ_{t+1}/σ_t ≤ (d²/(4(t+1)))·(1 + 11d/n + o(1)) =: μ′/(t+1), with
    μ′ = μ(1 + O(d/n)).
  - For 4μ < t ≤ H = nd/24, A₀ ≥ (3/4)nd, so σ_{t+1}/σ_t ≤ (16/9)·μ/(t+1) < 1/2.
- *Poisson-like decay.* For μ′ ≤ t ≤ 4μ, ln(σ_t/σ_{⌈μ′⌉}) ≤ −Σ_{u=μ′}^{t−1} ln((u+1)/μ′) ≤ −(t − μ′)²/(3μ′)
  (since ln(1+x) ≥ x − x²/2 and x ≤ 3). At t = t*, this is ≤ −C² ln n/3·(1 + o(1)). Beyond 4μ the ratio
  < 1/2 gives a geometric tail.
- *Summing.* Σ_{t>t*} σ_t ≤ σ_{⌈μ′⌉}·[Σ_{t>t*} e^{−(t − μ′)²/(3μ′)} + 2e^{−3μ}] ≤ n^{−C²/4}σ_{⌈μ′⌉} for large n.
- *Relating to T_s.* σ_{⌈μ′⌉} ≤ T_s/m for s ≤ μ′, since T_s includes the term mσ_{⌈μ′⌉}. For μ′ < s ≤ t*,
  T_s ≥ mσ_s ≥ mσ_{⌈μ′⌉}·n^{−C²/3}, and the tail beyond t* is smaller by a further factor n^{−C²/12}, by
  the same Gaussian bound. ∎

**R1-b is now proved:** Lemma SLOPE (§65) with the bulk restriction of Lemma TAIL. The slope bound
|δ_q c_j| ≤ (1 + 4κ)[4 ln(t*/j)/n + 2/(jn)] + 4(1 + η)/n + O(n^{−3}) holds for all j ≤ t*. This is the
O(log n/n) bound used in §61 and §64. The R1-d constants used 4 ln(μ/ℓ)/n, which is the same up to the
replacement μ → t* = μ(1 + o(1)) and the additive 4/n; the effect on the table is a few per cent.

**Remaining not-line-by-line items in PC-c (with R1):**
- R1-c's meet-term residual;
- Lemma NC*'s cycle and correlation constants (the decomposition is exact, §60; the bounds are written);
- the NT′ multigraph overlap terms;
- RP's overlap expansion.

All four are bounds of explicit sums by Cauchy–Schwarz or counting, of the same kind as those already
written in full.

## 67. Lemma RP line by line (an overestimate corrected), and the R1 third-order term refined (iteration 63)

**Lemma RP (line by line).** Let N_R(y) count completed anchors with M_{u₂v₂} = 2 in the target (the source had
a triple there), with the analogous count for u₃v₃.
- *Upper value without distinctness.* Q(x) := Σ_{u₁} M_{xu₁}Σ_{u₃≠x} M_{u₁u₃} = Σ_{u₁} M_{xu₁}(d − M_{u₁x})
  = d² − σ_x. Set U_R(y) := Σ_{ordered doubles (u₂, v₂)} Q(u₂)Q(v₂).
- *Distinctness corrections.* N_R = U_R − O, where O counts configurations with a coincidence among
  {u₁, u₃, v₁, v₃, u₂, v₂}.
  - Per ordered double (u₂, v₂), each coincidence class is bounded by m⁴ × (number of vertex choices).
  - u₁ = v₁: codeg(u₂, v₂)·d².
  - u₃ = v₃: Σ_{u₁,v₁} codeg(u₁, v₁) ≤ d²·max codeg. In expectation, ≤ d²·d²/n by Lemma CODEG/TRI-type
    switching.
  - u₁ = v₃ and u₃ = v₁: ≤ d·Σ_{v₁∈N(v₂)} codeg(u₂, v₁).
  - u₃ = v₂ and v₃ = u₂: ≤ codeg·d.
  - So E_unif[O] ≤ 8m⁴·j·d⁴/n·(1 + o(1)), and O ≥ 0.
- *Under-weighted cost (Lemma UW).* max N_R − E N_R ≤ (max U_R − E U_R) + E[O].
  - U_R's non-profile part is Σ_{doubles} (2k_{u₂})(2k_{v₂}) + O(md·k), with variation ≤ m²·j·d².
  - Relative to min B ≈ n²d⁴, the per-step cost is ≤ m²j/(n²d²) + 8m⁴j/n³.
  - Summed over levels (≤ 2 visits) this is O(m²d²/n² + m⁴d⁴/n³).
- *Correction.* §59 used an overlap fraction of codeg/d and got d⁵/n³. The correct fraction is codeg/d²,
  since two independent neighbours must coincide. So RP costs O(m⁴d⁴/n³), and its horizon is n^{3/4}, not
  n^{3/5}.

**R1 third-order term refined.** In §61 the third-order remainder was bounded crudely by s³d³ per level. What
enters the b-loss is only the *variation within a stratum* of the anchor-mean of Δ³. That mean is ≈ 8Σ_u k_u³P_u/
ΣP_u, which varies over a (j, q)-stratum by ≤ 8·j(d/2)²/(n(1 − o(1))) ≈ 2jd²/n. So the third-order cost is
≈ s_j³·jd²/n per level, and O(ln³n·d⁶/n⁴) in total: horizon n^{2/3}. (The second-order term is kept crude at
s²d²/n per level, O(ln²n·d⁴/n³) in total.)

**Constants re-evaluated** (results/pcc_constants_R1.txt, C_RP = 8). Total log-loss bound:

| d | n = 10⁶ | n = 10⁸ | n = 10¹⁰ | dominant |
|---|---|---|---|---|
| n^0.52 | 1.17 | 0.24 | 0.11 | NC* cycle, phase L |
| n^0.55 | 2.02 | 0.42 | 0.14 | NC* cycle, phase L |
| n^0.58 | 3.83 | 0.93 | 0.28 | NC* |
| n^0.60 | 6.36 | 1.91 | 0.67 | NC* corr |
| n^0.62 | 11.4 | 4.54 | 2.08 | NC* corr (≈ d³/n²) |

**Reading.**
- With the two corrections, the efficiency terms decrease in n for every exponent tested up to 0.62. The
  dominant term is now Lemma NC*'s correlation term ≈ 112·d³/n², and the NT′ overlap term is also ≈ d³/n². The
  efficiency horizon is therefore n^{2/3}.
- The binding constraint is now the *initial set's multiplicity cap* m ≤ 4, which needs E[#5-fold edges] =
  d⁵/(240n³) → 0, i.e. d < n^{3/5}.
- All the count lemmas are general in m (F-multi, B-range″). With m = 5, the 6-fold edges, of expected number
  d⁶/(1440n⁴), allow d < n^{2/3}. The constants grow like m⁴ (RP) and m² (NT′).
- So the natural extension of PC-c is to d ≤ n^{2/3−δ} with m = 5. Not done: the quintuple-part move type
  needs F-multi and B-range″ at m = 5, which are already general, and the INIT first moment for 6-fold edges.

**Status.**
- RP is done line by line (modulo the expectation bound for Σ codeg(u₁, v₁) over the neighbours of a double,
  which follows from Lemma CODEG's switching).
- Remaining crude items: R1-c's meet residual; Lemma NC*'s constants; the NT′ multigraph overlaps.
- PC-c is not claimed.

## 68. Closing the crude items: NC*, NT′ and the R1-c residual, line by line (iteration 64)

**(1) Lemma NC*: Prof's variation within a (j, q) stratum.** With a = d − 2k and p(a) = a(a + 2d − 3), we have
p = 4k² − (8d − 6)k + p(d). Collect the k³ and k⁴ coefficients of Prof (§60's formula):
- from −Σp²: +8(8d − 6)Σk³ − 16Σk⁴;
- from −16Σk²a = −16dΣk² + 32Σk³: +32Σk³;
- from 4Σa(a − 1)(a − 2): −32Σk³ + (terms in k, k²);
- F_s², 8p(d)Σka and −8(d − 1)Σka contain only k and k².

So Prof = (function of n, d, Σk, Σk²) + (64d − 48)Σk³ − 16Σk⁴, where Σk = 2j and Σk² = 2j + 2q are fixed in
the stratum. Within it, 0 ≤ Σk³ ≤ k_max·Σk² and 0 ≤ Σk⁴ ≤ k_max²·Σk², with k_max ≤ d/2. Hence
var Prof ≤ (64d·d/2 + 16d²/4)·(2j + 2q) = 36d²(2j + 2q).
Relative to min B ≈ n²d⁴, times r ≤ 2 + 2μ/ℓ, and with q ≤ jd/2, the per-level cost is ≤ 72μd/(n²d²) =
18d/n², and the total is ≤ 4.5d³/n².

Together with §60's bounds (proved there):
- p(d) − p_x = 2k(4d − 3 − 2k) ≤ 8dk, so R_a ≤ 8dR₂;
- R_b ≤ k_max·Σ_y k_yΣ_{y′}c_{yy′} ≤ k_max·2j·d²;
- R₂ ≤ 2jd·k_max;
- Cyc ranges ≤ 10nd³ + 4nd².

So NC* is now line by line.

**(2) Lemma NT′ (multigraph targets).**
- Upper value U_T := Σ_{(u,v): M_{uv}≥1} g(M_{uv})P_u(v)P_v(u), with P_u(v) = (d − M_{uv})² − (σ_u − M_{uv}²) the weighted
  2-paths at u avoiding v as an endpoint.
- The excluded configurations have {u₂, u₃} ∩ {v₂, v₃} ≠ ∅, i.e. they use a common neighbour w of u, v.
  Exactly four placements are possible, each with weight ≤ M_{uw}M_{vw}·(md)². So
  0 ≤ U_T − N_T ≤ 4g_max·m²d²·Σ_{(u,v): M_{uv}≥1} (M²)_{uv}.
- By Lemma TRI (and its multi-edge clause), E[Σ_{adj}(M²)_{uv}] ≤ m²(6E[Tri] + 2Λd) ≤ m²(d³(1 + o(1)) + 2Λd).
- U_T's non-profile part: P_u(v) = p₀(M_{uv}) − (2k_u + 6t_u + 12w_u), so
  U_T = (profile) + Σ g·(2k_u + …)(2k_v + …), with the latter ≤ 4g·m²·jd²·… ≤ 4g·m²·jd².
- So max N_T − E N_T ≤ 4g·m²·jd² + 4g·m⁴d²(d³ + 2Λd)(1 + o(1)). Relative to min B the per-level cost is
  O(g m²j/(n²d²) + g m⁴d/n²), and the total is O(g m²d²/n² + g m⁴d³/n²). This matches §54–§58.1 with the
  constants explicit.

**(3) R1-c's meet residual.** The numerator of Δ̄ is 2Σ_{P₁} w₁k_c(F − meet(P₁)), with
meet(P₁) = W_u + W_c + W_w − W_{uc} − W_{cw} − W_{uw} + W_{ucw}.
- *Single terms.* W_x = 3(d² − σ_x) = 3(d² − d) − 6k_x − ….
  - Σ_{P₁} w₁k_c·3(d² − d) = 3(d² − d)·Σ_c k_c(d² − d − 2k_c), a function of (j, q).
  - Σ_{P₁} w₁k_c(6k_u + 6k_w) = 12Σ_c k_cΣ_{u≠w; u,w∼c} M_{cu}M_{cw}k_u ≤ 12d·Σ_c k_c·d·k_max ≤ 12d²k_max·2j
    (correlation).
  - W_c contributes Σ_c k_c(d² − d − 2k_c)·3(d² − σ_c): a k-moment function, Σk³-type, with variation
    ≤ 6d²k_max(2j + 2q).
- *Pair terms.* W_{xy} = 4M(d − M) + 2(M²)_{xy}. The M-part is local and bounded by 8d per pair. The
  (M²)-part is ≤ 2·codeg, with total ≤ Σ_{P₁}w₁k_c·2(c_{uc} + c_{cw} + c_{uw}) ≤ 6d·Σ_c k_c d·m ≤ 12m·jd².
- *Triple term.* ≤ 6m²·Σ_{P₁}w₁k_c ≤ 12m²jd².
- *Total.* The non-(j, q) part of the numerator varies by ≤ 24d²k_max(2j + 2q) + O(m²jd²) ≤ 12d³(2j + 2q)
  + O(jd²). The numerator itself is ≈ 2F·2j(d² − d) ≈ 4jnd⁴. So the relative variation is ≤ 6d³(j + q)/(jnd⁴)
  ≤ 6(1 + d/2)/(nd) = O(1/n). (§62's claim "O(1/(nd))" was optimistic by a factor d. The numerics there,
  within-(j, q) spread ≤ 1/(nd), reflect typical rather than worst-case states.)
- *Effect on R1's cost.* The first-order term becomes s_j·d·O(1/n) = O(ln n·d/n²) per level, i.e.
  O(d³ ln n/n²) in total. The horizon is still n^{2/3}.

*Numerical sanity check of (2):* experiments/nt_multi_check.py, with g ≡ 1 and point-weighted counts. On 60 random loopless configuration multigraphs (n ≤ 12), 0 ≤ U − N ≤ 4m²d²Σ_adj(M²)_uv holds, with max ratio 0.344 (results/nt_multi_check.txt). There is a test in the harness.

**Status after §68.**
- Every item of the PC-c chain (pc_c_theorem.md, pc_c_full.md and R1, §60–§68) is now written line by
  line, with explicit constants. The efficiency horizon is n^{2/3}; the initial-set multiplicity cap gives
  n^{3/5} with m ≤ 4.
- PC-c (d ≤ n^{3/5−δ}) is now a *complete written proof, not independently verified*. Given the record (four
  reviews, three structural fixes, two overestimate corrections), I still do not claim it as an established
  theorem without an independent check. The best result claimed as proved remains PC-b.

## 69. Extension to multiplicity cap m = 5: PC-c′ (d ≤ n^{2/3−δ}) (iterations 65–66)

**Motivation.** §67 showed that, after the RP correction, every efficiency term of PC-c is o(1) up to n^{2/3}.
The only constraint pinned at n^{3/5} is the initial set's cap M_{uv} ≤ 4: E[#5-fold edges] = d⁵/(240n³)(1 + o(1)).
This section audits every PC-c step for its dependence on the cap m and sets m = 5.

**Modified algorithm REG″₅.**
- Ω and 𝒜: ℓ_u ≤ 2, M_{uv} ≤ 5, and Λ := j + 2t + 3w + 4z ≤ H = ⌊nd/24⌋, where z is the number of 5-fold edges.
- Phase-M strata (j, t, w, z, q).
- Moves: the same completed d-switching. The multi-part types now include *quintuple-part*: remove 2 pairs
  of a 5-fold edge (5 → 3, ΔΛ = −2).
- Rates: main and jump rates come from BR per (t, w, z, q)-slice. The multi-part and RP types are
  under-weighted, with w_T maximal and feasible, exactly as in pc_c_full.md II.3.

**Audit, step by step (numbering of pc_c_theorem.md).**
1–2. *Exactness* (Theorem I; WA-cyc, WA-iter, WA-pt). These hold for any finite state space, strata, move
     types and parameters satisfying (V1) and (V2). They do not depend on m.
3. *INIT* (P(𝒜) ≥ 1/2).
   - First moment for 6-fold edges: E = C(n, 2)·C(d, 6)²·6!/∏_{i=0}^{5}(nd − 1 − 2i)
     ≤ (n²/2)·d¹²/(6!·(nd)⁶)·(1 + O(1/(nd))) = d⁶/(1440n⁴)·(1 + o(1)).
     *Proof:* choose the vertex pair, 6 points at each end, and a bijection. Each fixed set of 6 pairs
     is present with probability 1/∏(nd − 1 − 2i). ∎
   - Triple loops: d³/(48n²)(1 + o(1)) (unchanged, §47).
   - E[Λ₀] = E[j₀] + O(d⁴/n²) ≤ (1 + o(1))d²/4, since E[t₀] = O(d³/n), E[w₀] = O(d⁴/n²), E[z₀] = O(d⁵/n³).
     Markov gives P(Λ₀ > nd/24) ≤ 6d/n·(1 + o(1)).
   - For d ≤ n^{2/3−δ} the total is ≤ n^{−3δ}/48 + n^{−6δ}/1440 + o(1) = o(1). ∎
4–7. *Phase L.* No phase-M multiplicity enters these counts, except through validity (a loop switching
     must not create a 6-fold edge). That exclusion is a local term (≤ C·md per move), already covered by
     the "local terms ≤ C·d²" allowance of IV.3. No change.
8. *Forward counts (F-multi).* The formula is general in the multiplicity μ_{uv}, and the proof
   (inclusion–exclusion over shared vertices) never uses μ ≤ 4. Enumeration check at μ = 5:
   experiments/f_multi5_check.py, (n, d) = (7, 6) and (8, 5), exact (results/f_multi5_check.txt).
9. *B-range″.* The formula is written purely in M, for any multiplicities. Brute-force check with a 5-fold
   edge: experiments/b_range_m5_check.py (exact; harness test test_b_range_formula_with_quintuple). The
   variation bound is (10m + o(1))/(nd) = (50 + o(1))/(nd).
10. *NC\* (with R1).* The constants depend linearly on m (10(m + 1)) through local terms, and on k_max ≤ d/2.
    The correlation term (96 + 16)ℓd³ does not depend on m. There is one more slice coordinate z, and Lemma
    BR decouples per slice regardless.
11. *BR and (★).* The level model per slice is unchanged. (★)'s bounds use only j ≤ H and A₀ ≥ (3/4)nd.
    No m.
12. *Multi-part under-weighting.*
    - NT′ overlap. *Tightened:* in §68(2) the factor m² is unnecessary. The overlap through a common
      neighbour w has weight M_{uw}M_{vw}, already counted in (M²)_{uv}, times ≤ d² for the free
      endpoints. So U_T − N_T ≤ 4g_max·d²·Σ_adj(M²)_{uv}. (Checked by experiments/nt_multi_check.py, now testing the bound without m²:
      results/nt_multi_check.txt.) Almost all targets have M_{uv} = 1 (g = 12), so the overlap cost stays
      ≈ 4d/n² per level.
    - Profile part: g = 2(m + 2)(m + 1) = 84 at m = 5.
    - RP: C_RP·m⁴ = 8·625. Total O(m⁴d⁴/n³), with horizon n^{3/4}.
13. *SV (drift).* Every multi-part move has ΔΛ ≤ −2 and every main move ΔΛ = −1. The drift argument (SV′) uses
    only these and the rate bounds, so it is unchanged.
14. *COMB′.* The ≤ 2-visits-per-level argument is unchanged. Cap-boundary anchors (sources with a 6-fold
    edge are absent) depend on (t, w, z) up to local terms, and their cost is bounded as in §59, by the RP
    bound.

**Constants** (experiments/pcc_constants_m5.py, results/pcc_constants_m5.txt). The total log-loss bound, with
P(not 𝒜):

| d | n = 10⁶ | 10⁸ | 10¹⁰ | 10¹² |
|---|---|---|---|---|
| n^0.60 | 7.09 | 2.06 | 0.69 | 0.29 |
| n^0.62 | 12.4 | 4.76 | 2.12 | 1.06 |
| n^0.64 | 23.7 | 12.5 | 7.67 | 5.09 |
| n^0.66 | 49.6 | 36.7 | 31.1 | 27.6 |

- Every row decreases in n, as the n^{−3δ} rate predicts; the dominant term is NC*'s correlation term,
  ≈ 112d³/n².
- P(not 𝒜) ≤ 0.07 throughout.
- The bounds are bounded constants for fixed δ, but astronomically small at practical n near n^{2/3}. That
  is a statement about crude constants, not about the theorem.

**Statement (PC-c′, same status as PC-c).** For every fixed δ > 0, REG″₅ is an exactly uniform sampler of
d-regular graphs for d ≤ n^{2/3−δ} (nd even), with expected running time poly(n)·e^{O(1)}.
- *Status:* this is a parametric extension of the PC-c write-up. Every step above is either m-free or has an
  explicit m-dependence that was audited here.
- It inherits PC-c's status: a complete written proof, **not independently verified, not claimed**. The best
  claimed result remains PC-b.

**What would push past n^{2/3}.** Three terms reach the n^{2/3} wall simultaneously:
- NC*'s correlation term (d³/n²);
- the NT′ overlap (d³/n²);
- the triple-loop first moment (d³/n²), which could be handled by allowing ℓ_u = 3 in phase L.

The first two are intrinsic to under- or over-weighting a single anchor class against a uniform state. By
Lemma UW they cost the max-minus-mean variation of a triangle-type statistic. Going beyond n^{2/3} needs
those classes *equal-weighted*, i.e. made into BR-type exact flows sliced by the triangle count. This is the
same repair that R1 did for q, applied to Tri. Recorded as the next structural step (route 1‴).

## 70. Lemma CORR-spec: a spectral bound for NC*'s correlation term (iteration 67)

**Lemma CORR-spec.** In the decomposition B_s = Prof + Corr + Cyc of §60, the single-edge graph G_s (adjacency
A, degrees a_x ≤ d) satisfies
  0 ≤ R₂ ≤ d·Σ_x k_x²,  0 ≤ R_b ≤ d²·Σ_x k_x²,  0 ≤ R_a ≤ 8d·R₂,
and Σ_x k_x² = 2j + 2q, since Σk = 2j and Σk(k − 1) = 2q. Hence
  |Corr| ≤ 64dR₂ + 16R_b + 16R₂ ≤ (80d² + 16d)(2j + 2q).
*Proof.*
- R₂ = kᵀAk ≤ λ_max(A)‖k‖², and λ_max(A) ≤ max degree ≤ d.
- R_b = Σ_{y≠y′} k_yk_{y′}(A²)_{yy′} ≤ kᵀA²k: the dropped diagonal terms are ≥ 0, and kᵀA²k ≤ λ_max(A)²‖k‖² ≤ d²‖k‖².
- R_a ≤ 8dR₂ is §60.
- Corr = −8R_a − 16R_b + 16R₂ lies in [−64dR₂ − 16R_b, 16R₂], and its range is bounded by the sum. ∎
- *Check:* experiments/bs_decomp_check.py now asserts both spectral bounds (40 graphs, all hold).

**Why this matters.** §60 bounded R₂ ≤ 2jd·k_max and R_b ≤ 2jd²k_max with k_max ≤ d/2. That is a range of
≈ 80jd³, which is the source of NC*'s 112·d³/n² term, the dominant efficiency term (§67). In the R1 design q is a
*stratum coordinate*, so the new bound is uniform over each (j, q)-stratum. Together with §68(1), the Σk³
term ≤ 36d²(2j + 2q), so NC*'s non-cycle range at stratum (j, q) is ≤ 232d²(j + q).

**Lemma QV (q along the trajectory).**
- *Claim:* E[Σ_t (μ/ℓ_t)·q_t] ≤ C·μ ln n·d⁴/n, with the sum over phase-M steps t, at level ℓ_t = Λ_t ≥ 1 and
  q-value q_t.
- *Proof.*
  - Every move either removes pairs of a multi-edge, which never increases q (removing a double at u₁v₁
    lowers k_{u₁}, k_{v₁}), or creates a coincidence. A created double x–y raises q by k_x + k_y ≤ d.
    Created higher multiplicities raise Λ but change q by the same kind of bound.
  - So q_t ≤ Y := q₀ + d·C_∞, where C_∞ is the total number of created coincidences.
  - Let X := Σ_t μ/ℓ_t. By Cauchy–Schwarz, E[XY] ≤ (E X²)^{1/2}(E Y²)^{1/2}.
  - (i) X ≤ μ·Σ_ℓ V_ℓ/ℓ, with V_ℓ the number of visits to level ℓ. A move stays on or rises from a level
    with probability ≤ p := 8d/n(1 + o(1)) (Part IV.1; Lemma SV′ for jumps). So each V_ℓ is dominated by
    1 + Geometric(1 − p) plus returns from above. The returns are bounded the same way, as in COMB′, so
    E[V_ℓ²] = O(1) uniformly in ℓ. Levels above Λ₀ + O(1) are reached only by rises. With ℓ ≤ H, this gives
    E X² ≤ C μ²(ln n)².
  - (ii) E q₀² = O((d⁴/n)² + d⁴/n), since q₀ is a sum of weakly dependent pair-of-doubles indicators with mean
    ≈ 2μ²/n ≈ d⁴/(8n) in the configuration model.
  - (iii) C_∞ is a sum over T moves of indicators, each with conditional probability ≤ 8d/n. With
    E T² ≤ C(E Λ₀²) = O(d⁴) by SV′, this gives E C_∞² = O((d³/n)² + d³/n).
  - Hence (E Y²)^{1/2} = O(d⁴/n + d⁴/n + d²) = O(d⁴/n + d²). ∎
  - *Status of the proof:* (i) uses the per-level visit tail, which COMB′ uses only in expectation. The
    second-moment version is the same geometric domination, written here in one line. Mark QV as
    *written, to be verified* in the next review pass.

**Consequence.** NC*'s non-cycle cost is
  Σ_t (2 + 2μ/ℓ_t)·232d²(ℓ_t + q_t)/(n²d⁴)(1 + o(1))
  = O(μ/(n²d²))·E[Σ_t (ℓ_t + q_t)] + O(1/(n²d²))·E[Σ_t (μ/ℓ_t)(ℓ_t + q_t)]
  = O(d²/n²) + O(μ ln n·(d⁴/n + d²)/(n²d²)) = O(d⁴ln n/n³ + d² ln n/n²).
- Its horizon moves from n^{2/3} to n^{3/4}.
- Constants (experiments/pcc_constants_v3.py, using the heuristic q̄(ℓ) = 4ℓ²/n in place of QV's worst
  case; results/pcc_constants_v3.txt): at d = n^{0.64} the total loss bound is 2.89 / 1.02 / 0.48 / 0.29 for
  n = 10⁸, 10¹⁰, 10¹², 10¹⁴, compared with 12.5 / 7.67 / 5.09 at n = 10⁸, 10¹⁰, 10¹² before.

**The new binding terms.** All three are ≈ d³/n², i.e. horizon n^{2/3}:
1. the NT′ overlap (mean triangle structure E[O] ≈ d²·E[Tri], against min O = 0 for triangle-poor states),
   ≈ 4d/n² per level;
2. the triple-loop first moment in INIT, d³/(48n²);
3. the R1 third-order mismatch, ln³n·d⁶/n⁴ (borderline at n^{2/3}).

Items 2 and 3 are technical:
- 2: allow ℓ_u = 3 in phase L, which needs B-loop and F-loop with triple loops;
- 3: the R1 slope uses s_j = 4 ln(μ/j)/n, and a finer q-tilt would reduce it.

Item 1 is structural. Under-weighted triple-part anchors cost (1 − r)·(E O − min O)/min B, so either
r → 1 (equal-weight the triple-part class) or Tri must enter the stratum. This is route 1‴; next iteration.

## 71. Route 1‴: Tri-sliced strata for the NT′ overlap. Exact overlap formula and design (iteration 68)

**Why.** After §70, the structural n^{2/3} wall is the NT′ overlap.
- Triple-part anchors are under-weighted (r < 1), so Lemma UW charges (1 − r)(E O − min O)/min B.
- O ≈ 4d²·(weighted triangle count) has mean ≈ 4d²·d³ while min O ≈ 0 inside a stratum. This is ≈ 4d/n² per
  level, ≈ d³/n² in total.
- Making the triangle statistic a stratum coordinate removes E O − min O at leading order, because L(σ) may
  depend on it.

**Lemma NT″ (exact overlap, multigraph targets).** For an ordered adjacent pair (u, v) of a loopless
multigraph M (d-regular at the point level), let O_{uv} be the point-weighted number of ordered (u₂, u₃, v₂, v₃)
with u₂ ≠ u₃, v₂ ≠ v₃, none in {u, v}, and {u₂, u₃} ∩ {v₂, v₃} ≠ ∅. Then
  O_{uv} = 4S₁ − 2S₂, with
  S₁ = Σ_w M_{uw}M_{vw}(d − M_{uv} − M_{uw})(d − M_{uv} − M_{vw}),  S₂ = c_{uv}² − Σ_w M_{uw}²M_{vw}²,
  where c_{uv} := (M²)_{uv}.
- *Proof.*
  - Inclusion–exclusion over the four events u₂ = v₂, u₂ = v₃, u₃ = v₂, u₃ = v₃.
  - Each single event, say u₂ = v₂ = w, contributes Σ_w M_{uw}M_{vw}·(Σ_{u₃∉{u,v,w}} M_{uu₃})·
    (Σ_{v₃∉{u,v,w}} M_{vv₃}) = S₁. The constraints u₃ ≠ v₃ etc. are *not* imposed in a single event.
  - Of the six pairwise intersections, only {u₂ = v₂, u₃ = v₃} and {u₂ = v₃, u₃ = v₂} are consistent with
    u₂ ≠ u₃ and v₂ ≠ v₃. Each contributes Σ_{w≠w′} M_{uw}M_{vw}M_{uw′}M_{vw′} = S₂.
  - Triple intersections are inconsistent. So O = 4S₁ − 2S₂. ∎
- *Check:* experiments/nt_overlap_exact.py, exact on 388 adjacent pairs of 12 random multigraphs; harness test
  test_nt_overlap_exact_formula. With M ≡ 1 it reduces to Lemma NT's 4c(d − 2)² − 2c(c − 1).

**Decomposition.**
- Expanding S₁: O_{uv} = 4(d − M_{uv})²c_{uv} − 4(d − M_{uv})Σ_w M_{uw}M_{vw}(M_{uw} + M_{vw})
  + 6Σ_w M_{uw}²M_{vw}² − 2c_{uv}².
- With N_T = U_T − Σ_{(u,v)} g(M_{uv})O_{uv}, define the stratum statistic
  τ := Σ_{(u,v): M_{uv}≥1} g(M_{uv})·(d − M_{uv})²·c_{uv}  (a point-weighted, g-weighted triangle count).
- Then Σ g·O = 4τ + Res, with Res = −4Σ g(d − M)Σ_w M_{uw}M_{vw}(M_{uw} + M_{vw}) + 6Σ gΣ_w M²M² − 2Σ g c².
- *Within-stratum variation of Res* (strata now include τ):
  - The term 2Σ_e g c_e² lies in [0, 2g·max c·Σ c] ⊆ [0, 2g·d·τ/(g(d − m)²)]. So its range is ≤ 2dτ/(d − m)²·
    (1 + o(1)) ≈ 2d·(6Tri), and with E Tri ≈ d³/6 this is ≈ 2d⁴. Relative to min B ≈ n²d⁴ this is 2/n² per
    level, d²/(2n²) in total.
  - In the first term, Σ_w M_{uw}M_{vw}(M_{uw} + M_{vw}) = 2c_{uv} + Σ_w M_{uw}M_{vw}(M_{uw} + M_{vw} − 2). The
    2c part is 8(d − M)·c, whose M ≡ 1 contribution is a fixed multiple of τ/(d − 1) up to multi-edge
    corrections. The remainder involves only multi-edges at w: ≤ 4d·m²·Σ_{multi uw}Σ_v M_{vw} ≤ 4m²d²·(j + t + w).
    That is relative 4m²j/(n²d²) per level, O(m²d²/n²) in total.
  - The 6ΣM²M² term is ≤ 6m²·Σ c over pairs touching a multi-edge, the same bound.
  - The two fixed-multiple pieces (4(d − 1)²c and 8(d − 1)c on simple edges) are *not* both functions of τ
    alone once multi-edges have different g and (d − M) factors. The mismatch is supported on multi-edge
    pairs: ≤ g_max·4d²·Σ_{(u,v): M≥2} c_{uv}. **This needs care:** the worst case is
    Σ_{multi} c_{uv} ≤ j·m·d (doubles placed on high-codegree pairs), which costs O(g m d³/n²) in total, again
    the n^{2/3} wall. *Fix:* the stratum statistic must be the *exact* leading part τ (as defined, with
    g(M)(d − M)² inside), not the simple triangle count. With τ as defined, the leading 4(d − M)²c term is
    exactly 4τ. The 8(d − M)c piece is (8/(d − M))·(the same summands): relative to τ's summands it is
    smaller by 2/(d − M), and its mismatch over multi-edge pairs is ≤ 8g·Σ_{multi}c_{uv}·d ≤ 8g m jd², which
    is relative O(gmj/(n²d²)) per level and O(g m d²/n²) in total. Fine.
- *Conclusion (proved part):* with τ as a stratum coordinate, the within-stratum range of the triple-part
  anchor count is ≤ (profile part 4g·jd²) + 2dτ/(d − m)² + O(g m²jd²). The total cost is
  O(g m² d²/n²) = o(1) up to d = o(n). **The NT′ overlap wall is removed at the level of within-stratum
  variation.**

**The price: τ changes along moves (an R1-type mismatch).** The parameters (h, c) may now depend on τ. Write
the τ-dependence of log h at level ℓ as slope S_τ(ℓ) per unit τ.
- The accumulated relative weight difference is ≈ Σ_{levels} 4(1 − r)/min B ≈ 2μ·4/(n²d⁴), so
  S_τ ≈ 2/(n²d²).
- A move changes τ by Δτ, with |Δτ| ≤ C g d³ in the worst case (4 new and 4 removed pairs, each touching
  ≤ d·m codegrees, each weighted g d²).
- *First-order mismatch.* At a target, W(y) carries the factor exp(S_τ·Δτ(anchor)), averaged over anchors.
  Its variation within a stratum is S_τ·(range over y of the anchor-mean of Δτ).
  - If that anchor-mean varies by only O(g d⁴/n) (the analogue of R1-c, where the anchor-mean of Δq has
    relative O(1/n) residual), the cost per step is ≤ 2/(n²d²)·Cgd⁴/n = O(g d²/n³). That is O(g d⁴/n³) in
    total, with horizon n^{3/4}.
  - The worst-case bound S_τ·Cgd³ = O(g d/n²) per step would give d³/n² again. *So the analogue of R1-c for
    τ (Lemma MEAN-τ) is required.*
- *Second order:* S_τ²·E[Δτ²] ≤ (4/(n⁴d⁴))·C²g²d⁶ = O(g²d²/n⁴) per step. Negligible.

**Remaining lemmas for route 1‴** (to be written line by line):
1. *MEAN-τ.* Within a (j, q, τ, t, w, z)-stratum, the anchor-mean of Δτ over each anchor class varies by
   O(g d⁴/n). Expected proof: Δτ is a sum of codegree changes at the 8 touched pairs. The anchor-sum of the
   target-side codegrees is Σ_e c_e·(2-path weights), i.e. τ-like plus Σ c² terms of relative size d/(d²/n)…
   *to be checked*. The source-side codegrees of the removed pairs (u₂v₂ etc., non-edges in y) sum to
   Σ_{x}(d² − σ_x)-type profile terms, i.e. stratum functions.
2. *BR with τ-tilt:* the same as R1's construction, with the slope S_τ added. Both slopes are small (q: ln n/n;
   τ: 1/(n²d²)) and enter additively at first order.
3. *Visit bound:* τ does not affect the Λ-level structure, so COMB′ is unchanged.

**Status.**
- Lemma NT″ is proved (exact, checked).
- The within-stratum part of the overlap wall is removed (proved, modulo the clean statement of the
  multi-edge corrections above).
- The route-1‴ mismatch needs Lemma MEAN-τ, which is open.
- The other n^{2/3} terms (triple loops in INIT; R1 third order) are untouched.
- Nothing new is claimed.

## 72. MEAN-τ fails in the worst case; the fix is a second statistic κ, and the hierarchy closes (iteration 69)

**What MEAN-τ needed.** §71: the τ-mismatch costs S_τ·(within-stratum range of the anchor-mean of Δτ) per step,
with S_τ ≈ 2/(n²d²). For horizon n^{3/4} the range must be O(g d⁴/n), i.e. the anchor-mean of ΔTri must be
O(d²/n) uniformly over the stratum.

**Counterexample (failed attempt, recorded).**
- The source side of ΔTri includes the triangles created by restoring the removed pairs u₂v₂ and u₃v₃. In the
  target, u₂–u₁–v₁–v₂ is a 3-path, so the anchor-mean of this part is the anchor-mean of codeg(u₂, v₂) over
  3-paths, i.e. a 5-cycle statistic.
- For a random d-regular graph it is ≈ d²/n. For a disjoint union of C₅ blow-ups (parts of size d/2;
  d-regular and triangle-free) it is exactly d/8, independent of n. (Computed with the walk version:
  experiments/mean_tau_counter.py, results/mean_tau_counter.txt; e.g. n = 800, d = 40 gives 1.95 for random
  and 5.0 for the blow-ups.)
- Gluing such components to a triangle-rich part gives states with the *same* (j, q, τ) as typical states
  but anchor-mean Θ(d). So the range is Θ(g d³) and the cost S_τ·Θ(g d³) = Θ(g d/n²) per step, which is the
  d³/n² wall again.
- **Conclusion:** MEAN-τ is false as a worst-case statement over (j, q, τ)-strata.

**Fix: slice by κ as well.**
- Let κ := Σ over point-weighted 3-paths (u₂, u₁, v₁, v₂) of (M²)_{u₂v₂}. This is the 5-cycle-type statistic;
  typical size ≈ nd³·d²/n = d⁵.
- With strata (j, q, t, w, z, τ, κ), the anchor-mean of Δτ is a + b·τ + b′·κ + (residual). The residual consists
  of Σ_e c_e²-type and profile-type terms, whose worst-case anchor-mean is O(d²/n) (§71's Σc² bound), so the
  τ-mismatch costs O(g d⁴/n³) in total.
- *κ's own mismatch (the hierarchy closes at level 2).* h depends on κ only through τ's mismatch, so its
  slope is
  S_κ ≈ μ·S_τ·(g d²·∂(anchor-mean ΔTri)/∂κ) ≈ (d²/4)·(2/(n²d²))·(g d²·2/(nd³)) = g/(n³d)
  per unit κ (per unit τ-normalised). The worst-case change of κ per move is O(d³): a new pair lies in
  ≤ d² 3-paths with codegree ≤ d, and changes ≤ 2d codegrees, each lying in ≤ d² 3-paths. So even the
  *worst case* costs ≤ S_κ·Cd³·(g d²) / (g d²) = C g d²/n³ per step, and O(g d⁴/n³) in total. No third
  statistic is needed for horizon n^{3/4}.
- *Status:* this is a scaling argument with worst-case per-move bounds. The exact expansion of the
  anchor-sum of Δτ into (τ, κ, residual), Lemma MEAN-τκ, is still to be written. Its coefficients come from
  the same inclusion–exclusion as Lemma NT″.

**Roadmap to d ≤ n^{3/4−δ} (all n^{2/3} walls, with their fixes).**

| wall (≈ horizon n^{2/3}) | fix | status |
|---|---|---|
| NC* correlation (d³/n²) | CORR-spec + QV (§70) | CORR-spec proved; QV written, to verify |
| NT′ overlap (d³/n²) | τ, κ slicing (§71–72) | NT″ proved; MEAN-τκ open |
| R1 third order (ln³n·d⁶/n⁴) | slice by q₃ := Σk³ too (the anchor-mean of Δ³ ≈ 8Σk³P_u/ΣP_u is then fixed up to 2Σk⁴, relative 1/d); slope of q₃ is third-order small | design only |
| triple loops in INIT (d³/(48n²)) | phase L with ℓ_u ≤ 3 (B-loop, F-loop with triple loops); 4-fold loops d⁴/(384n³) | open |
| 6-fold edges with m = 5 (d⁶/n⁴) | m = 7 (8-fold: d⁸/n⁶ → n^{3/4}); RP is m⁴d⁴/n³, still n^{3/4} | parametric, as §69 |

Terms that are genuinely at n^{3/4}: NC* after CORR-spec (d⁴ ln n/n³), RP (m⁴d⁴/n³), R1 second order
(ln²n·d⁴/n³), and the κ mismatch (g d⁴/n³). So route 1‴ cannot pass n^{3/4} without a further round of
the same kind.

**Strategic reading.**
- Each round of slicing moves the horizon by a constant in the exponent (3/5 → 2/3 → 3/4). The cost is a
  growing number of statistics and lemmas, each of which has needed line-by-line correction in the past.
- Reaching d = Θ(n) by this route would need unboundedly many rounds. Route 1 cannot give the FULL range.
- The dense range needs a different idea: route 2 (CFTP) or route 3 (Liebenau–Wormald-based rejection).
  That is recorded as the plan after route 1‴.

## 73. Route 4′: sequential acceptance–rejection (SAR) over vertex exposure, with an asymptotic-enumeration upper bound (iteration 70)

**Re-assessment.** §72 showed that route 1 gains a constant in the exponent per round of slicing, so it cannot
reach the dense range. The FULL goal needs a route that works for d = Θ(n). The closest exact precedent is
Huber's exact sampler for perfect matchings of dense regular bipartite graphs (M. Huber, *Exact sampling from
perfect matchings of dense regular bipartite graphs*, Algorithmica 44 (2006); arXiv:math/0310059,
https://arxiv.org/abs/math/0310059).
- Its key device is an upper bound on the permanent that is *superadditive along the self-reduction*: a
  weaker cousin of Bregman's bound.
- With such a bound, sequential acceptance–rejection is exactly uniform, with acceptance probability
  per/bound.
- For general (non-bipartite) dense regular graphs no exact polynomial sampler is known. Gao and Greenhill
  (arXiv:1807.00964, https://arxiv.org/abs/1807.00964) state that uniform generation for d ≳ √n is open.
  The Tutte gadget reduces d-factors to perfect matchings, but the Kahn–Lovász hafnian bound on the gadget
  is off by exp(Θ(n² log n)) (computed in passing), so the gadget plus a generic Bregman bound is dead.

**Self-reduction.**
- A *node* is a degree sequence d = (d₁, …, d_m) on the remaining vertices, in a fixed order.
- Its children are the subsets S ⊆ {2, …, m} with |S| = d₁, the possible neighbourhoods of vertex 1; the child
  is (d_j − [j ∈ S])_{j≥2}.
- Then N(d) = Σ_S N(child_S) exactly, where N counts labelled simple graphs with degree sequence d, and the
  leaf is the empty sequence, with N = 1. No forbidden-pair bookkeeping is needed: every pair among the
  remaining vertices is still free.

**Lemma SAR (exactness).** Let U ≥ 0 on nodes, with U(∅) = 1, U(d) > 0 for every graphical d, and
Σ_S U(child_S) ≤ U(d) for every node with U(d) > 0. SAR works as follows: at node d, move to child S with
probability U(child_S)/U(d), and reject with the remaining probability. Then every graph on the root degree
sequence is output with probability exactly 1/U(root), and the acceptance probability is N(root)/U(root).
- *Proof.* A graph G determines a unique root-to-leaf path d⁰, d¹, …, dⁿ = ∅, with all nodes graphical and
  hence U > 0. The probability of following it telescopes: Π U(d^{i+1})/U(d^i) = U(∅)/U(d⁰) = 1/U(root). Every
  accepted output corresponds to such a path. ∎
- *Checks:* experiments/sar_sampler.py. Harness test test_sar_exact_uniformity_small:
  - with U = N·K(m) (K nondecreasing), the exact path probabilities of all realizations for (n, d) = (6, 2),
    (6, 3) and (7, 2) equal 1/U(root);
  - a 3000-sample Monte Carlo run passes the harness uniformity report.

**What a polynomial dense sampler needs (the SAR programme).**
- (P1) An explicitly computable F(d) ≈ N(d), with *per-step consistency*
  Σ_S F(child_S) ≤ (1 + e_m)F(d) for all nodes d of size m that U must cover, and Σ_m e_m = O(log n). Then
  U(d) := F(d)·Π_{k≤m}(1 + e_k) is superadditive and U(root)/N(root) ≤ poly(n)·F(root)/N(root).
- (P2) F(root)/N(root) = O(1), i.e. an asymptotic enumeration formula at the root.
- (P3) Efficient sampling of S ∝ F(child_S). For formulas of the form Π_j C(m − 2, d_j − s_j)·φ(Σ_{j∈S} d_j)
  this is a DP over (|S|, Σ_{j∈S} d_j), polynomial.
- (P4) Coverage of *atypical* nodes. Every graphical node needs U > 0 and superadditivity, including degree
  sequences far from regular, which the sampler reaches only with small probability.

**Probe: the McKay–Wormald 1990 dense formula as F.**
- The formula: F(d) = √2·exp(1/4 − γ₂²/(4λ²(1 − λ)²))·(λ^λ(1 − λ)^{1−λ})^{C(m,2)}·Π_i C(m − 1, d_i).
- experiments/sar_consistency_probe.py computes R(d) := Σ_S F(child_S)/F(d) exactly (by a DP over
  (|S|, Σ_{j∈S} d_j)) on random near-regular nodes (λ = 1/2, spread ≈ ½√m uniform).
- Results (results/sar_consistency_probe.txt): mean |R − 1| = 1.5e-3, 2.7e-4, 6.6e-5, 1.9e-5 for
  m = 20, 40, 80, 160, i.e. **≈ m^{−2}**, while the formula's own relative error is only o(1).
- So for typical nodes the per-step consistency defect is summable: Σ_m e_m = O(1), not just O(log n), and
  (P1) holds with room to spare *empirically*.
- Spread dependence (experiments/sar_spread_probe.py, results/sar_spread_probe.txt), with the spread uniform
  on [−w, w], w = s√m:
  - s = 0.5: |R − 1| ≤ 7e-4 (m = 30), ≤ 2e-4 (m = 60), and R < 1 throughout (consistency holds with no
    slack);
  - s = 1: |R − 1| ≈ 1e-2 → 1e-3, both signs;
  - s = 2: up to 0.68 (m = 30) and 0.11 (m = 60).
  - So the MW formula's consistency degrades quickly beyond typical spread. Its validity range is spread
    ≤ m^{1/2+ε}, but its *consistency* at moderate m needs higher-order terms.

**Obstructions and next steps (precise).**
1. (P1) rigorously. Per-step consistency to O(m^{−1−ε}) needs an asymptotic formula whose error term is
   itself an explicit smooth expansion to sufficient order. The candidate machinery is Isaev–McKay's
   complex-martingale cumulant expansion, which yields such expansions with explicit error bounds for
   degree-sequence counts. To be read and checked against the source before use.
2. (P4) atypical nodes. Use a family of formulas with growing validity: MW near-regular → the β-model /
   Barvinok–Hartigan formula for "tame" sequences → a crude but superadditive bound outside. One crude bound
   is *proved* superadditive here: W(d) := Π_j C(m − 1, d_j), since Σ_{|S|=d₁}Π_{j≥2}C(m − 2, d_j − s_j)
   ≤ Π_{j≥2}(C(m − 2, d_j) + C(m − 2, d_j − 1)) = Π_{j≥2}C(m − 1, d_j) ≤ W(d). It is off by exp(Θ(m²)), so it
   can only be used where the sampler's probability of arriving is exp(−Ω(m²)), i.e. at linear-size
   deviations. The intermediate (tame) zone needs the β-model formula and its own consistency.
3. The base case: m ≤ m₀ constant, by exact counting (count() above).

**Status.**
- Lemma SAR is proved and tested.
- The SAR programme reduces dense exact sampling to an analytic consistency statement (P1, P4) about
  asymptotic enumeration formulas, and the probe gives strong evidence for P1 at typical nodes (defect
  ≈ m^{−2}).
- Nothing about the dense range is claimed yet.
- This is now the most promising route to the full goal, and the next iterations go here.

## 74. Route 4′: Isaev–McKay 2025 gives P1 for tame nodes; Lemma ENT-SA; the remaining obstruction is P4 (iteration 71)

**Source check.** M. Isaev and B. D. McKay, *Asymptotic enumeration of graph factors by cumulant expansion*,
arXiv:2508.18731 (Aug 2025), https://arxiv.org/abs/2508.18731. Read from the arXiv HTML, Assumptions 1.1 and
Theorems 1.2–1.5; the proofs were not read.
- *Setting:* G is a dense host (here G = K_m). Λ = λ(1 − λ), λ = Σd_j/Σg_j. β is an approximate solution of the
  β-model equations, with residual δ_j = Σ_k λ_jk(β) − d_j and λ_jk(β) = e^{β_j+β_k}/(1 + e^{β_j+β_k}).
- *Assumptions 1.1:*
  - |β_j − β_k| ≤ C (tameness);
  - Λ ≥ B·n^{σ−1};
  - a Cheeger and min-degree condition, trivial for K_m;
  - ‖δ‖_∞ = O(Λ^{1/2}n^{1/2−σ/2}) and ‖δ‖₁ = O(n^{1+ε}).
- *Theorem 1.2:* N(G, d) = 2M(G, d)/((2πΛn)^{n/2}|A|^{1/2})·exp(Σ_{r≤r₀} κ_r(R_{ℓ₀}(Y))/r! + O(n^{−p})) *for any
  fixed p > 0*, where M(G, d) = Π_{jk∈G}(1 + e^{β_j+β_k})/e^{Σ_j d_jβ_j}, and A and the cumulants κ_r are explicit.
- *Theorem 1.5 (regular):* for min{d, n − d − 1} ≥ n^σ,
  RG(n, d) = √2(λ^λ(1 − λ)^{1−λ})^{C(n,2)}C(n − 1, d)ⁿ·exp(Σ_{j≤k} p_j(Λ)/(Λ^j n^{j−1}) + O(Λ^{−k−1}n^{−k})).
- The previous paper (Isaev–McKay, *Complex martingales and asymptotic enumeration*, RSA 52 (2018),
  arXiv:1604.08305, https://arxiv.org/abs/1604.08305) contains the β-model connection for "δ-tame" sequences.
  Its §5.1 statement was not retrieved (the HTML is truncated), so it is not used.

**Consequence for P1 (§73).**
- Let F_p(d) be the Theorem 1.2 expression without the O(m^{−p}) term, evaluated with the *exact* β-model
  solution β*(d). Then δ = 0, so only tameness and Λ ≥ Bm^{σ−1} are needed.
- For every tame node d (|β*_j − β*_k| ≤ C) of size m: Σ_S F_p(child_S) ≤ Σ_S N(child_S)(1 + c_p m^{−p}) =
  N(d)(1 + c_p m^{−p}) ≤ F_p(d)(1 + c_p m^{−p})², *provided every child is tame*.
- So the per-step defect is e_m = O(m^{−p}), summable for p ≥ 2. This explains the ≈ m^{−2} decay seen in the
  §73 probe with the cruder MW formula.
- *Caveat (non-constructive constant).* c_p is not explicit in the theorem statement. The algorithm needs
  e_m ≥ c_p m^{−p}, so it takes e_m := m^{−3/2} for m ≥ m₁, where m₁ := (c_p)^2 is an unknown constant, and
  exact counting for m < m₁.
  - This yields an *existence* theorem: for each σ and C there is an m₁ making the algorithm exact.
  - It does not give an explicitly specified algorithm unless the constants in Isaev–McKay's proof are
    tracked.

**Lemma ENT-SA (proved).** M_β(d) := Π_{i<j}(1 + e^{β_i+β_j})·e^{−Σ_iβ_id_i} and M*(d) := inf_β M_β(d) satisfy
(i) N(d) ≤ M*(d); (ii) Σ_{|S|=d₁} M*(child_S) ≤ M*(d) for every node.
- *Proof of (i).* Under the β-model (independent edges with P(ij) = λ_ij(β)), every graph with degree
  sequence d has probability exactly 1/M_β(d). So N(d)/M_β(d) = P_β(deg = d) ≤ 1 for every β; take the infimum.
- *Proof of (ii).*
  - Fix β. For t > 0 and y_j ≥ 0, Σ_{|S|=k}Π_{j∈S} y_j ≤ t^{−k}Π_j(1 + t·y_j): this is the t^k-coefficient of
    a polynomial with nonnegative coefficients.
  - Apply it with y_j = e^{β_j}, t = e^{β₁}, k = d₁:
    Σ_S M_β(child_S) = Π_{2≤i<j}(1 + e^{β_i+β_j})·e^{−Σ_{j≥2}β_jd_j}·Σ_S e^{Σ_{j∈S}β_j}
    ≤ Π_{2≤i<j}(…)·e^{−Σ_{j≥2}β_jd_j}·e^{−β₁d₁}Π_{j≥2}(1 + e^{β₁+β_j}) = M_β(d).
  - Here child_S is evaluated at the restriction of β, using the identity
    e^{−Σ_{j≥2}β_j(d_j − s_j)} = e^{−Σ_{j≥2}β_jd_j}e^{Σ_{j∈S}β_j}.
  - Since M*(child) ≤ M_{β|}(child), we get Σ_S M*(child_S) ≤ M_β(d) for every β; take the infimum. ∎
- *Checks:* experiments/entropy_bound_sa.py, 81 random nodes with m = 3..8 including degrees 0 and m − 1:
  N ≤ M*, the max of Σ_children M*/M* is 1.000000000000, and the max of M*/N is 707
  (results/entropy_bound_sa.txt). Harness test: test_entropy_bound_superadditive.
- *Consequence.* SAR with U = M* is an exactly uniform sampler for *every* degree sequence. But its acceptance
  probability is N/M* ≈ 2(2πΛn)^{−n/2}|A|^{−1/2}, i.e. exp(−Θ(n log n)), so it is not polynomial. It is the
  universal *backstop* for P4.

**P4: the precise remaining obstruction (the tame/non-tame boundary).**
- Define U = F_p·K_m on tame nodes and U = c·M* elsewhere. Superadditivity can fail only at *tame parents with
  non-tame children*. There we need Σ_{non-tame c} U(c) ≤ (slack)·U(parent), but M*(c)/N(c) ≈ (2πΛm)^{m/2}.
- β* moves by O(1/m) per coordinate per step, *deterministically*, for every child. So a parent next to the
  boundary has a constant fraction of non-tame children, and the backstop's exp(Θ(m log m)) excess cannot be
  absorbed locally.
- A potential (supermartingale) correction B(d) = 1 + E[penalty on reaching the boundary] propagates the penalty
  upward. Under the uniform measure, reaching spread C costs exp(−Θ(m)) (one vertex deviating linearly),
  which does *not* beat exp(Θ(m log m)).
- *Needed:* a *per-vertex-local* backstop, i.e. a superadditive bound whose excess over N is poly(m) per
  extreme vertex rather than per vertex overall. One candidate is a hybrid: the Theorem 1.2 formula on the tame
  core times a β-model factor M only for the extreme vertices. With k extreme vertices, its excess
  poly(m)^k is beaten by the probability exp(−Θ(km)) of creating them.
- Proving superadditivity of such a hybrid, and the uniformity in C of Theorem 1.2's constants as C grows like
  log(n/m), are the two open items.

**Scope if completed.** Theorems 1.2 and 1.5 need Λ ≥ Bn^{σ−1}, i.e. min(d, n − d) ≥ n^σ, for *any* fixed σ > 0.
Together with route 1 (d ≤ n^{2/3−δ}, unverified) or PC-b (d ≤ √n(log n)^{1/4}, proved), the SAR programme
would cover the **full range**. The sparse end of SAR needs σ < 1/2 for the overlap with PC-b.

## 75. Route 4′, P4: a strategy via a hybrid local bound and a harmonic potential (iteration 72)

**Setting.** Write U(d) = Ĝ(d)·M*(d)·e^{Φ(d)}, where:
- M* is the β-model bound (Lemma ENT-SA);
- Ĝ(d) is a computable upper bound on G(d) := N(d)/M*(d) = P_{β*(d)}(X = d), the probability that the
  β*(d)-model graph has *exactly* degree sequence d;
- Φ is a potential.
On tame nodes the Isaev–McKay formula gives G to (1 + O(m^{−p})), so Ĝ := F_p/M*·(1 + c m^{−p}) there.

**Lemma SAR-POT (proved; a corollary of SAR).** Let r_S := Ĝ(c_S)M*(c_S)/(Ĝ(d)M*(d)), with a(d) := Σ_S r_S.
If Σ_S r_S·e^{Φ(c_S) − Φ(d)} ≤ 1 at every node, then U is superadditive. So SAR with U is exactly uniform,
with acceptance N(root)/U(root).
- A sufficient condition: Φ is a *supermartingale under the weights r_S/a(d)* with drift ≤ −log a(d), i.e.
  E_{r/a}[e^{Φ(c) − Φ(d)}] ≤ 1/a(d). ∎ (Immediate.)

**Lemma PB (proved).** Let S be a sum of independent Bernoulli(p_i) variables with variance V > 0. Then
max_k P(S = k) ≤ √π/(2√(2V)) ≈ 0.627/√V.
- *Proof.* P(S = k) ≤ (2π)^{−1}∫_{−π}^{π}|φ(θ)|dθ with |φ(θ)|² = Π(1 − 2p_i(1 − p_i)(1 − cos θ)) ≤
  e^{−2V(1−cos θ)}. Use 1 − cos θ ≥ 2θ²/π² on [−π, π]; then ∫e^{−2Vθ²/π²} over ℝ = π√(π/(2V)). ∎
- *Check:* experiments/poisson_binomial_max.py; the worst ratio over 3000 random instances is 0.69. Harness
  test test_poisson_binomial_max_bound.
- *Use.* Expose the non-tame ("extreme") vertices e ∈ E(d) first. Then
  G(d) ≤ Π_{e∈E} (0.627/√V_e) × sup_x P_{β*_T}(X_T = x),
  where V_e is the variance of e's remaining edges (Lemma PB, conditioning sequentially) and the sup is over
  the tame core T.
  - Each extreme vertex costs only a *constant factor* over its true local-CLT contribution
    (2πV_e)^{−1/2}: the factor is 0.627·√(2π) ≈ 1.57.
  - This replaces M*'s exp(Θ(m log m)) excess by c^{|E|}.
  - *Needed and open:* the sup version of Isaev–McKay for the tame core, sup_x P_β(X_T = x) ≤
    (1 + O(m^{−p}))·(value at the mean), uniformly for tame β. Their proof bounds the absolute Fourier
    integral, which should give this, but it has to be checked in the source.

**The boundary cost and why a harmonic potential pays for it.**
- Use a window W of normalized degree x_j = d_j/(m − 1) in which a vertex is switched from "core" to
  "extreme", interpolating Ĝ smoothly across W. A vertex inside W then costs ≤ c/(εm) per step in a(d) − 1.
- *Deterministic potentials fail (recorded).* A worst-case potential Φ = g(m)Σ_j f(x_j) must absorb a drift
  of up to 1/m per step. Over the whole run that is Σ 1/m = log(n/m₀), which exceeds any fixed window
  distance Δ. So Φ(root) ≥ n·(n/m₀)^{Ω(1)}·e^{−O(Δ)}, which is useless. (Worked out explicitly with
  f = A·e^{−γ·dist} and g = m^α: the requirement g(m) − g(m − 1) ≥ g(m − 1)γ/m forces
  g(n)/g(m₀) = (n/m₀)^γ against a spatial decay of only e^{−γΔ}.)
- *A harmonic potential works in expectation.*
  - Under the r-weights, x_j moves by a martingale-like step: it changes by +x_j/m or −(1 − x_j)/m, with
    step variance ≈ x_j(1 − x_j)/m².
  - The remaining variance from size m down to m₀ is Σ_{k=m₀}^{m} 1/k² ≤ 1/m₀. A vertex alive at size m
    enters W with probability ≲ e^{−Δ²m/2}·(local factor).
  - So the *expected* total boundary cost is Σ_m m·e^{−Δ²m/2}·c/(εm) = O(c/(εΔ²)) = O(1).
  - Take φ_m(x) := the expected future boundary cost of a single vertex started at (x, m), i.e. the solution
    of the backward equation. Φ(d) := Σ_{k≤m} e_k + Σ_j φ_m(x_j) is then a supermartingale with the right
    drift, and Φ(root) = O(1). That would give U(root)/N(root) = O(1), i.e. constant acceptance.
- *Open items for this step:*
  - (i) the r-weights are the M*-weights conditioned on |S| = d₁. Their drift E[Δx_j] ≈ (x_j − p_{1j})/m is
    O(1/m) with sign depending on the exposed vertex. It averages out over exposures but must be
    controlled, e.g. by exposing vertices in an order that balances it, or by including the drift in the
    backward equation;
  - (ii) the additive Φ ignores the coupling of the x_j through |S| = d₁ (a conditional-Bernoulli correction
    of relative size O(1/m));
  - (iii) nodes with many extreme vertices, where a(d) must still be bounded. Lemma PB makes Ĝ's excess
    c^{|E|}, and the window cost is per vertex, so this looks controllable, but it is unproved.

**Status of route 4′ after §75.**
- Proved: SAR, ENT-SA, SAR-POT, PB.
- From the literature (theorem statements checked, proofs not): Isaev–McKay Theorem 1.2, which gives P1 on
  tame nodes with a non-explicit constant.
- Open:
  - the sup-version of the tame local limit;
  - the potential construction (i)–(iii);
  - the constants (existence-type unless tracked).
- No dense-range theorem is claimed.

## 76. Route 4′: ENT-SA′ (exact row identity), the β*-martingale, and the potential in β-coordinates (iteration 73)

**Lemma ENT-SA′ (proved).** For every β and every node d,
  Σ_{|S|=d₁} M_β(child_S) = M_β(d)·P_β(Σ_{k≥2} ξ_{1k} = d₁),
where ξ_{1k} ~ Bernoulli(λ_{1k}(β)) are independent. Hence
  Σ_S M*(child_S) ≤ M*(d)·min(1, 0.627/√V₁(β*(d))),  V₁ := Σ_k λ_{1k}(1 − λ_{1k}).
- *Proof.* As in ENT-SA, Σ_S M_β(child_S) = Π_{2≤i<j}(1 + e^{β_i+β_j})e^{−Σ_{j≥2}β_jd_j}·e_{d₁}(e^{β₂}, …, e^{β_m}),
  where e_k is the elementary symmetric polynomial. Also Π_{j≥2}(1 + e^{β₁+β_j}) = Σ_k e^{kβ₁}e_k(…), so
  e^{−β₁d₁}e_{d₁}(…)/Π_{j≥2}(1 + e^{β₁+β_j}) = P_β(row sum = d₁). Multiply by the j ≥ 2 factors. The bound
  follows by taking β = β*(d) together with Lemma PB. ∎
- *Check:* experiments/beta_martingale.py (a). The identity holds to 7e-15. The PB form holds with max ratio
  0.38 (results/beta_martingale.txt). Harness test test_entropy_bound_row_identity.
- *Meaning.* M* loses exactly a local-CLT factor ≈ (2πV₁)^{−1/2} per exposed vertex. That is the
  exp(Θ(m log m)) of §74, now *localised per step*.

**Lemma BMART (probe; proof sketch).** Under the r-weights (S drawn from β*(d)-Bernoulli conditioned on
|S| = d₁), the fitted parameters satisfy η := β*(child) − β*(d)|_{[2..m]}, with
E[η_j] = O(1/m²) and sd(η_j) = O(1/m), for tame d.
- *Sketch.* The child equations are Σ_{k≥2, k≠j} λ(β_j + β_k) = d_j − s_j. At β = β*(d)| the left side equals
  d_j − p_{1j}, so L·η = −(s − p₁) + Q(η), where L is the Jacobian (≈ Λm·(I + rank-one)) and Q is quadratic with
  coefficients O(m).
  - E[s_j − p_{1j}] = O(1/m) under conditioning on the sum, because Σ_j p_{1j} = d₁ exactly (vertex 1's own
    equation).
  - Hence E[η] = O(1/m²) and Var(η_j) ≈ v_{1j}/(Λm)² = O(1/m²).
- *Probe* (exact enumeration, λ = 1/2, part (b)): m²·max_j|Eη_j| = 6.7, 2.1, 1.2, 1.0 and m·max sd = 8.3,
  3.5, 2.9, 2.8 for m = 8, 10, 12, 14. Both settle to constants.
- *Consequence.* In β-coordinates the deterministic O(1/m) drift of §75(i) *disappears*. It becomes
  O(1/m²), which is summable.

**Potential in β-coordinates.** Let Φ(d) := Σ_{k≤m} e_k + τ(m)·Σ_j h(β*_j(d) − b̂(d)), where:
- h(b) = A·e^{γ(|b| − C₁)} is convex and grows exponentially;
- b̂ is a centre (for example the mean of β*);
- τ(m) = Π_{k>m}(1 − Kγ²/k²) is a time weight.

A second-order expansion with drift O(1/m²) and variance O(1/m²) gives E[Δh] ≤ h·K′(γ + γ²)/m². So
τ·Σh is a supermartingale for a suitable K, *with margin τh·γ²/m²*.
- *Root value and growth.*
  - The window cost c/(εm) per vertex must be paid from that margin. This needs h ≥ cm/(εKγ²) in the
    window, i.e. A ~ cm/(εKγ²).
  - At the root (all |β_j − b̂| ≤ C₁ − Δ) this gives Φ ≤ n·A·e^{−γΔ}. With γ = 3 ln n/Δ that is o(1).
  - τ(m₀)/τ(n) ≤ exp(Kγ²/m₀) = n^{9K ln n/(Δ²m₀)}, which is polynomial once m₀ ≥ C ln n.
- *The base case is the new bottleneck.*
  - The Taylor expansion needs γ/m ≲ 1, so m ≥ m₀ = Θ(log n).
  - Below m₀, every node (an arbitrary degree sequence on Θ(log n) vertices) needs a superadditive bound
    with *polynomial* excess.
  - Exact counting at m₀ = C log n costs m₀^{O(m₀)} = n^{O(log log n)}, which is quasi-polynomial, so it
    does not suffice.
  - Candidate: U_base := M*(d)·Π_j min(1, 0.627/√V_j(β*(d)))·κ^{m}.
    - By ENT-SA′, vertex 1's factor is exactly what the step consumes.
    - The other vertices' factors grow by √(V_j/(V_j − v_{1j})) per step. On tame nodes this is
      ≈ e^{1/2} in total per step, i.e. e^{O(m₀)} = poly(n) overall.
    - Open: (a) worst-case nodes, where Σ_j v_{1j}/V_j is not O(1); (b) the change of β* itself between
      parent and child, which for extreme vertices is O(1), not O(1/m).

**Status.**
- Proved: ENT-SA′.
- Probed with a proof sketch: BMART, the drift problem of §75(i) solved in β-coordinates.
- Open:
  - the rigorous potential (second-order expansion with uniform constants);
  - the sup local limit for the tame core;
  - the base case at m₀ = Θ(log n) with polynomial excess;
  - coupling via |S| = d₁ (absorbed into BMART's O(1/m²)).

## 77. Route 4′: the base case is solved by exact counting over degree multisets (iteration 74)

**Lemma BASE (proved).** For a degree sequence d on m vertices, N(d) can be computed exactly in time
8^m·poly(m). Hence a uniformly random graph with degree sequence d can be generated exactly in the same time.
- *Proof.*
  - N(d) depends only on the multiset of d, by relabelling. Expose a vertex of the largest degree d₁. Its
    neighbourhood is determined, up to the symmetry within classes, by the numbers k_c of chosen vertices in
    each class c (the remaining vertices of residual degree c), with Σ_c k_c = d₁.
  - The number of neighbourhoods with a given (k_c) is Π_c C(n_c, k_c), and they all lead to the same child
    multiset. So N(ms) = Σ_{(k_c)} Π_c C(n_c, k_c)·N(child multiset).
  - Count the work:
    - the number of multisets of size m′ ≤ m with entries in [0, m′ − 1] is ≤ C(2m′ − 1, m′) ≤ 4^{m′};
    - the number of vectors (k_c) is ≤ Π_c(n_c + 1) ≤ 2^{Σn_c} ≤ 2^m;
    - the integers involved have O(m²) bits.
  - So memoised recursion takes ≤ 4^m·2^m·poly(m). For sampling, choose (k_c) with probability
    ∝ Π C(n_c, k_c)N(child) and then uniform subsets within each class. This is exactly uniform by the
    exact self-reduction. ∎
- *Check:* experiments/multiset_count.py agrees with the brute self-reduction on 120 random sequences (m ≤ 9).
  RG(10, 3) = 11180820, matching OEIS A002829. Harness test test_multiset_count_matches_self_reduction.
- *Use.* With m₀ = C·ln n the cost is n^{O(C)}, polynomial. So route 4′ needs U = exact N for all nodes with
  m ≤ m₀. This removes §76's base-case bottleneck. At m₀ + 1 the parent's U must be ≥ N, which holds because
  U = Ĝ·M*·e^Φ with Ĝ a rigorous upper bound on G.

**Updated route-4′ ledger.**
- *Proved:*
  - SAR (§73);
  - ENT-SA and ENT-SA′ (§74, §76);
  - PB and SAR-POT (§75);
  - BASE (§77).
- *From the literature, with statements checked:* Isaev–McKay 2025 Theorem 1.2, which gives P1 on tame nodes,
  with non-explicit constants.
- *Probed with a proof sketch:* BMART (β* is a near-martingale, drift O(1/m²)).
- *Open (the remaining chain for a dense-range theorem):*
  1. The sup local limit on the tame core: sup_x P_β(X_T = x) ≤ (1 + O(m^{−p}))·(value at the mean),
     uniformly for C-tame β. To be checked in Isaev–McKay's proof.
  2. The per-step ratio a(d) ≤ 1 + e_m + Σ_{j∈window} c/(εm) at *every* node with m > m₀, including nodes with
     many extreme vertices, for the hybrid Ĝ (extreme vertices exposed first, Lemma PB factors).
  3. The potential (§76) with uniform second-order constants, BMART made rigorous, and γ = Θ(log n/Δ), with
     m₀ = Θ(γ) so that BASE applies below.
  4. Constants: either track Isaev–McKay's constants, or state the result as an existence theorem.

## 78. Route 4′: item 1 (sup bound) reduced; a new obstruction P3 for non-product formulas (iteration 75)

**Lemma SUP (proved).** For every β and every integer vector x, P_β(X = x) ≤ G(x) := P_{β*(x)}(X = x).
- *Proof.* P_β(X = x) = N(x)/M_β(x) and G(x) = N(x)/M*(x), and M*(x) ≤ M_β(x). ∎
- *Use.* The sup over x of the core's local probability reduces to the supremum of the *own-mean* local
  probability G over the relevant x, which Isaev–McKay Theorem 1.2 evaluates on tame x.
- *Caveat (computed, not small).* sup_x G(x)/G(x̄) is e^{O(1)}, *not* 1 + O(m^{−p}). Write
  log G ≈ −½ log det L(β*) + ….
  - Its gradient in β* has O(1) components, since ∂log v_j/∂β_j = O(1)(1 − 2p).
  - So maximising log G(x) − D(x), with D ≈ ½Λm‖η‖², gains ‖a‖²/(2Λm) = O(1).
  - So a "sup-core" hybrid costs a static e^{O(1)}. That is harmless at the root, but it is *not* automatically
    step-consistent. Item 2 (§77) cannot be closed by a sup bound alone.

**New obstruction P3 (efficient exact sampling of the next neighbourhood).** SAR must draw S with probability
U(child_S)/U(d) exactly.
- For product-form formulas, Π_j w_j(s_j)·φ(Σ_{j∈S}a_j), a DP does it (§73). The McKay–Wormald formula is of
  this form.
- The Isaev–McKay formula F_p(child) depends on β*(child), a global non-linear function of S, so it is
  *not* of product form.
- *Attempts, each with the reason it fails:*
  - (a) *Rejection from the β-model proposal q(S)* (conditional Bernoulli, exactly samplable). Single-shot
    acceptance needs B̃ ≥ max_S U(child_S)/(q(S)U(d)). By ENT-SA′ and Lemma SUP this ratio is
    ≤ P_β(row = d₁)·G_f(child)/G_f(d)·K/K′, which is e^{O(1)} in the worst case over S. Single-shot rejection
    multiplies U by B̃ per step, giving e^{O(m)} in total. **Fails** unless B̃ = 1 + O(m^{−2}) uniformly in S.
  - (b) *Repeat until accept, then reject the attempt separately.* This needs ΣU(child)/U(d) exactly, which
    is not computable. **Fails.**
  - (c) *Path-dependent U.* Exactness forces Π_path U(c)/U(p) = 1/U(root) for every leaf, so U cannot be
    tied to the proposal. **Fails.**
  - (d) *Edge-by-edge exposure* (binary children, trivial sampling). The nodes are then d-factors of K_m
    minus a partial star at vertex 1. Theorem 1.2 applies while vertex 1 has ≥ τ_Q·m allowed pairs
    (min-degree condition (d)), but the last < τ_Q·m pairs need C(r, k) = e^{Θ(m)} enumeration.
    **Fails as stated.** Possible repair: a host-graph version where vertex 1's few remaining pairs are
    handled by a separate local factor. Open.
  - (e) *A second-order product-form surrogate* (Taylor-expand log F_p(child) in s to second order, with a
    low-rank quadratic part, and DP over the linear statistics). The third-order remainder is O(1) in the
    worst case over S. Open whether a "typical-S" restriction plus a crude bound elsewhere can be made
    consistent.
- *Low-degree vertices.* Theorem 1.2 needs per-vertex variance → ∞. A vertex of residual degree ≤ K (or
  ≥ m − 1 − K) has only C(m − 1, K) ≤ m^K neighbourhoods, so it can be exposed with exact enumeration.
  Residual degree 0 or m − 1 is removed exactly. Such vertices arise with probability e^{−Θ(m)} each.

**Ledger (route 4′).** Proved: SAR, ENT-SA, ENT-SA′, PB, SAR-POT, BASE, SUP. Open:
1. item 2, per-step consistency at nodes with extreme or low-degree vertices;
2. item 3, a rigorous potential;
3. **P3**, exact sampling of S from a non-product U; attempts (a)–(c) are dead, (d)–(e) are open;
4. constants.

P3 is the most basic gap: without it even the tame part of the algorithm is not implementable in polynomial
time. The McKay–Wormald formula has the right product form but only ≈ m^{−2} consistency empirically (§73),
and it degrades beyond typical spread. **Next:** pursue a product-form formula with provable O(m^{−1−ε})
consistency, i.e. a higher-order MW-type expansion, from the explicit p_j terms of Isaev–McKay Theorem 1.5
generalised to near-regular sequences.

## 79. Route 4′, P3: near-regular nodes are DP-friendly; the precise remaining obstruction is the "intermediate zone" (iteration 76)

**Near-regular nodes (spread ≤ m^{1−ε}).** On these nodes the formula can be made DP-samplable.
- *Mechanism.* With an explicit approximate β (Isaev–McKay Theorem 1.3: β_j = ½log(λ/(1 − λ)) + γ_j,
  γ_j ≈ (d_j − d̄)/(Λ(m − 2))), every quantity in Theorem 1.2 (M, |A|, the cumulants) becomes, after Taylor
  expansion in u_j := (d_j − d̄)/m, a function of
  - single-vertex terms Σ_j g(d_j) (product form), and
  - finitely many *power sums* P_a(y) = Σ_j (y_j − ȳ)^a, a ≤ A.
- *Truncation error.* The expansion is analytic in u with radius r₀ > 0. At spread ≤ m^{1−ε}, truncating at
  order A costs (m^{−ε}/r₀)^A ≤ m^{−p} once A ≥ (p + 1)/ε, a *fixed* number.
- *DP-friendliness (proved, elementary).* For a child y = d − 1_S,
  P_a(y) − P_a(d)|_{j≥2} = Σ_{j∈S}[(d_j − 1 − ȳ′)^a − (d_j − ȳ′)^a] + (mean-shift terms that depend only on |S|).
  These are *linear statistics of S with integer coefficients* of size ≤ m^a, after clearing denominators.
  - A DP over (|S|, the A linear statistics) has ≤ m^{O(A²)} states, which is polynomial for fixed A.
  - It samples S ∝ (product weights)·Ψ(statistics) exactly, as in §73.
- *Status.* The derivation of the explicit power-sum form from Theorem 1.2/1.3, with uniform constants, is
  *not written*. It is a standard but long Taylor computation; the McKay–Wormald formula is its A = 2
  truncation. **P3 is resolved for near-regular nodes modulo this derivation.**

**The intermediate zone: the precise obstruction.**
- Nodes with spread between m^{1−ε} and Θ(m) that are still tame are reached with probability
  exp(−Θ(m^{1−2ε})) at the low end, down to exp(−Θ(m)) at the top.
- By the potential argument (§75–76), the bound used there may exceed the truth by at most the inverse of
  that probability. Every product-form-samplable bound found so far has excess e^{Θ(m)}:
  - M*·Π_j PB-factors (constant factor per vertex, and the sequential variances shrink, giving e^{m/2});
  - β-model rejection with a worst-case envelope, e^{O(1)} per step.
- *The race:* exp(−Θ(m^{1−2ε})) does not beat e^{Θ(m)}. At spread Θ(m) the constants would have to be
  compared, and no bound with *per-step* excess 1 + O(m^{−1−ε}) that is product-samplable is known for general
  tame β.
- *Attempts in this zone, with the reason each fails:*
  - (i) Power-sum expansion with A growing: A ≈ p·log m/log(1/c) terms, so m^{O(log m)} DP states,
    quasi-polynomial. **Fails** (by a log).
  - (ii) Low-rank expansion of the β-model kernel κ(β_j + β_k), κ(t) = e^t/(1 + e^t)². κ is analytic only in
    a strip, so its eigenvalues decay geometrically, giving Θ(log m) modes for m^{−2} accuracy and a
    quasi-polynomial DP. **Fails** (by a log).
  - (iii) Hubbard–Stratonovich linearisation of the quadratic Gaussian factor exp(½δᵀKδ/m²). It is a
    positive mixture of product forms only for positive-semidefinite K. The relevant kernel κ(x + y) is a
    Hankel kernel of an alternating series κ(t) = Σ_n(−1)^{n+1}n·e^{−n|t|}, which is not completely
    monotone, so K is indefinite. **Fails as stated.** It might be repaired by splitting K = K₊ − K₋ and
    bounding the K₋ part by its average, but that costs ≈ μ₋Λ/m per step, which is not summable unless
    μ₋ = O(m^{−1−ε}).
- *What would close it:*
  - (α) a product-samplable bound with per-step excess 1 + O(m^{−1−ε}) on all tame nodes; or
  - (β) a proof that the sampler reaches spread ≥ m^{1−ε} with probability ≤ exp(−c·m), while the
    intermediate-zone bound has excess ≤ exp(c′·m) with c′ < c, i.e. explicit constants; or
  - (γ) a different exposure order that keeps nodes near-regular *deterministically*. This is impossible
    for adversarial children (§74), but perhaps achievable for all children with non-negligible U-weight.

**Ledger (route 4′).**
- Proved: SAR, ENT-SA, ENT-SA′, PB, SAR-POT, BASE, SUP; the DP-friendliness of power-sum formulas.
- Unwritten but standard: the power-sum expansion from Isaev–McKay with uniform constants.
- Open: the intermediate zone (α/β/γ); the rigorous potential; the per-step bound at nodes with low-degree
  vertices; constants.

## 80. Route 4′ restructured: accurate bounds everywhere, expensive-but-rare sampling. A concrete plan for the dense band d ≥ cn (iteration 77)

**Key observation (Lemma VISIT, proved).** In SAR, the probability of reaching a tree node v is exactly
U(v)/U(root).
- *Proof.* The probability of reaching v is the product of U(child)/U(parent) along the root-to-v path, which
  telescopes. ∎
- *Corollary.* Suppose U(v) = N(v)·K_{m(v)}·(1 + O(m^{−p})) at every node, with K nondecreasing in m. Then
  P_SAR(reach v) ≤ (1 + o(1))·N(v)/N(root) = (1 + o(1))·P_unif(the uniform graph extends v).
- So the SAR process visits nodes no more often than vertex exposure of a *uniform* random graph does, up to
  1 + o(1). Rare-node estimates can be done under the uniform measure.

**Consequence: the potential of §75–76 is unnecessary.** It was needed only to pay for *inaccurate* bounds at
non-tame nodes. If U is accurate everywhere (1 + O(m^{−p})), costs need only be paid in *running time*, at
rare nodes, through Lemma VISIT. Three zones:

| zone (node d of size m) | U | how S is sampled | cost | visit probability (uniform measure) |
|---|---|---|---|---|
| near-regular: spread ≤ m^{1−ε} | power-sum expansion of Isaev–McKay with A = O(1/ε) terms (§79) | DP over A linear statistics | m^{O(A²)}, polynomial | ≈ 1 |
| intermediate tame: spread > m^{1−ε}, all degrees in [εm, (1 − ε)m] | piecewise expansion (a constant number of β-intervals, A = O(log m) terms each) | DP, m^{O(log² m)}, quasi-polynomial | e^{O(log³ m)} | ≤ m·exp(−c·m^{1−2ε}) (moderate deviation; to prove) |
| extreme: some degree < εm or > (1 − ε)m | exact: U(d) := Σ_S U(child_S), recursively, exposing extreme vertices first; formula U at tame descendants | brute-force enumeration of C(m − 1, ≤ εm) neighbourhoods per extreme vertex | e^{H(ε)m} per extreme vertex | ≤ m·exp(−m·(KL(ε‖λ) − o(1))) per extreme vertex (large deviation; to prove) |

- Below m₀ = C log n: Lemma BASE (exact counts).
- *Consistency.* Every zone's U is within (1 + O(m^{−p})) of N·K_m.
  - Zone switches between parent and child are harmless, since all versions are accurate where used.
    Hysteresis is needed only so that a formula is never *evaluated* outside its validity range; take
    validity margins of 2× (spread 2m^{1−ε}, degrees ≥ εm/2).
  - Superadditivity: Σ_S U(child) ≤ (1 + O(m^{−p}))·N(d)·K_{m−1} ≤ U(d) once K_m/K_{m−1} ≥ 1 + Cm^{−p}.
  - In the extreme zone it holds with equality, by definition.
- *Expected-time race in the extreme zone.* The brute-force cost e^{H(ε)m} against the visit probability
  e^{−KL(ε‖λ)m}. For fixed λ ∈ (0, 1/2], KL(ε‖λ) → ln(1/(1 − λ)) > 0 while H(ε) → 0 as ε → 0, so a small ε(λ)
  wins.
  - High side: KL(1 − ε‖λ) → ln(1/λ), with brute force over non-neighbours, cost e^{H(ε)m} again.
  - The recursion depth is the number of simultaneously extreme vertices k. The cost is e^{kH(ε)m} against
    probability e^{−k·KL·m}, with independence-like control needed (to prove).
- *Density across levels.* The residual density λ is preserved along vertex exposure, since residual
  degrees ≈ λm. For d ≥ cn, every level has Λ ≥ c(1 − c) > 0, so Theorem 1.2's condition Λ ≥ Bm^{σ−1} holds at
  every m ≥ m₀.
  - For n^σ ≤ d = o(n) it fails once m ≲ λ^{−1/(1−σ′)}: the residual problem becomes *sparse*, with degrees
    ≈ m^{small}. That needs a sparse endgame with counts accurate to m^{−p}, which is not available. So
    **the plan targets the dense band d ≥ cn first** (named in the goal as partial credit).

**Proof obligations for Theorem DENSE (d ≥ cn, any fixed c ∈ (0, 1/2]), exactly uniform in expected polynomial
time:**
- (R1) Isaev–McKay Theorem 1.2 [literature; statement checked, proof not]. Uniformity of its constants over
  C-tame sequences with fixed C, B, σ is implicit in the O(n^{−p}).
- (R2) The power-sum expansion (near-regular) and the piecewise expansion (intermediate) derived from R1, with
  uniform error O(m^{−p}). [standard, long; unwritten]
- (R3) Deviation bounds under the uniform measure, for vertex exposure of a random d-regular graph (d ≥ cn):
  (a) moderate deviations of the residual spread, P(spread ≥ s at size m) ≤ m·exp(−c₁s²/m) for
      m^{1−ε} ≤ s ≤ c₂m;
  (b) large deviations, P(some residual degree < εm) ≤ m·exp(−m(KL(ε‖λ) − o(1))), with a k-fold version.
  [to prove: likely via R1 itself, since the conditional law of a row given the prefix is a ratio of counts
  that R1 estimates, or via switchings]
- (R4) Lemma VISIT [proved above].
- (R5) Expected-time accounting: Σ_zones (visit probability × cost) = poly(n), using R3, the costs above, and
  BASE.
- (R6) Constants: R1's O(m^{−p}) constant is not explicit, so the result is an existence theorem. The
  algorithm has hard-wired constants (m₁, the K_m schedule) that exist but are not computed.

**Status.** Route 4′ now has a complete *plan* for the dense band, with every component either proved (SAR,
ENT-SA/ENT-SA′, PB, BASE, SUP, VISIT, DP-friendliness of power sums) or a named standard-but-unwritten
obligation (R2, R3, R5). Nothing is claimed.

## 81. R3: deviation bounds for vertex exposure, the single-vertex case exactly (iteration 78)

**Lemma HYP (proved).** In a uniformly random d-regular graph on [n], the neighbourhood N(j) of a fixed vertex
j is a uniformly random d-subset of [n] ∖ {j}. So for every fixed T ⊆ [n] ∖ {j}, e(j, T) has exactly the
hypergeometric law HG(n − 1, d, |T|).
- *Proof.* For A, A′ two d-subsets of [n] ∖ {j}, take a permutation π fixing j with π(A) = A′. It maps
  d-regular graphs with N(j) = A bijectively onto those with N(j) = A′. ∎
- *Check:* experiments/neighbourhood_uniform.py, exact enumeration for (n, d) = (6, 2), (7, 2), (8, 3), (7, 4).
  All C(n − 1, d) neighbourhoods are equally frequent (results/neighbourhood_uniform.txt). Harness test
  test_neighbourhood_is_uniform_subset.

**Corollary R3(a, b) (single vertex, fixed exposure order; proved).** Expose vertices in the fixed order
1, 2, …, n. At residual size m the residual set is R = {n − m + 1, …, n}, and y_j = e(j, R ∖ {j}) for j ∈ R.
Let λ := d/(n − 1).
- (a) P(max_{j∈R}|y_j − λ(m − 1)| ≥ t) ≤ 2m·exp(−2t²/(m − 1)). Hence the residual spread
  max y − min y ≥ 2t has at most this probability.
- (b) For ε < λ: P(min_{j∈R} y_j ≤ ε(m − 1)) ≤ m·exp(−(m − 1)·KL(ε‖λ)). Symmetrically
  P(max y_j ≥ (1 − ε)(m − 1)) ≤ m·exp(−(m − 1)·KL(1 − ε‖λ)).
- *Proof.* By Lemma HYP, y_j ~ HG(n − 1, d, m − 1). Hoeffding (1963, §6) shows the hypergeometric is dominated
  in convex order by the binomial with the same mean, so the Chernoff–Hoeffding bounds of Bin(m − 1, λ) apply:
  the additive bound 2e^{−2t²/(m−1)} and the relative-entropy bound e^{−(m−1)KL}. (Also Chvátal 1979, "The tail
  of the hypergeometric distribution", Discrete Math. 25.) Then take a union bound over the m vertices of R. ∎
- *In the §80 zones.*
  - (a) with t = m^{1−ε}/2 gives P(not near-regular at size m) ≤ 2m·exp(−m^{1−2ε}/2·(1 + o(1))).
  - (b) gives P(an extreme vertex at size m) ≤ 2m·e^{−(m−1)·min(KL(ε‖λ), KL(1−ε‖λ))}.
  - Note min(KL(ε‖λ), KL(1 − ε‖λ)) → min(ln(1/(1 − λ)), ln(1/λ)) = ln(1/(1 − λ)) for λ ≤ 1/2.
  - The brute-force cost e^{H(ε)m} is beaten once H(ε) < KL(ε‖λ). Example: λ = 1/2 and ε = 0.05 give
    H = 0.199 against KL(0.05‖0.5) = 0.495.

**Remaining parts of R3.**
1. *k-fold version.* Bound P(k given residual vertices are all extreme). Plan: condition sequentially on
   their full rows. The conditional law of a row is N(child_A)/N(d′) at a near-regular d′. Removing k ≤ m^{1/2}
   extreme rows perturbs the other degrees by ≤ k, so d′ stays near-regular. By R1/R2 the law is within
   (1 + O(m^{−p})) of a product measure with odds λ/(1 − λ)·(1 + O(spread/m)), so the Chernoff bound applies
   with λ′ = λ + o(1). This gives ≤ (2m·e^{−(m−1)(KL − o(1))})^k. *Depends on R2; unwritten.*
2. *Adaptive order.* Inside the extreme zone the algorithm exposes extreme vertices first, so later residual
   sets are R′ = (fixed suffix) ∖ X, with X the set of previously exposed extreme vertices. Since
   e(j, R′) ≥ e(j, suffix) − |X|, the bounds hold with ε replaced by ε + |X|/m. And |X| = O(1) in expectation
   by (b). *Routine; unwritten in detail.*

**Ledger for Theorem DENSE.**
- R3 single-vertex: proved.
- R3 k-fold and adaptive: planned.
- R1: literature.
- R2: unwritten (long).
- R4: proved.
- R5: accounting, now mostly a summation of R3 against the §80 costs.
- R6: existence form.

## 82. Lemma SAR-BF: a linear Bernoulli factory removes the product-form requirement (P3), so R2 is not needed (iteration 79)

**Idea.** SAR needs, at node d, an event of probability ρ := Σ_S U(child_S)/U(d) and, on that event, a child
drawn ∝ U(child_S). Neither requires product form if we have:
- a proposal q on d₁-subsets that is exactly samplable, with q(S) > 0 whenever U(child_S) > 0;
- the weights w(S) := U(child_S)/(q(S)U(d)) computable to arbitrary precision;
- a constant B̃(d) with w(S) ≤ B̃(d) for all S.

**Lemma SAR-BF (proved, given the factory theorem).** Assume ρ ≤ 1 − δ.
- A coin with heads-probability ρ/B̃ is available: draw S ~ q and V ~ Unif(0, 1), and report heads iff
  V < w(S)/B̃. Comparing V with a computable real costs O(1) expected precision refinements.
- A *linear Bernoulli factory* turns such coins into one coin of probability B̃·(ρ/B̃) = ρ exactly, using
  O(B̃/δ) input coins in expectation (Huber, *Nearly optimal Bernoulli factories for linear functions*, CPC 25
  (2016); arXiv:1308.1562, https://arxiv.org/abs/1308.1562; optimal up to a constant).
- On heads, draw the child by rejection: propose S ~ q and accept with probability w(S)/B̃, using
  O(B̃/ρ) proposals in expectation. Then P(move to child S) = ρ·U(child_S)/ΣU = U(child_S)/U(d), exactly the SAR
  step. Exactness of the whole sampler follows from Lemma SAR. ∎
- *Choosing δ.* Set U(d) := F(d)K_m with K_m/K_{m−1} ≥ (1 + Cm^{−p})(1 + m^{−2}). Then ρ ≤ 1/(1 + m^{−2}), i.e.
  δ ≈ m^{−2}, and Π_m(1 + m^{−2}) < ∞, so acceptance changes only by a constant. The cost per step is
  O(B̃m²), which is polynomial if B̃ is.
- *Proposal.* q := (1 − η)·(the β*(d)-model law of vertex 1's row conditioned on size d₁) + η·uniform on
  d₁-subsets. The mixture guarantees full support; the pure β-model law can vanish numerically at boundary
  degrees, which the first test run hit. Both parts are exactly samplable: the conditional Bernoulli law by a DP
  over |S|.
- *Check:* experiments/sar_bf.py runs the full step logic with an *oracle* factory (ρ computed by
  enumeration; the factory's correctness is Huber's theorem). For d = (2)^6, (3)^6 and (2)^7, the exact output
  probability of every realization is 1/U(root) (results/sar_bf.txt). Harness test test_sar_bf_step_exact.

**What it replaces.** With SAR-BF, U may be the Isaev–McKay expression F_p *itself*, evaluated numerically
(β*(child) by Newton's method, then |A| and the cumulants). This holds in every tame zone, so:
- R2 (explicit power-sum and piecewise expansions) is **no longer needed**;
- the near-regular and intermediate tame zones of §80 *merge*;
- the quasi-polynomial DP of the intermediate zone disappears.

**New, much smaller obligation R2′: a rigorous bound B̃ on w over all children of a tame node.**
- *Reduction (proved).* With β = β*(d), ENT-SA′ and Lemma SUP give
  w(S) ≤ (K_{m−1}/K_m)·(1 + O(m^{−p}))·P_{β|}(X = child_S)·P_β(|row| = d₁)/G(d) ≤ (1 + o(1))·G(child_S)/G(d)
  for the β-model part of q. The η-mixture only lowers w by at most the factor 1/(1 − η).
- *Bound needed:* G(child)/G(d) ≤ C√m for every child of a C-tame node.
  - From Theorem 1.2's form G = 2(2πΛm)^{−m/2}|A|^{−1/2}e^{Σκ_r/r!}(1 + O(m^{−p})), the ratio splits as:
    - (2πΛ(m − 1))^{1/2}: exact;
    - (Λ/Λ′)^{(m−1)/2}: Λ′ depends only on |S| = d₁, so this is exact and e^{O(1)};
    - |A|^{1/2}/|A′|^{1/2}: an eigenvalue sandwich for C-tame β gives e^{O(1)};
    - the cumulant terms: bounded for C-tame β.
  - For exactness, B̃ must be a *rigorous* bound, so these e^{O(1)} constants need explicit values. They come
    from the explicit definitions of A and κ_r in Theorem 1.2, which must be read from the paper; the arXiv
    HTML read so far contained the statement but not every definition in detail.
  - *Fallback that needs no explicit constants:* compute B̃(d) numerically per node as a certified upper bound
    of the explicit expression over the polytope of possible child degree vectors, by interval arithmetic on
    the smooth formula. This is polynomial-time for a smooth function of the d₁-subset through β*(child).
    Not designed in detail.

**Ledger for Theorem DENSE (d ≥ cn).**
- *Proved:* SAR, ENT-SA/ENT-SA′, PB, BASE, SUP, VISIT, HYP, R3(a, b) single-vertex, and SAR-BF (given
  Huber's factory).
- *From the literature:* Isaev–McKay Theorem 1.2 (R1) and Huber's linear factory.
- *Open:*
  - R2′ (rigorous B̃);
  - the extreme zone details (R3 k-fold and adaptive order);
  - R5 (accounting);
  - R6 (existence form, since Theorem 1.2's error constant is not explicit).

## 83. R2′: definitions from Isaev–McKay Theorem 1.2, the determinant ratio (Lemma DETR), and what remains (iteration 80)

**Definitions** (arXiv:2508.18731 §1.1, read by agent from the HTML; the agent's transcription is in its
report). With f_λ(z) := ln(1 + λ(e^{iz} − 1)) = Σ_ℓ c_ℓ(λ)z^ℓ:
- c₂(λ) = −½λ(1 − λ), c₃ = −(i/6)(1 − 2λ)λ(1 − λ), c₄ = (1/24)(1 − 6λ(1 − λ))λ(1 − λ), and so on.
- A is defined by Σ_{jk∈G} c₂(λ_jk)(θ_j + θ_k)² = −½Λn·θᵀAθ. So **A = Q_w/(Λn)**, where Q_w is the weighted
  signless Laplacian with weights w_jk = λ_jk(1 − λ_jk).
- Y has density ∝ exp(−½Λn·yᵀAy), i.e. Cov(Y) = Q_w^{−1}.
- R_{ℓ₀}(θ) = iΣ_jδ_jθ_j + Σ_{ℓ=3}^{ℓ₀}Σ_{jk}c_ℓ(λ_jk)(θ_j + θ_k)^ℓ. With the exact β*, δ = 0, so only the ℓ ≥ 3
  terms remain.
- κ_r is the r-th cumulant of the scalar random variable R_{ℓ₀}(Y).
- Constants: n₀ and the O(·) constants depend only on (p, B, C, σ, τ_Q, ε). That is the uniformity R6 needs.

**Simplification (proved).** Since (Λn)^{n/2}|A|^{1/2} = |Q_w|^{1/2},
  G_f(x) := F(x)/M*(x) = 2(2π)^{−|x|/2}|Q_w(x)|^{−1/2}·exp(Σ_{r≤r₀}κ_r(x)/r!).
So for the SAR-BF weight (§82), w(S) ≤ (1 − η)^{−1}·G_f(c)/G_f(d), and
  G_f(c)/G_f(d) = √(2π)·(|Q_w(d)|/|Q_w(c)|)^{1/2}·exp(Σκ_r(c)/r! − Σκ_r(d)/r!).

**Lemma DETR (proved).** For every child c = d − 1_S of a node d of size m,
  |Q_w(d)|/|Q_w(c)| ≤ V₁·exp(V₁/((m − 3)w_min(d)))·exp(2η₀(m − 1)),
with V₁ = Σ_k w_{1k}(d), w_min(d) = min_{j≠k} w_jk(d), and η₀ = ‖β*(c) − β*(d)|_{[2..m]}‖_∞.
- *Proof.*
  1. Fischer's inequality for the positive-definite Q_w(d): |Q_w(d)| ≤ q₁₁·|Q_w(d)_{[2..m]}|, with q₁₁ = V₁.
  2. Q_w(d)_{[2..m]} = Q′ + D₁, where Q′ is the weighted signless Laplacian of K_{m−1} with the parent's weights
     and D₁ = diag(w_{1j}). Then |Q′ + D₁| = |Q′|·|I + Q′^{−1}D₁| ≤ |Q′|·exp(tr(Q′^{−1}D₁)) ≤ |Q′|·exp(V₁/λ_min(Q′)).
  3. Q′ ⪰ w_min·Q_{K_{m−1}}, whose eigenvalues are 2(m − 2) and m − 3, so λ_min(Q′) ≥ (m − 3)w_min.
  4. Weights: dw/dx = w(1 − 2λ), so |d log w/dx| ≤ 1 with x = β_j + β_k. Hence w_jk(d) ≤ e^{2η₀}w_jk(c). Since a
     signless Laplacian is a positive combination of the PSD matrices (e_j + e_k)(e_j + e_k)ᵀ, Q′ ⪯ e^{2η₀}Q_w(c),
     and so |Q′| ≤ e^{2η₀(m−1)}|Q_w(c)|. ∎
- *Check:* experiments/det_ratio_check.py checks all children of 9 near-regular nodes (m = 8, 10, 12); the
  bound always holds (results/det_ratio_check.txt). Harness test test_det_ratio_lemma.
- *Consequence for C-tame d.* V₁ ≤ (m − 1)/4, and V₁/((m − 3)w_min) ≤ (w_max/w_min)(1 + 3/m) ≤ e^{2C}(1 + 3/m),
  since x = β_j + β_k ranges in an interval of width 2C. So
  G_f(c)/G_f(d) ≤ √(2π)·(m/4)^{1/2}·e^{e^{2C}(1+3/m)/2}·e^{η₀(m−1)}·e^{|Σκ(c)| + |Σκ(d)|}.

**Remaining for R2′** (each with what is known):
1. *Lemma LIP:* η₀ ≤ K_C/m for every child of a C-tame node of size m ≥ m₁, with an explicit K_C.
   - *Evidence:* over *all* children, max m·η₀ is 6.3 at m = 10 and 5.4 at m = 12 (results/det_ratio_check.txt).
   - At m = 8 some children lie on the boundary of the Erdős–Gallai polytope (β* → ±∞; m·η₀ up to 265), which
     is a small-m effect handled by BASE.
   - *Proof plan:* from L·η = −(s − p₁) + quadratic terms, ‖L^{−1}‖_∞ = O(1/(Λm)) (Isaev–McKay Lemma 3.2(b)
     gives ‖Ã^{−1}‖_∞ = O(1), but not explicitly). An explicit version comes from a max-principle argument on
     the β-model equations, with slope bounds e^{−2C}/4 ≤ λ′ ≤ 1/4.
2. *Explicit cumulant bound:* |Σ_{r≤r₀}κ_r(x)/r!| ≤ K′_C for C-tame x. This is elementary but long:
   R_{ℓ₀}(Y) is a polynomial of degree ≤ ℓ₀ in a Gaussian vector with Cov = Q_w^{−1}. Gaussian hypercontractivity
   ‖P‖_q ≤ (q − 1)^{deg/2}‖P‖₂ bounds the moments, and cumulants are bounded by moments. Explicit, but not
   written.
- With 1 and 2, B̃(d) := (1 − η)^{−1}√(2π)(m/4)^{1/2}e^{e^{2C}(1+3/m)/2 + K_C + 2K′_C} is a rigorous, explicit O(√m)
  bound, and SAR-BF costs O(m^{2.5}) coins per step.

**Ledger for Theorem DENSE.**
- Proved: SAR, ENT-SA/ENT-SA′, PB, BASE, SUP, VISIT, HYP, R3(a, b), SAR-BF, DETR.
- Open:
  - LIP (explicit) and the explicit cumulant bound (R2′);
  - R3 k-fold and adaptive order;
  - R5;
  - R6 (an existence theorem, now with the dependence of the constants pinned down as (p, B, C, σ, τ_Q, ε)).

## 84. Lemma LIP (proved, explicit): β* moves by O(1/m) between parent and child (iteration 81)

**Setting.**
- The parent d on [m] has β = β*(d), so Σ_{k≠j}λ(β_j + β_k) = d_j for all j.
- The child is c_j = d_j − s_j on [2..m], with s = 1_S and |S| = d₁.
- Put p_j := λ(β₁ + β_j) and r_j := p_j − s_j ∈ [−1, 1].
- If β′ = β*(c) exists, then η := β′ − β|_{[2..m]} satisfies
  (E) Σ_{k≥2, k≠j} g_jk(η_j + η_k) = r_j for all j ≥ 2, where g_jk(t) := λ(β_j + β_k + t) − λ(β_j + β_k).

**Lemma LIP.** Fix T > 0. Let w̲(T) := min λ′ = min λ(1 − λ) over x ∈ [min_{j≠k}(β_j + β_k) − 2T,
max_{j≠k}(β_j + β_k) + 2T], and put
  B(T) := (1/(2w̲(T)) + 1/(4w̲(T)²))/(m − 2).
(i) Any solution η of (E) with ‖η‖_∞ ≤ T satisfies ‖η‖_∞ ≤ B(T).
(ii) If B(T) < T, then (E) has a solution (the child is in the interior of the Erdős–Gallai polytope, so
β*(c) exists), and it satisfies ‖η‖_∞ ≤ B(T).

*Proof of (i).*
1. Write M := max_j η_j, μ := min_j η_j, σ := mean_j η_j, w̲ := w̲(T). On the relevant range, g is increasing with
   slopes in [w̲, ¼], so g(t) ≥ w̲t and g(t) ≤ t/4 for t ≥ 0, and the reverse for t ≤ 0.
2. *Bound on M + μ.* Take the row j* with η_{j*} = M. Since η_k ≥ μ and g is increasing,
   1 ≥ r_{j*} ≥ Σ_k g_{j*k}(M + μ). If M + μ ≥ 0, this gives (m − 2)w̲(M + μ) ≤ 1. The row with η = μ gives the
   symmetric bound when M + μ < 0. So |M + μ| ≤ τ₁ := 1/((m − 2)w̲).
3. *Bound on M + σ.* In row j*, the terms with M + η_k ≥ 0 are ≥ w̲(M + η_k). The terms with M + η_k < 0 have
   M + η_k ≥ M + μ ≥ −τ₁, so they are ≥ ¼(M + η_k) ≥ w̲(M + η_k) − (¼ − w̲)τ₁. Summing,
   1 ≥ w̲(m − 2)(M + σ) − (m − 2)(¼ − w̲)τ₁. Hence M + σ ≤ [1 + (¼ − w̲)/w̲]/(w̲(m − 2)) = 1/(4w̲²(m − 2)).
4. *Bound on μ + σ.* Symmetrically, μ + σ ≥ −1/(4w̲²(m − 2)).
5. *Conclusion.* M − μ = (M + σ) − (μ + σ) ≤ 1/(2w̲²(m − 2)). So
   max(|M|, |μ|) ≤ ½(|M + μ| + (M − μ)) ≤ ½τ₁ + 1/(4w̲²(m − 2)) = B(T). ∎

*Proof of (ii) (continuation).*
1. Interpolate the right-hand side: r(θ) := θr, θ ∈ [0, 1]. At θ = 0, η = 0 solves (E).
2. Let Θ := {θ : (E) with r(θ) has a solution with ‖η‖_∞ ≤ T}. Applying (i) to r(θ), where |r(θ)_j| ≤ 1 still
   holds, every such solution has ‖η‖_∞ ≤ B(T) < T.
3. Θ is *open*. The Jacobian of (E) is the weighted signless Laplacian of K_{m−1} with positive weights
   λ′(β_j + β_k + η_j + η_k). It is positive definite, since λ_min ≥ (m − 3)·min weight > 0 (§83). So the
   implicit function theorem continues solutions, and the continued solutions stay within ‖η‖ < T by (i).
4. Θ is *closed*, by compactness of {‖η‖ ≤ B(T)} and continuity of (E).
5. So Θ = [0, 1]. ∎

*Explicit regime.* For a C-tame parent at density λ ∈ [c, 1 − c], all β_j + β_k lie in
[logit(λ_min) − C, logit(λ_max) + C], an interval fixed by (c, C). So w̲(T) ≥ w₀(c, C, T) > 0, and B(T) < T holds
for all m ≥ m₁(c, C), explicitly. For example, at λ = ½ and C = 1 with T = ½, the range is |x| ≤ C + 2T = 2, so w̲ ≥ λ′(2) ≈ 0.105 and
B ≤ (4.77 + 22.7)/(m − 2) < ½ for m ≥ 57. (An earlier draft of this line used T = 1 with λ′(2); the correct
range for T = 1 is |x| ≤ 3, giving λ′(3) ≈ 0.045 and m ≥ 136.)
- *Check:* experiments/lip_check.py runs over all 5394 children of 12 nodes (m = 10, 12, 14; λ ≈ 0.5, 0.3), with
  w̲ evaluated on the actually traversed range.
  - 123 children lie on the Erdős–Gallai boundary (β* diverges). This is the small-m effect excluded by (ii)'s
    condition B(T) < T, which fails at these m.
  - Over the rest, the max of η₀/B is 0.288 (results/lip_check.txt).

**Consequences.**
- R2′(1) is done: η₀ ≤ B = O_{c,C}(1/m), explicitly, and every child of a C-tame node with m ≥ m₁ exists
  (no EG-boundary children).
- In Lemma DETR, e^{2η₀(m−1)} ≤ e^{2B(m−1)} = e^{O_{c,C}(1)}, explicit.
- The tameness of children: spread(β*(c)) ≤ spread(β*(d)) + 2B. So the "C-tame" hysteresis of §80 is
  quantitative.
- **Remaining for R2′:** only the explicit cumulant bound |Σ_{r≤r₀}κ_r/r!| ≤ K′_C.

## 85. Towards the explicit cumulant bound: Lemma QINV (explicit inverse entries) and the plan for Lemma CUM (iteration 83)

**Lemma QINV (proved).** Let Q = D + W be the weighted signless Laplacian of K_m, with symmetric off-diagonal
weights w_jk ∈ [w_min, w_max] and D_j = Σ_k w_jk. Put α := w_min/w_max and α′ := (m − 2)α/(m − 1). Then for
j ≠ k:
  |(Q^{−1})_jk| ≤ [1/(2α(m − 1)) + 2/(αα′(m − 1))]/((m − 1)w_min) = O_α(m^{−2}),
  0 < (Q^{−1})_jj ≤ [1 + 1/(2α(m − 1)) + 2/(αα′(m − 1))]/((m − 1)w_min).
- *Proof.*
  1. Q = D(I + P), with P := D^{−1}W row-stochastic and reversible, with stationary π_k = D_k/ΣD ≤ 1/(α(m − 1)).
     We have P1 = 1, PΠ = ΠP = Π for Π := 1πᵀ, and P_max ≤ w_max/((m − 1)w_min) = 1/(α(m − 1)).
  2. *Dobrushin coefficient.* For j ≠ j′, Σ_{k∉{j,j′}}min(P(j, k), P(j′, k)) ≥ (m − 2)w_min/((m − 1)w_max) = α′. So
     the coefficient is δ(P) ≤ 1 − α′ and Σ_l|P^t(j, l) − π_l| ≤ 2(1 − α′)^t. For t ≥ 1,
     |P^t(j, k) − π_k| = |Σ_l(P^{t−1}(j, l) − π_l)P(l, k)| ≤ 2P_max(1 − α′)^{t−1}.
  3. *A convergent expansion.* (I + P)^{−1} = Π/2 + Σ_{t≥0}(−1)^t(P^t − Π). Indeed (I + P)Π/2 = Π, and
     (I + P)Σ_t(−1)^t(P^t − Π) telescopes to I − Π. The series converges by step 2.
  4. *Entries.* For j ≠ k, [(I + P)^{−1}]_jk = −π_k/2 + Σ_{t≥1}(−1)^t(P^t − Π)_jk, so its absolute value is
     ≤ π_k/2 + 2P_max/α′. On the diagonal there is an extra 1.
  5. Finally Q^{−1} = (I + P)^{−1}D^{−1} and D ≥ (m − 1)w_min. ∎
- *Check:* experiments/qinv_check.py, 60 random tame instances with m ∈ {10, 30, 100, 300} and spreads up to
  C = 3. The max ratio to the bound is 0.163 (off-diagonal) and 0.918 (diagonal); results/qinv_check.txt.

**Plan for Lemma CUM** (an explicit |Σ_{r≤r₀}κ_r(R_{ℓ₀}(Y))/r!| ≤ K′(α, w_min, ℓ₀, r₀) for m ≥ m₁). All
ingredients are now explicit.
- (a) *Variances.* For Z_jk := Y_j + Y_k with Y ~ N(0, Q^{−1}), QINV gives
  Var Z_jk ≤ 2(Q^{−1})_max,diag + 2|(Q^{−1})_off| = O(1/m), and Cov(Z_jk, Z_uv) = O(1/m) if the pairs share a vertex
  and O(1/m²) if they are disjoint, all with explicit constants.
- (b) *Coefficients.* Cauchy's estimate on |z| = ½: |c_ℓ(λ)| ≤ 2^ℓ·λ(e^{1/2} − 1)/(1 − λ(e^{1/2} − 1)) ≤ 1.86·λ·2^ℓ.
- (c) *Second moments of the R_ℓ.*
  - E R_ℓ = Σ c_ℓE Z^ℓ is 0 for odd ℓ and ≤ m²·|c_ℓ|(ℓ − 1)!!·O(m^{−ℓ/2}) for even ℓ, which is O(1) for ℓ = 4
    and o(1) for ℓ ≥ 6.
  - Var R_ℓ splits into overlapping pairs of pairs (≤ m³ terms of size O(m^{−ℓ})·ℓ!-type Wick constants) and
    disjoint pairs (≤ m⁴ terms, each O(m^{−2}·m^{−(ℓ−1)}) after the mean terms cancel). Both are O(1) for ℓ = 3
    and smaller for larger ℓ. Everything is explicit through (a) and (b).
- (d) *Moments to cumulants.* Gaussian hypercontractivity gives ‖R_ℓ‖_q ≤ (q − 1)^{ℓ/2}‖R_ℓ‖₂, which bounds
  E|R|^k for k ≤ r₀. Then use the moment–cumulant formula |κ_r| ≤ Σ_{partitions}Π E|R|^{|block|} ≤ B_r·max_k(…),
  with B_r the Bell numbers.
- The sum over r ≤ r₀ is a fixed finite expression, so K′ is explicit. It is long but contains no new idea;
  writing it out in full is the remaining part of R2′.

**Ledger for Theorem DENSE.**
- Proved: SAR, ENT-SA/ENT-SA′, PB, BASE, SUP, VISIT, HYP, R3(a, b), SAR-BF, DETR, LIP, QINV.
- Planned with all ingredients: CUM (R2′).
- Open: R3 k-fold and adaptive order; R5; R6 (an existence theorem).

## 86. Lemma CUM (proved, explicit): the cumulant factor is bounded uniformly. R2′ complete (iteration 84)

**Setting.**
- Y ~ N(0, Σ) with Σ = Q_w^{−1} (§83) and Z_e := Y_j + Y_k for e = {j, k}.
- R = Σ_{ℓ=3}^{ℓ₀}R_ℓ with R_ℓ := Σ_e c_ℓ(λ_e)Z_e^ℓ (here δ = 0).
- From QINV: (Σ)_jj ≤ A₁/m and |(Σ)_jk| ≤ A₂/m², where A₁, A₂ depend only on (α, w_min) and are explicit for
  m ≥ 3.

**Lemma CUM.** Let s² := max_e Var Z_e ≤ 2A₁/m + 2A₂/m², Σ_ρ := Σ_{e,f}|Cov(Z_e, Z_f)|, and γ := 1.847. Then:
1. *Coefficients:* |c_ℓ(λ)| ≤ γλ2^ℓ ≤ γ2^ℓ. Moreover c_ℓ = i^ℓ·(real), so R_ℓ = i^ℓ·(a real polynomial of
   degree ℓ in Y).
2. *Pair covariances:* Σ_ρ ≤ (m²/2)s² + m²(A₁ + 3A₂/m) + m²A₂ =: m²·A₃, explicit.
3. *Mean:* |E R_ℓ| ≤ (m²/2)γ2^ℓ(ℓ − 1)!!s^ℓ for even ℓ, and E R_ℓ = 0 for odd ℓ.
4. *Variance:* Var R_ℓ ≤ γ²4^ℓℓ²(2ℓ − 3)!!·s^{2ℓ−2}·Σ_ρ.
5. *Moments:* for k ≥ 2, ‖R‖_k ≤ Γ_k := Σ_ℓ(k − 1)^{ℓ/2}(|E R_ℓ| + (Var R_ℓ)^{1/2}).
6. *Cumulants:* |κ_r(R)| ≤ Fub(r)·Γ_r^r, where Fub(r) is the Fubini number (ordered set partitions)
   ≤ r!/(2(ln 2)^{r+1}). Hence
   |Σ_{r≤r₀}κ_r/r!| ≤ K′ := Σ_{r≤r₀}Γ_r^r/(2(ln 2)^{r+1}).
- By 2–4, with s² = O(1/m): |E R₄| = O(1), Var R₃ = O(s⁴·m²) = O(1), and every ℓ ≥ 5 term is o(1). So Γ_k is
  bounded uniformly in m ≥ m₁, and **K′ = K′(α, w_min, ℓ₀, r₀) is explicit and independent of m.**

*Proof.*
1. *Coefficients.* On |z| = ½, |e^{iz} − 1| ≤ e^{1/2} − 1 < 0.6488, so u := λ(e^{iz} − 1) has |u| ≤ 0.6488λ, and
   |ln(1 + u)| ≤ |u|/(1 − |u|) ≤ 1.847λ. Cauchy's estimate gives |c_ℓ| ≤ 1.847λ·2^ℓ. Also
   f_λ(z) = h(iz) with h(t) := ln(1 + λ(e^t − 1)) real-analytic with real Taylor coefficients, so c_ℓ = i^ℓh_ℓ.
2. *Pair covariances.* Cov(Z_e, Z_f) is a sum of four entries of Σ. There are ≤ m²/2 diagonal pairs (e = f);
   ≤ m³ ordered pairs sharing exactly one vertex, each ≤ A₁/m + 3A₂/m²; and ≤ m⁴/4 disjoint pairs, each
   ≤ 4A₂/m².
3. *Mean.* E Z^ℓ = (ℓ − 1)!!(Var Z)^{ℓ/2} for even ℓ, and there are ≤ m²/2 edges.
4. *Variance.* Take jointly Gaussian X, Y with variances ≤ s² and covariance ρ. Interpolate the covariance from
   0 to ρ with the variances fixed; the matrix stays PSD. Gaussian integration by parts gives
   (d/dρ′)E[X^ℓY^ℓ] = ℓ²E[X^{ℓ−1}Y^{ℓ−1}], and Cauchy–Schwarz bounds this by ℓ²(2ℓ − 3)!!s^{2ℓ−2}. At ρ′ = 0,
   Cov(X^ℓ, Y^ℓ) = 0. So |Cov(Z_e^ℓ, Z_f^ℓ)| ≤ |ρ_ef|ℓ²(2ℓ − 3)!!s^{2ℓ−2}. Sum against |c_e c_f| ≤ γ²4^ℓ.
5. *Moments.* By 1, |R_ℓ| = |P_ℓ(Y)| with P_ℓ a real polynomial of degree ℓ. Gaussian hypercontractivity
   (Nelson; Janson, *Gaussian Hilbert Spaces*, Thm 5.10) gives ‖P_ℓ‖_k ≤ (k − 1)^{ℓ/2}‖P_ℓ‖₂, and
   ‖P_ℓ‖₂ ≤ |E P_ℓ| + (Var P_ℓ)^{1/2}. Then apply Minkowski over ℓ.
6. *Cumulants.* κ_r = Σ_{π∈Π(r)}(|π| − 1)!(−1)^{|π|−1}Π_{B∈π}E R^{|B|}, and |E R^j| ≤ Γ_j^j ≤ Γ_r^j (Γ_k is
   nondecreasing in k). Also Σ_π(|π| − 1)! = Σ_k S(r, k)(k − 1)! ≤ Σ_k S(r, k)k! = Fub(r). ∎
- *Check:* experiments/cum_check.py (Monte Carlo, m = 30, 60):
  - Var R₃ = 0.31, 0.25, against bounds ≈ 4·10⁶; |E R₄| = 0.40, 0.41, against bounds ≈ 5·10³.
  - m·s² ≈ 10.5–10.8 and Σ_ρ/m² ≈ 6.2–6.4 are stable in m, as the lemma predicts.
  - The bounds are valid but very crude (results/cum_check.txt).

**R2′ is complete.** With LIP, DETR and CUM, the SAR-BF weight bound
  B̃(d) := (1 − η)^{−1}·√(2π)·(m/4)^{1/2}·exp(½e^{2C}(1 + 3/m) + B(T)(m − 1) + 2K′)
is a rigorous, explicit O(√m) bound for every child of a C-tame node with m ≥ m₁. The constant e^{2K′} is
astronomically large (K′ involves Γ^{r₀} with Γ ~ 10³), but it is independent of n. So SAR-BF costs
O(B̃m²) = O_{C,c,p}(m^{2.5}) per step, which is formally polynomial. Practicality would need sharper cumulant
bounds; that does not matter for the theorem.

**Ledger for Theorem DENSE (d ≥ cn).**
- Proved: SAR, ENT-SA/ENT-SA′, PB, BASE, SUP, VISIT, HYP, R3(a, b), SAR-BF, DETR, LIP, QINV, CUM (R2′).
- From the literature: Isaev–McKay Theorem 1.2 (R1) and Huber's linear Bernoulli factory.
- Open:
  - R3 k-fold and adaptive order (the extreme zone);
  - R5 (running-time accounting);
  - R6 (the existence form: Theorem 1.2's error constant c_p is not explicit, so the K_m schedule and m₁ exist
    but are not computed).

## 87. The extreme zone, refined: degree bounds do not imply tameness; a three-way split Z1/Z2/Z3 (iteration 85)

**Failed assumption (recorded).** §80 defined the extreme zone by degrees (some degree < εm or > (1 − ε)m)
and implicitly assumed that "all degrees in [εm, (1 − ε)m]" implies tameness. **False.**
- *Counterexample* (experiments/boundary_example.py, results/boundary_example.txt): take m/2 vertices of degree
  3m/4 − 1 and m/2 of degree m/4.
- The Erdős–Gallai inequality for the top half is tight: the high half must be a clique and the low half
  independent, with an arbitrary biregular bipartite graph between them. So d lies on a *face* of the
  degree-sequence polytope and the β-model MLE does not exist; the fitted spread runs to the optimiser's bound.
- Yet N(d) is large: 297200 at m = 12 and 116963796250 at m = 16. All degrees lie in [m/4, 3m/4).

**Refined zones.** Fix constants 0 < ε, η₀, δ small, depending on λ.
- *Z1 (extreme degree):* some residual degree < εm or > (1 − ε)m.
  - Expose that vertex first, enumerating its C(m − 1, ≤ εm) neighbourhoods (cost e^{H(ε)m}).
  - Set U(d) := Σ_S U(child_S) exactly.
- *Z2 (many outliers):* at least δm vertices with |d_j − d̄| > η₀m.
  - Set U(d) := N(d) by exact multiset counting (Lemma BASE, cost 8^m·poly).
- *Z3 (otherwise):* at most δm outliers, and all degrees in [εm, (1 − ε)m].
  - *Claim TAME:* β*(d) exists with spread ≤ C(ε, η₀, δ), for δ ≤ δ₀(ε, η₀, λ). The formula applies.

**Lemma TAME (to prove).**
- *Plan:* continuation from the regular sequence, as in LIP(ii).
  - The bulk (≥ (1 − δ)m vertices, deviations ≤ η₀m) gives near-constant bulk β, by LIP-type max-principle
    bounds with right-hand sides ≤ η₀m: ‖Δβ_bulk‖ ≤ η₀·(1/(2w̲) + 1/(4w̲²))·m/(m − 2).
  - Each outlier j satisfies d_j ≈ Σ_{bulk}λ(β_j + β̄), so β_j ≈ logit(d_j/((1 − δ)m)) − β̄. That is bounded
    because d_j ∈ [εm, (1 − ε)m].
  - The outlier–outlier interactions contribute ≤ δm to each row, a perturbation that is small when δ ≪ ε.
- The two-group counterexample has δ = ½, outside Z3, consistent with this.

**Visit probabilities** (uniform measure, via HYP and VISIT):
- Z1 at size m: ≤ 2m·e^{−(m−1)min(KL(ε‖λ), KL(1−ε‖λ))} per vertex; the brute-force cost per extreme vertex is
  e^{H(ε)m}. A small ε(λ) wins (§81).
- Z2 at size m: ≥ δm vertices each deviating by > η₀m. For independent deviations this would be
  ≤ C(m, δm)e^{−2η₀²m·δm} = e^{−Θ(m²)}, which beats 8^m. The rows are *dependent*, so a joint bound is needed.
  - *Plan:* by HYP, the residual degrees y_j of the last m vertices satisfy Σ_{j∈J}y_j = 2e(J) + e(J, R∖J).
    Large total deviation of a set J of size δm is a deviation of e(J) and e(J, R ∖ J), which are edge counts
    of a uniform random regular graph between fixed sets.
  - Their tails can be bounded by switchings, or by the β-model and R1 at near-regular prefixes, with rate
    Θ(δη₀²m²).
  - To write: Lemma JOINT.
- Z1 with k extreme vertices: needs the k-fold version (§81 plan), cost e^{kH(ε)m} against e^{−k·KL·m}.

**Ledger for Theorem DENSE.**
- Proved: R2′ and the items before it (see §86).
- Open:
  - TAME (continuation; LIP-type);
  - JOINT (Z2 tail, e^{−Θ(m²)});
  - the k-fold Z1 bound;
  - the adaptive-order bookkeeping;
  - R5;
  - R6 (existence form).

## 88. Lemma TAME (proved): Z3 nodes are tame (iteration 86)

**Lemma TAME.** Let d be a degree sequence on [m] and suppose:
- B ⊆ [m] with |B| ≥ (1 − δ)m and |d_j − d̄_B| ≤ η₀m for j ∈ B, where d̄_B := mean_{j∈B}d_j;
- O := [m] ∖ B, so |O| ≤ δm;
- all d_j ∈ [εm, (1 − ε)m], with 0 < δ < ε/2.

Define the explicit point β̂:
- β̂_j := b for j ∈ B, where λ(2b) = d̄_B/(m − 1);
- β̂_j := logit(d_j/|B|) − b for j ∈ O, which is well defined because d_j/|B| ∈ [ε, (1 − ε)/(1 − δ)] ⊂ (0, 1).

Let T := 1, let w̲ := min λ′ on [−X − 2, X + 2] with X := max_{j,k}|β̂_j + β̂_k|, and let
K := (1/(2w̲) + 1/(4w̲²))·m/(m − 2). **If (η₀ + 2δ)K < 1, then β*(d) exists and ‖β* − β̂‖_∞ ≤ (η₀ + 2δ)K < 1.**
In particular spread(β*) ≤ spread(β̂) + 2 ≤ 2logit(1 − ε/2) + 2·|logit(1 − ε)| + 2 =: C(ε).

*Proof.*
1. *Residual of β̂.* Write F_j(β) := Σ_{k≠j}λ(β_j + β_k).
   - For j ∈ B: F_j(β̂) = (|B| − 1)·d̄_B/(m − 1) + Σ_{k∈O}λ(b + β̂_k). So |F_j(β̂) − d_j| ≤ |d̄_B − d_j| + d̄_B·|O|/(m − 1) + |O|
     ≤ (η₀ + 2δ)m.
   - For j ∈ O: F_j(β̂) = |B|·d_j/|B| + Σ_{k∈O∖j}λ(β̂_j + β̂_k). So |F_j(β̂) − d_j| ≤ δm.
   - Hence r̂ := F(β̂) − d has ‖r̂‖_∞ ≤ ρm with ρ := η₀ + 2δ.
2. *A priori bound (LIP, scaled).* Consider the homotopy F(β) = d + (1 − θ)r̂, θ ∈ [0, 1], starting at β = β̂.
   Let η := β − β̂ for a solution with ‖η‖_∞ ≤ T. It satisfies Σ_{k≠j}[λ(β̂_j + β̂_k + η_j + η_k) − λ(β̂_j + β̂_k)] = −θr̂_j,
   with |θr̂_j| ≤ ρm.
   - The max-principle argument of LIP(i) (§84) goes through verbatim with "1" replaced by ρm and m − 2 by m − 1,
     with the slopes taken on [−X − 2T, X + 2T].
   - It gives ‖η‖_∞ ≤ ρm·(1/(2w̲) + 1/(4w̲²))/(m − 1) ≤ ρK.
3. *Continuation.* If ρK < T, the set of θ with a solution of norm ≤ T is open (the Jacobian is a positive-definite
   weighted signless Laplacian) and closed (by compactness, since ‖η‖ ≤ ρK < T strictly). It contains 0, so
   it is all of [0, 1]. ∎
4. *The explicit spread bound.* |b| ≤ ½|logit(1 − ε)|, and for j ∈ O, |β̂_j + b| ≤ logit(1 − ε/2) when δ ≤ ε/2. ∎

- *Check:* experiments/tame_check.py, 16 random sequences (m = 40, 80; λ = 0.5, 0.3; ε = 0.1, η₀ = 0.02, δ = 0.05).
  The max ratio of the fitted spread to spread(β̂) + 2 is 0.63 (results/tame_check.txt).
- *Consistency with §87.* The two-group boundary example has δ = ½ > ε/2, outside the lemma, as it must be.

**Consequence.** Every node that is neither Z1 (an extreme degree) nor Z2 (≥ δm outliers at deviation η₀m) is
C(ε)-tame. So Isaev–McKay Theorem 1.2 applies there with constants depending only on (λ, ε, η₀, δ, p).
Choose δ, η₀ small enough relative to ε, so that (η₀ + 2δ)K(ε) < 1.

**Ledger for Theorem DENSE.**
- Proved: …, R2′, TAME.
- Open:
  - JOINT (the Z2 tail e^{−Θ(m²)});
  - the k-fold Z1 bound;
  - adaptive-order bookkeeping;
  - R5;
  - R6 (existence form).

## 89. JOINT via comparison at an earlier stage (planned); the k-fold Z1 bound is the precise remaining gap (iteration 87)

**Comparison principle (proved).** Fix an exposure stage s ≥ m and a prefix, so the residual degree sequence
y on the residual set R_s (|R_s| = s) is fixed. The residual graph is uniform over graphs with degree
sequence y. For any β and any event A depending only on G[R_s]:
  P_unif(A | prefix) ≤ P_β(A)/P_β(deg = y),
because P_β(G) = 1/M_β(y) is constant on graphs with degree sequence y.
- If y is near-regular (all |y_j − λ(s − 1)| ≤ η₁s) and β = β*(y), then LIP-type bounds give
  spread(β*) = O(η₁). Theorem 1.2 (tame) gives P_β(deg = y) = G(y) ≥ e^{−(s/2)log(c s)}.
- Under P_β, the edges are independent with p_jk ∈ [λ − Cη₁, λ + Cη₁].

**JOINT (Z2 tail): proof plan, all steps elementary.**
- Take s := m/c₁, with c₁ := 2η₁²/(ln 8 + 1).
- Single-vertex atypicality at stage s has probability ≤ 2s·e^{−2η₁²s} ≤ 8^{−m}/poly (HYP).
- On typicality, compare with β*. Under independence, Z2 at stage m (≥ δm vertices of R_m deviating by
  > η₀m, with systematic part ≤ Cη₁m < η₀m/4) has P_β ≤ 4·2^m·e^{−δη₀²m²/16}. That uses Hoeffding on
  Σ_{j∈J}y_j = 2e(J) + e(J, R_m ∖ J), with ≤ |J|m Bernoulli terms of weight ≤ 2, and a union over J.
- Times the comparison factor e^{(s/2)log(cs)} = e^{O(m log m)}, this is ≤ 8^{−m}/poly once m ≥ m₀.
- So P(Z2 at stage m) ≤ 2·8^{−m}/poly, which pays for exact counting (BASE) at Z2 nodes.
- *Status:* planned in full above; the write-out is routine. Not yet a numbered proof.

**The k-fold Z1 bound is the precise remaining gap.**
- A Z1 node with k simultaneously extreme vertices costs e^{kH(ε)m} (nested brute force: U(d) is an exact
  sum, so every extreme vertex multiplies the enumeration).
- Paying for it needs P(k extreme at stage m) ≤ poly·e^{−k(H(ε) + γ)m} for some γ > 0.
- *Available bounds, and why each falls short:*
  - (i) single-vertex (HYP): ≤ 2m·e^{−KL·m}, independent of k. That is enough only for k = 1.
  - (ii) comparison at stage s ≥ m: ≤ e^{(s/2)log(cs)}·C(m, k)·e^{−k·KL·m(1−o(1))}. That is enough only for
    k ≳ log m/(KL − H): the comparison costs e^{Θ(m log m)} because P_β(deg = y) has a local-CLT factor
    (2πs)^{−s/2}.
  - (iii) Per-step domination of the conditional row law by B̃·q (from the SAR-BF analysis, w ≤ B̃ = O(√m)).
    An extreme *residual* degree accumulates over many exposure steps, and the domination factor B̃^{#steps}
    explodes.
  - (iv) Choosing the stage s depending on k: the typicality failure probability e^{−2η₁²s} must beat
    e^{kHm}, which forces s ≳ kHm/η₁². The comparison factor then costs e^{(s/2)log s} against the gain
    e^{−kKLm}, which needs KL ≳ H·log s/η₁². The log factor again: **fails**.
- For 2 ≤ k ≲ log m, none of (i)–(iv) suffices.
- *What would close it:*
  - (α) a k-fold large-deviation bound for residual degrees of a uniform random regular graph with only a
    poly(m)^k prefactor. Negative association of the events {e(j, R) ≤ εm}, or a switching argument, would do;
  - (β) a cheaper treatment of multiple extreme vertices, avoiding the nested e^{kHm}. For example, expose
    *all* extreme vertices' rows jointly under an explicit β-model formula for the "extreme part", if a
    Theorem-1.2-type expansion holds for host graphs where a few vertices have tiny degree. This is not
    covered by Isaev–McKay's assumptions (min degree ≥ τ_Q n);
  - (γ) a choice of ε(λ, m) shrinking slowly with m, so that KL(ε‖λ)/H(ε) → ∞. Then k ≤ KL/H − 1 extreme
    vertices are paid for by (i)-type bounds… but (i) does not improve with k, so (γ) needs (α) anyway.

**Ledger for Theorem DENSE (d ≥ cn).**
- Proved: SAR, ENT-SA/ENT-SA′, PB, BASE, SUP, VISIT, HYP, R3(a, b), SAR-BF, DETR, LIP, QINV, CUM, TAME, and
  the comparison principle.
- Planned with all steps: JOINT.
- **Gap: the k-fold Z1 bound (α), or an alternative (β).**
- Then R5 (accounting) and R6 (existence form).

## 90. Lemma KFOLD: the k-fold extreme bound via row-by-row domination at a fixed earlier stage (iteration 88)

**Key observation (corrects §89 (iii)).** Fix a stage s ≥ m. For j ∈ R_m ⊆ R_s, the residual degree at stage m,
e(j, R_m ∖ {j}), is a function of the *single row* of j in G[R_s]: its neighbourhood intersected with R_m. It
does not accumulate over exposure steps. Moreover the counting identity N(y) = Σ_S N(child_S) holds for *any*
choice of the next vertex. So the rows of a fixed set J can be exposed first, one at a time, inside G[R_s].

**Lemma DOM (proved, given R1).** At a C-tame node y of size s ≥ m₁, the conditional law of the next row
satisfies, for every S,
  P_unif(row = S | y) = N(child_S)/N(y) ≤ (1 + o(1))·B̃(y)·q_y(S),
with q_y the proposal of §82 and B̃ = O(√s) from R2′.
- *Proof.* N = F(1 + O(s^{−p})) at tame nodes (R1), and F(child_S)/F(y) = w(S)q(S)·K_s/K_{s−1} ≤ B̃q(S)(1 + o(1))
  by the R2′ bound w ≤ B̃. ∎
- (The constant in o(1) is non-explicit. That is harmless here, because it enters only probability estimates,
  not exactness.)

**Lemma KFOLD.** Let 1 ≤ k ≤ δm and J ⊆ R_m with |J| = k. Choose any stage s ∈ [m, n]. Let Typ_s be the event
that all residual degrees at stage s lie within η₁s of λ(s − 1). Then
  P(all j ∈ J have e(j, R_m ∖ j) ≤ εm) ≤ P(¬Typ_s) + (C s^{3/2}e^{−(m−1)KL(ε‖λ′)})^k,
with λ′ = λ − O(η₁ + δ), and P(¬Typ_s) ≤ 2s·e^{−2η₁²s} (HYP, R3(a)). At s = n, P(¬Typ_n) = 0 because the root
is regular. The same holds for the upper extreme, with KL(1 − ε‖λ′).
- *Proof.*
  1. Condition on a prefix in Typ_s. The residual y_s is near-regular, hence C-tame by TAME with no outliers.
  2. Expose the rows of j₁, …, j_k in turn. After i rows, every other residual degree has moved by ≤ i ≤ δm,
     so the node is still C′-tame by TAME, with outlier set ⊆ J.
  3. By DOM, the conditional law of row j_{i+1} is ≤ (1 + o(1))B̃·q, where q is (1 − η)·(conditional Bernoulli
     with p_{j,l} ∈ [λ′, λ″]) + η·uniform.
  4. Under either component, |S ∩ R_m| is a sum of independent Bernoullis conditioned on its total (or
     hypergeometric). The conditional Chernoff bound is P(·) ≤ P_product(·)/P(|S| = y_j) ≤ C√s·e^{−(m−1)KL(ε‖λ′)}.
  5. Multiply the k conditional bounds and integrate over typical prefixes. ∎

**Consequence for Z1's cost.** Nested brute force over k extreme vertices costs ≤ e^{kH(ε)m}·poly. Choose
s := min(n, m + ⌈(kH(ε)m + 3 ln n)/(2η₁²)⌉). Then P(¬Typ_s)·e^{kHm} ≤ n^{−3}·poly, or 0 when s = n. The
expected Z1 cost at stage m is then
  Σ_k C(m, k)·[P(¬Typ_s) + (Cs^{3/2}e^{−(m−1)KL})^k]·e^{kHm}
  ≤ m·n^{−2} + (1 + C n^{3/2}·m·e^{−(KL−H)m})^m − 1 = o(1)
for m ≥ C′ ln n and H(ε) < KL(ε‖λ′). That holds for small ε(λ) (§81). Below C′ ln n, BASE applies.
- For k > δm, the Z2 bound (JOINT) applies: e^{−Θ(m²)} against e^{kHm} ≤ e^{Hm²}. For this the JOINT
  constant must satisfy δη₀²/16 > H(ε), which is arranged by choosing ε small after δ and η₀. *The order of
  constants:* λ, then ε, then (η₀, δ), then η₁. This needs checking against TAME's requirement δ < ε/2, a
  circularity to resolve.
  - Resolution: in Z1 cost accounting with k > δm, use instead s = n. P(¬Typ_n) = 0, and the
    (Cn^{3/2}e^{−KL m})^k bound holds for all k ≤ m as long as tameness persists through k row removals. For
    k > δm tameness may fail, so for such k bound the probability *by the first δm rows only*:
    (Cn^{3/2}e^{−KL m})^{δm}, which beats e^{kHm} ≤ e^{Hm²} if δ·KL > H. Again choose ε small after δ: no
    circularity, since TAME needs δ < ε/2 only for *Z3 tameness*, while here only the first δm rows are
    exposed, at nodes that are tame by TAME applied with outlier fraction ≤ δ.
  - *This point needs a careful write-up;* recorded as R5-a.

**Ledger for Theorem DENSE (d ≥ cn).**
- Proved: …, TAME, the comparison principle, DOM, KFOLD.
- Planned in full: JOINT.
- Open:
  - R5-a (the order of constants, k > δm);
  - adaptive-order bookkeeping;
  - R5 (the total accounting);
  - R6 (existence form).
- §89's "gap" is closed by KFOLD; (iii) there was wrong because it conflated residual degree with
  accumulated exposure.

## 91. Towards the full range: route 4′ for d = n^α, and a hand-off to a sparse exact sampler (iteration 91)

**Lemma HANDOFF (proved).** In SAR, let H be a set of tree nodes (no element an ancestor of another) such that
for each v ∈ H an algorithm A_v is available. A_v outputs each completion G of v with probability *exactly*
c_v, a computable number, and otherwise fails. Put U(v) := 1/c_v for v ∈ H. Keep SAR's superadditivity
condition at all other nodes, and on reaching v ∈ H run A_v once. Then every graph is output with probability
exactly 1/U(root).
- *Proof.* For G whose path passes through v ∈ H: P = Π_{root→v}U(child)/U(parent)·c_v = (U(v)/U(root))·c_v = 1/U(root).
  Paths avoiding H are as in Lemma SAR. Note c_v·N(v) ≤ 1, so U(v) ≥ N(v), and superadditivity at H's parents is
  an ordinary condition on the numbers U(v) = 1/c_v. ∎
- *Use.* Run route 4′ from the root while the Isaev–McKay formula applies, then hand off to a sparse exact
  sampler whose per-graph output probability is computable. Switching-based exact samplers (McKay–Wormald
  1990; Gao–Wormald; Arman–Gao–Wormald) are designed so that every graph has the *same, explicitly
  computable* output probability per run. *To check against the sources:* the explicit formula for c_v and a
  uniform lower bound on the success probability P_succ = c_v·N(v).
- *Superadditivity at the hand-off boundary.* With P_succ(v) ≥ 1/Γ for every hand-off node,
  U(v) = N(v)/P_succ(v) ≤ ΓN(v). So inflate U above the boundary by the constant Γ (U = Γ·F_p·K_m). All of D3's
  inequalities go through with Γ multiplying both sides, and acceptance drops by a factor ≤ Γ.

**Route 4′ for d = n^α (0 < α < 1).**
- The residual density stays λ = d/(n − 1) = n^{α−1} at every level, with residual degrees ≈ λm.
- Isaev–McKay Theorem 1.2 needs Λ ≥ Bm^{σ−1}, i.e. λm ≥ Bm^σ (residual degree at least a fixed power of m). That
  holds while m ≥ m_lo := (B/λ)^{1/(1−σ)} ≈ n^{(1−α)/(1−σ)}.
- At m_lo the residual degrees are D ≈ λm_lo ≈ m_lo^σ, a sparse near-regular sequence on m_lo vertices. Hand off to
  McKay–Wormald's DEG, which requires Δ = O(M^{1/4}), i.e. D ≲ m^{1/3}: satisfied when σ < 1/3.
- **If all of this goes through, routes 4′ and hand-off cover every d ≥ n^α for every fixed α > 0, and DEG or PC-b
  alone covers d ≤ n^{1/3}. That would be the FULL range.**

**Obligations (new, precise).**
1. *λ-scaled re-derivation* of the §83–§90 lemmas with λ → 0:
   - LIP's bound must scale as 1/(λm), not 1/(w̲²m), which would force m ≫ λ^{−2}. Redo the max-principle with
     slopes relative to λ: g(t) ≈ λ(e^t − 1)-type for small λ.
   - DETR: V₁ ≈ λm, w ≈ λ.
   - QINV and CUM: Q_w ~ λm, Var Z ~ 1/(λm), and the cumulant terms are O(1) when λm ≥ m^σ (Isaev–McKay Lemma 3.5
     scaling).
   - TAME: thresholds relative to λm.
   - KFOLD and Z1: extreme means degree < ελm. The rates are KL-type multiplied by λm, and the brute-force
     cost is C(m, ελm) = e^{λm·H′(ε)}; the race is the same, scaled.
   - JOINT: Hoeffding with variance ~ λ gives e^{−cδη₀²λm²}, against the comparison factor e^{O(m log m)}. That
     needs λm ≫ log m, which holds.
2. *DEG's exact per-graph probability and its uniform success bound* for near-regular sequences with
   D ≈ m^σ, σ < 1/3 (McKay–Wormald 1990, J. Algorithms 11, 52–67). To be read from the source.
3. *Atypical hand-off nodes:* a hand-off node may be atypical, with larger max degree. Extreme or outlier
   zones at the hand-off level have probability e^{−Θ(D)}, and D = m^σ ≥ (log n)^{…} only if σ·log m ≫ log log n.
   Check the cost race at this level.
4. Everything in dense_theorem.md D8, again.


**Addendum (iteration 91, continued).**
- *Source check for DEG.* Gao–Wormald (arXiv:1511.01175, https://arxiv.org/abs/1511.01175, introduction) describe
  McKay–Wormald's 1990 algorithm as generating graphs with given degrees uniformly and efficiently "as long as
  the maximum degree is O(M^{1/4})". The 1990 paper is J. Algorithms 11(1) (1990) 52–67; the full text has not
  been read.
- *Why its per-graph probability is computable (structural argument, to be checked against the source).* In
  MW-type switching algorithms the initial pairing is uniform (probability 1/(M − 1)!! each), and the strata
  i = i₀, …, 0 use f-rejection to f̄_i and b-rejection to b̲_{i−1}. Every pairing at stratum i − 1 then has the
  same probability p_{i−1} = (1/(M − 1)!!)·[start allowed at i − 1] + p_i·b̲_{i−1}/f̄_i. That is an explicit
  recursion in the algorithm's own constants; the sizes of the strata are not needed. A simple graph is output
  with probability c = p₀·Π_jd_j!. This is the same structure as our Theorem I (pc_c_full.md Part I), where the
  per-graph probability is explicit.
- **LIP for small λ (LIP-λ, proved; a refinement of §84).** In LIP(i), the bound on the negative terms used
  the maximal slope ¼. Using instead w̄(T) := max λ′ on the range, the same steps give
  M + σ ≤ [1 + (w̄ − w̲)/w̲]/(w̲(m − 2)) = w̄/(w̲²(m − 2)), and so
  ‖η‖_∞ ≤ (1/(2w̲) + w̄/(2w̲²))/(m − 2).
  For C-tame β at density λ ≤ ½ we have w̲ ≥ λe^{−2C}/4 and w̄ ≤ λe^{2C}, so ‖η‖_∞ ≤ C′e^{4C}/(λm), the natural
  scale (one degree unit divided by the row variance ≈ λm). So obligation 1's LIP item is done. In the dense case
  this also improves the constant of §84.

**Status.** A plan. If obligations 1–3 hold, the program would give an exact expected-polynomial-time sampler
for the full range (the goal's (a)), subject to verification. Nothing new is claimed.

## 92. λ-scaling, part 1: the mean-value form of LIP (ℓ¹ and ℓ^∞), DETR-λ, and a correction about the cumulants for sparse λ (iteration 92)

**Lemma MV (proved).** For parent β = β*(d), child β′ = β*(c) and η = β′ − β|, the *exact* identity
  J̄·η = r,  J̄ := ∫₀¹ J(β| + tη)dt,
holds, where J(·) is the Jacobian of the degree map on K_{m−1}. J̄ is the weighted signless Laplacian of K_{m−1}
with weights w̄_jk = ∫₀¹λ′(β_j + β_k + t(η_j + η_k))dt ∈ [w̲, w̄], the min and max of λ′ on the traversed range.
- *Proof.* Apply the fundamental theorem of calculus to t ↦ F(β| + tη), where F_j(β) = Σ_{k≠j}λ(β_j + β_k). ∎

**Corollary (LIP-∞ and LIP-1, proved).** By QINV (§85), applied to J̄ with α = w̲/w̄:
- ‖J̄^{−1}‖_{∞→∞} = ‖J̄^{−1}‖_{1→1} (by symmetry) ≤ [1 + 1/(2α(m − 2)) + 2/(αα′(m − 2))]/((m − 2)w̲)
  + (m − 2)·[1/(2α(m − 2)) + 2/(αα′(m − 2))]/((m − 2)w̲) =: Ξ/((m − 2)w̲), with Ξ = O(α^{−2}).
- Hence ‖η‖_∞ ≤ Ξ‖r‖_∞/((m − 2)w̲) ≤ Ξ/((m − 2)w̲), the 1/(λm) scale. *Also*
  ‖η‖₁ ≤ Ξ‖r‖₁/((m − 2)w̲) ≤ Ξ·2d₁/((m − 2)w̲) = O(Ξ·λm/(mλ)) = O(α^{−2}), i.e. **O(1) independent of λ**, because
  ‖r‖₁ = Σ|p_j − s_j| ≤ 2d₁ ≈ 2λm.
- (The a-priori range for w̲, w̄ comes from LIP-λ and continuation, as in §84(ii).)

**DETR-λ (proved).** Concavity of log det gives log det A ≤ log det B + tr(B^{−1}(A − B)). Apply it with A = Q′ (parent
weights on [2..m]) and B = Q_w(c):
  log|Q′| − log|Q_w(c)| ≤ Σ_{j<k}|Δw_jk|·(e_j + e_k)ᵀQ_w(c)^{−1}(e_j + e_k)
  ≤ Σ_{j<k} 2w̄(|η_j| + |η_k|)·4·(QINV diagonal bound) ≤ 8(w̄/w̲)(1 + o(1))·‖η‖₁·(m − 2)/(m − 2) = O(α^{−1}·‖η‖₁) = O(α^{−3}).
- This replaces the factor e^{2η₀(m−1)} of §83, which is e^{O(1/λ)} and fatal for sparse λ, by e^{O(1)}.
- The Fischer and trace steps of §83 are unchanged: V₁/λ_min(Q′) ≤ (w̄/w̲)(1 + O(1/m)).
- So |Q_w(d)|/|Q_w(c)| ≤ V₁·e^{O(α^{−3})}, and the determinant part of B̃ is O(√(λm)) for every λ.

**Correction: the cumulant factor is not O(1) for sparse λ (CUM is a dense-only statement).**
- Recomputing CUM's ingredients with λ → 0: |c_ℓ| ≤ 1.847λ2^ℓ, s² = Var Z ≈ 2/(λm), Σ_ρ ≈ m²/λ.
- So Var R₃ ≈ λ²s⁴Σ_ρ ≈ 1/λ. This matches Isaev–McKay Lemma 3.5: κ_r = O(n^{1−⌈r/2⌉σ}), so κ₂ ~ n^{1−σ}, which is large
  in the sparse range.
- Hence |Σκ_r/r!| is *not* bounded uniformly when λ → 0, and B̃'s factor e^{2K′} must be replaced.
- *What is needed instead (CUM-Δ):* B̃ only needs the *difference* Σκ(child) − Σκ(parent), not each term. Heuristically:
  - removing vertex 1 deletes ~m of the ~m² pair terms, changing Σκ by O(1/(λm));
  - the β-shift has ‖η‖₁ = O(1), and the per-coordinate derivative is ~ 1/(λm);
  - so the difference is O(1/(λm)) + O(‖η‖₁/(λm)) = o(1) whenever λm → ∞.
- A rigorous CUM-Δ needs explicit derivative bounds of κ_r with respect to the weights and the removal. These
  follow the same Wick and hypercontractivity route as CUM, one order higher. *Open.*

*Check:* experiments/mv_l1_check.py, random and adversarial children (S = the lowest- or highest-β vertices), λ ∈ {0.5,
0.2, 0.08}, m ∈ {60, 120}. Max ‖η‖₁ ∈ [1.98, 2.71] and max λm‖η‖_∞ ∈ [1.05, 1.97], both flat in λ as predicted
(results/mv_l1_check.txt).

**λ-scaling ledger.**
- Done: LIP (∞ and 1), QINV (already general in α), DETR.
- Open: CUM-Δ; TAME-λ (thresholds ∝ λm; the approximate solution is as before); KFOLD-λ and Z1-λ (rates ×λm);
  JOINT-λ (variance λ); the McKay–Wormald hand-off checks; atypical hand-off nodes.

## 93. R2′ for every λ: only *child-versus-child* variation matters (Lemma RATIO); what is left is a Lipschitz bound on the cumulant sum (iteration 93)

**Lemma RATIO (proved, existence-form constants).** At a node d where all children are formula-valid, put
β := β*(d) (or the rational β̃, which only adds a factor 1 + o(1)), and let q be the β-conditional Bernoulli
proposal. Then for every S,
  w(S) ≤ (1 + o(1))·sup_{S′}G_f(c_{S′}) / inf_{S″}[G_f(c_{S″})·M*(c_{S″})/M_β(c_{S″})],
where G_f(x) := F_p(x)/M*(x) = 2(2π)^{−|x|/2}|Q_w(x)|^{−1/2}e^{Σκ(x)}.
- *Proof.*
  1. Accuracy (R1) and N(d) = Σ_S N(c_S) give F_p(d) ≥ (1 − c_pm^{−p})²·Σ_{S′}F_p(c_{S′}).
  2. Since q(S) ∝ M_β(c_S) (ENT-SA′),
     w(S) = F_p(c_S)K_{m−1}/(q(S)F_p(d)K_m) ≤ (1 + o(1))·[F_p(c_S)/M_β(c_S)] / E_q[F_p(c_{S′})/M_β(c_{S′})].
  3. Write F_p/M_β = G_f·M*/M_β, and use M* ≤ M_β in the numerator. ∎
- *Gain.* The parent's own formula and the vertex-removal comparison (the Fischer step of DETR) drop out. Only
  the variation of G_f among the *children*, which all live on the same K_{m−1}, has to be controlled.

**Lemma MGAP (proved).** M*(c)/M_β(c) ≥ exp(−2w̄·(m − 2)·‖η‖_∞‖η‖₁), with η = β*(c) − β|.
- *Proof.* log M_β(c) − log M*(c) = Φ_c(β|) − Φ_c(β*(c)), where Φ_c(b) = Σ_{j<k}log(1 + e^{b_j+b_k}) − Σ_j b_jc_j is convex with
  minimiser β*(c) and Hessian = the weighted signless Laplacian with weights λ′ ≤ w̄. Taylor's theorem with the
  gradient zero at β*(c) gives a gap ≤ ½ηᵀ(w̄·Q_{K})η ≤ w̄Σ_{j<k}(η_j² + η_k²) = w̄(m − 2)‖η‖₂², and
  ‖η‖₂² ≤ ‖η‖_∞‖η‖₁. ∎
- By MV (§92): (m − 2)‖η‖_∞‖η‖₁ ≤ Ξ²·2d₁/((m − 2)w̲²)·… = O(α^{−4}·λm/(mλ)·…) = O(α^{−4}), *uniformly in λ*.

**Lemma DETLIP (proved).** For two tame profiles b, b′ on K_{m′} (m′ = m − 1),
|½log|Q_w(b)| − ½log|Q_w(b′)|| ≤ 2(w̄/w̲)(1 + o(1))·‖b − b′‖₁.
- *Proof.* ∂(½log|Q_w|)/∂b_j = ½Σ_k w_jk(1 − 2λ_jk)·(e_j + e_k)ᵀQ_w^{−1}(e_j + e_k). The quadratic form is ≤ 4·(QINV diagonal
  bound) ≤ 4(1 + o(1))/((m′ − 1)w̲). So |∂_j| ≤ 2w̄(m′ − 1)/((m′ − 1)w̲)·(1 + o(1)). Integrate along the segment
  b → b′, which stays tame. ∎
- Children differ pairwise by ‖β*(c_S) − β*(c_{S′})‖₁ ≤ 2·O(α^{−2}) (MV), so the determinant part of the ratio in
  RATIO is e^{O(α^{−3})} *uniformly in λ*. The (2π) and 2 factors cancel between children.

**What remains for R2′-λ: CUM-LIP.**
- *Needed:* |∂(Σ_{r≤r₀}κ_r/r!)/∂b_j| ≤ K for tame profiles, with K explicit and independent of λ and m (any O(1) suffices,
  since ‖Δb‖₁ = O(1)).
- *Heuristic.* The total is O(1/λ), spread over m vertices, so the per-coordinate derivative is ~ 1/(λm) → 0.
- *Proof route.* Each κ_r is a finite Wick sum over connected diagrams. Each diagram has vertices from {c_ℓ(λ_jk)}
  (derivative in b_j: |c_ℓ′| ≤ C_ℓλ by Cauchy) and edges from Σ = Q_w^{−1}. Its derivative in b_j is
  ∂Σ = −Σ(∂Q_w)Σ, and ∂Q_w/∂b_j is supported on row and column j with entries ≤ w̄. QINV bounds every factor.
  Counting the diagrams that touch j gives O(1/(λm)) per coordinate.
- Long but mechanical. *Open.*

**λ-scaling ledger.**
- Done: LIP-∞, LIP-1, DETR-λ, RATIO, MGAP, DETLIP.
- Open: CUM-LIP; TAME-λ, KFOLD-λ, Z1-λ, JOINT-λ; the McKay–Wormald hand-off; atypical hand-off nodes.

## 94. Lemmas SWAP and TILT: a *constant* bound on the SAR-BF weights at every density, with no cumulant analysis (iteration 94)

This replaces the R2′ route (DETR, QINV, CUM in §83–§86; RATIO, MGAP, DETLIP and the open CUM-LIP in §93) by a
short switching argument plus Isaev–McKay **Theorem 1.4** (edge probabilities), and it gives a better bound:
B̃ = O(1) instead of O(√m).

**Lemma SWAP.** Let x be a degree sequence on K_{m′}, a ≠ b, and x′ := x + e_a − e_b.
- **(i) Exact identity (proved).**
  N(x)·E_x[x_b − codeg(a, b) − 1{ab}] = N(x′)·E_{x′}[x′_a − codeg(a, b) − 1{ab}],
  where E_x is the expectation over the uniform graph with degree sequence x.
  - *Proof.* Count pairs (G, G′) with G ∈ 𝒢(x), G′ ∈ 𝒢(x′) and G′ = G − bv + av for some v ∉ {a, b} with bv ∈ G, av ∉ G.
    From G the number of valid v is |N_G(b) ∖ N_G[a]| = x_b − codeg_G(a, b) − 1{ab ∈ G}. From G′ it is
    |N_{G′}(a) ∖ N_{G′}[b]| = x′_a − codeg_{G′}(a, b) − 1{ab ∈ G′}. ∎
  - *Check:* experiments/swap_check.py (a) verifies it by exhaustive enumeration in 22 cases with m = 6..8
    (results/swap_check.txt). Harness test test_swap_switching_identity.
- **(ii) Asymptotics (proved, given Theorem 1.4).** If x and x′ are C-tame on K_{m′} with m′ ≥ m₁, then
  N(x′)/N(x) = e^{β*_b(x) − β*_a(x)}·(1 + θ), with |θ| ≤ K₁/(λm′),
  where K₁ depends only on the constants of Isaev–McKay §1.1.
  - *Proof.* Write β := β*(x), p_uv := λ(β_u + β_v).
    1. *Single edges.* Theorem 1.4 with δ = 0 gives P_x(uv ∈ G) = p_uv(1 + O(1/(λm′))).
    2. *Two edges.* P_x(av, bv ∈ G) = P_x(av)·P_x(bv | av). Conditioned on av ∈ G, G − av is uniform among the
       d-factors of the host K_{m′} − av with degrees x − e_a − e_v. Theorem 1.4 applies to that host: the minimum
       degree is m′ − 2, and the Cheeger condition is unaffected. Its exact β-model solution β″ satisfies
       ‖β″ − β‖_∞ = O(1/(λm′)), by Lemma MV (§92) with ‖r‖_∞ ≤ 2: the right-hand side moves by e_a + e_v and the
       removed host edge changes two rows by ≤ 1. So P_x(bv | av) = p_bv(1 + O(1/(λm′))).
    3. *The left-hand expectation.* Σ_{v≠a,b}P_x(av, bv) = Σ_v p_av p_bv + O(λe^{2C}). Together with the β-model
       equation x_b = Σ_{v≠b}p_bv, this gives E_x[x_b − codeg − 1{ab}] = Σ_{v≠a,b}p_bv(1 − p_av) + O(1).
    4. *The right-hand expectation.* Likewise E_{x′}[x′_a − codeg − 1{ab}] = Σ_{v≠a,b}p′_av(1 − p′_bv) + O(1), with
       p′ from β*(x′). Lemma MV with ‖r‖_∞ = 1 gives ‖β*(x′) − β‖_∞ = O(1/(λm′)), so p′ = p(1 + O(1/(λm′))) and
       1 − p′ = (1 − p)(1 + O(1/(λm′))) (tame: p ≤ 1 − e^{−2C}/2).
    5. *Exact β-model identity.* λ(u)/(1 − λ(u)) = e^u gives p_bv(1 − p_av) = e^{β_b−β_a}·p_av(1 − p_bv).
    6. *Combine.* Both sums are ≥ (m′ − 2)·λe^{−2C}/4, so the O(1) terms are relative O(1/(λm′)). The ratio of
       the two sides of (i) gives the claim. ∎

**Lemma TILT (proved, given Theorem 1.4).** Let d be a node of size m whose children are all C-tame
(e.g. a Z3 node, using the hysteresis of §D10). Let β := β*(d) and let q_β be the conditional-Bernoulli law on
d₁-subsets of [2..m], q_β(S) ∝ Π_{j∈S}e^{β_j}. Then the likelihood ratio LR(S) := P_unif(row₁ = S | d)/q_β(S)
satisfies
  max_S LR(S)/min_S LR(S) ≤ exp(3K₁′d₁/(λ(m − 1))) =: e^{K₃}, and hence LR(S) ≤ e^{K₃} for all S.
- *Proof.*
  1. For S′ = S − a + b we have c_{S′} = c_S + e_a − e_b and q_β(S′)/q_β(S) = e^{β_b−β_a}. By SWAP(ii) at x = c_S:
     LR(S′)/LR(S) = e^{(β*_b(c_S) − β_b) − (β*_a(c_S) − β_a)}·(1 + θ). The exponent is ≤ 2‖η_S‖_∞ = O(1/(λm)) (Lemma MV).
     So every swap changes LR by a factor in [1 − K₁′/(λm), 1 + K₁′/(λm)].
  2. Any two d₁-subsets are joined by ≤ d₁ swaps through d₁-subsets, all of them children of d and so tame.
  3. Since E_{q_β}[LR] = Σ_S P(row = S | d) = 1, max LR ≤ (max/min)·min LR ≤ (max/min)·E LR = max/min.
- For a C-tame node, d₁ ≤ λ(m − 1)e^{2C}, so K₃ = O(e^{2C}) *independently of λ and m*.
- *Check:* experiments/swap_check.py (b), exact counts by multiset DP, all children of 12 nodes
  (λ ≈ 0.5, 0.35; m = 9, 11, 13): max/min LR ∈ [1.29, 1.42], flat in m.

**Consequences.**
1. **R2′ for every λ.** In SAR-BF, q ≥ (1 − η)q_β, and for every child type U(c_S) ≤ (1 + c_pm^{−p})²N(c_S)K_{m−1} and
   U(d) ≥ (1 − c_pm^{−p})N(d)K_m. Hence
   w(S) ≤ (1 + o(1))·LR(S)/(1 − η) ≤ B* := 2e^{K₃}, *a constant*. The cost per SAR-BF step is O(B*m²) coins.
   - *Superseded or no longer needed:* DETR, QINV and CUM (§83–§86) remain valid as the explicit-constant dense
     route; RATIO, MGAP and DETLIP (§93) are not needed; **CUM-LIP is no longer needed.**
2. **DOM improves to a constant.** P(row = S | y) ≤ e^{K₃}q_β(S) at tame nodes. In KFOLD (§90) the per-vertex factor
   Cs^{3/2} becomes C√s, from the conditional-Bernoulli Chernoff step only.
3. The constants K₁, K₃ are existence-form (from Theorem 1.4's O(·)). Theorem DENSE is already existence-form
   through c_p, so nothing changes in its status (R6).

**Ledger for the full range** (route 4′ for d = n^α plus the McKay–Wormald hand-off, §91):
- *Done:* SAR, BASE, VISIT, HANDOFF, HYP, MV/LIP-λ, TAME (dense constants), SWAP, TILT (so R2′ for every λ), KFOLD
  (dense constants).
- *Open:*
  - TAME-λ, KFOLD-λ and Z1-λ (thresholds ∝ λm);
  - JOINT-λ (the comparison factor uses P_β(deg = y) ≥ (2πλs)^{−s/2}e^{−O(1/λ)} in the sparse range);
  - the hand-off (McKay–Wormald's per-graph probability and success bound, from the source);
  - atypical hand-off nodes;
  - an independent verification of everything.

## 95. Extreme vertices without brute force: implicit nodes and nested Bernoulli coins (Lemma IMPLICIT); TAME-λ (iteration 95)

**Failed attempt (recorded): brute force over extreme rows does not scale to sparse λ.**
- In the sparse range, "extreme" must be *relative*: degree < ελm or > Kλm. Otherwise the tameness constant C
  grows.
- Low side: the event has probability ≈ e^{−λm(1 − ε + ε log ε)}, but enumerating the C(m, ελm) neighbourhoods
  costs e^{ελm·log(e/(ελ))}. That carries a **log(1/λ)** factor, so the race is lost as λ → 0 unless
  ε ≲ 1/log(1/λ). That in turn forces C ~ log log(1/λ), outside Theorem 1.2's fixed-C hypothesis.
- High side: worse; one needs K² ≳ 1/λ.
- So the Z1 brute force of §80/§D2 works only for constant λ.

**Lemma IMPLICIT (proved).** Extend SAR as follows.
- *Implicit nodes.* Some tree nodes v are declared *implicit*: U(v) := Σ_{children c}U(c) is *defined* but not
  computed.
- *Coin oracle.* For each implicit v there is a computable number Z_v and a constant B_v, together with an exactly
  samplable proposal q_v on v's children, such that (envelope) U(c)/q_v(c) ≤ B_vZ_v for every child c. For
  implicit children it is required in the computable form B_cZ_c ≤ q_v(c)B_vZ_v.
- Coin(v) returns heads with probability *exactly* U(v)/(B_vZ_v):
  draw c ~ q_v. If c is explicit, return heads with probability U(c)/(q_v(c)B_vZ_v), which is computable and ≤ 1.
  If c is implicit, return Coin(c) AND an independent coin with probability B_cZ_c/(q_v(c)B_vZ_v) ≤ 1.
  - *Proof.* P(heads) = Σ_c q_v(c)·U(c)/(q_v(c)B_vZ_v) = U(v)/(B_vZ_v). This holds for implicit c too, because
    q_v(c)·[U(c)/(B_cZ_c)]·[B_cZ_c/(q_v(c)B_vZ_v)] = U(c)/(B_vZ_v). The recursion terminates when the implicit
    nesting depth is finite. ∎
- *Steps.*
  - *At an implicit node v:* ρ_v = ΣU(c)/U(v) = 1, so draw the child ∝ U(c) by repeat-until-accept, using the
    same draw-and-coin as in Coin(v) and returning c on heads. This is exact, with expected number of tries
    B_vZ_v/U(v).
  - *At an explicit node u (SAR-BF, §82):* the factory's input coin for an implicit child c_S is Coin(c_S) AND a
    coin with probability B_cZ_c/(q(S)U(u)B̃). That requires B̃ ≥ B_cZ_c/(q(S)U(u)), arranged below.
- *Exactness.* Superadditivity holds at implicit nodes with equality, so Lemma SAR applies. Every step is
  performed with exactly the probabilities U(c)/U(node). ∎

**Using it for extreme vertices (design).** Let a node y have extreme set E (|E| = k), i.e. residual degrees
outside [ελm, Kλm], with the rest satisfying TAME-λ below.
- *Super-step.* Declare y implicit and expose all rows of E jointly. A child is the full set of edges at E:
  the induced graph on E (≤ 2^{k²} choices) and, for each e ∈ E, a neighbourhood S_e outside E. The child is
  then a tame node.
- *Proposal.* q_y := (uniform over the induced graph on E) × Π_e (conditional Bernoulli for S_e with
  probabilities λ(b_e + b_j)). Here b = β* of a fixed reference child, and b_e is fitted to the row size of e.
- *Envelope via SWAP.* Moving one element of one S_e changes the tame child by e_a − e_b. By Lemma SWAP (§94) and
  Lemma MV, the likelihood ratio U(child)/q_y changes by a factor 1 + O(1/(λm)) per move. Any two children with the
  same induced graph on E are joined by ≤ Σ_e|S_e| ≤ kKλm moves, and the induced-graph part contributes ≤ 2^{k²}.
- So B_yZ_y := e^{O(kK)}2^{k²}·U(c₀)/q_y(c₀), for a reference child c₀, is a valid envelope. The expected number of
  tries is ≤ e^{O(kK)}2^{k²}.
- *At an explicit parent u of y:* U(y) ≤ (1 + o(1))N(y)K_{m−1}, since y's children are formula-valid. So the TILT
  bound w ≤ B* still applies to y as a child. Together with B_yZ_y ≤ e^{O(kK)}2^{k²}U(y), take
  B̃ := e^{O(kK)}2^{k²}B*. Here k ≤ 1 for children of Z3 parents under hysteresis, so this is a constant.
- *Expected cost.* A node with k extreme vertices costs e^{O(kK)}2^{k²}·poly(m). Its probability is
  ≤ C(m, k)(C√n·e^{−cλm})^k (KFOLD-λ), and k > δm is covered by JOINT-λ. Since λm ≥ m^σ ≫ log n, the sum is o(1).
  **No race involving log(1/λ) remains.**
- This also simplifies the dense case: Z1 no longer needs the KL > H condition.

*Executable check (harness rule).* experiments/implicit_check.py implements SAR with implicit nodes reached only
through the nested Coin oracle (proposal uniform on d₁-subsets; the implicit rule makes implicit nodes nest).
Monte Carlo with 3500 samples each passes the harness uniformity report for (2)^6 (all nodes implicit, nested)
and (3)^6 (mixed): labelled p = 0.091 and 0.516, all other statistics p ≥ 0.33 (results/implicit_check.txt).
Harness test test_implicit_nodes_sar_uniform.

**TAME-λ (proved; the same proof as TAME with relative thresholds).** Suppose:
- the bulk B (|B| ≥ (1 − δ)m) has |d_j − d̄_B| ≤ η₀λm;
- the outliers O have d_j ∈ [ελm, Kλm];
- δ ≤ ε/(2K).
Then the explicit point β̂ (bulk b with λ(2b) = d̄_B/(m − 1); outliers β̂_j = logit(d_j/|B|) − b) has residual
‖F(β̂) − d‖_∞ ≤ (η₀ + 2δ + δK²e^{O(1)})λm =: ρλm. By Lemma MV,
‖β* − β̂‖_∞ ≤ Ξρλm/((m − 2)w̲) = O(Ξρe^{O(log K)}), since w̲ ≍ λ/K. So for ρ small enough relative to (ε, K), β* exists
with spread ≤ log(K/ε) + O(1). ∎ (The continuation argument is verbatim §88.)

**Ledger for the full range.**
- *Done:*
  - SAR, BASE, VISIT, HANDOFF, IMPLICIT;
  - HYP, MV/LIP-λ, TAME, TAME-λ, SWAP, TILT;
  - KFOLD (constant λ).
- *Open:*
  - KFOLD-λ and JOINT-λ (Chernoff with variance λ, comparison factor e^{O(m log m) + O(1/λ)}; plausible since
    λm ≥ m^σ);
  - the McKay–Wormald hand-off (per-graph probability and success bound, from the source);
  - atypical hand-off nodes;
  - a full write-up, *Theorem FULL*, and independent verification.

## 96. The hand-off: the per-graph probability of a McKay–Wormald-type sampler is computable (Lemma CPROB); atypical hand-off nodes (iteration 96)

**Literature check** (agent read of arXiv:1905.03446 v4 and arXiv:1511.01175 v2; partly verbatim, partly summary).
- Arman–Gao–Wormald, Theorem 1: INC-GEN generates graphs with degree sequence d uniformly, and "if Δ⁴ = O(M) then
  the expected run time of INC-GEN is O(M)".
- Lemma 8: P(initial pairing ∈ Φ₀) > c for Δ⁴ = O(M); for Δ⁴ = o(M) this is attributed to McKay–Wormald 1990,
  Lemmas 2 and 3′.
- Lemma 16: one run has an f- or b-rejection with probability ≤ 1 − exp(−O(Δ⁴/M)).
- The McKay–Wormald 1990 acceptance probability is quoted there as "f_d(G)b̲_d(m₂ − 1)/(f̄_d(m₂)b_d(G′))", i.e.
  f-rejection and b-rejection to *stratum-only* bounds.
- Gao–Wormald (intro): McKay–Wormald's algorithm "efficiently and uniformly generates random graphs with given
  degrees as long as the maximum degree is O(M^{1/4})".
- **Neither paper states an explicit per-graph output probability.** Both prove uniformity through a constant
  that is shown to exist but is not computed.

**Lemma CPROB (proved).** Consider an algorithm of this form:
1. Draw a uniform pairing P₀ of the M points; restart unless P₀ ∈ A (the initial set, a union of strata).
2. While P is not simple, apply one switching. From P in stratum j, choose one of f(P) switchings, accepting
   with overall probability 1/f̄(j) each (f-rejection; f ≤ f̄). Then accept the result P′ in stratum j′ with
   probability b̲(j′)/b_j(P′) (b-rejection; b_j(P′) is the number of switchings from stratum j into P′, and
   b̲(j′) ≤ b_j(P′)).
3. Restart on any rejection; output when P is simple.

Suppose the strata form a DAG, which is decreased by each switching. Then every pairing P′ of stratum j′ is
visited with the same probability σ(j′), given by
  σ(j′) = [j′ ⊆ A]/(M − 1)!! + Σ_{j→j′} σ(j)·b̲(j′)/f̄(j),
and each simple graph is output in one run with probability exactly c = σ(0)·Π_id_i!, computable from the
algorithm's own parameters. (With several switching types per stratum, use one b-rejection per type; the
recursion gains a sum over types.)
- *Proof.* Induction along the DAG. Visit(P′) = [P′ ∈ A]/(M − 1)!! + Σ_{P→P′}Visit(P)·(1/f̄(j))·(b̲(j′)/b_j(P′)). By
  induction Visit(P) = σ(j), and the number of switchings into P′ from stratum j is b_j(P′), which cancels. A
  simple graph has Π d_i! pairings. ∎
- *Check:* experiments/cprob_check.py does exact forward propagation (rational arithmetic) over all pairings for
  the *non-regular* sequences (3,2,2,2,2,1) (5376 pairings) and (3,3,2,2,2,2) (59904 pairings). Doubles-phase
  strata j ≤ 2, d-switchings, and f̄, b̲ are the exact stratum max and min.
  - Every pairing's visit probability equals σ(j).
  - c·N gives success probabilities 0.33 and 0.23, with N = 36 and 54 matching exact counts.
  - Harness test test_cprob_recursion_exact.

**Hand-off specification.**
- Use a McKay–Wormald-type sampler (loops phase and doubles phase, stratum-only f̄ and b̲), e.g. McKay–Wormald 1990
  as described above. By CPROB, c_v is computable, so Lemma HANDOFF (§91) applies with U(v) := 1/c_v.
- *Success bound.* By the cited lemmas (AGW Lemma 8 and Lemma 16 for the INC-GEN variant; McKay–Wormald 1990 for
  DEG), P_succ(v) ≥ c₀e^{−O(Δ⁴/M)}. At a hand-off node with all residual degrees in [ελm, Kλm] and D := λm = 2Bm^σ,
  Δ⁴/M ≤ K⁴D³/(εm) = O(m^{3σ−1}) = o(1) for σ < 1/3. So P_succ ≥ 1/Γ uniformly, with Γ existence-form, consistent
  with R6.
- *Status of this step:* the success bound for the specific algorithm with *explicit* f̄, b̲ is taken from the
  literature (unread: McKay–Wormald 1990's full text). Its structure, and the fact that c_v is computable, are
  proved here.

**Atypical hand-off nodes (resolved by design).**
- The hand-off level is the first m with λm ≤ 2Bm^σ, where Theorem 1.2 still holds.
- *Extreme vertices* (degree ∉ [ελm, Kλm]) are exposed *before* the hand-off by the IMPLICIT super-step (§95), so
  every hand-off node has Δ ≤ KD.
- The IMPLICIT envelope at the last level uses U(child) = 1/c_child = N(child)/P_succ(child), with
  P_succ ∈ [1/Γ, 1]. So the likelihood ratios vary by at most Γ times the SWAP bound, which is still a constant.
- *Many outliers* (Z2) do not matter to the sampler at the hand-off: it needs only Δ⁴ = O(M). Above the hand-off,
  Z2 is handled by exact counting (BASE) once JOINT-λ shows it is rare enough.

**Ledger for the full range.**
- *Done:*
  - SAR, BASE, VISIT, HANDOFF, IMPLICIT, CPROB;
  - HYP, MV/LIP-λ, TAME/TAME-λ, SWAP, TILT;
  - KFOLD (constant λ).
- *From the literature:* Isaev–McKay Theorems 1.2 and 1.4; Huber's factory; the McKay–Wormald (or AGW) success
  bounds.
- *Open:* KFOLD-λ and JOINT-λ (write-out); the Theorem FULL write-up; independent verification.

## 97. KFOLD-λ, the cost race for k extreme vertices, and the precise sparse-end gap (iteration 97)

**KFOLD-λ (proved, given Theorem 1.4).** Expose the rows of the k vertices of J at the *root* (s = n), where the
residual is exactly regular, so P(¬Typ) = 0. After i ≤ k ≤ m ≤ δn removals the node is tame (TAME-λ), and TILT gives
P(row = S | ·) ≤ e^{K₃}q_β(S). Under q_β (conditional Bernoulli, row size ≈ λn) the count |S ∩ R_m| has mean ≈ λm, and the
conditional Chernoff bound gives:
- P(|S ∩ R_m| < ελm) ≤ C√(λn)·e^{−λm·h(ε)};
- P(|S ∩ R_m| > Kλm) ≤ C√(λn)·e^{−λm·h(K)};
with h(x) := x log x − x + 1 (Poisson rate; the binomial rate is larger). Hence
  P(all of J extreme at stage m) ≤ (C′√n·e^{−λm·min(h(ε), h(K))})^k for every k ≤ m with m ≤ δn.
(For m > δn the density λm is linear in n, and the dense argument of §90 applies.)

**The cost race (IMPLICIT super-step, §95).** At a node with k extreme vertices the envelope is built from SWAP
moves, each changing the likelihood ratio by a factor 1 + O(1/(λm)) (relative to the β-matched proposal; the
linear tilt is matched exactly, by the identity λ(u)/(1 − λ(u)) = e^u).
- *Path length.* Two configurations are joined by ≤ Σ_e(d_e + d_e) row moves plus |H Δ H′| induced-edge toggles. The
  induced degree of e is ≤ d_e, so the path has length ≤ 4Σ_ed_e.
- *Cost.* The envelope factor and the expected number of coin tries are e^{O(Σ_ed_e/(λm))} = e^{O(Σ_e x_e)}, where
  x_e = d_e/(λm).
- *Probability.* The node needs every e ∈ E extreme, with probability ≤ Π_e C′√n·e^{−λm·h(x_e)}.
- *Since λm → ∞ (≥ m^σ ≫ log n) and h(x) ≥ c·max(1, x log x) outside [ε, K], the race is won vertex by vertex.*
  No log(1/λ) factor appears, because nothing is enumerated.

**The gap (precise).** The SWAP envelope needs every configuration's grandchild (the non-extreme part after
removing E's rows) to be tame. A non-extreme vertex a loses Δ_a ≤ k edges, so *all* configurations have tame
grandchildren iff k ≤ η·λm, the TAME-λ bulk tolerance.
- For k ≤ ηλm everything above is rigorous: the cost is e^{O(kK)} and the probability is ≤ e^{−kλm·h/2}.
- For k > ηλm, clustered configurations (many extremes sharing neighbours) give non-tame grandchildren, where
  SWAP (via Theorem 1.4) is unavailable. Such nodes have probability ≤ e^{−η(λm)²h/2}, so a fallback costing
  ≤ e^{η(λm)²h/4} would suffice. *None is available:*
  - (i) BASE costs 8^m, and m ≫ (λm)² when σ < ½. **Fails.**
  - (ii) Brute-force rows cost e^{kKλm·log(1/λ)}. **Fails** (log factor).
  - (iii) An ENT one-sided envelope N(c) ≤ M_β(c) loses the local-CLT factor G ≈ (2πλm)^{−m/2}. **Fails.**
  - (iv) Recursive batching of the extremes needs SWAP at nodes that still carry extremes. **Not available.**
  - (v) Widening the tameness band to [ε′, K′] only moves the problem: low-severe extremes still have rate
    h(ε′) ≤ 1.
- *What would close it:*
  - (α) A one-sided curvature bound: N(c + Δ)/N(c) ≤ e^{−β·Δ + O(‖Δ‖₁/(λm))} for *all* Δ, including those leading to
    non-tame c + Δ. That is a log-concavity-type upper bound for degree-sequence counts; is something like it
    known?
  - (β) Isaev–McKay-type asymptotics allowing a few vertices of very different degree (hosts or sequences with
    o(1)-fraction outliers of unbounded β-offset). Theorem 1.2's hypotheses require |β_j − β_k| ≤ C.
  - (γ) Choose σ ≥ ½, so that 8^m ≤ e^{η(λm)²h/4} once λm ≥ Cm^{1/2}. Then the hand-off must happen at
    D ≈ m^{1/2}, beyond McKay–Wormald's/AGW's Δ⁴ = O(M) (D ≲ m^{1/3}). It would need an exact sampler for
    near-regular sequences with D ≈ m^{1/2+}, with computable per-graph probability. That is PC-b/PC-c-type
    territory for *degree sequences*, which is not done.
- *Dense case unaffected.* For λ constant, (λm)² = Θ(m²) ≫ m, so BASE is a valid fallback; Theorem DENSE stands as
  assembled.

**Where the full range stands.**
- Route 4′ plus hand-off covers d ≥ n^α *except* for this rare-event gap, which is relevant when the residual
  density at the end, λm ≈ m^σ with σ < ½, is too small for BASE to be a fallback.
- Two concrete ways out: (α) a one-sided log-concavity bound, or (γ) an exact sampler for near-regular degree
  sequences up to D ≈ m^{1/2+ε}.

## 98. Closing the sparse-end gap by design: three bands, immediate exposure, and a fallback with small excess (iteration 98)

**Idea.** §97's gap came from nodes with *many severe* extreme vertices, where the SWAP envelope fails. Avoid them:
expose a vertex *as soon as* it leaves an inner band, while the node is still tame. Then a vertex can become severe
only if many vertices left the inner band almost simultaneously, which is a Θ((λm)²)-rate event. At such nodes, fall
back to an exact sampler whose excess U/N is only e^{O((λm)³/m)} (sparse) or which costs 8^m (dense).

**Bands** (ratio r_j := d_j/(λ(m − 1)); constants 0 < ε < 1 < K):
- *inner* [ε, K]; *outer* [ε/2, ε) ∪ (K, 2K]; *formula band* [ε/4, 4K]. Theorem 1.2 and 1.4 are applied with the
  tameness constant C for the formula band (TAME-λ).
- *severe:* outside [ε/2, 2K].

**Algorithm, sparse end** (in addition to §80/§95 and the hand-off of §96):
1. If some vertex is outside the inner band and none is severe, the node is formula-valid. Expose next the
   out-of-band vertex with the most extreme ratio. Its row is drawn by the ordinary SAR-BF step: the TILT bound
   holds because all children are formula-valid.
   - Declare these nodes *implicit* (U = exact sum of children's U) if some child can be a fallback node. Their
     envelopes come from SWAP on formula-valid children (§95).
2. If some vertex is severe, or more than δm vertices are outliers (Z2), **fall back**:
   - *dense side* (λ ≥ λ₀ := c/(2K⁴)): exact counting (BASE), cost 8^m;
   - *sparse side* (λ < λ₀): hand off to the McKay–Wormald-type sampler with U(v) = 1/c_v (CPROB). Since
     Δ ≤ 2Kλm + 1, its excess is 1/P_succ ≤ e^{O(Δ⁴/M)} = e^{O(K⁴(λm)³/m)} (AGW Lemma 16-type bound; Lemma 16's
     side conditions M₂ ≥ M and 22Δ³ < M₂ hold for λ < λ₀).

**Lemma QUEUE (proved; deterministic).** Under rule 1, if a vertex v becomes severe at stage m, then at some stage
m′ ∈ [m, m + T] with T := ⌊(ε/2)λ(m − 2)/(1 + 4Kλ)⌋, at least T/2 vertices have ratio outside [3ε/2, 2K/3].
- *Proof.*
  1. A vertex's ratio changes per step by ≤ (1 + 4Kλ)/(λ(m − 2)): the degree moves by ≤ 1, and λ(m − 1) by λ.
  2. Leaving the inner band (ratio < ε) and reaching severe (ratio < ε/2) takes ≥ T steps. During them v is out of
     band but not exposed, so at every one of those steps a *more extreme* out-of-band vertex is exposed instead.
  3. Those T vertices were either out of band at the start of the window, or entered it during the window. A
     vertex that enters within T steps had ratio < ε + T(1 + 4Kλ)/(λ(m − 2)) ≤ 3ε/2 at the start of the window.
  4. So at the window's start ≥ T vertices have ratio < 3ε/2 (or symmetrically > 2K/3). ∎
- *Probability.* By KFOLD-λ (§97) with threshold 3ε/2, a union over the window's start stage, and C(m, T/2) sets:
  P(a fallback is triggered by a severe vertex at stage m) ≤ n·C(m, T/2)(C′√n·e^{−λm·h(3ε/2)})^{T/2} = e^{−Θ((λm)²)},
  since T = Θ(λm) and λm ≫ log n.
- Z2-triggered fallbacks have probability e^{−Θ(δη₀²λm²)} by JOINT-λ (below).

**The races.**
- *Sparse side:* the excess is e^{O(K⁴(λm)³/m)} against the probability e^{−Θ((λm)²)} and e^{−Θ(δη₀²λm²)}. Both are won
  when λ < λ₀, since (λm)³/m = λ·(λm)² ≪ (λm)² and λ³m² ≪ λm².
- *Dense side:* 8^m against e^{−Θ(λ²m²)}. Won for m ≥ C/λ₀², and the BASE cutoff handles smaller m.
- *How the excess enters.* Fallback nodes have U = N·(excess). Their ancestors up to the nearest explicit node are
  implicit (exact sums), so for an explicit ancestor u, U(child) ≤ (1 + c_pm^{−p})²N(child)K·(1 + E_unif[excess·1{fallback}]).
  The last factor is ≤ 1 + e^{−Θ((λm)²)}, which is absorbed into the K_m slack. This is a uniform-measure estimate via
  VISIT, and rigorous with existence-form constants.

**JOINT-λ (written; as D6 of dense_theorem.md with λ-scaling).**
- At stage s = m/c₁ the residual is typical with probability ≥ 1 − 2s·e^{−2η₁²λs}. The Hoeffding bound for row-wise
  deviations of order λm uses the Bernstein form, variance ≈ λ.
- The comparison factor is P_β(deg = y)^{−1} ≤ e^{(s/2)log(Cλs) + O(1/λ)}, using |Σκ| = O(n^{1−σ}) ≍ O(1/λ) from Isaev–McKay
  Lemma 3.5.
- The independent-model bound is ≤ 4·2^m·e^{−cδη₀²λm²} (Bernstein with variance λ per Bernoulli).
- Since λm² ≫ m log m + 1/λ when λm ≫ log m and (λm)² ≫ 1, P(Z2 at m) ≤ e^{−cδη₀²λm²/2}. ∎ (Write-out as D6, with
  Bernstein in place of Hoeffding.)

**Effect on §97's gap.** Closed by design: the SWAP envelope is only ever needed at formula-valid nodes, and nodes
with many severe vertices are never processed by a super-step. They are fallback nodes, reached with probability
e^{−Θ((λm)²)}, whose excess or cost is smaller.

**Remaining for the full range (Theorem FULL):**
- (a) write-ups: JOINT-λ in full (Bernstein); the fallback sampler's success bound P_succ ≥ c·e^{−O(Δ⁴/M)} for
  sequences with Δ ≤ 2Kλm, from McKay–Wormald 1990 or AGW Lemmas 8 and 16 (*literature, to be checked: whether
  Lemma 8's initial-set survival holds without Δ⁴ = O(M)*);
- (b) the assembled Theorem FULL document;
- (c) independent verification;
- (d) literature dependencies: Isaev–McKay Theorems 1.2 and 1.4, Huber's factory, the McKay–Wormald/AGW
  success bounds.

## 99. FALLBACK-SUCC: a booster-free switching sampler with excess e^{O(D)} at the sparse fallback levels (iteration 100)

**Where it is needed.** In SAR-FULL (full_theorem.md), sampler fallbacks are used only on the sparse side (λ < λ₀) at
levels with D := λ(m − 1) < C√m. There a QUEUE-type fallback has probability ≤ e^{−c₀D²} (§98). Z2-type fallbacks use
BASE, since their rate δη₀²Dm ≫ m. So it suffices to give an exact sampler with *computable* per-graph probability
(for HANDOFF) and excess 1/P_succ ≤ e^{o(D²)} on degree sequences y with Δ ≤ K₁D, D ≤ C√m, m ≥ m₁.

**Sampler FB(y)** (M := Σy, M₂ := Σ y_u(y_u − 1), j := the number of double edges).
1. Draw a uniform pairing P. Restart unless (no loops) ∧ (no edge of multiplicity ≥ 3) ∧ (j ≤ J), where
   J := ⌈M₂²/M²⌉ + ⌈log m⌉.
2. While j > 0, perform one *d-switching* with f- and b-rejection:
   - Choose uniformly one of f̄_j := 4j·M² slots: a double {u, v} (j ways), which of its pairs is first (2),
     the orientation (2), and two ordered oriented pairs (p₅, p₆), (p₇, p₈) (M² ways).
   - The slot is valid iff u, v, v(p₅), v(p₆), v(p₇), v(p₈) are distinct, both further pairs are single edges, and
     none of the new edges u v(p₅), u v(p₇), v v(p₆), v v(p₈) is present. If invalid, restart (f-rejection).
   - Switch: {p₁p₂, p₃p₄, p₅p₆, p₇p₈} → {p₁p₅, p₃p₇, p₂p₆, p₄p₈}. This lands in stratum j − 1.
   - Accept with probability b̲_{j−1}/b(P′), where b(P′) is the number of inverse switchings and
     b̲_{j−1} := M₂² − Σ_u[y_u]₂² − 3MΔ⁴ − 4MΔ³ − 24(j − 1)ΔM₂ (explicit; Lemma FB-B). Otherwise restart.
3. Output the graph.

By Lemma CPROB (§96) every simple graph is output in one run with probability
c_y = (Π y_u!)·σ(0), where σ(J) = 1/(M − 1)!!, σ(i) = 1/(M − 1)!! + σ(i + 1)·b̲_i/f̄_{i+1}. This is *computable*.

**Lemma FB-B (proved).** For every pairing P′ with no loops, no multiplicity ≥ 3 and j′ doubles,
b̲_{j′} ≤ b(P′) ≤ M₂².
- *Proof.*
  1. An inverse switching is a tuple (u ≠ v; ordered pair of points at u; ordered pair at v) whose partners
     w₁, w₃ (at u) and w₂, w₄ (at v) satisfy: (a) u, v, w₁, …, w₄ distinct; (b) uw₁, uw₃, vw₂, vw₄ single edges;
     (c) w₁w₂ and w₃w₄ non-adjacent; (d) uv non-adjacent.
  2. All tuples number T = Σ_{u≠v}[y_u]₂[y_v]₂ = M₂² − Σ_u[y_u]₂² ≤ M₂².
  3. Subtract crude counts of the violations:
     - (d): ≤ MΔ⁴ (an oriented pair u → v, then ≤ Δ⁴ choices of points);
     - w₁ = w₂, w₁ = w₄, w₃ = w₂ or w₃ = w₄: ≤ 4MΔ³ (an oriented pair u → w₁, a second point at u, a pair from w₁ to v, a
       second point at v);
     - w₁ = w₃, or a double at u or v among the chosen pairs: ≤ 24j′ΔM₂ (choose the double, ≤ 4j′ ways per
       endpoint, one further point ≤ Δ, and the pair at the other vertex ≤ M₂);
     - (c): ≤ 2MΔ⁴ (a 4-path).
  4. Hence b ≥ T − 3MΔ⁴ − 4MΔ³ − 24j′ΔM₂. ∎

**Lemma FB-F (proved).** For P in stratum j, f(P) ≥ 4j·(M² − 12ΔM·Δ − 8jM), so 1 − f/f̄_j ≤ (12Δ² + 8j)/M.
- *Proof.* Exclude ordered oriented choices that: touch u or v (≤ 4ΔM per further pair); share a vertex (≤ 4ΔM); are
  half of a double (≤ 4jM per pair); or create an existing edge (≤ Δ² per pair times M). ∎

*Check:* experiments/fb_bounds_check.py computes b(P′) and f(P) exactly from their definitions on 18 random pairings
(no loops, multiplicity ≤ 2) with (n, D) = (40, 4), (60, 5), (80, 6) and degrees D ± 1. Both bounds hold, with min slack
351048 (b) and 157320 (f) (results/fb_bounds_check.txt).

**Per-run loss in phase 2 (proved).** With y_u ≤ K₁D and M ≈ mD, M₂ ≥ (1 − o(1))mD² (bulk near D):
- 1 − b̲/b ≤ (Σ[y]₂² + 3MΔ⁴ + 4MΔ³ + 24JΔM₂)/b̲ = O(K₁⁴D/m + K₁D³/(mD²)·D) = O(K₁⁴D/m), using J = O(D²).
- 1 − f/f̄ = O(K₁²D/m + D²/(mD)) = O(K₁²D/m).
- There are ≤ J = O(D²) steps, so P(no f/b rejection | start in A) ≥ exp(−O(K₁⁴D³/m)).

**Lemma FB-INIT (standard; switching-ratio argument, written in outline).** For a uniform pairing,
P(no loops ∧ no multiplicity ≥ 3 ∧ j ≤ J) ≥ ½·exp(−(1 + o(1))(λ₁ + E₃)),
with λ₁ := M₂/(2M) (the loop rate) and E₃ := M₂³/(6M³)·(1 + o(1)) (the triple-edge rate).
- *Outline.* Use the standard class-ratio bounds for the configuration model (McKay–Wormald-type switchings: one
  loop or triple removed against one created). They give |C_{ℓ+1}|/|C_ℓ| ≤ λ₁(1 + o(1))/(ℓ + 1) and the analogue for
  triples, hence P(L = 0, T₃ = 0) ≥ exp(−(1 + o(1))(λ₁ + E₃)). Quadruples have E ≤ M₂⁴/M⁴·/m = O(D⁴/m²) = O(1), with the
  same treatment. Markov gives P(j > J) ≤ ½, conditionally on the rest, via the same ratio method.
- This is the classical McKay (1985) / McKay–Wormald (1991) argument, not rewritten here.

**Conclusion (FALLBACK-SUCC).** P_succ(y) ≥ ½·exp(−(1 + o(1))(λ₁ + E₃) − O(K₁⁴D³/m)). Since λ₁ ≤ K₁D/2 and
E₃ ≤ K₁³D³/(6m) ≤ K₁³C²D/6 (using D ≤ C√m), and D³/m ≤ C²D, **the excess is e^{O(D)} = e^{o(D²)}.** It beats the fallback
probability e^{−c₀D²} for D ≥ D₀(c₀, K₁, C). Below D₀ the level is within BASE range, since D ≥ 2Bm^{1/8} forces m bounded.

**Effect on Theorem FULL.** Soft spot 2 is resolved down to Lemma FB-INIT, which is a classical
configuration-model estimate written only in outline here. It no longer depends on AGW Lemma 8 or 16, because
FB's own f̄ and b̲ are explicit and proved valid (FB-B, FB-F).

## 100. JOINT-λ by row-exposure domination; the comparison route fails in the sparse range (iteration 101)

**Failed attempt (recorded).** §98 outlined JOINT-λ via the comparison principle (§89):
P(A | prefix at stage s) ≤ P_β(A)/P_β(deg = y_s).
- The denominator costs e^{(s/2)log(Cλs) + O(s^{1−σ})}. Typicality at stage s needs λs ≳ m/η₁², and the event's rate is
  only ≈ δη₀²λm².
- So the comparison needs λ²m ≫ log(…). For d < √n (λ²m ≤ d²/n < 1) this **fails**; at the root (s = n) it needs
  m ≫ n√(log n/d) > n.
- The comparison principle is therefore unusable for sparse λ.

**JOINT-λ (proved, given TILT, i.e. given Isaev–McKay Theorem 1.4).** Fix a stage m above the BASE cutoff, with
D := λ(m − 1). Let A be the event that at least δm vertices j ∈ R_m have |y_j − D| > η₀D. (Define Z2 relative to D rather
than to the residual mean; TAME-λ then applies with d̄_B within η₀D of D.) Then
  P(A) ≤ 2^{m+1}·exp(−δm·[η₀²D/600 − K₃ − log(C√(λn))]),
which is ≤ e^{−δη₀²Dm/1200} once D ≥ D₁(δ, η₀, K₃) log n.
- *Proof.*
  1. *Reduction.* A implies that for some J ⊆ R_m with |J| = δm/2 and a sign ±, Σ_{j∈J}±(y_j − D) ≥ |J|η₀D. There are
     ≤ 2^{m+1} choices of (J, ±).
  2. *Exposure.* Fix (J, +). Expose the rows of the vertices of J at the *root* (residual exactly d-regular on n
     vertices), one at a time. When row j is exposed, its edges to earlier J-vertices are already fixed. Its new
     elements in later J-vertices contribute weight 2 to S := Σ_{j∈J}y_j = 2e(J) + e(J, R_m ∖ J), and its new elements
     in R_m ∖ J contribute weight 1. So S = Σ_j X_j, with X_j a weighted count of row j's new elements.
  3. *Domination.* After i ≤ δm/2 ≤ δn exposures the node is tame (TAME-λ with outlier fraction ≤ δ). By TILT (§94), the
     conditional law of row j is ≤ e^{K₃}·q_j pointwise, where q_j is the β*-conditional-Bernoulli law. Since
     e^{θX_j} ≥ 0, E[e^{θX_j} | past] ≤ e^{K₃}E_{q_j}[e^{θX_j}].
  4. *Conditional Bernoulli to product.* E_{q_j}[·] ≤ E_{product}[·]/P_product(|row| = y) ≤ C√(λn)·E_{product}[·], since
     the size probability is ≥ (C√(λn))^{−1} by the local limit for a Poisson-binomial with variance ≈ λn.
     Under the product law the elements are independent Bernoulli(p) with p ∈ λ(1 ± O(η₁)): the node is
     near-regular, with β-spread O(η₁) by LIP-type bounds.
  5. *Chernoff.* Multiplying over j, E[e^{θ(S − ES_prod)}] ≤ (e^{K₃}C√(λn))^{|J|}·exp(Σ p(e^{wθ} − 1 − wθ)), with
     |ES_prod − |J|D| ≤ |J|η₀D/2 for η₁ ≪ η₀. The variance proxy is V ≤ 4|J|mλ(1 + O(η₁)). Bernstein's form, with
     t = |J|η₀D/2 and θ = t/(V + 2t/3), gives exp(−t²/(2(V + 2t/3))) ≤ exp(−|J|η₀²D/300).
  6. *Union.* Combine with the prefactor (e^{K₃}C√(λn))^{|J|} and |J| = δm/2, then take the union over (J, ±). ∎
- *Use.* Z2 has rate Θ(δη₀²D·m) ≫ m·ln 8 when D ≥ D₂, so BASE is a valid Z2 fallback at every level above the BASE
  cutoff, in the dense and the sparse range alike. *This also replaces the comparison-based D6 of
  dense_theorem.md*, which stays valid there because λ is constant.
- The same row-domination technique is what KFOLD/KFOLD-λ use (§90, §97), so the whole rare-event analysis now
  runs through TILT and Theorem 1.4 only.

**Status of FULL's soft spot 1.** Resolved: JOINT-λ is now proved given Theorem 1.4.

## 101. FB-INIT proved via the lopsided Local Lemma for random matchings (Lu–Székely) (iteration 102)

**Source** (agent read of arXiv:0905.3983v4, L. Lu and L. A. Székely, *A new asymptotic enumeration technique: the
Lovász Local Lemma*; the HTML parts used were read verbatim).
- *Negative dependency graph (eq. 1):* Pr(A_i | ∧_{j∈S}Ā_j) ≤ Pr(A_i) for all i and S ⊆ non-neighbours of i;
  equivalently (eq. 2) Pr(∧_{j∈S}Ā_j | A_i) ≤ Pr(∧_{j∈S}Ā_j).
- *Lemma 1 (lopsided LLL):* if Pr(A_i) ≤ x_iΠ_{ij∈E}(1 − x_j), then Pr(∧Ā_i) ≥ Π(1 − x_i).
- *Theorem 1 (ε-form):* suppose 0 < ε < ¼, Pr(A_i) < ε and Σ_{j~i}(Pr(A_j) + 2Pr(A_j)²) < ε for all i. Then
  (i) Pr(∧_{i∈S}Ā_i | ∧_{j∈T}Ā_j) ≥ Π_{i∈S}(1 − Pr(A_i)y(ε)) for disjoint S, T; and
  (ii) Pr(∧Ā_i) ≥ exp(−Σ_iPr(A_i)y(ε) − Σ_iPr(A_i)²y(ε)²), where 1 ≤ y(ε) ≤ 2 and y(ε) → 1 as ε → 0.
- *Theorem 3:* for any collection ℳ of matchings in K_N, the conflict graph (M₁ ~ M₂ iff M₁ ∪ M₂ is not a matching)
  is a negative dependency graph for the canonical events A_M = {random perfect matching ⊇ M}.

**Lemma FB-INIT (proved, given the above).** Let y be a degree sequence with Δ ≤ K₁D, M = Σy ≍ mD, D ≤ C√m and m ≥ m₁.
For a uniform pairing (a uniform perfect matching of K_M), let A′ := {no loop} ∧ {no edge of multiplicity ≥ 3}, and
A := A′ ∧ {j ≤ J} with J := ⌈M₂²/M²⌉ + ⌈log m⌉. Then
  P(A′) ≥ exp(−(1 + o(1))(λ₁ + E₃) − o(1)), P(A) ≥ (¾ − o(1))·P(A′),
where λ₁ := Σ_vC(y_v, 2)/(M − 1) and E₃ := Σ_{u<v}C(y_u, 3)C(y_v, 3)·3!/((M − 1)(M − 3)(M − 5)).
- *Proof.*
  1. *Bad events.* The bad events are canonical:
     - L_{a,b} = {{a, b} ∈ P} for two points of the same vertex;
     - T_{u,v,σ} = {three given pairs between points of u and of v ∈ P}, one for each choice of 3 points at u, 3 at v
       and a bijection.
     A′ = ∧(complements). Σ Pr(L) = λ₁ and Σ Pr(T) = E₃.
  2. *Conflict sums.* A conflicting event must use one of the ≤ 6 points of the given event with a different partner.
     - Through a fixed point a of vertex w: Σ Pr(loops through a) ≤ (y_w − 1)/(M − 1) ≤ K₁D/(M − 1) = O(1/m).
     - Σ Pr(triples through a) ≤ C(y_w − 1, 2)·Σ_xC(y_x, 3)·3!/((M − 1)(M − 3)(M − 5)) = O(D²·mD³/(mD)³) = O(D²/m²) = O(C²/m).
     - So Σ_{j~i}(Pr(A_j) + 2Pr(A_j)²) ≤ ε_m = O(1/m) for every bad event i. Also Pr(A_i) ≤ 1/(M − 1).
  3. *Lower bound.* Theorem 1(ii) with ε = ε_m gives P(A′) ≥ exp(−y(ε_m)(λ₁ + E₃) − O((λ₁ + E₃)/M)). Here y(ε_m) = 1 + O(1/m),
     and λ₁ + E₃ = O(D + D³/m) = O(D).
  4. *Doubles.* For a canonical double event B (two given pairs between u and v), negative dependency (eq. 2,
     applied with B added to the family and S = the bad events not conflicting with B) gives
     Pr(∧_{i≁B}Ā_i | B) ≤ Pr(∧_{i≁B}Ā_i). Theorem 1(i) with S = {i ~ B} and T = {i ≁ B} gives
     Pr(A′) ≥ Pr(∧_{i≁B}Ā_i)·Π_{i~B}(1 − Pr(A_i)y). So
     Pr(B | A′) ≤ Pr(B)/Π_{i~B}(1 − Pr(A_i)y) ≤ Pr(B)(1 + O(1/m)).
  5. *Markov.* Summing over all B: E[j | A′] ≤ E[#pairs of parallel pairs | A′] ≤ (1 + O(1/m))μ₂, with
     μ₂ := Σ_{u<v}C(y_u, 2)C(y_v, 2)·2/((M − 1)(M − 3)) ≤ M₂²/(4(M − 1)(M − 3)). So J ≥ 4μ₂(1 − O(1/M)) + log m, and Markov gives
     P(j > J | A′) ≤ ¼ + o(1). ∎
- *Consequence.* λ₁ ≤ K₁D/2 + o(1) and E₃ ≤ K₁⁶D³/(6m)(1 + o(1)) = O(D) for D ≤ C√m. With FB-B, FB-F and the phase-2 loss (§99),
  P_succ(FB) ≥ (¾ − o(1))·exp(−O(D)), and **FALLBACK-SUCC is fully proved, given Lu–Székely Theorems 1 and 3.**
- *Remark.* Lu–Székely themselves derive the simple-graph probability e^{−(d−1)/2−(d−1)²/4} for d = o(n^{1/3}) this way.
  Here only the loop and ≥3-multiplicity events are excluded, whose conflict sums stay O(1/m) up to D ≤ C√m. Doubles
  are handled by switching.

## 102. Lemma FB-L (loops phase) and the hand-off sampler FB′ with constant success at Δ⁴ = o(M) (iteration 103)

**Why it is needed.** The hand-off (§91, §96) runs on every attempt, so it needs P_succ ≥ 1/Γ, a constant. FB rejects
loops, which costs e^{−λ₁} ≈ e^{−D/2}; at the hand-off level D ≈ 2Bm^{1/8} that is superpolynomial. So loops must be
*switched*, not rejected.

**Loops phase.** States: each vertex has ≤ 1 loop pair, non-loop multiplicity ≤ 2, ℓ loops, j doubles.
- *l-switching:* choose one of f̄_ℓ := 2ℓM² slots: a loop (p₁, p₂) at v (ℓ loops, 2 orientations) and two ordered
  oriented pairs (p₃, p₄), (p₅, p₆) (M² ways).
- *Validity:* v, w₃, w₄, w₅, w₆ are distinct (w = the vertex of a point); (p₃, p₄) and (p₅, p₆) are single non-loop
  edges; v w₃, v w₅ and w₄ w₆ are not edges.
- *Result:* replace {p₁p₂, p₃p₄, p₅p₆} by {p₁p₃, p₂p₅, p₄p₆}. Loops ℓ → ℓ − 1, doubles unchanged, no multiplicity ≥ 3
  created.
- *Rejections:* f-rejection on an invalid slot; b-rejection with probability b̲_L(ℓ − 1, j)/b(P′).

**Lemma FB-L (proved; crude counting, as in FB-B and FB-F).** With Δ the maximum degree, on these states:
- f(P) ≥ 2ℓ(M² − M(3Δ² + 8Δ + 4ℓ + 8j)), and f(P) ≤ f̄_ℓ.
- For P′ with ℓ′ = ℓ − 1 loops and j doubles:
  M₂M ≥ b(P′) ≥ (M₂ − ℓ′Δ²)M − 4jM − 4jΔM − 6ΔM₂ − 2ℓ′M₂ − 4jM₂ − 2Δ²M₂ =: b̲_L(ℓ′, j).
  Here b(P′) counts tuples: a loop-free v; ordered distinct points p₁, p₂ at v whose partners lie at distinct w₃, w₅
  with v w₃, v w₅ single; an oriented single non-loop pair (p₄, p₆) avoiding {v, w₃, w₅}, with w₃w₄ and w₅w₆ absent.
  These are in bijection with forward switchings into P′.
- *Proof.* Each excluded configuration is counted crudely as in §99:
  - a further pair touching v, or the two further pairs touching each other: ≤ 8ΔM;
  - a loop or a double chosen as a further pair: ≤ (4ℓ + 8j)M;
  - a new edge already present: ≤ 3Δ²M.
  The inverse bounds subtract the loop-bearing v's (≤ ℓ′Δ²·M), partners equal or doubled (≤ 4jM + 4jΔM), and a pair
  (p₄, p₆) that is bad (touching, ≤ 6ΔM₂; a loop, ≤ 2ℓ′M₂; a double, ≤ 4jM₂; an edge to w₃ or w₅, ≤ 2Δ²M₂). ∎
- *Check:* experiments/fbl_bounds_check.py computes f and b exactly from the definitions on 16 random pairings
  ((n, D) = (40, 4), (60, 5), degrees D ± 1). All three inequalities hold, with min slack 24568, 26940 and 24084
  (results/fbl_bounds_check.txt).
- *Per-step loss:* 1 − f/f̄ and 1 − b̲/b̄ are O(Δ²/M + (ℓ + j)/M) = O(K₁²D/m).

**Sampler FB′** (the hand-off sampler).
1. Draw a uniform pairing. Restart unless: no vertex has ≥ 2 loop pairs, no non-loop multiplicity ≥ 3,
   ℓ ≤ L₀ := ⌈4λ₁⌉ + ⌈log m⌉, and j ≤ J.
2. Loops phase (FB-L) down to ℓ = 0.
3. Doubles phase (FB, §99) down to j = 0.
4. Output.

The strata (ℓ, j) form a DAG, so CPROB (§96) gives the computable per-graph probability, through the 2-D recursion
σ(ℓ − 1, j) ∋ σ(ℓ, j)·b̲_L/f̄_L and σ(0, j − 1) ∋ σ(0, j)·b̲_D/f̄_D.

**Lemma FB′-SUCC (proved, given Lu–Székely).** If Δ ≤ K₁D, M ≍ mD and D³/m → 0, then P_succ(FB′) ≥ ½ − o(1).
- *Proof.*
  1. *Initial set.* The bad canonical events (two loops at one vertex; three parallel pairs) have total probability
     O(D²/m + D³/m) = o(1) and conflict sums O(1/m). Lu–Székely Theorem 1(ii) gives probability 1 − o(1) of avoiding
     them.
  2. *Markov.* Conditionally (via Theorem 1(i) and negative dependency, as in §101), E[ℓ | ·] ≤ (1 + o(1))λ₁ and
     E[j | ·] ≤ (1 + o(1))μ₂, so P(ℓ > L₀ or j > J | ·) ≤ ¼ + ¼ + o(1).
  3. *Phases.* The loops phase has ≤ L₀ = O(D) steps, each losing O(D/m). The doubles phase has ≤ J = O(D²) steps,
     each losing O(D/m). The total loss is O(D²/m + D³/m) = o(1). ∎
- At the hand-off level D ≈ 2Bm^{1/8}, D³/m = O(m^{−5/8}) → 0. So **P_succ ≥ 1/Γ with Γ = 3** (for m ≥ m₁), proved.
  F10(2) of full_theorem.md is resolved without relying on the AGW or McKay–Wormald bounds.

## 103. Review of FULL's rare-event bounds: exposing at the root gives √n prefactors that fail at low levels; fix by exposing at stage s = min(n, Cm/λ) (iteration 104)

**Issue found (self-review).** KFOLD-λ (§97), QUEUE's probability bound (§98) and JOINT-λ (§100) expose the rows of
the relevant vertices at the *root*. Each row then carries a prefactor C√(λn), from the conditional-Bernoulli to
product step.
- At low levels the per-vertex rate is only e^{−λm·h}, and λm may be as small as ≈ 2Bm^{1/8}, or ≈ λC log n near the
  BASE cutoff.
- There C√n·e^{−λm·h} is not small, so the bounds as written **fail** when λm ≲ log n. That happens, e.g., when λ → 0
  slowly (λ = 1/log n) or near m ≈ C log n.
- Concretely: BASE fallbacks at levels m ∈ [C log n, K log² n] need probability ≤ 8^{−m}, but the root-exposure bound
  for QUEUE events is e^{−c₀D² + O(D log n)}, which is not small enough when D ≲ log n.

**Fix (proved; a modification of the three proofs).** Expose the rows at stage s := min(n, ⌈Lm/λ⌉), with L a large
constant, instead of at the root.
1. *Typicality at stage s* (all residual degrees within η₁λs of λ(s − 1)) fails with probability
   ≤ 2s·exp(−η₁²λ(s − 1)/3), by HYP and the multiplicative Chernoff bound for the hypergeometric distribution. With
   s = Lm/λ this is ≤ 2s·e^{−η₁²Lm/3} ≤ 8^{−m}e^{−2m}/n, for L ≥ 3(ln 8 + 3)/η₁² and m ≥ log n. At s = n it is 0, because
   the root is regular.
2. *On typicality*, the stage-s residual is near-regular and hence tame (TAME-λ). Removing ≤ δs rows keeps it tame,
   so TILT domination applies to each exposed row, exactly as before. The prefactor per row becomes
   C√(λs) ≤ C√(Lm), polynomial in m rather than in n.
3. *The bounds become:*
   - KFOLD-λ: P(k given vertices extreme at stage m) ≤ P(¬Typ_s) + (C√(Lm)·e^{−λm·h})^k;
   - QUEUE: ≤ n·[P(¬Typ_s) + C(m, T/2)(C√(Lm)e^{−λm·h(3ε/2)})^{T/2}] ≤ 8^{−m}e^{−m} + e^{−Θ((λm)²) + O(λm log m)};
   - JOINT-λ: ≤ P(¬Typ_s) + 2^{m+1}exp(−δm[η₀²D/600 − K₃ − log(C√(Lm))]).
   Since λm ≥ 2Bm^{1/8} ≫ log m for m ≥ m₁, every exponent is dominated by its leading term.
4. *The races* (cost × probability):
   - BASE fallbacks: 8^m·(8^{−m}e^{−m} + e^{−Θ(D²)}) with D ≥ C√m, which is o(1/n);
   - FB fallbacks: e^{O(D)}·(8^{−m}e^{−m} + e^{−Θ(D²)}), which is o(1/n);
   - implicit steps with k ≤ ηλm extremes: e^{O(kK)}·(8^{−m}e^{−m} + (C√(Lm)e^{−λmh})^k), which is o(1/n) summed over k.
   ∎

**Remaining caveat.** The argument needs λm ≫ log m at all levels between BASE and the hand-off. That holds:
λm ≥ 2Bm^{σ} with σ = 1/8 at levels above the hand-off, and m ≥ m₁. Below the hand-off the remaining graph is produced
by FB′ in one run, with no rare-event analysis needed. Below m₀ = C log n, BASE is exact.

## 104. First line-by-line check of full_proof.md: three gaps, their fixes, and the simplified algorithm (iteration 111)

I read full_proof.md Parts I–V against each other. Three substantive gaps and several small errors were found. Each is
fixed in full_proof.md (Parts I.7, II.4, III, IV and V were rewritten). The reasons are recorded here.

**Gap 1 (exactness): superadditivity near FB-fallback nodes was not proved; the claimed bound is false.**
- *Old design.* FB-fallback nodes (severe nodes with D < C_*√m) were HAND-OFF nodes with U = 1/c. That is an excess
  U/N = 1/P_succ = e^{Θ(D)}. To absorb it, nodes with a possible fallback child were *implicit* (U := Σ children). Old V.3(ii)
  then asserted, for every implicit child c of an explicit node, ξ_c ≤ E_unif[excess − 1 | c] ≤ e^{−c₀D²/4}, "because
  fallback descendants within the O(1) implicit horizon are QUEUE-rare".
- *Why it fails.* QUEUE bounds the *unconditional* probability of reaching a near-severe node. Superadditivity at an
  explicit node needs the *conditional* expected excess given that node. An implicit c has, by definition, a possible
  FALLBACK child. Example: a non-exposed vertex at ratio ε/2 + 1/(2D), which turns severe if it is adjacent to the
  exposed vertex, with probability ≈ λ_{exposed,j} ≈ λε. Then ξ_c ≳ λε·e^{C_FB D} ≫ 1, and the explicit parent's
  Σ U(child) can exceed U(parent).
- *Enlarging the implicit region does not help.* With every OUT-OF-BAND node implicit, a TAME parent can have εD/8 vertices
  sitting at ratio ε. Given that parent, a long queue, and with it a severe descendant, has probability that is not
  e^{−Ω(D²)}.
- *Fix: Lemma LEAF-COIN* (full_proof.md I.7).
  - Give every FALLBACK node U := N (never computed).
  - On arrival, repeat FB until it succeeds; this outputs a uniform completion.
  - In the parent's SAR-BF step, the base coin for an FB-fallback child S is one FB run (probability c_S·N(child_S)) AND a
    computable coin of probability 1/(c_S·q(S)·U(v)·B̃). Its probability is exactly w(S)/B̃.
  - This needs B̃ ≥ w(S)/P_succ(child_S) ≤ B*e^{C′_FB D}, an envelope paid only at nodes that may have an FB-fallback child,
    which are QUEUE-rare (unconditionally, which is now all that is needed).
  - Since no U exceeds ΓK′N, implicit nodes are no longer needed at all, and neither is the (1 + e^{−k^{1/4}}) factor in K_m
    or the constant B′.
- *Executable check.* experiments/leafcoin_toy.py and test_sar_leafcoin_uniform. Terminal nodes at residual size ≤ 4 have
  U = N (never used by the sampler); the parent step uses one FB run AND a coin; FB repeats on arrival.
  - (3)^6: labelled p = 0.80, triangles p = 0.048, acceptance 0.2107 vs N/U(root) = 0.2100.
  - (2)^7: labelled p = 0.35, acceptance 0.408 vs 0.417.
  - Exact rational superadditivity holds at all 11 and 76 non-terminal nodes.

**Gap 2 (tameness in the dense range): the bands allowed full rows.**
- The formula band was "ratio r_j = y_j/D ∈ [ε/4, 4K]". At λ = ½ and K ≥ 2, 4K·D ≥ m − 1, so the band contains y_j = m − 1. That
  is a vertex adjacent to all others: β*_j = +∞, not tame. TAME-λ's β̂_j = logit(y_j/|B|) − b is then undefined.
  (TAME-λ's stated spread bound |logit(ε′/2)| + |logit(1 − ε′/2)| + 2 was a leftover of the dense-only Lemma TAME, whose
  band was in units of m.)
- *Fix.* Two-sided bands: add the co-degree ratio r̄_j := (m − 1 − y_j)/((1 − λ)(m − 1)) and require r̄_j ≥ ε (inner band),
  ≥ ε/2 (not severe) and ≥ ε/4 (formula band). TAME-λ is re-proved with explicit constants:
  - |β̂_j − b| ≤ log(K′/ε′) + log(1/ε′) + 2 =: C₁;
  - residual ≤ ζD with ζ := 2η + 2δ + 3δe^{2C₁};
  - MV with α ≥ e^{−4C₁−4}/5;
  - condition ζ·2^{10}e^{10C₁+10} < 1.
  The co-degree tails have the same Poisson rates (D̄ ≥ D), and QUEUE's per-step bound c_K/D covers r̄ too.

**Gap 3 (rare events): row-exposure domination assumed intermediate tameness that can fail.**
- Old RD allowed |J| ≤ δs and claimed every intermediate node is "near-regular plus ≤ δs outliers of bounded ratio".
  When |J| ≫ D_s, a vertex can lose all its degree to J.
- *Concrete case.* s = n, d = n^{1/4}, m = n/2. JOINT unions over J ⊆ R_m with |J| = δm/2 ≫ d. Every vertex has ≈ d/2
  neighbours in R_m, so some such J contains all of them. The per-J tameness failure cannot be paid for inside the union
  over J.
- *Fix.* Cap |J| ≤ η₁D_s. Then every intermediate node (and child) is 4η₁-near-regular *deterministically*: degrees move
  by ≤ |J| ≤ η₁D_s. The product-law means are λ(1 ± O(η₁)) as the Chernoff and Bernstein steps assume.
- *Consequences.*
  - KFOLD-λ takes k ≤ min(η₁D_s, D_m/64); QUEUE uses k′ = min(T′ + 1, η₁D_s), still rate e^{−c₀D²}.
  - JOINT-λ uses k₀ = min(δ_Zm/8, η₁D_s), rate e^{−k₀η²D/80}. If k₀ = η₁D_s ≥ η₁D, this is e^{−Θ(D²)} rather than e^{−Θ(mD)}.
    That still beats 8^m when D ≥ C_*√m (BASE regime), by the choice of C_*. Below that, Z2 nodes use FB through
    LEAF-COIN (cost e^{O(D)}), not BASE.

**Adaptive order (old IV.6) made rigorous** (Lemma ORDER, full_proof.md IV.6).
- The old argument ("|X| > εD/8 requires many out-of-band vertices … by IV.3") ignored three things:
  - those vertices are out of band at *different* stages;
  - the comparison with a fixed suffix needs the cap at those earlier stages;
  - a Z2 event moves under an ε/8 shift (ε/8 ≫ η₀).
- *New argument.*
  - Cap x*(m) := η₁D_m (≤ η_ZD/8 and ≤ εD/(16(1 + 2K))), and take the *first* stage m̂ at which the cap fails.
  - Above m̂ every out-of-order exposure was relaxed-extreme at a fixed suffix of a size in [m_x, m_x + x*].
  - Union over J ⊆ R_{m̂+k+2}, k = x*(m̂), and per-vertex stages, via KFOLD-λ (stages ≤ s), or a single-vertex HYP bound at
    stages > s (rate h₂Lm̂/4).
  - Result: P(cap fails at some stage ≥ m) ≤ 8^{−m}e^{−m} + n·e^{−c₁D_m²}.

**Small corrections.**
- QINV's Ξ ≤ 1 + 1/α + 3/α² needs m ≥ 6.
- CPROB's "restart" means "fail" (one run). With a restart the per-graph probability would change.
- Per-step ratio change is c_K/D with c_K := 2 + 4K, not 2/D.
- FB-SUCC's hypotheses are stated as Δ ≤ K₁D, M ≥ κmD, M₂ ≥ κMD with D = M/m. Part V's D = λ(m − 1) is related by
  M/m ∈ [εD/4, 4KD], giving C′_FB := 4KC_FB.
- K_m := Π(1 + k^{−2})(1 + c_pk^{−p})/(1 − c_p(k − 1)^{−p}). The child's error term has index m − 1, so the old factor
  (1 + c_pm^{−p})² was slightly too small. The deficit O(m^{−p−1}) was absorbed by the (1 + m^{−2}) slack, so the old
  version was only cosmetically wrong.
- The hand-off level is D < 6Bm^σ, so that Λ ≥ λ/5 ≥ Bm^{σ−1} holds at every formula node and its children
  (λ_res ∈ [λ/2, 0.6]).
- Running time: the old "contribution o(1/n) per stage" is not true at the lowest levels and not needed. What is proved
  is a poly(n) bound per stage.

**Status.** Theorem FULL's argument is again complete in draft, now without implicit nodes. It has had one self-check
pass, which found real errors. A second pass is next. **Not claimed.**

## 105. Second check pass of full_proof.md (IV–V, and the counting lemmas of III), and a re-read of Isaev–McKay §1.1 (iteration 112)

**Second pass over the rewritten Parts IV–V.** Every step was re-derived. No new gap was found; the fixes are at the
level of constants:
- QUEUE's rate constant c₀ must use min(ε/(4c_K), η₁/2), because k′ ≥ min(εD/(4c_K), η₁D − 1).
- V.1(7) needed D ≥ 2560(ln 8 + 3)/(δ_Zη_Z²). In the BASE regime, (Z)'s term with k₀ = ⌈δ_Zm/8⌉ must beat 8^m.
- QUEUE's window must fit below the root (m + T′ ≤ n). It does: at the root every ratio is 1, and reaching a
  near-severe ratio takes more than T′ steps.

Items re-verified in this pass:
- RD(i): the deterministic near-regularity bound, 3η₁D_s ≤ 4η₁D′.
- KFOLD-λ: the A_j + X_j split. A_j ≤ k ≤ D_m/64, and the co-degree is ≥ N_j − X_j. The multiplicative upper threshold
  7θ_hi/8 is needed for large θ_hi.
- JOINT-λ: Σ_j(#later − #earlier) = 0 gives the product-law mean; Bernstein gives rate k₀η²D/40; log C_s = O(log m) also at
  s = n, because then m ≥ d/L.
- ORDER:
  - |X| and x* each change by ≤ 1 per step, so the first failure has |X| ≤ x* + 2;
  - the relaxed thresholds (17ε/16, K − 1/16) follow from η₁ ≤ ε/(16(1 + 2K));
  - the single-vertex tail beyond s needs 1/λ ≤ m̂.
- V.3(iii): the FB-SUCC hypotheses in Part III's units (D″ = M/(m − 1) ∈ [εD′/4, 4KD′], K₁ = 4(2K + 1)/ε, κ = ε/(32K)).
- V.5: every per-stage product is poly(n) in both regimes.

**Isaev–McKay re-read** (arXiv:2508.18731v1, §1.1, read verbatim by a fetch agent).
- Assumptions 1.1 (a)–(e), Theorem 1.2 (with ℓ₀ = 2⌈(1 + p)/σ⌉ and r₀ = ℓ₀ − 2), Theorem 1.4 and the constants passage
  ("n₀ = n₀(p, B, C, σ, τ_Q, ε) … depending only on the arguments listed") are now quoted in full_proof.md II.1.
- *Consistency.*
  - Since c₂(λ) = −½λ(1 − λ), ΛnA = Q_w. So [IM]'s prefactor 2M/((2πΛn)^{n/2}|A|^{1/2}) equals our 2M*(2π)^{−m/2}|Q_w|^{−1/2},
    and Y ~ N(0, Q_w^{−1}). F_p matches.
  - The constants depend on (p, B, C, σ, τ_Q, ε), and ε only enters the bound on ‖δ‖₁. So they are uniform over our nodes.
  - Assumption (d) (h(G) ≥ Λ^{−1}log²n and q(G) ≥ τ_Qn) holds for K_m and K_m − av with τ_Q = ½, using Λm ≥ (6B/5)m^{1/8}.
- *Improvement.* Theorem 1.4 allows an approximate β, with relative error O((‖δ‖₁ + 1)/(Λn)). For host K_m − av with degrees
  x − e_a − e_v and β := β*(x), δ vanishes except ±(1 − λ_av) at a and v, so ‖δ‖₁ ≤ 2. This gives SWAP(ii)'s conditional
  edge probability directly. The earlier route (MV on the modified host) needed QINV for a non-complete host, which was
  never written. The new route removes that hidden dependency.
- *Not read verbatim:* [IM]'s proofs (§2 onward). The theorem statements and the constants discipline are what we use.

**Counting lemmas written out in full** (full_proof.md III.1, previously delegated to §99 and §102).
- FB-F and FB-B were re-derived term by term. Both are correct as stated (FB-B's double terms total 16j′ΔM₂ ≤ 24j′ΔM₂).
- **FB-L's backward bound had a wrong term.**
  - *The term.* Tuples whose vw₃ or vw₅ pair lies in a double were charged 4jM + 4jΔM. The correct crude count is 8jΔM:
    4jΔM for each of the two ordered positions p₁, p₂. This also covers w₃ = w₅.
  - *Numerical confirmation.* experiments/fbl_bounds_check.py now counts this set exactly. The old per-term bound is
    exceeded in 8 of 16 random pairings, and the corrected one holds (min slack 2432).
  - *Why it matters.* The overall b̲_L had still held on those pairings because of slack in other terms. But exactness of
    CPROB needs b̲ ≤ b on *every* pairing of the stratum, which only a correct proof gives.
  - *Fix.* b̲_L(ℓ′, j) := (M₂ − ℓ′Δ²)M − 4jM − 8jΔM − 6ΔM₂ − 2ℓ′M₂ − 4jM₂ − 2Δ²M₂. The per-step loss is unchanged in order.
- **CPROB notation.** In FB′, stratum (0, j) is entered both by l-switchings and by d-switchings, so the acceptance bound
  must be per edge: b̲_t(t′). The recursion is σ(t′) = [t′ ⊆ A]/(M − 1)!! + Σ_tσ(t)b̲_t(t′)/f̄(t). (§102 already used the
  per-type bounds; I.6's statement now says so.)
- **[IM]'s cumulant sum is real.** c_ℓ ∈ i^ℓℝ gives R(−Y) = conj R(Y), and Y and −Y have the same law. So F_p > 0 with no
  real-part convention needed.

**Status.** Two self-check passes are done. The first found three gaps, now fixed. The second found constants, one wrong
counting term (FB-L) and one notational gap (CPROB). The remaining trust points are external:
- [IM]'s proofs;
- Huber's factory;
- Lu–Székely Theorems 1 and 3;
- PC-b's own proof (pc_b_theorem.md).
**Not claimed** without an independent check.

## 106. Theorem FULL no longer depends on PC-b (iteration 113)

- The reduction "d ≤ n^{1/4}: PC-b" is replaced by "run FB′ on (d, …, d) until it succeeds".
  - *Exactness.* By CPROB, every d-regular graph is output with probability exactly c per run.
  - *Success.* FB′-SUCC(b) gives success probability ≥ ½ − o(1). Its hypotheses hold at the root: Δ = d = M/n,
    M₂ = M(d − 1) ≥ κMd, and d³/n ≤ n^{−1/4} → 0. The loops phase has O(d + log n) steps and the doubles phase
    O(d² + log n) steps, each losing O(d/n), so the total loss is O((d² + log n)d/n) → 0. For d = 1 every pairing is simple.
- This is the classical regime of McKay–Wormald 1990 (d = O(n^{1/3})), here with our own explicit f̄/b̲ bounds.
- *Harness rule.* FB′ with both phases is checked exactly (experiments/fbprime_toy.py, results/fbprime_toy.txt).
  - Strata (ℓ, j) form a 2-D DAG; stratum (0, j) is entered by both switching types, with per-edge b̲_t(t′).
  - Exact rational propagation over all pairings gives every simple graph the same output probability, equal to CPROB's
    c = σ(0, 0)·Πy!. Checked for (2)^6 (70 graphs, P_succ = 0.738), (3, 3, 2, 2, 1, 1) (17 graphs),
    (4, 2, 2, 2, 2) (3 graphs) and (2, 2, 2, 2, 2, 1, 1) (167 graphs).
  - Tests: test_fbprime_cprob_exact (exact) and test_fbprime_root_uniform (Monte Carlo, FB′ until success on (2)^6).
    76 tests.
- So Theorem FULL's argument now uses only Parts I–V plus [IM], [H], [LS], [Ho] and [Da]. PC-b remains a separately proved
  result (d ≤ C√n(log n)^{1/4}) and is the best result claimed so far.

## 107. Source checks for Huber's factory and Lu–Székely as used (iteration 113)

- **[H]** arXiv:1308.1562v2 (CPC 25 (2016) 577–591), read by a fetch agent.
  - Theorem 1: "The algorithm of Section 2 is a Bernoulli factory with running time sup_{p∈[0,(1−ε)/C]} E[T] ≤ 9.5 ε^{−1} C."
  - The inputs are C, ε and the p-coin; p is not needed. The output is exactly Bern(Cp) (Definition 1; optional stopping on
    a bounded martingale), and T < ∞ almost surely. A sharper version is Theorem 3.
  - Our use in SAR-BF: C = B̃ ≥ B* = 2e^{K₃} > 1, ε = m^{−2}/2, p = ρ/B̃ ≤ (1 − ε)/C. **Consistent.**
- **[LS]** The statements recorded verbatim in §101 were re-checked against their use in full_proof.md III.2.
  - Only y(ε) ≤ 2 and y(ε) → 1 are available, so "(1 + O(ε_m))" in front of λ₁ + E₃ was reworded as y(ε_m).
  - No rate is needed:
    - FB needs only e^{−O(D)};
    - for FB′, E₂L + E₃ → 0;
    - the conditional bounds use 1 − 2Σ_{i~B}Pr(A_i).
  - Theorem 3's negative dependency also covers events compatible with the conditioning event B (e.g. a double loop
    containing a given loop), in the right direction.
- **Remaining external trust points** of Theorem FULL:
  - the *proofs* in [IM] (statements checked, §105);
  - [LS] Theorems 1 and 3 (statements checked);
  - [H] Theorem 1 (statement checked);
  - Hoeffding's binomial domination and Darroch's mode theorem (classical).

## 108. Constructiveness of Theorem FULL: a precise obstruction (iteration 114)

**Question.** Can SAR-FULL be made *constructive*, i.e. exactly uniform with explicitly known constants? (§74 already
noted that c_p is not explicit; this section settles which constants matter and why the dependence cannot be removed
inside this design.)

**Exactness-critical inequalities** (full_proof.md V.5′).
- (E1) Superadditivity at formula nodes. Needs IM1's error bound c_pm^{−p} for m ≥ m₁.
- (E2) The SAR-BF envelope w(S) ≤ B̃ for all S. Needs TILT, i.e. Theorem 1.4's O(1/(Λm)) constant.
- (E3) Hand-off excess U ≤ ΓN. Needs FB′-SUCC(b).
- (E4) The LEAF-COIN envelope. Needs FB-SUCC(a).
All other constants affect only running time.

**Monotonicity (proved).**
- Raising c_p, m₁, K₃, Γ or C_FB only weakens (E1)–(E4).
- So exactness holds for all parameters above an unknown threshold Θ₀, with running time f(Θ)·n^{O(1)}.

**Obstruction (recorded).** (E1) and (E2) are inequalities about exact counts N. They are certified only through
[IM] Theorems 1.2 and 1.4, whose n₀ and O(·) constants are not explicit. Neither can be checked at run time:
- ρ_v is a sum over exponentially many children;
- a violation of (E2) at an unproposed child biases the base coin with no observable trace;
- Huber's factory outside its domain does not output Bern(ρ).

**Certified alternatives tried, and why they fail.**
- *U := M* = inf_β M_β (ENT-SA, §74).* It is provably superadditive with explicit constants, but has per-level excess
  Θ(√(Λm)), so acceptance is e^{−Θ(n log n)}.
- *Hybrids.*
  - Σ_c min(a_c, b_c) ≤ min(A, B) needs *both* a and b superadditive, so min(formula, M*) inherits the uncertified
    formula.
  - U(v) := max(formula, ΣU(c)/(1 − ε)) is automatically superadditive. But U(child) then needs the child's own
    subtree sum, so every coin recurses to the leaves: exponential.
- *Growing parameters Θ(n) → ∞.* One algorithm becomes exact for n ≥ n*, but n* is unknown.

**What would remove it.** An explicit-constant asymptotic enumeration with relative error O(m^{−1−c}), uniformly over
tame degree sequences on K_m with Λ ≥ Bm^{σ−1}, plus the matching explicit edge-probability bound. That is an
explicit-constant version of [IM] Theorems 1.2 and 1.4, a substantial project outside this session's scope.

**Consequences for the goal's accounting.**
- **Theorem FULL (every d)** is a complete written proof, given the statements of [IM], [LS] and [H]. It has had three
  self-check passes and no independent verification, and it is of *existence* form: the threshold Θ₀ is unknown.
- **Constructive exact samplers** (all constants explicit, exactness checkable):
  - *PC-b, d ≤ C√n(log n)^{1/4}: proved.* Its validity conditions are explicit inequalities that hold for n ≥ C₀d.
  - *FB′ for d ≤ n^{1/4}:* exactness is unconditional (CPROB computes c exactly; repeat until success). Only its
    running-time bound uses asymptotics.
- The next candidate for a constructive result well past √n is *PC-c′ (d ≤ n^{2/3−δ})*. It is switching-based with
  explicit constants, written but not verified (pc_c_full.md, §69).

## 109. Route 1″ is blocked at √n as designed: the starved-chain obstruction (iteration 120)

Details are in notes/pc_c_prime_check.md ("A general loss principle…").

**The loss principle.** With L the sum of per-class minima, an over-weighted class costs its share of the inflow times
its relative variation (E − min)/E. The min is taken over **all** states of the stratum.

**The chain of facts.**
1. The completed triple-part count has (E − min)/E ≈ 4/d, because clique-rich states have codegree ≈ d − 1.
2. With equal (or under-) weights, triples are removed at rate ≈ 3t/μ relative to doubles. So ≈ e^{−3}t₀ ≈ d³/(240n)
   of them survive to j = 0.
3. There the chain (0, t) → (0, t − 1) has ρ_T = 1 forced. Its triple-part anchors are over-weighted (r ≈ μ/(3t)) and
   dominate W, costing ≈ 4/d per step: ≈ d²/(60n) in total.
4. Raising r earlier costs Θ(d²/n) instead.

**Consequence.** PC-c, PC-c′ and the repaired variants of iterations 114–119 give polynomial time only for d = O(√n),
no better than PC-b. Their claimed n^{3/5} and n^{2/3} horizons are withdrawn.

**The natural fix (route 1‴).** Slice the strata also by Tri. That leaves relative variation ≈ 1/(nd), but needs an
R1-type cross-slice slope analysis, since every move changes Tri by O(d). This is open.

**Status of the routes after this.**
- *Route 1 (switchings):*
  - PC-b is proved: d ≤ C√n(log n)^{1/4}, constructive.
  - Route 1″ is blocked at √n by this obstruction.
  - Route 1‴ is open.
- *Route 4′:* FULL is a complete existence proof for all d (given the cited statements). A constructive version is
  blocked by the lack of explicit Isaev–McKay constants (§108).
- *Route 3:* blocked (§21 area: non-explicit constants and overcount e^{Θ(√n)}).
- *Route 2 (CFTP):* not pursued, and no obstruction recorded.

## 110. Assume-and-verify is lossy past √n; design G (rates first, h by max-iteration) makes exactness free (iteration 124)

**The flaw.** When a class κ enters L at an assumed weight ŵ_κ below its true weight w_κ, the b-side loss gains
(1 − ŵ_κ/w_κ)·share_κ per step. This is a share term, not a variation term.
- *Derivation.* Write W = c·B_all − (1 − r)c·N_κ with r = w_κ/c, and L = c·min(B_all − (1 − r̂)N_κ) with r̂ = ŵ_κ/c.
  Then E W − L = c[(E B_all − min B_all) + (1 − r̂)(max N_κ − E N_κ) + (r − r̂)E N_κ].
- *Consequences.*
  - pc_c3_proof.md I.5 (first version) discounted every cross-(q, Tri)-slice class by e^{−1/n}. Almost every k = 0 main
    anchor is cross-Tri, so this costs ≈ (1/n)·(d²/2 steps) = d²/(2n): **unbounded past √n**.
  - pc_c_prime_check.md 11′(iii) put the upward coincidence class (a double becomes a triple) in at e^{−2}c. Its share is
    ≈ 8j/n² per step, so the cost is ≈ (1 − e^{−2})·Σ_{j≤μ}2·8j/n² ≈ d⁴/n²: **unbounded past √n**. The ledger's claim
    "its cost is a variation term" conflated *under-weighted relative to c* (which costs only max − E) with
    *under-assumed relative to its own true weight* (which costs the share).
  - More generally, a class with share σ_κ per step must be assumed to within relative ε_κ with ε_κσ_κ·d² = o(1). For
    the cross-slice k = 0 class (σ ≈ 1) that is ε ≪ 1/d². No a-priori comparability lemma (SC gives a constant factor)
    is that sharp.
- *A second issue.* The per-slice self-model of R1 sets L(σ) := c^σ_sB_lo(σ) with the slice's own c. But k = 0 main
  anchors into σ come from sources with q_src = q + k_{u₁} + k_{v₁} ≥ q. These have *smaller* c (the q-slope is negative,
  §63), so W(y) < c^σ_sB(y) is possible and **(V2) can fail**. R1's mean-shift expansion (§61) is an efficiency
  estimate, not a proved lower bound on W.

**Lemma WA-max (any valid lower bound suffices).** Fix rates ρ with Σ_τρ_τ(σ) ≤ 1 and bounds UB_τ(σ) ≥ max_σf_τ. Let ℓ be
any map from h ≥ 0 to per-stratum values with
  ℓ(h)(σ) ≤ min_{y∈σ}W_h(y) for all h ≥ 0 and all σ,   (VB)
where W_h(y) := Σ_{anchors (x, S) of y}h(σ(x))ρ_{τ(S)}(σ(x))/UB_{τ(S)}(σ(x)). Start with L ≡ 0, h ≡ m. Repeatedly pick a
stratum σ, set L(σ) := max(L(σ), ℓ(h)(σ)) and h(σ) := m(σ) + L(σ). Then after any finite number of updates, (h, L)
satisfies (V1) and (V2).
- *Proof.* (V1) holds by construction. For (V2), the invariant is L(σ′) ≤ min_{y∈σ′}W_h(y) for every σ′. It holds
  initially (L ≡ 0). An update of σ only raises h(σ), and W_h(y) is nondecreasing in h, so the invariant persists for
  every σ′ ≠ σ. For σ itself, the new L(σ) is either the old value (≤ min W_{h_old} ≤ min W_{h_new}) or ℓ(h_old)(σ),
  which is ≤ min W_{h_old} by (VB) and hence ≤ min W_{h_new}. ∎
- *Remarks.*
  - No monotonicity of ℓ in h is needed. This matters, because the natural split-merge bound for main + jump (below) is
    not monotone.
  - It also needs no fixed point, no convergence and no "verify" step: every finite stage gives exact parameters.

**Design G.**
1. *Stage 1 (rates).* Compute ρ by any explicit rule. The efficiency analysis uses: the per-slice self-model (BR in D1
   form on each (t, w, q, Tri)-slice, own-slice weights everywhere), with ρ_τ(σ) := (self-model type-τ outflow)/h^self(σ),
   normalised to Σ_τρ_τ = 1. Use a fallback such as ρ_main = 1 on any slice where the self-model has a negative entry.
2. *Stage 2 (densities).* Run Lemma WA-max with an explicit ℓ built from deterministic count bounds (below), top-down
   Gauss–Seidel, for a fixed polynomial number of sweeps.
3. *Exactness* is Theorem I together with WA-max. It holds for every n and d, with no assumption and no check, and it is
   constructive.

**The lower bound ℓ (phase M, target σ at level s).** Classes are κ = (source stratum, type, k); all anchors of κ carry
w_κ(h) = h(σ′)ρ_τ(σ′)/UB_τ(σ′).
- *Main group* (main or jump, k = 0, same (t, w)). Index anchors by Δ := q(src) − q(σ) ≥ 0. For main anchors
  Δ = k_{u₁}(y) + k_{v₁}(y); for jump anchors the two endpoints of the halved double add their k's as well. Let
  w^τ_Δ(h) := min over source strata with that Δ and |Tri(src) − Tri(σ)| ≤ 7d of w(h). (A move changes Tri by at most
  7d: it removes ≤ 3 edges of the simple graph and adds ≤ 4, each in ≤ d triangles.) Put φ_Δ := min(w^M_Δ, w^J_Δ). For
  any α, β ≥ 0 with α − βΔ ≤ φ_Δ for all Δ ∈ [0, Δ_max]:
  Σ_{a∈main group}w_a ≥ α·B₀(y) − β·D(y) + Σ_{τ∈{M,J}}min_Δ(w^τ_Δ − φ_Δ)·N_τ(y),
  where B₀(y) := #(main-group anchors) and D(y) := Σ_aΔ_a. Replace B₀, N_τ by proved lower bounds and D by a proved
  upper bound, and maximise over (α, β) (a 2-variable LP).
- *Other classes* (k ≥ 1, multi-part, RP, cap-boundary, upward): each enters with its source-min weight times a proved
  lower bound on its count, split by Δ where its weight depends on Δ at first order.
- (VB) holds by construction, given the deterministic count bounds. The affine minorant costs only the convexity gap
  ≈ ½s²·E[Δ²], with s the q-slope of ln w. The split-merge costs |1 − r_J|·(variation of the heavier type's count).

**What efficiency now needs** (all of it asymptotic analysis; none of it affects exactness).
- (G1) Self-model slopes. |Δ_q ln c^ξ_s| ≤ (4 + o(1))ln(eμ/s)/n (R1-b; §63, §65, §66), |Δ_Tri ln c| ≤ C/(n²d)
  (class 1b), and second differences of lower order.
- (G2) Fixed-point comparison. R(σ) := h*(σ)/h^self(σ) changes by O(s_j·Δ̄ + per-step loss) per level and is smooth
  in (q, Tri). Hence main/jump weights into a common target agree to within |1 − r_J| = O(d² log n/n²), and spreads
  inside Δ-groups are O(1/n²).
- (G3) Class costs, as in route1ppp_audit.md, but every class is now at its true weight (no assumption losses).
- (G4) Summation over the run (COMB′, VIS lemmas).
- The leading new term, the main/jump mismatch, costs Σ|1 − r_J|·share_J·relvar_J ≈ (d² log n/n²)(2d/n)(d²/2) = d⁵ log n/n³.
  This is the same n^{3/5} horizon.

**Check.** experiments/design_g_exact.py: the d = 2 pipeline (all pairings without double loops or triples) with strata
(L, j, #components), so that several strata share a level and flows cross strata. Random rates are used, including
Σρ = 0.9. Four lower bounds (per class, per type with min weight, a single global min, split-merge) are each run for
1, 3 and 30 Gauss–Seidel sweeps of WA-max. The exact law comes from a sparse solve. Results: results/design_g_exact.txt.

## 111. Re-assessment: FULL is the main object; a route to making it constructive (iteration 127)

**Why the priority changes.** Theorem FULL already covers every d. Its two weaknesses are:
- it has had no independent verification;
- it is of existence form (§108): exactness rests on (E1) superadditivity and (E2) the envelope, certified only
  through [IM]'s non-explicit constants.

A constructive PC-c‴ would be a partial result, so FULL now takes priority:
- (A) a fresh adversarial check of FULL;
- (B) removing the unknown threshold Θ₀ (route **FULL-C**).

PC-c‴ (pc_c3_proof.md) is paused with its exactness settled (design G) and Part III started (B-SPLIT).

**Lemma BETA-FACT (proved; exact check experiments/beta_onestep_check.py).** Fix any β on a residual set R and let
p_jk := e^{β_j+β_k}/(1 + e^{β_j+β_k}).
- (a) N(y) = M_β(y)·P_β(deg = y), where M_β(y) := Π_{j<k}(1 + e^{β_j+β_k})·e^{−Σ_jβ_jy_j} and P_β is the β-model (independent
  edges with probabilities p_jk).
  - *Proof.* Every graph G on R has P_β(G) = e^{Σβ_j deg_j(G)}/Π_{j<k}(1 + e^{β_j+β_k}) = 1/M_β(deg G). Sum over the N(y)
    graphs with deg = y.
- (b) Exposing v with neighbour set S, |S| = y_v, gives M_β^{R∖v}(y − 1_S) = M_β(y)·P_β(row_v = S).
  - *Proof.* The ratio is e^{β_vy_v+Σ_{j∈S}β_j}/Π_{k≠v}(1 + e^{β_v+β_k}) = Π_{j∈S}p_vj·Π_{k∉S}(1 − p_vk), using |S| = y_v.
- (c) Consequently P_β(deg = y) = Σ_{|S|=y_v}P_β(row_v = S)·P_β^{R∖v}(deg = y − 1_S), which is the exposure recursion for N
  written in the β-model. ∎

**Consequence: superadditivity becomes a one-step inequality.**
- Let v be a node with β_v := β*(y) and U(v) = M*(y)G(y), with G an explicit approximation of P_{β*}(deg = y) (as in
  F_p). For each child, M*(c) ≤ M_{β_v}(c) = M*(y)P_{β_v}(row_v = S). Hence
  Σ_SU(c_S) ≤ M*(y)·E_{S∼P_{β_v}(row_v)}[ 1_{|S|=y_v}·(M*(c_S)/M_{β_v}(c_S))·G(c_S) ].
- So (E1) at v follows from the explicit inequality
  E_{S∼P_{β_v}(row_v)}[1_{|S|=y_v}·e^{−Δ_S}·G(c_S)] ≤ G(y)/(1 + m^{−2}), where Δ_S := ln(M_{β_v}(c_S)/M*(c_S)) ≥ 0.
- This concerns explicit functions and **one row** of independent Bernoulli variables. No m-dimensional enumeration
  is involved.
  - The ingredients are the change of β* between parent and child (Lemmas LIP, MV, QINV: explicit), the ratio of
    Gaussian prefactors |Q_w|^{−1/2}, and the cumulant corrections (Lemma CUM: explicit).
  - What is needed beyond them is an explicit one-row Edgeworth expansion with remainder O((Λm)^{−1−c}). Sums of
    independent Bernoullis have classical explicit-constant local limit and Edgeworth bounds.
- (E2) with the proposal q(S) := P_{β_v}(row_v = S | |S| = y_v) becomes
  w(S) = P_{β_v}(|row_v| = y_v)·e^{−Δ_S}·G(c_S)/G(y) ≤ B̃.
  This is an explicit inequality between explicit functions, and likely the easier half.

**The remaining gap (precise).** At a formula node, the children also include FALLBACK and HAND-OFF children, with
U = N or U = 1/c. FULL bounds them through [IM] (N ≤ (1 + ε)F_p for every tame sequence). FULL-C needs instead an
explicit one-sided bound N(c) ≤ C_F·M*(c)G(c) for those children. The generic explicit bounds lose exponentially:
- ENT-SA, N ≤ M*, loses the CLT factor (Λm)^{m/2};
- a bipartite-conditioning bound gives P_β(deg = y) ≤ (C/√(Λm))^{m/2}, which loses (Λm)^{m/4};
- the Fourier bound with |φ| ≤ e^{−Λ(1−cos)} loses e^{Θ(1/Λ)}, which is too much at the sparse end (Λ ≈ m^{−7/8}).

*Plan for the gap.*
- (i) Prove the one-step inequality (a supersolution with margin) on a tame region 𝒯 that contains every formula node
  and every fallback child.
- (ii) Induction from BASE upward then gives N ≤ (formula)·K on 𝒯 explicitly. A supersolution dominates the exact
  solution once the base and the boundary are dominated.
- (iii) Near the fallback boundary, where the one-step probability of a fallback child is not ≤ m^{−2}, use a ladder of
  "pre-fallback" levels. Rung i carries U = C^i·formula, and the probability of moving up a rung must shrink by a
  factor > 2C per rung.
  - The rung probabilities need explicit edge-probability bounds under the *uniform* measure with given degrees. These
    come from switchings, which give explicit constants, in place of [IM] Thm 1.4.

**Status.** BETA-FACT is proved. FULL-C is a plan with three explicit lemmas to prove: the one-row expansion of the
formula with margin, the domination induction on 𝒯, and the boundary ladder. If they hold, Theorem FULL becomes
constructive for every d. Not started beyond this reduction.

## 112. Fourth check pass of Theorem FULL: the exactness chain, adversarially (iteration 128)

*Scope.* Every step that exactness depends on was re-derived line by line without consulting the earlier derivations:
- Part I: SAR, HANDOFF, SAR-BF, CPROB, LEAF-COIN, BASE;
- Part II: QINV, MV, TAME-λ, SWAP, TILT;
- Part V: V.2 and V.3 (i)–(iii), the K_m telescoping, Huber's domain condition, and the proposal support.

**Findings.**
1. **QINV, step 4: a proof gap (fixed).**
   - The series (I + P)^{−1} = Π/2 + Σ_{t≥0}(−1)^t(P^t − Π) has a t = 0 term P⁰ − Π = I − Π, which contributes π_k off
     the diagonal. The earlier bound π_k/2 + 2P_max/α′ dropped it.
   - Corrected: 3π_k/2 + 2P_max/α′. Hence a := 3/(2α(m − 1)) + 2/(αα′(m − 1)) and Ξ ≤ 1 + 2/α + 3/α² for m ≥ 6.
   - *Effect.* In TAME-λ, Ξ ≤ 6/α² ≤ 150e^{8C₁+8} and ρ_∞ ≤ 750ζe^{10C₁+10}. The hypothesis ζ·2^{10}e^{10C₁+10} < 1 still
     gives ρ_∞ < 1, so nothing downstream changes. MV's scale bounds are O_C(·) and are unaffected.
   - *Numerics.* The old bound happens to hold on random instances (max ratio 0.20), but its proof was incomplete.
     The corrected bound holds with ratio ≤ 0.15 (experiments/qinv_check.py updated; 3000 extra random instances, mixed
     weights).
2. **SAR-BF acceptance stage at FB-fallback children: made explicit.** After the factory's heads, the child is drawn by
   proposing S ~ q and accepting with probability w(S)/B̃. For an FB-fallback child, w(S) involves N(child), which is
   never computed. The required coin is LEAF-COIN (b) again: a fresh FB run AND the computable coin. This was implicit;
   full_proof.md V.2 now says it.
3. **Re-derived with no error found:**
   - TAME-λ: every numeric constant (0.41, 0.92, [2/3, 5/2], 0.775, 1.5, the residual 2η + 2δ + 2δe^{2C₁} ≤ ζ, and w̲, w̄, α);
   - MV: the continuation argument, and the exposure-step increments ‖r‖_∞ ≤ 1, ‖r‖₁ ≤ 2y₁;
   - SWAP (i) and (ii), including the O(1) absolute errors being O(1/m) relative;
   - TILT: the swap chain, and LR ≤ e^{K₃} from E_q[LR] = 1;
   - (IM2′)'s δ: zero except at a and v, where it is 1 − λ(β_a + β_v);
   - V.3 (ii): the K_m telescoping gives ρ ≤ 1/(1 + m^{−2}) ≤ 1 − m^{−2}/2, which is Huber's domain with ε = δ;
   - V.3 (iii): w ≤ e^{K₃}/(0.95(1 − 2m^{−3})) ≤ B*, and the LEAF-COIN envelope.
4. **Unchanged caveat.** (E1) and (E2) still rest on [IM]'s non-explicit constants (§108). This pass checks the
   derivation *given* [IM]; it is not an independent verification, and FULL-C (§111) is the route to removing the
   dependence.

*Not re-checked in this pass* (they affect only running time): Part III's counting bounds and Part IV's rare-event lemmas.

## 113. FULL-C: the product-form bound, its one-step defect, and Lemma MIN-SUPER (iteration 129)

**Route status (accounting).**
- Route 2 (CFTP) is blocked at its first step. The natural Curveball bounding chain provably never coalesces (O2, §6),
  and no informative bounding chain for fixed degrees is known.
- Its exact-sampling relatives reduce to the counting obstruction (§15):
  - partial rejection sampling degenerates to rejection from G(n, p);
  - the randomness recycler needs the same completion counts as route H.
- Route 3 is recorded blocked in §21.

**The product-form bound.** For a residual sequence y on m vertices with MLE β = β*(y), define
  U_PF(y) := M*(y)·Π_jP(PB_j = y_j),  PB_j := Σ_{k≠j}Ber(p_jk),
the point probabilities of each vertex's degree in the fitted β-model. By Lemma BETA-FACT, N(y) = M*(y)·P_β(deg = y), so
U_PF replaces the joint law by the product of the marginals. One exact identity drives the analysis: for the parent's β
restricted to R ∖ v, E_{s∼Ber(p_vj)}[P(PB_j^{R∖v} = y_j − s)] = P(PB_j = y_j).

**Measurements** (experiments/product_form_defect.py, results/product_form_defect.txt). Def(y) := Σ_SU_PF(child_S)/U_PF(y).
For the true count, the same ratio is exactly 1.
- *Exact enumeration, m = 10–14, random sequences* (regular, binomial, heterogeneous, extreme exposed vertex):
  Def ∈ [0.80, 1.054] and (Def − 1)·m ≤ 0.54. N/U_PF ∈ [1.31, 1.78], and ≈ 1.77 for regular sequences, close to
  √2·e^{1/4} ≈ 1.82.
- *Importance sampling, m = 20, 40, 80* (unbiased, validated against exact at m = 12):
  - regular sequences: (Def − 1)·m ≈ 0.048, 0.020, 0.010, i.e. Def − 1 ≈ 0.8/m²;
  - other kinds: |(Def − 1)·m| ≲ 0.4.
- *Adversarial hill-climbing, exact, m = 8–12.*
  - Over all interior sequences, Def reaches 1.97 at m = 10 (y = [7,6,3,2,2,2,1,1,1,1]). Near the boundary of the
    degree polytope (almost Erdős–Gallai-tight, very heterogeneous), the defect is **O(1)**, so U_PF·Π(1 + C/m) is
    **not** superadditive globally. Boundary sequences (equality in Erdős–Gallai) have no MLE at all.
  - Restricted to tame sequences (MLE spread ≤ 2): max (Def − 1)·m = 0.76, 0.47, 0.23 at m = 8, 10, 12, decreasing.
  - At spread ≤ 4 the maximum is 4.8/m. It comes from very sparse sequences (average degree ≈ 2), where a local-CLT
    product form is crude.

**Lemma MIN-SUPER (proved).** Let U₁ be superadditive at every node with U₁(leaf) = 1. Let U₂ ∈ (0, ∞] satisfy
Σ_cU₂(c) ≤ U₂(y) at every node y with U₂(y) ≤ U₁(y), and U₂(leaf) ≥ 1. Then U := min(U₁, U₂) satisfies the conditions of
Lemma SAR.
- *Proof.*
  - If U₂(y) ≤ U₁(y), then Σ_cU(c) ≤ Σ_cU₂(c) ≤ U₂(y) = U(y).
  - Otherwise Σ_cU(c) ≤ Σ_cU₁(c) ≤ U₁(y) = U(y).
  - Leaves: U = min(1, U₂(leaf)) = 1. Positivity: U₁ > 0 wherever N > 0. ∎

**Construction (FULL-C, revised).**
  U := min(M*, U₂),  U₂ := Γ·K_m·U_PF·e^{Π(y)},
where M* is ENT-SA (§74: explicitly superadditive everywhere, exponentially loose) and Π ≥ 0 is a boundary penalty,
with U₂ := ∞ where the MLE does not exist.
- *Exactness* needs only:
  - (P3) the one-step inequality for U₂ on {U₂ ≤ M*}, i.e. a Def-bound ≤ K_m/K_{m−1} for the penalised product form;
  - (P4) explicit envelope bounds for SAR-BF. On the M* branch w(S) ≤ P_β(|row_v| = y_v) ≤ 1 exactly. On the U₂ branch,
    swap-Lipschitz bounds of the explicit formula via MV, which is explicit.
  Neither uses [IM].
- *Efficiency* needs only U(root)/N(root) ≤ poly(n). SAR outputs each graph with probability 1/U(root), so acceptance
  is N(root)/U(root): looseness at atypical nodes costs nothing. With K_n = Π_k(1 + C/k) = n^{O(C)} and N/U_PF = Θ(1)
  at regular sequences (McKay–Wormald / [IM]), the ratio is n^{O(C)}. [IM] enters here **only in the running-time
  bound**, which is allowed.
- *No fallback, no hand-off, no BASE.* The near-boundary region is absorbed by the M* branch. The penalty Π must reach
  log(M*/(ΓK_mU_PF)) ≈ (m/2)·log(Λm) before the defect becomes large, and must grow slowly enough (a drift condition)
  that U₂'s one-step inequality holds in the transition zone.
- If the sparse regime has a worse constant, C_m may depend on the level. Any bound with Σ_mC_m/m = O(log n) keeps
  K_n polynomial.

**What remains (precise).**
- (P3a) An explicit bound Def(y) ≤ 1 + C/m for the product form on tame sequences, at every density. The numerics
  suggest C ≲ 1 in the dense regime, and Def − 1 = O(1/m²) for regular sequences.
- (P3b) A penalty Π with an explicit drift inequality on the transition zone.
- (P4) Explicit envelope constants.
- A harness test: SAR with U = min(M*, K·U_PF), with K_m computed numerically, exactly uniform at small n. This is not yet
  done. Until it passes, nothing about this construction is claimed.

## 114. Working out the constants of [IM] (user request, iteration 130)

The user asked to make Isaev–McKay's constants explicit. That is the direct way to remove FULL's unknown threshold
Θ₀ (§108).

**Effectiveness audit of [IM] (arXiv:2508.18731 v1, TeX source, all 3918 lines).** Every O(·), Ω(·), "sufficiently
small/large", "there is a constant" and o(1) was traced.
- **No ineffective step.** There is no compactness argument, no rate-free limit, and no non-quantitative contradiction
  argument.
- The hidden constants are finite expressions in:
  - explicit matrix bounds (their Theorem A.1, stated with formulas);
  - the tameness constant (e^{3C}, e^{6C}, 8e^{6C});
  - combinatorial counts at bounded cumulant order;
  - elementary inequalities.
- The imported `daughterthm` (α ≤ 1/100, |K| ≤ e^{(100α)^{s+1}} − 1) and `Deltabound` are explicit.
- So §108's "obstruction" is a matter of length, not of principle. The constants can be worked out.

**Scope.** Hosts K_m, K_m − e and K_m − e − e′ (Theorem 1.4 is Theorem 1.2 with p = 1 on G − uv), C-tame β, Λ ≥ Bm^{σ−1},
and ‖δ‖ small.
- With p = 1 (enough for FULL: K_m then grows polynomially) and σ = 1/8, the cumulant orders are ℓ₀ = 32, r₀ = 30,
  r₁ = 64 and ℓ₁ = 1408.
- With σ = 1/4, which hands off to FB′ earlier, they are ℓ₀ = 16, r₀ = 14 and r₁ = 32.

The plan, the dependency map and the ledger are in notes/im_explicit.md. FULL-C (§111, §113) remains as an independent
alternative route to constructiveness.

## §115. Theorem FULL is constructive (iterations 131–138)

*What was done.* The Isaev–McKay constants were made explicit for FULL's hosts (notes/im_explicit.md, steps 1–6e):
- Theorem EIM ([IM] Thm 1.2): relative error ≤ 17m^{−p} for m ≥ n_EIM;
- Theorem EEP ([IM] Thm 1.4): c′ = 8c_Δ + 36;
- FULL's c₂ (MV), c₁ (SWAP) and K₃ (TILT) in closed form.

FB-SUCC was made explicit too (full_proof.md III.3, Lemma FB-SUCC′), and Theorem FULL is restated in constructive
form (full_proof.md Part V).

*Corrections found by the bookkeeping* (all at the level of constants; none changes a statement's form):
1. *Zero exponent margin.* [IM]'s ℓ₀ = 2⌈(1 + p)/σ⌉ has zero margin when (1 + p)/σ ∈ ℤ (FULL's p = 3, σ = ⅛). Then the
   O(n^{−p}) constant is large, not ≤ 1/(4s). FULL's F_p now uses (ℓ₀ + 2, r₀ + 2) = (66, 64).
2. *Corollary IB.* My version carried a factor W_n = e^{Θ(n)}. It is not needed, because J₀ is exactly proportional to
   E e^{R(TX̂)}.
3. *Lemma GP.* The constant is 9, not 6.5.
4. *CUT2's cut-off.* With [IM]'s cut-off Λ^{−1}log²n the threshold is doubly exponential in C. The cut-off ½n^{1−ε/2}
   fixes this, and the rest of the argument is unchanged.

Also recorded: the period matrix in Appendix B is 2πT^{−1} (harmless), and two application constants (ζ := 9n^{−σ−ε} and
|J| ≤ (ρ/ρ₀)²n^{1−σ−ε}).

*Numbers* (experiments/im_thresholds.py). For FULL's parameters (p = 3, σ = ⅛, ε = 1/128, B = 1, C ≈ 24.02):
- ln n_EIM ≤ 2.32·10⁹;
- ln c′ ≈ 4.02·10⁵ and K₃ ≈ e^{4.02·10⁵}.

These are astronomically large but explicit. They are constants, so expected time stays poly(n).

*Status.* FULL is a complete, constructive proof for every 1 ≤ d ≤ n − 1, as written. It has not been independently
verified, and the explicit-constant layer (≈ 1000 lines of notes) has had one self-pass. **Not claimed** until it has
been checked again. Open, and affecting only the running time: a numerical evaluation of Part IV's cutoffs, each of
which is an explicit inequality.

*Second check pass, first half (iteration 139).* Three more constant-level corrections, all in [IM] §4.3, which only
the shifted boxes use:
- *Correction 5.* Lemma CD′'s linear coefficient is ≤ C^♭n^{−1−σ/2}, not O(n^{−1}(Λn)^{−1/2}). The two-linear-factor term
  is exactly ½a_RDS₁ + ¼a_RD²ΛS₁², still O(m).
- *Correction 6.* τ_J must bound n·|off-diagonal entries| of T_J^{−1}, which gives 3ut_o.
- *Correction 7.* a_RD must cover the τ_J² cross terms, which gives 1500e^{3C}uτ_J².

The script's shifted-box coefficient bounds were also fixed, and FULL's own cutoffs (Part IV, V.1 (7), FB-SUCC′(b))
are now evaluated. The largest of these is ln m ≈ 3.2·10⁶. Overall ln m₁ ≤ 2.3176·10⁹.

*Second half, part 1 (iteration 140).*
- Steps 3a–3b re-checked: the AD combinatorial sum evaluates to ≤ 45 ≤ 150, and TS(1)–(2)'s exponents are re-derived.
  No change.
- CUT3's PSD Schur bound is re-checked. No change.
- **Correction 8 (Appendix B, a gap in [IM]'s application).** The wrap τ_B in condition P2 means w's J-coordinates
  agree with those of the point in B − B_abs only up to O(ζρ). So "|w_j| > ρ₀ and Σ_Jw_j² ≤ Λ^{−1}n^{−σ+ε}" lacks a margin.
  It is closed by defining ℬ_φ with ρ₀/2, adding the smallness condition (WR) on ζ, and paying a factor 1.03. This is
  constant-level, and the thresholds barely move.

*Second half, part 2 (iterations 141–142): second pass completed.*
- Lemmas MT and FC check out.
- FULL's exactness chain (E1)–(E4) was re-traced with the explicit constants substituted. All four close, and in (E2) the
  K_m ratio cancels the IM1 error factors exactly.
- The six Appendix B lemmas were re-checked line by line against [IM]'s proofs:
  - l:oneU: Z1 and c_a confirmed. **Correction 9:** Z2 needs c_a + 2K′.
  - l:inter: c_w, Z3, Z4 (now in exact form) and R3 confirmed.
  - l:manyU: R2 and Z5 confirmed.
  - S-lemma: **Correction 10.** [IM]'s step "ρ/(6m_jj) > ρ_J^−" is false when m_jj ≈ max m. It is closed by Z6′ = 1/(12κ_oc_s).
  - The main proof of `MishaMagic` adds no conditions.

**Summary of the second pass: Corrections 5–10.**
- All are constant-level. Two are small gaps in [IM]'s own arguments (Correction 8: the lattice wrap in the application;
  Correction 10: one inequality in S-lemma (a)). Both are closed by stronger smallness conditions.
- None changes the form of a statement or the structure of the proof.
- The final bound is ln m₁ ≤ 2.3176·10⁹ (log₁₀ m₁ ≤ 1.0066·10⁹), and c_p = 17 with (ℓ₀⁺, r₀⁺) = (66, 64).

## Progress log

* Iteration 1 (2026-12-20):
  - literature table;
  - Lemma ES framework;
  - three obstructions: G(n,p) rejection, Shearer/product bounds, gadget + Bregman;
  - identity H1;
  - target Lemma V for dense bipartite, then graphs.
* Iteration 2 (2026-12-20):
  - route (2): a natural CFTP bounding chain for Curveball provably never coalesces (O2);
  - route H: any valid bound must treat degenerate states specially (H2), so the open core is
    uniform super-additivity of a maximum-entropy formula;
  - next: the √n barrier of the switching method (route 1).
* Iteration 3 (2026-12-20):
  - audited REG (Gao–Wormald TeX source): correctness holds for d ≤ n/C;
  - Theorem PC-a: REG is exact and runs in expected O(nd³) time for d ≤ c₀√n (partial credit at
    the d = Θ(√n) level, small constant);
  - Lemma J (survival product bound);
  - plan for PC-b, d = O(√n·(log n)^{1/4}).
  - Audited the phase-3 b-rejection analysis: per-step averages are O(1/n + d²/n²) for all d ≤ n/C.
  - PC-b now reduces to designing phase 0 (quadruple edges and double loops) plus Lemma J.
* Iteration 4 (2026-12-20):
  - Lemma J replaced by exact survival bounds: Lemma S1 for single-class phases, Lemma S3 for the
    cycling phase 3;
  - phase-0 switchings designed;
  - Theorem PC-b written: REG⁺ is exact and runs in expected polynomial time for
    d ≤ C√n(log n)^{1/4};
  - remaining: implementation and uniformity test, and a re-check of Lemmas `1edge`/`2double` for
    i₁ > n.
  - Exact-law implementation of REG phases 1 and 3: the output is exactly uniform at n = 5, 6, 7
    (d = 2), and Lemmas S1/S3 hold against exact survival. Cycling, booster and phase-0 branches
    are not enumerable.
* Iteration 5 (2026-12-20):
  - PDC route blocked;
  - matching-gadget + Bregman family blocked;
  - precise stopping point of route 1;
  - status summary (§11).
* Iteration 6 (2026-12-20):
  - Exact check of the cycling and booster framework and Lemma S3 on 400 abstract instances;
  - phase-0 switchings implemented, with explicit UB/LB proofs (Lemmas P0a-1/2, P0b-1/2) and
    bijection checks.
  - Consolidated proof of PC-b: notes/pc_b_theorem.md.
  - Route 1′ next layer scoped (classes creating two doubles or a triple, 2-D strata, boosters).
  - Route H′ formulated (§12).
  - Lemma H′-1 (proved).
  - Route H′ via existing enumeration theorems blocked: the error is ≈ n^{−1/2}, while
    O(log n/n) is needed, and the constants are not explicit.
  - Lemma S3* (level-aggregated survival bound for multi-dimensional strata) proved; item 3 of
    the route-1′ checklist.
  - Lemma S3* checked exactly on 400 random 2-D phases.
  - Option A for route 1′ (refined strata) blocked: equalising forces ρ_A ∝ UB_A/σ, so the
    loss reappears as t-rejection. Option B remains open.
  - Option B analysed term by term: no obstruction; the requirements of the second layer are
    listed. Open.
  - Option B refined: class C needs no booster (LB_C ≥ b̄_C(1 − O(d/j))); class T has unique
    sources, so option A's obstruction is avoided; b-side residuals point to a class D. All
    sketches.
* Iteration 9 (2026-12-20):
  - Correction: class C does need a booster, because clustered double edges give LB_C ≈ 0.
  - Lemma S3\* does not credit upward flows, so the survival analysis of option B needs a new
    lemma that handles up-and-back moves at full strength. Both recorded; option B stays open.
  - Lemma S4 (survival bound crediting up-moves) proved and checked exactly. It supplies the
    survival analysis option B needs.
* Iteration 10 (2026-12-20):
  - Booster analysis: a booster helps only by complementation (a constant top-up changes nothing
    in S4).
  - Second layer = closure of the switchings under using double or triple pairs as free pairs
    (classes C, D, T on strata (i, t)), with class-C worst-case deficiency O(d/j). Plan; not proved.
* Iteration 11 (2026-12-20):
  - REG² specification started (notes/reg2_spec.md).
  - Design rule from equalising: one source (type, offset) per (target, class).
  - Found a tension: complementation flattens only the *sum* over complementary labels, but the
    rule forces the labels to stay separate.
  - A class-dependent acceptance factor κ_α would restore exactness, at a cost equal to the
    spread of σρ/UB across sources. That cost is to be estimated next.
  - Correction (11b): the tension was not real. Several sources of *different types* may feed
    one class (as in GW's class B), so complementary configurations can be merged. Linked
    q-values are consistent level by level. The κ generalisation is not needed.
  - REG² item (b) estimated: booster-like types have ρ = Θ(d/n); t-rejection can be made 0; new
    types cost Θ(d³/n³) per level. Next: explicit UB/LB for I_D, I_DD, I_T (item (a)).
* Iteration 12 (2026-12-20):
  - Flatness check of the merged class-A count at n = 40: inconclusive, dominated by finite-size
    vertex terms.
  - Worst-case gap in class C (clustered doubles give s_w ≈ 0); fixed by capping doubles per
    vertex at K = O(d²/n + log n) in the state space.
  - Large-n check (n = 300): the merged count's random spread is dominated by vertex terms. That
    spread is not the quantity the survival lemmas use (mean minus worst-case LB), so the check is
    neutral. The deciding computation is a GW-style worst-case LB analysis. Recorded.
* Iteration 13 (2026-12-20):
  - Identified the q (double-adjacency) b-side slack as a genuine first-order term.
  - Heuristic obstruction: complementation boosters for q need frequency d²/(2n), so they fail
    beyond √n; restricting to a q-window only reaches n^{3/8}.
  - Proposed hybrid: (i, q)-strata plus σ-tuning boosters of frequency O(d²/n²). Open.
  - Correction (13b): the complementation obstruction applies only to counts affine in disjoint
    double pairs. Mixed-2-path counts (4id − 4Σk²) complement q with share O(d/n), which is
    feasible.
* Iteration 14 (2026-12-20):
  - First-order inventory by statistic (q, C4D, tr A⁶).
  - Lemma Sp (spectral lower bound tr A⁶ ≥ s̄⁶) handles the cycle terms on the b-side by
    second-order Bonferroni, with no new switching (stratum-mean check pending).
  - New switchings are needed only for q and C4D.
* Iteration 15 (2026-12-20):
  - Correction: windows on q cost only O(√log n/n^{3/2}) per level, not what §7 said.
  - Windows plus exact first-order UB/LB would avoid new switching classes, but states at the
    window edge lose a constant fraction of their arrivals (Θ(1) deficiency, or Θ(1) t-rejection
    if stratified).
  - Possible repair: edge boosters. Open.
* Iteration 16 (2026-12-20):
  - The edge booster cannot be localized (same-type multi-source equalising).
  - Δ-splitting restores per-target freedom but adds Θ(1/d) fluctuation losses via the k-histogram.
  - Windows judged not viable as stated. Route 1′ falls back to the class-based design.
* Iteration 17 (2026-12-20):
  - Withdrew the mixed-2-path booster: its configurations are class-B (lateral) arrivals, and
    merging A and B is infeasible.
  - The b-side first-order term driven by q (double adjacency) has no known remedy. Route 1′'s
    second layer therefore has one unresolved first-order term, in addition to the outstanding
    explicit bounds.
* Iteration 18 (2026-12-20):
  - Partial rejection sampling blocked (degree constraints have unbounded dependency, so it
    degenerates to rejection from G(n,p)).
  - The randomness recycler reduces to route H′ (needs completion counts to relative O(log n/n)).
* Iteration 19: phase 2.5 (remove double adjacency first) analysed. It costs ≈ d⁶/n³, worse than
  PC-b. Not a solution.
* Iteration 20:
  - Audited incremental relaxation (AGW, arXiv:1905.03446): it keeps GW's LB constants, so it gives speed but
    no extra range.
  - Lemma IR-0: the stage-0 count is F(j, q) = nd(d−1) − 8jd + 12j + 8q, verified exactly on 80 multigraphs.
  - Heuristic: the q term costs exp(Θ(d⁴/n²)), which matches the PC-b endpoint C√n(log n)^{1/4}.
  - Relaxation-based per-source splitting with (j, q)-strata is blocked by k-histogram dependence (§17).
* Iteration 21:
  - Lemma WA (weighted acceptance) proved and checked exactly: 300 abstract instances, and the real
    d-switching phase at n = 6, 7.
  - It removes the "one source stratum per target" design rule and the §17 per-source obstruction.
  - Heuristic: with (j, q)-strata, the q term is demoted from cumulative d⁴/n² to O(d⁵/n³ + d³ log n/n²).
  - Route 1′ is reopened. Open steps (a)–(d) are listed in §18.
* Iteration 22:
  - Lemma WA-cyc (lateral and up moves, via the visit-count equation) and Lemma WA-iter (any finite
    monotone iterate gives exact parameters) proved.
  - Checked exactly on 400 abstract instances.
  - Step (c) of §18 is done; (a), (b) and (d) remain.
* Iteration 23:
  - Lemma WA-pt (one stratum per state; explicit potential with the local inequality (I)) proved and
    tested.
  - Lemma IR-2 (b = F² − S₁ + R, 0 ≤ R ≤ S₂) proved and checked by brute force.
  - Found that R matters at first order (≈ ¾d⁴/n² cumulative, the same order as q), and that its 4-cycle
    part needs #C4 as a feature: worst-case bounds alone give only d ≲ √(n log n).
  - Inventory corrected.
* Iteration 24:
  - Lemma FB (flow bound: success ≤ |Ω₀|·min V_max for any rejection design over a fixed switching family)
    proved and checked. Weighted acceptance attains it at n = 6, 7.
  - Heuristic: the pure type-I family has κ ≲ exp(−c·d²/n) because of #C4 persistence, which limits it to
    √(n log n). This corrects §20 and supersedes the n^{k/(k+1)} heuristic.
  - Remedy: a #C4-compensating booster with share ≈ 2d/n (route 1″).
* Iteration 25:
  - Exact O(n⁴) class-A count (validated) applied to Paley, Latin-square and random regular graphs.
  - Paley deficit ≈ 1.9/n per step supports the order in step 1 of the §21 obstruction. Latin-square
    graphs show that triangle counts also matter.
  - Persistence (step 3) is untested.
* Iteration 26:
  - Route 1″ (completed switching family).
  - Lemma B-free (free anchor count; Tri and #C4 enter only at O(1/n²)) proved and checked. The Paley
    imbalance falls from 2/n to ≈ 1/(nd²) per step.
  - Weight equalisation is feasible heuristically (ρ ≈ d/n).
  - No first-order obstruction visible for d ≤ n/C. Plan steps 1–4 recorded.
* Iteration 27:
  - Completed-family sampler (jump-2 moves) implemented. Exactly uniform at n = 6, 7, d = 2.
  - Success 0.5205 / 0.5442 against GW-family 0.5077 / 0.5137 under the same weighted acceptance.
* Iteration 28:
  - Lemma B-range proved: the completed-family anchor count varies by at most (10 + o(1))/(nd) over all
    simple d-regular graphs. Checked.
  - Conjecture B-range′ (the multigraph version) is the next target.
* Iteration 29:
  - Lemma B-range′ proved (exact point-level formula B = Φ(j, q) + G with G varying by ≤ 20nd³ + 16nd²).
    Formula checked by brute force.
  - Phase-3 b-side loss of the completed family is ≤ (20 + o(1))/(nd) per level, given equal weights.
  - Remaining steps 1–5 listed (§26).
* Iteration 30:
  - Lemma F-free proved and checked: the completed-family forward count is a function of (j, q) up to
    relative (16 + o(1))/(n²d).
  - Item 1 of §26 done. Item 2 (equal weights) is the crux.
* Iteration 31:
  - Lemma EW-flow proved (cut argument): equal anchor weights with zero rejection exist in the level model
    under (★), which holds for d ≲ n/6.
  - Checked numerically up to 2.3·10⁶ levels.
  - Open refinements (2a)–(2c).
* Iteration 32:
  - Lemma EW-flow′ proved (contraction on a banded cut system): lossless equal weights including lateral
    and up moves for d ≲ n/12. Checked up to 2.3·10⁶ levels.
  - Caveat: per-type f-rejection reintroduces C4D as a first-order bound-slack term (lateral share). A
    single common rate fails (success ≈ d·e^{−μ}).
* Iteration 33:
  - Lemma CT: construction-typed rates (free counts) are forced by Möbius inversion to be finite
    differences of c_ℓ, which are negative off μ. That sub-design is blocked.
  - Outcome-typed lateral counts need C4D strata: the E₂ term can vary by relative O(1) in the worst case.
  - Remaining items (i)–(v).
* Iteration 34:
  - Revised route 1″: rates differentiated only by the removal pattern D, which is constructive and has no
    Möbius problem. Created coincidences are not differentiated.
  - The C4D caveat disappears. Remaining b-side effect: the C-anchor share N_C, with heuristic cumulative
    loss O(log³n/n + d⁴ log n/n³).
  - Next: D-typed f formula, Lemma NC proof, triple sources.
* Iteration 34 (continued):
  - Lemma F-main proved and checked: the main-type forward count is a function of (j, q) up to relative
    O(K/(n²d)).
  - Item (a) of §31 done for D = ∅.
* Iteration 35:
  - Lemma B_s (non-regular disjoint 2-path pairs) proved and checked.
  - Lemma NC (C-anchor count free up to O(K/(nd) + K²/(nd²))): term list given, constant not explicit.
    Numerics confirm the order.
  - The b and f sides of the revised route 1″ are controlled up to n^{3/4}.
* Iteration 36:
  - Lemma F-jump proved and checked: jump forward count free up to relative O(K/(jn)).
  - A bug in the check script (numpy bool addition) was found and fixed; the formula was right.
  - The phase-3 f side of the revised route 1″ is complete.
* Iteration 37:
  - Lemma SV proved (drift of Λ = j + 2t): polynomial expected time per attempt for d ≤ n/64.
  - Identified a gap: EW-flow uses aggregate counts the algorithm cannot compute. A bridging lemma
    (item vi) is needed.
* Iteration 37 (continued):
  - Lemma BR: virtual sizes σ_s and the recursion κ_s = R_s/(1 + κ_{s+1}) turn the computable per-state
    balance (PS) into the EW-flow level model.
  - Item (vi) resolved modulo explicit constants.
* Iteration 38:
  - Lemma F-loop (completed loop-switching forward count) proved and checked.
  - It is free given the loop profile; j and t enter only at relative O(1/n²).
* Iteration 38 (continued):
  - Lemma B-loop (completed loop-switching inverse count) proved and checked.
  - The only persistent statistic is tr M³, at relative O(1/(nd)). The loop phase's f and b sides are free.
* Iteration 39:
  - Lemma F-triple proved and checked.
  - Found that the triple-phase inverse has adjacent centres, so u₂ = v₂ anchors (common neighbours) need
    loop sources. Without them there is a triangle-driven intrinsic imbalance of exp(−c·d²/n) for
    clique-rich graphs.
  - Remedy: triples before loops, with loop-pair D-types. The loop/triple interaction is open.
* Iteration 40:
  - Showed that triples are created ≈ d⁴/(2n²) times in phase 3, so (j, t) strata are needed.
  - Two numerical formulations of 2-D equal-weight flows failed for numerical reasons. Inconclusive,
    recorded.
  - Proposed a 2-D cut argument over Λ = j + 2t as the next proof attempt.
* Iteration 41:
  - Counting: exact zero-loss equal weights on (j, t) are overdetermined by T_max equations, so slack is
    unavoidable. Heuristically it is needed only near j = 0, where triples are nearly gone.
  - Two numerical attempts were mis-specified (slice order; absorbing row); recorded.
  - Plan: EW-2D for j ≥ j₀ by perturbation of the t = 0 slice, plus a short triple-removal stage below j₀.
* Iteration 42:
  - Diagnosed the slice failure: the states (0, t) are starved of mass but are forced to carry the large
    weight c_{0,0}. Exact equal weights are infeasible near the end.
  - Heuristic cost of letting triple-source anchors be under-weighted for j < √(nd): O(√(d/n)) total.
  - EW-2D reduced to a perturbative lemma for j ≥ √(nd).
* Iteration 43:
  - Feasibility thresholds measured: exact triple-part equal weights fail below ≈ 0.6–0.7μ.
  - Lemma UW (under-weighting): with uniform visits on strata, only max − mean (r < 1) or mean − min
    (r > 1) of an anchor class matters.
  - Triple-part anchors under-weighted cost O(d/n²) per step through E[Tri]. No 2-D equal-weight lemma is
    needed.
  - Route 1″ horizon is heuristically n^{2/3}.
* Iteration 44:
  - Lemma TRI proved by a single-edge switching: E_unif[Tri] ≤ (d³/6)(1 + o(1)) + (j + t)d on any stratum.
  - Sanity-checked on configuration-model samples.
  - With Lemma UW, the triple-anchor under-weighting loss is O(d³/n²) in total.
* Iteration 45:
  - Lemma NT proved and checked: the explicit N_T formula, with A₀ − N_T ≤ (24(d−2)² + 12)Tri.
  - Combined with Lemmas UW and TRI: the triple-anchor under-weighting costs ≤ (1 + o(1))d³/n² in total,
    with explicit constant.
* Iteration 46:
  - Lemma UW removes the need for a separate triple phase: triples and quadruples are removed inside phase
    M by under-weighted moves.
  - Phase structure: L then M. The initial set excludes triple loops and 5-fold edges.
  - Route 1″ target: d ≤ n^{3/5−δ}. Remaining items 1–5.
* Iteration 46 (continued):
  - Lemma INIT: first-moment bounds for triple loops, 5-fold edges and per-vertex double caps.
    Concentration (4) is stated as standard.
* Iteration 47:
  - Lemma LP: phase L has no lateral or up moves (ΔL ≤ −1). Loop-jump anchors are vertex-identity driven,
    so under-weighting (Lemma UW) suffices and no equal-weight lemma is needed.
  - Phase-L loss is o(1).
* Iteration 47 (continued):
  - End-to-end exact check: loop phase then multi-edge phase from all pairings is exactly uniform at
    n = 6, 7 (d = 2), with success 0.85 and 0.89. Harness test added.
* Iteration 48:
  - Assembly skeleton for the target Theorem PC-c (d ≤ n^{3/5−δ}) written in notes/pc_c_theorem.md, with a
    proved/partial/open status for each step.
  - The circularity in the triple-part caps is resolved by the WA-iter monotone iteration.
* Iteration 48 (continued):
  - Lemma COMB: lumping onto strata turns per-stratum min-versus-mean losses into a success lower bound
    P(𝒜)(1 − ε)^{E T}, by Jensen and drift.
  - Step 14 of PC-c is proved conditional on the per-stratum bounds.
* Iteration 49:
  - Lemma B-range″ proved and checked: the general-multiplicity anchor count is a profile function plus a
    variation ≤ (10m + o(1))/(nd).
  - Step 9 of PC-c is done.
* Iteration 49 (continued):
  - Lemma F-multi (any multiplicity) checked for quadruples.
  - Step 8 of PC-c is done.
* Iteration 50:
  - Lemma N-LJ: exact loop-jump anchor formula, checked. The under-weighting cost is O(1/(nd)) per step.
  - Step 7 of PC-c is done.
* Iteration 50 (continued):
  - Lemma NT′: two-sided inclusion–exclusion bounds for multi-part anchors on multigraph targets. The
    overlap is controlled by weighted triangles (Lemma TRI).
  - Step 12 of PC-c is partial, sharing step 10's gap (Lemma NC's C₀).
* Iteration 51:
  - Lemma NC*: var N_C ≤ var B(M) + var B_s, each bounded term by term, with mismatch r_ℓ ≤ 2 + 2μ/ℓ
    from (PS). The C-anchor loss totals O(d log n/n + d²K/n²).
  - The NT′ A-variation is bounded the same way, O(Kd³/n²).
  - PC-c steps 10 and 12 are proved with crude explicit constants.
* Iteration 52:
  - Lemma COMB′ (level-dependent losses with ≤ 2 visits per level).
  - Lemma INIT′: P(𝒜) ≥ 1/2 via Markov with H = nd/24, no concentration needed.
  - Condition (★) explicit: σ-ratio ≥ 5.3d/n > κ ≤ 4.74d/n on s ≤ nd/24.
  - All PC-c checklist steps are marked proved; a consistency review is pending.
* Iteration 52 (continued):
  - Consistency review. (a) q′ strata are unnecessary: point-level counts are q-free to relative O(K²/(nd⁴)).
  - (b) Phase-L j-variation costs an O(1) factor.
  - (c) Rare removal patterns handled by Lemma UW.
  - (d) Found a real gap: ρ_J is Θ(1) near the top of the range. Repaired by a per-class coincidence bound
    (sketch).
  - PC-c not yet claimed.
* Iteration 53:
  - Second review found that cap K causes a cap-boundary min-versus-mean loss of ≈ d⁴/(8Kn), which is fatal.
    K is removed; all bounds hold with k ≤ d/2.
  - The NT′ expansion was corrected to point level (k enters linearly).
  - Lemma RP (rare patterns) and Lemma SV′ (jump drift via a per-class coincidence bound) written.
  - PC-c not yet claimed; a third review pass is warranted.
* Iteration 54:
  - Third review. Corrected Lemma RP (worst-case O(1) variation, but under-weighted max − mean
    ≈ d⁵/n³ total). Added Lemma CODEG.
  - Explicit-constant evaluation: total loss bounded for d < n^{3/5}, constant at n^{3/5}, growing beyond.
  - PC-c is a complete proof sketch, not claimed as a verified theorem.
* Iteration 55:
  - Started notes/pc_c_full.md, a self-contained PC-c write-up.
  - Part I (pairings, strata, completed switchings, algorithm REG″, Theorem I on exactness with full proof)
    is done. Parts II–IV (efficiency) are to be transcribed.
  - Part II of pc_c_full.md (closed-form counts with proofs, parameters, Lemma II on validity) is written.
* Iteration 57:
  - pc_c_full.md Parts III (drift, cost per move) and IV (lumping, per-class losses, Theorem IV on success)
    written. The self-contained PC-c chain is complete as a proof sketch, with caveats stated.
* Iteration 58:
  - Exact B_s decomposition (machine-checked) exposed that Prof depends on q: ∂N_C/∂q ≈ −16nd², confirmed
    numerically.
  - With the C-anchor mismatch r ≈ μ/ℓ this gives a first-order loss ≈ d³/(2n), so PC-c has a real gap.
  - PC-c downgraded. Repair plan: q-stratification with a q-tilted c (§18-style demotion), to be proved.
* Iteration 59:
  - Repair R1: q-sliced equal weights. BR decouples per q-slice.
  - The cross-slice mismatch factor e_a has slope O(log n/n) per unit q. Its mean over anchors is a
    stratum function, and the residual costs O(d³ log² n/n²).
  - Items R1-a to R1-d listed.
* Iteration 60:
  - R1-c: the leading term of the anchor-weighted mean shift is 4[j(d² − d) − 2j − 2q]/F, a function of
    (j, q). Numerically the within-(j, q) spread is ≤ 1/(nd), against O(1) overall.
* Iteration 60 (continued):
  - R1-b: the q-slope of ln c_j is −4 ln(μ/j)/n at leading order. A model BR on neighbouring q-slices
    confirms the sign and the bound.
* Iteration 61:
  - R1-d: constants re-evaluated with q-slices. The horizon is still n^{3/5}. The crude third-order mismatch
    term d⁵ log³ n/n³ dominates.
  - PC-c with R1 is back to a complete proof sketch, not claimed.
* Iteration 62:
  - Lemma SLOPE written line by line via BR's explicit construction (σ, κ, cut recurrence, finite
    differences).
  - Found that the B_eq q-slope accumulates to 16(H − s)/(nd²) if averaged over all levels up to H, which
    would break R1. It is fixed by restricting to the bulk t* = μ + O(√(μ log n)), where the tail mass is
    negligible. R1-b is proved modulo the tail computation.
* Iteration 62 (continued):
  - Lemma TAIL: the BR virtual sizes decay Poisson-like beyond μ, so the slope average can be restricted to
    the bulk. R1-b is proved line by line.
* Iteration 63:
  - Lemma RP line by line: the overlap fraction is codeg/d², so RP costs O(m⁴d⁴/n³) (the §59 d⁵/n³ was an
    overestimate).
  - R1's third-order term was refined to O(d⁶ log³ n/n⁴).
  - Constants: efficiency terms decrease in n up to d = n^0.62 at least, giving an efficiency horizon of
    n^{2/3}. The binding constraint is now the initial multiplicity cap (n^{3/5}); m = 5 would give n^{2/3}.
* Iteration 64:
  - NC*'s Prof variation (exact k³ and k⁴ coefficients), the NT′ multigraph overlaps, and R1-c's meet residual
    written line by line. R1-c's residual is O(1/n), not O(1/(nd)), and the horizon is unchanged.
  - PC-c is now a complete written proof, not independently verified, and not claimed.
* Iteration 65: the NT′ overlap bound was sanity-checked numerically on random multigraphs (max ratio 0.34). 59 tests.
* Iteration 66:
  - §69 extends PC-c to cap m = 5 (PC-c′, d ≤ n^{2/3−δ}), with a step-by-step m-audit, F-multi and B-range″ checked at multiplicity 5, and constants evaluated. Unverified and unclaimed, like PC-c.
  - The NT′ overlap bound was tightened (no m²).
  - The next structural step is route 1‴: Tri-sliced equal weights.
* Iteration 67: Lemma CORR-spec (proved; spectral bounds checked) and Lemma QV (written, to verify). NC*'s d³/n² term drops to O(d⁴ln n/n³). The binding terms are now the NT′ overlap, triple loops and R1's third order (all n^{2/3}).
* Iteration 68:
  - Route 1‴ design (§71). Lemma NT″, the exact multigraph overlap formula, is proved and checked (388 pairs).
  - With τ as a stratum coordinate, the overlap's within-stratum cost is O(g m²d²/n²).
  - Open: Lemma MEAN-τ, plus the triple-loop and R1-third-order terms. 61 tests.
* Iteration 69:
  - MEAN-τ is false in the worst case (C₅ blow-up counterexample, checked numerically).
  - Fix: slice by κ (a 5-cycle statistic); the hierarchy closes at level 2.
  - Roadmap to n^{3/4} recorded: 5 walls and their fixes.
  - Route 1 cannot reach the full range (each round gains a constant in the exponent).
* Iteration 70:
  - Pivot to route 4′ (SAR over vertex exposure with an asymptotic-enumeration upper bound).
  - Lemma SAR proved and tested (exact path probabilities plus Monte Carlo).
  - The MW-formula consistency defect is ≈ m^{−2} at typical nodes but degrades at 2× typical spread.
  - The crude superadditive bound W is proved. 62 tests.
* Iteration 71:
  - Isaev–McKay 2025 (arXiv:2508.18731) checked: it gives P1 for tame nodes, with a non-explicit constant.
  - Lemma ENT-SA proved: the β-model bound M* is superadditive, giving an exact but exp(n log n)-slow universal sampler.
  - P4 is reduced to the tame/non-tame boundary; the candidate fix is a hybrid bound with poly excess per extreme vertex. 63 tests.
* Iteration 72:
  - P4 strategy: a hybrid bound Ĝ (Lemma PB proved: an extreme vertex costs a constant factor) plus a harmonic potential.
  - Lemma SAR-POT. Deterministic potentials are shown to fail.
  - Open: the sup local limit and the potential's drift and coupling. 64 tests.
* Iteration 73:
  - Lemma ENT-SA′ (exact row identity) proved and checked.
  - BMART: β* drift is O(1/m²) (probe plus sketch), so the potential works in β-coordinates.
  - The bottleneck is now the base case at m₀ = Θ(log n). 65 tests.
* Iteration 74: Lemma BASE proved (exact counting over degree multisets, 8^m poly(m)); the base case at m₀ = Θ(log n) is solved. The route-4′ ledger is updated. 66 tests.
* Iteration 75:
  - Lemma SUP proved (sup reduced to the own-mean probability, with an e^{O(1)} caveat).
  - New obstruction P3 (exact sampling of the next neighbourhood for non-product formulas): attempts (a)–(c) dead, (d)–(e) open.
* Iteration 76:
  - P3 is resolved for near-regular nodes (power-sum formulas are DP-samplable with a fixed number of statistics), modulo the expansion derivation.
  - The obstruction is isolated as the intermediate zone (tame, spread ≥ m^{1−ε}). Attempts (i)–(iii) fail, each with a recorded reason.
* Iteration 77:
  - Route 4′ is restructured: accurate U everywhere, with rare zones sampled expensively. Lemma VISIT is proved (SAR visits ≤ (1 + o(1)) × uniform); the potential is no longer needed.
  - Plan for Theorem DENSE (d ≥ cn) with obligations R1–R6.
* Iteration 78:
  - Lemma HYP proved: the neighbourhood is a uniform d-subset, checked by exact enumeration.
  - R3(a, b) single-vertex deviation bounds proved, via hypergeometric Chernoff (Hoeffding 1963, Chvátal 1979).
  - The extreme-zone race is won with explicit numbers (λ = 1/2, ε = 0.05). 67 tests.
* Iteration 79:
  - Lemma SAR-BF: proposal plus a linear Bernoulli factory (Huber 2016) implements SAR steps for non-product U. Checked with an oracle factory.
  - R2 (expansions) is no longer needed; the new obligation R2′ is a rigorous bound B̃ ≈ C√m. 68 tests.
* Iteration 80:
  - Theorem 1.2 definitions recorded (A = Q_w/(Λn)). Lemma DETR proved and checked.
  - R2′ is reduced to LIP (numerics: m·η₀ ≤ 6.3 for m ≥ 10) and an explicit cumulant bound. 69 tests.
* Iteration 82:
  - Lemma LIP proved, with explicit constants (max-principle plus continuation), and checked over 5394 children.
  - R2′ is reduced to the explicit cumulant bound.
* Iteration 83:
  - Lemma QINV proved: explicit O(m^{−2}) off-diagonal entries of Q_w^{−1}, via the Dobrushin coefficient and an alternating series.
  - Lemma CUM is planned with explicit ingredients.
* Iteration 84: Lemma CUM proved, with explicit (crude) constants, completing R2′. What remains for DENSE: the extreme zone (R3 k-fold and adaptive order), R5, R6.
* Iteration 85:
  - Failed assumption recorded: degree bounds do not imply tameness (two-group boundary example, checked).
  - Extreme zone refined into Z1/Z2/Z3, with lemmas TAME and JOINT to prove.
* Iteration 86: Lemma TAME proved (an explicit approximate solution plus LIP-type continuation) and checked numerically. Z3 nodes are tame.
* Iteration 87:
  - Comparison principle proved; JOINT planned in full (stage s = m/c₁).
  - Precise gap: the k-fold Z1 bound for 2 ≤ k ≲ log m. Four attempts fail, each with its reason; options (α)/(β) recorded.
* Iteration 88:
  - Lemma DOM and Lemma KFOLD close the k-fold Z1 gap (rows exposed at a fixed earlier stage; residual degree is a single-row function).
  - Remaining for DENSE: R5-a (order of constants), adaptive order, R5, R6.
* Iteration 89:
  - Theorem DENSE is assembled in notes/dense_theorem.md: the algorithm, exactness, acceptance Θ(1), zone probabilities, JOINT and adaptive order written out, and the running time.
  - It depends on Isaev–McKay Theorem 1.2 and Huber's factory (statements checked). Four soft spots are listed.
  - Not independently verified, not claimed.
* Iteration 90: Review 1 of Theorem DENSE (dense_theorem.md §D10): 6 bookkeeping issues, each fixed (hysteresis constants, Z1 recursion costs, rational proposal, lazy comparisons, cost of evaluating F_p, VISIT at Z1). No structural gap found. Still unverified and unclaimed.
* Iteration 91:
  - Lemma HANDOFF proved: SAR can hand off to any exact sampler with a computable per-graph probability.
  - Plan for the full range: route 4′ down to m_lo ≈ n^{(1−α)/(1−σ)}, then McKay–Wormald DEG.
  - Obligations: λ-scaling of the lemmas, DEG's computable probability (source check), and hand-off atypicality.
* Iteration 91 (continued):
  - DEG source pointer added, with a structural argument that its per-graph probability is computable.
  - LIP-λ proved (scales as 1/(λm)).
* Iteration 92:
  - Lemma MV (exact mean-value form) gives LIP-∞ and LIP-1 (‖η‖₁ = O(1)). DETR-λ via log-det concavity.
  - Correction: the cumulant factor is O(1/λ) in the sparse range, so CUM-Δ is needed (open).
* Iteration 93:
  - Lemma RATIO reduces R2′ to child-versus-child variation. MGAP and DETLIP are proved uniformly in λ.
  - What remains for R2′-λ is CUM-LIP (a per-coordinate derivative bound of the cumulant sum).
* Iteration 94:
  - Lemma SWAP (an exact switching identity plus Theorem 1.4) and Lemma TILT give a constant bound on the SAR-BF weights at every density. The identity is checked exactly; max/min LR ≈ 1.3–1.4, flat in m.
  - R2′ is done for every λ, and CUM-LIP is no longer needed. 70 tests.
* Iteration 95:
  - Failed attempt recorded: Z1 brute force loses by log(1/λ) in the sparse range.
  - Lemma IMPLICIT (nested exact Bernoulli coins for implicitly defined U) handles extreme vertices with envelopes from SWAP. TAME-λ proved.
* Iteration 95 (continued): IMPLICIT is checked executably (Monte Carlo uniformity, nested implicit nodes). 71 tests.
* Iteration 96:
  - Literature check: AGW/GW give no explicit per-graph probability.
  - Lemma CPROB proved: the per-graph probability is an explicit recursion for f/b-rejection samplers. Checked exactly (rational arithmetic) on non-regular sequences.
  - The hand-off is specified; atypical hand-off nodes are handled by design. 72 tests.
* Iteration 97:
  - KFOLD-λ proved; the cost race for k ≤ ηλm extremes is won vertex by vertex (no log(1/λ) factor).
  - Precise sparse-end gap: k > ηλm extremes with clustered configurations. Five fallbacks fail, each with its reason; options (α) and (γ) recorded. The dense case is unaffected.
* Iteration 98:
  - Sparse-end gap closed by design: three bands, immediate exposure of out-of-band vertices, and fallback nodes (DEG with excess e^{O((λm)³/m)}, or BASE).
  - Lemma QUEUE proved (fallback only after Θ(λm) simultaneous out-of-band vertices, rate e^{−Θ((λm)²)}). JOINT-λ written in outline.
* Iteration 99:
  - Theorem FULL assembled in notes/full_theorem.md: algorithm SAR-FULL, exactness, acceptance, running time, dependency table, and six soft spots.
  - Not verified, not claimed. The best proved result remains PC-b.
* Iteration 99 (continued): soft spot 2 of FULL refined. BASE serves as the fallback where λm ≥ C√m; below that, the open lemma FALLBACK-SUCC (P_succ ≥ c·e^{−O(D³/m)} for a booster-free GW-type sampler on degree sequences) is needed.
* Iteration 100:
  - Sampler FB with explicit f̄ and b̲ (Lemmas FB-B and FB-F proved) and computable c (CPROB). FB-INIT is classical (outline).
  - FALLBACK-SUCC: excess e^{O(D)} = e^{o(D²)}, which resolves FULL's soft spot 2 down to FB-INIT.
* Iteration 101:
  - Failed attempt recorded: comparison-based JOINT fails for sparse λ.
  - JOINT-λ proved via row-exposure domination (TILT plus Bernstein), which resolves FULL's soft spot 1.
* Iteration 101 (continued): FULL review notes F9. The λ₀ split is removed (fallback chosen by level: BASE if D ≥ C√m, else FB). The bands and the implicit horizon are checked: e^{O(D)} costs occur only at QUEUE-rare nodes.
* Iteration 101 (continued):
  - End-to-end toy check of HANDOFF + CPROB inside SAR (experiments/handoff_toy.py). At residual size ≤ 4 the run hands off to one run of the f/b-rejection sampler FB, with U = 1/c from the CPROB recursion.
  - It passes the harness uniformity tests for (3)^6 and (2)^7 (labelled-graph test p = 0.45, 0.52; acceptance 0.35, 0.42). 73 tests.
* Iteration 102: FB-INIT proved via the lopsided LLL for random matchings (Lu–Székely Theorems 1 and 3; Markov for j). FALLBACK-SUCC is fully proved given that source.
* Iteration 103:
  - Lemma FB-L (explicit loops-phase bounds, checked exactly) and sampler FB′.
  - FB′-SUCC proved: P_succ ≥ ½ − o(1) when D³/m → 0. The hand-off success bound is now proved, given Lu–Székely.
* Iteration 104: self-review of FULL found that root-stage exposure gives √n prefactors that fail when λm ≲ log n. Fixed by exposing at stage s = min(n, Lm/λ); typicality there fails with probability ≤ 8^{−m}e^{−2m}/n.
* Iteration 105: FULL review F12.
  - The Γ factor is added to U at formula nodes (it was missing; hand-off children have U ≤ ΓN).
  - Isaev–McKay hypotheses (a)–(e) checked for our nodes.
  - The harness-rule status of each component is recorded.
* Iteration 106: started the consolidated proof notes/full_proof.md. Part I (framework: SAR, VISIT, HANDOFF, IMPLICIT, SAR-BF, CPROB, BASE, with their checks) is written; Parts II–V are next.
* Iteration 107: full_proof.md Part II written (facts IM1/IM2, QINV, MV with continuation, TAME-λ, SWAP, TILT), consolidating §83–§95.
* Iteration 108: full_proof.md Part III written (switching bounds FB-F, FB-B, FB-L; FB-INIT via [LS]; samplers FB and FB′; FB-SUCC).
* Iteration 109: full_proof.md Part IV written (HYP and typicality, row-exposure domination RD, KFOLD-λ, JOINT-λ, QUEUE, choice of stage s, adaptive order).
* Iteration 110: full_proof.md Part V written (constants, node types, exactness with Γ, acceptance, running time, dependencies). The consolidated proof is complete in draft; next is a line-by-line check pass.
* Iteration 111: first line-by-line check of full_proof.md (§104). Gap 1: FB-fallback excess cannot be absorbed by implicit ancestors (conditional vs unconditional probability); fixed by Lemma LEAF-COIN (fallback U = N, parent coin = one FB run AND a computable coin), checked in the harness (test_sar_leafcoin_uniform, 74 tests); implicit nodes dropped. Gap 2: bands allowed full rows in the dense range; fixed by co-degree ratios, TAME-λ re-proved. Gap 3: row-exposure domination needs |J| ≤ η₁D_s; KFOLD/JOINT/QUEUE re-derived; adaptive order made rigorous (Lemma ORDER). Parts IV and V of full_proof.md rewritten.
* Iteration 112: second check pass of full_proof.md IV–V (§105): constant-level fixes only (c₀ with η₁/2, a D lower bound in V.1(7), QUEUE window below the root). Isaev–McKay §1.1 re-read verbatim; Assumptions 1.1, Theorems 1.2 and 1.4 and the constants passage quoted in full_proof.md II.1; F_p matches; Theorem 1.4 with approximate β (‖δ‖₁ ≤ 2) now gives SWAP(ii) step 2 directly, removing a hidden QINV-for-non-complete-host dependency.
* Iteration 112 (continued): counting proofs FB-F, FB-B, FB-L written out in full_proof.md III.1. FB-L's backward bound had an undercounting term (4jM + 4jΔM for doubles at v; correct 8jΔM), confirmed numerically (old per-term bound exceeded in 8/16 pairings), fixed. CPROB stated with per-edge b̲_t(t′). [IM] cumulant sum shown real.
* Iteration 113: Theorem FULL's range d ≤ n^{1/4} is now covered by FB′ at the root (FB′-SUCC(b) with d³/n → 0), so the argument no longer depends on PC-b (§106).
* Iteration 113 (continued): FB′ checked exactly in the harness (fbprime_toy, 76 tests). Huber's Theorem 1 and Lu–Székely's Theorems 1/3 checked against their use (§107); FB-INIT reworded to use only y(ε) ≤ 2, y → 1.
* Iteration 113 (continued): third pass over full_proof.md Parts I–II (QINV, MV, SWAP, TILT, TAME-λ, SAR, HANDOFF, LEAF-COIN, SAR-BF, CPROB, BASE): no new errors. Constants of V.1 checked to be chosen in a non-circular order. README status updated.
* Iteration 114: third pass over full_proof.md III–V (no new errors). Constructiveness analysed (§108, full_proof.md V.5′): exactness depends on (E1)–(E4); (E1)/(E2) need explicit [IM] constants, which do not exist; exactness is monotone in the constants, so FULL is an existence theorem with an unknown threshold Θ₀. Obstruction and failed certified alternatives (M*, min/max hybrids, growing Θ) recorded. Next candidate for a constructive result past √n: verify PC-c′.
* Iteration 114 (continued): started a line-by-line verification of PC-c′ (constructive exactness; notes/pc_c_prime_check.md ledger). Item 14 (COMB/COMB′) verified; COMB′'s visits-per-level bound needed q = O(d/n) also for jump moves in the ρ_J ≤ 1/8 regime (fixed: q ≤ 20d/n) and an explicit up-crossing argument (G* ≤ 1/(1 − 8q) ≤ 2).
* Iteration 114 (continued): PC-c′ ledger items 11 (BR, EW-flow, (★): needs d ≥ 39, since §56 replaced (d − 2)² by d²) and 13 (SV′: needs d ≤ n/408, not n/64) verified with constant-level corrections; a slice-inflow bookkeeping point in II.3 flagged for checking.
* Iteration 115: PC-c′ ledger: exactness (WA-cyc, WA-iter, Theorem I) verified and constructive. New gap 11′: the parameter computation across slices is under-specified. UW needs the multi-part inflow ι in the target's balance, while r ≤ 1 needs the target's weight before the source is fixed; quintuple-part moves and coincidences raise t, so no slice order fixes this. Efficiency only; candidate fixes recorded.
* Iteration 115 (continued): gap 11′ refined. Omitting the multi-part inflow from L would cost ≈ d³/(6n), so it must be included. Bounded weight ratios suffice (UW charges only variations), so r ≤ 1 is unnecessary. The same bookkeeping issue affects C-anchors and lateral anchors, whose weight ratio c_{s−1}/c_s ≈ μ/s < 1 above μ, so Lemma II's 'weight c ≤ actual' is unjustified there. Proposed design: fix the rates first and get h from WA-iter (always exact); efficiency then needs a new weight-consistency lemma. PC-c′ efficiency proof: real gap; exactness constructive.
* Iteration 116: second PC-c′ gap found (item 10). Lemma NC* treats all C-anchors with one mismatch r_ℓ = c_{ℓ−1}/c_ℓ, but an anchor created with k coincidences carries weight c_{ℓ−k}, so r^{(k)} ≈ (μ/ℓ)^k. For k = 2, NC*'s crude variation bound costs ≈ d³/n per low level, so a profile-type variation lemma for N_{C,2} (likely true, cost O(d³ log n/n²)) is needed. Also affects PC-c. Exactness is unaffected.
* Iteration 116 (continued): R1's q-slicing already fixes Σk², so gap 10 reduces to the lower-order E − min variation of N_{C,k} (likely small, needs a lemma). Exactness issue found (item 2′): R1's balance counts all C-anchors at c_{j−1}, but k-coincidence anchors carry c_{j−k} < c_{j−1} above the bulk, so an L built that way can violate (V2). Fix: true-weight balance (an order-4 recurrence) or the decoupled rates-then-WA-iter design. Recorded in pc_c_prime_check.md.
* Iteration 117: repair plan for route 1″ (pc_c_prime_check.md): design fix D1 counts anchors with k ≤ 2 coincidences at their true weights, which folds into BR's second-order form as U′_m = UB_m − N₁ and U′_J = UB_J − N₂, and omits k ≥ 3 from L (exactness kept; cost ≈ 16d⁵/n³, so the target is n^{3/5}). The k = 2 E − min lemma may cap the horizon at n^{4/7} (heuristic); to be computed exactly. Plausible outcome: a constructive exact sampler for d ≤ n^{c−δ}, c ∈ [4/7, 3/5].
* Iteration 117 (continued): horizon of the repaired route 1″, at leading order. The k = 2 anchors with one coincidence at each end have relative variation ≈ d/n (excluded adjacent pairs, d²·Σ_{u∼v}a_ua_v with mean 16j²d/n and minimum 0), costing ≈ d⁵/(4n³). That is the same n^{3/5} horizon as omitting k ≥ 3 and as the m = 4 cap. Target: repaired PC-c, a constructive exact sampler for d ≤ n^{3/5−δ}. PC-c′ (n^{2/3}) would need slicing by R′₂ as well.
* Iteration 118: PC-c ledger items 3 (INIT; Markov cap, no concentration needed), 4–7 (loop phase; total loss O(1/n) + 1/12, robust) and the Λ₀ tail (Markov instead of Chebyshev) verified.
* Iteration 118 (continued): resolution plan for gap 11′. Only main and jump need equal weights; other classes cost (w/c)·variation, which is cheap (r up to n^{1/5} affordable for multi-part classes at n^{3/5}). Design: lexicographically decreasing slice order, BR with inflow ι, w_T := min(source's own c, feasible). To prove: slice comparability of BR profiles, a starved-mass bound, and a WA-iter pass for upward coincidence classes (omitting them would cost ≈ d⁴/(4n²), too much past √n).
* Iteration 119: Lemma SC (slice comparability) proved. BR's c is a positive combination of products of per-level inputs, so adjacent slices' c-profiles agree within e^{1/2 + log 2}, and multi-part weight ratios are ≤ 4 in the bulk. Upward coincidence classes are handled by assume-and-verify: assumed lower-bound weights e^{−2}c, with a finite post-computation check, so exactness stays constructive and checkable. Starved-state mass O(d/n) is an estimate still to be formalised.
* Iteration 119 (continued): (★) verified under design D1 (U′_m ≥ UB_m(1 − 8d/n), so the margin survives). The assume-and-verify device covers every circular weight dependency, so the exactness of repaired PC-c is constructive and checkable.
* Iteration 120: obstruction found (§109). Route 1″ as designed loses e^{−Θ(d²/n)}: triples survive to the starved chain, where the forced over-weighted triple-part anchors cost ≈ 4/d per step, because clique-rich states push the per-stratum minimum down. PC-c and PC-c′ horizons withdrawn; route 1″ gives only O(√n). Fix: route 1‴ (Tri-slicing), open.
* Iteration 121: route 1‴ (Tri-slicing) audited class by class under the exact loss principle (notes/route1ppp_audit.md). No new obstruction at leading order. Binding terms: k = 2 coincidences, omitted k ≥ 3, and the m = 4 cap, all giving d ≤ n^{3/5−δ}. Six lemmas listed by risk; the first is the exact E − min of the 2-coincidence count.
* Iteration 121 (continued): numeric sanity check of class 3 of the route 1‴ audit (nc2_variation_check.py). Adjacent doubles lower the one-coincidence-at-each-end count by 960 against a predicted 1080 (n = 24, d = 5, j = 4), confirming the R′₂-type variation term that sets the n^{3/5} horizon.
* Iteration 122: correction to the route 1‴ audit. The 2- and 1-coincidence counts decrease in R′₂, so their minimum is at max R′₂ ≤ 8d(q + ℓ). Their costs are O(d³ log n/n²) and O(d³/n²), not 12d⁵/n³. Binding terms are now only the omitted k ≥ 3 class and the m = 4 cap (n^{3/5}); including k = 3 with m = 5 could reach n^{2/3}/polylog.
* Iteration 122 (continued): Lemma C2-var proved with crude constants. N₂ ≤ F₂, F₂ − N₂ ≤ 6d³Σa² + 16m²d³Σa, and F₂ is a profile function up to |Ψ| ≤ 36d²Σa², so E_σN₂ − min_σN₂ ≤ C_m d³(q + ℓ + (t + w)d). The cost needs visited-q and visited-t bounds. Flagged: surviving triples at small ℓ enter Σa² with the large factor (μ/ℓ)², to recheck.
* Iteration 122 (continued): the flagged t-term is real. Surviving triples placed adjacent give E − min ≈ 72td³ for the 2-coincidence count, costing ≈ 0.03d⁶/n³ at low levels. Fix D2: f-reject moves with ≥ 2 coincidences at levels j ≤ j* ≈ 0.04d⁶/n³, costing ≈ 2d⁸/n⁵, which is o(1) for d ≤ n^{5/8−δ}. Class 3 is then O(1) up to n^{3/5−δ}.
* Iteration 123: route 1‴ visited-statistics lemmas proved: VIS-t (E t ≤ t₀ + O(d⁴/n²)), VIS-q (E[Δq | σ] = −2q/j for main moves, so E q ≤ 2ℓ²/n + 16dℓ²/n²) and VIS-Tri. Class 6 reduced to a TRI-type codegree-moment lemma; class 1b (cross-Tri spread O(1/n²)) proved. Next: consolidated proof of Theorem PC-c‴ (constructive, 39 ≤ d ≤ n^{3/5−δ}).
* Iteration 123 (continued): started the consolidated proof of Theorem PC-c‴ (notes/pc_c3_proof.md). Part I specifies the algorithm REG‴ precisely: state space, strata (j, t, w, q, Tri), moves with D2, and parameter computation by assume, solve (BR in D1 form), verify, with a terminating fallback. Part II proves exactness for every n and d from (V1)/(V2), using only the deterministic count lemmas of Part III, so exactness is constructive.
* Iteration 124: found that assume-and-verify (pc_c3_proof.md I.5 v1; ledger 11′(iii)) is lossy past √n: an under-assumed weight costs (1 − ŵ/w)·share, so the e^{−1/n} cross-slice discount costs d²/(2n) and the upward class at e^{−2} costs ≈ d⁴/n². Also R1's self-model L can violate (V2). Fix: design G (§110). Rates come first, from the per-slice self-model. Then h comes from Lemma WA-max, which proves exactness for ANY rates and ANY valid lower bound ℓ, with no monotonicity, fixed point or verification needed. The asymptotic content moves entirely to efficiency (G1–G4). Exact check: experiments/design_g_exact.py.
* Iteration 125: pc_c3_proof.md Part IV.3 (G2) written. ℓ's main group is now a **monotone** split-merge LP, G = min of two linear forms; it is concave and positively homogeneous, so Stage 2 is the ordinary monotone iteration. New lemmas: SSW (share-weighted sandwich: ℓ responds to each source group in proportion to its share; Jensen/Hoeffding), FP (fixed-point recursion F = ln[(1−θ) + θDe^Φ] with F = ln(h*/h^self)), LD (level differences are local: |ln D| + (1−θ)|Φ + ln D| + share-weighted spreads, with jump and lateral shares O(d/n)), and SD (q/Tri shift differences via a maximum principle with supersolution 2Σδ̄). Corollary: main/jump mismatch |1 − r_J| = O(d² log n/n²); the global drift of F (≈ d⁴ log n/n²) is not a loss. The naive min/max sandwich would have accumulated level differences to ≈ d⁴/n². Box of virtual strata with uniform m for shift-covariance. Constants for SD's δ̄ are still to be fixed (they need G1 and Part III).
* Iteration 126: Lemma B-SPLIT (pc_c3_proof.md III.2) proved: B = Φ₀(j, t, w, q, Tri) + 2Q4 + R exactly, with 0 ≤ Q4 ≤ (md − 1)F and |R| ≤ R̄ explicit. Checked exactly against B-range″ on 84 multigraphs (experiments/b_split_check.py, test_lemma_B_split). design_g_exact.txt now includes n = 7: exactly uniform for every lower bound and sweep count. 78 tests pass.
* Iteration 127 (after the user asked why PC-c‴ rather than FULL): priority moved to FULL. §111 proves Lemma BETA-FACT (fixed-β factorisation of the exposure tree, exact check), reduces (E1)/(E2) at formula nodes to explicit one-row inequalities, and states the precise remaining gap: explicit one-sided bounds N ≤ C·formula at fallback children. Plan FULL-C: one-row Edgeworth with margin, a supersolution domination induction, and a boundary ladder. PC-c‴ paused.
* Iteration 128: fourth (adversarial) check pass of FULL's exactness chain (§112). Found and fixed one proof gap in QINV (a dropped t = 0 term; corrected constant, no downstream effect, numerics updated). Made explicit the LEAF-COIN coin in SAR-BF's acceptance stage. No other errors. Parts III–IV (running time only) not re-checked in this pass.
* Iteration 129: FULL-C probe (§113). Product-form bound U_PF = M*·Π_jP(PB_j = y_j): its one-step defect is 1 + O(1/m) on random and tame sequences (exact at m ≤ 14, importance sampling to m = 80; ≈ 1 + 0.8/m² for regular), but O(1) near the degree-polytope boundary. Lemma MIN-SUPER (proved) lets U = min(M*, penalised K·U_PF) absorb the boundary without fallback or hand-off. Exactness then reduces to explicit one-step and envelope inequalities (P3, P4), with [IM] needed only for the running time. Route 2's existing obstruction (O2, §6, §15) recorded in the accounting.
* Iteration 130 (user: "work out the constants"): effectiveness audit of Isaev–McKay complete. No ineffective step, and both imported theorems are explicit, so FULL's unknown threshold can be made explicit by (long) bookkeeping. Dependency map and order of work in notes/im_explicit.md (§114).
* Iterations 131–135: [IM] constants made explicit, step by step (im_explicit.md steps 1–5b): matrix bounds, cumulant bounds (EC, ECD), `applydaughter`, `truncatedsum`, `genbox`, the three cuts, `goodplaces`, §4.3 and Appendix B.
* Iterations 136–138: assembly. Theorem EIM (c_p = 17) and Theorem EEP; FULL's c₁, c₂ and K₃; closed forms for every remaining constant; four constant-level corrections; threshold script (ln m₁ ≤ 2.32·10⁹); Lemma FB-SUCC′. Theorem FULL restated in constructive form (§115).
* Iteration 139: second check pass, first half. Corrections 5–7 (constants of CD′, τ_J, a_RD); Part IV cutoffs evaluated; ln m₁ ≤ 2.3176·10⁹. All 81 tests pass.
* Iteration 140: second check pass, part 2. Correction 8 (Appendix B's lattice wrap; margin ρ₀/2 plus condition (WR)). ln m₁ ≤ 2.3176·10⁹ unchanged.
* Iterations 141–142: second check pass completed (MT, FC, exactness chain, all Appendix B lemmas). Corrections 9 and 10. ln m₁ ≤ 2.3176·10⁹.
* Iteration 142 (status): FULL is complete, constructive and written out. Self-checks: four passes of the exactness chain and two of the explicit constants; the last found only constant-level corrections. It has not been independently verified.
* Iteration 143: end-to-end SAR-FULL toy (experiments/full_toy.py). The real BASE, FB-fallback/LEAF-COIN, HAND-OFF/FB′/CPROB and formula-node SAR-BF components run as one sampler, with an oracle factory and K_m and B̃ calibrated so that (E1)–(E4) hold. The output passes the harness report at (2,)⁷ and (3,3,2,2,2,2). 82 tests pass.
* Iteration 144: [H]'s linear Bernoulli factory implemented (huber_factory.py, from arXiv:1308.1562 §2.2). The end-to-end SAR-FULL toy now runs with no oracle and passes the harness, including with FULL's slack m^{−2}. 84 tests pass.
* Iteration 145: Part IV (running time) re-checked, the one part the fourth exactness pass (§112) skipped.
  - KFOLD-λ: the extreme events force the stated deviations, with N_j − X_j ≤ co-degree in the co-degree case. The
    Chernoff bounds with h₁ = ½·min(h(θ_lo + 1/8), h(7θ_hi/8)) hold for 0.98D ≤ E X_j ≤ 1.01D.
  - ORDER: C(m̂ + k + 2, k) ≤ (2em̂/k)^k, and the stage sum is ≤ 2e^{−h₁D}/(h₁λ). This reproduces exp(−k(h₁D − log(12em̂C_s/(kh₁λ)))).
  - No corrections. Every part of FULL has now had at least one line-by-line self-check after its final rewrite; the
    exactness chain has had four and the explicit constants two.
