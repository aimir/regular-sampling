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

### 9.3 Towards Theorem PC-b: beyond √n via a product bound

The union bound wastes the structure. Rejection probabilities per step are tiny, so survival is
a product, not 1 minus a sum.

**Lemma J (survival product bound; proved).** Consider one phase of REG started uniformly in
some stratum. Let

  r̄(i) = P(the next step is t-, f- or b-rejected | P_t uniform in S_i),

and suppose r̄(i) ≤ r ≤ 1/2 for all i. Suppose also that the number of steps of the phase
exceeds T with probability at most η. Then

  P(no rejection in the phase) ≥ (1 − r)^T − η ≥ e^{−2rT} − η.

*Proof.*
* By the paper's uniformity invariant (Lemma `equalised` and Lemma `lunif`/`tunif`), conditional
  on no rejection up to step t and on i_t = i, P_t is uniform on S_i.
* So the conditional rejection probability at step t is r̄(i_t) ≤ r, and P(no rejection in the
  first min(T, end) steps) ≥ (1 − r)^T by induction.
* The event "no rejection in the phase" contains "no rejection in the first T steps, and the
  phase ends by step T". The second part fails with probability ≤ η. ∎

For phase 3 the b-rejection part of r̄(i) is exactly the per-stratum average that the paper
bounds. Given P_t uniform in S_i, the arrival probability at P is proportional to b_α(P). So
P(b-rejection) = ρ|S_{i′}|/(|S_i|·UB)·E_{unif S_{i′}}(b − LB), which is the summand of their
display at line 1103.

**Consequence (conditional).** Suppose the paper's per-stratum averages
r̄(i) = O(1/n + d²/n² + log²n/(dn)) remain valid when d²/n → ∞ slowly. Then each phase survives
with probability exp(−O(d²/n + d⁴/n² + d log² n/n)). For d ≤ C√n·(log n)^{1/4} that is at least
n^{−K(C)}. So REG would run in expected polynomial time for **d = O(√n·(log n)^{1/4})**, which is
beyond the √n boundary.

**Audit of the phase-3 per-stratum averages for large d²/n (done, their lines 1000–1105).**
* Their bound E b_A(P) − LB_A(i) = O(d⁶ + M₂d²) and the bound b_B(P) − LB_B(i) ≤ 16id(8id + 9d² + 3d³)
  are counting bounds that use only i ≤ i₁ = O(d²).
* The normalisations hold as follows:
  - LB_A(i) ≥ M₂²/2 ⟸ d(16i + 3d² + 9d) ≤ M₂/2 ⟸ d ≤ n/21 (with γ < 1);
  - LB_B(i) ≥ 8i(d−2)M₂ ⟸ 8id + 9d² + 3d³ ≤ (d−2)M₂/(2d) ⟸ d ≤ n/C.
* Hence the b-rejection contribution per step is O((d⁶ + M₂d²)/M₂² + (d/n)·id⁴/(idM₂)) = O(1/n + d²/n²)
  for all d ≤ n/C. There is no hidden use of d² = o(n).
* The f-rejection (line 968) and t-rejection (ε ≈ 4(1+γ)d²/n²) bounds per step are likewise
  O(1/n + d²/n²), and Lemma `steps` holds for d ≤ n/C.

**Design change for PC-b: a phase 0 instead of a lower bound on P(Y = 0).**
* For d⁴/n² ≈ log n the configuration model has Θ(log n) quadruple edges and
  Θ(√(log n)) double loops in expectation, and REG's initial set A_γ excludes both.
* Instead of lower-bounding P(none) by n^{−K}, enlarge the initial set to allow
  Q₄ ≤ B₄ quadruple edges and L₂ ≤ B_{L2} double loops, and add phase 0 before phase 1:
  - phase 0a switches away double loops;
  - phase 0b switches away quadruple edges.
* Each is a single-type, class-A phase in the same framework as phase 2, so it is uniform within
  strata by the same lemma.
* Phase 0b switching: take a quadruple edge uv with pairs {1,2},…,{7,8} (odd points in u) and four
  single-edge pairs {a_j, b_j}, and rewire to {u a_j}, {v b_j}. It is valid if all ten vertices
  are distinct and no new multi-edge or loop is created.
  - UB = 4!·2⁴·i·M₁⁴ (a crude labelled count);
  - LB = M₄² minus the counts of 4-stars that meet a multi-edge or each other, or have an
    adjacency v_{2j−1} ~ v_{2j};
  - per-step f- and b-rejection O(d/n);
  - O(log n) steps.
* With generous bounds B₄ = max(⌈log n⌉, ⌈20·E Q₄⌉) and B_{L2} likewise, initial acceptance is a
  positive constant by Markov. The remaining excluded structures (multiplicity ≥ 5, triple
  loops) have expectation O(d⁵/n³ + d³/n²) = o(1).

**Remaining steps for PC-b.**
0. Write out phase 0a and 0b with explicit UB and LB, and prove the per-step bounds.
1. *Re-verify the per-stratum averages for 1 ≪ d²/n ≤ √(log n).* Here i₁ ≈ d²/4 can exceed n, so
   vertices carry many double edges. The checks so far: line 968 still gives O(i/n²) per step;
   LB_B > 0 needs i < nd/8, which holds; LB_A > 0 needs 7d² < nd, which holds. Still unread:
   their lines 1000–1100 (b-rejection) and the general framework (their §3), to be checked in full.
2. *Initial acceptance ≥ n^{−K}.* Markov is no longer enough: we need P(no edge of multiplicity
   ≥ 4 and no double loop) ≥ n^{−K} when E[#] ≈ d⁴/(48n²) = O(log n). We also need upper tails for
   D, L and T: concentration of Lipschitz functions of a random pairing (McDiarmid's inequality for
   random matchings) gives P(D > 2·E D) ≤ exp(−Ω(d³/n)). For the lower bound, plan to prove
   P(Y = 0) ≥ exp(−(1+o(1))·E Y) by a switching argument on Y, the number of bad multi-edges.
   Alternatively, add a phase that switches away quadruple edges and double loops, in the style
   of phase 2.
3. Lemma 8 already gives #steps ≤ 17i₁ with probability 1 − O(n^{−2}). Its proof gives tails
   ≤ 2^t O(d/n)^{(t−i₁)/2}, so η ≤ n^{−K−1} for T = C′i₁.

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
