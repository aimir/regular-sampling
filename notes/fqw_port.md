# Porting the Fu–Qin–Wang spectral-gap proof to (non-bipartite) graphs

Working notes, 2026-12-17 (§4, §6, §7 updated and §8 added 2026-12-18). Source: W. Fu, Q. Qin, G. Wang, *Spectral Gap for the Binary
Fixed-Margin Swap Chain*, [arXiv:2606.22636v2](https://arxiv.org/abs/2606.22636) (FQW below).
Section and lemma numbers refer to FQW v2. All numerics are reproducible from this folder
(`experiments/`, outputs in `results/`).

## 0. Summary

| FQW step (bipartite) | Graph analogue | Status |
|---|---|---|
| Lemma 3.1: swap chain ≥ C(n,2)⁻¹ · row-pair heat bath | switch chain ≥ C(n−2,2)⁻¹ · vertex-pair heat bath | **Proved** (Lemmas 1–2 below; proof transfers verbatim) |
| Lemma 4.1: disjoint row-pair blocks commute, so three rows suffice | disjoint vertex-pair blocks **do not commute** in general | **Breaks** (Lemma 3). Replaced by the cut reduction (Theorem C): γ_H ≥ 4·gap(M)/C(n,2), where M is the random-cut resampling chain |
| — | cut chain M has gap ≥ 1/8 | **Conjecture M**: true for all 366 sequences with n ≤ 7 and regular n ≤ 9; sharp. Spectral route (§7): M is graded by degree; level 1 (edge indicators) is slowest; a rigorous local bound gives ≈ 0.24 on level 1 for regular graphs, n = 6–9 |
| Thm 5.1: three-row heat bath has gap ≥ 1/3 | three-vertex heat bath has gap ≥ 1/3 | **Proved** (Proposition T): every three-vertex model *is* an FQW three-row model, with at most one extra column |
| Thm 2.2 conclusion: γ_H ≥ C(m,2)⁻¹ | γ_H ≥ 2·C(n,2)⁻¹, all degree sequences | **Conjecture G**: true for all 366 graphical sequences with n ≤ 7, sharp |
| (regular margins) | d-regular: γ_H = 2/n exactly | **Conjecture R**: upper bound proved (Lemma 4); equality checked for n ≤ 8 (all d) and n = 9, d = 2 |

**Main proof route (§8).** A leave-one-out induction on Curveball (Lemma I, proved) reduces
the global step to one inequality about single rows, Hypothesis R:
Σ_v Var(E[f | N(v)]) ≤ 4 Var f, a Carlen–Lieb–Loss-type bound for graph realizations.
Hypothesis R gives γ_H ≥ 8/(n(n−1)(n−2)(n−3)) for every degree sequence. The sharper
Hypothesis R′ (S ⪯ 2I + Q; §8.5) gives γ_H ≥ 1/(C(n,2)·ln n). Both are sharp at 2-state
sequences and hold for all sequences checked (n ≤ 8), but neither is proved (§8.7).
§6–7 (cut chain, levels) are no longer needed on this route.

The vertex-pair heat bath is the undirected **Curveball** chain (one trade between two
vertices: shuffle their non-shared neighbours) of Carstens, Berger and Strona. FQW's two-row
heat bath is the bipartite Curveball chain.
[Carstens–Kleer, arXiv:1709.07290](https://arxiv.org/abs/1709.07290) compare Curveball with
the switch chain for binary matrices and directed graphs, not for simple undirected graphs. I
found no mixing analysis of undirected Curveball beyond that kind of comparison.

If Conjecture R holds, the standard switch chain on d-regular graphs (two uniform edges, one of
two rewirings) has gap ≥ (n−1)/(m(m−1)) with m = nd/2, so its lazy version has
t_mix(ε) = O(n² d³ log(n/d) + n d² log(1/ε)) for **every** d. This is polynomial, against the
d²³n⁸·(…) of Cooper–Dyer–Greenhill. The Curveball chain itself would mix in
O(n² d log(n/d)) trades of O(n) time each.

## 1. Setting and normalisations

Fix a graphical degree sequence (d_1, …, d_n) and let Ω be its set of labelled realizations,
with π uniform on Ω. Write x_uv ∈ {0,1} for the edge indicators.

* **Vertex-pair switch chain.** Lazy with probability 1/2. Otherwise choose a uniform pair
  θ = {a,b} and a uniform pair {u,v} ⊂ V∖θ. If (x_au, x_bv, x_av, x_bu) = (1,1,0,0) or (0,0,1,1),
  flip all four. Each legal switch (an alternating 4-cycle) is seen from exactly two
  (θ, {u,v}) choices, so it has probability 1/(C(n,2)·C(n−2,2)). The standard chain (two uniform
  distinct edges, one of two rewirings) gives each legal switch probability 1/(2·C(m,2)), where
  m = Σd_i/2. It has the same move graph, so γ_std = γ_vp · C(n,2)C(n−2,2) / (2C(m,2)).
* **Vertex-pair heat bath (Curveball).** Choose a uniform pair θ and resample all edges
  incident to θ uniformly, given the induced graph G[V∖θ]. Its transition matrix is
  P_H = C(n,2)⁻¹ Σ_θ E_θ, where E_θ = E[· | G[V∖θ]].

## 2. What ports: the comparison step

**Lemma 1 (a vertex-pair block is a Johnson slice).** Fix θ = {a,b} and H = G[V∖θ]. For
v ∉ θ, let r_v = d_v − deg_H(v) ∈ {0,1,2}, T = {v : r_v = 1} and U = {v : r_v = 2}. Then:

* x_ab = (d_a + d_b − |T|)/2 − |U| is determined by H;
* the conditional law of the edges at θ is uniform over S ⊆ T with |S| = k := d_a − x_ab − |U|.
  Here S = N(a) ∩ T, and N(b) ∩ T = T ∖ S.

For d-regular graphs, k = |T|/2.

*Proof.* Every v ∈ U is joined to both a and b, and every v ∈ T to exactly one of them. Hence
deg a = x_ab + |U| + |S| and deg b = x_ab + |U| + |T| − |S|. Adding the two gives x_ab, and the
first equation then gives |S|. Every S of that size is feasible, and each feasible S gives one
graph. ∎

This is FQW's two-row structure with an extra twist: the entry x_ab sits in both "rows", but
it is frozen.

**Lemma 2 (switch vs. heat bath).** γ_sw ≥ C(n−2,2)⁻¹ · γ_H (vertex-pair normalisation).

*Proof.* Same as FQW Lemma 3.1. Given θ and H, a switch with rows θ and columns {u,v} is
exactly the move S ↦ S − u + v with u ∈ S and v ∈ T∖S. So the conditional chain is a lazy
Bernoulli–Laplace chain on k-subsets of T, with {u,v} uniform from n − 2 elements. The path
coupling in FQW gives E[d(S₁,S₁′)] ≤ 1 − C(n−2,2)⁻¹, so its gap is ≥ C(n−2,2)⁻¹. Its
Dirichlet form therefore dominates C(n−2,2)⁻¹ Var_ν(g), which is the conditional heat-bath
Dirichlet form. Average over θ and H. ∎

Numerically, sw ≥ hb holds in every row of `results/fqw_port_*.tsv` (columns normalised as in
§5), and the ratio sw/hb is about 1.4–1.9 for the larger state spaces. The comparison is close
to tight.

## 3. What breaks: commutation of disjoint blocks

FQW Lemma 4.1 (Caputo's projection argument) uses E_θE_θ′ = E_θ′E_θ for disjoint row pairs.
That makes the cross terms a_θθ′ = ⟨R_θf, R_θ′f⟩ ≥ 0, and leaves only triples to check.

**Lemma 3.** Let θ = {a,b} and θ′ = {c,d} be disjoint and W = θ ∪ θ′. Condition on
H′ = G[V∖W]. Split the remaining variables into:

* Y₁: the edges θ–(V∖W), plus x_ab. These are F_θ′-measurable.
* Y₂: the edges θ′–(V∖W), plus x_cd. These are F_θ-measurable.
* Z: the 2×2 cross block (x_ac, x_ad, x_bc, x_bd). It is in neither σ-algebra.

The row sums of Z are fixed by Y₁, its column sums by Y₂, and its total e by either. So
π(Y₁, Y₂ | H′) ∝ 1[outside degrees consistent] · N(row(Y₁), col(Y₂)), where N counts 2×2 0/1
matrices with the given margins.

1. If e ∈ {0,1,3,4}, then N factorises, Y₁ ⊥ Y₂ given σ(H′, s, e) with s_v = x_av + x_bv, and
   that σ-algebra is in F_θ ∩ F_θ′. So E_θ and E_θ′ commute on that part of the space,
   exactly as in FQW.
2. If e = 2, N on row patterns {(2,0),(0,2),(1,1)} × column patterns is
   [[0,0,1],[0,0,1],[1,1,2]]. This has rank 2, so the conditional-independence argument fails.
   The blocks then do not commute in general.

The failure is real: max ‖[E_θ, E_θ′]‖ over disjoint pairs is 0.31–0.48 for many sequences
(column `comm`; it is 0 in the bipartite runs). The cause is that each edge variable belongs to
both of its endpoints' "rows". In the bipartite case every variable has exactly one row.

**But the conclusion survives, and it is global.** Let A = Σ_θ ‖R_θf‖², and let S_dis and
S_ovl be the sums of a_θθ′ over ordered disjoint and ordered overlapping pairs. Then
λ⁺_min(Σ_θ R_θ) = 1 + min_f (S_dis + S_ovl)/A, and γ_H = λ⁺_min / C(n,2). For every
sequence with n ≤ 7 and |Ω| ≤ 1200:

* min S_dis/A ≥ **1**. In the bipartite runs it is exactly 0.
* min S_ovl/A ≥ 0. This is the triple inequality, as in FQW.

Restricted to a single 4-vertex fibre, the analogous quantities can be **negative**: down to
−0.41 for S_dis, and the local 4-vertex heat bath can have λ⁺_min(Q^(W)) = 2/3 < 1. So no
local-to-global argument over 4-sets of the FQW type can work
(`experiments/local_four_vertex.py`, `results/local_four_vertex.txt`). The positivity of S_dis comes
from summing over the C(n−2,2) disjoint partners of each θ.

Heuristic: for f = x_uv, R_θf ≠ 0 exactly when θ contains one endpoint of uv, and many
disjoint pairs ({u,w}, {v,w′}) see the same fluctuation. The factor 2 in Conjectures G and R
has the same origin: each switch is visible from two vertex pairs.

## 4. The three-vertex model (graph analogue of FQW §5)

Fix T = {0,1,2} and G[V∖T]. Drop outside vertices whose residual degree towards T is 0 or 3.
Of the rest, p vertices have residual 1 and q have residual 2. A state is
(A₀⊔A₁⊔A₂ = P, B₀⊔B₁⊔B₂ = Q, t = (t₀₁, t₀₂, t₁₂)) with

  |A_i| − |B_i| + Σ_{j≠i} t_ij = D_i − q,

and the block for the pair T∖{i} conditions on F_i = σ(A_i, B_i). With t ≡ 0 this is exactly
FQW's three-row model. The graph model is the FQW model with a symmetric, zero-diagonal 3×3
block appended: t_ij is both "row i, column j" and "row j, column i".
Code: `regsamp/three_vertex.py`.

**Proposition T.** For every feasible (p, q, D), gap((P₀+P₁+P₂)/3) ≥ 1/3.

The proof is a reduction: the graph model is isomorphic, block structure included, to an FQW
three-row model. FQW Theorem 5.1 then applies unchanged.

*Proof.* Write e_T = t₀₁ + t₀₂ + t₁₂ and s_i = Σ_{j≠i} t_ij, the degree of i inside T.

1. *e_T is constant on the model.* Sum the three constraints a_i + (q − b_i) + s_i = D_i.
   Since Σa_i = p and Σb_i = q, this gives ΣD_i = p + 2q + 2e_T. (This is the 3-vertex case of
   a general fact: given G[V∖W], the number of edges inside W is determined.)
2. *t is a function of each row's data.* s_i = D_i − q − a_i + b_i is F_i-measurable. A graph on
   three labelled vertices is determined by its degree vector, so for fixed e_T the triangle
   t is determined by the vector s.
3. *Case analysis on e_T.*
   * e_T = 0 or 3: t is constant (empty or full). The model is FQW's with D or with D − 2.
   * e_T = 1: the unique edge is T∖{r} for a vertex r ∈ T, and s_i = 1 − [i = r]. Add a new
     element c* to Q and set B′_i = B_i ∪ {c*} if i = r, and B′_i = B_i otherwise. The map
     (A, B, t) ↦ (A, B′) is a bijection onto FQW's model with column sets P and Q ∪ {c*} and the
     same D: indeed a_i + (q+1) − |B′_i| = a_i + q − b_i + s_i = D_i. Because [i = r] = 1 − s_i
     is F_i-measurable and B_i = B′_i ∖ {c*}, it maps σ(A_i, B_i) onto σ(A_i, B′_i), FQW's row-i
     σ-algebra. It also maps uniform measure to uniform measure.
   * e_T = 2: the missing edge is T∖{r}, and s_i = 1 + [i = r]. Dually, add c* to P with
     A′_r = A_r ∪ {c*}. This gives FQW's model with column sets P ∪ {c*} and Q and margins
     D − 1, since a′_i + q − b_i = D_i − 1. The σ-algebras correspond as before.

So K₃ for the graph model is unitarily conjugate to K₃ for an FQW model, and FQW Theorem 5.1
gives gap ≥ 1/3. ∎

Check: `experiments/check_three_vertex_reduction.py` compares the full K₃ spectra of all 932
non-empty graph models with p + q ≤ 7 (202 / 264 / 264 / 202 with e_T = 0/1/2/3) against their
FQW equivalents (`regsamp.three_vertex.fqw_equivalent`). The largest eigenvalue difference is
1.8·10⁻¹⁵ (`results/three_vertex_reduction_check.txt`). The earlier scan
(`results/three_vertex_scan_*.tsv`, 1210 models with p + q ≤ 8) is consistent: minimum exactly
1/3, never below.

**Consequence for the global step.** The triple part of FQW Lemma 4.1 does not use commutation.
Summing the conditional inequality E{[Q^(T)f]² | G[V∖T]} ≥ E[f Q^(T)f | G[V∖T]] over triples
T gives S_ovl ≥ 0 for every degree sequence. This is now a theorem, matching the numerics
(min ovl = 0). Hence:

* γ_H ≥ 1/C(n,2) would follow from **S_dis ≥ 0** alone;
* Conjecture G (constant 2) is equivalent to S_dis + S_ovl ≥ A for all f.

The only missing piece is therefore the disjoint-pair term, where commutation fails
(Lemma 3).

## 5. Conjectures and consequences

Numerics (`experiments/fqw_port_checks.py`; `sw` = γ_sw·C(n,2)C(n−2,2), `hb` = γ_H·C(n,2)):

| range | sequences | min sw | min hb | min tri | min dis | min ovl |
|---|---|---|---|---|---|---|
| n = 4–6, all graphical | 88 | 2.000 | 2.000 | 1.000 | 1.000 | 0.000 |
| n = 7, all graphical | 278 | 2.000 | 2.000 | 1.000 | 1.000 | 0.000 |
| n = 8, d = 2, 3, 4 | 3 | 11.39 | 7.000 | 1.000 | — | — |
| n = 9, d = 2 (N = 30016; `experiments/hb_regular_n9.py`) | 1 | — | 8.000 | — | — | — |

(Sequences with a single realization are omitted. `dis`/`ovl` were computed only for
|Ω| ≤ 1200.)

**Conjecture G.** For every graphical degree sequence on n vertices, γ_H ≥ 2/C(n,2), and hence
γ_sw ≥ 2/(C(n,2)C(n−2,2)) in the vertex-pair normalisation.

Sharpness: (2,2,1,1,0,…,0) has two realizations differing by one switch. That switch is seen
from exactly two vertex pairs, so γ_H = 2/C(n,2). This is the graph version of FQW Remark 2.3.

**Lemma 4 (regular upper bound).** For d-regular graphs, each centred edge indicator
x_uv − d/(n−1) is an eigenfunction of Q = Σ_θ (I − E_θ) with eigenvalue n − 1. Hence
γ_H ≤ (n−1)/C(n,2) = 2/n.

*Proof.* By Lemma 1, k = |T|/2 in the regular case. So for θ = {u,w}, w ≠ v:
E_θ x_uv = (x_uv + x_wv)/2. This holds in all cases: if x_uv + x_wv = 1, then v ∈ T and v ∈ S
with probability 1/2; otherwise both sides equal x_uv. If θ ∋ both u and v, then x_uv is
frozen; if θ ∌ u, v, it is frozen too. Summing over the 2(n−2) pairs touching uv in exactly one
endpoint: Qx_uv = (n−2)x_uv − ½Σ_{w≠u,v}(x_wv + x_uw) = (n−1)x_uv − d. ∎

**Conjecture R.** For d-regular graphs, γ_H = 2/n exactly. It holds for n ≤ 8 (all d) and for
n = 9, d = 2.

Consequences of Conjecture R, with m = nd/2 and log|Ω| ≤ m log(e n/d):

* standard switch chain: γ_std ≥ (2/n)·C(n,2)/(2C(m,2)) = (n−1)/(m(m−1)), so
  t_mix(ε) ≤ (m(m−1)/(n−1))·(log|Ω| + log 1/ε) = O(n²d³ log(n/d) + nd² log 1/ε);
* Curveball: t_mix(ε) ≤ (n/2)(log|Ω| + log 1/ε) = O(n² d log(n/d)) trades. Each trade costs
  O(n) with adjacency bitsets, so the total time is O(n³ d log n). For d ≍ n that is
  O(n⁴ log n), against roughly n³¹ from Cooper–Dyer–Greenhill.
* Both mixing bounds use t_mix ≤ γ⁻¹(log|Ω| + log 1/ε) for a lazy chain. Making a chain lazy
  costs a factor 2. Curveball needs no laziness: P_H is an average of orthogonal projections,
  so it is positive semidefinite.

## 6. The global step: reduction to a cut chain

By Proposition T, what remains is exactly S_dis ≥ 0 (for γ_H ≥ 1/C(n,2)), or
S_dis + S_ovl ≥ A (for Conjecture G). Instead of attacking S_dis directly, this section
compares Curveball with a chain to which FQW applies across a cut.

### 6.1 The cut chain and Theorem C

**Cut chain M.** Put each vertex in L or R independently with probability 1/2. Then resample
all L–R edges uniformly, given G[L] and G[R]. Write Π_σ = E[· | G[L], G[R]] for the cut σ, and
M = 𝔼_σ Π_σ. Given G[L] and G[R], the L–R edges form a uniform bipartite graph with margins
given by the residual degrees. So Π_σ resamples a uniform element of an FQW state space.

**Theorem C (cut reduction).** With Q = Σ_θ (I − E_θ) as before,

  Q ⪰ 4 (I − M),  hence  γ_H ≥ 4·gap(M)/C(n,2)  and  γ_sw ≥ 4·gap(M)/(C(n,2)C(n−2,2))

(vertex-pair normalisation; then use Lemma 2).

*Proof.* Fix a cut σ = (L, R).

1. *Graph blocks dominate bipartite blocks.* For θ ⊆ L, the graph block E_θ conditions on
   G[V∖θ]. The bipartite row-pair block E^bip_θ of the L×R matrix conditions on G[L], G[R] and
   the cross edges of the rows L∖θ. Those are all pairs except the θ–R pairs, a superset of
   G[V∖θ]. Nested conditional expectations satisfy E_θ ⪯ E^bip_θ, so R_θ = I − E_θ ⪰ I − E^bip_θ.
2. *FQW on each fibre.* On each fibre of Π_σ, FQW Theorem 2.2 (row-pair heat bath with |L| rows)
   says every positive eigenvalue of Σ_{θ⊆L}(I − E^bip_θ) is ≥ 1. FQW Proposition 2.1 says its
   kernel is the constants on the fibre. Hence Σ_{θ⊆L}(I − E^bip_θ) ⪰ I − Π_σ. This is trivially
   true if |L| ≤ 1, since then the fibre is a single point.
3. *Both sides.* The same holds with rows and columns swapped (θ ⊆ R). Together:
   Σ_{θ⊆L} R_θ + Σ_{θ⊆R} R_θ ⪰ 2(I − Π_σ).
4. *Average over σ.* Each pair θ lies on one side with probability exactly 1/2, so
   ½·Q ⪰ 2(I − M). ∎

Numerical check (`experiments/cut_chain.py all`, `results/cut_chain_all_n7.tsv`): for all 366
sequences with n ≤ 7, the smallest eigenvalue of Q − 4(I − M) is 0 (|·| ≤ 2·10⁻¹⁴). The
reduction loses a factor 3.7–4.8 against the true λ⁺_min(Q).

### 6.2 Conjecture M

**Conjecture M.** gap(M) ≥ 1/8 for every graphical degree sequence.

| range | min gap(M) | where |
|---|---|---|
| all 366 sequences, n ≤ 7 | 0.1250 | (2,2,1,1): two states, one switch |
| d-regular, n = 7 (d = 2, 4) | 0.3182 | |
| n = 8, d = 2 / d = 3 | 0.3411 / 0.3497 | N = 3507 / 19355 |
| n = 9, d = 2 | 0.3592 | N = 30016 |

(`results/cut_chain_gaps_regular.txt`.)

Sharpness: in (2,2,1,1) the only move is the switch ac,bd ↔ ad,bc. A cut resamples it only if
it separates {a,b} from {c,d}, which has probability 2/16, and then it moves with probability
1/2. So gap(M) = 2·(1/16) = 1/8.

For regular graphs, the slow modes of M are again close to the edge indicators: their Rayleigh
quotients are 0.3203, 0.3428, 0.3500, 0.3606 for the four regular rows above. For an edge uv,
1 − ⟨x_uv, M x_uv⟩/Var = ½ · 𝔼[Var(x_uv | cut fibre)] / Var(x_uv), where the ½ is the
probability that uv is cut. The conditional variance should tend to the unconditional one,
which suggests gap(M) → 1/2 for regular graphs.

**Consequence.** Conjecture M with Theorem C gives, for **every** degree sequence:

* γ_H ≥ 1/(2C(n,2)): Curveball mixes in O(n²·log|Ω|) = O(n³ d log(n/d)) trades for d-regular;
* standard switch chain: γ_std ≥ 1/(4C(m,2)), so t_mix = O(m³ log(n/d)) = O(n³d³ log(n/d)).

These are a factor ~n weaker than Conjecture R gives for regular graphs, but they cover all
degree sequences.

### 6.3 What does not work (for proving Conjecture M)

* **Exact one-move couplings.** For two graphs one switch apart, a random cut separates the
  switch w.p. 1/8 (coalesce) and contains it on one side w.p. 1/8 (couple identically). In the
  other 3/4 of cuts, the two fibres are bipartite margin problems that differ by a hinge move
  or by +2 edges. If the two uniform laws could always be coupled along a single hinge move or
  along containment, M would contract by exactly 7/8. But such couplings often do not exist:
  `experiments/bipartite_couplings.py` finds failures in 84 of 436 hinge cases and 269 of
  507 containment cases with at most 3×3 matrices (`results/bipartite_couplings_3x3.txt`).
* **One-step W1 contraction in the switch metric.** The exact path-coupling constant
  max_{G∼G′} 𝔼_σ W1(Π_σ(G,·), Π_σ(G′,·)) is < 1 for n ≤ 5 (worst 0.958). For n = 6 it exceeds 1
  (up to 1.073 at (4,3,3,2,2,2); sequences with ≤ 120 realizations checked), although gap(M) ≥ 1/8 there
  (`experiments/cut_chain_w1.py`, `results/cut_chain_w1_*.txt`). So a coupling proof needs a
  different metric or several steps.

### 6.4 Routes to Conjecture M

1. **Block factorisation over the cut space.** Conjecture M is the variance factorisation
   Var f ≤ 8·𝔼_σ 𝔼[Var(f | G[L], G[R])], with blocks given by a uniform element of the cut
   space of K_n. Results in this style (Chen–Liu–Vigoda and others) go through spectral
   independence of a suitable auxiliary measure. Their usual single-site form is unavailable,
   because single pairs are frozen.
2. **Low-degree spectral analysis.** The slow modes are close to edge indicators. Showing
   that M contracts degree-1 functions by ≈ ½ and higher-degree parts faster would be a
   Fourier-type proof. The exact formula for 𝔼[x_uv | fibre] in a uniform bipartite graph is
   the obstacle.
3. **Iterating the sandwich.** Use R_θ ⪰ ½(R^bip_θ + R^side_θ), where R^side_θ is graph
   Curveball inside one side. This gives Q ⪰ 2𝔼_σ[(I − Π_σ) + (κ/2)(I − Π_{¬L}) + (κ/2)(I − Π_{¬R})]
   with κ from induction on n. For a fixed cut all three projections preserve the cross-degree
   vector, so the averaging over cuts must do the remaining work. This is a recursion with a
   projection chain on cross-degree profiles.
4. **Direct attack on S_dis** (the original route 1). It is still open; Theorem C sidesteps it.

## 7. Spectral route to Conjecture M

### 7.1 M is graded by degree

Let V₁ be the span of the centred edge indicators x_uv − 𝔼x_uv, as functions on Ω, and V₂
the span of products x_e x_f, projected off constants and V₁. (Pairs of adjacent and of
disjoint edges span the same space modulo V₁, because the degrees are fixed.) For every
sequence with n ≤ 7 and 3 ≤ |Ω| ≤ 600 (330 sequences; `experiments/cut_chain_degree_split.py`,
`results/cut_chain_degree_split_*.tsv`):

* the top non-constant eigenvector of M has ≥ 96% of its mass in V₁ (≥ 98.7% for the regular
  cases up to n = 9);
* the compression of M to V₁⊥ is never slower than its compression to V₁;
* in the five cases checked (n = 6, 7), the top mode of V₁⊥ lies ≥ 94% in V₂
  (`experiments/cut_chain_complement_modes.py`);
* the off-diagonal block ‖P_{V₁⊥} M P_{V₁}‖ is at most 0.062 (0.018 for regular graphs).

| regular case | N | gap(M) | gap on V₁ | gap on V₁⊥ | off-diag | two-block bound |
|---|---|---|---|---|---|---|
| n = 6, d = 2 | 70 | 0.2909 | 0.2917 | 0.3966 | 0.0109 | 0.2905 |
| n = 7, d = 2 | 465 | 0.3182 | 0.3203 | 0.4649 | 0.0182 | 0.3180 |
| n = 8, d = 2 | 3507 | 0.3411 | 0.3428 | 0.5187 | 0.0182 | 0.3409 |
| n = 8, d = 3 | 19355 | 0.3497 | 0.3500 | 0.5229 | 0.0086 | 0.3496 |
| n = 9, d = 2 | 30016 | 0.3592 | 0.3606 | 0.5515 | 0.0172 | 0.3591 |

For the uniform product measure on {0,1}^{pairs}, M acts on the Fourier character χ_S by
P(every pair of S is uncut). So level 1 has gap exactly 1/2, and every level ≥ 2 has gap 3/4.
The graph numbers move toward these values as n grows.

**Two-block lemma (standard).** Let H = V ⊕ W be orthogonal, M self-adjoint,
a = λ_max(P_V M P_V), b = λ_max(P_W M P_W) and c = ‖P_W M P_V‖. Then
λ_max(M|_H) ≤ (a+b)/2 + √(((a−b)/2)² + c²).

Applied with V = V₁ and W = V₁⊥ (mean-zero), this is within 0.0004 of the true gap for regular
graphs and within 0.023 for all sequences above. So Conjecture M reduces to three estimates:

* (L1) a level-1 gap bound;
* (L⊥) the complement is at least as fast;
* (X) the leakage c is small.

### 7.2 Level 1 for regular graphs

**Lemma S1 (scalar compression).** For d-regular graphs, P_{V₁} M P_{V₁} = (1 − g₁)·I on V₁, with

  g₁ = 𝔼_σ[ 1{σ separates u, v} · 𝔼 Var(x_uv | G[L], G[R]) ] / Var(x_uv)   (any u ≠ v).

*Proof.* M commutes with the S_n action, since the uniform law on d-regular graphs and the
uniform random cut are both invariant. V₁ is the image of the permutation module on pairs,
M^{(n−2,2)} ≅ S^{(n)} ⊕ S^{(n−1,1)} ⊕ S^{(n−2,2)}. On Ω the trivial and (n−1,1) parts vanish:
they are spanned by Σ_e x_e and by the degrees, which are constant. Hence V₁ ≅ S^{(n−2,2)} is
irreducible, with dim V₁ = n(n−3)/2 (confirmed: 9, 14, 20, 27 for n = 6, …, 9). The compression
is S_n-equivariant, so it is a scalar by Schur's lemma. Evaluate it at f = x_uv − p. ∎

**Lemma S2 (local lower bound).** For a cut σ with u ∈ L, v ∈ R, and any a ∈ L∖{u}, put

  T = {w ∈ R : x_uw ≠ x_aw},  k = #{w ∈ T : x_uw = 1},  φ_ua = (k/|T|)(1 − k/|T|).

Then Var(x_uv | G[L], G[R]) ≥ 𝔼[1{x_uv ≠ x_av} φ_ua | G[L], G[R]]. The same holds with rows
and columns exchanged (b ∈ R∖{v}). Hence

  g₁ ≥ L₁ := 𝔼_σ[1{sep} · max(row bound, column bound)] / (p(1−p)),

where the row bound averages 𝔼_G[1{x_uv ≠ x_av} φ_ua] over a ∈ L∖{u}.

*Proof.* Law of total variance with the finer σ-algebra of FQW's row-pair block {u, a} in the
cut matrix: given every pair except {u,a}×R, the set S = N(u) ∩ T is a uniform k-subset of T,
by Lemma 1 applied to the bipartite fibre. ∎

Numerically (`experiments/level1_bound.py`, `results/level1_bound.txt`):

| n, d | 6, 2 | 7, 2 | 8, 2 | 8, 3 | 9, 2 |
|---|---|---|---|---|---|
| L₁ (rigorous lower bound) | 0.2455 | 0.2525 | 0.2443 | 0.2520 | 0.2427 |
| g₁ (exact) | 0.2917 | 0.3203 | 0.3428 | 0.3500 | 0.3606 |

L₁ ≈ 1/4 does not decay with n. Here is why. Fix G, u, a, v with x_uv ≠ x_av and average over
the random cut only. Let α = |N(u)∖(N(a) ∪ {a,v})| and β = |N(a)∖(N(u) ∪ {u,v})|. Then
k = X + [x_uv = 1] and |T| − k = Y + [x_av = 1], with X ~ Bin(α, ½) and Y ~ Bin(β, ½) independent.
So φ = ab/(a+b)² ≥ ¼ · min(a,b)/max(a,b) with a, b these two counts. This is bounded below
unless α or β is O(1), i.e. unless codeg(u,a) ≥ d − O(1). Two counting facts help:

* given x_uv, the number of a with x_uv ≠ x_av is deterministic (n − 1 − d or d);
* Σ_a codeg(u,a) = d(d − 1), so u has at most d(d−1)/(d−C) ≈ d + C near-twins.

**What would finish level 1 for regular graphs.** Show that, for uniform G, the a's with
x_uv ≠ x_av are rarely near-twins of u. For d ≤ n/2 the typical codegree is about d²/n ≤ d/2,
so this is a codegree-concentration statement for random regular graphs. It is known in
parts of the range and is natural to attack with switchings. For d = O(1), α, β ∈ [1, d]
gives 𝔼φ ≥ c(d) > 0 (0.118 when α = β = 1); the only bad pairs are those with α = 0 or β = 0.

### 7.3 What is still open in the spectral route

* **(L⊥) Levels ≥ 2.** The product benchmark is 3/4; the graph values are 0.40–0.55 and
  increasing. A proof needs a level-2 analogue of Lemma S2. Plausibly the same total-variance
  trick works with the row-pair blocks through both edges of a 2-edge function, but cross terms
  between the two edges must be handled.
* **(X) Leakage.** M does not preserve V₁. The leakage is ≤ 0.062 numerically but has no proof.
  For regular graphs it is an S_n-equivariant map from S^{(n−2,2)} into V₁⊥. Schur's lemma
  confines it to the (n−2,2)-isotypic part of V₁⊥, a finite-dimensional problem for each n.
* **Non-regular sequences.** The compression to V₁ is a matrix, not a scalar. Lemma S2 still
  gives an explicit lower quadratic form (a hypergeometric variance in each row-pair block),
  but it must be compared with the covariance form of the edge indicators.

## 8. Proof architecture: leave-one-out induction (Carlen–Carvalho–Loss scheme)

The level decomposition of §7 cannot be finished as a proof. Bounding M on V₁⊥ is the whole
problem again, and M does not preserve levels. The following induction, modelled on
Carlen–Carvalho–Loss's proof of the spectral gap of Kac's master equation (Acta Math. 191,
2003), works directly on Curveball. It isolates a single inequality about single rows as the
only missing ingredient.

### 8.1 Lemma I

Notation. For a graphical sequence d on n vertices with |Ω| ≥ 2:

* λ(d) is the smallest positive eigenvalue of Q = Σ_θ (I − E_θ), so that γ_H = λ(d)/C(n,2);
* λ_k = inf λ(d) over sequences on k vertices with at least two realizations;
* E_v = E[· | N(v)] is conditioning on the row of v;
* for weights w (a probability vector on V), S_w = Σ_v w_v E_v, s_w(d) = λ_max(S_w) on
  mean-zero functions, and m_w = min_{a≠b} (w_a + w_b). Write s(d) = n·s_unif(d) =
  λ_max(Σ_v E_v).

**Lemma I.** For every d on n ≥ 3 vertices and every w,

  λ(d) ≥ λ_{n−1} · (1 − s_w(d)) / (1 − m_w).

With uniform weights: λ(d) ≥ λ_{n−1} · (n − s(d)) / (n − 2).

*Proof.*

1. *Fibres.* Fix v. The fibres {N(v) = N} of Ω are the realization spaces of the residual
   sequences d − 1_N on V∖v, with uniform measure.
2. *Finer blocks.* For θ ⊆ V∖v, let Ẽ^{(v)}_θ = E[· | N(v), G[V∖v∖θ]]. This is the
   (n−1)-vertex Curveball block on each fibre. Its σ-algebra contains σ(G[V∖θ]), since it
   adds the pairs between v and θ. So Ẽ^{(v)}_θ ⪰ E_θ and I − Ẽ^{(v)}_θ ⪯ R_θ.
3. *Induction on fibres.* Curveball is irreducible on every realization space (it contains
   every switch). So on each fibre the operator Q^{(v)} := Σ_{θ⊆V∖v}(I − Ẽ^{(v)}_θ) has
   kernel equal to the fibre constants and positive eigenvalues ≥ λ_{n−1}. A fibre with a
   single point contributes 0 ⪰ 0. Hence Q^{(v)} ⪰ λ_{n−1}(I − E_v).
4. *Sum over v.* Σ_v w_v Q^{(v)} ⪯ Σ_θ (Σ_{v∉θ} w_v) R_θ = Σ_θ (1 − w_θ) R_θ ⪯ (1 − m_w) Q,
   using R_θ ⪰ 0.
5. *Combine.* (1 − m_w) Q ⪰ λ_{n−1}(I − S_w). On mean-zero f this gives
   ⟨f,Qf⟩ ≥ λ_{n−1}(1 − s_w)/(1 − m_w) · ‖f‖². ∎

With uniform weights the denominator 1 − 2/n is the Carlen–Carvalho–Loss compensation: each
pair is avoided by n − 2 of the n leave-one-out systems.

FQW is not used anywhere on this route. (Proposition T remains true, but it is not needed.)

### 8.2 What Lemma I gives

**Base case.** λ_4 = 2. The sequences on 4 vertices with ≥ 2 realizations are (2,2,2,2),
(2,2,1,1) and (1,1,1,1), with λ = 3, 2, 3: a 3- or 2-state computation by hand.

**Corollary I-a (polynomial, all degree sequences).** Suppose

> **Hypothesis R.** For every graphical sequence on n vertices and every f,
> Σ_v Var(E[f | N(v)]) ≤ 4 Var(f), i.e. s(d) ≤ 4.

Then λ_n ≥ λ_{n−1}(n − 4)/(n − 2) for n ≥ 5. Telescoping gives
λ_n ≥ 2·Π_{k=5}^{n}(k−4)/(k−2) = 4/((n−2)(n−3)), so

  γ_H ≥ 8 / (n(n−1)(n−2)(n−3)).

The consequences, with m = nd/2 and log|Ω| ≤ m log(en/d):

* Curveball: t_mix = O(n⁵ d log(n/d)) trades.
* Standard switch chain: γ_std ≥ γ_H·C(n,2)/(2C(m,2)) ≥ 4/((n−2)(n−3)m(m−1)), so
  t_mix = O(n⁵ d³ log(n/d)) (lazy version).

Compare Cooper–Dyer–Greenhill's d²³n⁸·(…). Both bounds hold for **every** d, and indeed for
every degree sequence.

**Corollary I-b (sharp order).** Suppose that for every d on n ≥ n₀ vertices there are weights
w with (1 − s_w)/(1 − m_w) ≥ 1 − δ_n, where Σ_n δ_n < ∞. Then λ_n ≥ λ_{n₀}·Π(1 − δ_k) > 0, so
γ_H ≥ c/C(n,2) — Conjecture G up to the constant.

* Uniform weights give δ_n = (s − 2)/(n − 2). So s(d) ≤ 2 + O(n^{−ε}) for all d would suffice.
* Rigid sequences have s = 4 (below), so they need non-uniform weights. For example, for
  (2,2,1,1,0,…,0), w uniform on the isolated vertices gives s_w = 0, m_w = 0 and ratio 1.

### 8.3 Hypothesis R: what is known

* **Sharpness of 4.** For (2,2,1,1,0^{n−4}) the two realizations differ by one switch on
  {a,b,c,d}. Each of the four rows N(a), …, N(d) determines the state, and the other rows are
  constant. For the centred state indicator f, S f = 4f, so s = 4 exactly. The same holds for
  (1,1,1,1,0,…) and (2,2,2,2,0,…).
* **Product-measure analogue: s = 2.** For independent edges, write the Hoeffding (ANOVA)
  decomposition f = Σ_A f_A over sets of pairs. Then ‖E[f | star(v)]‖² = Σ_{∅≠A⊆star(v)} ‖f_A‖².
  A non-empty set of pairs lies in at most two stars, and in two only if it is a single pair.
  So Σ_v ‖E[f|star v]‖² ≤ 2‖f‖², with equality on level 1. The hope is that the degree
  constraint costs at most a further factor 2. For permutations (1-regular bipartite graphs),
  Carlen–Lieb–Loss-type inequalities show that the row constraint costs only a bounded factor;
  I have not rechecked their exact constants here.
* **Regular graphs: reduction to the codegree law.** s = λ_max(T*T), where T*T acts on
  ⊕_v L²₀(N(v)) with off-diagonal blocks T_uv g = E[g(N(v)) | N(u)]. For d-regular graphs the
  joint law of (N(u), N(v)) is invariant under Sym(V∖{u,v}), and orbits of pairs of subsets
  are labelled by their intersection size. So the joint law, and hence s, is determined by the
  distribution of (x_uv, codeg(u,v)). Each row space is a Johnson slice J(n−1, d), so T*T
  splits into finitely many small blocks per S_n-isotypic type, with entries given by Hahn
  polynomial moments of the codegree law. **Caveat:** the induction needs Hypothesis R for
  the non-regular fibres d − 1_N too, so the regular case alone does not close the argument.
* **Numerical status (sanity check only).** s ≤ 4 for every sequence with n ≤ 7, with equality
  only at sequences with 2–3 realizations. For regular graphs s = 3.0, 2.77, 2.54, 2.41, 2.35
  for n = 5–9, consistent with s = 2 + O(1/n)
  (`experiments/row_decorrelation.py`, `results/row_decorrelation.txt`). Lemma I's operator
  inequality holds to 10⁻¹³ on all 361 sequences with n = 5–7 (`experiments/check_lemma_I.py`).

### 8.4 How one might prove Hypothesis R

Write g_v = E[f | N(v)], so s = sup Var(Σ_v g_v)/Σ_v Var(g_v) over row functions (duality:
‖T‖² = ‖T*‖²). Split each covariance through the shared pair:

  Cov(g_u, g_v) = Cov(E[g_u | x_uv], E[g_v | x_uv]) + E[Cov(g_u, g_v | x_uv)].

* The first term is the "shared-edge" part. By Cauchy–Schwarz and Bessel, its total is at most
  max_u λ_max(Corr(x_uv : v ≠ u)) · Σ Var(g_u). On a uniform slice the correlation matrix has
  λ_max = 1 + 1/(n−2). This term is what produces the 2.
* The second term is the conditional dependence between rows u and v through the degree
  constraints of the other vertices. Hypothesis R needs its total to be at most
  (2 − o(1))·Σ Var(g_u); Corollary I-b needs o(1). A crude Schur test gives only O(1),
  because single-row correlations are O(1/n) and there are n rows. So the proof must exploit
  sign cancellations or structure, as Carlen–Lieb–Loss do for permutations.

A natural first target is Hypothesis R on a class closed under taking fibres (all graphical
sequences), proved by a second leave-one-out induction on s(d) itself. That is how
Carlen–Carvalho–Loss treat the "average of projections" operator in the Kac model.

### 8.5 The better target: Hypothesis R′ (S ⪯ 2I + Q)

Lemma I needs S to be small only on functions whose Curveball energy ⟨f,Qf⟩ is small. The
right hypothesis compares S with Q rather than with a constant.

> **Hypothesis R′.** For every graphical degree sequence and every mean-zero f,
>   Σ_v ‖E[f | N(v)]‖² ≤ 2‖f‖² + Σ_θ ‖f − E_θ f‖²,  i.e.  S ⪯ 2I + Q on L²₀.

**Theorem L (conditional on R′).** If R′ holds for all sequences on ≤ n vertices, then

  λ_n ≥ 1/(H_{n−2} − 1) ≥ 1/ln(n−2),  hence  γ_H ≥ 1/(C(n,2)·ln n)

for every degree sequence. Here H_m is the m-th harmonic number.

*Proof.* Lemma I with uniform weights gives (n−2)⟨f,Qf⟩ ≥ λ_{n−1}(n‖f‖² − ⟨f,Sf⟩). By R′,
the right side is ≥ λ_{n−1}((n−2)‖f‖² − ⟨f,Qf⟩). So (n−2+λ_{n−1})·λ_n ≥ λ_{n−1}(n−2),
i.e. 1/λ_n ≤ 1/λ_{n−1} + 1/(n−2). With λ₄ = 2:
1/λ_n ≤ ½ + Σ_{j=3}^{n−2} 1/j = H_{n−2} − 1 ≤ ln(n−2). ∎

Consequences for d-regular graphs (m = nd/2):

* Curveball: t_mix = O(n³ d log n · log(n/d)) trades.
* Standard switch chain: γ_std ≥ λ_n/(m(m−1)), so t_mix = O(n³ d³ log n · log(n/d)).

This is within a log of the order that Conjecture R would give for regular graphs, and it
covers every degree sequence.

**Sharpness of R′ (proved).** Let Ω = {G, G′} with G, G′ one switch apart (rows {a,b},
columns {c,d}), and let f = ±1 be the state.

* Exactly the rows of a, b, c, d distinguish the two states, so Sf = 4f.
* E_θ moves f exactly when G and G′ agree off θ, i.e. when every changed pair
  {ac, ad, bc, bd} touches θ. That happens only for θ = {a,b} and θ = {c,d}, so Qf = 2f.

Hence ⟨f,Sf⟩ = 4 = 2 + 2 = ⟨f,(2I+Q)f⟩. The same holds for products of independent 2-state
gadgets. For independent edges (no degree constraint), S ⪯ 2I by the Hoeffding argument of §8.3,
so R′ holds with room to spare.

**Evidence** (`experiments/check_R_prime.py`, `results/check_R_prime.txt`). Consider the
smallest c with S ⪯ 2I + cQ:

* it is ≤ 1 for all 366 sequences with n ≤ 7 and all 988 sequences with n = 8 and
  ≤ 1500 realizations;
* c = 1 exactly at 2-state sequences;
* for regular graphs c = 0.67, 0.25, 0.15, 0.09, 0.06 for n = 4, …, 8.

### 8.6 Proof attempts for R / R′ and why each falls short

1. **Partite-complex reformulation (proved, exact).** Treat each vertex as a colour whose
   label is its row N(v). Then the realizations form a partite simplicial complex, and S has
   the same nonzero spectrum as I + (n−1)P₁ on per-colour mean-zero functions. Here P₁ is the
   colour-changing walk on labels. So s(d) = 1 + (n−1)μ, with μ the second eigenvalue of P₁.
   The link of a label is the realization complex of the residual sequence on n−1 vertices.
2. **Garland recursion (proved).** Let g be a top eigenvector of T*T: E_v(Σ_u g_u) = s g_v.
   Apply the (n−1)-vertex bound inside each fibre of N(w), keep the mean terms exactly and sum
   over w. This gives

     s(n − s) ≤ s_{n−1}·(n − 1 − b),  b = Σ_w Σ_{u≠w} ‖E_w g_u‖² / Σ_u ‖g_u‖².

   *Proof sketch.* In the fibre N(w) = N, Var_N(Σ_{u≠w} g_u) ≤ s_{n−1} Σ_{u≠w} Var_N(g_u).
   Take expectations, sum over w, and use ‖F‖² = sA and Σ_w ‖E_w F‖² = s²A for
   F = Σ g_u, A = Σ‖g_u‖². ∎
   The recursion is tight for independent edges (s = 2, b = 1) and for rigid gadgets (s = 4,
   b = 3). But to propagate s ≤ σ it needs b ≥ σ − 1. Product-like structure has b ≈ 1, so
   with s_{n−1} = 4 coming from rigid fibres it only gives s_n ≤ 4 + 8/(n−4). That is a
   divergent harmonic accumulation. Standard trickle-down (Oppenheim) is the special case
   b = 0 and diverges faster.
3. **Leave-one-out on S alone.** Bounding ‖E_u f‖² by the two-row projection
   ‖E[f | N(u), N(w)]‖² counts the fibre means n − 1 times. After summing over w the inequality
   degenerates to ⟨f,Sf⟩ ≤ n‖f‖² + O(⟨f,Qf⟩).
4. **Local splittings of R′.** Neither of the natural candidates is positive semidefinite:
   * per pair: (2/C(n,2))I + R_θ − (E_a+E_b)/(n−1) ⪰ 0 fails at f = x_ab, since θ = {a,b}
     freezes x_ab;
   * per vertex: (2/n)I + ½ D_v − E_v ⪰ 0 fails at the rigid gadget, where the "2I" budget
     sits on vertices whose rows are constant.

   So R′ cannot come from a sum of local positive pieces of these forms.

### 8.7 Status

* **Proved:** Lemma I; Theorem L (R′ ⇒ γ_H ≥ 1/(C(n,2) ln n)) and Corollary I-a
  (R ⇒ γ_H ≥ 8/n⁴); sharpness of R and R′; the partite reformulation; the Garland recursion.
* **Open:** Hypothesis R′ (or R) for general degree sequences. Either one, with Lemma I and
  Lemma 2, would give polynomial mixing of the switch chain for every degree sequence of simple
  graphs. As far as I know that is open; FQW settle the bipartite case. So R′ should be
  regarded as a substantial conjecture, not a routine lemma.
* **Update (§8.9):** single-row R′ is proved for regular sequences (Theorem SR-reg), together
  with Hypothesis R on single-row functions (constant 4). Lemma Z shows R′ can fail only on
  functions correlated with every row. The non-regular single-row case and the cross term
  remain open.
* **Update (§8.8):** the weighted Garland recursion reduces R′ exactly to "conditioning on
  a row never increases the R′ deficit" (X_w ⪰ 0), and further to single-row R′ plus a cross
  term. Both hold numerically and neither is proved.
* **Most promising directions for R′:**
  (i) a weighted Garland recursion that keeps the cross-term b and weights each fibre by its
  own s(d^N), so that rigid fibres, which carry little variance, do not dominate;
  (ii) the dual form ⟨F, (2I+Q)⁻¹F⟩ ≤ Σ‖g_v‖² for F = Σ g_v, which isolates the smooth part of
  F;
  (iii) for dense near-regular sequences, uniform asymptotic enumeration (McKay–Wormald,
  Isaev–McKay) of two-row joint laws. This would need errors o(1/n) per pair of rows.

### 8.8 Weighted Garland recursion for R′

**What "weighting" can and cannot do.** Weighting each fibre by its own R′ constant is vacuous:
the constant 2 is uniform and attained at rigid fibres. The gain comes from keeping, exactly,
the two terms the crude recursion threw away:

* the row overlaps κ_uw = ‖E_u f‖² + ‖E_w f‖² − ‖E_{uw} f‖², where E_{uw} = E[· | N(u), N(w)];
* the block information gains δ_{w,θ} = ‖Ẽ^{(w)}_θ f‖² − ‖E_θ f‖² for θ ∌ w, where
  Ẽ^{(w)}_θ also conditions on w's two pairs to θ.

Write K = Σ_{u≠w} κ_uw, Δ = Σ_w Σ_{θ∌w} δ_{w,θ}, and Q^{(w)} for the Curveball operator on
the fibres of N(w).

**Lemma G (exact recursion, proved).** If R′ holds for all sequences on n − 1 vertices, then for
every d on n vertices and every mean-zero f,

  (n+1)·⟨f,Sf⟩ ≤ 2n‖f‖² + (n−2)⟨f,Qf⟩ + K(f) − Δ(f).

*Proof.* Fix w and apply R′ on each fibre {N(w) = N} to h = f − E_w f. The fibre's row
projections are E_{uw}, so averaging over fibres gives

  Σ_{u≠w} (‖E_{uw}f‖² − ‖E_w f‖²) ≤ 2(‖f‖² − ‖E_w f‖²) + ⟨f, Q^{(w)} f⟩.

Rewrite the left side as Σ_{u≠w}(‖E_u f‖² − κ_uw), and use Q^{(w)} = Σ_{θ∌w} R_θ − Δ_w.
Summing over w (each θ avoided by n − 2 vertices) gives the claim. Every step except the fibre
hypothesis is an identity. ∎

**Corollary.** R′ propagates from n − 1 to n if, for some x ∈ [0,1],

  K − Δ ⪯ x·S + (2 − 2x)·I + (3 − x)·Q.   (Key)

With x = 1 this splits as a sum over vertices of X_w := E_w + D_w + Δ_w − K_w ⪰ 0, where
D_w = Σ_{θ∋w} R_θ, Δ_w = Σ_{θ∌w} δ_{w,θ} and K_w = Σ_{u≠w} κ_uw.

**What X_w ⪰ 0 means.** Unwinding the definitions, ⟨f, X_w f⟩ equals the average over fibres
of N(w) of the R′ deficit of h, minus the R′ deficit of f at size n. (The deficit is
⟨f,Sf⟩ − 2‖f‖² − ⟨f,Qf⟩.) So X_w ⪰ 0 says that **conditioning on one row never increases
the R′ deficit**. If it holds at even one vertex, R′(n) follows from R′(n−1) on that vertex's
fibres. Iterating down to n = 4, where R′ is checked exactly, R′ becomes equivalent to this
deficit monotonicity.

**Evidence** (`experiments/garland_key.py`, `experiments/garland_key_vertex.py`,
`results/garland_key*.txt`):

* Key holds for x = 0, ½, 1 on all sequences with n ≤ 7 and ≤ 600 realizations, and on n = 8
  with ≤ 200 realizations. Equality occurs at 2-state sequences.
* X_w ⪰ 0 holds for **every** vertex w of every sequence with n ≤ 7 and ≤ 400 realizations,
  with minimum eigenvalue exactly 0.
* (An earlier run reported violations; the cause was a mask bug that added a repeated pair's
  bit twice, now fixed.)

**Lemma H (exact split, proved; checked to 10⁻¹⁵ by `experiments/check_xw_split.py`).** Write
f = m + h with m = E_w f and h the fibre-centred part. Then

  ⟨f, X_w f⟩ = [2‖m‖² + ⟨m, (Q − S) m⟩] + H(h) + 2⟨(Q − S) m, h⟩,

where H(h) = ⟨h, (Q − Q^{(w)}) h⟩ + Σ_{u≠w} ‖(I − E_u) E_{uw} h‖² ≥ 0.

*Proof sketch.* ‖E_{uw}f‖² = ‖m‖² + ‖g_u‖² with g_u = E_{uw} h. Expanding ‖E_u f‖² gives
‖E_u m‖² + 2⟨E_u m, h⟩ − ‖(I−E_u) g_u‖² + ‖g_u‖². Then use D_w + Δ_w = Q − Q^{(w)},
Q^{(w)} m = 0, and Σ_{u≠w} E_u m = (S − E_w) m. ∎

Consequences:

1. On fibre-centred functions (m = 0), X_w ⪰ 0 holds automatically.
2. On functions of row w alone (h = 0), X_w ⪰ 0 is exactly R′ restricted to L²₀(N(w)):
   ⟨m,Sm⟩ ≤ 2‖m‖² + ⟨m,Qm⟩. This **single-row R′** is tight at the rigid gadget (4 = 2 + 2).
3. In general, X_w ⪰ 0 ⟺ for every m ∈ L²₀(N(w)),

     ⟨b, H⁺ b⟩ ≤ 2‖m‖² + ⟨m, (Q − S) m⟩,  with b = (I − E_w)(Q − S) m.

   The cross term measures how far Q − S carries a row-w function out of the row-w functions,
   in the dual norm of the fibre form H.

So the weighted Garland recursion reduces R′ to an inequality about **functions of a single
row** together with one cross term. This is a genuine reduction in the class of test
functions, but the operators Q, S, H are still global, so it is not yet a proof.

**Where the single-row step stalls.** The natural attack uses the block θ = {u,w}. Inside
its fibres rows u and w determine each other, so
‖E_u m‖ ≤ ‖E_u E_{uw-block} m‖ + ‖R_{uw} m‖, and Σ_u ‖R_{uw} m‖² ≤ ⟨m,Qm⟩. This is tight
at the rigid gadget, but it loses badly for edge indicators. There E_u E_θ m and E_u R_θ m
are each ≈ ±x_uc/2 and cancel, while the triangle inequality adds them, overcounting by a
factor ≈ n/4. A proof has to keep that cancellation: for example, work with the pair
(E_θ m, R_θ m) jointly, or use the Johnson-slice structure of each θ-fibre (Lemma 1).

### 8.9 The single-row case

**Clean form of X_z ⪰ 0.** The split of Lemma H is a detour. Directly from the definitions,
‖E_{uz}f‖² − ‖E_u f‖² = ‖(I − E_u)E_{uz} f‖², because E_u ⪯ E_{uz}. Hence

  ⟨f, X_z f⟩ = ⟨f, (Q − Q^{(z)}) f⟩ + Σ_{u≠z} ‖(I − E_u) E_{uz} f‖² − (n−2)‖E_z f‖²,

or equivalently X_z ⪰ 0 ⟺ Σ_{u≠z} κ_uz ⪯ E_z + (Q − Q^{(z)}). In words: the total redundancy
between row z and the other rows is at most row z's own information plus the Curveball
energy lost by conditioning on z.

**Lemma Z (proved).** If E_z f = 0, then ⟨f, X_z f⟩ ≥ 0. So, given R′ on n − 1 vertices, R′
holds at f with slack ⟨f,(Q−Q^{(z)})f⟩ + Σ_u ‖(I−E_u)E_{uz}f‖². R′ can therefore fail only on
functions correlated with every row. In the rigid example, any vertex outside the gadget
certifies R′.

**Single-row R′.** For g ∈ L²₀(N(z)), X_z ⪰ 0 reads Σ_{u≠z} ‖E_u g‖² ≤ ‖g‖² + ⟨g,Qg⟩.
Pythagoras on the shared pair x_uz splits the left side into:

* **(BE)** the Bessel part Σ_u ‖E[g|x_uz]‖², which depends only on the law of row z;
* **(CD)** the conditional-dependence part Σ_u ‖E_u g − E[g|x_uz]‖².

Both inequalities below hold at every vertex of every sequence with n ≤ 7 and ≤ 500
realizations, with equality at rigid sequences (`experiments/single_row_split.py`,
`results/single_row_split.txt`):

* BE − ‖g‖² ≤ Σ_{θ∋z} ‖R_θ g‖²,
* CD ≤ Σ_{θ∌z} ‖R_θ g‖².

**Theorem SR-reg (proved).** Let d be regular on n ≥ 5 vertices, z a vertex, m = n − 1, and
g ∈ L²₀(N(z)). Then:

1. Σ_{θ∌z} ‖R_θ g‖² = Σ_ℓ ½ ℓ(m+1−ℓ) ‖g_ℓ‖² ≥ (m/2)‖g‖², where g_ℓ is the Johnson
   level-ℓ part of g;
2. Σ_{u≠z} ‖E[g | N(u)]‖² ≤ 3‖g‖², i.e. ⟨g,Sg⟩ ≤ 4‖g‖² (Hypothesis R on single-row
   functions);
3. hence ⟨g,Sg⟩ ≤ 2‖g‖² + ⟨g,Qg⟩ (single-row R′). n = 4 is checked by enumeration.

*Proof.*

(0) *Symmetry.* The stabiliser Sym(V∖z) preserves Ω, so N(z) is uniform on d-subsets of
V∖z. Then L²₀(N(z)) = V₁ ⊕ … ⊕ V_k with k = min(d, m−d), and these Johnson levels are
pairwise non-isomorphic irreducible Sym(V∖z)-modules. Any operator commuting with
Sym(V∖z), compressed to L²₀(N(z)), therefore acts as a scalar on each V_ℓ (Schur).

(1) *Off-star energy.* Take θ = {a,b} ∌ z. Given G[V∖θ], N(z) is known except whether z is
adjacent to a or to b. That bit is free exactly when |N(z) ∩ θ| = 1, and then it is ½–½ by
Lemma 1, since k = |T|/2 for regular sequences. So
Var(g | G[V∖θ]) = ¼ (g(N) − g(N − a + b))² · 1{a ∈ N(z), b ∉ N(z)} (or with a, b swapped).
Summing over θ gives ¼ 𝔼 Σ_{a∈N, b∉N} (g(N) − g(N−a+b))² = ½ ⟨g, L g⟩, where L is the
Laplacian of the Johnson graph J(m,d). L has eigenvalue ℓ(m+1−ℓ) on V_ℓ. Finally
ℓ(m+1−ℓ)/2 ≥ m/2 for 1 ≤ ℓ ≤ m.

(2) *Row decorrelation.* By (0), Σ_{u≠z} E_u compressed is a scalar on each V_ℓ, so it is
enough to evaluate it at g = Π_{i≤ℓ} (x_{za_i} − x_{zb_i}) with distinct a_i, b_i ≠ z. This is
a nonzero element of V_ℓ (Filmus' basis of harmonic functions on the slice).

* Put θ = {a₁,b₁} and fix u ∉ {z, a₁, b₁}. Conditioning on more lowers the expected
  conditional variance, so ‖(I−E_u)g‖² ≥ 𝔼 Var(g | G[V∖θ], N(u)).
* Given G[V∖θ], every factor i ≥ 2 is fixed. The first factor equals ±1 according to whether
  z ∈ S, where S is a uniform half of T; it is 0 if z ∉ T, and (x_{za₁} − x_{zb₁})² = 1{z ∈ T}.
* N(u) adds only whether u ∈ S. That leaves Var(1{z∈S}) equal to t(t−2)/(4(t−1)²) if u ∈ T
  (t = |T| ≥ 2), and ¼ otherwise.
* Summing over the m − 2 choices of u gives 4·Σ_u Var = m − 2 − 1/(t−1) ≥ m − 3. Hence
  Σ_{u∉{z,a₁,b₁}} ‖(I−E_u)g‖² ≥ (m−3)‖g‖².
* So Σ_{u≠z} ‖E_u g‖² ≤ 2‖g‖² + (m−2)‖g‖² − (m−3)‖g‖² = 3‖g‖².

(3) ⟨g,Sg⟩ = ‖g‖² + Σ_{u≠z} ‖E_u g‖² ≤ 4‖g‖² ≤ 2‖g‖² + (m/2)‖g‖² ≤ 2‖g‖² + ⟨g,Qg⟩
once m ≥ 4. ∎

Check (`experiments/single_row_regular.py`, `results/single_row_regular.txt`): for regular
n = 5–8, the off-star eigenvalues equal ℓ(m+1−ℓ)/2 exactly. The true row-sum constant is
1.4–2.0 (the bound is 3), and the single-row R′ margin is 3–6.6.

**Why this does not close the induction yet.** Lemma I and Lemma G need R′ on the fibres,
and fibres of regular sequences are not regular. The proof above uses regularity twice:

* in step (0), uniform row marginal and Schur, so that one test function per level suffices;
* in Lemma 1, the even split k = |T|/2.

For a general sequence, the row law of N(z) is a weighted slice and the off-star form is a
weighted Bernoulli–Laplace form with weights p_θ(1−p_θ), p_θ = k/|T|. Two steps remain open:

* **(i) A Schur-free single-row bound.** The conditioning trick in (2) captures the whole
  variance of a product test function with one block. For a general g, a single block
  captures only part of it, and averaging over blocks loses a factor ≈ n. A proof will
  probably need an orthogonal "swap-harmonic" decomposition of functions of a weighted
  slice that plays the role of the Johnson levels.
* **(ii) The cross term** between E_z f and the fibre-centred part of a general f (§8.8).

### 8.10 Non-regular single row: what is proved, what failed

Setting: any graphical sequence, any vertex z, m = n − 1, g ∈ L²₀(N(z)). Target (single-row R′):
Σ_{u≠z} ‖E_u g‖² ≤ ‖g‖² + ⟨g,Qg⟩.

**Lemma D (proved, all sequences).** For every θ = {a,b} ∌ z,

  Σ_{u≠z} ‖E_u g‖² ≤ m‖g‖² − (m−3) ‖R_θ g‖².

*Proof.* This is step (2) of Theorem SR-reg without Schur and without k = |T|/2. Given
F_θ = G[V∖θ], let T be the set of vertices adjacent to exactly one of a, b, with t = |T|. The
set S ⊂ T of neighbours of a is a uniform k-subset of T for some k fixed by F_θ (Lemma 1).
Row z is fixed except for the bit 1{z ∈ S}, so

  Var(g | F_θ) = p(1−p) (g(N) − g(N^{ab}))² · 1{z ∈ T},  with p = k/t,

where N^{ab} is N(z) with a and b swapped. Fix u ∉ {z,a,b}. N(u) adds exactly the bit
1{u ∈ S} to F_θ. For a uniform k-subset, Corr(1_z, 1_u) = −1/(t−1) when u, z ∈ T. Hence

  Var(1_z | 1_u) averages to p(1−p)(1 − 1/(t−1)²) if u ∈ T,

and is p(1−p) otherwise; this holds for every k. Conditioning on more lowers expected variance,
so ‖(I−E_u)g‖² ≥ 𝔼 Var(g | F_θ ∨ σ(N(u))). Summing over the m − 2 such u, the T-members cost
at most (t−1)/(t−1)² = 1/(t−1) ≤ 1 in total. That gives

  Σ_{u∉{z,a,b}} ‖(I−E_u)g‖² ≥ (m−3) 𝔼 Var(g|F_θ) = (m−3)‖R_θ g‖².

Use ‖E_a g‖², ‖E_b g‖² ≤ ‖g‖² for the remaining two rows. ∎

In the regular case one block captures the whole variance of a product test function, so
‖R_θ g‖² = ‖g‖² there, and Lemma D gives SR-reg(2). For general g, it does not.

Check: `tests/test_harness.py::test_single_row_lemma_D_general_sequences`. Lemma D also holds,
with minimum eigenvalue exactly 0 (tight at 1111000), at every vertex and block of every
sequence with n ≤ 7 and ≤ 300 realizations (`experiments/check_pstar.py`).

**The natural closure is false.** Lemma D implies single-row R′ as soon as

  (P★) ⟨g,Qg⟩ + (m−3) max_{θ∌z} ‖R_θ g‖² ≥ (m−1)‖g‖²  for all g ∈ L²₀(N(z)).

(P★) fails. Minimising the max of quadratic forms over the sphere gives −0.444 at
322210 (6 realizations, z = 4) and −1.458 at 5433311 (15 realizations, z = 1)
(`results/check_pstar.txt`). Single-row R′ itself still holds there. The failure means no
single block carries a fixed share of the variance. An averaged version, Σ_θ w_θ‖R_θ g‖² in
place of the max, loses the factor ≈ m² that §8.9(i) predicted. Choosing a different block for
each row u (allowed, since θ may depend on u) improves the max only by lower-order terms.

**Dual form of the missing step.** Let R1 denote the inequality Σ_{u≠z}‖E_u g‖² ≤ 3‖g‖².
Together with P1, ⟨g,Qg⟩ ≥ 2‖g‖², it implies single-row R′. Both R1 and P1 hold with
equality at rigid sequences for n ≤ 7 (`results/single_row_pieces.txt`). By the T*T identity, R1
is equivalent to

  ‖E_z Σ_{u≠z} h_u‖² ≤ 3 Σ_{u≠z} ‖h_u‖²  for all h_u ∈ L²₀(N(u)).

This is Hypothesis R (S ⪯ 4) tested against a single target row. A proof therefore has to
control how n − 1 rows jointly inform one row, and conditioning row by row cannot do that.
Candidate tools:

* the bipartite (FQW) analogue: column-to-column decorrelation in a uniform 0/1 matrix with
  fixed margins, where the hypergeometric computation above is exact for one block;
* a multi-block conditioning F_W = G[V∖W] with |W| > 2, so that one σ-algebra sees many swaps
  of row z at once. Its conditional law is an FQW-type bipartite margin problem between W and
  V∖W.

**Status.** Single-row R′ for non-regular sequences is **not proved**. Proved: Lemma D, the
reduction to R1 + P1, and the dual form. Disproved: the one-block route (P★).

### 8.11 Multi-block conditioning: a no-go

The idea was to strengthen Lemma D by conditioning on more: for each row u pick a σ-algebra
𝒢_u with a computable conditional law, and use ‖(I−E_u)g‖² ≥ 𝔼 Var(g | 𝒢_u ∨ σ(N(u))).
Two kinds of 𝒢_u give exact conditional laws:

* Curveball blocks F_θ = G[V∖θ] (Johnson slices, Lemma 1);
* bipartite blocks 𝒢_W = G[W] ∨ G[V∖W]. Given 𝒢_W, the W × (V∖W) edges form a uniform 0/1
  matrix with fixed margins (the FQW setting), and N(u) for u ∉ W reveals one column.

**Proposition NG (proved).** Fix any σ-algebras 𝒢_u, u ≠ z. The bound
Σ_u ‖E_u g‖² ≤ m‖g‖² − Σ_u 𝔼 Var(g | 𝒢_u ∨ σ(N(u))) is never better than
Σ_u ‖E_{𝒢_u} g‖². So the method proves single-row R′ at g only if

  Σ_{u≠z} ‖E_{𝒢_u} g‖² ≤ ‖g‖² + ⟨g,Qg⟩.        (NG)

*Proof.* 𝔼 Var(g | 𝒢_u ∨ σ(N(u))) ≤ 𝔼 Var(g | 𝒢_u) = ‖g‖² − ‖E_{𝒢_u} g‖². Sum over the m
rows. ∎

So conditioning does not remove the difficulty; it moves it. The auxiliary family {𝒢_u} must
satisfy the same kind of row-decorrelation bound as the rows themselves.

* With one block for all rows, (NG) demands ‖E_θ g‖² ≲ 3‖g‖²/m: a single block must carry
  almost all of the variance of g. Product test functions do this in the regular case.
  General g do not, which is (P★) failing (§8.10).
* With per-row Curveball blocks θ_u ∌ u, z, (NG) requires at least
  ⟨g,Qg⟩ + m·max_θ ‖R_θ g‖² ≥ (m−1)‖g‖². This also fails. The margin shrinks with n:
  +3.0 for n ≤ 4, +1.33 for n ≤ 5 and +0.49 for n ≤ 6, then −0.833 at 5433311 (z = 1)
  (`experiments/check_pstar.py 4 7 300 0`, `results/check_pstar_c0.txt`). The minimiser is an
  explicit function g, so this failure is certified rather than an optimisation artefact.
* With bipartite blocks 𝒢_W, (NG) cannot hold for any reasonable choice:
  - 𝒢_W contains G[V∖W], hence the part of row z inside V∖W;
  - for a spread-out g, such as a level-1 function Σ_v c_v x_zv, ‖E_{𝒢_W} g‖² is then at least
    about (1 − |W|/m)‖g‖²;
  - so (NG) forces |W_u| ≥ m − O(1) for most u;
  - but then V∖W_u is small and G[W_u] almost determines row z through the degrees.
  This is a heuristic, not a theorem.
* *Pair-profile variant.* Split ⟨g,h_u⟩ through the block {z,u} and bound the averaged part by
  conditioning on K_u = σ(x_zu, N(z)∩N(u), N(z)△N(u)). This fails already at 2-state
  sequences: −3.0 at 6665544 (`experiments/check_pair_profile.py`,
  `results/check_pair_profile.txt`). The projection onto L²(K_u) is far larger than the range
  of E_{zu} restricted to L²(N(u)).

**Consequence.** Lemma D is the limit of conditioning arguments. Every proof of single-row R′
for non-symmetric sequences has to control cross terms ⟨(I−E_u)g₁, (I−E_u)g₂⟩ between
components of g. In the regular case Schur's lemma sets these to zero. A proof therefore has to
be genuinely spectral, for example an approximate orthogonal decomposition of L²₀(N(z)) into
"swap-harmonic" pieces, each nearly killed by one block, with controlled interaction. This is the
same structure FQW handle in the bipartite case through Johnson harmonics, which points back to
the bipartite analogue.

### 8.12 Spectral decomposition by degree classes

The symmetry behind SR-reg does not need regularity. Fix z and split V∖z into degree classes
C_1, …, C_r, with c_i = |C_i|, so that d_v is constant on each class. Let G = Π_i Sym(C_i).
Relabelling within a class preserves Ω, fixes z and permutes the other rows, so every operator
below commutes with G. Write k_i = |N(z) ∩ C_i| and k⃗ = (k_1, …, k_r).

**Lemma CL1 (decomposition).** Given k⃗, N(z) is uniform on Π_i (k_i-subsets of C_i). Hence

  L²₀(N(z)) = ⊕_{ℓ⃗} H_{ℓ⃗},  where H_{ℓ⃗} ≅ (⊗_i S^{(c_i−ℓ_i, ℓ_i)}) ⊗ M_{ℓ⃗}.

* The Specht modules for different ℓ⃗ are non-isomorphic irreducible G-modules.
* The multiplicity space M_{ℓ⃗} consists of the functions φ(k⃗) on the admissible count vectors,
  those with ℓ_i ≤ min(k_i, c_i − k_i).
* H_0 (ℓ⃗ = 0) is the space of centred functions of k⃗ alone.

Each class sum A_i = Σ_{u∈C_i} E_u, as well as A = Σ_i A_i and Q, compressed to row-z
functions, commutes with G. By Schur's lemma each preserves every H_{ℓ⃗} and acts there as
I ⊗ (·)_M. In particular single-row R′ splits over ℓ⃗, with no cross terms.

*Proof.* G acts transitively on the realizations with a given value of N(z) ∩ C_i for each i, so
N(z) given k⃗ is uniform on the product of slices. L² of one slice J(c,k) is ⊕_{ℓ ≤ min(k, c−k)}
S^{(c−ℓ,ℓ)}, each with multiplicity one. Take tensor products over classes and sum over k⃗. ∎

**Lemma CL2 (spanning test functions).** Suppose ℓ_j ≥ 1. Pick pairs (a_{ip}, b_{ip}) ⊂ C_i,
p ≤ ℓ_i, all disjoint, and set χ = Π_{i,p} (x_{za_{ip}} − x_{zb_{ip}}). Then the functions
φ(k⃗)·χ, for φ ∈ M_{ℓ⃗}, form a subspace v ⊗ M_{ℓ⃗} of H_{ℓ⃗} with v ≠ 0. So it is enough to test
I ⊗ X on these functions.

*Proof.* On each slice, χ is a nonzero harmonic function of level ℓ_i in class i (Filmus'
basis). Since σχ = χ_{σB}, restriction maps the span of the orbit of χ equivariantly between
slices, and these restrictions correspond to the same vector in the abstract irreducible module. ∎

**Theorem SR-class (proved).** Let ℓ⃗ ≠ 0, g ∈ H_{ℓ⃗} and m = n − 1. Then:

1. Σ_{u≠z} ‖E_u g‖² ≤ 3‖g‖²;
2. Σ_{θ ⊂ C_i} ‖R_θ g‖² = ½ ℓ_i(c_i+1−ℓ_i) ‖g‖² for each i; hence
   ⟨g,Qg⟩ ≥ ½ Σ_i ℓ_i(c_i+1−ℓ_i) ‖g‖²;
3. so single-row R′ holds on H_{ℓ⃗} whenever Σ_i ℓ_i(c_i+1−ℓ_i) ≥ 4. Among ℓ⃗ ≠ 0 this fails only
   in the **small-class corner**: exactly one active class (ℓ_j ≥ 1), with c_j ∈ {2, 3} and
   ℓ_j = 1.

*Proof.* (1) By Lemma CL2 it suffices to take g = φ(k⃗)χ with first factor x_{za} − x_{zb},
where a, b ∈ C_j. Put θ = {a,b}.
* d_a = d_b, so Lemma 1 gives t = |T_θ| = 2k: the split is even.
* Given F_θ = G[V∖θ], every other factor of χ is fixed. So is k⃗, since swapping a and b keeps
  the count in C_j. Therefore g = ±ψ·1{z∈T}, with sign ½–½ and ψ F_θ-measurable.
* Then E_θ g = 0, i.e. ‖R_θ g‖² = ‖g‖², and Lemma D (§8.10) gives
  Σ_u ‖E_u g‖² ≤ m‖g‖² − (m−3)‖g‖² = 3‖g‖².

(2) Take θ = {a,b} ⊂ C_i with z ∉ θ.
* Again the split is even, so Var(g | F_θ) = ¼ (g(N) − g(N^{ab}))² · 1{|N ∩ θ| = 1}.
* Summing over θ ⊂ C_i and conditioning on k⃗ gives ¼ · 2⟨g, L_i g⟩, where L_i is the Johnson
  Laplacian acting on the class-i slice. L_i = ℓ_i(c_i+1−ℓ_i) on S^{(c_i−ℓ_i,ℓ_i)}.

(3) ‖g‖² + ⟨g,Qg⟩ ≥ (1 + ½ Σ ℓ_i(c_i+1−ℓ_i))‖g‖² ≥ 3‖g‖² ≥ Σ_u ‖E_u g‖². Every active class
has c_i ≥ 2ℓ_i ≥ 2. The sum is < 4 only for a single active class with ℓ = 1 and c ∈ {2, 3},
which contributes c. ∎

SR-reg is the case r = 1. For regular d, H_0 = 0 and c = m ≥ 4.

**What remains for single-row R′ (all degree sequences).**

* **(H₀) Class-count functions φ(k⃗).** These are the genuinely non-symmetric part, but low
  dimensional: φ is a function on at most Π(c_i + 1) points. Numerically (n ≤ 7, ≤ 300
  realizations, every vertex) there A ≤ 2.67 and Q ≥ 2.48 (the off-star part alone is ≥ 1), so
  both R1 (A ≤ 3) and P1 (Q ≥ 2) hold with room. The R′ margin on H₀ is ≥ 0.89. No block kills
  these functions: inter-class blocks move k⃗ by e_i − e_j with p ≠ ½. A proof will need a
  second, macroscopic argument for the information about k⃗ carried by exchangeable rows, of the
  Hoeffding/Efron–Stein type.
* **(Corner) A single active class of size 2 or 3.** Here A ≤ 3 is attained, at 1111000 and
  2211, while the same-class energy is only 1 or 3/2. The missing energy is in star blocks. At
  2211 with z = 0 it is the block {z, w}, where w is the other vertex of z's own degree. That
  block splits evenly, since d_w = d_z, and contributes exactly ‖g‖², giving equality
  3 = 1 + 2. The general corner bound needs the star energy of the blocks {z,w} with w in z's own
  degree class.

Check: on every vertex of every sequence with n ≤ 7 and ≤ 300 realizations
(`experiments/check_class_split.py`, `results/check_class_split.txt`):

* the cross blocks between H₀ and H₀^⊥ vanish for A and Q (≤ 1e-14);
* max A on H₀^⊥ is 3;
* the same-class energy on H₀^⊥ is ≥ min_i c_i/2;
* the single-row R′ margins are ≥ 0 on H₀^⊥ (tight at 2211) and ≥ 0.89 on H₀.

**Status.** Superseded by §8.13: the corner is closed there. Single-row R′ is proved on every symmetry component except the class-count
functions H₀ and the small-class corner. Both are numerically comfortable or exactly tight, and
both are low-dimensional.

### 8.13 The small-class corner, and all of H₀^⊥

The corner closes, and the same argument proves single-row R′ on every component ℓ⃗ ≠ 0 at
once. It uses only Schur, Lemma D and one new lemma about star blocks; the Johnson eigenvalues of
§8.12(2) are no longer needed.

Notation:
* g = φ(k⃗)·χ, the test function of Lemma CL2, whose first factor is x_za − x_zb with a, b in
  one degree class;
* θ = {a,b}, with T_θ, t = |T_θ| as in Lemma 1. The split is even: t = 2k;
* g² = 1{z ∈ T_θ}·φ²·(other factors)², so g ≠ 0 forces z ∈ T_θ, hence t ≥ 2.

**Lemma SF (star flip, proved).** Σ_{w ∉ {z,a,b}} ‖R_{zw} g‖² ≥ 𝔼[g² · t/2].

*Proof.* Fix w ∉ {z,a,b} and condition on F_{zw} = G[V∖{z,w}].
* By Lemma 1, N(z) ∩ T_{zw} is a uniform k′-subset S′ of T_{zw}. All other pairs at z are fixed.
* Suppose a, b ∈ T_{zw}; this event is F_{zw}-measurable. Then the transposition σ that swaps
  a and b in S′ preserves the uniform law on k′-subsets.
* σ leaves k⃗ unchanged, because a and b are in one class. It leaves the other factors of χ
  unchanged, and it negates x_za − x_zb. So g∘σ = −g on the whole fibre.
* Hence 𝔼[g | F_{zw}] = 0 there, and Var(g | F_{zw}) = 𝔼[g² | F_{zw}].

So ‖R_{zw}g‖² ≥ 𝔼[g² · 1{a, b ∈ T_{zw}}]. Now count the w for which this event holds.
* On {g ≠ 0}, z is adjacent to exactly one of a, b; say a.
* Then a ∈ T_{zw} ⟺ w ≁ a, and b ∈ T_{zw} ⟺ w ~ b.
* So the event holds exactly when w lies on the b-side of T_θ, the side opposite z.
* With an even split, the b-side has t/2 members, none of them z, a or b.

Summing over w gives 𝔼[g² t/2]. ∎

**Lemma D, sharp form.** If R_θ g = g, then Σ_{u ∉ {z,a,b}} ‖E_u g‖² ≤ 𝔼[g²/(t−1)].

*Proof.* By the proof of Lemma D, ‖E_u g‖² ≤ 𝔼[Var(g|F_θ) · 1{u ∈ T_θ}]/(t−1)²
= 𝔼[g² 1{u ∈ T_θ}/(t−1)²]. Exactly t − 1 vertices u ≠ z lie in T_θ. ∎

**Theorem SR-perp (proved, every degree sequence).** For every vertex z and every
g ∈ L²₀(N(z)) orthogonal to the class-count functions H₀,

  Σ_{u≠z} ‖E_u g‖² ≤ ‖g‖² + ⟨g, Qg⟩.

*Proof.* By Lemma CL1 both sides split over the components H_{ℓ⃗}, ℓ⃗ ≠ 0. On each, A and Q act
as I ⊗ (·)_M. So it suffices to check the inequality on the test functions g = φ(k⃗)χ of
Lemma CL2.
* By §8.12(1), the even split gives R_θ g = g.
* By the sharp Lemma D, Σ_u ‖E_u g‖² ≤ ‖E_a g‖² + ‖E_b g‖² + 𝔼[g²/(t−1)]
  ≤ 2‖g‖² + 𝔼[g²/(t−1)].
* Q ⪰ R_θ + Σ_{w∉{z,a,b}} R_{zw}, since every R is positive semidefinite. With Lemma SF,
  ‖g‖² + ⟨g,Qg⟩ ≥ 2‖g‖² + 𝔼[g² t/2].
* On {g ≠ 0}, t ≥ 2, so t/2 ≥ 1 ≥ 1/(t−1). ∎

Equality holds at 2211 (z = 0): t = 2, the single star block {z,w} supplies exactly ‖g‖², and
A = 3. It also holds at 2222.

Check (`experiments/check_star_flip.py`, `results/check_star_flip.txt`; random φ, every
vertex and every same-class pair, n ≤ 7 and ≤ 300 realizations):
* both the sharp Lemma D bound and Lemma SF hold, with minimum slack exactly 0;
* the R′ margin on H₀^⊥ is ≥ 0, tight at 2211 (`results/check_class_split.txt`).

**Status of single-row R′.** Proved on H₀^⊥ for every degree sequence. Open only on H₀, the
centred functions of the class counts k⃗ = (|N(z) ∩ C_i|)_i. There, numerically, A ≤ 2.67,
Q ≥ 2.48 and the margin is ≥ 0.89 (n ≤ 7). For regular sequences H₀ = 0, so SR-reg follows
again, now without the Johnson eigenvalue count.

### 8.14 The class-count space H₀

Setting as in §8.12. H₀ = H₀(z) is the space of centred functions g = φ(k⃗) of the class counts
k_i = |N(z) ∩ C_i|. Equivalently, it is the space of G-invariant functions of row z.

**Proposition H0.1 (why §8.13 cannot reach H₀; proved).** Let θ ⊂ C_i be a same-class pair not
containing z. Then R_θ g = 0 for every g ∈ H₀. Moving z between a and b leaves k⃗ fixed, so g is
F_θ-measurable. Same-class blocks, the only ones with even splits and a sign-reversing symmetry,
therefore carry no energy of g. For an inter-class block θ = {a,b}:

  Var(g | F_θ) = p(1−p)(φ(κ⃗+e_i) − φ(κ⃗+e_j))² · 1{z ∈ T_θ},  with p ≠ ½ in general.

Such a block sees one discrete step of φ. For spread-out k⃗ that is a fraction ≈ 1/c of ‖g‖²,
so by §8.11 no conditioning argument can give the needed per-row information bound ≈ 1/c.

**Proposition H0.2 (H₀ contains a lumped Poincaré inequality; proved).** For g ∈ H₀, write
p_i = 𝔼k_i/c_i and q_i = 1 − p_i. Single-row R′ on H₀ implies

  ⟨g, Qg⟩ ≥ Σ_i Cov(g, k_i)² / (c_i p_i q_i) − ‖g‖².

*Proof.* x_zu is N(u)-measurable, so ‖E_u g‖² ≥ ‖E[g | x_zu]‖² = Cov(g, x_zu)²/(p_i q_i) for
u ∈ C_i. By G-invariance Cov(g, x_zu) = Cov(g, k_i)/c_i for every u ∈ C_i. Sum over u, then use
R′ in the form ⟨g,Qg⟩ ≥ A(g) − ‖g‖². ∎

The right side is large when the class counts are over-dispersed relative to sampling without
replacement (Var k_i ≫ c_i p_i q_i). So R′ on H₀ asserts that over-dispersed class counts carry
Curveball energy. That is a spectral-gap estimate for the lumped chain on k⃗, and neither
conditioning (§8.11) nor symmetry (§8.12–8.13) can supply it. H₀ is where the
non-symmetric content of R′ lives.

**Proposition H0.3 (twin Markov property; proved).** Let u, u′ be twins (one class) and
g ∈ H₀. Then g is F_{uu′}-measurable. Put 𝒦_{uu′} = σ(x_{uu′}, N(u)∩N(u′), N(u)△N(u′)). Then

  E_u g = E_u E[g | 𝒦_{uu′}].

*Proof.*
* Given F_{uu′}, N(u) = (common part) ∪ (T ∖ S′) ∪ ({u′} if x_{uu′}), with S′ a uniform half
  of T (Lemma 1; the split is even since d_u = d_{u′}).
* So the conditional law of N(u) given F_{uu′} depends only on 𝒦_{uu′} ⊆ F_{uu′}. Hence
  g → 𝒦_{uu′} → N(u) is a Markov chain.
* g is F_{uu′}-measurable because k⃗ depends on x_zu, x_zu′ only through their sum, which is
  𝒦_{uu′}-measurable. ∎

So a row reveals about H₀ only what passes through the "noisy channel" from the twin pair's
profile to one row (reveal the common part plus a random half of the exclusive part). A
strong data-processing constant for that channel, summed over a class, is the natural form of
the missing macroscopic decorrelation bound. It is not yet proved.

**H₀ is not needed at vertex z (sanity check).** The induction (Lemma G, Key with x = 1) needs
only Σ_w X_w ⪰ 0, not X_z ⪰ 0 at each z. On H₀(z), for n ≤ 7 and ≤ 200 realizations
(`experiments/check_h0_key.py`, `results/check_h0_key.txt`):
* X_z alone has minimum eigenvalue 0.89 (the single-row margin);
* the other vertices together give Σ_{w≠z} X_w ≥ 2.52;
* the full sum is ≥ 3.41.

For w ≠ z, a row-z class-count function is mostly fibre-centred with respect to N(w). Lemma Z
and Lemma H(1) then make X_w nonnegative on that part. So the slack is structural, not
accidental.

**Revised plan for R′.**
1. Done: single-row R′ on H₀(z)^⊥ at every vertex (Theorem SR-perp).
2. Instead of single-row R′ on H₀(z), prove that the vertices w ≠ z absorb it. Concretely, a
   lower bound for Σ_{w≠z} ⟨g, X_w g⟩ on row-z functions in terms of ‖E_w g‖² and H(g − E_w g),
   via Lemma H at w.
3. The remaining cross term of §8.8 (ii), now to be handled inside the summed Key rather than
   vertex by vertex.

### 8.15 Summed Key on single-row functions

The Key with x = 1 is K − Δ ⪯ S + 2Q, i.e. Σ_w X_w ⪰ 0. Fix z, let g ∈ L²₀(N(z)), and write
A(g) = Σ_{u≠z} ‖E_u g‖².

**Identity KR (proved).**

  Σ_w ⟨g, X_w g⟩ = [‖g‖² + ⟨g,Qg⟩ − A(g)] + ⟨g,Qg⟩ + Δ(g) − 2 Σ_{{u,w}∌z} κ_uw(g).

The bracket is X_z(g), the single-row margin. The rest is the contribution O_z(g) of the
other vertices.

*Proof.* Evaluate K, S and Δ on g. E_{zw} g = g gives κ_zw = ‖E_w g‖², so the pairs containing
z contribute 2A(g) to K. Also ⟨g,Sg⟩ = ‖g‖² + A(g). ∎ (Checked to 10⁻¹⁴.)

**Lemma DL (proved).** Δ(g) ≥ Q_off(g) + Σ_{θ∌z} 𝔼[Var(g | F_θ)/(t_θ − 1)], where
Q_off = Σ_{θ∌z} R_θ.

*Proof.*
* For w = z: Ẽ^{(z)}_θ g = g, so δ_{z,θ}(g) = ‖R_θ g‖².
* For w ∉ θ ∪ {z} and θ ∌ z: w's two pairs to θ reveal only the bit 1{w ∈ S_θ}. Its correlation
  with z's bit is −1/(t−1), as in Lemma D. So δ_{w,θ}(g) = 𝔼[Var(g|F_θ) 1{w∈T_θ}]/(t−1)².
  Sum over the t − 1 such w.
* Drop the star terms δ_{w,{z,v}} ≥ 0. ∎

**Lemma KC (proved).** For any g and rows u, w: κ_uw(g) ≤ 2⟨E_u g, E_w g⟩.

*Proof.* Put a = ‖E_u g‖², b = ‖E_w g‖², c = ⟨E_u g, E_w g⟩. Both E_u g and E_w g lie in
L²(N(u), N(w)), so ‖E_{uw} g‖² is at least the squared norm of the projection of g onto their
span, which is ab(a+b−2c)/(ab−c²). Hence κ_uw ≤ c(2ab − (a+b)c)/(ab − c²). Subtracting this
from 2c leaves c²(a+b−2c)/(ab−c²) ≥ 0, since a + b ≥ 2√(ab) ≥ 2c. ∎

**What the check says** (`experiments/check_key_rowfn.py`, `results/check_key_rowfn.txt`;
n ≤ 7, ≤ 150 realizations, every vertex).

* **Exact O_z.** It is ≥ 0 on all of L²₀(N(z)), tight at 2211, and ≥ 2.52 on H₀. So on row
  functions the other vertices never hurt, and on H₀ they supply the missing slack.
* **O_z with Lemma DL in place of Δ.** Still ≥ 0.19 on H₀ (−2 on general row functions at rigid
  sequences). The Δ bound is therefore adequate on H₀.
* **O_z with Lemma KC in place of κ.** This goes negative: −2.0 on H₀, −6 at 2211. At rigid
  sequences every row reveals the state, so κ = 1 while 2c = 2. Lemma KC loses a factor of 2
  exactly where R′ is tight.

**Reduction.** On H₀ the summed Key follows from

  (OV) 2 Σ_{{u,w}∌z} κ_uw(g) ≤ ‖g‖² + 2⟨g,Qg⟩ − A(g) + Q_off(g) + Σ_{θ∌z} 𝔼[Var(g|F_θ)/(t−1)],

a bound on the pairwise overlaps of the other rows' information about a single row. (OV) holds
numerically on H₀: its margin is ≥ 0.19 even without the single-row term ‖g‖² + ⟨g,Qg⟩ − A(g), which adds a further ≥ 0.89. A proof needs an
overlap bound that is exact at rigid sequences. The only candidates I see are nonlinear: for
example κ ≤ min(a, b), which is tight there, combined with κ ≤ 2c where the rows are nearly
independent. Such a bound does not give a quadratic-form inequality directly.

**Status.** The summed route does not yet prove anything new on H₀. It replaces "single-row R′
on H₀" (a lumped Poincaré inequality, H0.2) by (OV) (a pairwise-overlap inequality). The exact
statement behind (OV), O_z ⪰ 0 on row functions (the other vertices never hurt), holds at every
vertex for n ≤ 7. It is the cleanest new conjecture from this step.

### 8.16 "The other vertices never hurt": reformulations and where the proof stops

Conjecture O. For every vertex z and every g ∈ L²₀(N(z)),

  O_z(g) := Σ_{w≠z} ⟨g, X_w g⟩ = ⟨g,Qg⟩ + Δ(g) − 2 Σ_{{u,w}∌z} κ_uw(g) ≥ 0.

**Proposition O.1 (equivalent form: deficits shrink under deletion; proved).** Write
def(f) = ⟨f,Sf⟩ − 2‖f‖² − ⟨f,Qf⟩ for the R′ deficit. Let F_w(f) be the average over the fibres
of N(w) of the R′ deficit of h_w = f − E_w f in the (n−1)-vertex fibre instance. Then
X_w(f) = F_w(f) − def(f) (§8.8). For g ∈ L²₀(N(z)):

* F_z(g) = 0, so X_z(g) = −def(g) is the single-row margin;
* for w ≠ z, h_w is again a function of row z in the fibre instance, so F_w(g) is a
  *single-row* deficit one size down;
* Conjecture O ⟺ (n−1)·def_n(g) ≤ Σ_{w≠z} F_w(g).

In words: the single-row deficit at size n is at most the average single-row deficit after
conditioning on, and deleting, another row. This is a trickle-down statement for single-row
deficits.

*Proof.* Substitute and use Σ_{w≠z}(Q − Q^{(w)})(g) = Σ_{w≠z}(D_w + Δ_w)(g) = Q(g) + Δ(g),
since D_w counts each θ by |θ ∖ z| and Δ_z(g) = Q_off(g). ∎

**Proposition O.2 (per-vertex form; proved reduction).** For g ∈ L²₀(N(z)) and w ≠ z,

  ⟨g, X_w g⟩ = D_w(g) + Δ_w(g) − Σ_{u∉{z,w}} κ_uw(g).

So Conjecture O follows from the per-vertex overlap bound

  (★) Σ_{u∉{z,w}} κ_uw(g) ≤ D_w(g) + Δ_w(g)  for each w ≠ z.

(★) says: row w's redundancy with the other rows about a row-z function is paid for by the
Curveball energy of the blocks containing w and by w's information gains in the blocks
avoiding w. (★) is X_w ⪰ 0 restricted to row-z functions, so it holds numerically for n ≤ 7
(§8.8). It is tight at 2211, z = 0: for w = 1, both sides equal 2. The left side is
κ₂₁ = κ₃₁ = 1; the right side is R₀₁ = 1 plus δ_{1,{2,3}} = 1.

*Proof.* In X_w = E_w + D_w + Δ_w − K_w the term κ_zw = ‖E_w g‖² cancels E_w, because
E_{zw} g = g. ∎

**Proved cases of (★).**

* **E_w g = 0** (Lemma Z). Then every κ_uw ≤ ‖E_w g‖² = 0. The right side is ≥ 0.
* Nothing else yet.

**Why the tools so far do not prove (★).**

* *The crude bound κ_uw ≤ min(‖E_u g‖², ‖E_w g‖²) loses a factor of n.* Take the H₀^⊥ test
  functions of §8.13, killed by θ = {a,b}. The sharp Lemma D gives
  ‖E_w g‖² ≤ 𝔼[g² 1{w∈T_θ}]/(t−1)², and Δ_w(g) ≥ δ_{w,θ}(g) is exactly the same quantity. But the
  crude bound sums it over the n − 2 rows u.
* *The true overlap is much smaller.* Conditionally on F_θ, the bits of z, u and w are three
  coordinates of a uniform half of T_θ, with pairwise correlation ρ = −1/(t−1). The
  conditional overlap is then at most 2ρ³/(1+ρ) = O(t⁻³) per pair (the linear regression on two bits; the exact conditional expectation can only explain more), compared with ρ² = O(t⁻²) per row.
  Summed over u, that is the right size.
* *But κ is not monotone under conditioning.* Unlike a conditional variance, an overlap can grow
  or shrink when we condition on F_θ. So the Lemma D device (condition on more, the variance
  only drops) does not transfer, and this is the precise point where the proof stops. What is
  needed is a conditional overlap inequality: κ_uw(g) ≤ 𝔼[κ_uw(g | F_θ)] + (block energy terms).
* *Nonlinearity.* At rigid sequences the exact overlap equals min(a,b), and κ ≤ 2c loses a
  factor of 2 (§8.15). Any proof must be exact on 2-state sequences, where every row reveals the
  state.

**Status.** Conjecture O is not proved. It is equivalent to a deletion monotonicity of
single-row deficits (O.1) and follows from the per-vertex overlap bound (★) (O.2). (★) is proved
only when row w carries no information about g. The missing ingredient is a way to control
overlaps κ_uw under conditioning, exactly at 2-state sequences.

### 8.17 The overlap bound K2: removing the nonlinearity

§8.16 needed an overlap bound that is exact at 2-state sequences. A one-line projection argument
gives one, and it is a quadratic form. So no conditional overlap inequality is needed.

**Lemma K2 (proved).** For any f and rows u ≠ w,

  κ_uw(f) ≤ 2⟨E_u f, E_w f⟩ − ‖E_u E_w f‖² = ‖E_u f‖² − ‖E_u (f − E_w f)‖².

*Proof.* Put a = ‖E_w f‖², c = ⟨E_u f, E_w f⟩ and e = ‖E_u E_w f‖². Let ψ = (I − E_u)E_w f. Then
ψ ∈ L²(N(u),N(w)) and ψ ⊥ L²(N(u)), so

  ‖E_{uw}f‖² − ‖E_u f‖² = ‖(E_{uw} − E_u) f‖² ≥ ⟨f,ψ⟩²/‖ψ‖² = (a − c)²/(a − e).

Hence κ_uw ≤ a − (a−c)²/(a−e). The claim follows because (a−c)² − (a − 2c + e)(a − e) = (c − e)²
≥ 0. ∎

K2 is exact at 2-state sequences, where a = c = e = κ = 1: it gives 2 − 1 = 1, whereas κ ≤ 2c
gave 2. The last form says that the overlap is at most the information row u loses about f when
row w's information is removed from f.

**Consequence: a quadratic-form target for Conjecture O.** With h_w = g − E_w g, Conjecture O
(§8.16) follows from

  (★★sum) Σ_{w≠z} Σ_{u∉{z,w}} (‖E_u g‖² − ‖E_u h_w‖²) ≤ ⟨g,Qg⟩ + Δ(g)  for g ∈ L²₀(N(z)).

Equivalently,

  (n−2)·A(g) ≤ ⟨g,Qg⟩ + Δ(g) + Σ_{w≠z} Σ_{u∉{z,w}} ‖E_u h_w‖².

Removing one row's information from g should cost the other rows little.

Check (`experiments/check_overlap_k2.py`, `results/check_overlap_k2.txt`; n ≤ 7, ≤ 150
realizations, every vertex):

* K2 holds, with equality at 2-state sequences.
* **(★★sum) holds** on all of L²₀(N(z)). Its minimum eigenvalue is exactly 0, at 2211; on H₀
  it is ≥ 1.62.
* The per-vertex version (★★) (D_w + Δ_w on the right, a single w on the left) **fails**,
  down to −0.16 at 5332111. The exact per-vertex (★) holds there. So K2 is lossy vertex by vertex,
  and the summation over w is genuinely needed.

**Status.** The nonlinearity obstruction of §8.16 is gone. Conjecture O, and with it the H₀ part of
the summed Key, now follows from the single quadratic-form inequality (★★sum). (★★sum) is exact
at rigid sequences and holds for n ≤ 7, but it is not proved. Its left side involves only the
compositions E_u E_w of two row projections, so the next step is a two-row transfer estimate:
bound Σ_{u,w} ‖E_u E_w g‖² from below, and Σ_{u≠w} ⟨E_u g, E_w g⟩ from above, by Curveball
energies.

### 8.18 Attacking (★★sum): the budget lives on switch diagonals

**Lemma BB (block budget identity; proved).** For any g and any block θ, condition on F_θ. Write
G(S) for g as a function of the uniform k-subset S of T_θ (Lemma 1). Then

  ‖R_θ g‖² + Σ_{v∉θ} δ_{v,θ}(g) = 𝔼_F[ Var(G) + Σ_{v∈T_θ} Var(𝔼[G | 1{v∈S}]) ].

*Proof.* For v ∉ θ, v's two pairs to θ are determined by F_θ unless v ∈ T_θ, and then they
reveal exactly the bit 1{v ∈ S}. ∎

Hence the right side of (★★sum) is a sum over blocks of a slice quantity: a variance plus a
Bessel sum over coordinates,

  ⟨g,Qg⟩ + Δ(g) = Σ_θ 𝔼_F[ Var(G) + Σ_{v∈T_θ} Var(𝔼[G|1_v]) ].

For θ ∌ z and g a function of row z, G depends only on z's bit, so the block contributes exactly
(2 + 1/(t−1))·Var(G). Summed over θ ∌ z, the off-star blocks therefore give at least
2Q_off(g); this refines Lemma DL.

**Obstruction to pair-local proofs (proved by example).** At 2211, z = 0, with g = ±1 the state
bit:

| | blocks / ordered pairs | value |
|---|---|---|
| right side, block {0,1} | ‖R g‖² = 1, δ₂ = δ₃ = 1 | 3 |
| right side, block {2,3} | ‖R g‖² = 1, δ₀ = δ₁ = 1 | 3 |
| right side, the other four blocks | | 0 |
| left side, each ordered pair (u,w) ⊂ {1,2,3} | 2c_uw − ‖E_u E_w g‖² = 1 | 6 in total |

Pair {1,2} contributes 2 on the left, but block {1,2} has budget 0. So no inequality of the form
"pair {u,w}'s terms ≤ C · budget of blocks containing u or w only through θ = {u,w}" can hold.
The budget sits on the two **diagonals** {0,1}, {2,3} of the unique switch, the alternating
4-cycle 0–2–1–3. The left side is spread over all pairs of that switch's vertices other than z.
On this single switch the two sides balance exactly: 6 = 6.

**Proposed route: comparison over switches.** Both sides should be expanded over switches,
i.e. alternating 4-cycles through z:

* *Right side.* Each block budget is a slice Dirichlet-plus-Bessel form on J(T_θ, k). Its moves
  S → S − x + y are exactly the switches with diagonal θ (Lemma 2), so it expands as a sum over
  switches.
* *Left side.* The terms 2c_uw − ‖E_u E_w g‖² measure information about row z that travels
  through rows u and w. On a single switch it equals the switch's contribution to the budget of
  its two diagonals.
* *Target.* A canonical-path comparison in which each switch through z pays for the
  pair terms of its three other vertices out of its two diagonal blocks. This is exact on
  single-switch (2-state) sequences by the table above.

**Status.** (★★sum) is not proved. The work here gives an exact block form of its right side
(Lemma BB). It also shows that any proof must route each pair's cost to switch diagonals rather
than to the pair's own block, and identifies switch-wise comparison as the mechanism that is
exact at rigid sequences.

## 9. Caveats

* FQW is a non-refereed preprint; its proof was AI-generated, and a Lean formalisation is
  claimed. I have checked its steps for the parts used here, but not the Lean code.
* Lemmas 1–4, Proposition T, Theorem C, Lemmas S1–S2, Lemma I, Theorem L (conditional),
  Lemmas G, H, Z and Theorem SR-reg are proved. Proposition T
  and Theorem C rest on FQW Theorems 5.1 and 2.2; Lemma I does not use FQW.
  Everything else about graphs is numerical evidence on small n. The smallest
  constants occur at tiny state spaces, which is reassuring but not proof.
* The numerics use exact enumeration plus dense or Lanczos eigensolvers. Spot checks: the
  bipartite runs reproduce FQW's bounds, and the regular graph gaps match Lemma 4's eigenvalue
  to 1e-12.
