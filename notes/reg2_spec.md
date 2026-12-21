# REG²: second switching layer for exact sampling (specification, in progress)

Goal: an exact sampler for d-regular graphs in expected polynomial time up to
d ≈ n^{2/3}/polylog(n). It extends Theorem PC-b (notes/pc_b_theorem.md). Background and
motivation: notes/exact_sampling.md §10 and §13.

## 1. State space of the double-edge phase

Φ₃ consists of the pairings with:
* no loops;
* D ≤ B_D double edges;
* T ≤ 1 triple edge (t ∈ {0, 1});
* no edge of multiplicity ≥ 4.

Strata are S_(j,t) with j doubles and t triples. Level ℓ(j, t) = j + 2t, so a triple counts as
two doubles. The exit is S_(0,0). Earlier phases (0, 1, 2 of REG⁺) are unchanged, except that
phase 2 leaves at most one triple for phase 3 to handle.

## 2. Switching types

All types are variants of the d-switching. Points 1, 3 lie in u₁ and 2, 4 in v₁, where {1,2},
{3,4} are two pairs of a *multi-edge* u₁v₁. The free pairs are {5,6} (u₂, v₂) and {7,8} (u₃, v₃).
The result is {1,5}, {3,7}, {2,6}, {4,8}. Types are distinguished by the multiplicities they use:

| Type | m(u₁v₁) before | Free pairs taken from | Typical effect on (j, t) |
|---|---|---|---|
| I (GW) | 2 | single edges | (j−1, t) + created doubles |
| I_T | 3 (two of its three pairs) | single edges | (j+1, t−1) + created doubles |
| I_D | 2 | one free pair from a double edge | (j−2, t) + created doubles |
| II (GW booster) | as in GW | | (j+1, t) |

"Created doubles" means the new edges u₁u₂, u₁u₃, v₁v₂, v₁v₃ that were already present as single
edges. Triples created from existing doubles move t.

**Classes** are defined by the reverse configuration they leave in the target:
* A: no new multi-edge;
* B: one new double (GW);
* C: two new doubles in 4-cycle position (u₁u₃, v₁v₃);
* B′: one new triple;
* further classes for each remaining combination with at most two new multi-edges.

## 3. The design constraint from equalising

GW's (equaliseclass) requires, for every (target stratum, class),
q_α(target) = σ(s′)·ρ_τ(s′)/UB_τ(s′) for every source (s′, τ) of that class.

**Design rule (corrected, iteration 11b).** For each (type, target, class) there must be at most
one source stratum.
* Several sources of *different* types are allowed. Each type has its own ρ, exactly as GW's class
  B is fed by type I from S_j and type II from S_{j−1}.
* The option-A obstruction arises only when one *type* reaches the same (target, class) from
  several strata.
* (An earlier version of this section required one source per (target, class) and concluded
  that complementary labels could not be merged. That was too strict and is withdrawn.)

**Check for REG².** Class-C arrivals into (j, 0) come from:
* type I at (j−1, 0);
* I_D at (j, 0) (u₂ ~ v₂ or u₃ ~ v₃ in the target);
* I_DD at (j+1, 0) (both);
* I_T at (j−2, 1) (u₁ ~ v₁);
* mixed types for combined failures.

These are all distinct types, so they can be merged into one class C, whose total count is the
unconstrained count and is therefore flat up to O(d/j + 1/n) (notes §13).

**Consistency of the linked q-values.** A type feeds several classes, and each class may have
several typed sources, so the q-values are linked. For example, I_D from (j, 0) produces both
class-A arrivals into (j−2, 0) (the "u₂ ~ v₂" complement of GW's b_A terms (d)/(e)) and
class-C arrivals into (j, 0). Type I from (j−1, 0) produces class A into (j−2, 0), class B into
(j−1, 0) and class C into (j, 0). So all these classes carry the common value
Q(ℓ) := σρ_I/UB_I at level ℓ = j−1, and I_D(j) must take that same value. The links are
consistent: each class's q equals Q of the level of the standard type-I source that would
produce it. Hence ρ_τ(s) = Q(ℓ(s) + offset_τ)·UB_τ(s)/σ(s), as in GW's (recrho). Feasibility
(ρ ≥ 0, Σ_τ ρ_τ ≤ 1) and the t-rejection 1 − Σ_τ ρ_τ remain to be estimated.

**Superseded (iteration 21).** The design rule above holds only under uniform per-stratum densities with unweighted per-type b-rejection. Lemma WA (exact_sampling.md §18) removes it: acceptance L/W with the weighted total W allows any number of source strata per target.

## 4. Generalised framework (not needed after the correction in §3; kept for reference)

Let the acceptance in step (iii) depend on the class: accept with probability
LB_α(j)/b_α(P′)·κ_α, with class-dependent factors κ_α ≤ 1 chosen to equalise.
* This adds freedom per (source, class) rather than per (source, type).
* Uniformity (GW Lemma `l:equalised`) only needs the expected number of visits to be constant on
  strata, and its proof goes through with q_α(target) = σ(s′)·ρ_τ(s′)·κ_α(s′)/UB_τ(s′).
* So the equalising constraints become per (source, class) and can be met by κ.
* The cost is an extra "class rejection" 1 − κ_α, which is lost mass. It is small only if the
  required κ's are close to 1, i.e. if σ·ρ/UB is already nearly constant across a class's sources.
  That is the same quantitative question as before, moved one level down.

## 5. Item (b): booster frequencies and t-rejection (estimate)

* By §3, ρ_{I_D}(j) = ρ_I(j−1)·(σ(j−1)/σ(j))·UB_{I_D}(j)/UB_I(j−1). Here:
  - UB_I(j−1) ≈ 4jM₁²;
  - UB_{I_D}(j) ≈ 4j·M₁·(8j), since one free pair is taken from the ≈ 4j points in double edges;
  - σ(j−1)/σ(j) = O(1), by GW's (xratio): x_{j+1}/x_j ≤ UB_I(j+1)/LB_A(j) = O(j/d²) = O(1).
  So ρ_{I_D} = Θ(j/M₁) = Θ(d/n). The same holds for I_T, while I_DD = O(d²/n²).
* **t-rejection can be made exactly 0.** Set ρ_I(j) = 1 − Σ_{τ≠I} ρ_τ(j) and solve the system
  backwards from the top level, as in GW Lemma 7 but without the slack ε. At each j the unknown
  x_j enters ρ_τ(j) = K_τ/x_j linearly, so
  x_j(1 − (1 − ΣK_τ/x_j)·L_j) = 1 + R_j, giving x_j = (1 + R_j − L_j·ΣK_τ)/(1 − L_j),
  with L_j = LB_B(j)/UB_I(j). This is feasible as long as ΣK_τ/x_j ≤ 1, which holds since it is
  O(d/n).
* **Losses of the new types.** Each type contributes (its share) × (its relative f/b gap). Every
  d-switching variant has relative gap O(1/n) from vertex coincidences, which is deterministic
  and absorbed into UB, plus Θ(d²/n²) from adjacency coincidences. So I_D and I_T cost
  Θ(d/n)·Θ(d²/n²) = Θ(d³/n³) per level, which is second order. Together with the class-C
  analysis (notes §13), the per-level loss is O(d/n² + d³/n³ + (d²/n²)²). Over d² levels that
  gives polynomial time for d ≤ n^{2/3}/polylog, *if* all the bounds hold as estimated.

## 6. Flatness check and a needed state-space cap (iteration 12)

*Check* (`experiments/reg2_flatness_check.py`, `results/reg2_flatness_check.txt`). Exact b_A (GW)
and merged b_A^tot (no u_k ≁ v_k conditions) on random pairings at n = 40, d = 6, grouped by
stratum:
* relative standard deviation 0.4–1.4% for *both*;
* no consistent gain from merging.

*Interpretation.* At this size the spread of b_A^tot comes from vertex-level terms: Σ_w s_w(s_w−1)
with s_w = d − 2k_w depends on Σ_w k_w², a relative O(1/n) effect that is deterministic only
asymptotically. Its size, ≈ 2.5%, is comparable to the adjacency terms d²/n² ≈ 2% that merging
removes. The check is therefore *inconclusive*, not negative. A decisive check needs n in the
hundreds, with counts computed through adjacency-matrix identities rather than brute force (to do).

*Worst-case gap in the class-C argument, and the fix.*
* If double edges cluster so that some vertices have k_w ≈ d/2 doubles, then s_w ≈ 0, and the
  merged count b_C^tot(P) (pairs of disjoint doubles × single points at u₁ and v₁) can be 0. Then
  LB_C = 0, the deficiency is 1, and class C gains nothing.
* Fix: restrict the phase-3 state space to k_w ≤ K for every vertex, with K = 2·⌈d²/n⌉ + ⌈log n⌉.
  Typically k_w ≈ Poisson(≈ d²/(2n)), so the restriction costs a negligible initial rejection.
  Switchings that would push some k_w above K become invalid, which costs f-rejection
  O(P(k_w = K)·…), negligible.
* With the cap, s_w ≥ d − 2K = d(1 − O(d/n + log n/d)). Then
  b_C^tot ≥ 16·j(j − 2dK)·(d − 2K)²·(1 − O(1/n)), so the worst-case deficiency is
  O(dK/j + K/d) = O(d/j·(d²/n) + d/n + log n/d).
* For j ≈ d² and d ≤ n^{2/3} this is O(d/n + log n/d). Multiplied by the class-C share d²/n², it
  gives a per-level loss O(d³/n³ + d log n/n²), still second order.

*Large-n check* (`experiments/reg2_flatness_large.py`, `results/reg2_flatness_large.txt`).
* Setup: n = 300, d = 15, 120 random pairings, loops allowed and excluded from the single-point
  counts. The merged count b^tot(P) = Σ_{u₁≠v₁} G(a, b, c) uses the closed form
  G = c(c−1)(b−2)(b−3) + 2c(a−c)(b−1)(b−2) + (a−c)(a−c−1)·b(b−1), with a, b the single-neighbour
  counts excluding the partner and c the common single neighbours.
* Residual spread after regressing on (i, L): b^tot 8.3e-4; the adjacency term of GW's b_A
  6.8e-5 (both relative to mean b^tot).
* So the sample-to-sample variation of the merged count is dominated by vertex-level terms (the
  placement of doubles and loops), not by the adjacency term that merging removes.

*What this does and does not show.* The losses in Lemmas S3/S3\*/S4 depend on the gap between the
mean count and a lower bound valid on the *whole* stratum, not on the spread among random pairings.
GW's lower bounds are first-order inclusion–exclusion bounds (M₂² minus a bound for each exclusion
type), so overlaps and clustering only *increase* b above LB. The random-sample spread is therefore
not the deciding quantity. The deciding computation is a worst-case-vs-mean analysis of the merged
counts' lower bounds under the per-vertex cap K, done the way GW prove Lemma `drejb`. This check
neither confirms nor refutes REG².


## 7. The double-adjacency term q: an obstruction to complementation, and a hybrid (iteration 13)

Let q = Σ_w C(k_w, 2), the number of pairs of double edges sharing a vertex. In S_i, E q ≈ 2i²/n,
while min q = 0 (doubles vertex-disjoint).

**The b-side dependence on q is first order.** The number of labelled all-single 2-paths is
Σ_w s_w(s_w−1) with s_w = d − 2k_w. This equals nd(d−1) − 2i(4d−2) + 4Σ_w k_w², and
Σ_w k_w² = 2i + 2q. So b_IA(P′) ≈ base(i) + α·q with α ≈ 16M₂. GW's LB_A must be valid at q = 0,
so mean − LB ≈ α·E q, which relative to M₂² is Θ(d²/n²). This is a genuine first-order b-side
loss: part of the d⁴/n² barrier of PC-b. It is distinct from the f-side triple-creation term.

**Heuristic obstruction: complementation boosters fail beyond √n.**
* To cancel the slope α by complementation, a booster's arrival count must *decrease* in q with
  slope −α. Natural counts with this property are linear in the number of vertex-disjoint pairs
  of doubles, b_V = c·(i² − i − 2q), which forces c = α/2.
* Its constant part is then ≈ (α/2)·i² ≈ 8M₂i². Relative to b_IA ≈ M₂² that is 8i²/M₂ ≈ d²/(2n).
* Equalising makes the booster's frequency proportional to this share, so ρ_V ≈ d²/(2n), which
  exceeds 1 once d > √(2n): infeasible.
* A count cannot be a difference of counts, so this argument covers every complementation booster
  whose count is affine in the number of disjoint double pairs. It does not cover more exotic
  counts.

**Restricting the state space to a window |q − E q| ≤ Δ is too coarse.** Δ must be at least
√(Var q)·polylog ≈ (d²/√n)·polylog. The resulting deficiency per level is
≈ αΔ/M₂² ≈ d²·polylog/n^{3/2}, and polynomial time needs per-level loss O(log n/d²), so
d⁴ ≲ n^{3/2}, i.e. d ≲ n^{3/8} < √n.

**Hybrid that avoids both obstructions (heuristic).**
* Stratify by (i, q). The q-slack disappears, because LB_A(i, q) is exact in q.
* The option-A obstruction (§3, ρ_A ∝ UB_A/σ, t-rejection = spread of UB_A/σ within a level) is
  countered by *σ-tuning boosters*: extra arrivals into the strata where UB_A/σ is too large,
  raising σ there.
* The needed change in σ is only the relative spread of UB_A across q, which is Θ(d²/n²). So these
  boosters need frequency O(d²/n²), which is feasible. Their own losses are second order.

**Correction: the obstruction above is narrower than stated (iteration 13b).** It covers
complementation counts affine in the number of *disjoint* double pairs, whose constant part is
≈ i²/2 times the slope. More local counts escape it.
* The number of *mixed* 2-paths through a vertex (one pair in a double edge, one single pair) is
  Σ_w 2k_w(d − 2k_w) = 4id − 4Σ_w k_w². It decreases in Σk_w² (hence in q) with slope −4, and its
  constant part, 4id, is only ≈ d times the slope.
* A booster type delivering class-A arrivals whose reverse configuration is a mixed 2-path at u₁
  plus a free 2-path at v₁ has arrival count ≈ 4M₂(4id − 4Σk_w²). Its slope can be matched to
  b_IA's +16M₂ per unit of Σk_w². Its constant part is then ≈ 16idM₂, a relative share
  ≈ 16id/M₂² ≈ 4d/n, so its frequency O(d/n) is feasible.
* These are exactly the reverse configurations of GW's class B (a 2-path containing one double
  edge), now used as a *separate type* feeding class A. Under the design rule of §3 that is
  allowed (different type, own ρ).
* So complementing the q-slack inside class A looks feasible beyond √n. The (i, q)-stratification
  plus σ-tuning route is an alternative.
* **CORRECTION (iteration 17): the mixed-2-path booster does not exist as described.**
  - A mixed 2-path at u₁ plus a 2-path at v₁ is the reverse configuration of GW's *class B*.
    Reversing it removes one double (the pair taken from u₁x) and recreates one (u₁v₁), so the
    pre-image lies in the *same* stratum: a lateral move, not a class-A arrival from S_{i+1}.
  - Merging classes A and B is infeasible. Type I would feed one class from two source levels,
    so equalising forces σ(i)ρ_I(i)/UB_I(i) to be one global constant. But σ(i) varies
    geometrically in i while UB_I(i) ∝ i, so ρ_I would be far below 1 at most levels.
  - Keeping u₁'s other double and reversing with single pairs only gives the standard d-switching
    restricted to vertices carrying another double. Its arrival count does not decrease in q in
    the required way.
  - So no remedy for the b-side q-slack within the class-based design is currently known.

So the second layer should combine (i, q)-stratification, which removes the b-side q-slack, with
σ-tuning boosters, which remove the t-rejection that stratification causes, plus classes C, D and T
for the f-side terms. Whether a σ-tuning booster with the right arrival pattern exists is the next
question.

## 8. Inventory by statistic; cycle terms handled spectrally (iteration 14)

The genuine first-order (Θ(d²/n²) relative) terms of §10 of exact_sampling.md depend on only three
statistics of a pairing in S_i:

| Statistic | Where it enters | Remedy |
|---|---|---|
| q = Σ_w C(k_w, 2) (double adjacency) | f: triple creation (c); b_A: overlap through Σk_w² | class T (f); mixed-2-path booster or (i, q)-strata (b) |
| C4D = Σ_{double uv} e(N_s(u), N_s(v)) (4-cycles through a double edge) | f: (b2) | class C (+ complementary types) |
| hom(C₆) = tr(A⁶) (A = single-edge adjacency) | b_A: double adjacency (e), over-subtracted | **second-order Bonferroni with a spectral lower bound (below)**, no new switching |

**Lemma Sp (proved).** Let A be the adjacency matrix of the single-edge graph of P. Write
s̄ = (1/n)·Σ_w s_w for its average degree, which is a function of (i, L, T) only. Then:
1. tr(A⁶) ≥ λ_max(A)⁶ ≥ s̄⁶;
2. W := Σ_{u₁,v₁} (A³)²_{u₁v₁} = tr(A⁶).

*Proof.* (2) holds because A is symmetric. For (1), A is real symmetric, so
tr(A⁶) = Σ_k λ_k⁶ ≥ λ_max⁶, and λ_max ≥ (1ᵀA1)/n = s̄ by Rayleigh. ∎

*Use.* The configurations of GW's b_A-count with u₂ ~ v₂ *and* u₃ ~ v₃ number
W − (degenerate terms with coincident vertices), and the degenerate terms are lower order.
* GW's first-order LB_A subtracts both single-adjacency families in full, so these configurations
  are over-subtracted.
* A second-order (Bonferroni) bound b ≥ M − S₁ + S₂ − S₃ with S₂ ≥ s̄⁶ − (degenerate) is valid
  for every P in the stratum.
* For a random pairing, tr(A⁶) = Σ_k λ_k⁶ ≈ s̄⁶ + O(n·(2√d)⁶) = s̄⁶(1 + O(n/d³)). So the slack
  S₂ − S₂,min relative to b is O(d²/n² · n/d³) = O(1/(nd)), which is negligible.
* *Check* (`results/lemma_sp_check.txt`, random pairings): tr(A⁶)/s̄⁶ = 1.268, 1.058, 1.034, 1.017
  for (n, d) = (400, 20), (400, 40), (800, 60), (1000, 100). That is consistent with
  1 + Θ(n/d³); the semicircle moment C₃ = 5 suggests ≈ 5n/d³.
* *Caveat.* This needs the mean of tr(A⁶) over a stratum, not just for a random pairing. The bulk
  eigenvalues of a random d-regular multigraph are O(√d) whp (Kahn–Szemerédi / Friedman-type
  bounds), and the tail contribution to the mean must be checked. Not done.

**Consequence.** The second layer needs new switchings only for q and C4D. These are local
statistics around double edges:
* C4D: class C plus its complementary types I_D, I_DD, I_T (§3);
* q: class T on the f-side, and the mixed-2-path booster on the b-side (§7).

**Correction (iteration 23).** This inventory misses the global 4-cycle count #C4 of the single-edge graph. It enters b_A through the coincidence of adjacency events (u₁∼v₁ together with u₂∼v₂ or u₃∼v₃) at relative weight ≈ 2d²/n² per step. Worst-case bounds on #C4 (spectral or Cauchy–Schwarz) lose relative n/d², giving cumulative d²/(2n). See exact_sampling.md §20.

## 9. Windows on first-order statistics: a correction and the boundary problem (iteration 15)

**Correction of §7.** The window computation there had an arithmetic slip. The b-side slope in q is
α ≈ 16M₂ per unit q, and b ≈ M₂², so a window of width Δ costs α·Δ/M₂² = 16Δ/M₂ = 16Δ/(nd²) per
level.
* With Δ ≈ √(Var q)·√(log n) ≈ (d²/√n)·√(log n), this is O(√(log n)/n^{3/2}) per level, not
  d²·polylog/n^{3/2}.
* Over i₁ ≈ d² levels the total is O(d²√(log n)/n^{3/2}), which is O(log n) for d ≤ n^{3/4}.
* Only a *lower* window edge is needed: b_IA increases and f_I decreases in q, so the worst case
  for both is at low q.
* Likewise for C4D: slope × width / UB ≈ √(i d³ log n / n)/(i M₁) per level, negligible.

So windows on the first-order statistics would remove the Θ(d²/n²) per-level losses *without new
switching classes*, if the exact first-order coefficients are put into UB/LB. The remaining loss
would be second order, (d²/n²)² per level, which allows d up to ≈ n^{2/3}.

**The boundary problem (why this does not yet work).**
* Restricting Φ to {q ≥ q_low(i)} inside S_i creates states at the window edge.
* A reverse d-switching recreates the double u₁v₁ and raises q by ≈ k_{u₁} + k_{v₁}, which is
  ≈ 2·(2i/n) on average. Meanwhile q_low(i+1) − q_low(i) ≈ 4i/n.
* So for P′ at the lower edge, a *constant fraction* of its pre-images lie below the level-(i+1)
  window, are excluded from Φ, and do not count. Then b(P′) is a constant factor below typical,
  LB(i) ≤ min b drops by a constant factor, and the deficiency is Θ(1) per level. Fatal.
* Stratifying by (i, q) to isolate the edge strata leads back to option A. ρ_A = c·UB_A/σ with
  c ≤ min_s σ/UB_A, and that minimum is attained at the edge strata, whose σ is a constant factor
  low. This forces ρ_A below 1 by a constant factor in *typical* strata too, so the t-rejection is
  Θ(1).

**Possible repair (open).** Add boosters that feed only the edge strata, restoring their σ to the
typical level. The edge strata carry stratum mass ≈ e^{−Θ(log n)}, so the total booster flow is
tiny. But each booster needs a source with enough mass and the right arrival pattern, and its own
equalising constraint must be consistent. Whether such an "edge booster" exists is the next
question. If it does, windows plus edge boosters could reach d ≈ n^{2/3} with only GW's switching
types.

**Candidate edge booster (iteration 15b).**
* *Definition.* Type V is the d-switching restricted to removing a double edge u₁v₁ with
  k_{u₁} + k_{v₁} ≥ κ, for a threshold κ ≈ 2λ + c√λ, where λ = 2i/n. It has its own UB_V and ρ_V.
  Such a switching lowers q by ≈ k_{u₁} + k_{v₁} − 2 ≥ κ − 2, more than the typical 2λ, so from
  in-window states of level i+1 just above q_low(i+1) it lands on the edge strata of level i.
* *Requirement.* The arrivals in an edge stratum must restore its σ to the smooth profile
  c_{i+1}·LB_A(i, q). This is a consistency condition on ρ_V(i+1, q′) for the edge-adjacent
  source strata only, and there are O(1/√λ) of them per level.
* *Cost.* The booster flow is concentrated on states within O(1) of the window edge, which carry
  stratum mass e^{−Θ(log n)}. So ρ_V can be large on those sources at negligible global cost.
* *What must be checked:*
  - (a) the equalising system with type V is solvable with ρ_V ≤ 1 on the edge-adjacent sources;
  - (b) the type-V arrivals hit the *edge* strata and not interior ones, or the interior σ is
    perturbed only at lower order;
  - (c) the type-V switchings' own f/b deficiencies;
  - (d) windows for C4D, which create their own edge strata in a second dimension.
* Status: candidate only.

**Why the edge booster cannot be localized, and the Δ-splitting trade-off (iteration 16).**
* Type V's moves from one source stratum land in several target strata, because the q-drop
  Δ = k_{u₁} + k_{v₁} − 2 varies by switching. So each target is fed by type V from several
  source strata. By the design rule of §3, σρ_V/UB_V must then be one constant per level, and
  V raises σ uniformly across q instead of only at the edge. The edge deficit, which consists
  of the type-I pre-images with small Δ that fall outside the window, remains.
* *Fix:* split type I (and V) by the exact q-drop Δ, giving types I_Δ. Each (type, target) then
  has a unique source, and q_A(t) is a free variable per target stratum. Zero t-rejection then
  reads Σ_Δ q_A(s − Δ)·UB_{I_Δ}(s)/σ(s) = 1 for every source s, together with
  σ(t) = 1/|Φ| + q_A(t)·LB_A(t) + …. This is a square linear (convolution-type) system that can
  give the edge targets larger q_A, so it repairs the equalising side.
* *New cost:* f_{I_Δ}(P) is proportional to the number of double edges whose endpoint sum
  k_u + k_v equals Δ + 2. Within a stratum (i, q), that count fluctuates by a relative
  ≈ 1/√(i·P(k-sum = Δ+2)), about 1/d for typical Δ, and min-versus-max over the stratum is worse.
  So UB_{I_Δ} − f̄_{I_Δ} is a relative Θ(1/d) or more, a per-step loss far above the
  O(log n/d²) budget.
* *Note.* With §7's mixed booster withdrawn (iteration 17), the b-side q-slack has *no* remedy at
  present, in either the class-based or the window design.
* *Conclusion for windows.* Hard windows create edge deficits. Localizing a repair needs exact-Δ
  types, and those reintroduce first-order (even larger) fluctuation losses through the
  k-histogram. Neither variant is viable as stated. The remaining hope inside route 1′ is the
  class-based design (§2–§8, mixed-2-path booster, classes C/D/T), which keeps Δ aggregated. This
  is recorded as the current best plan.

Status: specification incomplete. Next:
(a) explicit UB/LB for types I_D, I_DD and I_T (counts of labelled choices);
(b) estimate the t-rejection 1 − Σ_τ ρ_τ(s) from the ρ formula in §3. It is small iff the
    booster-like types (I_D, I_DD, I_T) have ρ = O(d²/n²);
(c) the per-class deficiency bounds and Lemma S4 per level.
