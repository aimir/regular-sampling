# Theorem FULL: consolidated proof (written in parts)

This document rewrites the route-4′ argument for every d (full_theorem.md) as one self-contained proof. Every lemma
appears once, in its corrected final form, with its proof. Section numbers §N refer to `exact_sampling.md`, where
the history, failed attempts and numerical checks are recorded.

**Status: Parts I–V written (iterations 106–110); first line-by-line check pass done in iteration 111 (exact_sampling.md §104),
which found three substantive gaps and rewrote II.4, IV and V accordingly. Second pass (iteration 112, §105): constant-level fixes in IV–V,
one undercounting term in FB-L's backward bound (fixed; counting proofs now written out in III.1), per-edge b̲ in CPROB.
Third pass over Parts I–II (iteration 113): no new errors. Cited statements checked against the sources: [IM] (§105), [H] and
[LS] (§107). The range d ≤ n^{1/4} is covered by FB′ (§106), so PC-b is not used. Fourth (adversarial) pass over the exactness
chain (iteration 128, §112): one proof gap in QINV step 4 (a dropped t = 0 term), fixed with a larger constant and no
downstream effect. Iterations 130–138: all constants made explicit (notes/im_explicit.md for [IM] Theorems 1.2 and 1.4 on
FULL's hosts, Lemma FB-SUCC′ for the switching samplers), so Theorem FULL is now stated in constructive form (Part V). This
found four constant-level corrections in the [IM] bookkeeping, and changed F_p's orders to (ℓ₀⁺, r₀⁺). A second check pass of the
explicit layer (iterations 139–142) found six more constant-level corrections (§115), including two small gaps in [IM]'s Appendix B
arguments, closed by margins.** Not independently
verified; not claimed.

**Literature used** (statements checked, proofs not):
- [IM] M. Isaev and B. D. McKay, *Asymptotic enumeration of graph factors by cumulant expansion*, arXiv:2508.18731,
  Theorems 1.2 and 1.4, with the uniformity of their constants stated in §1.1.
- [H] M. Huber, *Nearly optimal Bernoulli factories for linear functions*, Combin. Probab. Comput. 25 (2016),
  arXiv:1308.1562.
- [LS] L. Lu and L. A. Székely, *A new asymptotic enumeration technique: the Lovász Local Lemma*, arXiv:0905.3983,
  Lemma 1 and Theorems 1 and 3.
- [Ho] W. Hoeffding (1963), §6 (hypergeometric tails dominated by binomial ones); V. Chvátal (1979).
- [Da] J. N. Darroch (1964): an integer mean of a Poisson-binomial distribution is a mode.

---

## Part I. The exact-sampling framework

Throughout, a *degree sequence* is y = (y₁, …, y_m) on an ordered vertex set, and N(y) is the number of labelled
simple graphs with degree sequence y (N(∅) := 1).

### I.1 The exposure tree

A *node* is a partial graph: the rows (full neighbourhoods) of the vertices exposed so far, in the order they were
exposed. It determines the residual vertex set R and the residual degree sequence y on R. A node's *children* are
obtained by exposing one residual vertex v, chosen by a deterministic rule from the node:
- the children are the sets S ⊆ R ∖ {v} with |S| = y_v;
- child_S has residual set R ∖ {v} and residual degrees y_u − [u ∈ S];
- the leaves are the nodes with R = ∅.
A simple graph with the root degree sequence determines a unique root-to-leaf path, and conversely. So
N(y) = Σ_S N(child_S), and N(node) := N(residual sequence) counts the leaves below the node.

### I.2 Lemma SAR (exactness)

Let U ≥ 0 be a function on nodes with:
- U(leaf) = 1;
- U(v) > 0 whenever N(v) > 0;
- Σ_{children c}U(c) ≤ U(v) at every node with U(v) > 0.

The SAR process starts at the root. At node v it moves to child c with probability U(c)/U(v), and stops with
*rejection* with the remaining probability. It outputs the graph on reaching a leaf. Then every graph is output with
probability exactly 1/U(root), and P(accept) = N(root)/U(root).

*Proof.* The path of a graph G visits nodes v₀, …, v_n, all with N > 0 and hence U > 0. The probability of following
it is Π_iU(v_{i+1})/U(v_i) = U(v_n)/U(v₀) = 1/U(root). Distinct graphs have distinct paths. ∎

*Lemma VISIT.* The probability that SAR reaches a node v is exactly U(v)/U(root), by the same telescoping product.

### I.3 Lemma HANDOFF

Let H be a set of nodes, none an ancestor of another. For each v ∈ H let A_v be a randomised algorithm that outputs
each completion of v (a graph on R(v) with degree sequence y(v)) with probability exactly c_v > 0, and otherwise
fails. Set U(v) := 1/c_v on H, and require the conditions of Lemma SAR only at nodes outside H's subtrees. If SAR runs
A_v once on reaching v ∈ H, every graph is output with probability 1/U(root).

*Proof.* For a graph whose path passes through v ∈ H, the probability is (U(v)/U(root))·c_v = 1/U(root). ∎
Note c_v·N(v) ≤ 1, so U(v) ≥ N(v).

### I.4 Lemma IMPLICIT (nested exact coins)

Call a node v *implicit* if U(v) is defined as Σ_cU(c) but never computed. Suppose each implicit v comes with:
- an exactly samplable proposal q_v on its children;
- a computable number Z_v and a constant B_v ≥ 1, with U(c)/q_v(c) ≤ B_vZ_v for every child c. For implicit children,
  the computable condition B_cZ_c ≤ q_v(c)B_vZ_v must also hold.

*Coin(v):* draw c ~ q_v. If c is not implicit, return heads with probability U(c)/(q_v(c)B_vZ_v). If c is implicit,
return Coin(c) AND an independent coin of probability B_cZ_c/(q_v(c)B_vZ_v).

Then P(Coin(v) = heads) = U(v)/(B_vZ_v), by induction on the (finite) nesting depth:
Σ_c q_v(c)·U(c)/(q_v(c)B_vZ_v) = U(v)/(B_vZ_v), and for implicit c the two factors multiply to U(c)/(q_v(c)B_vZ_v).
- *A step at an implicit node:* repeat (draw c ~ q_v, flip the corresponding coin) until heads, then move to c. Since
  Σ_cU(c) = U(v), this moves to c with probability exactly U(c)/U(v). The expected number of tries is B_vZ_v/U(v).
- *A step at an explicit node u with implicit children:* the coins of I.5 for an implicit child c_S are Coin(c_S) AND
  a coin of probability B_cZ_c/(q(S)U(u)B̃). This requires B̃ ≥ B_cZ_c/(q(S)U(u)).
Lemma SAR applies, because implicit nodes satisfy its condition with equality. ∎
*(Since §104, SAR-FULL no longer uses implicit nodes: fallback nodes are handled by Lemma LEAF-COIN instead. The lemma
is kept as a tool.)*

### I.5 Lemma SAR-BF (a step from an explicit node)

Let u be an explicit node (U(u) computable) with ρ := Σ_cU(c)/U(u) ≤ 1 − δ. Let q be an exactly samplable proposal on
u's children with q(S) > 0 whenever U(child_S) > 0. Let w(S) := U(child_S)/(q(S)U(u)) ≤ B̃ for all S, with w computable
to arbitrary precision.
- A *base coin*: draw S ~ q and V ~ Unif(0, 1), and report heads iff V < w(S)/B̃. Its probability is ρ/B̃. Decide
  V < w(S)/B̃ by refining both reals lazily; the expected number of refinements is O(1).
- Feed base coins to Huber's linear Bernoulli factory [H] for f(p) = B̃p on p ≤ (1 − δ)/B̃. It returns heads with
  probability exactly ρ, using O(B̃/δ) base coins in expectation.
  - [H, Theorem 1], checked against arXiv:1308.1562v2 (§107): "The algorithm of Section 2 is a Bernoulli factory with
    running time sup_{p∈[0,(1−ε)/C]} E[T] ≤ 9.5 ε^{−1} C."
  - The factory needs C > 1 and ε > 0, but not p. Its output is exactly Bern(Cp), by optional stopping on a bounded
    martingale, and it terminates almost surely.
  - Here C = B̃ ≥ B* = 2e^{K₃} > 1, ε = δ, and p = ρ/B̃.
- On tails, reject. On heads, draw the child by rejection: propose S ~ q and accept with probability w(S)/B̃. The
  child is then ∝ U(child_S), using O(B̃/ρ) proposals in expectation. This stage runs only after heads, which has
  probability ρ, so its unconditional expected cost is O(B̃).
- So the step moves to child S with probability ρ·U(child_S)/ΣU = U(child_S)/U(u), as Lemma SAR requires. ∎

### I.6 Lemma CPROB (computable per-graph probability of f/b-rejection samplers)

Consider an algorithm of this form:
- draw a uniform pairing P₀ of the M points (configuration model), and *fail* unless P₀ ∈ A, a union of strata;
- while P is not simple, perform one switching: from P in stratum t, pick uniformly one of f̄(t) slots, of which
  f(P) ≤ f̄(t) are valid (an invalid slot means fail). The switching lands in stratum t′. Continue with probability
  b̲(t′)/b_t(P′), and fail otherwise, where b_t(P′) ≥ b̲(t′) is the number of valid slots from stratum t leading to P′;
- output the simple pairing's graph.
"Fail" ends the run without output; the run is not repeated inside the algorithm. (§104: earlier drafts said
"restart", which would change the per-graph probability.)

Suppose the strata form a DAG that is decreased by every switching. The bound b̲ may depend on the edge t → t′ (in FB′
the stratum (0, j) is entered both by l-switchings and by d-switchings), so write b̲_t(t′) ≤ b_t(P′) for all P′ in t′.
Then each pairing P′ of stratum t′ is visited with probability σ(t′), where
  σ(t′) = [t′ ⊆ A]/(M − 1)!! + Σ_{t→t′}σ(t)·b̲_t(t′)/f̄(t),
and each simple graph is output in one run with probability exactly c = σ(simple)·Π_iy_i!.
*Proof.* By induction along the DAG:
Visit(P′) = [P′ ∈ A]/(M − 1)!! + Σ_{(P, slot)→P′}σ(t)·(1/f̄(t))·b̲(t′)/b_t(P′), and the number of (P, slot) from stratum t
landing on P′ is b_t(P′). A simple graph has Π y_i! pairings. ∎

### I.7 Lemma LEAF-COIN (terminal nodes with U = N, never computed) (§104)

Let f be a node and A_f a randomised algorithm that, in one run, outputs each completion of f with probability exactly
c_f > 0 (c_f computable) and otherwise fails; write P_succ(f) = c_f·N(f). Set U(f) := N(f) and make f terminal.
- (a) *Arrival.* Repeating A_f until it succeeds outputs a uniformly random completion of f, after 1/P_succ(f) runs in
  expectation.
- (b) *Coins.* For every computable t ∈ [0, c_f], one run of A_f AND an independent coin of probability t/c_f is a coin of
  probability exactly t·N(f).
- (c) *Use in SAR.* On reaching f, run (a). In a SAR-BF step at f's parent u (I.5), the base coin for the child S = f
  uses (b) with t := 1/(q(S)U(u)B̃). This is valid iff B̃ ≥ 1/(c_f q(S)U(u)) = w(S)/P_succ(f).
Then every graph whose path passes through f is output with probability (U(f)/U(root))·(1/N(f)) = 1/U(root).

*Proof.* (a) Conditionally on success each completion has probability c_f/(c_fN(f)). (b) The two coins are independent,
with probabilities c_fN(f) and t/c_f. (c) This is Lemma HANDOFF for the algorithm (a), whose per-completion probability
is 1/N(f) = 1/U(f). The coin of (b) has probability N(f)/(q(S)U(u)B̃) = w(S)/B̃, which is what I.5 needs. ∎
*Why it matters.* U(f) = N(f) carries no excess, so superadditivity at f's parent needs no information about how
likely f is (contrast §104, gap 1). The price is a large envelope B̃ at the parent, paid only at rare nodes.

### I.8 Lemma BASE

N(y) for y on m vertices is computable exactly in time 8^m·poly(m), by recursion over degree *multisets*. Expose a
vertex of the largest degree; its neighbourhood is determined up to symmetry by the numbers k_c chosen from each
degree class, with weight Π_cC(n_c, k_c). There are ≤ 4^m multisets and ≤ 2^m choices of (k_c). Uniform sampling
follows from the same counts. ∎

### I.9 Checks (harness)

*End-to-end check (iteration 143).* experiments/full_toy.py runs SAR-FULL in miniature: roots (2,)⁷ and (3,3,2,2,2,2).
- *Node types.* All four types of V.2 are present, with the real component samplers:
  - BASE for m ≤ 3;
  - FB-fallback at severe nodes (residual degree 0), with LEAF-COIN (a) and (b) using real FB runs;
  - HAND-OFF at m = 4, with one real FB′ run and U = 1/c from CPROB;
  - formula nodes, with SAR-BF's proposal, base coins and LEAF-COIN coins.
- *Simplifications.*
  - The Bernoulli factory is an oracle that uses the exact ρ_v. In FULL it is [H].
  - K_m and B̃ are calibrated by enumeration so that (E1)–(E4) hold at this size. In FULL they come from the explicit
    constants, which apply only for m ≥ m₁.
  - F is a closed-form binomial estimate rather than F_p, and the proposal is uniform. Neither affects exactness.
- *Result.* The output passes the harness report (results/full_toy.txt; test_full_toy_end_to_end_uniform). Three
  further seeds of 30 000 samples at (2,)⁷ give the 7-cycle versus 3+4 split within |z| ≤ 1.32.
  The run saved in results/full_toy.txt (seed 7) shows p ≈ 0.04 for that split. It is not repeated on independent seeds
  (z = −0.51, −0.84, +1.32, combined z ≈ 0), so it is a fluctuation, not a bias.
- *No oracle (iteration 144).* experiments/huber_factory.py implements [H]'s linear Bernoulli factory, transcribed line by
  line from arXiv:1308.1562 §2.2, with Geo(a) on {1, 2, …}. full_toy.py can drive the SAR-BF factory event with it, using
  the real base coins: proposal draw, w(S)/B̃ coins, and LEAF-COIN coins with real FB runs.
  - With FULL's own slack m^{−2} at (3,3,2,2,2,2), and with slack ½ at (2,)⁷, the output passes the harness report
    (labelled p = 0.36 and 0.78).
  - Tests: test_huber_linear_factory_mean and test_full_toy_with_huber_factory_uniform.
  - The only remaining toy simplification is calibration: K_m and B̃ come from enumeration instead of the explicit
    constants, which apply only for m ≥ m₁.

The following were run in the harness:
- SAR exact path probabilities: test_sar_exact_uniformity_small;
- SAR-BF with an oracle factory: test_sar_bf_step_exact;
- IMPLICIT with nested coins: test_implicit_nodes_sar_uniform (Monte Carlo);
- CPROB by exact rational propagation: test_cprob_recursion_exact;
- SAR plus HANDOFF to an f/b-rejection sampler with U = 1/c: test_sar_handoff_cprob_uniform (Monte Carlo);
- SAR plus LEAF-COIN (terminal U = N, parent step through one FB run AND a computable coin, FB repeated on arrival):
  test_sar_leafcoin_uniform (Monte Carlo, plus the acceptance rate against N/U(root)); experiments/leafcoin_toy.py
  also checks superadditivity exactly at every non-terminal node;
- FB′ (loops phase, then doubles phase, per-edge b̲ in the 2-D strata DAG): test_fbprime_cprob_exact (exact rational
  per-graph output probabilities, all equal to c) and test_fbprime_root_uniform (FB′ until success, Monte Carlo);
- BASE against brute force: test_multiset_count_matches_self_reduction.

---

## Part II. β-model estimates

*Notation.*
- λ(x) := eˣ/(1 + eˣ) and w(x) := λ′(x) = λ(x)(1 − λ(x)).
- For y on a vertex set V with |V| = m and host K_V: F_j(β) := Σ_{k≠j}λ(β_j + β_k).
- β*(y) is the unique solution of F(β) = y. It exists iff y is in the interior of the degree-sequence polytope (the
  maximum-likelihood estimate of the β-model).
- J(β) := ∂F/∂β is the weighted signless Laplacian Q_w with weights w_jk = w(β_j + β_k): Q_w = Σ_{j<k}w_jk(e_j + e_k)(e_j + e_k)ᵀ.
- y is *(C, λ)-tame* if β*(y) exists and max_j β*_j − min_j β*_j ≤ C. Write λ_res := Σy/(m(m − 1)) for its density.

### II.1 Facts from [IM] (used as black boxes)

Fix σ ∈ (0, 1), B > 0, C > 0 and p ≥ 1. There is m₁ = m₁(σ, B, C, p) such that for every m ≥ m₁ and every C-tame y on
K_m with Λ := λ_res(1 − λ_res) ≥ Bm^{σ−1}:
- **(IM1)** [IM, Thm 1.2 with δ = 0] N(y) = F_p(y)·(1 + θ), with |θ| ≤ c_pm^{−p}. Here
  F_p(y) := 2M*(y)(2π)^{−m/2}|Q_w|^{−1/2}·exp(Σ_{r≤r₀}κ_r/r!), M*(y) := Π_{j<k}(1 + e^{β_j+β_k})e^{−Σβ_jy_j} at β = β*(y),
  and κ_r are the cumulants of R_{ℓ₀}(Y) for Y ~ N(0, Q_w^{−1}). F_p is computable to any precision in time poly(m) for fixed
  (σ, p).
  - *The cumulant sum is real.* The Taylor coefficients satisfy c_ℓ ∈ i^ℓℝ, because log(1 + λ(e^{−iz} − 1)) is the complex
    conjugate of log(1 + λ(e^{iz} − 1)) for real z. Hence R(−Y) = conj(R(Y)). Since Y and −Y have the same law, R(Y) and
    conj(R(Y)) have the same law, so every κ_r is real. So F_p > 0. (§105)
- **(IM2)** [IM, Thm 1.4] For every pair uv, P_unif(uv ∈ G) = λ(β_u + β_v)·(1 + θ_uv) with |θ_uv| ≤ c′/(Λm).
- **(IM2′)** [IM, Thm 1.4 with an approximate β] Let the host be K_m − av and the degrees x − e_a − e_v, where x is C-tame
  on K_m. Take β := β*(x). Then δ_j := Σ_{k: jk∈host}λ(β_j + β_k) − d_j vanishes except at a and v, where it equals
  1 − λ(β_a + β_v). So ‖δ‖_∞ ≤ 1 and ‖δ‖₁ ≤ 2, and Thm 1.4 gives P(uw ∈ H) = λ(β_u + β_w)(1 + O(1/(Λm))) for every edge uw of
  the host. No MLE for the modified host is needed.

*Source check (iteration 112, §105: arXiv:2508.18731v1 §1.1 re-read).*
- **Assumptions 1.1**, for host G on n vertices, degrees d, a vector β and δ_j := Σ_{k: jk∈G}λ_jk(β) − d_j:
  - (a) d_j ≤ g_j;
  - (b) |β_j − β_k| ≤ C;
  - (c) Λ ≥ Bn^{σ−1}, where Λ := λ(1 − λ) and λ := Σd_j/Σg_j;
  - (d) Cheeger constant h(G) ≥ Λ^{−1}log²n, and least signless-Laplacian eigenvalue q(G) ≥ τ_Qn;
  - (e) ‖δ‖_∞ = O(Λ^{1/2}n^{1/2−σ/2}) and ‖δ‖₁ = O(n^{1+ε}).
- **Theorem 1.2:** N(G, d) = 2M(G, d)/((2πΛn)^{n/2}|A|^{1/2})·exp(Σ_{r=1}^{r₀}κ_r(R_{ℓ₀}(Y))/r! + O(n^{−p})), where:
  - ℓ₀ := 2⌈(1 + p)/σ⌉ and r₀ := ℓ₀ − 2;
  - R_{ℓ₀}(θ) := iΣδ_jθ_j + Σ_{ℓ=3}^{ℓ₀}Σ_{jk∈G}c_ℓ(λ_jk)(θ_j + θ_k)^ℓ, with c_ℓ the Taylor coefficients of
    log(1 + λ(e^{iz} − 1));
  - ΛnA is defined by Σ_{jk∈G}c₂(λ_jk)(θ_j + θ_k)² = −½Λn·θᵀAθ;
  - Y is Gaussian with covariance (ΛnA)^{−1}.
  Since c₂(λ) = −½λ(1 − λ), we have ΛnA = Q_w, so (2πΛn)^{n/2}|A|^{1/2} = (2π)^{n/2}|Q_w|^{1/2}, and Y ~ N(0, Q_w^{−1}). This is
  F_p as written above (δ = 0, p = 3, σ = 1/8: r₀ = 62).
- **Theorem 1.4:** under Assumptions 1.1 with ‖δ‖₁ = O(Λn), P(uv ∈ H) = (1 + O(Λ^{−1}n^{−1}(‖δ‖₁ + 1)))·λ_uv(β).
- **Constants:** "n₀ = n₀(p, B, C, σ, τ_Q, ε), ε₀ = ε₀(p, B, C, σ, τ_Q) > 0 … depending only on the arguments listed", for
  n ≥ n₀ and 0 < ε ≤ ε₀. The O(·) constants depend on the same arguments. We fix ε := ε₀; it enters only through (e).
- **Our hosts.**
  - K_m: (a) y_j ≤ m − 1; (b) by tameness; (c) by V.3(i); (d) h(K_m) ≥ m/2 ≥ Λ^{−1}log²m because Λm ≥ λm/5 ≥ (6B/5)m^{1/8}
    ≥ 2log²m for m ≥ m₁, and q(K_m) = m − 2 ≥ m/2; (e) δ = 0.
  - K_m − av: h ≥ m/2 − 1, and q ≥ m − 4 (a rank-one change of norm 2); (e) ‖δ‖_∞ ≤ 1 ≤ O(Λ^{1/2}m^{1/2−σ/2}) since
    Λm ≥ Bm^σ.
  So τ_Q := ½ works throughout, and all constants are uniform over the nodes of SAR-FULL with m ≥ m₁.

*Explicit form (iterations 130–138; notes/im_explicit.md).* Every constant above is now explicit:
- **F_p uses (ℓ₀⁺, r₀⁺) := (2⌈(1 + p)/σ⌉ + 2, 2⌈(1 + p)/σ⌉)**, two orders more than [IM]; that is (66, 64) for
  p = 3, σ = ⅛. With [IM]'s own (ℓ₀, r₀) the exponent margin is zero when (1 + p)/σ ∈ ℤ (im_explicit.md step 6d,
  Correction 1).
- (IM1) holds with **c_p = 17** for m ≥ n_EIM(p, σ, ε, B/4, C), by Theorem EIM (step 6a), on the hosts K_m − F with
  |F| ≤ 2, and with ‖δ‖_∞ ≤ 2, ‖δ‖₁ ≤ 4.
- (IM2) and (IM2′) hold with **c′ = 8c_Δ + 36**, c_Δ := Σ_{r=2}^{r₀⁺}2^{r+1}K_r(ℓ₀⁺, S)(8e^{6C})^r/r! at p = 1, for m ≥ n_EEP,
  by Theorem EEP (step 6b).
- ε := σ/16.
- All thresholds are "least m with an explicit inequality" (steps 1–6e). experiments/im_thresholds.py evaluates them;
  for FULL's parameters ln n_EIM ≤ 2.32·10⁹.

### II.2 Lemma QINV (inverse of a weighted signless Laplacian)

Let Q = D + W be the weighted signless Laplacian of K_m (m ≥ 3), with weights w_jk ∈ [w_min, w_max]. Put α := w_min/w_max,
α′ := (m − 2)α/(m − 1) and a := 3/(2α(m − 1)) + 2/(αα′(m − 1)). Then:
- |(Q^{−1})_jk| ≤ a/((m − 1)w_min) for j ≠ k;
- 0 < (Q^{−1})_jj ≤ (1 + a)/((m − 1)w_min);
- hence ‖Q^{−1}‖_{∞→∞} = ‖Q^{−1}‖_{1→1} ≤ Ξ/((m − 1)w_min), with Ξ := 1 + ma ≤ 1 + 2/α + 3/α² for m ≥ 6
  (for 3 ≤ m < 6 use 1 + 3/α + 6/α²; §104, corrected in §112).

*Proof.*
1. Q = D(I + P) with P := D^{−1}W row-stochastic and reversible, with stationary π_k = D_k/ΣD ≤ 1/(α(m − 1)) and
   P_max ≤ 1/(α(m − 1)).
2. For j ≠ j′, Σ_{k∉{j,j′}}min(P_jk, P_j′k) ≥ α′. So the Dobrushin coefficient is ≤ 1 − α′, giving
   Σ_l|P^t(j, l) − π_l| ≤ 2(1 − α′)^t and, for t ≥ 1, |P^t(j, k) − π_k| ≤ 2P_max(1 − α′)^{t−1}.
3. (I + P)^{−1} = Π/2 + Σ_{t≥0}(−1)^t(P^t − Π), with Π := 1πᵀ. Indeed (I + P)Π/2 = Π, and the alternating series telescopes
   under I + P to I − Π.
4. Hence |[(I + P)^{−1}]_jk| ≤ 3π_k/2 + 2P_max/α′ for j ≠ k, and ≤ 1 + π_k/2 + 2P_max/α′ for j = k. (The t = 0 term of
   the series contributes |δ_jk − π_k|, which is π_k for j ≠ k and ≤ 1 for j = k. §112 corrected an earlier version that
   dropped the π_k for j ≠ k.)
5. Multiply by D^{−1} ≤ 1/((m − 1)w_min). Q^{−1} is symmetric, so its ∞→∞ and 1→1 norms coincide. ∎
(Checked: experiments/qinv_check.py.)

### II.3 Lemma MV (mean-value control of β*)

Let y be tame, with β := β*(y), and let y′ := y + Δ (on the same vertex set, or on a subset after restriction, with Δ
then absorbing the removed vertex's contributions). Fix T > 0. Let w̲(T) and w̄(T) be the min and max of w on
[min_{j≠k}(β_j + β_k) − 2T, max_{j≠k}(β_j + β_k) + 2T], α_T := w̲/w̄ and Ξ_T := Ξ(α_T). If
  ρ_∞ := ‖Δ‖_∞·Ξ_T/((m − 2)w̲(T)) < T,
then β*(y′) exists, and η := β*(y′) − β satisfies ‖η‖_∞ ≤ ρ_∞ and ‖η‖₁ ≤ ‖Δ‖₁·Ξ_T/((m − 2)w̲(T)).

*Proof.*
1. *Identity.* For any η with ‖η‖_∞ ≤ T, F(β + η) − F(β) = J̄η, where J̄ := ∫₀¹J(β + tη)dt is a weighted signless Laplacian
   with weights in [w̲, w̄] (the fundamental theorem of calculus along t).
2. *A priori bound.* So any solution of F(β + η) = y + θΔ with ‖η‖_∞ ≤ T has ‖η‖_∞ ≤ ‖J̄^{−1}‖_∞·θ‖Δ‖_∞ ≤ ρ_∞ < T, by
   QINV for J̄ on m′ ≥ m − 1 vertices. Likewise in ℓ¹.
3. *Continuation.* The set of θ ∈ [0, 1] for which a solution with ‖η‖_∞ ≤ T exists contains 0.
   - It is open, by the implicit function theorem: J is positive definite.
   - It is closed: solutions stay in the compact ball ‖η‖_∞ ≤ ρ_∞ < T.
   So it is [0, 1]. ∎
(This supersedes LIP, LIP-λ and the original MV of §84, §91, §92.)

*Two uses.*
- (a) *Exposure step.* Exposing vertex 1 with neighbourhood S gives child degrees y_j − s_j on V ∖ {1}. In terms of the
  restricted parent β|, the right-hand side moves by r_j = λ(β₁ + β_j) − s_j, so ‖r‖_∞ ≤ 1 and ‖r‖₁ ≤ 2y₁.
- (b) *Unit shift.* y′ = y + e_a − e_b: ‖Δ‖_∞ = 1 and ‖Δ‖₁ = 2.

*Scale.* For a C-tame y with density λ_res ≤ ½ and T ≤ 1, w̲ ≥ λ_res·e^{−2C−4}/4 and w̄ ≤ λ_res·e^{2C+4}. So in (a),
‖η‖_∞ = O_C(1/(λ_res·m)) and ‖η‖₁ = O_C(y₁/(λ_res·m)) = O_C(1).

### II.4 Lemma TAME-λ (two-sided form, §104)

*Notation.* For y on m vertices and 0 < λ ≤ ½ put D := λ(m − 1), D̄ := (1 − λ)(m − 1), and for each vertex the *degree ratio*
r_j := y_j/D and the *co-degree ratio* r̄_j := (m − 1 − y_j)/D̄. (Since λ ≤ ½, D̄ ≥ D and r̄_j ≤ 2.)

**Lemma.** Let m ≥ 6, fix 0 < ε′ ≤ ½ and K′ ≥ 1, and put C₁ := log(K′/ε′) + log(1/ε′) + 2. Suppose:
- (bulk) B ⊆ V with |B| ≥ (1 − δ)m and |y_j − D| ≤ ηD for j ∈ B;
- (outliers) every j ∈ O := V ∖ B has r_j ∈ [ε′, K′] and r̄_j ≥ ε′;
- δ ≤ ε′/8, η ≤ ¼, 1/m ≤ ε′/16, and ζ := 2η + 2δ + 3δe^{2C₁} satisfies ζ·2^{10}e^{10C₁+10} < 1.
Define β̂_j := b on B, where λ(2b) = ρ := ȳ_B/(m − 1) and ȳ_B is the bulk mean, and β̂_j := logit(y_j/|B|) − b on O.
Then y is C-tame with C := 2C₁ + 2, and ‖β*(y) − β̂‖_∞ < 1.

*Why two-sided (§104, gap 2).* The earlier statement had only r_j ∈ [ε′, K′]. With λ = ½ and K′ = 4K ≥ 8 that allows
y_j ≥ |B|, where logit(y_j/|B|) is undefined, and even y_j = m − 1, where β*_j = +∞ (a vertex adjacent to every other
vertex) and y is not tame. The co-degree condition r̄_j ≥ ε′ excludes this. It is automatic when K′λ ≤ 1 − ε′.

*Proof.*
1. *β̂ is well defined and |β̂_j − b| ≤ C₁ − 2/3 on O.*
   - ρ/λ ∈ [1 − η, 1 + η], so ρ ∈ (0, 5/8]. And 1 − ρ ∈ (1 − λ)[1 − η, 1 + η], using λ ≤ 1 − λ.
   - x_j := y_j/|B| is positive. Also y_j = m − 1 − r̄_jD̄ ≤ (m − 1)(1 − ε′/2), so x_j ≤ (1 − ε′/2)/(1 − δ) < 1.
   - logit(x_j) − logit(ρ) = log(x_j/ρ) + log((1 − ρ)/(1 − x_j)).
   - x_j/ρ = r_j·u with u = (λ/ρ)(m − 1)/|B| ∈ [(1 − 1/m)/(1 + η), (1 + 2δ)/(1 − η)] ⊂ [0.77, 1.5], so |log u| ≤ 0.41.
   - Let a_j := 1 − y_j/(m − 1) = r̄_j(1 − λ) ≥ ε′/2. Then 1 − x_j ≤ a_j + 1/m ≤ (9/8)a_j, and
     1 − x_j ≥ a_j − 2δ ≥ a_j/2. So (1 − ρ)/(1 − x_j) = v/r̄_j with v ∈ [2/3, 5/2], and |log v| ≤ 0.92.
   - |log r_j| ≤ log(K′/ε′), and r̄_j ∈ [ε′, 2] gives |log r̄_j| ≤ log(1/ε′). Sum: |β̂_j − b| ≤ C₁ − 2/3.
   So every β̂_j + β̂_k lies in [2b − 2C₁, 2b + 2C₁], and λ(2b + t) ≤ ρe^{|t|}.
2. *Residual: ‖F(β̂) − y‖_∞ ≤ ζD.*
   - Bulk row j: F_j(β̂) − y_j = [(|B| − 1)ρ − y_j] + Σ_{k∈O}λ(b + β̂_k). The bracket is at most
     |ȳ_B − y_j| + ȳ_B(m − |B|)/(m − 1) ≤ 2ηD + 2δD. The sum is ≤ δm·ρe^{C₁} ≤ 2δe^{C₁}D.
   - Outlier row j: |B|·λ(β̂_j + b) = |B|x_j = y_j exactly, so F_j(β̂) − y_j = Σ_{k∈O∖j}λ(β̂_j + β̂_k) ≤ δm·ρe^{2C₁} ≤ 2δe^{2C₁}D.
3. *Mean value.* Apply MV (II.3) with base point β̂ (target y, Δ := y − F(β̂), T := 1).
   - On I := [2b − 2C₁ − 2, 2b + 2C₁ + 2], w is unimodal, so its minimum is at an endpoint. At the lower end λ ≥ ρe^{−2C₁−2}
     and 1 − λ ≥ 1 − ρ; at the upper end λ ≥ ρ and 1 − λ ≥ (1 − ρ)e^{−2C₁−2}. Hence w̲ ≥ ρ(1 − ρ)e^{−2C₁−2} ≥ λe^{−2C₁−2}/4.
   - w̄ ≤ λ(2b + 2C₁ + 2) ≤ (5/4)λe^{2C₁+2}. So α ≥ e^{−4C₁−4}/5 and Ξ ≤ 1 + 2/α + 3/α² ≤ 6/α² ≤ 150e^{8C₁+8}.
   - ρ_∞ ≤ ζD·Ξ/((m − 2)w̲) ≤ 600·(5/4)ζe^{10C₁+10} = 750ζe^{10C₁+10} < 1, since ζ·2^{10}e^{10C₁+10} < 1.
   So β*(y) exists with ‖β*(y) − β̂‖_∞ < 1, and its spread is ≤ 2C₁ + 2. ∎
(The one-sided version was checked numerically in experiments/tame_check.py in the dense case; this two-sided version
is proved directly and not re-run.)

### II.5 Lemma SWAP

**(i) Exact identity.** For any degree sequence x on K_V, a ≠ b ∈ V, and x′ := x + e_a − e_b:
  N(x)·E_x[x_b − codeg(a, b) − 1{ab}] = N(x′)·E_{x′}[x′_a − codeg(a, b) − 1{ab}],
where E_x is the expectation under the uniform graph with degree sequence x.
*Proof.* Double-count the pairs (G, G′) with G′ = G − bv + av (v ∉ {a, b}, bv ∈ G, av ∉ G). ∎ (Checked exactly:
test_swap_switching_identity.)

**(ii) Asymptotics.** If x and x′ are C-tame on K_{m′} and the hypotheses of II.1 hold, then
  N(x′)/N(x) = e^{β_b − β_a}(1 + θ), with |θ| ≤ c₁/(λ_res m′) and β = β*(x).
*Proof.* Write p_uv := λ(β_u + β_v).
1. By (IM2), P_x(uv) = p_uv(1 + O(1/(Λm′))).
2. Given av ∈ G, the rest is uniform on host K_{m′} − av with degrees x − e_a − e_v. By (IM2′) (β := β*(x), ‖δ‖₁ ≤ 2),
   P_x(bv | av) = p_bv(1 + O(1/(Λm′))). (§105: earlier drafts went through MV on the modified host, which needs QINV for a
   non-complete host. (IM2′) avoids that.)
3. Hence E_x[codeg(a, b)] = Σ_v p_av p_bv + O(λ_res e^{2C}), and with x_b = Σ_{v≠b}p_bv:
   E_x[x_b − codeg − 1{ab}] = Σ_{v≠a,b}p_bv(1 − p_av) + O(1).
4. Symmetrically, with β′ := β*(x′) (‖β′ − β‖_∞ = O(1/(λ_res m′)) by MV (b)):
   E_{x′}[x′_a − codeg − 1{ab}] = Σ_{v≠a,b}p_av(1 − p_bv)(1 + O(1/(λ_res m′))) + O(1).
5. λ(u)/(1 − λ(u)) = e^u gives p_bv(1 − p_av) = e^{β_b−β_a}p_av(1 − p_bv).
6. Both sums are ≥ (m′ − 2)λ_res e^{−2C}/4. Divide. ∎

### II.6 Lemma TILT

Let v be a node whose residual sequence y is C-tame, and whose children are all C-tame and satisfy II.1. Let β := β*(y),
and let q_β(S) := Π_{j∈S}e^{β_j}/e_{y₁}(e^β) be the conditional-Bernoulli law of vertex 1's row (exactly samplable by a DP
over |S|). Then the true conditional law P_unif(row = S | y) = N(child_S)/N(y) satisfies
  max_S LR(S)/min_S LR(S) ≤ exp((c₁ + 2c₂)·y₁/(λ_res(m − 2))) =: e^{K₃}, LR(S) := P_unif(row = S | y)/q_β(S),
where c₁ is SWAP(ii)'s constant and c₂ is the constant in MV (a)'s bound ‖η‖_∞ ≤ c₂/(λ_res m),
and hence LR(S) ≤ e^{K₃} for all S. For C-tame y, y₁ ≤ λ_res(m − 1)e^{2C}, so K₃ = O_C(1), uniformly in λ and m.

*Proof.*
1. For S′ = S − a + b we have child_{S′} = child_S + e_a − e_b and q_β(S′)/q_β(S) = e^{β_b−β_a}.
2. By SWAP(ii) at x = child_S, LR(S′)/LR(S) = e^{(β*_b(x) − β_b) − (β*_a(x) − β_a)}(1 + θ).
3. By MV (a), the exponent is at most 2‖β*(child_S) − β|‖_∞ ≤ 2c₂/(λ_res m), so each swap changes LR by a factor in
   [e^{−(c₁+2c₂)/(λ_res(m−2))}, e^{(c₁+2c₂)/(λ_res(m−2))}].
4. Any two y₁-subsets are joined by ≤ y₁ swaps through y₁-subsets, all of them children.
5. Finally E_{q_β}[LR] = Σ_S P(row = S | y) = 1. ∎
(Checked: experiments/swap_check.py (b), with exact counts.)

*Corollary (domination).* At such a node, P_unif(row ∈ E | y) ≤ e^{K₃}q_β(E) for every event E of row values.

*Explicit constants (im_explicit.md step 6c).* For m ≥ max(m_SW, 100, 4e^{2C}):
- MV: c₂ = 400e^{10C+20};
- SWAP (ii): c₁ = 2(80c′e^{9C} + 8c₂);
- TILT: **K₃ = 2.1(c₁ + c₂)e^{2C}**.
For FULL's parameters, ln K₃ ≈ 4.02·10⁵.

---

## Part III. The switching samplers FB (fallback) and FB′ (hand-off)

*Setting.*
- y is a degree sequence on m vertices with M := Σy, M₂ := Σy_u(y_u − 1), Δ := max y.
- D := M/m, and Δ ≤ K₁D. Pairings are perfect matchings of the M points (configuration model).
- ℓ is the number of loop pairs, j the number of vertex pairs joined by exactly two pairs.
- "Single edge": a non-loop vertex pair joined by exactly one pair.
- Points belong to vertices, w(p) is the vertex of point p, and oriented pairs are counted M times (each pair twice).

### III.1 Switchings and explicit bounds

*d-switching* (stratum j → j − 1; states: no loops, multiplicity ≤ 2).
- *Slots:* f̄_D(j) := 4jM². A slot is a double {u, v}, which of its two pairs is first, which endpoint is u, and two
  ordered oriented pairs (p₅, p₆), (p₇, p₈).
- *Valid* iff u, v, w(p₅), w(p₆), w(p₇), w(p₈) are distinct, both further pairs are single edges, and u w(p₅), u w(p₇),
  v w(p₆), v w(p₈) are non-edges.
- *Move:* {p₁p₂, p₃p₄, p₅p₆, p₇p₈} → {p₁p₅, p₃p₇, p₂p₆, p₄p₈}.
- **Lemma FB-F:** f(P) ≥ 4j(M² − M(12Δ² + 8j)).
- **Lemma FB-B:** b(P′) ≤ M₂², and for P′ with j′ doubles,
  b(P′) ≥ b̲_D(j′) := M₂² − Σ_u[y_u]₂² − 3MΔ⁴ − 4MΔ³ − 24j′ΔM₂.
  Here b counts the tuples (u ≠ v non-adjacent; an ordered pair of points at u with partners at w₁ ≠ w₃; an ordered pair at
  v with partners at w₂ ≠ w₄), with six distinct vertices, uw₁, uw₃, vw₂, vw₄ single, and w₁w₂, w₃w₄ non-edges. These are
  in bijection with the forward slots landing on P′.

*l-switching* (stratum ℓ → ℓ − 1 at fixed j; states: ≤ 1 loop pair per vertex, non-loop multiplicity ≤ 2).
- *Slots:* f̄_L(ℓ) := 2ℓM². A slot is an oriented loop (p₁, p₂) at v and ordered oriented pairs (p₃, p₄), (p₅, p₆).
- *Valid* iff v, w₃, w₄, w₅, w₆ are distinct, both further pairs are single, and vw₃, vw₅, w₄w₆ are non-edges.
- *Move:* {p₁p₂, p₃p₄, p₅p₆} → {p₁p₃, p₂p₅, p₄p₆}.
- **Lemma FB-L:** f(P) ≥ 2ℓ(M² − M(3Δ² + 8Δ + 4ℓ + 8j)). For P′ with ℓ′ loops and j doubles,
  M₂M ≥ b(P′) ≥ b̲_L(ℓ′, j) := (M₂ − ℓ′Δ²)M − 4jM − 8jΔM − 6ΔM₂ − 2ℓ′M₂ − 4jM₂ − 2Δ²M₂.
  (§105: the term 8jΔM was 4jΔM in earlier drafts, which undercounts; see the proof below.)

*Proofs* (crude counting, written out in iteration 112, §105). Throughout, "an oriented pair" is a point together with
its partner, so there are M of them, and the oriented pairs at a fixed vertex x number y_x ≤ Δ. Since multiplicities
are ≤ 2, a non-single non-loop pair is a double.

*FB-F.* Fix one of the 4j labelled doubles (p₁p₂, p₃p₄ joining u and v). Among the M² choices of ((p₅, p₆), (p₇, p₈)), the
invalid ones are covered by:
- a point of a further pair at u or v: ≤ 2·2Δ per pair, so ≤ 8ΔM in total;
- two further pairs sharing a vertex (w₅ or w₆ equal to w₇ or w₈): ≤ 4ΔM. This also covers a further pair repeated, and
  a further pair equal to p₁p₂ or p₃p₄, since those meet u;
- a further pair in a double (4j oriented pairs lie in doubles): ≤ 2·4jM = 8jM;
- a new edge already present: p₅ at a neighbour of u (≤ Δ² choices), and likewise p₆ at a neighbour of v, p₇ at a
  neighbour of u, p₈ at a neighbour of v: ≤ 4Δ²M.
For Δ ≥ 2, 8Δ + 4Δ + 4Δ² ≤ 12Δ², so f(P) ≥ 4j(M² − M(12Δ² + 8j)). ∎

*FB-B.* Inverse tuples are (u ≠ v, (p₁, p₃) ordered distinct at u, (p₂, p₄) ordered distinct at v), with w₁, w₃ the
vertices of the partners of p₁, p₃, and w₂, w₄ those of p₂, p₄. Their total is Σ_{u≠v}[y_u]₂[y_v]₂ = M₂² − Σ_u[y_u]₂². The
bijection with forward slots holds because each condition below is the P′-form of a forward validity condition.
Subtract:
- (d) u, v adjacent: pick the oriented pair u → v (≤ M), then p₁, p₃, p₂, p₄ (≤ Δ⁴): ≤ MΔ⁴. This also covers w₁, w₃ = v
  and w₂, w₄ = u;
- w₁ = w₂: the oriented pair p₁ → w₁ (≤ M), p₃ (≤ Δ), a point at w₁ whose partner is p₂ (≤ Δ, this fixes v), and p₄ (≤ Δ):
  ≤ MΔ³. The same holds for w₁ = w₄, w₃ = w₂ and w₃ = w₄, so ≤ 4MΔ³ in all;
- a created edge not single, i.e. one of p₁p₅, p₃p₇, p₂p₆, p₄p₈ in a double (this covers w₁ = w₃ and w₂ = w₄):
  - for p₁p₅, choose the oriented double pair (≤ 4j′; this fixes u and p₁), then p₃ (≤ Δ), then (v, p₂, p₄) (≤ M₂);
  - the same for each of the four positions: ≤ 16j′ΔM₂ ≤ 24j′ΔM₂;
- (c) w₁w₂ adjacent: p₁ → w₁ (≤ M), a point at w₁ whose partner is at w₂ (≤ Δ), a point at w₂ whose partner is p₂
  (≤ Δ, this fixes v), then p₃ and p₄ (≤ Δ²): ≤ MΔ⁴. The same for w₃w₄, so ≤ 2MΔ⁴.
So b(P′) ≥ M₂² − Σ[y_u]₂² − 3MΔ⁴ − 4MΔ³ − 24j′ΔM₂, and b(P′) ≤ Σ_{u,v}[y_u]₂[y_v]₂ = M₂². ∎

*FB-L, forward.* Fix one of the 2ℓ oriented loops (p₁, p₂) at v. Among the M² choices of ((p₃, p₄), (p₅, p₆)), the invalid
ones are covered by:
- a further pair touching v: ≤ 2Δ per pair, so ≤ 4ΔM;
- the further pairs sharing a vertex: ≤ 4ΔM;
- a further pair that is a loop (2ℓ oriented pairs) or a double (4j): ≤ 2(2ℓ + 4j)M;
- a new edge present (p₃ at a neighbour of v, p₅ at a neighbour of v, p₆ at a neighbour of w₄): ≤ 3Δ²M.
So f(P) ≥ 2ℓ(M² − M(3Δ² + 8Δ + 4ℓ + 8j)). ∎

*FB-L, backward.* Inverse tuples are (v, (p₁, p₂) ordered distinct at v, an oriented pair (p₄, p₆)), with w₃, w₅ the
vertices of the partners of p₁, p₂. Their total is M₂M. Conditions:
- v loop-free;
- v, w₃, w₄, w₅, w₆ distinct;
- vw₃, vw₅ and w₄w₆ single;
- w₃w₄ and w₅w₆ absent.
Subtract:
- v carries a loop: ≤ ℓ′·Δ²·M (at most one loop per vertex, so ≤ ℓ′ such v);
- vw₃ not single, i.e. p₁'s pair in a double: choose the oriented double pair (≤ 4j; this fixes v and p₁), then p₂ (≤ Δ),
  then (p₄, p₆) (≤ M): ≤ 4jΔM. The same for vw₅ (p₂'s pair): ≤ 4jΔM. This covers w₃ = w₅ (then vw₃ is a double).
  Total ≤ 8jΔM. *The earlier draft charged only 4jM + 4jΔM here, counting the case w₃ = w₅ (≤ 4jM) and one of the two
  positions; that undercounts.* The term 4jM is kept in b̲_L; it is redundant but harmless;
- (p₄, p₆) touching {v, w₃, w₅}: ≤ 3·2Δ per (v, p₁, p₂), so ≤ 6ΔM₂;
- (p₄, p₆) a loop: ≤ 2ℓ′M₂;
- (p₄, p₆) a double: ≤ 4jM₂;
- w₃w₄ present (p₄ at a neighbour of w₃) or w₅w₆ present: ≤ 2Δ²M₂.
So b(P′) ≥ (M₂ − ℓ′Δ²)M − 4jM − 8jΔM − 6ΔM₂ − 2ℓ′M₂ − 4jM₂ − 2Δ²M₂ = b̲_L(ℓ′, j). ∎
(Checked by exact counts on random pairings: experiments/fb_bounds_check.py, fbl_bounds_check.py.)

*Per-step losses.* Assume M ≥ κmD and M₂ ≥ κMD for a fixed κ > 0 (§104: this replaces "M₂ ≥ (1 − o(1))MD/K₁ in the
bulk-near-D regime", so that the bounds also cover fallback nodes; every node to which FB or FB′ is applied in Part V
has every vertex with r_j ≥ ε/4 relative to λ(m − 1), and M/m ≤ 4Kλ(m − 1), so κ := ε/(32K) works with D := M/m as here). With b̄ := M₂² for d-switchings and b̄ := M₂M for
l-switchings (the upper bounds above):
- 1 − f/f̄ = O_κ(K₁²D/m + j/M);
- 1 − b̲/b̄ = O_κ(K₁⁴D/m + jΔ/M₂ + ℓ/M).

### III.2 Lemma FB-INIT (initial set, via [LS])

Let A′ be: no vertex with ≥ 2 loop pairs, and no non-loop multiplicity ≥ 3. For FB, A′ is strengthened to "no loops at
all". Under the uniform pairing, with λ₁ := Σ_vC(y_v, 2)/(M − 1), E₂L := Σ_vC(y_v, 4)·3/((M − 1)(M − 3)) and
E₃ := Σ_{u<v}C(y_u, 3)C(y_v, 3)·3!/((M − 1)(M − 3)(M − 5)), and provided every bad canonical event's conflict sum is
≤ ε_m = O(1/m):
- **(FB)** P(no loops, no multiplicity ≥ 3) ≥ exp(−y(ε_m)(λ₁ + E₃) − y(ε_m)²(λ₁ + E₃)/(M − 1));
- **(FB′)** P(A′) ≥ exp(−y(ε_m)(E₂L + E₃) − o(1));
- in both cases, conditionally on the respective event, E[j | ·] ≤ (1 + O(ε_m))μ₂ and (for FB′) E[ℓ | ·] ≤ (1 + O(ε_m))λ₁,
  with μ₂ := Σ_{u<v}C(y_u, 2)C(y_v, 2)·2/((M − 1)(M − 3)).
Here y(ε) is [LS]'s function: 1 ≤ y(ε) ≤ 2 and y(ε) → 1 as ε → 0. No rate is used: FB needs only y ≤ 2 (the bound
e^{−O(D)}), FB′ has E₂L + E₃ → 0, and the conditional bounds use Π_{i~B}(1 − Pr(A_i)y) ≥ 1 − 2Σ_{i~B}Pr(A_i) = 1 − O(ε_m).
*[LS] as used* (§101, read verbatim from arXiv:0905.3983v4):
- Theorem 1 needs 0 < ε < ¼, Pr(A_i) < ε and Σ_{j~i}(Pr(A_j) + 2Pr(A_j)²) < ε for all i. It gives
  - (i) Pr(∧_SĀ | ∧_TĀ) ≥ Π_S(1 − Pr(A_i)y(ε)), and
  - (ii) Pr(∧Ā) ≥ exp(−ΣPr(A_i)y − ΣPr(A_i)²y²).
- Theorem 3 says that the conflict graph of any collection of canonical matching events is a negative dependency
  graph. This includes events compatible with B, such as a double loop containing a given loop. For those,
  Pr(D | B) > Pr(D), which is the direction negative dependency allows.

*Proof.*
1. All bad events are canonical (they ask that the matching contain a given partial matching), so by [LS, Thm 3] their
   conflict graph is a negative dependency graph.
2. The conflict sums: through a fixed point at vertex w, loops contribute ≤ (y_w − 1)/(M − 1); double loops
   O(Δ³/M²); triples O(Δ²·Σ_x y_x³/M³). All are O(1/m) when Δ ≤ K₁D and D ≤ C√m.
3. [LS, Thm 1(ii)] gives the lower bounds.
4. For a canonical event B (a given double, or a given loop for FB′): by negative dependency,
   Pr(∧_{i≁B}Ā_i | B) ≤ Pr(∧_{i≁B}Ā_i). By [LS, Thm 1(i)], Pr(∧Ā_i) ≥ Pr(∧_{i≁B}Ā_i)·Π_{i~B}(1 − Pr(A_i)y(ε)). So
   Pr(B | ∧Ā_i) ≤ Pr(B)(1 + O(ε_m)). Sum over B. ∎

### III.3 The samplers and their success probabilities

- **FB** (fallback; any D ≤ C√m). Fail unless P has no loops, no multiplicity ≥ 3, and j ≤ J := ⌈M₂²/M²⌉ + ⌈log m⌉.
  Then run the d-switching phase with f̄_D and b̲_D, and output.
- **FB′** (hand-off). Fail unless P ∈ A′, ℓ ≤ L₀ := ⌈4λ₁⌉ + ⌈log m⌉ and j ≤ J. Then run the l-switching phase (ℓ → 0 at
  fixed j), then the d-switching phase, and output.
("Fail" in the sense of I.6: one run, no internal restart. Each completion is output with probability exactly c.)

Both have the form of Lemma CPROB (strata (ℓ, j), a DAG), so their per-graph probabilities c are computable.

**Lemma FB-SUCC.**
Assume throughout M ≥ κmD and M₂ ≥ κMD.
- (a) If Δ ≤ K₁D and D ≤ C√m, then P_succ(FB) ≥ ¾·exp(−(1 + o(1))(λ₁ + E₃) − O(K₁⁴D³/m)) ≥ e^{−C_FB·D} for m ≥ m₁,
  with C_FB = C_FB(K₁, κ, C).
- (b) If Δ ≤ K₁D and D³/m → 0, then P_succ(FB′) ≥ ½ − o(1).

*Proof.*
1. *Initial set.* FB-INIT, plus Markov's inequality under the conditional measure: μ₂ ≤ (M₂²/(4M²))(1 + O(1/M)) and
   J ≥ M₂²/M², so P(j > J | ·) ≤ ¼ + o(1). Likewise E[ℓ | ·] ≤ (1 + o(1))λ₁ and L₀ ≥ 4λ₁ give P(ℓ > L₀ | ·) ≤ ¼ + o(1).
2. *Phases.* A run makes ≤ L₀ = O(D) l-steps and ≤ J = O(D² + log m) d-steps. Each step's probability of no rejection is
   ≥ 1 − O(K₁⁴D/m), by III.1. Multiply.
3. *(a)* λ₁ ≤ K₁D/2 and E₃ = O(K₁⁶D³/m) ≤ O(K₁⁶C²D).
4. *(b)* E₂L + E₃ = O(D²/m + D³/m) → 0, and the total phase loss is O(D²/m + D³/m) → 0. ∎

*Uses.*
- At the hand-off level of SAR-FULL, D ≈ 6Bm^{1/8}, so D³/m → 0 and Γ := 3 works for m ≥ m₁ (U = 1/c ≤ 3N).
- As the fallback at levels with D < C_*√m, FB is used through Lemma LEAF-COIN: U = N, and 1/P_succ ≤ e^{C_FB D} enters
  only the envelope B̃ at the parent and the expected number of runs on arrival (§104). Earlier drafts used U = 1/c here,
  an excess e^{O(D)} that the parent's superadditivity cannot absorb (§104, gap 1).

**Lemma FB-SUCC′ (explicit constants; iteration 138, for the constructive form of FULL).**
*Setting.* D := M/m ≥ 1, Δ ≤ K₁D, M₂ ≥ κMD, with 0 < κ ≤ 1 ≤ K₁, and M ≥ 100. Put
- ε^{FB} := 9(1.02K₁ + 4K₁⁴D²/m)/m and ε^{FB′} := 9(0.53K₁³D + 4K₁⁴D²)/m²;
- a₁ := 28K₁² + K₁²/κ + 7K₁⁴/κ² + 48K₁³/κ;
- J^max := K₁²D² + log m + 2 and L₀^max := 2.04K₁D + log m + 2;
- ℓ_d := 12K₁²D/m + 8J^max/(mD) + K₁²/(κm) + 7K₁⁴D/(κ²m) + 24J^maxK₁/(κmD);
- ℓ_L := (3K₁²D² + 8K₁D + 4L₀^max + 8J^max)/(mD) + L₀^maxK₁²/(κm) + (4 + 8K₁D)J^max/(κmD²) + 6K₁/m + (2L₀^max + 4J^max)/(mD)
  + 2K₁²D/m.

Claims:
- **(a)** If D ≤ C_D√m, K₁²D² ≥ log m + 2, ε^{FB} ≤ 1/40 and a₁C_D/√m ≤ ½, then P_succ(FB) ≥ e^{−C_FB·D}, with
  **C_FB := 0.33 + 1.05K₁ + 0.19K₁⁴C_D² + 4K₁²C_D²a₁**.
- **(b)** Let X := K₁⁴D³/m and Φ := 2(L₀^maxℓ_L + J^maxℓ_d). If ε^{FB′} ≤ 1/40, ℓ_d ≤ ½, ℓ_L ≤ ½ and 0.46X + Φ ≤ 0.31,
  then P_succ(FB′) ≥ 1/3.

*Proof.* The ingredients are the same as FB-SUCC's, with every O(·) evaluated.
1. *[LS] hypotheses.*
   - Each bad event uses ≤ 6 points, and conflicting events share a point. Through a fixed point p at w, the bad events
     are bounded as follows (using (M − 1)(M − 3)(M − 5) ≥ 0.91M³ for M ≥ 100):
     - loops: ≤ (Δ − 1)/(M − 1) ≤ 1.02Δ/M;
     - double loops: ≤ (Δ³/2)·1.05/M²;
     - triples: ≤ M(Δ⁴/2)·1.1/M³ ≤ 4Δ⁴/M².
   - With Pr + 2Pr² ≤ 1.5Pr, every conflict sum is ≤ ε^{FB} for FB (loops and triples) and ≤ ε^{FB′} for FB′ (double
     loops and triples). The same holds for the conflict sum of any canonical B (a double or a loop, ≤ 4 points).
   - Every Pr(A_i) is ≤ 1/(M − 1) ≤ ε^{FB}. So [LS] Theorem 1 applies with ε := 1/40 < ¼, and y(ε) ≤ 2.
2. *Initial events.*
   - λ₁ = M₂/(2(M − 1)) ≤ ΔM/(2(M − 1)) ≤ 0.51K₁D.
   - E₃ ≤ ½(Σ_uC(y_u, 3))²·6·1.1/M³ ≤ 0.0917Δ⁴/M ≤ 0.0917X, using Σ_uC(y_u, 3) ≤ Δ²M/6.
   - E₂L ≤ (Δ³M/24)·3·1.05/M² ≤ 0.132K₁³D²/m ≤ 0.132X.
   - [LS] (ii), with ΣPr² ≤ maxPr·ΣPr ≤ ΣPr/99, gives:
     - P(FB's initial event) ≥ exp(−2.05(λ₁ + E₃)) ≥ exp(−(1.05K₁ + 0.19K₁⁴C_D²)D), using X ≤ K₁⁴C_D²D when D² ≤ C_D²m;
     - P(A′) ≥ exp(−2.05·0.224X) ≥ e^{−0.46X}.
3. *Markov.* By FB-INIT step 4 with Π_{i~B}(1 − 2Pr(A_i)) ≥ 1 − 2ε ≥ 0.95, Pr(B | ·) ≤ Pr(B)/0.95. Hence:
   - E[j | ·] ≤ μ₂/0.95 ≤ (M₂²/(4M²))(1 + 5/M)/0.95, and J ≥ M₂²/M², so P(j > J | ·) ≤ 1.05/3.8 ≤ 0.28;
   - for FB′, E[ℓ | ·] ≤ λ₁/0.95 and L₀ ≥ 4λ₁, so P(ℓ > L₀ | ·) ≤ 0.264.
4. *Phases.*
   - The counts satisfy j ≤ J ≤ J^max and ℓ ≤ L₀ ≤ 4λ₁ + log m + 2 ≤ L₀^max.
   - Substituting Δ ≤ K₁D, M = mD and M₂ ≥ κmD² into FB-F, FB-B and FB-L, the per-step rejection probability
     (1 − f/f̄) + (1 − b̲/b̄) is ≤ ℓ_d for a d-step and ≤ ℓ_L for an l-step. (Σ_u[y_u]₂² ≤ Δ²M₂ is used in FB-B.)
   - Since 1 − x ≥ e^{−2x} for x ≤ ½, the phases succeed with probability ≥ exp(−2(#l-steps·ℓ_L + #d-steps·ℓ_d)).
5. *(a)* With J ≤ 2K₁²D² and D ≥ 1, ℓ_d ≤ a₁D/m ≤ a₁C_D/√m ≤ ½. Also 2J·ℓ_d ≤ 4K₁²D³a₁/m ≤ 4K₁²C_D²a₁D. So
   P_succ(FB) ≥ 0.72·exp(−(1.05K₁ + 0.19K₁⁴C_D² + 4K₁²C_D²a₁)D) ≥ e^{−C_FBD}, since ln(1/0.72) ≤ 0.33 ≤ 0.33D.
6. *(b)* P_succ(FB′) ≥ e^{−0.46X}·(1 − 0.28 − 0.264)·e^{−Φ} = 0.456e^{−0.46X−Φ}, which is ≥ 1/3 when 0.46X + Φ ≤ 0.31. ∎

*Use at the hand-off level.* There D < 6Bm^σ and the node is not FALLBACK, so FB′ is applied with K₁ = 4(2K + 1)/ε and
κ = ε/(32K) (as in V.1(5)).
- X ≤ K₁⁴(6B)³m^{3σ−1}.
- Φ = O(K₁⁶κ^{−2}(Bm^σ)³/m + log²m/m^{1−σ}). Every term is a fixed polynomial in m^σ and log m divided by a power m^{c}
  with c ≥ 1 − 3σ = ⅝.
- So "0.46X + Φ ≤ 0.31 and ε^{FB′}, ℓ_d, ℓ_L within bounds" holds for all m ≥ m_HO, the least m for which these explicit
  inequalities hold. Then **Γ = 3** is valid for m ≥ m_HO. This replaces "m ≥ m₁" in FB-SUCC's first use.

---

## Part IV. Rare events of the exposure process

*Setting.*
- G is a uniform d-regular graph on [n], with λ := d/(n − 1) ≤ ½.
- *Fixed suffixes.* R_k := {n − k + 1, …, n} is the set of the k vertices with the largest indices.
- For j ∈ R_k: y_j(k) := e(j, R_k ∖ j), D_k := λ(k − 1), D̄_k := (1 − λ)(k − 1), r_j(k) := y_j(k)/D_k and
  r̄_j(k) := (k − 1 − y_j(k))/D̄_k.
- In the fixed exposure order 1, 2, …, n, R_k is the residual set at stage k. SAR-FULL's order is adaptive; IV.6 relates
  the two.
- By Lemma VISIT and V.3, every U in SAR-FULL satisfies U ≤ ΓK_∞′N. Hence the probability that SAR-FULL visits a set of
  nodes is ≤ ΓK_∞′ times the probability that the uniform graph's path passes through that set. So it suffices to bound
  probabilities for G.
- For thresholds 0 < θ_lo < 1 < θ_hi, j is *(θ_lo, θ_hi)-extreme at k* if r_j(k) < θ_lo, r_j(k) > θ_hi or r̄_j(k) < θ_lo.
- Standing assumptions: m ≥ m₀ (so D_m ≥ D₀ log m for a large D₀, by V.1), and s = s(m) := min(n, ⌈Lm/λ⌉).

### IV.1 Lemma HYP and typicality

The neighbourhood of a fixed vertex is a uniform d-subset of the others: permutations fixing the vertex act
transitively. So for a fixed set T ∌ j, e(j, T) ~ Hypergeometric(n − 1, d, |T|), and |T| − e(j, T) ~
Hypergeometric(n − 1, n − 1 − d, |T|). By [Ho] their tails are bounded by binomial Chernoff bounds:
- (a) P(|y_j(k) − D_k| ≥ tD_k) ≤ 2exp(−t²D_k/3) for t ≤ 1;
- (b) P(r_j(k) ≤ θ) ≤ e^{−D_k h(θ)}, P(r_j(k) ≥ θ′) ≤ e^{−D_k h(θ′)}, and P(r̄_j(k) ≤ θ) ≤ e^{−D̄_k h(θ)} ≤ e^{−D_k h(θ)}, for
  θ < 1 < θ′, with h(x) := x log x − x + 1 (the binomial rates are at least these Poisson rates, and D̄_k ≥ D_k).
So P(j is (θ_lo, θ_hi)-extreme at k) ≤ 3e^{−D_k h(θ_lo, θ_hi)}, with h(θ_lo, θ_hi) := min(h(θ_lo), h(θ_hi)).

*Typ_s* := {every j ∈ R_s has |y_j(s) − D_s| ≤ η₁D_s}. By (a), P(¬Typ_s) ≤ 2s·exp(−η₁²D_s/3).
*Choice of L.* If s < n then D_s ≥ Lm − 1. With L ≥ 3(ln 8 + 3)/η₁² and m ≥ m₀ ≥ 3 log n, this gives
P(¬Typ_s) ≤ 8^{−m}e^{−2m}/n. At s = n, Typ_s holds trivially.

### IV.2 Lemma RD (row-exposure domination), corrected

Fix s ≥ m and J ⊆ R_s with **|J| ≤ η₁D_s**. Condition on a stage-s prefix (the rows of 1, …, n − s) in Typ_s, so that G[R_s] is
uniform given its degrees. Expose the rows of J inside G[R_s] one at a time, in an order fixed in advance.
- (i) *Intermediate nodes are near-regular, deterministically.* Let J′ ⊆ J be the rows already exposed, s′ := s − |J′| and
  D′ := λ(s′ − 1) = D_s − λ|J′|. For u ∈ R_s ∖ J′, the degree is y_u(s) − e(u, J′) and e(u, J′) ≤ |J′| ≤ η₁D_s. So
  |deg(u) − D′| ≤ η₁D_s + |J| + 1 ≤ 3η₁D_s ≤ 4η₁D′, and likewise for every child (one more row). Since co-degree minus D̄′
  equals D′ minus degree, the co-degrees are within 4η₁D′ ≤ 4η₁D̄′ too.
  So TAME-λ applies with O = ∅ (for 4η₁ ≤ η_T). MV from the regular sequence gives β*-spread O(η₁) and p_jk := λ(β*_j + β*_k)
  ∈ λ_res(1 ± c₃η₁). II.1 holds as at a formula node, and TILT's corollary applies to every row exposure.
- (ii) *Domination.* Let q be TILT's conditional-Bernoulli law of the row being exposed, and P_prod the product of
  Bernoulli(p_jk). Since the product law's mean equals the row size, and an integer mean of a Poisson-binomial is a
  mode [Da], Chebyshev gives P_prod(|row| = size) ≥ (3/4)/(4√V + 1), with V ≤ (1 + 4η₁)D_s. Hence for every g ≥ 0 of the
  row and the earlier rows, E[g | past] ≤ C_s·E_prod[g | past], with C_s := 2e^{K₃}(4√D_s + 1).
  Iterating:
  - P(∧_{j∈J}{row_j ∈ E_j}) ≤ Π_j C_s·sup P_prod(E_j | past);
  - E[exp(θΣ_jX_j)] ≤ Π_j C_s·sup E_prod[e^{θX_j} | past], for nonnegative functions X_j of row j and earlier rows.
- *Correction (§104, gap 3).* The earlier statement allowed |J| ≤ δs and claimed every intermediate node is tame because
  it is "near-regular plus ≤ δs outliers of bounded ratio". That is false when |J| exceeds D_s: a vertex u can lose all
  its degree to J. Example: s = n, d = n^{1/4}, m = n/2, |J| = δm/2 ≫ d. Every vertex has about d/2 neighbours in R_m, so
  some J of that size contains all of them, and the union over J in JOINT ranges over such sets. The cap |J| ≤ η₁D_s
  removes the problem. It costs nothing in the uses below, where |J| ≤ min(η₁D_s, D_m/64) is chosen explicitly.

### IV.3 Lemma KFOLD-λ

Fix θ_lo ∈ (0, ½] and θ_hi ≥ 5/4. There are h₁ > 0 and η₁* > 0, depending only on (θ_lo, θ_hi), such that for η₁ ≤ η₁* the
following holds. Let k ≤ min(η₁D_s, D_m/64), J ⊆ R_s with |J| = k, and for each j ∈ J a stage k_j ∈ [m, s] with j ∈ R_{k_j}.
Then
  P(Typ_s and every j ∈ J is (θ_lo, θ_hi)-extreme at k_j) ≤ Π_{j∈J}3C_s·e^{−h₁D_{k_j}} ≤ (3C_s·e^{−h₁D_m})^k.
*Proof.*
1. Apply IV.2. Write y_j(k_j) = A_j + X_j, where A_j ∈ [0, k] counts edges to earlier J-rows and X_j counts row j's new
   elements in R_{k_j}.
2. Under P_prod, X_j is a sum of N_j ∈ [k_j − 1 − k, k_j − 1] independent Bernoulli(p), with p ∈ λ(1 ± c₃η₁). Its mean is
   D_{k_j}(1 ± (c₃η₁ + 1/128)), since k/(k_j − 1) ≤ λ/64.
3. Each extreme event forces a constant-factor deviation of X_j or of N_j − X_j from its mean:
   - r_j < θ_lo forces X_j < θ_loD_{k_j};
   - r_j > θ_hi forces X_j > (θ_hi − 1/64)D_{k_j};
   - r̄_j < θ_lo forces N_j − X_j < (θ_lo + 1/64)D̄_{k_j}.
   Chernoff (as in IV.1(b)) bounds each by e^{−h₁D_{k_j}} ≤ e^{−h₁D_m}, with h₁ := ½·min(h(θ_lo + 1/8), h(7θ_hi/8)) for
   η₁ ≤ η₁*. (The upper threshold is used multiplicatively: X_j > (θ_hi − 1/64)D_{k_j} ≥ (7θ_hi/8)·E_prod X_j, since
   E_prod X_j ≤ 1.01·D_{k_j} and θ_hi − 1/64 ≥ 0.98·θ_hi for θ_hi ≥ 5/4; and h is decreasing on (0, 1) and increasing on (1, ∞). The factor ½ absorbs E_prod X_j ≥ 0.98·D_{k_j}.) Each of the three events contributes at most one such term, hence the factor 3; IV.2 contributes C_s per row. ∎

### IV.4 Lemma JOINT-λ (many outliers)

Let 0 < η ≤ 1 and k₀ := min(⌈δ_Z m/8⌉, ⌊η₁D_s⌋). Then
  P(Typ_s and ≥ δ_Zm/4 vertices j ∈ R_m have |y_j(m) − D_m| > ηD_m) ≤ 2(em/k₀)^{k₀}·C_s^{k₀}·e^{−k₀η²D_m/40}
      ≤ 2e^{−k₀η²D_m/80}, the last step for D_m ≥ D₀log m.
*Proof.*
1. *Reduction.* At least δ_Zm/8 of the deviating vertices deviate with the same sign. Choose J among them with |J| = k₀;
   then Σ_{j∈J}±(y_j − D_m) ≥ k₀ηD_m. There are ≤ 2C(m, k₀) choices of (J, ±).
2. *Exposure.* Fix (J, +). Σ_J y_j(m) = 2e(J) + e(J, R_m ∖ J) = Σ_jX_j, where X_j counts row j's new elements in R_m with
   weight 2 (later J-vertices) or 1 (R_m ∖ J).
3. *Product-law mean.* Σ_j E_prod X_j = Σ_j p_j(m − 1 − #earlier + #later) ∈ k₀D_m(1 ± c₃η₁). The variance proxy is
   V ≤ 4k₀D_m(1 + c₃η₁).
4. *Bernstein* with t := k₀ηD_m/2 (the mean shift k₀D_mc₃η₁ is ≤ t/2 for η₁ ≪ η): exp(−t²/(2(V + 2t/3))) ≤ e^{−k₀η²D_m/40}.
   Multiply by C_s^{k₀} (IV.2) and take the union. ∎

### IV.5 Lemma QUEUE (deterministic)

SAR-FULL's OUT-OF-BAND nodes expose the vertex of largest score σ_j := max(ε/r_j, r_j/K, ε/r̄_j), with ratios at the
*current* (adaptive) residual set. Per step, r_j and r̄_j each change by ≤ c_K/D, with c_K := 2 + 4K (r ≤ 4K, λ ≤ ½).

Suppose that at stage m some vertex j is *near-severe*: r_j < ε/2 + c_K/D_m, or r_j > 2K − c_K/D_m, or
r̄_j < ε/2 + c_K/D_m. Let T′ := ⌊(ε/2)D_m/c_K⌋ − 2. Then at stage m_w := m + T′ the residual set contains ≥ T′ + 1 vertices
that are (3ε/2, 2K/3)-extreme (ratios at that residual set).
*Proof.*
1. Over the last T′ steps before stage m, j's ratios moved by ≤ T′c_K/D_m ≤ ε/2 − 2c_K/D_m. So j was out of the inner band
   throughout those steps, and was never exposed.
2. At each of those steps the exposed vertex had score ≥ σ_j > 1, so it was out of band. That gives T′ distinct exposed
   vertices.
3. Each of them was out of band at its step, so at stage m_w (≤ T′ steps earlier) it had r < 3ε/2, r > K − ε/2 ≥ 2K/3, or
   r̄ < 3ε/2. The vertex j qualifies too. ∎
(K ≥ 2 and ε ≤ ⅛ are assumed; T′ ≥ εD_m/(4c_K) once D_m ≥ 12c_K/ε. The window fits below the root, m + T′ ≤ n: at the
root every ratio is 1, and reaching ratio < ε/2 + c_K/D_m, > 2K − c_K/D_m or co-ratio < ε/2 + c_K/D_m takes more than T′
steps.)

### IV.6 Adaptive order, and the bounds used in Part V

*Structure.* Let R be SAR-FULL's residual set at stage m, and a its smallest index. TAME nodes expose the lowest-indexed
residual vertex, so every vertex of index < a is exposed. Hence R = R′ ∖ X, where R′ := {a, …, n} is a fixed suffix
R_{m+|X|} and X := R′ ∖ R. Every x ∈ X was exposed *out of order*, at a stage m_x > m when it was out of band.

*Cap.* x*(m) := ⌊η₁D_m⌋, with η₁ ≤ min(η_Z/8, ε/(16(1 + 2K)), 1/64). While |X| ≤ x*(m):
- every vertex's degree at R and at R′ differ by ≤ |X|, and D_m and D_{m+|X|} by ≤ λ|X|;
- so all ratios and co-ratios shift by ≤ ε/16, and every |y_j − D| shifts by ≤ 2η₁D_m ≤ η_ZD_m/4.
Every event below at R therefore implies a *relaxed* event at a fixed suffix R_k with k ∈ [m, m + x*(m)].

**Lemma ORDER.** Let 𝒢_m be the event that |X_{m′}| ≤ x*(m′) at every stage m′ ≥ m of the path. Then
  P(¬𝒢_m) ≤ 8^{−m}e^{−m} + n·e^{−c₁D_m²}, with c₁ := η₁h₁/4 and h₁ := h₁(17ε/16, K − 1/16) from KFOLD-λ.
*Proof.*
1. *First failure.* On ¬𝒢_m, let m̂ ≥ m be the first stage along the path (the largest index) with |X_{m̂}| > x*(m̂). Above
   m̂ the cap holds.
2. *The failing set.* |X| grows by ≤ 1 per step and x* changes by ≤ 1 per step, so |X_{m̂}| ≤ x*(m̂) + 2. Hence
   X_{m̂} ⊆ R_{m̂+k+2}, with k := x*(m̂).
3. *Relaxed events.* Each x ∈ X_{m̂} was out of band at its exposure stage m_x > m̂, where the cap held. So x is
   (17ε/16, K − 1/16)-extreme at the fixed suffix R_{k_x}, for some k_x ∈ [m_x, m_x + x*(m_x)].
4. *Union bound.* Union over m̂, over k-subsets J ⊆ R_{m̂+k+2} (at most (2em̂/k)^k of them), and over the stages k_x.
   Split by whether some k_x exceeds s := s(m̂):
   - *Some k_x > s* (only if s < n). A single vertex of R_{m̂+k+2} is extreme at a suffix of size > s. By IV.1(b), this has
     probability ≤ 2m̂·Σ_{k′>s}3e^{−h₂D_{k′}} ≤ e^{−h₂Lm̂/4}, using D_s ≥ Lm̂ − 1 and 1/λ ≤ m̂. Here h₂ := h(17ε/16, K − 1/16).
   - *All k_x ≤ s.* By KFOLD-λ (k ≤ η₁D_{m̂} ≤ min(η₁D_s, D_{m̂}/64)), summed over each vertex's stage:
     P ≤ P(¬Typ_s) + (2em̂/k)^k(3C_s·Σ_{k′≥m̂}e^{−h₁D_{k′}})^k ≤ P(¬Typ_s) + exp(−k(h₁D_{m̂} − log(12em̂C_s/(kh₁λ)))),
     which is ≤ P(¬Typ_s) + e^{−kh₁D_{m̂}/2} ≤ P(¬Typ_s) + e^{−c₁D_{m̂}²} for D_{m̂} ≥ D₀ log m̂.
5. *Sum over m̂ ≥ m* (at most n terms; the Typ and h₂ terms are geometric). Take L ≥ 4(ln 8 + 3)/h₂. ∎

**Corollary (stage-m bounds).** For m ≥ m₀:
- (Q) P(the path has a near-severe node at stage m) ≤ P(¬𝒢_m) + (x* + 1)(T′ + 1)·[8^{−m}e^{−2m}/n + e^{−c₀D_m²}],
  with c₀ := h₁′·min(ε/(4c_K), η₁/2)/2 and h₁′ := h₁(3ε/2 + ε/16, 2K/3 − ε/16). (k′ ≥ min(εD_m/(4c_K), η₁D_m/2).)
  *Proof.* QUEUE at m_w ∈ [m, m + T′], with 𝒢_m, gives ≥ T′ + 1 relaxed-extreme vertices at some R_k, k ∈ [m_w, m_w + x*].
  Apply KFOLD-λ to any k′ := min(T′ + 1, ⌊η₁D_s⌋) of them (all at the same stage k), and union over the C(k, k′) sets as
  in the proof of ORDER.
- (Z) P(the path has a *near-Z2* node at stage m) ≤ P(¬𝒢_m) + (x* + 1)·[8^{−m}e^{−2m}/n + 2e^{−k₀η_Z²D_m/320}]. Here a node is
  near-Z2 if ≥ δ_Z(m − 1) of its vertices have |y_j − D| > η_ZD − 2.
  *Proof.* Under 𝒢_m this implies ≥ δ_Zm/4 vertices with |y_j(k) − D_k| > η_ZD_k/2 at a fixed suffix R_k,
  k ∈ [m, m + x*]. Apply JOINT-λ with η := η_Z/2.
- *Where this is used.* By V.3 the visit probability of SAR-FULL is ≤ ΓK′_∞ times these.

---

## Part V. Algorithm SAR-FULL and the theorem (rewritten in §104)

**Theorem FULL (constructive form, iteration 138).** There is an explicitly specified algorithm SAR-FULL that, for all n and
1 ≤ d ≤ n − 1 with nd even, outputs an exactly uniform d-regular graph on [n] in expected time poly(n). All its numerical
parameters (c_p, m₁, K₃, B*, Γ, C_FB and the running-time cutoffs) are explicit expressions (V.1 and V.5′). They are
astronomically large, e.g. m₁ ≤ exp(2.32·10⁹) and K₃ ≈ e^{4.02·10⁵}, but finite and computable.

*(Superseded statement, kept for the record.)* **Theorem FULL (existence form).** There is an algorithm that, for all n and 1 ≤ d ≤ n − 1 with nd even, outputs an exactly
uniform d-regular graph on [n] in expected time poly(n). Its finitely many constants exist by [IM] (whose O(·) constants
are not explicit) and by FB-SUCC, but are not computed.

*Reductions.*
- d > (n − 1)/2: by complementation.
- d ≤ n^{1/4}: run FB′ (III.3) on (d, …, d) until it succeeds.
  - By CPROB each run outputs each d-regular graph with probability exactly c, so the output is exactly uniform.
  - By FB′-SUCC(b), with Δ = M/n = d, M₂ = M(d − 1) ≥ Md/2 for d ≥ 2, and d³/n ≤ n^{−1/4} → 0, each run succeeds with
    probability ≥ ½ − o(1). For d = 1 every pairing is simple.
  - So the expected time is poly(n) for n ≥ n₁; the finitely many n < n₁ are handled by enumeration.
  - This is a McKay–Wormald-type sampler, cf. McKay–Wormald 1990 (d = O(n^{1/3})). PC-b (pc_b_theorem.md) also covers
    this range, but is no longer needed (§106).
- Below: n^{1/4} ≤ d ≤ (n − 1)/2, with λ := d/(n − 1) ≤ ½, σ := 1/8 and p := 3.

### V.1 Constants (chosen in this order)

1. *Bands.* 0 < ε ≤ ⅛ and K ≥ 2; c_K := 2 + 4K. For a vertex of a node, with r and r̄ as in II.4:
   - *inner band:* ε ≤ r ≤ K and r̄ ≥ ε;
   - *severe:* r < ε/2, r > 2K or r̄ < ε/2;
   - *formula band:* ε/4 ≤ r ≤ 4K and r̄ ≥ ε/4.
2. *Tameness.* (η_T, δ_T) satisfying II.4's conditions with (ε′, K′) := (ε/4, 4K), and C := 2C₁ + 2. Set η_Z := η_T/2 and
   δ_Z := δ_T/2 (the Z2 thresholds). II.4's conditions force δ_T ≤ e^{−2C₁} ≪ 1/(40K), which V.3(i) uses.
3. *Literature constants (explicit).*
   - From II.1 with (σ, B, C, p): c_p = 17, and m₁ ≥ max(n_EIM(p, σ, σ/16, B/4, C), n_EEP, m_SW).
   - From TILT: K₃ = 2.1(c₁ + c₂)e^{2C} and B* := 2e^{K₃}.
   - From FB-SUCC′(b): Γ := 3 for m ≥ m_HO.
   - From FB-SUCC′(a): C_FB = 0.33 + 1.05K₁ + 0.19K₁⁴C_D² + 4K₁²C_D²a₁.
4. *Rare-event constants.* η₁ ≤ min(η_T/4, η_Z/8, ε/(16(1 + 2K)), 1/64, η₁*) (η₁* from KFOLD-λ for the thresholds used in
   IV.6); then h₁, h₁′, h₂, c₀, c₁, and c₂ := min(c₀, c₁)/2.
5. *Fallback split.* C_* with C_*² ≥ max((ln 8 + 3)/c₂, 320(ln 8 + 3)/(η₁η_Z²)). Then C_FB from FB-SUCC(a), applied with
   K₁ := 4(2K + 1)/ε, κ := ε/(32K) and C := 4KC_*. Part III's D is the average degree M/m, which lies in
   [εD/4, 4KD] for D := λ(m − 1) at the nodes where FB is used. So P_succ(FB) ≥ e^{−C_FB·M/m} ≥ e^{−4KC_FB·D}. Write
   C′_FB := 4KC_FB.
6. *Exposure stage.* L ≥ max(3(ln 8 + 3)/η₁², 4(ln 8 + 3)/h₂).
7. *Cutoffs.* m₁ is enlarged so that every "for m ≥ m₁" and "D ≥ D₀" statement used holds. For instance, D ≥ 6Bm^σ
   should imply D ≥ max(D₀ log m, 12c_K/ε, 8/η_Z, 320C′_FB/(η₁η_Z²), 2560(ln 8 + 3)/(δ_Zη_Z²)), and
   m₁ ≥ 2560C′_FB/(δ_Zη_Z²).
   Then m₀ := max(m₁, ⌈3 log n⌉).
8. K_m := Π_{k=m₁+1}^{m}(1 + k^{−2})(1 + c_pk^{−p})/(1 − c_p(k − 1)^{−p}) (and K_m := 1 for m ≤ m₁); K_∞ < ∞.

### V.2 Node types and U

Classify a node with residual degrees y on m residual vertices, writing D := λ(m − 1). The first rule that applies wins:
1. **BASE** if m ≤ m₀: U := N(y) (Lemma BASE). Finish by exact sampling from the same counts.
2. **FALLBACK** if some vertex is severe, or (Z2) ≥ δ_Zm vertices have |y_j − D| > η_ZD:
   - *BASE-fallback* if D ≥ C_*√m: U := N(y), computed by BASE when needed; finish by exact sampling.
   - *FB-fallback* if D < C_*√m: U := N(y), never computed. Finish by repeating FB until it succeeds (LEAF-COIN (a)).
3. **HAND-OFF** at the first level with D < 6Bm^σ: U := 1/c_y (CPROB for FB′); run FB′ once (Lemma HANDOFF).
4. **OUT-OF-BAND** if some vertex is outside the inner band: expose the vertex of largest score
   σ_j := max(ε/r_j, r_j/K, ε/r̄_j), with ties broken by index. U := Γ·F_p(y)·K_m.
5. **TAME** otherwise: expose the lowest-indexed residual vertex. U := Γ·F_p(y)·K_m.

*Steps at formula nodes (types 4, 5).* SAR-BF (I.5) with the following choices.
- Proposal: q := 0.95·q_β̃ + 0.05·(uniform over the children), where β̃ is a rational approximation of β*(y) within m^{−4}.
- Slack δ := m^{−2}/2.
- Envelope: B̃ := B*·e^{C′_FB D} if the node *may have an FB-fallback child*, and B̃ := B* otherwise. "May have an FB-fallback
  child" is a computable superset condition:
  - (λ(m − 2) < C_*√(m − 1)), and
  - either some vertex other than the exposed one is near-severe (IV.5), or the node is near-Z2 (IV.6 (Z)).

*Base coins for child S*, by the child's type:
- formula or HAND-OFF child: compute w(S) (F_p, or c via CPROB) and compare lazily;
- BASE-fallback child: compute N(child) by BASE;
- FB-fallback child: LEAF-COIN (b), i.e. one FB run AND a coin of probability 1/(c_S·q(S)·U(v)·B̃).
The acceptance stage of I.5 (after the factory returns heads) needs, for the proposed S, a coin of probability
w(S)/B̃. This is the same coin as the base coin's second half: for FB-fallback children it is again one fresh FB run AND
the coin above, so N(child) is never computed. (Made explicit in §112.)
No node is implicit.

### V.3 Exactness

By Lemmas SAR, HANDOFF and LEAF-COIN, it suffices to show (i) formula validity, (ii) superadditivity at formula nodes and
(iii) the validity of the step constructions.

**(i) Formula validity.** Let v be a formula node (types 4, 5), so v is not FALLBACK and D ≥ 6Bm^σ.
- Its vertices are not severe, and fewer than δ_Zm of them deviate by more than η_ZD.
- In a child, ratios and co-ratios move by ≤ c_K/D ≤ ε/4, so every child vertex is in the formula band.
- A child vertex deviating by more than η_T(D − λ) = 2η_Z(D − λ) deviated in v by more than η_ZD (D large). So the child
  has < δ_Zm ≤ δ_T(m − 1) such vertices.
- So TAME-λ applies to v and to *all* its children, including FALLBACK and HAND-OFF ones: they are C-tame.
- λ_res ∈ [λ/2, 0.6], so Λ ≥ λ/5 ≥ Bm^{σ−1}·(m/(m − 1)) for v and its children. II.1 applies to them, and so does TILT at v.

**(ii) Superadditivity at a formula node v at level m.** Every child c (at level m − 1) satisfies
U(c) ≤ ΓK_{m−1}(1 − c_p(m − 1)^{−p})^{−1}N(c):
- formula child: U = ΓF_p(c)K_{m−1} and F_p(c) = N(c)/(1 + θ) ≤ N(c)/(1 − c_p(m − 1)^{−p}) (IM1);
- HAND-OFF child: U = 1/c = N/P_succ ≤ 3N = ΓN (FB-SUCC(b));
- FALLBACK and BASE children: U = N.
Summing, with Σ_cN(c) = N(y) ≤ (1 + c_pm^{−p})F_p(y):
  Σ_cU(c) ≤ ΓK_{m−1}(1 + c_pm^{−p})(1 − c_p(m − 1)^{−p})^{−1}F_p(y) = ΓK_mF_p(y)/(1 + m^{−2}) = U(v)/(1 + m^{−2}),
by the definition of K_m. So ρ ≤ 1 − m^{−2}/2.

**(iii) Step constructions.**
- *Weights.* For every child, w(S) = U(c_S)/(q(S)U(v)) ≤ (1 + o(1))·N(c_S)/(0.95·q_β(S)·N(y)) ≤ (1 + o(1))e^{K₃}/0.95 ≤ B*.
  This uses (ii)'s bound on U(c_S), N(y) ≤ (1 + c_pm^{−p})F_p(y), TILT at v (valid by (i)), and q_β̃/q_β ∈ 1 ± 2m^{−3}.
  - Γ cancels between U(c_S) and U(v).
  - For HAND-OFF children the factor 3 = Γ is the one in U(v).
  - For FALLBACK children the bound is smaller by a factor Γ.
- *FB-fallback children.* Let D′ := λ(m − 2) and D″ := M/(m − 1), the child's average degree.
  - The child has Δ ≤ (2K + 1)D′ (ratios ≤ 2K + c_K/D) and every vertex has r ≥ ε/4. So D″ ∈ [εD′/4, 4KD′],
    Δ ≤ K₁D″ and M₂ ≥ M(εD′/4 − 1) ≥ κMD″.
  - Also D″ ≤ 4KD′ < 4KC_*√(m − 1).
  - So FB-SUCC(a) (with V.1(5)'s constants) gives P_succ ≥ e^{−C′_FB D′}, and w(S)/P_succ ≤ B*e^{C′_FB D} = B̃, as LEAF-COIN (c)
    requires.
  - The node "may have an FB-fallback child" by construction.
  - The same accounting (K₁, κ, D″ ≤ 4KD′ ≈ 24KBm^{1/8}) gives FB′-SUCC(b) at the HAND-OFF node.
- *Exact evaluation.* Lazy comparisons of computable reals and Huber's factory are exact (I.5). The LEAF-COIN coins are
  exact (I.7).
**Hence SAR-FULL is exactly uniform.** ∎

*Correction (§104, gap 1).* The earlier V.2/V.3 made FB-fallback nodes HAND-OFF nodes with U = 1/c (an excess
1/P_succ = e^{O(D)}). It absorbed the excess through implicit ancestors, claiming ξ_c ≤ e^{−c₀D²/4} for every implicit child
c of an explicit node. That claim is false.
- ξ_c is a conditional quantity: ≈ e^{O(D)}·P(an FB-fallback descendant | c).
- An implicit c has, by definition, a possible FALLBACK child. Example: c has a non-exposed vertex at ratio ε/2 + 1/(2D),
  which becomes severe if adjacent to the exposed vertex, with probability ≈ λε. Then ξ_c ≳ λε·e^{C_FB D} ≫ 1.
- QUEUE bounds only the *unconditional* probability of reaching c.
LEAF-COIN removes the excess entirely.

### V.4 Acceptance

U(root) = ΓK_nF_p(d, …, d), so P(accept) = N(root)/U(root) ≥ 1/(ΓK_∞(1 + c_pn^{−p})) = Θ(1).

### V.5 Expected running time

Per attempt, sum over the ≤ n stages m. By V.3, every U ≤ ΓK′_∞N, so the probability that SAR-FULL visits a set of nodes at
stage m is ≤ ΓK′_∞ times the probability that the uniform graph's path does (IV.6).
1. *Formula nodes without possible fallback children.* poly(m) each:
   - Newton's method for β̃;
   - F_p (cumulants up to r₀⁺ = 2⌈(1 + p)/σ⌉ = 64, as finite Wick sums: O(m^{2r₀⁺}) operations);
   - SAR-BF with O(B*m²) base coins, each a DP draw from q plus one evaluation of w (or a CPROB recursion, for HAND-OFF
     children).
2. *Formula nodes with possible fallback children, and the fallback nodes themselves.* These are near-severe or near-Z2
   nodes (or children of such).
   - *BASE regime* (D ≥ C_*√m). Cost ≤ 8^m·poly(m) (BASE counts, and exact sampling on arrival).
     Probability ≤ 2P(¬𝒢_m) + (Q) + (Z):
     - P(¬𝒢_m) ≤ 8^{−m}e^{−m} + ne^{−c₁C_*²m};
     - in (Q), e^{−c₀D²} ≤ e^{−c₀C_*²m};
     - in (Z), either k₀ = ⌈δ_Zm/8⌉ and the term is e^{−δ_Zη_Z²mD/2560} ≤ e^{−(ln 8 + 3)m} by V.1(7), or k₀ = ⌊η₁D_s⌋ ≥ η₁D
       and the term is ≤ e^{−η₁η_Z²D²/320} ≤ e^{−(ln 8 + 3)m} by the choice of C_*.
     With c₂C_*² ≥ ln 8 + 3 and m ≥ 3 log n, the product is ≤ poly(m)·e^{−m}.
   - *FB regime* (D < C_*√m). Cost ≤ poly(m)·e^{C′_FB D}: the envelope B̃ at the parent, and 1/P_succ runs of FB on arrival.
     Probability ≤ 2·8^{−m}e^{−m} + 2ne^{−c₂D²} + poly(m)·[e^{−δ_Zη_Z²mD/2560} + e^{−η₁η_Z²D_sD/320}].
     Since D_s ≥ D ≥ 320C′_FB/(η₁η_Z²) by V.1(7), and m ≥ 2560C′_FB/(δ_Zη_Z²), the product is
     ≤ poly(n)·(1 + e^{C′_FB²/(4c₂)}) = poly(n).
3. *HAND-OFF.* At most once per attempt: poly(m)·Γ.
4. *BASE at m ≤ m₀.* At most once per attempt: 8^{m₀}·poly = n^{O(1)}.
Total: poly(n) per attempt, and O(1) attempts in expectation (V.4). ∎

(Earlier drafts claimed "contribution o(1/n)" per stage. That is not needed and not true at the lowest levels, where
e^{−c₀D²} can exceed 1/n. What is needed, and proved above, is a poly(n) bound per stage.)

### V.5′ Constructiveness: which constants exactness depends on (§108)

*Exactness-critical inequalities.* Lemma SAR, I.5 and I.7 need, at every formula node v:
- (E1) Σ_cU(c) ≤ U(v)/(1 + m^{−2}), from IM1 with error c_pm^{−p} for m ≥ m₁;
- (E2) w(S) ≤ B̃ for **every** child S, from TILT, i.e. from [IM] Thm 1.4's O(1/(Λm)) constant through K₃;
- (E3) U(hand-off child) ≤ ΓN, from FB′-SUCC(b);
- (E4) B̃ ≥ w(S)/P_succ at FB-fallback children, from FB-SUCC(a).
Every other constant (ε, K, η_T, δ_T, η₁, h's, c₀, c₁, c₂, C_*, L) affects only the running time.

*Monotonicity.* Let Θ := (c_p, m₁, K₃, Γ, C_FB) be set to common values. Raising any of them only weakens (E1)–(E4):
- larger c_p raises K_m/K_{m−1};
- larger m₁ turns more nodes into BASE nodes, whose U = N;
- larger K₃, Γ and C_FB enlarge B* and B̃, or the allowed excess at hand-off children.
So there is a threshold Θ₀ such that SAR-FULL(Θ) is exactly uniform for **every** Θ ≥ Θ₀, in expected time
poly_Θ(n) = f(Θ)·n^{O(1)}.

*Why exactness cannot be certified at run time.*
- ρ_v = ΣU(c)/U(v) is a sum over exponentially many children.
- A violation of (E2) at an unproposed S silently biases the base coin.
- When (E1) fails, Huber's factory is run outside its domain [0, (1 − ε)/C], and its output law is then not Bern(ρ).

*Status (iteration 138): all four exactness inequalities have explicit constants.*
- (E1) and (E2): [IM] Theorems 1.2 and 1.4 with explicit constants for FULL's hosts (notes/im_explicit.md, steps 1–6e).
  This gives c_p = 17 (with F_p built from (ℓ₀⁺, r₀⁺)), c′ = 8c_Δ + 36, and through step 6c c₁, c₂ and K₃.
- (E3) and (E4): Lemma FB-SUCC′ (III.3) gives C_FB in closed form, and Γ = 3 for m ≥ m_HO.
- So Θ₀ is explicit. Taking Θ := Θ₀ gives one fully specified algorithm, exact for every n.

*Exactness chain with the explicit constants substituted (second check pass, iteration 141).*
- *(E1).* IM1 at v and at each formula child, with c_p = 17 and p = 3. K_m is well defined since 17(m₁)^{−3} < 1.
  - BASE and FALLBACK children have U = N.
  - HAND-OFF children have U ≤ 3N, by FB-SUCC′(b) at level m − 1 ≥ m_HO. Its hypotheses hold there: Δ ≤ 2KD ≤ K₁D and
    M₂ ≥ M((ε/2)D − 1) ≥ κMD.
  - EIM at B/4 covers every instance with Λ ≥ Bm^{σ−1}.
- *(E2).* w(S) = U(c_S)/(q(S)U(v)).
  - The ratio K_{m−1}/K_m = (1 + m^{−2})^{−1}(1 − c_p(m − 1)^{−p})/(1 + c_pm^{−p}) cancels the IM1 error factors exactly.
  - So w(S) ≤ (1 + m^{−2})^{−1}N(c_S)/(0.95q_β̃(S)N(y)) ≤ e^{K₃}(1 + 2m^{−3})/0.95 ≤ 2e^{K₃} = B*. This uses TILT with SWAP at
    level m − 1 ≥ m_SW.
- *(E3).* As in (E1), via FB-SUCC′(b).
- *(E4).* w(S)/P_succ ≤ B*·e^{C_FB D″} ≤ B*e^{C′_FB D} = B̃, by FB-SUCC′(a) with D″ ≤ 4KD′ < C_D√(m − 1). Its conditions
  (a₁C_D/√m ≤ ½, ε^{FB} ≤ 1/40, K₁²D″² ≥ log m + 2) hold for ln m ≥ 505. That is now in the script.
All four close with the explicit constants. The "(1 + o(1))" of V.3 (iii) is not even needed, because the K_m ratio
absorbs it.

*Running-time cutoffs (V.1 (4) and (7)).* These are explicit inequalities in (ε, K, B, C, L, C_*, η's, δ's) and the
literature constants above. The ingredients not written out earlier are:
- *c₃ (IV.2 (i)).* MV with T = 1 from the regular base point (spread 0, so w̲ ≥ λ_res e^{−4}/4 and Ξ ≤ 96e^{16}), with
  ‖Δ‖_∞ ≤ 4η₁D′. This gives ‖η‖_∞ ≤ 1600e^{20}η₁, so p_jk ∈ λ_res(1 ± c₃η₁) with **c₃ := 6400e^{20}**, valid for c₃η₁ ≤ 1.
- *η₁* (KFOLD-λ, JOINT-λ).* **η₁* := min(1/(128c₃), η_Z/(8c₃))**. This makes the mean shift ≤ (1/128 + 1/128)D in
  KFOLD-λ, and ≤ t/2 in JOINT-λ's Bernstein step (with η ≥ η_Z/2).
- *D₀ (JOINT-λ's last step).* It holds iff
  η²D_m/80 ≥ ln 2 + K₃ + ln(4√(Lm) + 1) + 1 + ln max(8/δ_Z, 2m/(η₁D_m)),
  using ln C_s ≤ ln 2 + K₃ + ln(4√D_s + 1) and D_s ≤ Lm. At formula levels D_m ≥ 6Bm^σ, so this holds for all m beyond an
  explicit threshold. (Because K₃ is huge, that threshold is about (80K₃/(6Bη²))^{1/σ}.)
- *The "(1 + o(1))" in V.3 (iii).* It is (1 + 17m^{−3})(1 − 17(m − 1)^{−3})^{−1}(1 + 2m^{−3})(1 − 2m^{−3})^{−1} ≤ 1.9 for
  m ≥ 10, so w(S) ≤ 1.9e^{K₃}/0.95 = B*.
- *"D large" in V.3 (i)* means D ≥ 2/η_Z, which is already listed in V.1 (7).
- BASE costs 8^{m₀}·poly with m₀ = max(m₁, ⌈3 log n⌉). That is n^{O(1)} times the constant 8^{m₁}.

*Evaluated (iteration 139, experiments/im_thresholds.py → `full_cutoffs`).* The script evaluates every cutoff of V.1 (7),
IV.6 (ORDER, (Q)), JOINT-λ and FB-SUCC′(b) at the hand-off, with the V.1 constants chosen as follows (ε = ⅛, K = 2):
- η_T := 2^{−14}e^{−10C₁−10} and δ_T := 2^{−14}e^{−12C₁−10}. Then II.4's ζ ≤ 7·2^{−14}e^{−10C₁−10} < 2^{−10}e^{−10C₁−10}.
- η₁ := min(η_T/4, η_Z/8, ε/(16(1 + 2K)), 1/64, η₁*).
- h₁, h₂ and h₁′ are as in IV.3 and IV.6.
- c₀, c₁, C_*, C_FB and L are as in V.1 (4)–(6).

Results, as logarithms:
- ln η₁ ≈ −161 and ln C_* ≈ 215;
- ln C_FB ≈ 480 and ln L ≈ 325;
- the largest cutoff is JOINT-λ's D₀ condition, ln m ≥ 3.22·10⁶, because it is linear in K₃ = e^{4.02·10⁵};
- the hand-off condition gives Γ = 3 for ln m ≥ 83.4.

All of these are below the [IM] thresholds. So **ln m₁ ≤ 2.32·10⁹** covers every condition of FULL, both exactness and
running time.

### V.6 What this proof depends on

- [IM] Theorems 1.2 and 1.4, including the uniformity of their constants;
- [H]'s linear Bernoulli factory;
- [LS] Lemma 1 and Theorems 1 and 3;
- [Ho], [Da].
Everything else is proved in Parts I–V, including the range d ≤ n^{1/4}, which FB′ covers on its own (§106). This has not been independently verified. The author's own review passes have
repeatedly found errors (exact_sampling.md §57–§60, §97–§104). **Not claimed until checked line by line again.**
