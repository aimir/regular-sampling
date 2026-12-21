# Theorem FULL: consolidated proof (written in parts)

This document rewrites the route-4′ argument for every d (full_theorem.md) as one self-contained proof. Every lemma
appears once, in its corrected final form, with its proof. Section numbers §N refer to `exact_sampling.md`, where
the history, failed attempts and numerical checks are recorded.

**Status: Parts I–II are written (iterations 106–107); Parts III–V are to follow.** Not independently verified; not claimed.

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

### I.5 Lemma SAR-BF (a step from an explicit node)

Let u be an explicit node (U(u) computable) with ρ := Σ_cU(c)/U(u) ≤ 1 − δ. Let q be an exactly samplable proposal on
u's children with q(S) > 0 whenever U(child_S) > 0. Let w(S) := U(child_S)/(q(S)U(u)) ≤ B̃ for all S, with w computable
to arbitrary precision.
- A *base coin*: draw S ~ q and V ~ Unif(0, 1), and report heads iff V < w(S)/B̃. Its probability is ρ/B̃. Decide
  V < w(S)/B̃ by refining both reals lazily; the expected number of refinements is O(1).
- Feed base coins to Huber's linear Bernoulli factory [H] for f(p) = B̃p on p ≤ (1 − δ)/B̃. It returns heads with
  probability exactly ρ, using O(B̃/δ) base coins in expectation.
- On tails, reject. On heads, draw the child by rejection: propose S ~ q and accept with probability w(S)/B̃. The
  child is then ∝ U(child_S), using O(B̃/ρ) proposals in expectation.
- So the step moves to child S with probability ρ·U(child_S)/ΣU = U(child_S)/U(u), as Lemma SAR requires. ∎

### I.6 Lemma CPROB (computable per-graph probability of f/b-rejection samplers)

Consider an algorithm of this form:
- draw a uniform pairing P₀ of the M points (configuration model), and restart unless P₀ ∈ A, a union of strata;
- while P is not simple, perform one switching: from P in stratum t, pick uniformly one of f̄(t) slots, of which
  f(P) ≤ f̄(t) are valid (an invalid slot means restart). The switching lands in stratum t′. Accept with probability
  b̲(t′)/b_t(P′), where b_t(P′) ≥ b̲(t′) is the number of valid slots from stratum t leading to P′;
- output the simple pairing's graph.

Suppose the strata form a DAG that is decreased by every switching. Then each pairing P′ of stratum t′ is visited with
probability σ(t′), where
  σ(t′) = [t′ ⊆ A]/(M − 1)!! + Σ_{t→t′}σ(t)·b̲(t′)/f̄(t),
and each simple graph is output in one run with probability exactly c = σ(simple)·Π_iy_i!.
*Proof.* By induction along the DAG:
Visit(P′) = [P′ ∈ A]/(M − 1)!! + Σ_{(P, slot)→P′}σ(t)·(1/f̄(t))·b̲(t′)/b_t(P′), and the number of (P, slot) from stratum t
landing on P′ is b_t(P′). A simple graph has Π y_i! pairings. ∎

### I.7 Lemma BASE

N(y) for y on m vertices is computable exactly in time 8^m·poly(m), by recursion over degree *multisets*. Expose a
vertex of the largest degree; its neighbourhood is determined up to symmetry by the numbers k_c chosen from each
degree class, with weight Π_cC(n_c, k_c). There are ≤ 4^m multisets and ≤ 2^m choices of (k_c). Uniform sampling
follows from the same counts. ∎

### I.8 Checks (harness)

The following were run in the harness:
- SAR exact path probabilities: test_sar_exact_uniformity_small;
- SAR-BF with an oracle factory: test_sar_bf_step_exact;
- IMPLICIT with nested coins: test_implicit_nodes_sar_uniform (Monte Carlo);
- CPROB by exact rational propagation: test_cprob_recursion_exact;
- SAR plus HANDOFF to an f/b-rejection sampler with U = 1/c: test_sar_handoff_cprob_uniform (Monte Carlo);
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
- **(IM2)** [IM, Thm 1.4] For every pair uv, P_unif(uv ∈ G) = λ(β_u + β_v)·(1 + θ_uv) with |θ_uv| ≤ c′/(Λm). The same
  holds with host K_m minus one edge.
- (The hypotheses of [IM] for these hosts were checked in full_theorem.md F12(2); the constants depend only on
  (σ, B, C, p, τ_Q, ε).)

### II.2 Lemma QINV (inverse of a weighted signless Laplacian)

Let Q = D + W be the weighted signless Laplacian of K_m (m ≥ 3), with weights w_jk ∈ [w_min, w_max]. Put α := w_min/w_max,
α′ := (m − 2)α/(m − 1) and a := 1/(2α(m − 1)) + 2/(αα′(m − 1)). Then:
- |(Q^{−1})_jk| ≤ a/((m − 1)w_min) for j ≠ k;
- 0 < (Q^{−1})_jj ≤ (1 + a)/((m − 1)w_min);
- hence ‖Q^{−1}‖_{∞→∞} = ‖Q^{−1}‖_{1→1} ≤ Ξ/((m − 1)w_min), with Ξ := 1 + ma ≤ 1 + 1/α + 3/α².

*Proof.*
1. Q = D(I + P) with P := D^{−1}W row-stochastic and reversible, with stationary π_k = D_k/ΣD ≤ 1/(α(m − 1)) and
   P_max ≤ 1/(α(m − 1)).
2. For j ≠ j′, Σ_{k∉{j,j′}}min(P_jk, P_j′k) ≥ α′. So the Dobrushin coefficient is ≤ 1 − α′, giving
   Σ_l|P^t(j, l) − π_l| ≤ 2(1 − α′)^t and, for t ≥ 1, |P^t(j, k) − π_k| ≤ 2P_max(1 − α′)^{t−1}.
3. (I + P)^{−1} = Π/2 + Σ_{t≥0}(−1)^t(P^t − Π), with Π := 1πᵀ. Indeed (I + P)Π/2 = Π, and the alternating series telescopes
   under I + P to I − Π.
4. Hence |[(I + P)^{−1}]_jk| ≤ π_k/2 + 2P_max/α′ for j ≠ k, and ≤ 1 + π_k/2 + 2P_max/α′ for j = k.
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

### II.4 Lemma TAME-λ

Let y on m vertices with D := λ(m − 1) satisfy:
- the bulk B, with |B| ≥ (1 − δ)m, has |y_j − D| ≤ η₀D;
- the outliers O := V ∖ B have y_j ∈ [ε′D, K′D];
- δ ≤ ε′/(2K′).
Define β̂ by: λ(2b) = ȳ_B/(m − 1) on B, where ȳ_B is the bulk mean, and β̂_j := logit(y_j/|B|) − b on O. If
(η₀ + 2δ + δK′²e^{O(1)})·Ξ_T·D/((m − 2)w̲(T)) < T = 1, then y is tame with spread ≤ |logit(ε′/2)| + |logit(1 − ε′/2)| + 2, and
‖β*(y) − β̂‖_∞ < 1.

*Proof.*
1. *Residual of β̂.* F(β̂) − y has:
   - bulk rows ≤ |ȳ_B − y_j| + ȳ_B|O|/(m − 1) + Σ_O λ(b + β̂_k) ≤ (η₀ + 2δ)D·(1 + o(1));
   - outlier rows (|B|·λ(β̂_j + b) = y_j exactly) ≤ Σ_{k∈O}λ(β̂_j + β̂_k) ≤ δm·K′²λ·e^{O(1)}.
2. Apply MV with y′ = y and the base point β̂, i.e. the homotopy from F(β̂) to y. ∎
(Checked: experiments/tame_check.py, in the dense case.)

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
2. Given av ∈ G, the rest is uniform on host K_{m′} − av with degrees x − e_a − e_v. By (IM2) for that host and MV (b),
   applied twice, P_x(bv | av) = p_bv(1 + O(1/(Λm′))).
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
