# Theorem FULL: consolidated proof (written in parts)

This document rewrites the route-4′ argument for every d (full_theorem.md) as one self-contained proof. Every lemma
appears once, in its corrected final form, with its proof. Section numbers §N refer to `exact_sampling.md`, where
the history, failed attempts and numerical checks are recorded.

**Status: Parts I–V are written (iterations 106–110). Next: a line-by-line check pass.** Not independently verified; not claimed.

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
  M₂M ≥ b(P′) ≥ b̲_L(ℓ′, j) := (M₂ − ℓ′Δ²)M − 4jM − 4jΔM − 6ΔM₂ − 2ℓ′M₂ − 4jM₂ − 2Δ²M₂.

*Proofs* (crude counting). Each lower bound subtracts from the total number of tuples a crude count of every
configuration violating one condition:
- a chosen pair touching a forbidden vertex: ≤ (number of points at that vertex) × M;
- a chosen pair being a loop or a double: ≤ (number of such oriented pairs) × M;
- a required non-edge being present: ≤ Δ² points at neighbours, × M;
- coinciding vertices: ≤ ΔM, etc.
Each count is stated next to its term (exact_sampling.md §99, §102). ∎
(Checked by exact counts on random pairings: experiments/fb_bounds_check.py, fbl_bounds_check.py.)

*Per-step losses.* With M₂ ≥ (1 − o(1))MD/K₁, valid in the bulk-near-D regime used below:
- 1 − f/f̄ = O(K₁²D/m + j/M);
- 1 − b̲/b̄ = O(K₁⁴D/m + jΔ/M₂ + ℓ/M).

### III.2 Lemma FB-INIT (initial set, via [LS])

Let A′ be: no vertex with ≥ 2 loop pairs, and no non-loop multiplicity ≥ 3. For FB, A′ is strengthened to "no loops at
all". Under the uniform pairing, with λ₁ := Σ_vC(y_v, 2)/(M − 1), E₂L := Σ_vC(y_v, 4)·3/((M − 1)(M − 3)) and
E₃ := Σ_{u<v}C(y_u, 3)C(y_v, 3)·3!/((M − 1)(M − 3)(M − 5)), and provided every bad canonical event's conflict sum is
≤ ε_m = O(1/m):
- **(FB)** P(no loops, no multiplicity ≥ 3) ≥ exp(−(1 + O(ε_m))(λ₁ + E₃) − O((λ₁ + E₃)/M));
- **(FB′)** P(A′) ≥ exp(−(1 + O(ε_m))(E₂L + E₃) − o(1));
- in both cases, conditionally on the respective event, E[j | ·] ≤ (1 + O(ε_m))μ₂ and (for FB′) E[ℓ | ·] ≤ (1 + O(ε_m))λ₁,
  with μ₂ := Σ_{u<v}C(y_u, 2)C(y_v, 2)·2/((M − 1)(M − 3)).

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

- **FB** (fallback; any D ≤ C√m). Restart unless P has no loops, no multiplicity ≥ 3, and j ≤ J := ⌈M₂²/M²⌉ + ⌈log m⌉.
  Then run the d-switching phase with f̄_D and b̲_D, and output.
- **FB′** (hand-off). Restart unless P ∈ A′, ℓ ≤ L₀ := ⌈4λ₁⌉ + ⌈log m⌉ and j ≤ J. Then run the l-switching phase (ℓ → 0 at
  fixed j), then the d-switching phase, and output.

Both have the form of Lemma CPROB (strata (ℓ, j), a DAG), so their per-graph probabilities c are computable.

**Lemma FB-SUCC.**
- (a) If Δ ≤ K₁D and D ≤ C√m, then P_succ(FB) ≥ ¾·exp(−(1 + o(1))(λ₁ + E₃) − O(K₁⁴D³/m)) = e^{−O_{K₁,C}(D)}.
- (b) If Δ ≤ K₁D and D³/m → 0, then P_succ(FB′) ≥ ½ − o(1).

*Proof.*
1. *Initial set.* FB-INIT, plus Markov's inequality under the conditional measure: P(j > J | ·) ≤ ¼ + o(1), and
   likewise for ℓ.
2. *Phases.* A run makes ≤ L₀ = O(D) l-steps and ≤ J = O(D² + log m) d-steps. Each step's probability of no rejection is
   ≥ 1 − O(K₁⁴D/m), by III.1. Multiply.
3. *(a)* λ₁ ≤ K₁D/2 and E₃ = O(K₁⁶D³/m) ≤ O(K₁⁶C²D).
4. *(b)* E₂L + E₃ = O(D²/m + D³/m) → 0, and the total phase loss is O(D²/m + D³/m) → 0. ∎

*Uses.*
- At the hand-off level of SAR-FULL, D ≈ 2Bm^{1/8}, so D³/m → 0 and Γ := 3 works for m ≥ m₁.
- As the fallback at levels with D < C√m, the excess U/N = 1/P_succ is e^{O(D)}.

---

## Part IV. Rare events of the exposure process

*Setting.* G is a uniform d-regular graph on [n], with λ := d/(n − 1). The fixed exposure order is 1, 2, …, n. At *stage m* the
residual set is R_m := {n − m + 1, …, n}, the residual degree of j ∈ R_m is y_j := e(j, R_m ∖ {j}), and D_m := λ(m − 1). By
Lemma VISIT and the accuracy of U (Part V), visit probabilities of SAR-FULL are ≤ (1 + o(1))Γ times those of this process.
So it suffices to bound probabilities under it. Adaptive deviations from the fixed order are treated in IV.6.

### IV.1 Lemma HYP and typicality

The neighbourhood of a fixed vertex is a uniform d-subset of the others: permutations fixing the vertex act
transitively. So for fixed T ∌ j, e(j, T) ~ Hypergeometric(n − 1, d, |T|), and by [Ho] its tails are bounded by
binomial Chernoff bounds:
- (a) P(|y_j − D_m| ≥ tD_m) ≤ 2exp(−t²D_m/3) for t ≤ 1;
- (b) P(y_j ≤ εD_m) ≤ exp(−D_m·h(ε)) and P(y_j ≥ KD_m) ≤ exp(−D_m·h(K)), with h(x) := x log x − x + 1 (the binomial
  rates are at least these Poisson rates).

*Typ_s* := {all residual degrees at stage s lie within η₁D_s of D_s}. By (a) and a union bound,
P(¬Typ_s) ≤ 2s·exp(−η₁²D_s/3).

### IV.2 Lemma RD (row-exposure domination)

Fix stages s ≥ m, a set J ⊆ R_m with |J| ≤ δs, and condition on a prefix in Typ_s. Expose the rows of J inside G[R_s]
(uniform given y_s), one at a time.
- Every intermediate node is tame: by TAME-λ, it is near-regular plus ≤ δs outliers of bounded ratio.
- By TILT's corollary, each row's conditional law is ≤ e^{K₃}q_β pointwise, with q_β the conditional-Bernoulli law
  (product Bernoulli(p_jk) conditioned on the row size).
- Since the product law's mean row size equals the actual row size, and that integer mean is a mode by [Da], Chebyshev
  gives P_product(|row| = size) ≥ ¾/(4√V + 1), with V ≤ D_s the variance.
So for any nonnegative function g of the row, E[g(row) | past] ≤ e^{K₃}(4√D_s + 1)(4/3)·E_product[g]. In particular, for
row events E_j and exponential moments:
- P(∧_{j∈J}{row_j ∈ E_j} | Typ_s-prefix) ≤ Π_j C_s·P_product(E_j), and
- E[exp(θΣ_jX_j) | ·] ≤ Π_jC_s·E_product[e^{θX_j}],
where C_s := 2e^{K₃}(4√D_s + 1) and X_j is any nonnegative function of row j and earlier rows.

### IV.3 Lemma KFOLD-λ

For J ⊆ R_m with |J| = k ≤ δm and s := min(n, ⌈Lm/λ⌉):
P(every j ∈ J has y_j ∉ [εD_m, KD_m]) ≤ P(¬Typ_s) + (2C_s·e^{−D_m·h_*})^k, with h_* := min(h(ε), h(K))·(1 − o(1)).
*Proof.* y_j = |row_j ∩ R_m| is a function of row j in G[R_s]. Under the product law it is a sum of Bernoullis with mean
D_m(1 ± O(η₁)). Apply IV.2 and the Chernoff bounds (b). ∎

### IV.4 Lemma JOINT-λ (many outliers)

P(at least δm vertices of R_m have |y_j − D_m| > η₀D_m) ≤ P(¬Typ_s) + 2^{m+1}exp(−δm[η₀²D_m/600 − log C_s]).
*Proof.*
1. Reduce to some J with |J| = δm/2 and a sign ±, such that Σ_{j∈J}±(y_j − D_m) ≥ |J|η₀D_m.
2. Write Σ_J y_j = 2e(J) + e(J, R_m ∖ J) = Σ_j X_j, where X_j counts row j's new elements with weights 2 (to later J-vertices)
   and 1 (to R_m ∖ J).
3. Apply IV.2's exponential-moment form, and Bernstein's inequality under the product law: variance ≤ 4|J|mλ(1 + O(η₁)),
   deviation t = |J|η₀D_m/2, so θ = t/(V + 2t/3) gives exp(−|J|η₀²D_m/300).
4. Take a union over (J, ±). ∎

### IV.5 Lemma QUEUE (deterministic) and its probability

Suppose the sampler, whenever some vertex's ratio r_j := y_j/D_m lies outside the inner band [ε, K], exposes the
out-of-band vertex of largest score max(ε/r, r/K). If some vertex becomes *severe* (r ∉ [ε/2, 2K]) at stage m, then at some
stage m′ ∈ [m, m + T], with T := ⌊(ε/2)λ(m − 2)/(1 + 4Kλ)⌋, at least T/2 vertices have r < 3ε/2 or r > 2K/3.
*Proof.*
1. Per step, a ratio changes by ≤ (1 + 4Kλ)/(λ(m − 2)).
2. Going from out of band to severe takes ≥ T steps without being exposed, so at each of those steps another
   out-of-band vertex was exposed instead.
3. Each of those was out of band at the window's start, or entered the band during the window, and therefore had
   ratio < 3ε/2 (or > 2K/3) at the start. ∎
*Probability.* By KFOLD-λ with thresholds (3ε/2, 2K/3), at k = T/2 = Θ(D_m), with a union over the window start and over
the C(m, k) sets:
P(severe at stage m) ≤ n·[P(¬Typ_s) + C(m, k)(2C_s·e^{−D_m·h(3ε/2, 2K/3)})^{k}] ≤ n·P(¬Typ_s) + e^{−c₀D_m²}
for D_m ≥ C′log m, where c₀ := ε·h(3ε/2, 2K/3)/(8(1 + 4K)) > 0. The same bound holds for being within O(1) steps of severe
(full_theorem.md F9(2)).

*Choice of s.* With s = min(n, ⌈Lm/λ⌉) and L ≥ 3(ln 8 + 3)/η₁², P(¬Typ_s) ≤ 2s·e^{−η₁²Lm/3} ≤ 8^{−m}e^{−2m}/n for m ≥ log n.
At s = n it is 0. Also log C_s = O(log m) + O(1).

### IV.6 Adaptive order

Out-of-order exposures (of out-of-band vertices) make the residual set R = R′ ∖ X, with R′ a fixed suffix and X the set
exposed out of order, so e(j, R ∖ j) ≥ e(j, R′ ∖ j) − |X|.
- While |X| ≤ εD_m/8, every event above at R implies the corresponding event at R′ with thresholds moved by ε/8. A
  union over the ≤ εD_m/8 + 1 sizes |R′| costs a factor O(D_m).
- |X| > εD_m/8 requires more than εD_m/8 vertices to have been out of band at fixed-suffix stages, which by IV.3 is at
  most of the order of the QUEUE probability. ∎

---

## Part V. Algorithm SAR-FULL and the theorem

**Theorem FULL (existence form).** There is an algorithm that, for all n and 1 ≤ d ≤ n − 1 with nd even, outputs an exactly
uniform d-regular graph on [n] in expected time poly(n). Its finitely many constants exist by [IM] (whose O(·) constants
are not explicit) but are not computed.

*Reductions.*
- d > (n − 1)/2: by complementation.
- d ≤ n^{1/4}: by PC-b (pc_b_theorem.md, proved), since n^{1/4} ≤ C√n(log n)^{1/4}.
- Below: n^{1/4} ≤ d ≤ (n − 1)/2, with λ := d/(n − 1), σ := 1/8 and p := 3.

### V.1 Constants (chosen in this order)

1. Bands: inner [ε, K], outer [ε/2, ε) ∪ (K, 2K], formula band [ε/4, 4K]; any fixed 0 < ε < 1 < K.
2. Tameness parameters (η₀, δ) small enough that TAME-λ (II.4) applies with ratios in [ε/4, 4K], bulk tolerance 2η₀ and
   outlier fraction δ. Let C be the resulting tameness constant.
3. From II.1 with (σ, B, C, p): m₁ and c_p. From TILT: K₃. From FB-SUCC(b): Γ := 3. From QUEUE: c₀.
4. η₁ ≪ η₀ for typicality; L := ⌈3(ln 8 + 3)/η₁²⌉.
5. The BASE/FB fallback threshold C_* with C_*² ≥ 4 ln 8/c₀, and the BASE cutoff m₀ := max(m₁, C′log n).
6. K_m := Π_{k≤m}(1 + c_pk^{−p})²(1 + k^{−2})(1 + e^{−k^{1/4}}).

### V.2 Node types and U

Classify a node with residual degrees y on m residual vertices, writing D := λ(m − 1) and r_j := y_j/D:
1. **BASE** if m ≤ m₀: U := N(y) (Lemma BASE); finish by exact sampling.
2. **FALLBACK** if some r_j ∉ [ε/2, 2K] (severe), or ≥ δm vertices have |y_j − D| > η₀D (Z2):
   - U := N(y) by BASE counting, if the trigger is Z2 or D ≥ C_*√m;
   - otherwise U := 1/c_y, running FB (III.3) once (Lemma HANDOFF).
3. **HAND-OFF** if D ≤ 2B′m^σ (the first level reaching this), and not FALLBACK: U := 1/c_y, running FB′ once. Here
   B′ := max(B, c₀^{−1/2}).
4. **OUT-OF-BAND** if some r_j ∉ [ε, K]: expose the vertex of largest score max(ε/r, r/K). U is
   - *implicit* (U := Σ_cU(c)) if some child *can* be a FALLBACK node, i.e. some ratio is within 2/D of the severe boundary,
     or (#outliers + #vertices within 2 of the Z2 threshold) ≥ δm. This is a computable superset condition.
     Near-Z2 nodes are JOINT-rare (IV.4 with η₀ − 2/D and δ), which pays the 8^m cost of evaluating U at Z2 children;
   - otherwise U := Γ·F_p(y)·K_m.
5. **TAME** otherwise: expose the lowest-indexed residual vertex; U := Γ·F_p(y)·K_m.

Steps:
- explicit nodes: SAR-BF (I.5), with q := 0.95·q_β + 0.05·Unif over y_v-subsets, β a rational approximation of β*(y) within m^{−4},
  δ := m^{−2}, and B̃ := 2ΓB* at nodes with no implicit children (B* := 2e^{K₃});
- nodes with implicit children: B̃ is enlarged by the implicit envelopes;
- implicit nodes: I.4, with q_v as above and envelope B_vZ_v from TILT applied to v's (formula-valid) children,
  multiplied by the FB excess bound e^{O(D)}.

### V.3 Exactness

By Lemmas SAR, HANDOFF and IMPLICIT, it suffices to show (i) superadditivity at explicit nodes and (ii) the validity of the
step constructions.

**(i) Formula validity.** Every non-BASE node that is not FALLBACK has ratios in [ε/2, 2K] and < δm outliers at η₀D.
Its children have ratios in [ε/2 − 2/D, 2K + 2/D] ⊂ [ε/4, 4K], and their outliers at 2η₀D form a subset of the parent's at η₀D.
So by TAME-λ the parent and *all* its children (including FALLBACK and HAND-OFF children) are C-tame, and II.1 applies to
them. (Above the hand-off level D ≥ 2B′m^σ ≥ 2Bm^σ, which gives II.1's density condition.)

**(ii) Superadditivity at an explicit node v.** Each child c satisfies U(c) ≤ Γ(1 + c_pm^{−p})K_{m−1}·N(c)·(1 + ξ_c), where:
- TAME/OUT-OF-BAND children: U = ΓF_pK ≤ Γ(1 + c_pm^{−p})K·N (IM1), with ξ_c = 0;
- HAND-OFF children: U = N/P_succ ≤ ΓN;
- BASE/Z2 children: U = N;
- FB-fallback children: U = N·e^{O(D)};
- implicit children: U(c) = Σ (descendant U's); by induction ξ_c ≤ E_unif[excess − 1 | c], which is ≤ e^{−c₀D²/4}
  because fallback descendants within the O(1) implicit horizon are QUEUE-rare (IV.5).
So Σ_cU(c) ≤ ΓK_{m−1}(1 + c_pm^{−p})(1 + e^{−c₀D²/4})N(y) ≤ ΓK_{m−1}(1 + c_pm^{−p})²(1 + e^{−m^{1/4}})F_p(y) ≤ U(v)/(1 + m^{−2}),
using N(y) ≤ (1 + c_pm^{−p})F_p(y) and c₀D²/4 ≥ m^{1/4}. The latter holds because D ≥ 2B′m^{1/8} above the hand-off, and
B′ ≥ c₀^{−1/2}.

**(iii) Step constructions.**
- SAR-BF needs ρ ≤ 1 − m^{−2}/2 (by (ii)) and w(S) ≤ B̃ for all S, with
  w(S) = U(child_S)/(q(S)U(v)) ≤ (1 + o(1))·Γ·(1 + ξ)·P_unif(row = S | y)/(0.95·q_β(S)).
  By TILT, P_unif(row = S | y)/q_β(S) ≤ e^{K₃}. The rational-β perturbation changes q_β by a factor 1 + O(m^{−2}).
- For implicit and FB-fallback children the factor (1 + ξ) or e^{O(D)} enters B̃. That only happens at nodes within O(1)
  steps of a fallback node, which are QUEUE-rare.
- Implicit envelopes: by TILT at v, U(c)/q_v(c) ≤ e^{K₃}Γ(1 + o(1))e^{O(D)}·(U(c₀)/q_v(c₀)) for a reference child c₀. So
  B_vZ_v := e^{K₃}Γ·e^{O(D)}·U(c₀)/q_v(c₀) is valid and computable.
- Lazy comparisons and Huber's factory are exact (I.5).
**Hence SAR-FULL is exactly uniform.** ∎

### V.4 Acceptance

P(accept) = N(root)/U(root) ≥ 1/(Γ(1 + c_pn^{−p})K_∞) = Θ(1), with K_∞ < ∞.

### V.5 Expected running time

Per attempt, sum over stages m (at most n stages), using VISIT (visit probabilities ≤ (1 + o(1))Γ × the uniform process):
- *TAME/OUT-OF-BAND explicit steps.* poly(m) each:
  - Newton's method for β* (polynomial);
  - F_p (cumulants up to r₀ = 2⌈(1 + p)/σ⌉ − 2 = 62, as finite Wick sums: O(m^{2r₀}) operations);
  - SAR-BF: O(B̃m²) base coins, each costing a DP draw from q and one evaluation of w.
- *Nodes within O(1) of a fallback.* Cost e^{O(D)}·poly. Reached with probability ≤ n·P(¬Typ_s) + e^{−c₀D²} (IV.5).
  Contribution o(1/n), since 8^m·8^{−m}e^{−2m} and e^{O(D) − c₀D²} are both tiny for D ≥ 2Bm^{1/8}.
- *Z2 fallbacks* (BASE, cost 8^m). Probability ≤ P(¬Typ_s) + 2^{m+1}e^{−δm(η₀²D/600 − O(log m))} ≤ 2·8^{−m}e^{−m}. Contribution o(1/n).
- *Severe fallbacks with D ≥ C_*√m* (BASE). Probability ≤ n·8^{−m}e^{−2m}/n + e^{−c₀D²} ≤ 2·8^{−m}e^{−m}. Contribution o(1/n).
- *Severe fallbacks with D < C_*√m* (FB). Cost poly·e^{O(D)}, probability ≤ e^{−c₀D²} + 8^{−m}. Contribution o(1/n).
- *Implicit nodes* (out-of-band vertices at most ελm/8 at a time, except on QUEUE-rare events). Each implicit step costs
  B_vZ_v/U(v) = e^{O(D)} tries in the worst case, but implicit nodes are only those with a FALLBACK child, so they are
  QUEUE-rare. Contribution o(1/n).
- *Adaptive order.* IV.6.
- *HAND-OFF.* Once per attempt, poly(m)/P_succ ≤ 3·poly(m).
- *BASE at m₀.* Once per attempt, 8^{m₀}poly = n^{O(1)}.
Total: poly(n) per attempt, and O(1) attempts in expectation. ∎

### V.6 What this proof depends on

- [IM] Theorems 1.2 and 1.4, including the uniformity of their constants;
- [H]'s linear Bernoulli factory;
- [LS] Lemma 1 and Theorems 1 and 3;
- [Ho], [Da];
- PC-b for d ≤ n^{1/4}.
Everything else is proved in Parts I–V. This has not been independently verified, and the author's own review passes
have repeatedly found errors (see exact_sampling.md §57–§60, §97–§103). **Not claimed until checked line by line.**
