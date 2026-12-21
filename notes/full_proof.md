# Theorem FULL: consolidated proof (written in parts)

This document rewrites the route-4′ argument for every d (full_theorem.md) as one self-contained proof. Every lemma
appears once, in its corrected final form, with its proof. Section numbers §N refer to `exact_sampling.md`, where
the history, failed attempts and numerical checks are recorded.

**Status: Part I is written (iteration 106); Parts II–V are to follow.** Not independently verified; not claimed.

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
