# Theorem PC-b: exact uniform sampling of d-regular graphs for d ≤ C√n(log n)^{1/4}

Self-contained statement and proof. It consolidates notes/exact_sampling.md §9.1–9.6. "GW" refers
to P. Gao and N. Wormald, *Uniform generation of random regular graphs*, SIAM J. Comput. 2017,
[arXiv:1511.01175](https://arxiv.org/abs/1511.01175) v2. Lemma names refer to its TeX labels.

## Statement

**Theorem.** For every C > 0 there exist K = K(C) and n₀ = n₀(C) such that for all n ≥ n₀ and all
1 ≤ d ≤ C·√n·(log n)^{1/4} with nd even, algorithm REG⁺ (below) outputs an exactly uniformly
random d-regular graph on [n], in expected time at most n^K.

Previously, exact expected-polynomial-time sampling was known for d = o(√n) (GW; Arman–Gao–Wormald,
[arXiv:1905.03446](https://arxiv.org/abs/1905.03446)).

## The algorithm REG⁺

Setting:
* configuration model: n vertices with d points each, M_k = n[d]_k, Φ the set of all pairings;
* L = number of single loops, L₂ = double loops, D = double edges, T = triple edges, Q₄ =
  quadruple edges;
* γ = 0.99;
* bounds:
  - B_L = max(⌈log dn⌉, 4d) and B_T = max(⌈log dn⌉, ⌈d³/n⌉), as in GW (their eq. (initialbounds));
  - B_D = ⌊(1+γ)(d−1)²/4⌋;
  - B_{L2} = max(⌈log n⌉, 20⌈E L₂⌉) and B₄ = max(⌈log n⌉, 20⌈E Q₄⌉).

Steps:
0. Draw a uniform P ∈ Φ. Reject (and restart) unless P ∈ A′, where
   A′ = {L ≤ B_L, L₂ ≤ B_{L2}, Q₄ ≤ B₄, T ≤ B_T, D ≤ B_D, no loop of multiplicity ≥ 3, no edge of
   multiplicity ≥ 5}.
1. Phase 0a (double loops) and phase 0b (quadruple edges): single-type, class-A phases with the
   switchings and bounds of notes/exact_sampling.md §9.6 (Lemmas P0a-1/2, P0b-1/2).
2. GW phases 1 (loops), 2 (triple edges) and 3 (double edges, types I/II, classes A/B), with GW's
   UB/LB and ρ from GW Lemma 7 (`lem:solution`).

Any t-, f- or b-rejection restarts from step 0. Output the graph of the final pairing.

## Proof

### Step 1: validity and exact uniformity

* The parameter conditions of GW Lemma 7, (nLB1)–(nLB3), and the positivity of all LB's (GW lines
  1273 and 1372; Lemmas P0a-2 and P0b-2) are explicit inequalities. Each holds when n ≥ C₀d for an
  absolute C₀; this was checked term by term in notes §9.1. For d ≤ C√n(log n)^{1/4} and n ≥ n₀,
  they hold.
* UB ≥ f and LB ≤ b hold deterministically:
  - GW Lemma `l:mbounds` and the phase-1/2 lemmas, whose proofs are pure counting and do not use
    d = o(√n);
  - Lemmas P0a-2 and P0b-2 for phase 0.
* Given valid parameters, each phase maps a uniform input on its Φ to a uniform output on its S₀:
  - GW Lemma `l:equalised` with the solution of GW §4;
  - GW Lemmas `lunif` and `tunif`, and their single-class analogue for phases 0a and 0b (GW Remark
    after `l:equalised`);
  - Lemmas P0a-1 and P0b-1 guarantee that phase-0 switchings stay inside the strata.
* The final S₀ is the set of simple pairings, and each simple graph has (d!)^n pairings, so the
  output graph is uniform.

Checks:
* exact output law uniform at n = 5, 6, 7 (notes §9.4);
* abstract cycling and booster systems (§9.5);
* phase-0 bijections (§9.6).

### Step 2: probability that a run outputs a graph

*(a) Initial acceptance.* By Markov's inequality:
* P(D > B_D) ≤ (1 + O(1/n))/(1+γ);
* P(L > B_L) ≤ 1/8;
* P(T > B_T) ≤ 1/10;
* P(L₂ > B_{L2}) ≤ 1/20 and P(Q₄ > B₄) ≤ 1/20;
* E[loops of multiplicity ≥ 3] = O(d³/n²) and E[edges of multiplicity ≥ 5] = O(d⁵/n³), both
  o(1).

Hence P(P₀ ∈ A′) ≥ 0.17 for n ≥ n₀ (notes §9.2(i) for the explicit expectations).

*(b) Survival of single-class phases (Lemma S1).* For a phase with strata S₀, …, S_m started uniform
on Φ = ∪S_i, and any J,

  P(success) ≥ (|S_J|/|Φ|)·Π_{j<J} (f̄(j+1)/UB(j+1))·(LB(j)/b̄(j)),

where bars denote averages over a uniform element of the stratum.

*Proof.* From σ(j) = 1/|Φ| + σ(j+1)·LB(j)/UB(j+1) (GW Remark after `l:equalised`), and the double
count |S_j|·b̄(j) = |S_{j+1}|·f̄(j+1). Then success = |S₀|σ(0), with σ(J) ≥ 1/|Φ|, and the product
telescopes. ∎

*(c) Survival of phase 3 (Lemma S3).* With x_j = σ(j)|Φ₁|, ρ_I = 1 − ε and
β_j = (1−ε)·LB_B(j)/UB_I(j) < 1, GW's (recx) gives

  x_j(1 − β_j) = 1 + x_{j+1}(1−ε)·LB_A(j)/UB_I(j+1).

Hence

  P(success) = |S₀|x₀/|Φ₁| ≥ (|S_J|/|Φ₁|)·Π_{j<J} (1−ε)·(LB_A(j)/b̄_A(j))·(f̄_{IA}(j+1)/UB_I(j+1))/(1−β_j).

The ingredients:
* the class-A double count |S_j|·b̄_A(j) = |S_{j+1}|·f̄_{IA}(j+1);
* x_J ≥ 1;
* f̄_{IA} = f̄_I − f̄_{IB}, together with the within-stratum double count f̄_{IB} = b̄_{IB} ≤ b̄_B.

These give

  f̄_{IA}/UB_I/(1 − β_j) ≥ 1 − 2[δ_f + (b̄_B − LB_B)/UB_I + ε],  with δ_f = 1 − f̄_I/UB_I. ∎

*(d) Per-stratum averages.* For i ≤ i₁ and d ≤ n/C₀, by GW's proofs of Lemmas `drejf` and `drejb`,
read without their final simplification d² = o(n) (audit: notes §9.2–9.3):
* δ_f(i) = O(1/n + d²/n²);
* (b̄_A − LB_A)/LB_A = O(1/n + d²/n²);
* (b̄_B − LB_B)/UB_I = O(d²/n²);
* ε = O(d²/n²) (GW (nLB1)).

Their auxiliary Lemmas `1edge` and `2double` hold for i ≤ i₁ = O(d²) without using i = o(n)
(notes §9.3, item 2).

In phases 0a, 0b, 1 and 2 the deterministic per-stratum bounds are 1 − f/UB = O(d/n) and
1 − LB/b = O(d/n) (GW's phase-1/2 lemmas; Lemmas P0a-2 and P0b-2).

*(e) Combining.* Choose J in each phase to maximise |S_J|, so |S_J|/|Φ| ≥ 1/(m+1). Use
1 − x ≥ e^{−2x} for x ≤ ½. The numbers of strata are:
* B_{L2}, B₄ = O(log n);
* B_L = O(d);
* B_T = O(log n + d³/n);
* i₁ = O(d²).

So for absolute K₀,

  P(run outputs) ≥ 0.17·n^{−O(1)}·exp(−K₀(d log n/n + d²/n + d⁴/n² + d²/n + d⁴/n²)).

For d ≤ C√n(log n)^{1/4} we have d⁴/n² ≤ C⁴ log n and d²/n ≤ C²√(log n), so

  P(run outputs) ≥ n^{−O(1) − K₀C⁴ − o(1)}.

### Step 3: cost of a run

* Expected number of steps:
  - phase 3: O(i₁) by GW Lemma `steps`, whose proof uses only P(class B | type I) = O(d/n) and
    ρ_II = O(d²/n²);
  - phases 0–2: at most their number of strata.
* Each step needs f-validity checks, which are local, and b(P′) for the b-rejection. b(P′) can be
  computed by brute force over its labelled reverse choices:
  - O(M₂²) for phase 3;
  - O(M₄M₁²) for phase 0a;
  - O(M₄²) for phase 0b;
  each poly(n). GW's data structures give O(d²) per step for phase 3.
* So the expected cost of a run is poly(n), and the expected total time is
  poly(n)/P(run outputs) ≤ n^K. ∎

## What the proof uses from GW, and what is new

**Used from GW** (statements and proofs re-read in the TeX source):
* the framework (§3, Lemma `l:equalised`);
* the switchings and UB/LB of phases 1–3;
* Lemma 7 (`lem:solution`);
* the counting Lemmas `1edge`, `2double`, `drejf`, `drejb` and `steps`, all valid for d ≤ n/C₀
  as audited.

**New:**
* the survival lemmas S1/S3, replacing GW's union bounds;
* phase 0 and the enlarged initial set A′;
* the regime analysis d²/n → ∞.

## Limits

The bound degrades as exp(K₀d⁴/n²). For d = n^{1/2+δ} it is e^{−Θ(n^{4δ})}. The source is the
genuine adjacency-coincidence losses in phase 3 (notes §10 inventory). Going further needs new
switching classes (route 1′).
