# Theorem PC-c‴: constructive exact sampling for d ≤ n^{3/5−δ} (consolidated proof, in progress)

**Status (iteration 123).** Part I (algorithm) and Part II (exactness) are written. Parts III–V (counts, efficiency,
theorem) are next. Every lemma is to appear in final form with its proof or a precise citation into exact_sampling.md
§18–§69, route1ppp_audit.md or pc_c_prime_check.md, followed by a line-by-line check. **Not claimed.** The best claimed
constructive result remains PC-b.

**Target statement.** For every δ > 0 there are an explicit algorithm REG‴ and n₀(δ) with the following properties.
- For all n, and 39 ≤ d ≤ n^{3/5−δ} with nd even, REG‴ outputs an exactly uniform d-regular graph on [n]. This holds for
  every n, and is checkable at run time.
- Its expected running time is poly(n) for n ≥ n₀.
For d < 39, PC-b applies. For small n, enumeration applies.

---

## Part I. The algorithm REG‴

### I.1 Pairings, statistics, state space

- *Points and multigraphs.*
  - M := nd points; point p lies in vertex ⌊p/d⌋. A pairing is a perfect matching of the points.
  - Its multigraph has multiplicities M_{uv} (u ≠ v) and loop counts ℓ_u.
  - A pairing is *simple* if every ℓ_u = 0 and every M_{uv} ≤ 1.
  - Each simple d-regular graph corresponds to exactly (d!)ⁿ simple pairings.
- *Statistics.*
  - L := Σℓ_u, and D₂ := #{loop pairs at vertices with ℓ_u = 2};
  - j, t, w := the numbers of vertex pairs with multiplicity 2, 3, 4, and Λ := j + 2t + 3w;
  - k_v := the number of doubles at v, and q := Σ_vC(k_v, 2);
  - Tri := the number of triangles of the underlying simple graph (vertex pairs with M ≥ 1);
  - a_v := the number of points of v in multi-edges.
- *State space.* Ω := the pairings with ℓ_u ≤ 2 for all u, M_{uv} ≤ 4 for all u ≠ v, and Λ ≤ H := ⌊nd/24⌋.
- *Sets.* The initial set is 𝒜 := Ω, and the output set is Ω₀ := the simple pairings.

### I.2 Phases and strata

- *Phase L:* L > 0, with strata σ = (L, D₂).
- *Phase M:* L = 0 and Λ > 0, with strata σ = (j, t, w, q, Tri). Its *level* is Λ, and within a slice (t, w, q, Tri) the
  level is indexed by j.
- *Output:* Ω₀, a single stratum.

### I.3 Moves

- *Phase L (completed loop switching)* exactly as pc_c_full.md I.2: types *main* and *loop-jump*.
- *Phase M (completed d-switching)*, as pc_c_full.md I.2.
  - Choose an ordered pair of distinct pairs (p₁, p₂), (p₃, p₄) of a multi-edge u₁v₁ (multiplicity μ ≥ 2, p₁ and p₃ at u₁),
    and oriented pairs (p₅, p₆), (p₇, p₈), such that u₁, v₁, v(p₅), v(p₆), v(p₇), v(p₈) are six distinct vertices.
  - Replace {p₁p₂, p₃p₄, p₅p₆, p₇p₈} by {p₁p₅, p₃p₇, p₂p₆, p₄p₈}.
  - *Types, by removal pattern:*
    - *main*: μ = 2, both further pairs single;
    - *jump*: μ = 2, exactly one further pair a double-half;
    - *triple-part, quadruple-part*: μ = 3, 4, further pairs single;
    - *RP types*: further pairs halves of triples or quadruples (§59).
  - *Coincidence count* k(S) ∈ {0, …, 4}: the number of new pairs p₁p₅, p₃p₇, p₂p₆, p₄p₈ whose vertex pair already had
    multiplicity ≥ 1 in the source.
- *Validity.*
  - The result lies in Ω.
  - **(D2)** If the source is in phase M at a level with j ≤ j*, then k(S) ≤ 1.
  - Here j* := ⌈144·t̄μ²/(n²d)⌉ with t̄ := ⌈d³/(6n)⌉ + d and μ := ⌈(d − 1)²/4⌉. This choice is explicit, and route1ppp_audit.md
    explains it.
- *Counts.* f_τ(x) := the number of valid moves of type τ from x. An *anchor* of y is a pair (x, S) with S a valid move
  from x to y.

### I.4 Parameters and the sampler

*Parameters* (per stratum σ and type τ):
- UB_τ(σ) ≥ max_{x∈σ}f_τ(x), from explicit forward-count formulas (III);
- rates ρ_τ(σ) ≥ 0 with Σ_τρ_τ(σ) = 1;
- densities h(σ) > 0, and acceptance levels L(σ) ≥ 0.
The per-anchor weight of a move S of type τ from x is w(S) := h(σ(x))ρ_τ(σ(x))/UB_τ(σ(x)), and
W(y) := Σ_{anchors (x, S) of y}w(S).

*Sampler* (one attempt; exactly pc_c_full.md I.3):
1. Draw a uniform pairing x. If x ∉ 𝒜, fail.
2. Repeat:
   - if x ∈ Ω₀, output x;
   - otherwise choose τ with probability ρ_τ(σ(x)), then a uniform valid move S of type τ from x. Fail if
     f_τ(x) = 0; otherwise fail with probability 1 − f_τ(x)/UB_τ(σ(x));
   - let y be the result. Compute W(y) by enumerating y's anchors, and continue from y with probability L(σ(y))/W(y),
     failing otherwise.
On failure, restart. Output the graph of the final pairing.

### I.5 Computing the parameters (assume, solve, verify)

*Anchor classes.* For a target stratum σ, an anchor class κ is a triple (source stratum σ′, type τ, coincidence count k).
All anchors in κ have the same weight w_κ = h(σ′)ρ_τ(σ′)/UB_τ(σ′). For each class the procedure uses an explicit lower
bound N_κ,lo(σ) ≤ min_{y∈σ}N_κ(y) on its per-target count (III).

*Step A (assumed weights).* For every class κ fix an assumed weight ŵ_κ, as a function of the target's own equal weight
c_σ, which is computed in Step B:
- same-slice main or jump, k = 0: ŵ = c_σ (equal weights, Lemma BR);
- same-slice, k = 1, 2: ŵ = c_{σ, level − k} (the true weight of design D1, from the same slice's solve);
- cross-(q, Tri)-slice classes with k ≤ 2: ŵ = e^{−γ}·(the corresponding same-slice weight), with γ := 1/n;
- multi-part classes (triple- or quadruple-part, RP) into σ: ŵ = min(w_κ, actual), where the source slice is lex-higher in
  (w, t) and has already been solved, so the actual weight is known;
- upward coincidence classes (the source slice is lex-lower in (w, t)): ŵ = e^{−2}c_{σ, level−k};
- k ≥ 3, or any class not listed: ŵ = 0 (omitted).

*Step B (solve).* Process the slices (t, w, q, Tri) in decreasing lexicographic order of (w, t), and within a (w, t) block
in any fixed order of (q, Tri). For each slice, solve the per-state balance with Σρ = 1 by Lemma BR in the D1 form:
- L(σ) := Σ_κŵ_κN_κ,lo(σ), and h(σ) := m + L(σ), with m := 1/#pairings;
- m + c_ℓB₀,lo = c_{ℓ−1}U′_m + c_{ℓ−2}U′_J + (multi-part outflow) − (known inflow from processed classes).
Here U′ are the D1 coefficients. The multi-part outflow weights are w_T := min(c_{target level} of this slice, the largest
value keeping BR's masses ≥ 0).
- *Nonnegativity check.* Check that every computed rate is ≥ 0. If some rate is negative, set every assumed weight that
  depends on that slice to 0 and recompute.

*Step C (verify).* After all slices are solved, compute every actual class weight w_κ and check ŵ_κ ≤ w_κ for all κ.
These are polynomially many explicit numbers.
- If every check passes, use the parameters.
- Otherwise set ŵ_κ := 0 for the failing classes and return to Step B.
Each round zeroes at least one class, so there are at most #classes rounds. In the final configuration every check
passes, and at worst all non-equal-weight classes are omitted.

*Phase L* is computed by the monotone iteration of pc_c_full.md II.3 (Lemma LP), with L(σ) the explicit lower bound.

*Cost.* There are poly(n) strata (Tri ≤ nd²/6, q ≤ nd², j, t, w ≤ nd/24) and classes. Each round is poly(n), and there are
poly(n) rounds.

---

## Part II. Exactness

**Theorem II (exactness; holds for every n and d).** The parameters produced by I.5 satisfy:
- (V1) h(σ) = m(σ) + L(σ) for every σ, where m(σ) := [σ ⊆ 𝒜]/#pairings;
- (V2) L(σ) ≤ min_{y∈σ}W(y) for every σ.
One attempt of REG‴ terminates almost surely. Hence each simple pairing is output with the same probability h(Ω₀) per
attempt, and the restarting algorithm outputs an **exactly uniform** d-regular graph.

*Proof.*
1. *(V1)* holds by construction in Step B, since 𝒜 = Ω and m is the same for every state.
2. *(V2).* For y ∈ σ, W(y) = Σ_κw_κN_κ(y) over *all* classes into σ, with each anchor in exactly one class. Each term is
   nonnegative. By Step C's final verification, w_κ ≥ ŵ_κ for every class with ŵ_κ > 0, and N_κ(y) ≥ N_κ,lo(σ) by the
   count lemmas (III). So W(y) ≥ Σ_κŵ_κN_κ,lo(σ) = L(σ).
3. *Termination.*
   - In phase L, every move lowers L.
   - In phase M, Lemma SV′ gives drift E[ΔΛ | move] ≤ −1/2 (pc_c_prime_check.md item 13). Λ is bounded by H, and every
     step has positive failure probability or decreases Λ in expectation. So an attempt ends almost surely, with
     expected length ≤ 2E[Λ₀] + E[L₀].
   - For exactness alone, any a.s. termination suffices.
4. *Conclusion.* Weighted acceptance (WA-cyc; pc_c_full.md Theorem I) gives expected visits h̃(y) = h(σ(y)). Ω₀ is absorbing
   and output on first visit, so every simple pairing is output with probability h(Ω₀). Each graph has (d!)ⁿ pairings. ∎

*Remarks.*
- Nothing in Theorem II uses an asymptotic estimate. The count lower bounds N_κ,lo (III) must be *proved* inequalities,
  valid for every y. The forward bounds UB_τ ≥ f_τ must be proved for every x. Both are explicit counting statements
  (III), so exactness is constructive.
- If the count lemmas of III were wrong for some y, exactness could fail. Those lemmas are exact formulas or crude
  deterministic inequalities with machine checks, and they are the exactness-critical part of III.

---

## Part III. Counts (to be written)

Exact forward counts F-multi, F-main, F-jump and F-loop; inverse counts B-range″ and B-loop; N-LJ; N_T for simple and
multigraph targets; N_C and its k-decomposition; the lower bounds N_κ,lo used in L; and the TRI-type codegree moments.

## Part IV. Efficiency (to be written)

The loss principle; COMB′ (with the visits-per-level fix); SV′; the class costs 1–9 of route1ppp_audit.md; VIS-t, VIS-q,
VIS-Tri; Lemma SC; INIT; phase L; D2's f-side cost.

## Part V. Theorem and dependencies (to be written)
