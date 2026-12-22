**STATUS UPDATE (iteration 120): the n^{3/5} (PC-c) and n^{2/3} (PC-c′) horizons are withdrawn. As designed, route 1″ loses e^{−Θ(d²/n)} through the over-weighted starved chain (exact_sampling.md §109), so it is polynomial only for d = O(√n). Exactness is repairable and constructive (pc_c_prime_check.md). The open fix is route 1‴ (Tri-slicing).** **STATUS UPDATE (iteration 66): Part IV item 4 (RP) and the sums are updated to the corrected §67 form. The extension to m = 5 (PC-c′, d ≤ n^{2/3−δ}) is in exact_sampling.md §69, with the same status: written, not independently verified, not claimed.** **STATUS UPDATE (iteration 64): every item is now written line by line with explicit constants (exact_sampling.md §60–§68). PC-c (d ≤ n^{3/5−δ}) is a complete written proof that has not been independently verified, and it is not claimed as an established theorem.** Earlier (iteration 61): the §60 gap is repaired by R1 (q-sliced equal weights; exact_sampling.md §61–§64). PC-c with R1 is again a complete proof sketch, not claimed as a theorem.** Earlier (iteration 58): fourth review found a first-order gap. The C-anchor count depends on q (∂N_C/∂q ≈ −16nd², confirmed numerically), and with mismatch r ≈ μ/ℓ this costs ≈ d³/(2n). PC-c is a sketch with an identified gap, not a complete proof sketch. See exact_sampling.md §60.**

# Theorem PC-c: self-contained write-up (in progress)

Status: Parts I–IV are written (iteration 57): a complete proof sketch. See the closing section for caveats. Parts II–IV (efficiency) are to be transcribed from
exact_sampling.md §18–§59, with every step written out. PC-c is **not yet claimed**; see §59 of
exact_sampling.md for the caveats.

---

## Part I. Setup, algorithm, exactness

### I.1 Pairings and strata

- *Points and pairings.* Let n, d ≥ 1 with nd even. There are M = nd points, and point p lies in vertex
  ⌊p/d⌋. A *pairing* is a perfect matching of the points. Its *multigraph* has multiplicity
  M_{uv} = #{pairs between u and v} for u ≠ v, and ℓ_u = #{pairs inside u} (loops).
- *Simple pairings.* A pairing is *simple* if every ℓ_u = 0 and every M_{uv} ≤ 1. Every simple d-regular
  graph G on [n] corresponds to exactly (d!)ⁿ simple pairings, so a uniform simple pairing yields a uniform
  simple graph.
- *Defect statistics.*
  - L := Σℓ_u (loops);
  - D₂ := #{loop pairs at vertices with ℓ_u = 2};
  - j, t, w := the numbers of vertex pairs with multiplicity 2, 3, 4;
  - Λ := j + 2t + 3w.
- *State space.* Ω consists of the pairings with ℓ_u ≤ 2 for all u, all M_{uv} ≤ 4, and Λ ≤ H := ⌊nd/24⌋.
  The *initial set* 𝒜 ⊆ Ω is the same set (the caps are exactly these). The *output set* Ω₀ consists of the
  simple pairings.
- *Strata.*
  - Phase L: σ = (L, D₂) for pairings with L > 0.
  - Phase M: σ = (j, t, w) for pairings with L = 0 and Λ > 0.
  - Ω₀ is a single stratum.
  - A pairing's stratum is determined by its statistics.

### I.2 Switchings

- *Phase L (completed loop switching).* Given a loop pair {p₁, p₂} at v, oriented as (p₁, p₂), and two
  oriented non-loop pairs (p₃, p₄), (p₅, p₆) such that v, v(p₃), v(p₄), v(p₅), v(p₆) are distinct: replace
  the pairs {p₁p₂, p₃p₄, p₅p₆} with {p₁p₃, p₄p₆, p₂p₅}. The move is *valid* if the result lies in Ω.
  - Types:
    - *main*: both further pairs are non-loop, as above;
    - *loop-jump*: the same replacement, but (p₃, p₄) is a loop pair at a vertex w ∉ {v, v(p₅), v(p₆)}
      (so v(p₃) = v(p₄) = w), and (p₅, p₆) is non-loop.
- *Phase M (completed d-switching).* Given an ordered choice of two distinct pairs (p₁, p₂), (p₃, p₄) of a
  multi-edge u₁v₁ with p₁, p₃ in u₁, and two oriented pairs (p₅, p₆), (p₇, p₈) such that u₁, v₁, v(p₅),
  v(p₆), v(p₇), v(p₈) are six distinct vertices: replace {p₁p₂, p₃p₄, p₅p₆, p₇p₈} with
  {p₁p₅, p₃p₇, p₂p₆, p₄p₈}. The move is valid if the result lies in Ω.
  - *Type* = (multiplicity of u₁v₁; multiplicity class of each of the two further pairs). Type "main" means
    multiplicity 2 and both further pairs single.
- *Counts.* For a pairing x and a type τ, f_τ(x) is the number of valid moves of type τ from x. For a
  pairing y, the *inverse anchors* of y are the pairs (x, S) with S a valid move from x to y. Each anchor
  determines x and τ.

### I.3 Weighted acceptance

- *Parameters.* For every stratum σ and type τ: numbers UB_τ(σ) ≥ max_{x∈σ} f_τ(x) and ρ_τ(σ) ≥ 0 with
  Σ_τ ρ_τ(σ) ≤ 1. For every stratum: h(σ) > 0 and L(σ) ≥ 0. Write w(S) := ρ_τ(σ(x))/UB_τ(σ(x)) for a move
  S of type τ out of x.
- *Inflow.* For a pairing y, W(y) := Σ_{anchors (x,S) of y} h(σ(x))·w(S).
- *Validity conditions.*
  - (V1) h(σ) = m(σ) + L(σ) for every σ, where m(σ) := N_P⁻¹·[σ ⊆ 𝒜] is the initial mass per state and
    N_P = (M − 1)!! is the number of pairings. (Step 1 draws a uniform pairing and restarts if it is not
    in 𝒜.)
  - (V2) L(σ) ≤ min_{y∈σ} W(y) for every σ.

**Algorithm REG″(n, d; parameters).**
1. Draw a uniform pairing x. If x ∉ 𝒜, restart.
2. Repeat:
   - If x ∈ Ω₀: output x with probability h_min(Ω₀)/h(Ω₀) (= 1, since Ω₀ is one stratum), and stop.
   - Otherwise choose type τ with probability ρ_τ(σ(x)). With the remaining probability 1 − Σρ, restart.
   - Choose a uniform valid move S of type τ from x (if f_τ(x) = 0, restart). Then restart with probability
     1 − f_τ(x)/UB_τ(σ(x)).
   - Let y be the result. Compute W(y) by enumerating its inverse anchors. Accept with probability
     L(σ(y))/W(y); otherwise restart. If accepted, set x := y.

### I.4 Exactness

**Theorem I (exactness).** If (V1) and (V2) hold, and one attempt of REG″ terminates almost surely, then one
attempt outputs each simple pairing with the same probability h(Ω₀). Hence, conditional on success, and
therefore for the restarting algorithm, the output is exactly uniform on Ω₀. The success probability per
attempt is |Ω₀|·h(Ω₀).

*Proof.*
- *The visit equation.* Within one attempt, let V(y) be the expected number of visits to y, counting the
  initial draw. Let m̃(y) := N_P⁻¹·[y ∈ 𝒜] be the probability that the initial draw is y, and Q the
  substochastic kernel of one step (all rejections removed). Then V = m̃ + VQ, and this is the unique
  solution because termination is almost sure (Q is transient).
- *The candidate solution.* Let h̃(y) := h(σ(y)). A step from x performs a specific move S of type τ with
  probability ρ_τ·(1/f_τ(x))·(f_τ(x)/UB_τ) = w(S), and then accepts with probability L(σ(y))/W(y). So, if
  W(y) > 0,
  (h̃Q)(y) = Σ_{(x,S) anchor of y} h̃(x)·w(S)·L(σ(y))/W(y) = L(σ(y)).
  If W(y) = 0, then (h̃Q)(y) = 0 = L(σ(y)) by (V2).
- *Conclusion.* So h̃ = m̃ + h̃Q by (V1) and the definition of m, and V = h̃ by uniqueness. Since Ω₀ is
  absorbing (output on first visit), the output probability of y ∈ Ω₀ is V(y) = h(Ω₀), the same for all y. ∎

**Remarks.**
1. *Termination.* In phase L every valid move lowers L by ≥ 1. In phase M, Λ ≤ H and moves either lower Λ or
   (on coincidences) keep it or raise it, within Ω. Termination a.s. follows from Lemma SV′ (Part III),
   or, for exactness alone, from the positive per-step restart probability whenever the parameters make some
   rejection probability positive. Exactness needs only *some* termination guarantee, and Part III gives the
   quantitative one.
2. *Computing parameters.* Any parameters satisfying (V1) and (V2) give exactness. The efficient choice
   (Part II) computes h, L, ρ by the monotone iteration of Lemma WA-iter. Each iterate satisfies (V1) and
   (V2) by monotonicity, with L(σ) = ℓ_σ(h) for an explicit monotone lower bound ℓ_σ(h) ≤ min W.
3. *Checks.* Theorem I is the content of Lemmas WA-cyc and WA-iter (exact_sampling.md §19). It is verified
   exactly on random abstract instances and on the d = 2 pipeline (§49: n = 6, 7, output spread ≤ 3e-15),
   and by the harness tests test_lemma_WA_* and test_route1pp_pipeline_exact_uniformity.

---

## Part II. Counts and parameters

Notation: M is the multiplicity matrix (non-loop), σ_v := Σ_x M_{xv}², N := M∘M, and ℓ_v is the number of loop
pairs at v. For phase M write k_v, t_v, w_v for the numbers of doubles, triples and quadruples at v, so
σ_v = d + 2k_v + 6t_v + 12w_v when ℓ ≡ 0.

### II.1 Forward counts (proofs: inclusion–exclusion over shared vertices)

**(F-multi)** Fix a multi-edge uv of multiplicity μ_{uv} ≥ 2 and one of the 2μ_{uv}(μ_{uv} − 1) ordered,
oriented choices of two of its pairs. Then the number of ordered pairs of oriented pairs (P, Q) avoiding u
and v, with six distinct vertices, is
C(u, v) = A² − Σ_{x∉{u,v}} a_x² + Σ_{x<y; x,y∉{u,v}} (2M_{xy})²,
with A := 2(nd/2 − (2d − M_{uv})) and a_x := 2(d − M_{xu} − M_{xv}).
- *Proof.* There are A oriented pairs avoiding u and v, and a_x of them meet x. Ordered pairs (P, Q) sharing
  a vertex number Σ_x a_x² minus the pairs sharing both endpoints, which are counted twice; on {x, y} there
  are (2M_{xy})² of the latter. ∎
- *Checks:* experiments/f_free_check.py (μ = 2), f_triple_check.py (μ = 3), f_multi_check.py (μ = 4).

**(F-main, F-jump)** These are the same as (F-multi), with P and Q restricted to classes:
- (single, single): A_s := 2(nd/2 − 2j − 3t − 4w − s_u − s_v) replaces A, with
  a_x := 2(s_x − S_{xu} − S_{xv}), where s_x is the single degree and S the single-edge indicator. The
  share-both term is 2A_s. (§32; f_main_check.py.)
- (double-half, single), ordered both ways: 2[D_s A_s − Σ_x a^D_x a^S_x] with D_s = 4(j − k_u − k_v + 1) and
  a^D_x = 4(k_x − Dbl_{xu} − Dbl_{xv}). (§34; f_jump_check.py.)

**(F-loop)** For phase L the count is f = Σ_v 2ℓ_v·[A_L² − Σ_{x≠v} a_x² + Σ_{x<y; x,y≠v} (2M_{xy})²], with
A_L = 2(N₁ − (d − 2ℓ_v)), N₁ = nd/2 − L, and a_x = 2(d − 2ℓ_x − M_{xv}). (§37; f_loop_check.py.)

**Freeness (used in IV).** Each forward count equals a function of the stratum's statistics plus local terms
at the chosen multi-edge or loop, of size O(d²) per unit. That is a relative variation O(1/(n²d)) within a
stratum: see §27, §32, §34 and §52, with K replaced by d/2 (§58.1 (3)).

### II.2 Inverse counts

**(B-range″, exact)** For a phase-M target y (no loops, M ≤ 4), with F := Σ_v (d² − σ_v), the number of
completed anchors (all types) is
B(y) = F² − 9Σ_x (d² − σ_x)² + 2Σ_{u,v} M_{uv}(d − M_{uv})[4M_{uv}(d − M_{uv}) + 2(M²)_{uv}]
     + Σ_{u≠w} (M²)_{uw}[4M_{uw}(d − M_{uw}) + 2(M²)_{uw}]
     − 2[Σ_v (σ_v² − Σ_u M_{uv}⁴) + Σ_{u≠w} M_{uw}((NM)_{uw} + (MN)_{uw})].
- *Proof.* Weighted inclusion–exclusion over the vertices of P₁ = (u, v, w):
  - the weighted 2-paths through x number 3(d² − σ_x);
  - pairs of P₁'s vertices are shared with weight 4M_{xy}(d − M_{xy}) + 2(M²)_{xy};
  - the triple overlap has weight 2(M_{uv}M_{vw} + M_{uv}M_{uw} + M_{uw}M_{vw}).

  Sum over P₁ with weights M_{uv}M_{vw}. ∎ (§51; b_range_general.py.)
- *Variation.* Within a stratum (j, t, w), max B − min B ≤ 10m·nd³ + 4m²nd² + 9·nd², where the last term
  bounds the q′ variation. *Proof:* §51 for the G-part, and §57 (a) for q′.

**(B-loop, exact)** For a phase-L target, B_L = 2N₁F_L − [t₁ − 2(t₂ + t₃)], with the terms of §38. Its
variation within a stratum (L, D₂) is relative O(1/(nd)), plus an O(1/d) dependence on j within the cap
(§57 (b)). (b_loop_check.py.)

**Sub-counts used for the under-weighted and mismatched classes (exact formulas).**
- *Loop-jump anchors:* N_LJ = Σ_{x,v} M_{xv}(s_x − M_{xv})(s_v − M_{xv}) − tr M³ (§53; nlj_check.py).
- *Triple-source anchors, simple part:* N_T = Σ_{ordered edges} [((d−1)(d−2))² − 4c(d−2)² + 2c(c − 1)]
  (§45; nt_check.py). The multigraph bounds (NT′) are in §54 and §58.1 (1).
- *C-anchors:* N_C = B(M) − B_s(G_s), with B_s the non-regular formula of §33 (nc_check.py).
- *RP anchors:* the anchors with M_{u₂v₂} = 2 in the target (§59).

### II.3 Parameters

- *UB_τ(σ):* the closed form of II.1, maximised over the stratum. This is computable: the local terms are
  bounded explicitly, so UB_τ(σ) := (profile value) + (explicit local bound).
- *ℓ_σ(h), the lower bound on min W:* c_σ·B_lo(σ) for the equal-weight part, plus r·(explicit lower bounds)
  for the under-weighted classes. Here B_lo(σ) := Φ(σ at worst q′) − (variation bound). (For the C-anchors,
  the mismatched weights enter with their sign; see IV.)
- *Phase-M rates.*
  - Main and jump: by Lemma BR on each (t, w)-slice. Virtual sizes σ_s and κ_s := R_s/(1 + κ_{s+1}) turn the
    per-state balance m + c_sB_lo(s) = c_{s−1}UB_m(s) + c_{s−2}UB_J(s) into the level model. Its nonnegative
    solution comes from the cut recurrence (§36), which is valid when (★) holds: σ_s/σ_{s−1} ≥ κ_{s−2} for
    all s ≤ H. That is verified with explicit constants for H = nd/24 (§56).
  - Multi-part and RP types: their per-anchor weight is w_T(σ) ∈ [0, c_target] (so r = w_T/c ≤ 1). It enters
    the per-state balance of the source slice as an extra outflow:
    m + c_sB_lo(s) = c_{s−1}UB_m(s) + c_{s−2}UB_J(s) + w_T(s)·UB_T(s).
    Equivalently, Lemma BR is run on the slice with masses m′_s = m − w_T(s)UB_T(s). Choose w_T(s) as large as
    possible in [0, c_target] subject to the slice's BR solution remaining nonnegative. This is feasible
    because w_T ≡ 0 gives BR with m′ = m ≥ 0, and the feasible set is an interval, by monotonicity of the
    cut recurrence in the masses. The rates then sum to exactly 1, so there is no rate-slack loss, and
    the under-weighting r < 1 that results (e.g. in the starved end region of §42) is costed by Lemma UW in
    IV.
- *Phase-L rates.* Main rate c_{L−1}UB_m/h_L, and loop-jump rate capped at c_{L−2}UB_J/h_L (§48).
- *Computation.* All parameters are computed top-down in Λ (or in L) with one pass of the monotone iteration
  per slice. There are O(H³) strata, each costing poly(n) arithmetic, so the total is poly(n).

**Lemma II (validity).** The parameters of II.3 satisfy (V1) and (V2) of Part I.
- *Proof.* (V1) holds by construction: h(σ) := m(σ) + ℓ_σ(h).
- (V2): ℓ_σ(h) ≤ min_y W(y), because every anchor class enters ℓ_σ either with exactly its weight times a
  lower bound on its count (equal-weight and under-weighted classes), or, for the over-weighted C-anchors,
  with weight c (≤ the actual weight) times a lower bound on its count. Nonnegativity of the rates is Lemma
  BR under (★). ∎

## Part III. Running time per attempt

**Lemma III.1 (phase L).** Every valid phase-L move lowers L by ≥ 1, because its new pairs join distinct
vertices and so create no loop. So phase L lasts ≤ L₀ ≤ nd/2 moves, and E[L₀] ≤ (d − 1)/2 + o(1) under the
configuration model.

**Lemma III.2 (phase M drift; Lemma SV′, §58.3).** For d ≤ n/64 and every phase-M state x, conditional on a
move being performed, E[Λ(next) − Λ(x)] ≤ −1/2.
*Proof.*
- A move removes either one double (ΔΛ = −1) or two pairs of a triple or quadruple (ΔΛ ≤ −2), and also
  removes jump halves (−1 each). Each new edge that coincides with an existing edge raises Λ by exactly 1.
- *Main moves.* The further pairs are uniform in a class of size ≥ A_s ≥ (3/4)nd − O(d), and a given new
  edge coincides only if a uniformly chosen endpoint lies in a fixed neighbourhood of size ≤ d. So each of
  the 4 new edges coincides with probability ≤ d²/(A_s − 4d) ≤ 2d/n·(1 + o(1)).
- *Jump moves.* The rate satisfies ρ_J ≤ (2 + 2μ/(s − 1))·8(s − 1)/A₀·(1 + o(1)).
  - If ρ_J ≤ 1/8, then X ≤ 4 costs ≤ 3/8 in E[ΔΛ].
  - If ρ_J > 1/8, then s ≥ nd/400, and the double-half class has size ≥ 4(j − d) ≥ nd/100. So each coincidence
    probability is ≤ d·(d/2)·2/(nd/100) = 100d/n, and E[X | jump] ≤ 1/2.
- *Multi-part moves:* as main moves, with ΔΛ ≤ −2.
- *Combining:* E[ΔΛ] ≤ −1 + 8d/n(1 + o(1)) + 3/8 ≤ −1/2. ∎

**Corollary III.3.** By the additive drift theorem (He & Yao 2001, "Drift analysis and average time complexity of evolutionary algorithms", Artificial Intelligence 127), with rejection
treated as absorption at Λ = 0, the expected number of phase-M moves per attempt is ≤ 2E[Λ₀] ≤ (1 + o(1))d²/2.

**Lemma III.4 (cost per move).**
- One move enumerates the inverse anchors of the target to compute W(y): at most B(y) ≤ (nd²)² terms, each
  needing O(1) statistics of a source. The source's stratum is obtained by updating (j, t, w, L) locally.
- The forward choice, a uniform valid move of a type, costs O(nd) by rejection from the explicit
  product-form proposal; f_τ(x) is computed by the closed forms of II.1 in O(nd + d²).
- Parameters are precomputed in poly(n) time (II.3).

So the expected time per attempt is O((d²/2 + d)·n²d⁴) = poly(n).

## Part IV. Success probability per attempt

**IV.1 Lumping and Jensen (Lemma COMB′, §56).** Because V is constant on strata (Theorem I), the mass flow
lumps to a killed Markov chain on strata. At stratum s it is killed with probability
ε_s := 1 − L(s)/E_{unif(s)}W (b side) and φ_s := 1 − E_{unif(s)}f/UB (f side). Hence
P(success per attempt) ≥ P(𝒜)·exp(−(1 + o(1))·Σ_s (ε_s + φ_s)·V_s),
where V_s is the expected number of lumped visits. At most 2 visits per Λ-level occur (moves that stay on or
rise a level have probability ≤ 8d/n + O(d/n)), and phase-L levels are strictly decreasing.

**IV.2 The b-side loss at a level ℓ (phase M).** Decompose W(y) by anchor class, using Lemma UW (§43): an
under-weighted class (r ≤ 1) costs (1 − r)(max N − E N)/min B, and an over-weighted class costs
(r − 1)(E N − min N)/min B.
1. *Equal-weight part:* (max B − min B)/min B ≤ (10m + o(1))/(nd) (Lemma B-range″, m = 4).
2. *C-anchors (created coincidences, over-weighted by r_ℓ ≤ 2 + 2μ/ℓ; §55 (c)):*
   (2 + 2μ/ℓ)·(10(m + 1)nd³ + 80ℓd³)/(n²d⁴)·(1 + o(1)) (Lemma NC*, with k ≤ d/2, §58.1).
3. *Multi-part anchors (under-weighted).*
   - Overlap part: ≤ (24d² + 12)·E[Tri]/min B ≤ 4d/n²·(1 + o(1)), by Lemma NT and Lemma TRI
     (E[Tri] ≤ d³/6(1 + o(1)) + Λd).
   - Profile part: ≤ 4g·ℓ/(n²d²) with g = 2(m + 2)(m + 1) (§58.1 (1)).
4. *RP anchors (under-weighted):* ≤ m²ℓ/(n²d²) + 8m⁴ℓ/n³ per level, by Lemma CODEG (§67 line by line; the
   earlier ℓd/n³ form of §59 was an overestimate by a factor d).
5. *Cap-boundary anchors* (sources with a 5-fold edge, or Λ > H): a function of (t, w) up to local terms
   (§59), or confined to levels of negligible mass. Their cost is ≤ the RP bound.

**IV.3 The f-side loss.** φ_s ≤ 100/n² (II.1 freeness, with local terms ≤ C·d² per unit).

**IV.4 Phase L.** The per-step loss is ≤ (4 + 2 + 1)/(nd) (Lemmas B-loop, N-LJ, F-loop), plus a one-time
j-variation factor ≤ e^{−1/12} (§57 (b)), over ≤ L₀ steps.

**IV.5 Initial set.** P(𝒜) ≥ 1/2 (Lemma INIT′: first moments for triple loops, d³/(48n²), and 5-fold
edges, d⁵/(240n³); Markov for Λ₀ ≤ nd/24).

**Theorem IV (success).** Fix δ > 0 and let d ≤ n^{3/5−δ}. Then P(success per attempt) ≥ c(δ) > 0 for all
large n.
*Proof.* Sum IV.2–IV.4 over the levels ℓ ≤ μ + 10√μ with ≤ 2 visits each. Levels above that carry mass
≤ P(Λ₀ > μ + 10√μ) = o(1), by Chebyshev on Λ₀. A second-moment bound for Λ₀ is standard; alternatively,
replace the cut by Markov at the cost of a constant factor in the level range, which only changes
constants.
- Σ_ℓ (10m)/(nd) = O(μ/(nd)) = O(d/n).
- Σ_ℓ (2 + 2μ/ℓ)(10(m + 1))/(nd) = O(μ log μ/(nd)) = O(d log n/n).
- Σ_ℓ (2μ/ℓ)·80ℓ/(n²d) = O(μ²/(n²d)) = O(d³/n²).
- Σ_ℓ 4d/n² = O(d³/n²).
- Σ_ℓ ℓ/(n²d²) = O(d²/n²).
- Σ_ℓ ℓ/n³ = O(d⁴/n³) (RP, corrected in §67).
- Σ_ℓ 100/n² = O(d²/n²).
- Phase L contributes O(1/n) + 1/12.

For d ≤ n^{3/5−δ} every sum is O(1). The binding constraint is P(𝒜), through the 5-fold-edge first moment
d⁵/(240n³). The efficiency sums are O(1) up to n^{2/3}, and extending to cap m = 5 is §69 (PC-c′). Explicit evaluation: results/
pcc_constants.txt (§59). ∎

**Corollary (Theorem PC-c, sketch).** For d ≤ n^{3/5−δ}, REG″ is an exactly uniform sampler (Theorem I with
Lemma II) with expected running time O(poly(n)/c(δ)) (Part III and Theorem IV).

## Status and caveats (honest)

- Parts I–IV now form a complete chain. Parts I–II are written at full rigour, and the counts are
  machine-checked.
- Part IV relies on bounds written term by term at "crude explicit constant" rigour: NC* (b), NT′ for
  multigraph targets, RP's overlap expansion, and the visits-per-level argument. One second-moment
  statement (Chebyshev for Λ₀) is cited as standard.
- Three review passes each found and fixed an issue: the jump drift, the cap boundary, and RP's form.
- No independent verification has been done. Exact uniformity is verified only at d = 2 (n ≤ 7).
- **Therefore PC-c is presented as a complete proof sketch, not as an established theorem.** The best result
  I claim as proved remains PC-b (pc_b_theorem.md).
