# Theorem PC-c‴: constructive exact sampling for d ≤ n^{3/5−δ} (consolidated proof, in progress)

**Status (iteration 124).** Part I (the algorithm, now design G) and Part II (exactness) are written. Parts III–V
(counts, efficiency, theorem) are next. Every lemma is to appear in final form with its proof or a precise citation into exact_sampling.md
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

### I.5 Computing the parameters (design G: rates first, then densities by max-iteration)

*(Iteration 124. This replaces the first version, assume, solve, verify. That version was exact, but its assumed
weights cost (1 − ŵ/w)·share per step, which is unbounded past √n. See exact_sampling.md §110.)*

*Stage 1: rates.*
- For each slice ξ = (t, w, q, Tri), solve the **self-model**. This is Lemma BR in D1 form on the levels of ξ, using
  explicit count formulas (Part III) and own-slice weights for every class:
  m + c^ξ_sB₀,lo(s, ξ) = c^ξ_{s−1}(UB_m − N₁,lo)(s, ξ) + c^ξ_{s−2}(UB_J − N₂,lo)(s, ξ) + w_T(s, ξ)UB_T(s, ξ) − ι^ξ(s).
  Here w_T(s, ξ) := min(c^ξ_{s−2}, the largest value keeping the BR masses ≥ 0), and ι^ξ(s) is the multi-part inflow at
  the slice's own weight.
- From its outflows set ρ_main(σ) ∝ c^ξ_{s−1}UB_m(σ), ρ_jump(σ) ∝ c^ξ_{s−2}UB_J(σ) and ρ_T(σ) ∝ w_T(σ)UB_T(σ), normalised
  to Σ_τρ_τ(σ) = 1 − η with η := n^{−4}. The slack η is a deliberate per-step restart probability: it makes
  termination trivial and costs o(1).
- If any self-model quantity in slice ξ is negative, use the fallback ρ_main ≡ 1 on that slice. Exactness does not
  depend on the rates.
- Phase L: the rates of pc_c_full.md II.3 (main and loop-jump), normalised the same way.

*Stage 2: densities (Lemma WA-max).*
- Start with L ≡ 0 and h ≡ m. Sweep the strata top-down in (L, Λ), and within a level in any fixed order. At each
  stratum σ set
  L(σ) := max(L(σ), ℓ(h)(σ)),  h(σ) := m + L(σ).
- Perform I := n² sweeps. Any I ≥ 1 is exact; I only affects efficiency.
- Here ℓ(h)(σ) is the explicit lower bound defined next. It satisfies (VB): ℓ(h)(σ) ≤ min_{y∈σ}W_h(y) for **every** h ≥ 0.

*The lower bound ℓ (phase M; target σ at level s).*
- Anchor classes are κ = (source stratum σ′, type τ, coincidence count k). Every anchor of κ carries
  w_κ(h) := h(σ′)ρ_τ(σ′)/UB_τ(σ′).
- *Main group* (types main and jump, k = 0, source in the same (t, w)).
  - Each anchor a has Δ_a := q(σ′) − q(σ) ≥ 0. Put w^τ_Δ(h) := min{w_κ(h) : κ of type τ with that Δ and
    |Tri(σ′) − Tri(σ)| ≤ 7d}, and φ_Δ := min(w^M_Δ, w^J_Δ).
  - Then ℓ_main(h)(σ) := max_{α,β≥0: α−βΔ≤φ_Δ ∀Δ≤Δ_max}[α·B₀,lo(σ) − β·D_hi(σ)] + Σ_{τ∈{M,J}}min_Δ(w^τ_Δ − φ_Δ)·N_τ,lo(σ).
  - B₀,lo, N_τ,lo are proved lower bounds and D_hi a proved upper bound on D(y) := Σ_aΔ_a (Part III), and Δ_max := 4m·d
    bounds Δ.
  - *Validity:* every anchor a of type τ has w_a ≥ w^τ_{Δ_a} = φ_{Δ_a} + (w^τ_{Δ_a} − φ_{Δ_a}) ≥ (α − βΔ_a) + min_Δ(w^τ_Δ − φ_Δ).
    Summing over anchors and inserting the count bounds (with α, β ≥ 0) gives Σ_a w_a ≥ ℓ_main(h)(σ).
- *Every other class* — k = 1, 2 (main and jump), multi-part, RP, cap-boundary, upward coincidence — enters as
  Σ_Δ[min_{κ∈group(Δ)} w_κ(h)]·N_{group(Δ),lo}(σ), split by Δ (and by type and k). Classes with k ≥ 3 are omitted, and
  so are classes whose count lower bound is 0.
- ℓ(h)(σ) := ℓ_main(h)(σ) + (the other classes). By construction ℓ(h)(σ) ≤ min_{y∈σ}W_h(y) for every h, given the count
  bounds of Part III.
- *Phase L:* ℓ(h)(σ) := Σ_{classes}[min source weight]·(count lower bound), with classes main and loop-jump (Lemma LP's
  form).

*Cost of the computation.*
- Strata: poly(n) (Tri ≤ nd²/6, q ≤ nd², j, t, w ≤ nd/24).
- Each evaluation of ℓ(h)(σ) is poly(n): poly(n) source strata, the count formulas, and a 2-variable LP.
- Stage 1 is one BR solve per slice. Total: poly(n).

---

## Part II. Exactness

**Lemma WA-max.** Let the rates satisfy Σ_τρ_τ ≤ 1 and UB_τ(σ) ≥ max_{x∈σ}f_τ(x), and let ℓ satisfy (VB). After any finite
number of updates of Stage 2, (h, L) satisfies (V1) h = m + L and (V2) L(σ) ≤ min_{y∈σ}W_h(y) for every σ.
- *Proof.* (V1) holds by construction. For (V2) the invariant is L(σ′) ≤ min_{y∈σ′}W_h(y) for all σ′. It holds at the
  start, since L ≡ 0.
  - An update of σ only raises h(σ). Each W_h(y) is a nonnegative combination of the values h(·), so it does not
    decrease. Hence the invariant persists for every σ′ ≠ σ.
  - For σ itself, the new L(σ) is either the old one (≤ min W_{h_old} ≤ min W_{h_new}) or ℓ(h_old)(σ), which is
    ≤ min W_{h_old} ≤ min W_{h_new} by (VB). ∎

**Theorem II (exactness; every n and d).** With the parameters of I.5, one attempt of REG‴ terminates almost surely, and
each simple pairing is output with the same probability h(Ω₀) per attempt. Hence the restarting algorithm outputs an
**exactly uniform** d-regular graph.
- *Proof.*
  1. *(V1) and (V2).* These hold by Lemma WA-max, with (VB) from the count bounds of Part III and UB ≥ f from the
     forward bounds of Part III.
  2. *Termination.* Stage 1 normalises the rates to Σ_τρ_τ(σ) = 1 − η with η := n^{−4} (I.5). So every step of every
     non-output state restarts with probability ≥ η, the substochastic kernel satisfies ‖Q‖_∞ ≤ 1 − η, and an attempt
     ends a.s. after at most Geometric(η) steps. Hence V = m̃ + VQ has the unique solution V = h̃ (Theorem I of
     pc_c_full.md, WA-cyc). (The slack η costs ≤ η·E[#steps] = o(1) in success probability; Lemma SV′ gives the actual
     length ≈ d²/2 for d ≤ n/408.)
  3. *Conclusion.* Theorem I (pc_c_full.md I.4): with (V1) and (V2), the expected visits are V = h̃. Ω₀ is absorbing and
     output on first visit, so each simple pairing is output with probability h(Ω₀). Each graph has (d!)ⁿ pairings. ∎

**Remarks.**
- *What exactness uses:*
  - Theorem I (WA-cyc);
  - Lemma WA-max;
  - the deterministic count bounds of Part III: N_lo ≤ N, D_hi ≥ D, UB ≥ f, and the Tri-window |ΔTri| ≤ 7d.
- *What it does not use:* any asymptotic estimate; any property of the rates beyond Σρ ≤ 1; nonnegativity of the
  self-model; convergence of stage 2. So exactness is **constructive** for every n and d.
- *Exact check.* experiments/design_g_exact.py runs the d = 2 pipeline with strata (L, j, #components), so that
  flows cross strata within a level. It uses random rates (including Σρ = 0.9), four different lower bounds ℓ
  (per class; per type at the min weight; a single global min; split-merge), and 1, 3 or 30 sweeps. The output is
  exactly uniform in every combination (results/design_g_exact.txt).

---

## Part III. Counts (inventory; proofs to be written one lemma at a time)

Exactness uses only the inequalities marked **(X)**. Efficiency also uses the size of each variation bound V.

| # | Statement | Role | Source | Status |
|---|---|---|---|---|
| III.1 | UB_τ(σ) ≥ max_{x∈σ}f_τ(x) for τ ∈ {main, jump, triple-part, quadruple-part, loop, loop-jump}: exact closed forms F-multi, F-main, F-jump, F-loop plus explicit local-term bounds | (X); f-side loss | pc_c_full.md II.1; §27, §32, §34, §37, §52 | formulas machine-checked; local bounds to write |
| III.2 | B(y) exact (all completed anchors), and B_lo(σ) ≤ B(y) ≤ B_hi(σ) with B_hi − B_lo ≤ 10m·nd³ + 4m²nd² + 9nd² | (X); class-1 loss | B-range″ (§51), §57(a) | formula machine-checked; variation bound to recheck with q, Tri fixed |
| III.3 | Tri window: a move changes Tri by at most 7d | (X) | I.5 | proved in I.5 |
| III.4 | k = 1 anchors: N₁,lo ≤ N₁(y) ≤ N₁,hi, with N₁,hi − N₁,lo ≤ C·d³(q + ℓ + (t + w)d) + (Tri-terms) | (X); class 2 | NC* (§55, §68), C2-var method | to write (as C2-var) |
| III.5 | k = 2 anchors: N₂,lo, N₂,hi (Lemma C2-var (a)–(c), two-sided) | (X); class 3 | route1ppp_audit.md | proved one-sided (lower); upper side is F₂ |
| III.6 | k ≥ 3 anchors: N_{≥3} ≤ N_{≥3,hi} (crude) | (X) via B₀,lo; class 4 | — | to write (crude) |
| III.7 | Jump anchors: N_J(y) ≤ N_J,hi(σ) (crude, ≈ 2nd⁵ + local) | (X) for N_M,lo = B₀,lo − N_J,hi | — | to write (crude) |
| III.8 | Multi-part anchors (triple-, quadruple-part): N_T(y) exact simple part, with multigraph bounds; two-sided in σ with Tri fixed | (X); classes 5, 6 | §45, NT′ (§54, §68) | simple part machine-checked; codegree moment lemma pending |
| III.9 | Upward coincidence anchors (a double becomes a triple): two-sided bounds | (X); class 7 | — | to write |
| III.10 | RP and cap-boundary anchors: upper bounds | (X) via B₀,lo; classes 8, 9 | §59, §67 | to recheck |
| III.11 | D-bounds: D_G(y) := Σ_{a∈G}Δ_a ≤ D_{G,hi}(σ) for each group G that uses the affine minorant | (X) | R1-c identity (§62) | identity machine-checked; residual bound to write |
| III.12 | B₀,lo := B_lo − N_{≥1,hi} − N_multi,hi − N_RP,hi − N_capb,hi | (X) | III.2–III.10 | assembly |
| III.13 | Phase L: B-loop exact, N-LJ exact, F-loop exact; two-sided bounds in (L, D₂) | (X); phase-L loss | §37, §38, §53 | verified (ledger items 4–7) |

*Principle for the write-up.* Every (X) inequality must hold for every y in the stratum, with a proof. Crude constants
are acceptable for exactness, since only efficiency depends on their size. Each lemma gets a machine check on random
multigraphs (exact anchor enumeration at small n), like the existing *_check.py scripts.

## Part IV. Efficiency of design G (plan; G1–G4)

**IV.0 Loss accounting (exact; COMB).** V is constant on strata, so the lumped killed chain applies (pc_c_full.md
IV.1; ledger item 14). Its b-side kill rate at σ is ε(σ) = 1 − ℓ(h)(σ)/E_{unif(σ)}W_h, and its f-side kill rate is
φ(σ) = η + Σ_τρ_τ(1 − E f_τ/UB_τ). By Jensen, P(success) ≥ P(𝒜)·exp(−(1 + o(1))E[Σ_steps(ε + φ)]). Only the *gaps*
between ℓ and the actual inflow count; the absolute level of h does not.

**IV.1 Decomposition of ε(σ).** By the construction of ℓ (I.5), E W − ℓ is at most the sum of:
- (a) the minorant gap in each group: Σ_a[w(Δ_a) − (α − βΔ_a)] ≈ ½s²·Σ_a(Δ_a − Δ̄)²;
- (b) the window spread within each Δ-group (sources with |ΔTri| ≤ 7d): (max − min of w)·N;
- (c) the count variations: w·(E N − N_lo) per group, and β(D_hi − E D);
- (d) the main/jump split: |w^J − w^M|·(the heavier type's E N − N_lo);
- (e) omitted classes: their full inflow (k ≥ 3, and any class whose lower bound is 0).

**IV.2 (G1) Self-model slopes.** For the BR solutions c^ξ_s of Stage 1:
- |Δ_q ln c^ξ_s| ≤ s_q(s) := (4 + o(1))ln(eμ/s)/n (R1-b: §63, §65, §66);
- |Δ_Tri ln c^ξ_s| ≤ s_T := C/(n²d) (class 1b);
- second differences ≤ s_q(s)·O(1/(nd²) + 1/s).

**IV.3 (G2) Fixed-point comparison.** Put R(σ) := h(σ)/h^self(σ). Every per-anchor weight equals (1 − η)R(source)·(the
self-model weight). Claims:
- (i) ln R(σ) − ln R(sources of σ) = −s_q·Δ̄(σ) − η + O(per-step gaps). Hence the main and jump weights into a common
  target differ by a factor 1 + O(s_qΔ̄) = 1 + O(d² log n/n²).
- (ii) |Δ_q ln R| = O(Σ_levels s_q/(nd²)) and |Δ_Tri ln R| = O(1/(n²d)). So spreads inside Δ-groups and Tri windows are
  O(d log n/n²) per step.
- *Proof plan:* top-down induction on levels. Write R(σ) = [m + ℓ(h)(σ)]/[m + L^self(σ)], expand ℓ group by group, and use
  (G1) together with the smoothness of the explicit count formulas.
- The drift of R itself is **not** a loss. Both W and ℓ contain it, so it cancels in ε.

**IV.4 (G3) Class costs.** As in route1ppp_audit.md, with every class at its true weight. That removes the
assumption losses of the first design. In addition:
- (a) ≈ 8 ln²(μ/s)·d²/n³ per step;
- (d) ≈ (d² log n/n²)·(2d/n) per step;
- (b) ≈ O(d log n/n²) per step.
Over ≤ d² steps these total O(d⁴ log² n/n³ + d⁵ log n/n³ + d³ log n/n²) = o(1) for d ≤ n^{3/5−δ}.

**IV.5 (G4) Summation.** COMB′ (≤ 2 visits per level), VIS-t, VIS-q, VIS-Tri, INIT (m = 4), and phase L.

## Part V. Theorem and dependencies (to be written)
