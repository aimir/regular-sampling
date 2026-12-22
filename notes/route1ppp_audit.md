# Route 1‴: class-by-class audit (iteration 121)

**Purpose.** Route 1″ (PC-c/PC-c′) fails at √n as designed (exact_sampling.md §109): the over-weighted triple-part
class, with relative variation ≈ 4/d, dominates the starved chain. Route 1‴ adds the triangle statistic to the
strata. Before writing lemmas, this audit lists **every** anchor class. For each it records:
- the weight regime;
- its share of W;
- its relative variation within a stratum;
- its total cost over a run.
The aim is that any further obstruction surfaces now. Estimates are leading order. "Lemma needed" marks what must be
proved.

## Setting

- *Cap and design.* Multiplicity cap m = 4. Design D1: anchors with k ≤ 2 created coincidences carry their true weights
  c_{ℓ−k}, those with k ≥ 3 are omitted from L, and circular weight dependencies are handled by assume-and-verify. So
  exactness is constructive (pc_c_prime_check.md).
- *Phase-M strata.* σ = (j, t, w, q, Tri), where q = Σ_vC(k_v, 2) and Tri = Σ_{edges uv of the underlying simple graph}c_{uv}/3.
- *Order.* Levels are Λ = j + 2t + 3w. Slices (t, w, q, Tri) are processed in decreasing (w, t) order. Lemma BR runs per
  slice, and outgoing rates use the source slice's own c.
- *Loss principle (§109).* With L := Σ_κ w_κ·min_σN_κ over classes κ (source stratum × type × k):
  - classes merged at a common weight (main and jump) cost the variation of the merged count;
  - an under-weighted class costs (1 − r)(max N − E N)/B;
  - an over-weighted class costs share·(1 − 1/r)·relvar⁻, with relvar⁻ := (E N − min N)/E N.
  Visits per level are ≤ 2 (COMB′, verified), and E[#phase-M steps] ≤ (1 + o(1))d²/2.

## The classes, phase M (targets at level ℓ)

| # | Class | Weight regime | Share of W | relvar within a σ | Total cost | Status |
|---|---|---|---|---|---|---|
| 1 | main + jump, k = 0 (merged, B_eq) | equal (BR); cross-q and cross-Tri spread ε_× | ≈ 1 | B-range″: ≤ 10m/(nd) | Σ_ℓ ≤ 10m·d/(2n) + spread | B-range″ proved (§51); spread: see 1a, 1b |
| 1a | cross-q spread of class 1 | relative mismatch ≈ (μ/ℓ)·16Δq/(nd²), Δq ≤ d | — | applied to the main/jump split | O(d log n/n) (§61–§68) | R1 (§61–§68): re-verify with D1 weights |
| 1b | cross-Tri spread of class 1 | ∂log c/∂Tri ≈ Σ_levels ∂log B/∂Tri ≈ μ·12d/(n²d⁴) = 3/(n²d); ΔTri ≤ O(d) | — | — | ≤ 3/n² per step | Lemma needed (easy: slope of B in Tri from the B-range″ cycle terms) |
| 2 | k = 1 coincidences (C1) | over-weighted, r ≈ μ/ℓ (below bulk); under-weighted above | ≈ 8d/n | the adjacency correction is a profile function at leading order (Σ_{u∼v}a_u = dΣa); the next order gives 4d²R′₂, so E − min ≈ 32ℓd³ | O(d³/n²) | Lemma needed: E − min of N_{C1} within σ |
| 3 | k = 2 coincidences (C2) | over-weighted, r ≈ (μ/ℓ)² | ≈ 4d²/n² | N₂ ≈ F₂(profile) − 4d²R′₂ − …, so min N₂ sits at **max** R′₂ ≤ 8d(q + ℓ): relvar⁻ ≈ min(1, d/(2ℓ)) | O(d³ log n/n²) (corrected; was ≈ 12d⁵/n³) | Lemma needed: the decomposition with an explicit remainder |
| 4 | k ≥ 3 coincidences | omitted from L | ≈ 32d³/n³ | — (lost) | ≈ 16d⁵/n³ | proved by the omission (mass share) |
| 5 | triple-, quadruple-part, bulk (r ≤ 1) | under-weighted | ≈ 3t/μ | max − E side: ≤ 32gjd³K/(n²d⁴) (§55 NT′) | O(d³/n²) | NT′ (§54, §68): re-verify |
| 6 | triple-part, starved chain (j = 0, forced ρ_T = 1) | over-weighted, r ≈ μ/(3t) | ≈ 1 | **within a Tri-slice**: N_T = (nd/2)d⁴ − 12d²·Tri + 2Σc² + …, Tri fixed, Σc² varies by ≤ 6d·Tri, so ≈ 2/(nd) | ≈ e^{−3}t₀·2/(nd) ≈ d²/(120n²) | Lemma needed: exact N_T in terms of (Tri, Σc², …) within σ |
| 7 | upward coincidence classes (create a triple or quadruple; against the slice order) | assume-and-verify at e^{−2}c | ≈ 8j/n² | as class 2 | as class 2 | Lemma SC (proved); verification mechanism (specified) |
| 8 | RP anchors (§59, §67) | under-weighted | small | — | O(d⁴/n³) | §67: re-verify |
| 9 | cap-boundary anchors (Λ > H, or a 5-fold edge) | under-weighted | small | — | ≤ RP bound | §59: re-verify |
| 10 | Tri-cap boundary | **none**: Tri is a coordinate with no cap | — | — | — | — |

## Other components

| Component | Estimate | Status |
|---|---|---|
| f-side (UB vs f, freeness) | φ ≤ 100/n² per step | F-main, F-jump, F-multi: exact formulas, machine-checked; the bound is to re-verify |
| Phase L | O(1/n) + 1/12 | verified (ledger items 4–7) |
| INIT (m = 4) | d³/(48n²) + d⁵/(240n³) + 6d/n | verified (ledger item 3) |
| (★) under D1 | margin 5.3 vs 4.74, d ≥ 39 | verified |
| SV′ drift, COMB′ | drift −1/2, ≤ 2 visits per level | verified (with fixes) |
| Exactness | WA-cyc, WA-iter, D1, assume-and-verify | verified; constructive |
| Strata count | Tri ≤ nd²/6, so poly(n) strata | trivial |

## New risks specific to Tri-slicing (checked here)

- *R-a: does Tri-slicing break the decoupling of BR per slice?* No. Each source slice uses its own c for its outgoing
  rates, as R1 does for q. Targets receive from several slices, and the cross-slice spread is class 1b (negligible).
- *R-b: do atypical Tri-slices matter?*
  - Losses are weighted by visits. A slice with atypical Tri carries the mass that the lumped chain sends there, and
    that is small: under the configuration model Tri₀ is concentrated, and moves change Tri by O(d²/n) on average.
  - The per-slice relvars above are uniform in Tri up to Tri ≤ d³ log n. Beyond that, relvar⁻ of class 6 is ≈ 6d·Tri/(nd⁵),
    still o(1/d) unless Tri ≫ nd³/… .
  - **Lemma needed (mass in atypical Tri-slices):** P(the run visits Tri > d³ log n) = o(1).
- *R-c: does slicing by Tri make B_eq's minimum worse?* No. The minimum is now over a subset of the old stratum, so
  every relvar can only shrink.

## Verdict

- No new obstruction appears at leading order.
- *Correction (iteration 122).* Classes 2 and 3 were first costed with E R′₂ − min R′₂. But N_{C1} and N_{C2} *decrease*
  in R′₂, so their minimum over σ sits at the **maximum** of R′₂. Using R′₂ ≤ d·Σ_ua_u² ≤ 8d(q + ℓ), their costs are
  O(d³/n²) and O(d³ log n/n²): fine up to n^{2/3}/polylog.
- The binding terms are class 4 (k ≥ 3 omitted, ≈ 16d⁵/n³) and the m = 4 cap. Both give **d ≤ n^{3/5−δ}**.
- Route 1‴ is the candidate for a **constructive exact sampler for d ≤ n^{3/5−δ}**.
- *Further upside.* Include k = 3 at its true weight (a third-order term in the BR balance, handled by assume-and-verify)
  and use cap m = 5 (PC-c′'s INIT₅). The horizon would then be n^{2/3}/polylog, provided class 4's relvar⁻ behaves like
  class 3's (≈ min(1, d/(3ℓ))).

**Lemmas needed, in order of risk:**
1. E − min of N_{C2} (class 3): the decomposition N₂ = F₂ − 4d²R′₂ − (remainder), with F₂ a function of
   (Σa, Σa², Σa³, Σa⁴), an explicit remainder bound, and R′₂ ≤ d·Σa². Enumeration check:
   experiments/nc2_variation_check.py (leading term confirmed).
2. N_T's exact form within σ (class 6).
3. E − min of N_{C1} with Tri fixed (class 2).
4. The mass in atypical Tri-slices (R-b).
5. The Tri-slope of B (class 1b).
6. Re-verify R1, NT′, RP and cap-boundary with the D1 weights (classes 1a, 5, 8, 9).

**Caveat.** Two previous horizon claims (n^{3/5}, n^{2/3}) were withdrawn after deeper audits. This audit is the first
one organised by the exact loss principle over *all* classes. It is still leading order, and nothing here is claimed
until the lemmas above are proved.

## Sanity check for class 3 (iteration 121)

experiments/nc2_variation_check.py, results/nc2_variation_check.txt.
- *Setup.* n = 24, d = 5, j = 4 vertex-disjoint doubles (q = 0), created from random d-regular graphs. In "spread"
  placements no two doubles are adjacent; in "adjacent" placements they are joined by single edges.
- *Count.* The one-coincidence-at-each-end subclass of N_{C2} is enumerated exactly.
- *Result.* Mean N_ee is 5032 (spread) and 4072 (adjacent). The difference, −960, matches the leading-order prediction
  −4·Δ(Σ_{u∼v}a_us_ua_vs_v) = −1080.
- *Meaning.* The variation term behind the n^{3/5} horizon estimate exists and has the predicted size. This is a sanity
  check only. The lemma (an exact decomposition with bounds, plus E[R′₂] under the uniform law on a stratum) is
  still to be proved.

## Lemma C2-var (class 3), proved modulo a visited-q bound (iteration 122)

*Notation.* Fix a phase-M target y (no loops, multiplicities ≤ m). For each vertex x let a_x be the number of points of x
in multi-edges and s_x := d − a_x. Put
- A2_x := a_x(a_x − 1),
- A1_x := 2a_xs_x,
- S2_x := s_x(s_x − 1).
These count the ordered pairs of distinct points at x with two, exactly one, or no multi point.

*Statement.* Let N₂(y) be the number of valid inverse main anchors with exactly two created coincidences (validity:
M_{uv} = 0, six distinct vertices, M_{w₁w₂} = M_{w₃w₄} = 0). Let F₂(y) := Σ_{u≠v}[A2_uS2_v + A1_uA1_v + S2_uA2_v] be the
count with the validity conditions dropped. Then:
- (a) N₂ ≤ F₂ and F₂ − N₂ ≤ V(y) := V₀ + V₁ + V₂, where
  - V₀ ≤ 6d³·Σ_xa_x²,
  - V₁ ≤ 8m²d³·Σ_xa_x,
  - V₂ ≤ 8m²d³·Σ_xa_x.
- (b) Write F₂ = Φ(Σa, Σa²) − Ψ(y). Here Φ is a fixed polynomial and Ψ := Σ_x(2A2_xS2_x + A1_x²) − 6d²Σa² (the part not
  fixed by Σa and Σa²) satisfies |Ψ| ≤ 24d·Σa³ + 12Σa⁴ ≤ 36d²·Σa².
- (c) Hence, within a stratum σ = (ℓ, t, w, q, Tri), where Σa = 2(2ℓ + 3t + 4w) is fixed and
  Σa² = 4Σk² + O(t·d + w·d) = 8(q + ℓ) + O((t + w)d):
  **E_σN₂ − min_σN₂ ≤ C_m·d³·(q + ℓ + (t + w)d)**, with C_m = 48 + 16m² + 72/d.

*Proof.*
1. *(a), dropping conditions only removes tuples.* So N₂ ≤ F₂, and the removed tuples are those violating one of the
   conditions. Each family is counted crudely, using A·, S· ≤ d·(points) and the requirement of two multi points:
   - V₀ (u ∼ v): ≤ Σ_{u∼v}[A2_uS2_v + A1_uA1_v + S2_uA2_v] ≤ d²Σ_{u∼v}(a_u² + 4a_ua_v + a_v²) ≤ 6d²·Σ_{u∼v}a_u², using
     2a_ua_v ≤ a_u² + a_v². This equals 6d³Σa², since each u has d neighbours counted with multiplicity.
   - V₁ (a vertex coincidence such as w₁ = w₂): choose the common vertex w and u, v ∈ N(w) (≤ d² choices). The two
     points joining u and v to w give ≤ m² choices. Two of the four points must be multi points, and the multi points
     at u or v number ≤ a_u, a_v. Summing over the ≤ 4 coincidence patterns gives ≤ 4m²·d²·Σ_w(Σ_{u∈N(w)}a_u)·2/d…,
     crudely ≤ 8m²d³Σa.
   - V₂ (w₁ ∼ w₂ or w₃ ∼ w₄): choose the edge w₁w₂ via p₁'s partner and one neighbour (≤ d choices). Then v is fixed up
     to m choices, and the remaining points give ≤ d² choices with two multi points among them. Hence ≤ 8m²d³Σa.
2. *(b).* Expand: ΣA2 = Σa² − Σa, ΣS2 = nd(d − 1) − (2d − 1)Σa + Σa², ΣA1 = 2(dΣa − Σa²). So
   (ΣA2)(ΣS2), (ΣA1)² and ΣA2·ΣS2 are functions of (Σa, Σa²). The diagonal correction is
   Σ_x[2a(a − 1)(d − a)(d − a − 1) + 4a²(d − a)²] = 6d²Σa² + (terms with Σa³, Σa⁴ and lower), with coefficients bounded as
   stated. Then a_x ≤ d gives Σa³ ≤ dΣa² and Σa⁴ ≤ d²Σa².
3. *(c).*
   - E_σF₂ − min_σF₂ ≤ 2·max_σ|Ψ| ≤ 72d²Σa².
   - E_σN₂ − min_σN₂ ≤ (E F₂ − min F₂) + max_σV, since N₂ ≥ F₂ − V. This is
     ≤ 72d²Σa² + 6d³Σa² + 16m²d³Σa.
   - Substitute Σa² ≤ 8(q + ℓ) + O((t + w)d) and Σa = O(ℓ + t + w). ∎

*Cost.*
- Class 3 costs (c_{ℓ−2}/c_ℓ)·(E_σN₂ − min_σN₂)/min_σB. Here c_{ℓ−2}/c_ℓ = r_ℓr_{ℓ−1} ≤ (2 + 2μ/ℓ)(2 + 2μ/(ℓ − 1)) (§55(c);
  the D1 coefficients change this only by 1 + O(d/n)), and min B ≥ (1 − o(1))n²d⁴ (B-range″).
- So the cost per level is ≤ C(1 + μ/ℓ)²·(q + ℓ + (t + w)d)/(n²d).
- With ≤ 2 visits per level:
  - the ℓ-part sums to O(μ² log μ/(n²d)) = O(d³ log n/n²);
  - the q-part, with q ≤ q̄ in visited strata, sums to O(μ²·Σ_ℓ q̄/ℓ²/(n²d)).
- *Visited-q bound (lemma needed, as in R-b).* Under the lumped chain the visited q satisfies E[q at level ℓ] ≲ 2ℓ²/n + O(d).
  Moves change q by ≤ d, and coincidences create doubles at the same vertex with probability O(d/n) per step. Granted
  this, the q-part is O(μ²·(1/n + d/ℓ²)·…/(n²d)) = o(1).
- Similarly (t + w)d: E[t] ≤ t₀ = O(d³/n), so this part is O(μ²·t₀d/(n²d)·Σ1/ℓ²) = O(d⁶/n³)·… — **to recheck: at d = n^{3/5}
  this is n^{0.6}**, unless the t-dependence enters only through Σa² at small ℓ, where t is already small.

*Status.*
- Lemma C2-var (a)–(c) is proved with crude constants.
- The cost bound needs the visited-q and visited-t bounds. The t-term flagged above must be rechecked: at small ℓ the
  surviving triples (≈ e^{−3}t₀) contribute to Σa², and the factor (μ/ℓ)² is large there.

### The t-term recheck: a low-level fix for class 3 (iteration 122, continued)

*The problem is real.*
- At level j in slice (t, w), the triples still present (in the starved descent t ≈ e^{−3}t₀ ≈ d³/(240n)) enter a_x with
  a = 3 per end.
- Within a stratum their placement varies. If triple-vertices are adjacent to many other triple-vertices, the
  correlation terms of V₀ (coefficient 4d² on Σ_{u∼v}a_ua_v, and 2d on A2_uΣ_{v∼u}a_v) reach ≈ 72t·d²·min(d, 2t).
- So E_σN₂ − min_σN₂ ≈ 72td³ for t ≳ d/2, i.e. d ≳ 11√n.
- With weight ratio c_{j−2}/c_j ≈ μ²/(j(j − 1)) at low j, class 3 costs ≈ Σ_{j≥2}(μ²/j²)·72td³/(n²d⁴)·2 ≈ 0.03d⁶/n³. That
  is O(1) only for d = O(√n).

*Fix (design D2): reject moves with ≥ 2 coincidences at low levels.*
- In phase M, at source levels j ≤ j*, declare moves with ≥ 2 created coincidences invalid (f-rejection). Then class 3
  (and class 4) is absent for targets at levels ≤ j* − 1.
- *f-side cost.* Such moves have probability ≤ C(4, 2)(2d/n)² = 24d²/n² per performed move (the SV coincidence bound,
  which also holds with multi-edges present). So φ rises by ≤ 24d²/n² per step at levels ≤ j*: ≤ 48d²j*/n² over the run
  (≤ 2 visits per level).
  - Freeness of f: the count of such moves varies within a stratum by at most its own size, so φ ≤ that share.
- *Class-3 cost above j*.* ≤ Σ_{j>j*}(μ²/j²)·72td³/(n²d⁴)·2 ≤ 144tμ²/(j*n²d).
- *Choice of j\*.* Take j* := ⌈144tμ²/(n²d)⌉ ≈ 0.04d⁶/n³ (with t ≤ t₀). Both parts are then O(1), and the f-side part is
  48d²j*/n² ≈ 2d⁸/n⁵. That is o(1) for **d ≤ n^{5/8−δ}**, which covers the n^{3/5} target.
- *Exactness.* f-rejection is part of the move definition (UB bounds the restricted count), so WA exactness is
  unaffected.

*Status.* Class 3 is O(1) up to n^{3/5−δ} under D2. This is the second "hidden" issue found by the audit (after the
direction correction), and it has a local fix. The q-part needs the visited-q bound. Class 2's analogous t-term
(weight ratio μ/j instead of (μ/j)²) costs ≈ 72tμ ln μ/(n²d) = O(d⁴ log n/n³): fine.

## Visited statistics, class 6 and class 1b (iteration 123)

*Why expectations suffice.* COMB′ gives P(success) ≥ P(𝒜)·exp(−(1 + 2ε_max)·E[Σ_steps κ(σ_step)]), and every per-level
cost bound in this audit is affine in (q, t, w, Tri) at that level. So only expectations of these statistics along the
lumped offered chain are needed. That chain moves from σ to σ′ with the probabilities of an offered move from a
*uniform* state of σ.

**Lemma VIS-t.** At every step, E[t] ≤ E[t₀ | 𝒜] + E[#triples created] ≤ (1 + o(1))·d³/(12n·P(𝒜)) + (1 + o(1))d⁴/n².
- *Proof.* t increases only when a new edge lands on an existing double, which turns it into a triple.
  - For a uniform state of σ, a new edge at u₁ does this with probability ≤ (2k_{u₁}·d)/A_s, with E_unif[k_{u₁}] ≤ 2j/n
    (u₁ is an endpoint of a near-uniform double, and conditioning adds ≤ 1).
  - Four new edges give ≤ 16j/n²·(1 + o(1)) per step.
  - Summing over ≤ 2 visits per level, ℓ ≤ Cμ: ≤ 16(Cμ)²/n² = O(d⁴/n²). ∎
- (w is the same, with an extra factor O(d/n).)

**Lemma VIS-q.** At level ℓ, E[q] ≤ E[q₀ | 𝒜]·(ℓ/μ)²·(1 + o(1)) + 16dℓ²/n² + O(ℓd/n) ≤ 2ℓ²/n + 16dℓ²/n² + O(ℓd/n).
- *Proof.*
  - A main move removes a double that is uniform among the valid ones (validity excludes a fraction O(d/n)). For a
    uniform state of σ, E[k_{u₁} + k_{v₁} − 2 | σ] = 2(Σk²)/(Σk) − 2 = 2q/j. So main moves give E[Δq | σ] = −2q/j.
  - A jump also removes a double half: ≤ 0.
  - A coincidence creating a double at (x, y) adds k_x + k_y ≤ 2(2j/n) in expectation, at rate ≤ 8d/n per step:
    ≤ 32dj/n² per step.
  - Hence along the descent dE[q]/dℓ ≥ 2E[q]/ℓ − 32dℓ/n². Integrating from μ down to ℓ gives the bound, using
    E[q₀] ≈ 2μ²/n. ∎
- So in the cost of Lemma C2-var the q-part is O(μ²·Σ_ℓ(2/n + 16d/n²)/(n²d)) = O(d⁵/n⁴ + d⁶/n⁵) = o(1). ✓

**Lemma VIS-Tri.** At every step, E[Tri] ≤ E[Tri₀ | 𝒜] + 2d⁴/n·(1 + o(1)) ≤ (1 + o(1))d³/6 + 2d⁴/n.
- *Proof.*
  - A move creates ≤ 4 new edges, and each new edge xy creates c_{xy} triangles. For a uniform state of σ, E[c_{xy}] for
    a new pair is ≤ d²/n·(1 + o(1)).
  - Removed edges only destroy triangles. So E[ΔTri | σ] ≤ 4d²/n·(1 + o(1)).
  - Over ≤ (1 + o(1))d²/2 steps this adds ≤ 2d⁴/n. ∎

**Class 6 within a Tri-slice (triple-part anchors on the starved chain).**
- By §45 (simple part) and §54 (NT′, multigraph corrections ≤ C·m⁴·(local terms)):
  N_T(y) = Σ_{ordered edges}[((d − 1)(d − 2))² − 4c(d − 2)² + 2c(c − 1)] + R_NT,
  with Σ_{ordered edges}c = 6Tri fixed in σ.
- So E_σN_T − min_σN_T ≤ 2·E_σΣ_{ordered edges}c(c − 1) + (E − min)R_NT.
- E_σΣc(c − 1) ≤ nd·E_σ[c²] = O(nd·(d²/n + d⁴/n²)) = O(d³ + d⁵/n). This uses the uniform-on-σ codegree moments, which by
  VIS-Tri and symmetry are those of a near-random graph; it is a lemma of TRI type (§44), to be written.
- Relative to N_T ≈ nd⁵/2 the relvar is O(1/(nd²) + 1/n²). The starved chain then costs O(t₀·(1/(nd²) + 1/n²)) = o(1). ✓
  (Pending the TRI-type codegree-moment lemma and NT′'s remainder.)

**Class 1b (cross-Tri weight spread).**
- B-range″'s cycle terms depend on Tri only through Σ_{u≠w}(M²)_{uw}·4M_{uw}(d − M_{uw}), which is ≈ 24d·Tri plus
  multigraph corrections, and Σ(M²)²_{uw}, a codegree second moment.
- So |∂log B/∂Tri| ≤ 30/(n²d³)(1 + o(1)) per level. In Lemma SC's form, |∂log c/∂Tri| ≤ Cμ·30/(n²d³) = O(1/(n²d)).
- A move changes Tri by ≤ 4d. So the weight spread between main and jump anchors from different Tri-slices is O(1/n²)
  per step: negligible. ✓

**Route 1‴ status after iteration 123.**

| Item | Status |
|---|---|
| Exactness (D1, D2, assume-and-verify) | verified, constructive |
| Classes 1, 1b | B-range″ proved; 1b proved |
| Class 1a (R1 with D1 weights) | R1 treats k = 1 at c_{j−1}, exactly D1's choice, so it carries over; re-verification pending |
| Class 2 | E − min argument as for C2-var with weight μ/ℓ; to write out |
| Class 3 | Lemma C2-var proved; low levels handled by D2 |
| Class 4 | omitted, costing 16d⁵/n³ (binding at n^{3/5}) |
| Classes 5, 8, 9 | old lemmas (NT′, RP, cap boundary): re-verification pending |
| Class 6 | reduced to a TRI-type codegree-moment lemma |
| Class 7 | Lemma SC plus assume-and-verify |
| VIS-t, VIS-q, VIS-Tri | proved (expectations under the lumped chain) |
| Other components | verified in pc_c_prime_check.md |

**Next.** Write the consolidated proof of "Theorem PC-c‴: constructive exact sampling for 39 ≤ d ≤ n^{3/5−δ}" (with PC-b
below), with every lemma in final form. Then check it line by line, as was done for FULL.
