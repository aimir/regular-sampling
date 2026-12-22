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
| 2 | k = 1 coincidences (C1) | over-weighted, r ≈ μ/ℓ (below bulk); under-weighted above | ≈ 8d/n | non-profile part: d²·R′₂ with R′₂ := Σ_{u∼v}a_ua_v (mean 16ℓ²d/n, min 0), plus cycles (now fixed by Tri) | O(d³/n²) | Lemma needed: E − min of N_{C1} within σ |
| 3 | k = 2 coincidences (C2) | over-weighted, r ≈ (μ/ℓ)² | ≈ 24d²/n² | ≈ d/n (one coincidence at each end; R′₂ term) | ≈ 12d⁵/n³ | Lemma needed: E − min of N_{C2} |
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
- The binding terms are classes 3 and 4 and the m = 4 cap. All three give **d ≤ n^{3/5−δ}**.
- Route 1‴ is the candidate for a **constructive exact sampler for d ≤ n^{3/5−δ}**.

**Lemmas needed, in order of risk:**
1. E − min of N_{C2} (class 3), exactly, with an enumeration check. It sets the horizon.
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
