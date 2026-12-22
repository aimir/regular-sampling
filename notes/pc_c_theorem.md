**STATUS UPDATE (iteration 120): the n^{3/5} (PC-c) and n^{2/3} (PC-c′) horizons are withdrawn. As designed, route 1″ loses e^{−Θ(d²/n)} through the over-weighted starved chain (exact_sampling.md §109), so it is polynomial only for d = O(√n). Exactness is repairable and constructive (pc_c_prime_check.md). The open fix is route 1‴ (Tri-slicing).** **STATUS UPDATE (iteration 66): extension to cap m = 5, PC-c′ (d ≤ n^{2/3−δ}), audited step by step in exact_sampling.md §69. It has the same status as PC-c: a complete written proof that is not independently verified and not claimed.** **STATUS UPDATE (iteration 64): every item is now written line by line with explicit constants (exact_sampling.md §60–§68). PC-c (d ≤ n^{3/5−δ}) is a complete written proof that has not been independently verified, and it is not claimed as an established theorem.** Earlier (iteration 61): the §60 gap is repaired by R1 (q-sliced equal weights; exact_sampling.md §61–§64). PC-c with R1 is again a complete proof sketch, not claimed as a theorem.** Earlier (iteration 58): fourth review found a first-order gap. The C-anchor count depends on q (∂N_C/∂q ≈ −16nd², confirmed numerically), and with mismatch r ≈ μ/ℓ this costs ≈ d³/(2n). PC-c is a sketch with an identified gap, not a complete proof sketch. See exact_sampling.md §60.**

# Theorem PC-c (target): exact sampling of d-regular graphs for d ≤ n^{3/5−δ}

**Status (iteration 54): third review done (§59): Lemma RP corrected, Lemma CODEG added, explicit constants evaluated (bounded for d < n^{3/5}). PC-c is a complete proof sketch with crude explicit constants; it is not claimed as a verified theorem (see the §59 caveats).** Earlier status: every checklist step has a written proof with crude constants. Review 1 (§57) found the jump-drift gap, now fixed by SV′ (§58.3). Review 2 (§58.1) found that the per-vertex cap K is harmful (cap-boundary loss); K is removed and the NT′ expansion corrected. Rare patterns are handled by RP (§58.2). PC-c is still not claimed: a third independent review, with numeric constants checked by script, is pending.** Each step cites its lemma in `exact_sampling.md` and is marked **proved**,
**partial** (proof written, a constant or sub-case missing), or **open**. This document is the checklist for
turning route 1″ into a theorem. Until every step is marked proved, the best *proved* result remains
Theorem PC-b (`pc_b_theorem.md`), d ≤ C√n(log n)^{1/4}.

## Statement (target)

For every fixed δ > 0 there is an algorithm REG″ that, given n and d ≤ n^{3/5−δ} with nd even, outputs a
uniformly random d-regular simple graph on [n]. The output is exactly uniform, and the expected running time
is polynomial in n.

## Algorithm REG″

1. **Initial pairing.** Draw a uniform pairing of nd points (configuration model). If it is not in the
   initial set 𝒜, restart. 𝒜 requires: no loop of multiplicity ≥ 3; no edge of multiplicity ≥ 5;
   defect potential Λ ≤ nd/24 (**no per-vertex double cap**: see §58.1).
2. **Phase L (loops).**
   - Strata (L_tot, number of double loops).
   - Moves: completed loop switchings, of two types:
     - main: the two further pairs are non-loop;
     - loop-jump: one of them is a loop pair.
   - Rates: main ρ_m = c_{L−1}·UB_m/h_L; loop-jump capped at c_{L−2}·UB_J/h_L; the rest of the rate is a
     self-loop.
   - Forward f-rejection to UB per type. Backward acceptance L/W (weighted acceptance).
3. **Phase M (multi-edges).**
   - Strata (j, t, w) for doubles, triples and quadruples.
   - Moves, by removal pattern D:
     - main: remove a double plus two single pairs;
     - jump: one further pair is a double-half;
     - triple-part / quadruple-part: remove 2 pairs of a triple or quadruple.
   - Created coincidences are allowed and not typed.
   - Main and jump rates come from Lemma BR within each (t, w)-slice (exact equal weights). Triple- and
     quadruple-part rates are capped so their anchors are under-weighted (r ≤ 1). All parameters are
     computed by the monotone iteration of Lemma WA-iter, and every iterate is exact.
4. **Output.** At the simple stratum, accept with probability h_min/h (equalisation) and output the graph.
   On any rejection, restart from step 1.

All parameters (UB, B_min, c, h, ρ) are explicit functions of (n, d) and of stratum indices. They are
computed once, in poly(n) time, from the closed-form count lemmas.

## Proof skeleton

| # | Claim | Lemma(s) | Status |
|---|---|---|---|
| 1 | Exact uniformity for any parameters satisfying L ≤ min W, including cycling moves and finite iterates | WA-cyc, WA-iter, WA-pt (§19, §20) | **proved**; exact checks n ≤ 7 |
| 2 | End-to-end wiring (phase L then M) is exactly uniform | §49 | **checked** at n = 6, 7 (d = 2); exactness follows from 1 |
| 3 | P(𝒜) ≥ 1/2 with H = nd/24 | INIT, INIT′ (§47, §56) | **proved** (first moments + Markov) |
| 4 | Phase L running time ≤ L₀ moves | LP (ii) (§48) | **proved** |
| 5 | Phase L forward counts free | F-loop (§37) | **proved** (exact formula, checked) |
| 6 | Phase L inverse counts free | B-loop (§38) | **proved** (exact formula, checked) |
| 7 | Phase L loop-jump under-weighting cost O(1/(nd)) per step | LP (iii), UW (§43), N-LJ (§53) | **proved** (exact formula, checked) |
| 8 | Phase M forward counts free (main, jump, triple- and quadruple-part) | F-free, F-main, F-jump, F-triple, F-multi (§27, §32, §34, §39, §52) | **proved** (exact formulas, checked up to multiplicity 4) |
| 9 | Phase M inverse total B free given (j, t, w, q′) | B-free, B-range, B-range′, B-range″ (§23, §25, §26, §51) | **proved** for multiplicities ≤ 4 (variation ≤ (10m + o(1))/(nd)) |
| 10 | Created-coincidence anchors (lateral and up): total cost O(d log n/n + d²K/n²) | NC*, B-range″, B_s (§55, §51, §33) | **proved** (crude explicit constants) |
| 11 | Main/jump equal weights realisable with no loss | EW-flow, EW-flow′, BR (§28, §29, §36, §56) | **proved**; (★) explicit for s ≤ nd/24 |
| 12 | Multi-part under-weighting cost O(m⁴d³/n² + m²Kd²/n²) in total | UW, TRI, NT, NT′ (§43–§45, §54) | **proved** (§54 overlap via Lemma TRI; §55 A-variation O(Kd³/n²)) |
| 13 | Phase M per-attempt running time polynomial | SV (§35) | **proved** for d ≤ n/64 |
| 14 | Combine: success probability per attempt ≥ c > 0 | COMB, COMB′ (§50, §56) with 1, 3–13 | **proved** |
| 15 | Expected time = (1/success)·(time per attempt) = poly(n) | 4, 13, 14 | follows from 14 |

## What "combine" (step 14) must show

Success per attempt = P(𝒜) × Π over phases of [1 − (f-loss) − (b-loss) − (under-weighting loss)], where:
- the f-loss and b-loss per step are bounded by steps 5, 6, 8, 9 and 10;
- the under-weighting loss by steps 7 and 12;
- the number of steps by steps 4 and 13 (in expectation; use Wald, or a high-probability cap on Λ plus a
  restart).

With the bounds above, the total log-loss is
O(1/n + d/n + d⁴/n³ + d³/n² + d² log n/n² + ...) = O(1) for d ≤ n^{3/5−δ}.
The step not yet written is turning the per-step relative losses into a product bound under weighted
acceptance. This needs care because h is defined by the recursion and the loss at a stratum is
1 − L/E_unif W; it is the analogue of Lemmas S3 and S4 of PC-b.

## Honest assessment

- Steps 1–2 (exactness) are solid, and the counting lemmas are exact and checked.
- The efficiency side (steps 3, 7, 9–12 in their multigraph forms, and 14) is a substantial but routine-looking
  amount of explicit bookkeeping. One structural risk remains: the multigraph forms of Lemmas NT and NC
  might reveal a persistent statistic on the *low* side, which by Lemma UW would block the range. None has
  been found so far.
