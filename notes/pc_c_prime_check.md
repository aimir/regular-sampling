# PC-c′ verification ledger (route 1″, cap m = 5, d ≤ n^{2/3−δ})

**Why this matters (iteration 114).** Theorem FULL is of existence form: its exactness rests on Isaev–McKay
constants that are not explicit (exact_sampling.md §108). PC-c′ is different.
- *Exactness* rests only on the validity conditions (V1), (V2) of pc_c_full.md I.3. These are built from exact
  counting formulas, explicit variation bounds, and rates whose nonnegativity can be checked when they are computed.
  So the algorithm REG″₅ is explicit and its exactness is constructive.
- *Asymptotics* enter only the running-time and success-probability analysis.
So a verified PC-c′ would be a **constructive** exact sampler well past √n. That is the strongest partial-credit
result within reach while FULL remains existence-only.

**Method.** Every lemma that PC-c′ uses is re-derived from its statement in exact_sampling.md (§18–§69), and each
step is marked:
- **V** — verified as stated;
- **V\*** — verified after a fix recorded here;
- **G** — gap found, not yet fixed;
- **—** — not yet checked.

Numbering follows pc_c_theorem.md's checklist, plus the R1 items.

| # | Item | Where | Role | Status |
|---|---|---|---|---|
| 1–2 | Exactness: Theorem I (WA-cyc, WA-iter, WA-pt) | pc_c_full.md I.3–I.4, §18–§19 | exactness | **V** (iteration 115) |
| 2′ | Lemma II: the concrete L satisfies (V2) | pc_c_full.md II.3, §61 (balance with N_C) | exactness | **G** (iteration 116: anchors with k ≥ 2 coincidences counted at c_{j−1}) |
| 3 | INIT′ / INIT₅: P(𝒜) ≥ ½ | §47, §56, §69(3) | success | **V** (iteration 118; m = 4 version) |
| 4–7 | Phase L: F-loop, B-loop, N-LJ, LP | §37, §38, §48, §53 | success | **V** (iteration 118; robust to constants) |
| 8 | F-multi, F-main, F-jump (forward counts, freeness) | §27, §32, §34, §52 | success | — |
| 9 | B-range″ (inverse count, variation) | §51, §57(a) | success | — |
| 10 | NC* with R1 (C-anchors) | §55, §60–§66, §68 | success | **G** (iteration 116: anchors with ≥ 2 created coincidences) |
| 11 | BR and (★) | §36, §56 | validity of rates (checkable), success | **V\*** (iteration 114; d ≥ 39) |
| 11′ | Parameter computation across slices (multi-part weights w_T, r ≤ 1, Σρ = 1) | pc_c_full.md II.3, §43, §55 | success only | **G → partly resolved** (iteration 119: SC proved; assume-and-verify for upward classes; starved mass to formalise) |
| 12 | Multi-part under-weighting: UW, TRI, NT, NT′ | §43–§45, §54, §68, §69(12) | success | — |
| 12′ | RP and CODEG | §59, §67 | success | — |
| 13 | SV′ drift | §35, §58.3 | running time | **V\*** (iteration 114; needs d ≤ n/408, not n/64) |
| 14 | COMB / COMB′ (lumping, Jensen, visits per level) | §50, §56 | success | **V\*** (iteration 114) |
| — | Cap-boundary anchors | §59 | success | — |
| — | Chebyshev / second moment for Λ₀ | pc_c_full.md IV | success | **V\*** (iteration 118: replaced by Markov) |

## Item 14: COMB and COMB′ (iteration 114) — V\*

*COMB (§50), verified.*
- With H_s := |s|·h_s, Theorem I and h_s = m_s + L_s give
  H_s = P(initial draw ∈ s) + (1 − ε_s)·Σ_{s′}H_{s′}(1 − φ_{s′})·P(s′ → s).
- Here 1 − φ_{s′} := Σ_τρ_τ(s′)E_{unif(s′)}[f_τ]/UB_τ(s′), so it includes any rate slack 1 − Σρ_τ. And P(s′ → s) is the
  share of offered outflow from s′ that lands in s.
- This is the expected-visit equation of the lumped killed chain. Since Ω₀ is absorbing and output on first visit,
  P(success) = H_{Ω₀} = the chain's absorption probability.
- P(absorption) = P(𝒜)·E[Π_i(1 − κ_i)] over the unkilled chain, and Jensen bounds it below. ✓

*COMB′ (§56): the conclusion "≤ 2 visits per level" is correct, but its justification had a gap.*
- §56 took q := P(a performed move is lateral or up) ≤ 8d/n from SV's *main-move* coincidence bound. Jump moves need
  ≥ 2 coincidences to be non-down (ΔΛ = −2 + X). But in the regime ρ_J ≤ 1/8, SV′ only used X ≤ 4. So §56's q is not
  justified there.
- *Fix (q = O(d/n) in every regime).* A jump move's new edges at the double-half endpoint coincide with probability
  ≤ d²/(4(j − d)), because there are ≤ d·(d/2)·2 double-halves at neighbours, out of a class of size ≥ 4(j − d). Its
  rate is ρ_J ≤ 21j/(nd)(1 + o(1)). So
  P(jump ∧ X ≥ 2) ≤ ρ_J·(2min(1, d²/(4(j − d))) + 6(2d/n)²) ≤ 11d/n·(1 + o(1)).
  Multi-part moves likewise need X ≥ 2. Hence q ≤ 20d/n·(1 + o(1)).
- *Visits per level, written out.* Every visit to level ℓ is one of:
  - the initial state;
  - an entry from above (by a down move);
  - an entry by a non-down move from [ℓ − 3, ℓ] (X ≤ 4, so a move rises by ≤ 3).
  Entries from above number ≤ 1 + the up-crossings of ℓ, and each up-crossing is a non-down move from [ℓ − 2, ℓ].
  So E[visits to ℓ] ≤ 1 + 2q·Σ_{k=ℓ−3}^{ℓ}E[visits to k], and G* := sup_ℓ E[visits to ℓ] ≤ 1/(1 − 8q) ≤ 2 once
  q ≤ 1/16, i.e. n ≥ 320d(1 + o(1)). ✓

## Item 13: SV′ drift (iteration 114) — V\*

- *Each coincidence raises Λ by exactly 1.* With Λ = j + 2t + 3w + 4z, multiplicity μ → μ + 1 changes Λ by +1 for
  μ = 1, …, 4 (μ = 5 → 6 is invalid).
- *Removals.* Removing a double gives ΔΛ = −1. Removing 2 pairs of a triple, quadruple or quintuple gives ΔΛ = −2. A
  jump half gives a further −1. Main moves have ΔΛ = −1 + X, jump moves −2 + X, multi-part moves −2 + X.
- *Main-move coincidences.* There are ≥ A_s oriented single pairs, with A_s ≥ (5/6)nd − 4d for Λ ≤ nd/24 (pairs in
  multi-edges ≤ 2Λ). Those with first endpoint in N(u₁) number ≤ d². So each new edge coincides with probability
  ≤ (4/3)d/n(1 + o(1)) ≤ 2d/n, and E[X | main] ≤ 8d/n. ✓
- *Case ρ_J ≤ 1/8.* E[ΔΛ] ≤ −1 + 8d/n + 3/8 ≤ −1/2 for d ≤ n/64. ✓
- *Case ρ_J > 1/8 (correction).*
  - This forces j ≥ nd/400, so the double-half coincidence probability is ≤ d²/(4(j − d)) ≤ 100d/n.
  - Hence E[X | jump] ≤ 2·100d/n + 2·2d/n = 204d/n.
  - We need E[X | jump] ≤ 1, i.e. d ≤ n/204 for the max(0, ·) term to vanish. §58.3's text asserted
    E[X | jump] ≤ 1/2 for d ≤ n/64, which would need d ≤ n/408.
  - Either way the condition holds for d ≤ n^{2/3−δ} and n large, so the lemma stands with "d ≤ n/408".
- *Multi-part moves:* E[ΔΛ] ≤ −2 + 8d/n. ✓
- *Corollary III.3* (additive drift, He–Yao): killing only shortens the run. So E[#phase-M moves] ≤ 2E[Λ₀ | 𝒜]
  ≤ 2E[Λ₀]/P(𝒜). ✓

## Item 11: BR, EW-flow and (★) (iteration 114) — V\*

- *BR (§36).* Multiplying (PS) by σ_s and using σ_sB_min(s) = (1 + κ_s)σ_{s+1}UB_m(s+1) and
  κ_sσ_{s+1}UB_m(s+1) = σ_{s+2}UB_J(s+2) (from κ_s = R_s/(1 + κ_{s+1}) and the definition of σ_{s+2}) gives
  m_s + x_{s+1} + y_{s+2} = x_s + y_s, with y_s/x_{s−1} = κ_{s−2}. ✓ With κ_{H−1} = κ_H = 0, y_{H+1} = 0 at the top.
- *EW-flow (§28).*
  - Cut identity x_s + y_s + y_{s+1} = T_s.
  - Recurrence x_s = (T_s − κ_{s−2}x_{s−1})/(1 + κ_{s−1}).
  - By induction, 0 ≤ x_s ≤ T_s/(1 + κ_{s−1}) under (★).
  - Subtracting consecutive cuts gives x_s + y_s = M_s, so z ≡ 0. ✓
  - (★) ⟺ T_s ≥ κ_{s−2}mσ_{s−1}, which σ_s ≥ κ_{s−2}σ_{s−1} implies. ✓
- *(★) explicitly (§56) — correction.*
  - R_s ≤ 2n²d⁴/A₀³ ≤ (128/27)d/n. ✓
  - The lower bound is σ_s/σ_{s−1} ≥ (15/16)²·6(d − 2)²/(nd)·(1 − o(1)). It beats (128/27)d/n only when
    (d − 2)²/d² ≥ 0.9, i.e. **d ≥ 39**; §56 silently replaced (d − 2)² by d².
  - For d < 39, PC-b already applies. Also, rate nonnegativity is computed, so a violation is visible and cannot
    affect exactness.
  - So PC-c′ is stated for 39 ≤ d ≤ n^{2/3−δ}, with PC-b below.
- *To check (bookkeeping).* pc_c_full.md II.3 writes the slice masses as m′_s = m − w_T(s)UB_T(s). When a slice also
  receives multi-part inflow ι_s from higher (t, w, z) slices, that inflow enters h through L(σ). The balance then
  reads m + ι_s + c_sB_min = (outflows). ι_s is known when parameters are computed top-down. To confirm against §42–§43
  that the design includes it. If it does not, Σρ < 1 and the slack must be costed in φ.

## Items 1–2: exactness (iteration 115) — V

- *WA-cyc (§19).* With h = m + L and L ≤ min W_h, take any acceptance a = L/W_h with spectral radius ρ(Q) < 1. Then
  V = h̃ is the unique solution of V = m̃ + VQ. The computation (h̃Q)(y) = L(σ(y)) is direct. ✓
- *WA-iter.* The iterates h_{t+1} = m + ℓ(h_t) are monotone, and every finite iterate satisfies (i) and (ii), because
  ℓ(h_{t−1}) ≤ ℓ(h_t) ≤ min W_{h_t}. ✓
- *Theorem I (pc_c_full.md I.4)* is the special case with (V1) and (V2). ✓
- *Exactness is independent of everything below.* Any parameters satisfying (V1) and (V2) give an exactly uniform
  output. Both conditions are explicit inequalities, enforced by construction: L is an explicit lower bound on W, and
  rates are computed and checked for nonnegativity. **Exactness of REG″₅ is constructive.**

## Item 11′: computing the multi-part weights across slices (iteration 115) — G

*The issue.* Phase-M strata are sliced by (t, w, z, q). Main and jump moves stay inside a slice and get equal weights
from Lemma BR. Multi-part moves (triple-, quadruple- and quintuple-part) and created coincidences cross slices.
- *Lemma UW needs ι in the target.* UW's accounting (§43) assumes the target's acceptance level L includes the
  under-weighted inflow ι = (lower bound on Σ_{multi-part anchors} w_T). So with Σρ = 1, BR in the *target* slice must
  run with masses m + ι_s − (its own multi-part outflow).
- *II.3 omits ι.* pc_c_full.md II.3 writes m′_s = m − w_T(s)UB_T(s).
- *Order of computation.* The target slice must be solved *after* the source fixes w_T. But "r ≤ 1" means
  w_T(source) ≤ c_target, which is known only *after* the target is solved.
- *No slice order fixes it.* Quintuple-part moves (5 → 3) raise t, and created coincidences raise t, w or z. So no
  lexicographic order of slices puts every source before its targets.

*What is and is not affected.*
- Exactness: not affected (items 1–2).
- Efficiency: affected only through two possible losses, both currently uncosted.
  - (a) If ι is left out of the target's balance, the multi-part inflow is b-rejected. That costs ≈ the
    multi-part share of W per step, which could total O(d³/n) — too much past n^{1/3}.
  - (b) If r > 1 somewhere, UW's over-weighted cost applies with an unbounded r.

*Candidate fixes (to be worked out).*
- (1) *Self-loop normalisation instead of restart.* Re-draw the type when Σρ < 1, as §28 suggests. Rate slack then
  costs nothing, but renormalising changes the per-anchor weights by 1/Σρ, and BR's equal-weight relation must be
  re-checked under it.
- (2) *A fixed-point iteration over slices.* Start with w_T ≡ 0. Solve all slices by BR, set w_T := min(c_target,
  feasible), and repeat. Monotonicity and convergence need proof, though every iterate is exact by WA-iter.
- (3) *Conservative weights.* Set w_T(source) to a computable lower bound on c_target that depends only on the target
  slice's m-masses: e.g. BR's c with ι = 0 and with all of the target's own multi-part outflows at their maximum.
  Then show the resulting rate slack is small.

**Status of PC-c′ after this item:** exactness verified, and constructive. The efficiency proof has a specification
gap in the parameter computation across slices. PC-c′ stays unclaimed until 11′ is resolved.

### Item 11′, refined (iteration 115, continued)

1. *Leaving ι out of L is fatal.*
   - Then every arrival at y is accepted with probability L/W ≈ 1 − ι_y/W_y.
   - Mass passes through each level about once, so the summed loss ≈ E[#multi-part moves per run] ≥ E[t₀] ≈ d³/(6n).
   - That gives success ≈ e^{−d³/(6n)}, which is useless past n^{1/3}. So ι must be in L.
2. *Bounded ratios suffice; r ≤ 1 is not needed.*
   - Lemma UW (both sides) charges a class with weight ratio r only |r − 1|·(variation of its count)/min B.
   - For multi-part classes that is ≈ |r − 1|·4d/n² per step, so O(d³/n²) in total if |r − 1| = O(1).
   - So the requirement is R⁻¹ ≤ r ≤ R for a constant R, with ι included. "r ≤ 1" was sufficient but not necessary.
3. *The same issue affects created coincidences (C-anchors) and lateral moves.*
   - A lateral anchor into level s arrives with its source's main weight c_{s−1}. By (PS),
     c_{s−1}/c_s ≈ B/UB_m ≈ μ/s, which is < 1 above level μ.
   - So "C-anchors counted in L at weight c ≤ actual weight" (pc_c_full.md Lemma II) is not justified above μ. There
     (V2) holds only if L uses the actual (smaller) weights.
   - §29 and §55(c) bound r_ℓ ≤ 2 + 2μ/ℓ from above. The *lower* side was not addressed.
4. *A design that keeps exactness constructive in every case (proposed).*
   - Fix the rates first: by BR per slice, with multi-part rates set by any explicit rule, Σρ = 1.
   - Then compute h by WA-iter: h_{t+1} = m + ℓ(h_t), where ℓ(h)(σ) := Σ_classes (actual weight h(σ(x))ρ_τ/UB_τ from
     each source stratum) × (explicit lower bound on the class count). This is monotone in h.
   - Every finite iterate is exact (items 1–2) whatever the rates, so exactness never depends on the analysis.
   - *What must then be proved (efficiency):* at the WA-iter limit h*, the per-anchor weights of all classes into a
     target lie within bounded ratios. And for main and jump anchors (whose counts vary most) they are equal up to
     1 + O(small), so that Lemma UW's variation costs sum to O(1).
   - The old argument obtained equality from BR's h. With h* from WA-iter, that equality has to be re-established,
     e.g. by showing h* ≈ BR's h at relative error O(d/n) per level.
5. *Verdict.*
   - **PC-c′'s efficiency proof has a real gap**: the cross-slice and lateral weight bookkeeping is under-specified,
     and its natural completions either lose e^{−Θ(d³/n)} or need a new consistency lemma (point 4).
   - **Exactness is not affected and is constructive.**
   - PC-c′ is not claimed. Next step for this route: prove the consistency lemma of point 4, or find a design in which
     all cross-slice and lateral flows have computable weights fixed before their targets are solved.

## Item 10: NC* and anchors with several created coincidences (iteration 116) — G

*What NC\* does (§55).*
- It writes W(y) = c_ℓB(y) + (r_ℓ − 1)c_ℓN_C(y), with a single mismatch r_ℓ := c_{ℓ−1}/c_ℓ ≤ 2 + 2μ/ℓ.
- It bounds the cost by r_ℓ·var(N_C)/min B, with var N_C ≤ var B(M) + var B_s ≤ (10m + 10)nd³ + 160jd²K + O(nd²).

*The gap: anchors with k ≥ 2 created coincidences.*
- A move from level s with k coincidences lands at s − 1 + k (main) or s − 2 + k (jump). An anchor arriving at level ℓ
  with k coincidences therefore carries weight c_{ℓ−k}, not c_{ℓ−1}. Its mismatch is
  r^{(k)}_ℓ = c_{ℓ−k}/c_ℓ = Π_{i<k}r_{ℓ−i} ≈ (μ/ℓ)^k below the bulk.
- So W(y) = c_ℓ[B_eq(y) + Σ_k r^{(k)}N_{C,k}(y)], and Lemma UW's over-weighted cost is
  Σ_k (r^{(k)} − 1)(E N_{C,k} − min N_{C,k})/min B.
  This needs the variation of **each** N_{C,k} separately.
- For k = 2, NC*'s crude bound var N_{C,2} ≤ var N_C ≤ 60nd³ gives ≈ 60μ²/(ℓ²nd) per level. At ℓ = 2 that is ≈ 4d³/n,
  unbounded for d > n^{1/3}.
- A mean-based bound does not help either. (r^{(2)} − 1)E N_{C,2}/B is the share of the inflow carried by
  2-coincidence moves, about C(4, 2)(2d/n)² = 24d²/n² per step. Summed over ≈ d²/2 steps that is ≈ 12d⁴/n², unbounded
  past √n. (Per target the heavy anchors are a small perturbation, (μ/ℓ)²N_{C,2}/B ≈ 1/(16ℓ²n²) per anchor. The problem
  is the cumulative sum over levels.)

*What would close it (likely true, not proved).*
- *Lemma NC₂-free:* N_{C,2}(y) = Φ₂(stratum) + local terms with max − mean ≤ C·ℓd³ (and similarly for k = 3, 4 with
  extra factors d/n). Heuristic: an anchor with two coincidences needs two doubles of y in a fixed local configuration
  around a non-adjacent pair, so N_{C,2} ≈ c·ℓ²d² is a profile term plus corrections from doubles sharing vertices,
  of order ℓd³.
- That would give a cost ≤ (μ/ℓ)²·Cℓd³/(n²d⁴) per level, summing to O(d³ log n/n²): O(1) up to n^{2/3}.
- Proving it is a term-by-term inclusion–exclusion of the same kind as F-multi and B-range″, with
  experiments/b_range_general.py-style exact checks.

*Scope.* The same gap affects PC-c (m = 4, n^{3/5}), since its NC* is identical. It does not affect exactness, which is
constructive (items 1–2). Together with item 11′ (cross-slice and lower-side weights), **PC-c′'s efficiency proof has
two open gaps**. PC-c and PC-c′ remain unclaimed. PC-b remains the best claimed result.

### Item 10, refined, and a validity issue (item 2′) (iteration 116, continued)

*R1 already fixes Σk².*
- R1 slices strata by q = Σ_vC(k_v, 2), so Σ_xk_x² = 2q + 2j is a stratum function.
- The leading term of N_{C,2}, ≈ 8nd²·Σk² plus a j-profile term, therefore has no within-stratum variation.
- What is left of N_{C,2}'s variation is lower order: adjacent-double correlations R₂ = Σ_{u∼v}k_uk_v, cycle terms,
  and higher moments. For an *over-weighted* class Lemma UW charges only E − min, and these rare-structure statistics
  have minimum 0 and uniform mean of order (j²d/n)·…, so the cost is likely small. That is to be proved as a lemma.

*But R1's balance mis-weights k ≥ 2 anchors (item 2′, an exactness issue).*
- §61 (line "m + c_jB_eq(j, q) = c_{j−1}(UB_m(j) − N_C(j, q)) + c_{j−2}UB_J(j)") counts **every** C-anchor at the source
  weight c_{j−1}.
- An anchor with k coincidences actually carries c_{j−k}. Above the bulk c_{j−k} < c_{j−1} (c_{ℓ−1}/c_ℓ ≈ μ/ℓ < 1 for
  ℓ > μ).
- So an L computed from this balance overstates the k ≥ 2 inflow there, and **(V2) L ≤ min W can fail**: the output
  would not be exactly uniform. "Exactness by construction" (Lemma II) holds only if L uses each class's actual
  weight.
- *Fix (keeps exactness constructive).* Write the balance at level ℓ (within a slice) with true weights:
  m + c_ℓB_eq(ℓ) = c_{ℓ−1}(UB_m(ℓ) − N_{1,lo}(ℓ)) + c_{ℓ−2}(UB_J(ℓ) − N_{2,lo}(ℓ)) − c_{ℓ−3}N_{3,lo}(ℓ) − c_{ℓ−4}N_{4,lo}(ℓ).
  - N_{k,lo} are lower bounds on the anchors with k coincidences: k from main moves out of level ℓ + 1 − k, and k + 1
    from jump moves out of level ℓ + 2 − k.
  - L then uses the same true-weight sum, so (V2) holds by construction. Alternatively use the decoupled design of
    item 11′ point 4 (rates first, h by WA-iter), which is exact for any rates.
- *Efficiency then needs:*
  - (a) a BR/EW-flow existence lemma for this order-4 recurrence. Its extra terms are relatively O((d/n)^{k−1}) compared
    with UB_m and UB_J (aggregate check: N₁/UB_m ≈ 8d/n, N₂/UB_J ≈ 16d/n), but they couple *upward* from lower levels,
    which the cut argument of §28 must accommodate;
  - (b) the E − min lemma above, per k.

**Overall status of PC-c′ (iteration 116; superseded by the iteration-120 obstruction below).**
- Exactness lemmas (items 1–2): verified.
- The concrete validity of L (item 2′) needs the true-weight correction. With it, exactness is constructive.
- Efficiency: items 10 (k ≥ 2 classes) and 11′ (cross-slice and lower-side weights) are open.
- Items 3–9 and 12–12′ are not yet re-checked. Items 11, 13 and 14 are verified with constant fixes.
- PC-c and PC-c′ remain unclaimed.

## Repair plan for route 1″ (iteration 117)

**Design fix D1 (restores constructive exactness, keeps Lemma BR's second-order form).**

Within an R1 slice (t, w, z, q), classify the anchors into a target at level ℓ by the number k of created
coincidences. A main move from level s lands at s − 1 + k, and a jump at s − 2 + k. The anchor carries its
source's weight c_{ℓ−k}.

*The acceptance level.*
L(ℓ) := c_ℓ·B₀,lo(ℓ) + c_{ℓ−1}·N₁,lo(ℓ) + c_{ℓ−2}·N₂,lo(ℓ) + (multi-part lower bound).
- Anchors with k ≥ 3 are **omitted**. Since all terms are nonnegative, L ≤ min W still holds, so (V2) holds by
  construction.
- Cross-q weights enter through R1's mismatch factors, as in §61.

*The balance.*
With Σρ = 1 and h = m + L, the per-state balance is
  m + c_ℓB₀,lo(ℓ) = c_{ℓ−1}(UB_m(ℓ) − N₁,lo(ℓ)) + c_{ℓ−2}(UB_J(ℓ) − N₂,lo(ℓ)) + w_T·UB_T,
which is exactly BR's form with modified coefficients U′_m := UB_m − N₁,lo and U′_J := UB_J − N₂,lo.
- Aggregate checks give N₁/UB_m ≈ 8d/n and N₂/UB_J ≈ 16d/n, so U′ > 0.
- (★) needs re-checking with U′ (a relative change of O(d/n)).

*Cost of omitting k ≥ 3.*
- An omitted anchor is extra W outside L, so it costs its share of the inflow. Weight × count aggregates to the
  physical flow.
- Per step that share is ≈ C(4, 3)(2d/n)³ ≈ 32d³/n³. Over ≈ d²/2 steps (≤ 2 visits per level) the total is
  ≈ 16d⁵/n³ (cruder: 512d⁵/n³).
- This is O(1) for d ≤ n^{3/5}. Combined with the m = 4 cap, the natural target is **PC-c repaired: d ≤ n^{3/5−δ}**.
  To reach n^{2/3} (PC-c′), k = 3 must be included at its true weight c_{ℓ−3}, which makes the recurrence third-order.

**What the repaired PC-c still needs (efficiency only).**
1. (★) for U′ (from item 11's computation; it is a small perturbation).
2. *E − min lemma for N₁ within (j, t, w, q)-strata.* This is R1's work (§61–§68), to be re-verified with the correct
   weights.
3. *E − min lemma for N₂.* Heuristic: N₂ ≈ 8nd²Σk² + O(d²j²) + d²·R₂ + …, where Σk² = 2q + 2j is a stratum function.
   - The cost is (c_{ℓ−2}/c_ℓ)(E N₂ − min N₂)/B ≈ (flow share 24d²/n²)·(relative variation of the non-profile part,
     ≈ jd/(8n²)) per step. Summed, that is ≈ 0.4d⁷/n⁴, giving a horizon n^{4/7} if the R₂ coefficient really is ≈ d².
   - So the k = 2 class may cap repaired PC-c at **n^{4/7−δ}** unless R₂ is also sliced, or its coefficient is smaller.
     To be computed exactly (inclusion–exclusion plus an enumeration check) before any horizon is claimed.
4. Item 11′ (multi-part weights across slices).
5. Items 3–9 and 12–12′, still to be re-checked.

**Assessment.** A repaired route 1″ plausibly gives a **constructive** exact sampler for d ≤ n^{c−δ} with
c ∈ [4/7, 3/5]. That is a polynomial factor past √n, compared with PC-b's (log n)^{1/4}. Each item above is a lemma of
the kind already done in §27–§68, with exact enumeration checks.

### Horizon of the repaired design (iteration 117, continued; leading-order estimate)

*Structure of N₂.* Write a_u := Σ_{z: M_{uz}≥2}M_{uz} (points of u in multi-edges) and s_u := d − a_u.
- An inverse main anchor of y is (u₁, v₁; ordered p₁, p₃ at u₁; ordered p₂, p₄ at v₁) with:
  - M_y(u₁v₁) = 0;
  - M_y(w₁w₂) = M_y(w₃w₄) = 0;
  - the six vertices distinct.
- It has k coincidences when exactly k of the spokes u₁w₁, u₁w₃, v₁w₂, v₁w₄ have multiplicity ≥ 2 in y.

For k = 2 there are two sub-classes.
- *Both coincidences at one end.* Leading term Σ_u[a_u]₂·n·d². Since Σ_ua_u² = 4Σk² + (small t, w, z cross terms) and
  Σk² = 2q + 2j, this is a stratum function up to small terms.
  - The correction for v₁ adjacent to u₁ contributes 2d·Σ_{u∼v}[a_u]₂a_v.
  - So the relative variation is ≈ 8j/n², and the cost is fine up to n^{2/3}.
- *One coincidence at each end.* Leading term (Σ_ua_us_u)², a stratum function (Σa_us_u = dΣa − Σa²).
  - The excluded adjacent pairs remove ≈ d²·R′₂ with R′₂ := Σ_{u∼v}a_ua_v.
  - R′₂ has minimum 0 and uniform mean ≈ nd(4j/n)² = 16j²d/n.
  - So E − min ≈ 16j²d³/n against a class size ≈ 16j²d²: relative variation ≈ d/n.

*Cost.*
- Lemma UW (over-weighted, r = c_{ℓ−2}/c_ℓ ≈ (μ/ℓ)²): ≈ (μ/ℓ)²·16ℓ²d³/(n·n²d⁴) = 16μ²/(n³d) ≈ d³/n³ per level.
- Over ≈ μ levels (≤ 2 visits each) that is ≈ d⁵/(4n³).
- This is the **same n^{3/5} horizon** as the omitted k ≥ 3 anchors and as the m = 4 cap.

*The k = 1 class, for comparison.* Its R′₂ term has coefficient ≈ 2d² and weight ratio μ/ℓ, so it costs ≈ d⁵/(4n³)·(ℓ/μ)
summed, i.e. O(d³/n²) once the 1/ℓ is summed. That is fine up to n^{2/3}, consistent with NC*'s crude 96jd²K bound
(which used max R₂ rather than E R₂).

**Conclusion.**
- The realistic target for route 1″ is a **repaired PC-c: a constructive exact sampler for d ≤ n^{3/5−δ}** (cap m = 4),
  a polynomial factor past √n.
- PC-c′ (n^{2/3}) would also need R′₂ as a slice coordinate, or the k ≥ 2 classes equal-weighted. Recorded as an
  obstruction to the current design at n^{3/5}, not a proof that n^{2/3} is impossible.
- These are leading-order estimates. The repaired-PC-c lemmas (N₂'s E − min bound, (★) with U′, item 11′, and the
  unchecked items) are the next work, each with exact enumeration checks.

## Items 3, 4–7 and the Λ₀ tail (iteration 118)

*Item 3 (INIT, cap m = 4).* 𝒜 = {ℓ_u ≤ 2 ∀u, M_{uv} ≤ 4, Λ ≤ H := ⌊nd/24⌋}. First moments:
- triple loops: n·C(d, 6)·15/(M − 6)³ ≤ (1 + o(1))d³/(48n²);
- 5-fold edges: C(n, 2)C(d, 5)²·5!/(M − 10)⁵ ≤ (1 + o(1))d⁵/(240n³);
- E[j₀] ≤ C(n, 2)C(d, 2)²·2/((M − 1)(M − 3)) ≤ (1 + o(1))d²/4, E[t₀] ≈ d³/(12n) and E[w₀] ≈ d⁴/(48n²). So
  E[Λ₀] ≤ (1 + o(1))d²/4, and Markov gives P(Λ₀ > nd/24) ≤ 6d/n(1 + o(1)).
So P(𝒜ᶜ) = o(1) for d ≤ n^{3/5−δ}. No concentration (Lemma INIT (4)) and no per-vertex cap is needed. ✓

*The Λ₀ tail (Theorem IV's "Chebyshev").* Restrict to runs with Λ₀ ≤ Cμ. Then success ≥ P(𝒜, Λ₀ ≤ Cμ)·exp(−E[Σκ | ·]) by
the conditional form of COMB′'s Jensen step. Markov gives P(Λ₀ > Cμ) ≤ 1/C, and the level sums run to Cμ instead of
μ + 10√μ, which changes only constants. Up-moves above Cμ have probability O(d/n) per step, and their losses are
bounded by the same per-level terms. ✓

*Items 4–7 (loop phase).* L strictly decreases (Lemma III.1), so there is ≤ 1 visit per level, and E[L₀] ≈ (d − 1)/2.
- *Per-step losses.* B-loop's within-stratum variation is relatively O(1/(nd)). The N-LJ under-weighting and F-loop's
  freeness are O(1/(nd)) as well (exact formulas, machine-checked: b_loop_check.py, nlj_check.py, f_loop_check.py).
- *The j-term (§57(b)).* Phase-L strata (L, D₂) do not fix j. B_loop's relative slope in j is 4/(nd²), and j ∈ [0, H],
  so mean − min ≤ 4(H − μ)/(nd²) ≤ 1/(6d) per step, and ≤ 1/12 over E[L₀] steps.
- *Coincidences.* Those created by loop switchings change j, t and w but not the phase-L stratum.
- *Total.* O(1/n) + 1/12 + o(1). This is robust: even a constant-factor error in any per-step bound leaves it O(1). ✓

## Item 11′: resolution plan (iteration 118)

*Principle.* Write W(y) = Σ_κ w_κN_κ(y) over anchor classes κ (source stratum × type × coincidence count). Then the
b-loss is Σ_κ w_κ(E N_κ − min N_κ)/Σ_κ w_κE N_κ, up to the equal-weight part.
- Weights need to be *equal* only between classes whose variations cancel in B: main and jump, whose 4-cycle
  dependence cancels. BR provides that.
- Every other class κ costs ≈ (w_κ/c)·(E − min)N_κ/B. If that class carries little mass over the run, it costs at
  most its mass share.
- For triple- and quadruple-part classes, (E − min)/B ≈ d/n² per step (§43, §54), so a weight ratio r costs ≈ r·d/n²
  per step and ≈ r·d³/n² in total. At d = n^{3/5−δ} that is r·n^{−1/5−3δ}.
- So under-weighting (r ≤ 1) is free, and **any r ≤ n^{1/5}** is affordable in the bulk.

*Design (repaired PC-c, m = 4, slices (t, w, q)).*
1. *Order.* Process slices in decreasing lexicographic order (w, t). Triple-part moves (t → t − 1) and quadruple-part
   moves (w → w − 1, j + 1) go to lex-lower slices, so a slice's multi-part inflow ι is known when it is processed.
2. *Balance.* In each slice, run BR (design D1) with masses m + ι_s − w_T(s)UB_T(s), and include ι in L. Then Σρ = 1 and
   (V2) hold by construction.
3. *Weights.* Take w_T(s) := min(c_t(s − 2), the maximal feasible value). Here c_t(·) is the source slice's own BR weight
   at the target level, a proxy for the target's weight.

*What must be proved (efficiency).*
- (i) *Slice comparability.* BR's c-profiles in slices that differ by one triple or quadruple agree within 1 + o(1) at
  every bulk level. Heuristic: the structural inputs differ by relatively O(1/(nd²)) per level (e.g. F changes by 6 per
  triple), and the σ-recursion compounds this over ≤ μ levels to O(μ/(nd²)) = O(1/n). Adding ι to the target only
  raises its c (BR's flows increase with the masses), which only lowers r.
  So r ≤ 1 + o(1) wherever w_T = c_t(s − 2).
- (ii) *Starved states.* Where feasibility forces a smaller w_T, r < 1 and the cost is free. Where only multi-part moves
  remain (j ≈ 0, t ≥ 1), ρ_T = 1 is forced and r may be large, but the mass reaching such states is
  ≈ P(a triple survives until the doubles run out) = O(t₀/μ) = O(d/n). The mass-share bound then costs O(d/n).
- (iii) *Created coincidences* that raise t or w (C-anchors across slices) go *up* in lexicographic order, against the
  processing order. Their weights are unknown when the target is processed, so *omit them from L*. They are
  coincidence anchors (k ≥ 1) into another slice, with flow share ≈ (rate of creating a triple from a double) ≈
  4·(2j/n)/n = 8j/n² per step: a new edge at u₁ lands on one of u₁'s ≈ 2j/n doubles with probability ≈ k_{u₁}/n.
  Their omission costs their mass share, ≈ Σ_{j≤μ} 8j/n² ≈ 4μ²/n² = d⁴/(4n²), which is **O(1) only up to √n**. (An
  earlier line here said d⁵/n²; corrected.) So this class must be kept in L at a lower bound on its true weight.
  - Its sources are in lex-lower slices processed later, so a monotone iteration (WA-iter over slices) is needed: start
    from L without these anchors, then recompute. Every iterate is exact; the efficiency of the limit needs (i)-type
    comparability.

*Verdict for 11′.* The resolution looks feasible: an order, a weight rule, slice comparability (i), a starved-mass bound
(ii), and a WA-iter pass for the upward coincidence classes (iii). Each piece is a lemma of the existing kind. Status
remains **G** until (i)–(iii) are written and checked.

## Item 11′ (i) and (iii): slice comparability, and an assume-and-verify mechanism (iteration 119)

**Lemma SC (slice comparability).** Let A and A′ be two slices whose BR inputs, level by level, satisfy
|log(B^A(u)/B^{A′}(u))| ≤ ε_B(u), |log(U_m^A/U_m^{A′})(u)| ≤ ε_U(u), likewise for U_J, and
|log(m′^A_u/m′^{A′}_u)| ≤ η_u. Assume (★) in both and κ_max := max κ ≤ 1/8. Then for every level s ≤ Cμ:
  |log(c^A_{s−1}/c^{A′}_{s−1})| ≤ sup_{t′≥s}(Σ_{u=s}^{t′}(ε_B(u) + ε_U(u) + ε_U(u + 1)) + η_{t′}) + ε_U(s) + 4κ_max(1 + C).
*Proof.*
1. By BR, c_{s−1} = x_s/(σ_sU_m(s)).
2. The cut recurrence gives T_s/(1 + κ_{s−1}) − κ_{s−2}T_{s−1}/(1 + κ_{s−1}) ≤ x_s ≤ T_s/(1 + κ_{s−1}).
3. For s ≤ Cμ, T_{s−1}/T_s ≤ 1 + σ_{s−1}/σ_s ≤ 2 + C. This holds because σ_{s−1}/σ_s = U_m(s)(1 + κ_{s−1})/B(s−1) ≈ s/μ.
   Hence x_s/T_s ∈ [1 − 2κ_max(1 + C), 1].
4. T_s/σ_s = Σ_{t′≥s}m′_{t′}·Π_{u=s}^{t′−1}B(u)/(U_m(u + 1)(1 + κ_u)). This is a positive combination, so its A/A′ log-ratio
   is at most the sup over t′ of the log-ratios of the summands. Each summand's log-ratio is
   ≤ η_{t′} + Σ_{u=s}^{t′−1}(ε_B(u) + ε_U(u + 1) + |log((1 + κ^A_u)/(1 + κ^{A′}_u))|).
5. The κ-terms are ≤ 2κ_max per level, but κ_u differs between A and A′ only through R_u, i.e. through the same ε's.
   So they add ≤ Σ(ε_B + 2ε_U) at most; absorb them into the sum. ∎

*Application to adjacent slices.* For (t, w, q) versus (t − 1, w, q) at the same level:
- F = nd² − nd − 4j − 12t − 24w changes by 12, so ε_B ≤ 24/(nd²)(1 + o(1));
- A₀ = nd − 4j − 6t − 8w − O(d) changes by 6, so ε_U ≤ 12/(nd)(1 + o(1)).
Summed over all ≤ H = nd/24 levels this is ≤ 1/2 + o(1), and over the mass-carrying range (≲ Cμ above s) it is O(d/n).
For the masses:
- outflow caps (design: w_TUB_T ≤ m′/2 where feasible) give η ≤ log 2;
- inflow ι only raises the target's c, which helps.
So **r = w_T/c_target ≤ c^{(t)}/c^{(t−1)} ≤ e^{1/2 + log 2 + o(1)} ≤ 4** in the bulk. ✓ (Quadruple-part moves are the
same with the w-coordinate.)

*(i) status:* proved, given the explicit t- and w-dependence of the count formulas (F-main, B-range″: exact formulas,
machine-checked).

**(iii) Upward coincidence classes: assume, then verify.** Main moves that create a triple from a double go from slice
(t − 1) to slice (t). That is against the processing order, so their weights are unknown when slice t is solved.
- *Assume.* While solving slice t, count this class in L at the assumed weight ĉ := e^{−2}·c^{(t)}_{target level} (a
  scalar fixed point within the slice, solved by iteration).
- *Verify.* After all slices are computed, compare every assumed weight with the actual weight h(src)ρ/UB of its
  source class. These are finitely many explicit numbers, polynomially many in n.
  - If all checks pass, every class enters L at or below its true weight, so (V2) holds. **Exactness is constructive
    and checkable.**
  - If some check fails, recompute with that class omitted. This is still exact, at higher cost.
- *Efficiency.* By Lemma SC, actual/assumed ≥ e^{2 − 1/2 − log 2 − o(1)} > 1 in the bulk, so the checks pass for large
  n. Within the bulk the class is then under-weighted by a constant factor ≥ e^{−2}. Its cost is
  ≤ (1 − e^{−2})·(E − min)N/B: a variation term of the C-anchor kind, which R1's q-slicing controls.
- **Correction (iteration 124): this cost claim is wrong.** An *under-assumed* weight (ŵ below the class's own true
  weight) costs (1 − ŵ/w)·share per step, not a variation term (exact_sampling.md §110). Here that is
  ≈ Σ_{j≤μ}2·8j/n² ≈ d⁴/n², unbounded past √n. Assume-and-verify is replaced by design G (Lemma WA-max: rates first,
  then h by max-iteration of any valid lower bound). Design G puts every class in at its true weight, so exactness is
  free and constructive.

**(ii) Starved states (where only multi-part moves remain): estimate, to be formalised.** The mass reaching
{j ≤ j₁, t ≥ 1} is ≤ E[#triples alive when j first drops below j₁].
- Triples are removed at per-step rate ≈ t/(j + t), the share of multi-part moves.
- So E[t at level j] ≈ t₀·(j/μ)^{1 − o(1)}.
- At j₁ = O(1) this is O(t₀/μ) = O(d/n).
The mass-share bound then costs O(d/n). This uses the per-step rate structure at the BR solution, which by Lemma SC is
within constant factors of the ideal.

**Status of 11′.** (i) is proved, (iii) has a specified mechanism that keeps exactness constructive, and (ii) is an
estimate still to be formalised.

## (★) under design D1 (iteration 119) — V

With U′_m := UB_m − N₁,lo and U′_J := UB_J − N₂,lo:
- *The lower side of (★).* σ′_s/σ′_{s−1} = B_lo(s − 1)/(U′_m(s)(1 + κ′_{s−1})). This is ≥ the old value up to the κ-factor,
  since U′_m ≤ UB_m.
- *The upper side.* N₁,lo is a lower bound on a per-target count whose stratum average is ≈ (8d/n)UB_m(ℓ): lateral anchors
  come from the same level, and the aggregate count is |S_ℓ|·UB_m·P(one coincidence). Hence N₁,lo ≤ (8d/n)(1 + o(1))UB_m,
  so U′_m ≥ UB_m(1 − 8d/n(1 + o(1))). Likewise U′_J ≥ UB_J(1 − O(d/n)).
- So R′_s ≤ R_s(1 + O(d/n)) ≤ (128/27)(d/n)(1 + o(1)), while σ′_s/σ′_{s−1} ≥ (15/16)²·6(d − 2)²/(nd)(1 − o(1)).
(★) holds for 39 ≤ d ≤ n^{3/5} and n large, exactly as in item 11. Rate nonnegativity can in any case be checked when the
rates are computed. ✓

*Remark.* The assume-and-verify device of item 11′(iii) applies to every circular weight dependency in the design:
- k ≥ 2 classes at their true weights;
- multi-part weights relative to target slices;
- R1's cross-q weights.
Assume explicit lower-bound weights, compute all parameters, then check the finitely many assumptions. Exactness is
therefore constructive and checkable in every case. Only efficiency needs the asymptotic lemmas.

## A general loss principle, and a √n obstruction for route 1″ as designed (iteration 120)

**Loss principle (exact form of Lemma UW).** Split the anchors into a target stratum σ into classes κ: source stratum ×
type × coincidence count. All anchors of one class carry the same weight w_κ.
- Merge classes whose variations cancel and whose weights are equal: main and jump, by BR, form B_eq.
- An *under-weighted* class (w ≤ c) is merged into B_eq at weight c and (1 − r)cN subtracted. It costs
  (1 − r)(max N − E N)/B.
- An *over-weighted* class keeps its excess separately. It costs ≈ share_κ·(1 − 1/r)·relvar⁻_κ, where
  share_κ = w_κE N_κ/E W and relvar⁻_κ := (E N_κ − min_σN_κ)/E N_κ.
- These are just L := Σ (weight × per-class minimum) and E W = Σ (weight × mean), so the principle is exact.
- The min is over **all** states of the stratum, including extreme ones.

**The triple-part class.**
- The completed triple-source count is N_T = Σ_{edges uv}[((d − 1)(d − 2))² − 4c_{uv}(d − 2)² + 2c_{uv}(c_{uv} − 1)] (§45),
  with c_{uv} the codegree.
- Typical states have c ≈ d²/n. Clique-rich states in the same stratum (e.g. disjoint K_{d+1}'s carrying the given
  multi-edges) have c ≈ d − 1.
- So **relvar⁻_T ≈ 4/d**. (The max side is benign, which is why §43 under-weights. But over-weighting pays the min side.)

**Triples survive to the starved region.**
- *Rates.* In slice t, ρ_T/ρ_m ≈ (w_T/c_{j−1})·UB_T/UB_m ≈ (c_j/c_{j−1})·(12t·A²)/(4j·A²) when w_T = c_j (r = 1), and
  c_j/c_{j−1} ≈ j/μ below the bulk (from (PS)). So ρ_T/ρ_m ≈ 3t/μ, independent of j.
- *Survival.* Along the descent of j from ≈ μ to 0 (≈ μ main moves), E[Δt] ≈ −3t/μ per main move, so ≈ e^{−3}t₀ triples
  survive to j = 0, where t₀ ≈ d³/(12n).
- *The starved chain.* At (0, t) only triple-part moves remain, so ρ_T = 1 is forced and w_T = h(0, t)/UB_T. Since
  h(0, t) ≥ c^{(t)}_0·B and c^{(t)}_0 ≈ c^{(t−1)}_0 (Lemma SC), r ≥ B/UB_T ≈ μ/(3t) > 1: **over-weighted**.
  - (Contrary to pc_c_full.md II.3's remark that the starved end region is under-weighted.)
- *Its share.* At the target (0, t − 1), share_T ≈ w_TN_T/(w_TN_T + c₀B_eq) ≈ 1 once t ≲ t₀, since N_T/B_eq ≈ d/n and
  r ≈ μ/(3t).
- *Cost.* ≈ relvar⁻_T ≈ 4/d per step of the starved chain, over ≈ e^{−3}t₀ steps: **≈ d²/(60n)**.

**No choice of weights avoids it.**
- Raising r to remove triples earlier costs ≈ (1 − 1/r)·(4/d) per triple removed while over-weighted. That totals
  Θ(t₀/d) = Θ(d²/n) once a constant fraction of triples is removed that way.
- Keeping r ≤ 1 leaves ≈ e^{−3}t₀ survivors and the same Θ(d²/n).

**Obstruction (recorded).** Route 1″ as designed — strata sliced by (j, t, w, q) and L a per-stratum minimum — has
success probability e^{−Θ(d²/n)}. **So it gives polynomial time only for d = O(√n): no better than PC-b.** This
supersedes the n^{3/5} and n^{2/3} horizons of PC-c, PC-c′ and the iteration-117 plan, all of which missed the
over-weighted starved chain. Exactness (with design D1 and assume-and-verify) is unaffected.

**The structural fix: route 1‴ (Tri-slicing), open.**
- Add Tri (or Σ_{edges}c_{uv}) as a stratum coordinate. Then N_T = (nd/2)d⁴ − 12d²·Tri + 2Σc² + …, and with Tri fixed
  the remaining variation comes from Σc². That variation is ≤ 6d·Tri ≈ d⁴, so relvar⁻_T ≈ 1/(nd), and the starved
  chain costs O(t₀/(nd)) = O(d²/n²).
- The price: main and jump moves change Tri by O(d), so weights must match across Tri-slices. This is an R1-type slope
  analysis: c's Tri-slope comes from the cycle terms of B, of relative size O(d/(nd²)·…) per unit Tri.
- Whether 1‴ reaches n^{3/5} is the open question for the switching route. It was already named "the next structural
  step" in §69.
