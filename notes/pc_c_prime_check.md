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
| 1–2 | Exactness: Theorem I (WA-cyc, WA-iter, WA-pt) | pc_c_full.md I.3–I.4, §18–§19 | exactness | — |
| 3 | INIT′ / INIT₅: P(𝒜) ≥ ½ | §47, §56, §69(3) | success | — |
| 4–7 | Phase L: F-loop, B-loop, N-LJ, LP | §37, §38, §48, §53 | success | — |
| 8 | F-multi, F-main, F-jump (forward counts, freeness) | §27, §32, §34, §52 | success | — |
| 9 | B-range″ (inverse count, variation) | §51, §57(a) | success | — |
| 10 | NC* with R1 (C-anchors) | §55, §60–§66, §68 | success | — |
| 11 | BR and (★) | §36, §56 | validity of rates (checkable), success | **V\*** (iteration 114; d ≥ 39; slice-inflow bookkeeping to check) |
| 12 | Multi-part under-weighting: UW, TRI, NT, NT′ | §43–§45, §54, §68, §69(12) | success | — |
| 12′ | RP and CODEG | §59, §67 | success | — |
| 13 | SV′ drift | §35, §58.3 | running time | **V\*** (iteration 114; needs d ≤ n/408, not n/64) |
| 14 | COMB / COMB′ (lumping, Jensen, visits per level) | §50, §56 | success | **V\*** (iteration 114) |
| — | Cap-boundary anchors | §59 | success | — |
| — | Chebyshev / second moment for Λ₀ | pc_c_full.md IV | success | — |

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
