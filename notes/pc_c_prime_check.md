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
| 11 | BR and (★) | §36, §56 | validity of rates (checkable), success | — |
| 12 | Multi-part under-weighting: UW, TRI, NT, NT′ | §43–§45, §54, §68, §69(12) | success | — |
| 12′ | RP and CODEG | §59, §67 | success | — |
| 13 | SV′ drift | §35, §58.3 | running time | — |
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
