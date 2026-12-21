# Theorem FULL: exact uniform sampling of d-regular graphs for every d (assembled argument)

**Status (iteration 99).**
- This document assembles route 4′ (sequential acceptance–rejection over vertex exposure, `exact_sampling.md`
  §73–§98) together with PC-b (`pc_b_theorem.md`) into one argument for **every** 1 ≤ d ≤ n − 1.
- It depends on results from the literature whose statements I checked but whose proofs I did not:
  - Isaev–McKay, arXiv:2508.18731, Theorems 1.2 and 1.4;
  - Huber's linear Bernoulli factory, arXiv:1308.1562;
  - the success-probability bounds of a McKay–Wormald-type sampler (McKay–Wormald 1990; Arman–Gao–Wormald,
    arXiv:1905.03446, Lemmas 8 and 16).
- Several steps are written at outline level; see §F7.
- **It has not been independently verified and is not claimed.** The best result claimed as proved remains
  PC-b (d ≤ C√n(log n)^{1/4}).

## F1. Statement

**Theorem FULL (existence form).** There is an algorithm that, given n and 1 ≤ d ≤ n − 1 with nd even, outputs an
*exactly* uniformly random d-regular graph on [n] in expected time poly(n).

"Existence form" means that the algorithm uses finitely many constants that exist by the cited asymptotic theorems
(whose O(·) constants are not explicit) but are not computed: a cutoff m₁, an error constant c_p, a weight bound
B*, and a fallback-excess constant Γ.

*Reductions.*
- Complementation gives d ≤ (n − 1)/2.
- Fix α₀ := 1/4.
  - For d ≤ n^{α₀} ≤ C√n(log n)^{1/4}, use PC-b (proved).
  - For n^{α₀} ≤ d ≤ (n − 1)/2, use Algorithm SAR-FULL below, with σ := 1/8.

## F2. Algorithm SAR-FULL (n^{1/4} ≤ d ≤ (n − 1)/2)

Write λ := d/(n − 1). The vertices are exposed one at a time; a node is a partial graph, with residual set R
(m := |R|) and residual degrees y. For each vertex, ratio r_j := y_j/(λ(m − 1)).

*Constants, in order:*
- ε, K, defining the inner band [ε, K], outer band [ε/2, ε) ∪ (K, 2K], and formula band [ε/4, 4K];
- (η₀, δ) for TAME-λ in the formula band;
- η₁ for JOINT-λ;
- p := 3 and σ := 1/8;
- λ₀ := c/(2K⁴), the sparse/dense split;
- m₀ := max(m₁, C log n).

*Node types:*
1. **BASE** (m ≤ m₀): U := N(y), exact counting over degree multisets; sample the rest exactly.
2. **HAND-OFF** (λ(m − 1) ≤ 2Bm^σ, the first level where the residual degree drops to this value, and no severe
   vertex): run a McKay–Wormald-type sampler once (f/b-rejection with stratum bounds). U := 1/c_y, with c_y
   computed by the CPROB recursion (§96).
3. **FALLBACK** (some vertex severe, i.e. ratio ∉ [ε/2, 2K], or more than δm outliers at deviation > η₀λm):
   - if λ ≥ λ₀: BASE counting (cost 8^m);
   - if λ < λ₀: the McKay–Wormald-type sampler with U := 1/c_y, as in 2.
4. **OUT-OF-BAND** (no fallback condition, some vertex outside the inner band): expose the most extreme out-of-band
   vertex. The node is *implicit* (U := Σ_S U(child_S)) if some child can be a fallback node, and explicit otherwise
   (U := F_p(y)K_m).
5. **TAME** (otherwise): expose the lowest-indexed vertex; U := F_p(y)K_m, with F_p the Isaev–McKay Theorem 1.2
   expression at the exact β*(y).

*Steps:*
- *Explicit nodes:* SAR-BF (§82), with the proposal q = 0.95·(β*-conditional Bernoulli) + 0.05·uniform, weight bound
  B̃ = B* (TILT, §94; inflated by the implicit-child envelopes as in §95), and a Huber linear factory with
  δ = m^{−2}.
- *Implicit nodes:* repeat-until-accept with the nested Coin oracle (IMPLICIT, §95).
- *At the root:* start from y = (d, …, d). On rejection, restart.

Here K_m := Π_{k≤m}(1 + c_pk^{−p})²(1 + k^{−2})(1 + e^{−ck^{2σ}}). The last factor absorbs the expected fallback
excess (§98).

## F3. Exactness

By Lemma SAR (§73), with the extensions HANDOFF (§91) and IMPLICIT (§95), it suffices that:
1. Σ_S U(child_S) ≤ U(node) at every explicit node;
2. implicit nodes satisfy it with equality by definition;
3. the steps are performed with exactly the probabilities U(child)/U(node).

- *(1) Explicit nodes* (TAME, OUT-OF-BAND explicit; y formula-valid by TAME-λ).
  - Every child type satisfies U(child) ≤ (1 + c_pm^{−p})²N(child)K_{m−1}·(1 + E_unif[excess]):
    - formula children by Theorem 1.2;
    - implicit children by induction from their leaves;
    - HAND-OFF and FALLBACK children: U = N·(excess), with excess ≤ Γ (hand-off), e^{O((λm)³/m)} (sparse fallback)
      or exact (BASE).
  - The expected excess along descendants is ≤ e^{−ck^{2σ}}-small by QUEUE, KFOLD-λ and JOINT-λ (§97–§98).
  - Then Σ U(child) ≤ (1 + c_pm^{−p})²K_{m−1}N(y)(1 + …) ≤ U(y)/(1 + m^{−2}).
- *(3) Steps.*
  - *SAR-BF* (exact given Huber's factory) needs ρ ≤ 1 − m^{−2} (shown above) and w(S) ≤ B̃ for every S. The latter
    holds by TILT for formula-valid children, and by the IMPLICIT envelopes (SWAP on formula-valid children) for
    implicit children.
  - The rational proposal and lazy exact comparisons are as in dense_theorem.md D10(3, 4).
- Leaves have U = 1. So every graph is output with probability 1/U(root): **exactly uniform**.

## F4. Acceptance

U(root)/N(root) ≤ (1 + c_pn^{−p})K_n·(1 + o(1)). K_∞ is finite, and the hand-off factor Γ appears at most once
along any path. So acceptance is ≥ 1/(ΓK_∞(1 + o(1))) = Θ(1).

## F5. Expected running time (per attempt; O(1) attempts)

Sum over stages m:
- *TAME / OUT-OF-BAND explicit steps:* poly(m) each. That covers SAR-BF coins (B* = O(1) constant), Newton for β*,
  the evaluation of F_p (O(m^{2r₀}) with r₀ = 2⌈(1 + p)/σ⌉ − 2 = 62), and the factory overhead O(B*m²). Polynomial,
  with a large exponent.
- *Implicit steps:* e^{O(1)}·poly per exposed out-of-band vertex. The number of out-of-band vertices at a time is
  ≤ ελm/4 unless a fallback is imminent (QUEUE).
- *FALLBACK:* the cost is 8^m·poly (dense), or the hand-off sampler's poly(m)/P_succ (sparse). The probability is
  ≤ e^{−Θ((λm)²)} + e^{−Θ(δη₀²λm²)} (QUEUE plus KFOLD-λ, and JOINT-λ). Since (λm)² ≥ m^{2σ+…} and
  λ(m − 1) ≥ 2Bm^σ above the hand-off, the products are o(1/n), *provided m ≥ C log n*, which holds above BASE.
- *HAND-OFF:* once per attempt, poly(m)·Γ.

Total: poly(n).

## F6. Dependencies

| item | where | status |
|---|---|---|
| SAR, VISIT, BASE | §73, §80, §77 | proved |
| HANDOFF, IMPLICIT, CPROB | §91, §95, §96 | proved; IMPLICIT, CPROB and HANDOFF+CPROB inside SAR checked executably (harness) |
| SAR-BF | §82 | proved given Huber's factory |
| HYP, R3(a, b) | §81 | proved |
| MV, LIP-λ, TAME, TAME-λ | §84, §88, §92, §95 | proved |
| SWAP (i) exact identity | §94 | proved, checked |
| SWAP (ii), TILT | §94 | proved given Theorem 1.4 |
| DOM, KFOLD, KFOLD-λ | §90, §97 | proved given Theorem 1.4 |
| QUEUE | §98 | proved (deterministic) |
| JOINT / JOINT-λ | §100 | proved given Theorem 1.4 (row-exposure domination) |
| consistency (U ≈ N) | Theorem 1.2 | literature |
| fallback sampler FB (FB-B, FB-F, CPROB, FB-INIT) | §99, §101 | proved; FB-INIT via Lu–Székely's lopsided LLL for matchings (literature) |
| hand-off success bound (D ≈ m^{1/8}) | FB (excess e^{O(D)}; at D ≈ m^{1/8} that is e^{O(m^{1/8})}, see F10) | see F10 |
| PC-b (d ≤ n^{1/4}) | pc_b_theorem.md | proved |

## F7. Known soft spots (for the verification pass)

1. **JOINT-λ:** *resolved (iteration 101):* proved in exact_sampling.md §100 by row-exposure domination (TILT plus
   Bernstein). The comparison route outlined earlier fails for sparse λ and is recorded as a failed attempt there.
   Also: with p = 3 and σ = 1/8, F_p needs cumulants up to order r₀ = 62, at cost O(m^{124}). Taking p = 1, which
   makes K_n polynomial instead of bounded, gives r₀ = 30. Polynomial but absurd; fine for the theorem.
2. **The fallback sampler's success bound.** *Refinement (iteration 99):* split the sparse-side fallback by level.
   - Where λm ≥ C√m, BASE is a valid fallback: 8^m against e^{−Θ((λm)²)}, since (λm)² ≥ C²m.
   - Only the levels with λm < C√m (D < C√m) need a *sampler* fallback. There it suffices to have
     P_succ ≥ c·e^{−O(D³/m)}, because D³/m = D²·(D/m) ≪ D². The natural candidate is a McKay–Wormald/Gao–Wormald-type
     sampler without boosters (loops, triples and doubles phases with stratum f/b-rejection; c computable by CPROB),
     whose b-rejection loss is e^{−O(Δ⁴/M)} = e^{−O(D³/m)}.
   - *Open lemma FALLBACK-SUCC:* write this sampler for degree sequences with Δ ≤ 2KD, D ≤ C√m, and prove the
     success bound. It is standard counting, but not yet done.
   - **Update (iteration 100):** done in exact_sampling.md §99. Sampler FB has explicit, proved f̄ and b̲ (FB-F, FB-B),
     c is computable via CPROB, and the excess is e^{O(D)}. What remains is FB-INIT, the classical configuration-model
     estimate P(no loops, no multiplicity ≥ 3) ≥ ½e^{−(1+o(1))(λ₁+E₃)}, written here only in outline.
   - The original note follows, for sequences with Δ ≤ 2Kλm but Δ⁴ possibly ≫ M. The bound
   P_succ ≥ c·e^{−O(Δ⁴/M)} is taken from AGW Lemma 16 and the analogue of AGW Lemma 8. Whether Lemma 8's initial-set
   survival holds beyond Δ⁴ = O(M) has *not* been checked. If it fails, the excess is larger, and the race of §98
   must be redone (it has slack: excess exponent λ(λm)² against the rate (λm)²).
3. **Uniformity of Theorem 1.2's and 1.4's constants** over the formula band for all m ≥ m₁. This is asserted by the
   paper's §1.1 discipline; I have not checked it in the proofs.
4. **Bookkeeping of bands and hysteresis** in the implicit/explicit split, and the claim that formula-valid
   children cover all children of OUT-OF-BAND nodes except fallback ones.
5. **The race at the boundary λ ≈ λ₀** between the dense (BASE) and sparse (hand-off) fallbacks. Both should work
   in an overlap region, but the constants are not written.
6. Everything listed in dense_theorem.md D8 and D10.

## F8. What this would mean

If the soft spots are resolved and verified, this gives exact expected-polynomial-time uniform sampling of
d-regular graphs for **all** d, which is the goal's full resolution (a). As it stands it is an assembled argument
with outlined pieces and unverified literature dependencies. It is **not** claimed.

## F9. Review notes (iteration 101)

**Soft spot 5 (the λ₀ split) is removed.**
- Choose the fallback by level, not by λ: **BASE if D := λ(m − 1) ≥ C√m, FB otherwise.** C is chosen with C² ≥ 2·ln 8/c₀,
  where c₀ is the QUEUE rate constant.
- BASE: 8^m against e^{−c₀D²} ≤ e^{−2m·ln 8}.
- FB: excess e^{O(D)}, using D³/m ≤ C²D when D < C√m, against e^{−c₀D²}. Won for D ≥ D₀.
- Z2 fallbacks always use BASE, by JOINT-λ (rate Θ(Dm) ≫ m).

**Soft spot 4 (bands and the implicit horizon), checked.**
1. *Children of non-fallback nodes are formula-valid.* An OUT-OF-BAND or TAME node has all ratios in [ε/2, 2K] and
   < δm outliers at deviation η₀D. Its children have ratios in [ε/2 − 2/(λm), 2K + 2/(λm)] ⊂ [ε/4, 4K]. Their outliers at
   deviation 2η₀D are a subset of the parent's outliers at deviation η₀D (D10 argument). So TAME-λ with
   (ε/4, 4K, 2η₀, δ) applies to *every* child, including those classified as fallback. Hence the SWAP envelopes and
   TILT are valid for all children.
2. *Where the large factors appear.*
   - An FB-fallback child has U = N/P_succ, an excess e^{O(D)}. So its parent's envelope B_vZ_v, and the SAR-BF bound
     B̃ of the nearest explicit ancestor, must absorb e^{O(D)}. That costs e^{O(D)} work there.
   - Such nodes lie within O(1) steps of a fallback node, so they contain a vertex with ratio ≤ ε/2 + O(1/(λm)).
   - QUEUE's argument (§98) applies verbatim to such a vertex: it has been out of band and unexposed for ≥ T − O(1)
     steps. So these nodes are reached with probability ≤ e^{−c₀D²/2}.
   - The expected cost e^{O(D)}·e^{−c₀D²/2} is o(1/n) for D ≥ D₀.
   - Typical nodes never have fallback children within reach, so B̃ = O(1) there.
3. *Z2 children* have U = N exactly (BASE), so no envelope inflation. Computing them costs 8^m. That happens only at
   parents with ≥ δm − O(1) near-outliers, which by JOINT-λ (with η₀/2) has probability e^{−Θ(Dm)} ≪ 8^{−m}.

**Remaining soft spots after this review:**
- FB-INIT (classical; outline only);
- uniformity of the constants of Isaev–McKay Theorems 1.2 and 1.4 (literature);
- the items of dense_theorem.md D8 and D10;
- an independent verification of the whole chain.

## F10. Status after iteration 102

1. **FB-INIT is proved** (exact_sampling.md §101), given Lu–Székely's lopsided Local Lemma for matchings
   (arXiv:0905.3983, Lemma 1, Theorem 1 and Theorem 3).
2. **Caution on the hand-off.** The hand-off of §91/§96 needs the success probability bounded *below by a constant*
   1/Γ, because it occurs on every run, not only at rare nodes. FB gives only P_succ ≥ e^{−O(D)}. At the hand-off level
   D ≈ 2Bm^{1/8} that is e^{−O(m^{1/8})}, which is superpolynomial. So the hand-off needs a sampler with P_succ ≥ 1/Γ at
   D ≈ m^{1/8}, i.e. at Δ⁴ = o(M).
   - In that regime the McKay–Wormald 1990 DEG and AGW INC-GEN success bounds apply (AGW Lemmas 8 and 16:
     P_succ ≥ c·e^{−O(Δ⁴/M)} = c(1 − o(1))). Those are cited results that I have not reproved.
   - Alternatively, give FB a *loops phase* (l-switchings with explicit bounds) instead of rejecting loops. Its
     initial-set loss e^{−λ₁} ≈ e^{−D/2} is what makes P_succ small, and with a loops phase P_succ ≥ c. That needs one
     more explicit-bounds lemma (FB-L), of the same kind as FB-B and FB-F.
   - **Resolved (iteration 103):** exact_sampling.md §102 proves FB-L and FB′-SUCC, so the hand-off sampler FB′ has
     P_succ ≥ ½ − o(1) at D³/m → 0, given only Lu–Székely.
3. Remaining:
   - uniformity of the constants of Isaev–McKay Theorems 1.2 and 1.4;
   - the items of dense_theorem.md D8 and D10;
   - an independent verification of everything.

## F11. Self-review (iteration 104)

- **Gap found and fixed.** The rare-event bounds (KFOLD-λ, QUEUE, JOINT-λ) exposed rows at the root, with
  prefactors C√n per row. These fail when λm ≲ log n (λ → 0 slowly, or levels near the BASE cutoff).
- **Fix** (exact_sampling.md §103): expose at stage s = min(n, ⌈Lm/λ⌉). Typicality there fails with probability
  ≤ 8^{−m}e^{−2m}/n, and the prefactors drop to C√(Lm). All races of F5, F9 and §98 go through, using λm ≥ 2Bm^{1/8} ≫ log m.
- **Also checked in this pass:**
  - the sign in SWAP/TILT: N(x + e_a − e_b)/N(x) ≈ e^{β_b − β_a} and q(S′)/q(S) = e^{β_b − β_a}, so LR changes only through
    β*(c_S) − β;
  - the local-limit lower bound used in JOINT-λ step 4: by Darroch's theorem the integer mean of a Poisson-binomial
    is a mode, and Chebyshev gives P(S = μ) ≥ (3/4)/(4√V + 1);
  - QUEUE's 'more extreme' ordering: use the score max(ε/r, r/K).

## F12. Review (iteration 105): the Γ factor, and a check of Isaev–McKay's hypotheses for our nodes

1. **The Γ factor was missing from F2.** Hand-off children have U = 1/c = N/P_succ ∈ [N, ΓN] (Γ = 3 by FB′-SUCC). For
   superadditivity at their parents, every formula node above the hand-off must carry the factor: **U := Γ·F_p(y)·K_m**,
   not F_p(y)·K_m. Then:
   - Σ U(child) ≤ Γ(1 + c_pm^{−p})²K_{m−1}N(y)(1 + …) ≤ U(y)/(1 + m^{−2}), for children of every type:
     - hand-off children: U ≤ ΓN;
     - BASE and fallback children: U = N·(excess), with the excess absorbed as in F9;
     - formula children: U = ΓF·K.
   - The SAR-BF weight bound becomes B̃ = ΓB*.
   - Acceptance ≥ 1/(ΓK_∞(1 + o(1))), unchanged in order.
   - F2 is to be read with this correction.
2. **Isaev–McKay hypotheses at our nodes**, with host G = K_m (or K_m minus one edge, in SWAP's two-edge step), the exact
   β = β*(y) (so δ = 0), and n replaced by m:
   - (a) d_j ≤ g_j = m − 1: yes.
   - (b) |β_j − β_k| ≤ C: by TAME-λ in the formula band.
   - (c) Λ ≥ Bm^{σ−1}: above the hand-off, λ(m − 1) ≥ 2Bm^{σ}, and Λ = λ_res(1 − λ_res), with λ_res the residual density,
     which is within a factor 1 ± o(1) of λ outside Z2.
   - (d) Cheeger h(K_m) ≥ ⌊m/2⌋·… ≥ Λ^{−1}log²m: since h(K_m) ≍ m, this needs Λm ≫ log²m, which holds because
     Λm ≍ λm ≥ 2Bm^{1/8}. Also q(K_m) = m − 2 ≥ τ_Q m.
   - (e) ‖δ‖_∞ = ‖δ‖₁ = 0.
   - Theorem 1.4 additionally needs ‖δ‖₁ = O(Λn): trivial.
   - The constants n₀ and the O(·) depend only on (p, B, C, σ, τ_Q, ε) (the paper's §1.1 discipline, quoted in the agent
     report of iteration 80). So they are uniform over all our nodes with m ≥ m₁.
3. **Harness rule.** SAR-FULL itself cannot be run at small n (its constants are asymptotic). Every structural
   component has passed exact or Monte Carlo uniformity tests in the harness at small n:
   - SAR (exact path probabilities);
   - SAR-BF with an oracle factory (exact);
   - IMPLICIT with nested coins (Monte Carlo);
   - CPROB (exact rational propagation);
   - SAR plus HANDOFF to an f/b-rejection sampler (Monte Carlo).
   The asymptotic inequalities, the switching identity and the counting bounds were each checked numerically
   (results/*.txt).
4. **Adaptive order** (as in dense_theorem.md D5).
   - OUT-OF-BAND nodes expose vertices out of index order. So the residual set is R = R′ ∖ X, with R′ a fixed suffix and
     X the vertices exposed out of order.
   - Residual degrees satisfy e(j, R ∖ j) ≥ e(j, R′ ∖ j) − |X|. While |X| ≤ ελm/8, every band, Z2 or extreme event at R
     implies the corresponding event at the fixed suffix R′, with thresholds moved by ε/8. Union-bound over the
     ≤ ελm/8 + 1 sizes |R′|.
   - |X| > ελm/8 requires > ελm/8 vertices to have been out of band at fixed-suffix stages. By KFOLD-λ at stage
     s = min(n, Lm/λ) (§103) that has probability ≤ 8^{−m}e^{−m} + e^{−Θ((λm)²)}. This is the same order as the QUEUE
     events, and is paid for in the same way.

## F13. First line-by-line check (iteration 111)

The consolidated proof (full_proof.md) was checked line by line; exact_sampling.md §104 records the findings.
- **Gap 1:** F9(2)'s envelope argument covered the SAR-BF weights but not superadditivity at the nearest explicit
  ancestor of an FB-fallback node. That needs a *conditional* excess bound, which is false.
  - Fixed by Lemma LEAF-COIN: fallback U = N; the parent's coin is one FB run AND a computable coin; FB repeats on arrival.
  - Implicit nodes, B′ and the e^{−k^{1/4}} factor of K_m are gone.
- **Gap 2:** the ratio bands admit y_j = m − 1 in the dense range. Fixed by co-degree ratios; TAME-λ re-proved.
- **Gap 3:** row-exposure domination needs |J| ≤ η₁D_s. KFOLD-λ, JOINT-λ and QUEUE were re-derived. Z2 nodes in the FB
  regime now use FB via LEAF-COIN. The adaptive order is made rigorous (Lemma ORDER).
- F2–F5 and F9 are superseded by full_proof.md Part V.
