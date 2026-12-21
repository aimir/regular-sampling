# Theorem DENSE: exact sampling of dense regular graphs (assembled write-up)

**Status (iteration 89).**
- This document assembles route 4′ into one argument for the dense band d ≥ cn.
- Every step is either proved in `exact_sampling.md` §73–§90 or written out here (§D4–§D6).
- It rests on two results from the literature whose *statements* I checked but whose *proofs* I did not:
  - Isaev–McKay, arXiv:2508.18731, Theorem 1.2;
  - Huber's linear Bernoulli factory, arXiv:1308.1562.
- It has not been independently verified. **It is not claimed as an established theorem.** The best result
  claimed as proved remains PC-b (`pc_b_theorem.md`).

## D1. Statement

**Theorem DENSE (existence form).** For every fixed c ∈ (0, ½] there is an algorithm with the following
properties. Given n and d with cn ≤ d ≤ (1 − c)n and nd even, it outputs a uniformly random d-regular graph on
[n] *exactly*, in expected time poly(n). By complementation this covers every d with min(d, n − 1 − d) ≥ cn.

"Existence form": the algorithm uses a finite set of constants (a cutoff m₁ and an error constant c_p) that
exist by Isaev–McKay Theorem 1.2. Their values are not computed, because the O(n^{−p}) constant there is not
explicit. Every other constant is explicit.

## D2. Algorithm DENSE-SAR

Constants, chosen in this order:
- λ := d/(n − 1) ∈ [c, 1 − c];
- ε = ε(λ) with H(ε) < ½·min(KL(ε‖λ), KL(1 − ε‖λ));
- (η₀, δ) small enough for TAME, with outlier fraction δ < ε/4 and (η₀ + 2δ)K(ε/2) < 1;
- η₁ ≪ η₀;
- p = 3;
- m₀ := max(m₁, C log n).

Write K_m := Π_{k≤m}(1 + c_p k^{−p})²(1 + k^{−2}).

A *node* is a partial graph: the rows of the exposed vertices. It determines the residual set R and the residual
degree sequence y. Write m := |R|.

Nodes are classified by y (thresholds use hysteresis: the conditions with ε, η₀, δ decide the zone, and
validity proofs use ε/2, 2η₀, 2δ):
- **BASE** if m ≤ m₀: U := N(y), computed exactly over degree multisets (Lemma BASE, cost 8^{m₀} = n^{O(1)}).
  Sample the rest exactly.
- **Z2** if at least δm residual degrees deviate from the bulk mean by more than η₀m: U := N(y) by BASE-counting
  (cost 8^m). Sample the rest exactly.
- **Z1** if some residual degree is < εm or > (1 − ε)m: expose such a vertex v.
  - U := Σ_S U(child_S) over all neighbourhoods S of v (≤ C(m − 1, εm) of them), computed recursively.
  - Sample the child ∝ U(child_S) by enumeration.
- **Z3** otherwise (tame by Lemma TAME): expose the lowest-indexed residual vertex.
  - U := F_p(y)·K_m, with F_p the Isaev–McKay Theorem 1.2 expression at the exact β*(y), and r₀, ℓ₀ fixed by p.
  - Take the step by SAR-BF (§82): the proposal q is the β*-conditional Bernoulli law mixed with η = 0.05
    uniform, the weight bound is B̃(y) = O(√m) (§86), and the factory is Huber's linear Bernoulli factory with
    δ = m^{−2}.

At the root, run SAR from y = (d, …, d). On rejection, restart.

## D3. Exactness

By Lemma SAR (§73) it suffices that, at every node with U > 0, Σ_S U(child_S) ≤ U(node), and U > 0 at graphical
nodes. Each zone:
- *BASE and Z2:* U = N, which is additive (N = Σ_S N(child)).
- *Z1:* equality, by definition.
- *Z3:* children are Z3, Z1, Z2 or BASE nodes. In every case U(child) ≤ (1 + c_p m^{−p})K_{m−1}N(child). (For Z1
  children, induct on the recursion: their leaves are Z3, Z2 or BASE nodes.) So
  Σ U(child) ≤ (1 + c_p m^{−p})K_{m−1}N(y) ≤ (1 + c_p m^{−p})²K_{m−1}F_p(y) ≤ K_mF_p(y)/(1 + m^{−2}) = U(y)/(1 + m^{−2}).
  This uses N(y) ≤ (1 + c_p m^{−p})F_p(y) from Theorem 1.2, which applies because y is tame (TAME, with the
  hysteresis constants).
- The SAR-BF step needs ρ ≤ 1 − δ (shown above) and w(S) ≤ B̃.
  - For Z3 children, w ≤ B̃ by R2′ (LIP, DETR, CUM).
  - For Z1/Z2 children of a Z3 parent, the child is still formula-valid under the hysteresis constants, so
    U(child) ≤ (1 + c_p m^{−p})²·F_p(child)K_{m−1}. Hence w ≤ (1 + c_p m^{−p})²B̃.
  - Use B̃′ := (1 + c_p m^{−p})²B̃. This is where c_p enters exactness (existence form).
- Leaves have U = 1. So every graph is output with probability exactly 1/U(root) (Lemma SAR), and the
  sampler is exactly uniform.

## D4. Acceptance probability

N(root)/U(root) = N(root)/(F_p(root)K_n) ≥ (1 − c_p n^{−p})/K_∞, and K_∞ < ∞. So the acceptance probability is
Θ(1), and the expected number of attempts is O(1).

## D5. Probability of reaching each zone (uniform measure; Lemma VISIT transfers it to SAR up to 1 + o(1))

Lemma VISIT (§80) gives P_SAR(reach node v) = U(v)/U(root) ≤ (1 + o(1))N(v)/N(root), so bounds for vertex exposure
of a uniform random d-regular graph apply.

*Adaptive order.* Z1 exposes extreme vertices out of order, so the residual set is R = R′ ∖ X, where R′ is the
fixed suffix of size m + |X| and X is the set of out-of-order exposed vertices.
- Every residual degree satisfies e(j, R ∖ j) ≥ e(j, R′ ∖ j) − |X|.
- On the event |X| ≤ εm/2, every Z1 or Z2 event at R implies the same event at the *fixed* suffix R′ with ε
  replaced by 3ε/2 and η₀ replaced by η₀/2. On that event, union-bound over the ≤ εm/2 + 1 possible sizes |R′|.
- The event |X| > εm/2 requires more than εm/2 Z1 exposures. Each needs an extreme vertex in a fixed suffix
  (again by this argument, with |X| ≤ εm/2 up to that time), so by KFOLD with k = εm/2 its probability is
  ≤ (Cn^{3/2}e^{−KL·m/2})^{εm/2}.

Per stage m (fixed suffix):
- Z1 with k extreme vertices: ≤ C(m, k)(Cn^{3/2}e^{−(m−1)KL})^k for k ≤ δm (KFOLD at s = n, where the root is
  regular and P(¬Typ) = 0). For k > δm, the first δm rows already give (Cn^{3/2}e^{−(m−1)KL})^{δm}.
- Z2: ≤ 2·8^{−m}/n² for m ≥ m₀ (JOINT, written in D6).

## D6. JOINT (written out)

Let A be the event that at least δm vertices of the fixed suffix R_m have |y_j − ȳ| > η₀m. Take s := min(n, m/c₁)
with c₁ := 2η₁²/(ln 8 + 3).
1. P(¬Typ_s) ≤ 2s·e^{−2η₁²s} ≤ 2s·8^{−m}e^{−3m} (HYP; it is 0 if s = n).
2. On Typ_s, the comparison principle (§89) gives P(A | prefix) ≤ P_β(A)/P_β(deg = y_s), with β = β*(y_s) of spread
   O(η₁). By Theorem 1.2, P_β(deg = y_s) ≥ e^{−(s/2)log(Cs)}.
3. Under P_β the edges are independent with p ∈ [λ − Cη₁, λ + Cη₁], so |E y_j − λ(m − 1)| ≤ Cη₁m ≤ η₀m/4.
   - If ȳ deviates from λ(m − 1) by more than η₀m/4, then more than half the vertices deviate by more than
     η₀m/4 in the same direction. That event is contained in the event below, with (δ, η₀) replaced by (½, η₀/4).
   - Otherwise some J ⊆ R_m with |J| = δm/2 has all deviations > η₀m/2 in one direction, say upward. Then
     Σ_{j∈J}(y_j − E y_j) ≥ |J|η₀m/4.
   - Σ_{j∈J}y_j = 2e(J) + e(J, R_m ∖ J) is a sum of ≤ |J|m independent Bernoullis with weights ≤ 2. Hoeffding gives
     P ≤ exp(−2(|J|η₀m/4)²/(4|J|m)) = exp(−δη₀²m²/64).
   - A union over J (≤ 2^m sets) and two directions gives P_β(A) ≤ 4·2^m·e^{−δη₀²m²/64}.
4. Combining: P(A) ≤ 2s·8^{−m}e^{−3m} + e^{(m/(2c₁))log(Cm/c₁)}·4·2^m·e^{−δη₀²m²/64} ≤ 2·8^{−m}/n² for m ≥ m₀ = C log n
   with C large. ∎

## D7. Expected running time

Per attempt, sum over stages m = n, …, m₀:
- *Z3 steps:* at most one per stage on the sampled path. Each costs O(B̃′m²) factory coins. Each coin costs one
  proposal (O(m²) by DP) plus evaluating w(S) to the needed precision: β*(child) by Newton (O(m³) per
  iteration), |Q_w| (O(m³)), and the cumulant terms (polynomial in m for fixed ℓ₀, r₀). Rejection sampling of the
  child costs O(B̃′) proposals. In total poly(n) per stage.
- *Z1:* reaching a Z1 node with k extreme vertices has probability ≤ (1 + o(1))·C(m, k)(Cn^{3/2}e^{−(m−1)KL})^k, and the
  cost is ≤ e^{kH(ε)m}·poly(n). The expected contribution is
  ≤ Σ_k C(m, k)(Cn^{3/2}e^{−(KL−H)m})^k·poly(n) ≤ ((1 + Cmn^{3/2}e^{−(KL−H)m})^m − 1)·poly(n) = o(1)
  for m ≥ C log n, since KL > 2H.
- *Z2:* ≤ 2·8^{−m}/n²·8^m·poly(m) = O(poly(m)/n²) per stage.
- *BASE:* once per attempt, at cost 8^{m₀}·poly = n^{O(1)}.

Summing over ≤ n stages and O(1) attempts gives expected time poly(n). ∎

## D8. Dependencies and what is not proved here

| item | where | status |
|---|---|---|
| SAR exactness | §73 | proved |
| ENT-SA, ENT-SA′, PB, SUP | §74–§78 | proved |
| BASE | §77 | proved |
| VISIT | §80 | proved |
| HYP, R3(a, b) | §81 | proved (with Hoeffding 1963 and Chvátal 1979) |
| SAR-BF | §82 | proved, given Huber's factory |
| DETR, LIP, QINV, CUM (R2′) | §83–§86 | proved |
| TAME | §88 | proved |
| comparison principle, DOM, KFOLD | §89–§90 | proved (DOM given Theorem 1.2) |
| JOINT | D6 | written here |
| adaptive order | D5 | written here |
| **Isaev–McKay Theorem 1.2** | literature | statement checked, proof not |
| **Huber linear Bernoulli factory** | literature | statement checked, proof not |

Known soft spots that need an independent check:
1. The hysteresis bookkeeping between zones: which ε, η₀, δ is used where.
2. The SAR-BF bound for Z1/Z2 children of Z3 parents, which uses formula validity under the hysteresis
   constants.
3. Exact real arithmetic for the coin comparisons (lazy bits; standard but unwritten).
4. The claim that Theorem 1.2's constants are uniform over C-tame sequences on K_m for all m ≥ m₁. This is
   asserted by the paper's §1.1 "discipline" for O(·) but I have not verified it in the proofs.

## D9. Scope

- **Covered (if the above holds):** c·n ≤ d ≤ (1 − c)·n for each fixed c > 0. With complementation this is the
  dense band in the goal's partial-credit list.
- **Not covered:**
  - n^{2/3} ≲ d = o(n). Here the residual density λ = d/n → 0, Theorem 1.2's condition Λ ≥ Bm^{σ−1} fails once
    m ≲ λ^{−1/(1−σ)}, and the leftover sparse problem needs a sparse end-game.
  - PC-c′ (d ≤ n^{2/3−δ}) is written but unverified.
  - PC-b (d ≤ C√n(log n)^{1/4}) is proved.
- **Gap to the full goal:** o(n) > d ≳ n^{2/3}, plus verification of PC-c′ and of this document.

## D10. Review 1 (iteration 90): issues found and fixes

A line-by-line pass over D2–D7. None of the issues is structural. Each is fixed below, and §D2's constants are
amended accordingly.

1. **Hysteresis constants (soft spot 1), made precise.**
   - Zones are decided with (ε, η₀, δ). Formula validity is always invoked through TAME with (ε/2, 2η₀, 2δ).
   - A child's degrees and its bulk mean move by ≤ 1 from the parent's:
     - a Z3 parent's child has all degrees ≥ εm − 1 ≥ (ε/2)m;
     - its outliers at deviation 2η₀m form a subset of the parent's outliers at deviation 2η₀m − 2 ≤ η₀m, so there
       are < δm of them.
   - So every child of a Z3 node satisfies TAME's hypotheses with (ε/2, 2η₀, 2δ).
   - **Amend D2:** choose (η₀, δ) with 2δ < ε/4 and (2η₀ + 4δ)·K(ε/2) < 1.
   - The same argument covers soft spot 2 (SAR-BF weights for Z1/Z2 children of Z3 parents): such children are
     formula-valid, so U(child) ≤ (1 + c_p m^{−p})²F_p(child)K_{m−1} and w ≤ B̃′.
2. **The cost of Z1 recursion includes non-Z3 grandchildren.** U at a Z1 node is an exact sum. Its children can
   themselves be Z1 (nested, counted by KFOLD) or Z2 (exact counting, cost 8^m).
   - A Z2 child of a Z1 parent requires the parent to have ≥ δm − 1 outliers at deviation η₀m − 2. By JOINT with
     (δ/2, η₀/2) that has probability e^{−Θ(m²)}, against cost C(m, εm)·8^m. Negligible.
   - Vertices can *become* extreme during the recursion (degree in [εm, εm + k] at the start). Count them in
     KFOLD with threshold 2ε, since k ≤ εm in the relevant range. **Amend D2:** require H(ε) < ½KL(2ε‖λ).
3. **The proposal must be exactly computable.** β*(y) is irrational. Use a rational β̃ with ‖β̃ − β*‖_∞ ≤ m^{−4}
   (Newton's method converges quadratically in the tame region).
   - Define q from β̃, the *same* q for sampling and for w(S) = U(child)/(q(S)U(y)).
   - The R2′ bound used M_β(y) = M*(y) at β = β*. With β̃, M_{β̃}(y)/M*(y) ≤ exp(Σ_{j<k}|Δ(β_j + β_k)|·1 + …) ≤ e^{m²·2m^{−4}} = 1 + o(1),
     so B̃ gains a factor 1 + o(1). Absorb it into B̃′.
4. **Exact comparisons.** Every coin compares V ~ Unif(0, 1) with a computable real (w(S)/B̃′, or U(child)/U(node)).
   Generate V's bits lazily and compute the real to increasing precision.
   - P(more than t bits are needed) ≤ 2^{−t+O(1)}, so the expected precision is O(1) beyond the working precision.
   - Each evaluation at precision t costs poly(m, t). This is standard (e.g. the "lazy evaluation" device for
     exact acceptance–rejection) and is recorded as a remark.
5. **Cost of evaluating F_p.** In the dense case σ can be taken arbitrarily close to 1. With p = 3 this gives
   ℓ₀ = 8 and r₀ = 6.
   - κ_r(R_{ℓ₀}(Y)) is a finite sum over connected Wick pairings of r copies of ≤ (m²/2)·ℓ₀ monomials, with
     covariance entries from Q_w^{−1}. That is O(m^{2r₀}·C(ℓ₀, r₀)) = O(m^{12}) arithmetic operations.
   - Polynomial, but heavy. Fine for the theorem.
6. **VISIT corollary for Z1 nodes.** U(Z1 node) is the exact sum of its children's U. By induction from the
   leaves (Z3 with F·K ≤ (1 + c_p m^{−p})NK, Z2/BASE with U = N), U(Z1 node) ≤ (1 + c_p m^{−p})K_{m−1}N. So VISIT's
   (1 + o(1)) comparison holds at Z1 nodes too.
7. **Checked and correct as written.**
   - D3's chain Σ U(child) ≤ U(y)/(1 + m^{−2}).
   - D4's acceptance ≥ (1 − o(1))/K_∞.
   - D6's Hoeffding constant: the sum has ≤ |J|m terms with ranges ≤ 2, so the exponent is
     2(|J|η₀m/4)²/(4|J|m) = |J|η₀²m/32 = δη₀²m²/64.
   - D7's Z1 sum (binomial theorem).

**Status after Review 1.** No structural gap found. The amendments are bookkeeping: hysteresis constants, the
2ε threshold, the rational proposal, and lazy comparisons. Theorem DENSE remains *assembled but not
independently verified*, and dependent on Isaev–McKay Theorem 1.2 and Huber's factory, whose proofs I have not
checked. Not claimed.

## D11. Simplification (iteration 94)

The weight bound B̃ in D2 and D3 can be replaced by the constant B* = 2e^{K₃} of Lemma TILT (exact_sampling.md §94).
TILT uses Lemma SWAP, an exact switching identity, together with Isaev–McKay Theorem 1.4 (single-edge
probabilities); it does not use the R2′ cumulant analysis. The constant K₃ is existence-form, like c_p, so the
theorem's form is unchanged. The explicit-constant route (LIP, DETR, QINV, CUM) remains valid as an alternative
in the dense case.
