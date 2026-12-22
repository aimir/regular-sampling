# Explicit constants for Isaev–McKay (towards a constructive Theorem FULL)

**Why.** Theorem FULL is exact for every d only above an unknown constant threshold Θ₀. The reason is that its two
exactness inequalities depend on non-explicit constants:
- (E1) superadditivity at formula nodes;
- (E2) the SAR-BF envelope.

Those constants are the O(·) and n₀ of [IM] = M. Isaev and B. D. McKay, *Asymptotic enumeration of graph factors by
cumulant expansion*, [arXiv:2508.18731](https://arxiv.org/abs/2508.18731), Theorems 1.2 and 1.4. The user asked to
work out the constants (iteration 130). This file is the plan and the ledger.

**Effectiveness audit (done, iteration 130).** I read the whole TeX source (v1, 3918 lines) and checked every O(·),
Ω(·), "sufficiently small/large", "there is a constant" and o(1).
- **No ineffective step was found.** There is no compactness argument, no limit without a rate, and no proof by
  contradiction that yields no bound.
- Every hidden constant is a finite expression in:
  - matrix bounds that the paper itself states explicitly (Theorem A.1 = `matrixthm1`, from [mother, Lem. 4.9]);
  - the tameness constant C, through e^{3C} and e^{6C} (`lambdarange`) and 8e^{6C} (`ckbound`);
  - combinatorial counts at bounded cumulant order (pairings, graph shapes);
  - elementary inequalities (`boring`, with explicit exponents 1/5 and 1/24).
- The two imported theorems are already explicit:
  - `daughterthm` (Isaev, [arXiv:2508.16952](https://arxiv.org/abs/2508.16952)): needs 0 < α ≤ 1/100 and gives
    |K| ≤ e^{(100α)^{s+1}} − 1;
  - `Deltabound` (Isaev–McKay–Zhang, JCTB 172 (2025)): a derivative bound with no hidden constant.
- So making the constants explicit is long, but not blocked.

**What FULL needs (scope).**
- Hosts G ∈ {K_m, K_m − e, K_m − e − e′}. Theorem 1.4 is proved from Theorem 1.2 with p = 1 on G − uv (paper §6), and
  FULL's (IM2′) applies Theorem 1.4 on K_m − av.
- β is C-tame, and Λ ≥ Bm^{σ−1}.
- ‖δ‖_∞ ≤ 1 and ‖δ‖₁ ≤ 2 (δ = 0 for (IM1)).
- *Target statement (EIM).* For explicit functions m₀*(p, B, C, σ) and c_p*(p, B, C, σ): for every m ≥ m₀* and every such
  (G, d, β),
  |log N(G, d) − log F_p(G, d)| ≤ c_p*·m^{−p}.
  The edge-probability version is |θ_uv| ≤ c₁*/(Λm).
- *Parameter choices to fix early* (they set how many cumulants must be tracked):
  - p = 1 suffices for FULL. K_m := Π(1 + c_p*k^{−1}) grows like m^{c_p*}, which keeps U(root)/N(root) polynomial.
  - σ = 1/8 as in FULL. Then ℓ₀ = 2⌈2/σ⌉ = 32, r₀ = 30, r₁ = ⌊8/σ⌋ = 64 and ℓ₁ = ⌊22/σ²⌋ = 1408.
    - σ could be raised by handing off to FB′ earlier. FB′ needs D ≲ m^{1/3}, so σ = 1/4 is possible. That gives
      ℓ₀ = 16, r₀ = 14, r₁ = 32.
  - ε < σ/16 (paper's constraint). ε enters only exponents, but every "n ≥ n₀(ε)" then has an explicit form.

## Dependency map (paper labels; "explicit-ready" = constants can be read off; "work" = needs derivation)

| Paper result | What it gives | Hidden constants and their source | Specialisation to K_m-type hosts | Status |
|---|---|---|---|---|
| Thm A.1 `matrixthm1` | ‖M⁻¹‖_∞, ‖M⁻¹ − D⁻¹‖_max, T with TᵀMT = I and bounds on T, T⁻¹ | **explicit formulas** in μ_min, d_min, d_max, r | M = Ã: μ_min ≥ (m − 2)e^{−6C}Λ/(Λm) scale; r from QINV | explicit-ready |
| Thm A.2 `oddpaths`, A.3 `shortpaths` | edge-disjoint short odd walks and short paths | δ, L | K_m: explicit (L = 3, δ = 1/8 by direct construction) | trivial for K_m |
| Lemma `lambdarange` | e^{−3C}λ ≤ λ_jk ≤ e^{3C}λ | "large enough n" makes a (1 + o(1)) ≤ e^{C} | explicit n₀ from ‖δ‖₁ ≤ 2 | explicit-ready |
| Lemma `ckbound` | \|c_ℓ(λ)\| ≤ 8e^{6C}Λ | none | — | explicit |
| Lemma `boring` | \|1 + λ(e^{ix} − 1)\| ≤ e^{−Λ\|x\|²/5}, ≤ e^{−Λx²/2 + Λx⁴/24} | none ("routine", proofs omitted) | write the proofs | work (small) |
| Thm `isserlis`, `cums` | Wick formula; cumulants as connected pairings | none | — | explicit |
| Lemma `exactcum`, Thm `maxcumcor`, `cumdiff` | κ_r(Y) = O(n^{r+1})·max ΠC_ℓ; cumulant differences | (i) covariance bounds (covarbounds): O(1) and O(1/n) from Ã⁻¹ (Thm A.1); (ii) number of graph shapes and pairings at order r ≤ r₁, ℓ ≤ ℓ₁: explicit, e.g. ≤ (rℓ₁)!·… | — | work (counting) |
| Lemma `quadform` | Ã positive definite, eigenvalues Θ(1), T bounds, Y_jk covariances | Thm A.1 and `lambdarange` | K_m: signless Laplacian, QINV explicit | explicit-ready |
| Lemma `applydaughter` | E e^{R̃(TX̂)} = (1 + O(n^{−p}))·exp(Σ_{r≤r₁}κ_r/r!) | Δ̂_t bounds via `Deltabound` (explicit) with b = max(‖T‖₁, ‖T‖_∞), t₂; α = n^{−σ/2+4ε} must be ≤ 1/100, which gives an explicit n₀ | — | work (medium) |
| Lemma `truncatedsum` | truncate R̃ to ℓ₁ terms; replace X̂ by X | "ρ → 0, n large"; moments of truncated vs full Gaussian differ by e^{−Ω(n^{2ε})} ([mother, Lem. 4.1]) | — | work: needs [mother, Lem. 4.1] explicitly |
| Lemma `better`, Thm `genbox`, Thm `inbox` | cumulant sizes O(n^{1−⌈r/2⌉σ}); the box integral | `maxcumcor`'s constants | — | work (follows) |
| (J0est) | J₀ = Θ(1)^n(Λn)^{−n/2} | \|A\| bounds via eigenvalues, and e^{O(n^{1−σ})} from cumulants | — | explicit-ready |
| Lemmas `firstcut`, `secondcut` | far regions: e^{−Ω(n^{1+ε})}J₀, e^{−Ω(n log²n)}J₀ | δ, L of `oddpaths`/`shortpaths`; volume factors (2π)^n·2^n | K_m: direct | work (small) |
| Lemma `thirdcut` | e^{−Ω(n^{2ε})}J₀ | b(η), b′, η̄, η̌ (from Thm A.1 applied to A_m); Schur complement \|I + Ǎ\| = e^{Ω(m)}; [HePan, Thm 1.1] (deleting a vertex lowers q by ≤ 1) | K_m − M: still complete; q explicit | work (medium) |
| Cor `bigLambda` | dense case σ > 1 − 2ε: no part 2 needed | — | — | explicit-ready |
| Lemma `goodplaces` | localisation of the remaining mass | u from Thm A.1 (T⁻¹ entries) | — | explicit-ready |
| §4.3 `redistribution`, `fewcumulants`, `cumdifference`, Cor `Ibound` | shifted-box integrals I(φ₁..φ_m) = O(e^{−mΩ(n^ε)})\|A\|^{1/2}J₀ | the same machinery as §3 plus `cumdiff`; S₁ bounds (eq. S1bound) | — | work (largest piece) |
| App. B Thm `MishaMagic` and its 6 lemmas | the tiling bound \|∫_{B−U_n(ρ)}H\| ≤ ∫_{B_abs}\|H\| + Σ_j(n‖M‖_∞)^jL(j) | "ζ, ρ sufficiently small" relative to the implicit constants of (M_property); no other hidden constant in the conclusion | — | work (medium; geometric) |
| Thm `boxingOK` | ∫F = (2 + O(e^{−Ω(log²n)}))J₀ | the above | — | assembly |
| Thm 1.2 (`mainthm`) | the formula with error O(n^{−p}) | the above | — | assembly |
| Thm 1.4 (`edgeprob`) | P(uv) = (1 + O((Λn)^{−1}(‖δ‖₁ + 1)))λ_uv | Thm 1.2 with p = 1 on G − uv, and `cumdiff` | hosts K_m − e − e′ | assembly |

**External items still to obtain and check:**
- [mother, Lem. 4.1]: moments of a truncated Gaussian. M. Isaev and B. D. McKay, *Complex martingales and asymptotic
  enumeration*, Random Structures Algorithms 52 (2018).
- [mother, Lem. 4.9]: the source of Thm A.1, which is stated explicitly in [IM].
- [HePan, Thm 1.1]: algebraic bipartiteness under vertex deletion. For K_m-type hosts it is replaced by a direct
  eigenvalue computation.

## Order of work
1. Appendix A for K_m-type hosts; `lambdarange`, `ckbound`, `boring` with proofs.
2. Section 2: explicit `maxcumcor` and `cumdiff`, including an explicit count of shapes at order r ≤ r₁.
3. Section 3: explicit `applydaughter` (α and n₀), `truncatedsum` (with [mother, Lem. 4.1]), `genbox`, `inbox`.
4. Section 4 part 1: the three cuts, `goodplaces`.
5. Section 4 part 2 and Appendix B.
6. Assembly: explicit (EIM) and its edge version; then compute m₁, c_p, K₃ and Γ for FULL. Γ and C_FB are explicit
   already (§108). Restate Theorem FULL in constructive form.

Each step is recorded here with the explicit constant obtained and a proof of every inequality used. Where the paper
says "routine", the routine argument is written out. Numerical checks: (EIM) can be compared against exact counts for
small m (BASE), as a sanity check of the constants. It is not a proof.

## Step 1 (iteration 130): basic lemmas and matrix bounds, explicit

*Standing setting for all steps.*
- G is K_m minus a set of at most two edges (|E(G)| ≥ C(m, 2) − 2 ≥ m²/4 for m ≥ 4).
- β has spread max_jβ_j − min_jβ_j ≤ C, and ‖δ‖₁ ≤ 4. (Theorem 1.4's proof applies Theorem 1.2 on G − uv with the
  same β, which adds ≤ 2 to ‖δ‖₁, so 4 covers FULL's IM2′.)
- Λ := λ(1 − λ) ≥ Bm^{σ−1}, with λ := Σd_j/Σg_j ≤ ½.
- Notation: λ(x) := e^x/(1 + e^x), λ_jk := λ(β_j + β_k), w_jk := λ_jk(1 − λ_jk).

**E1 (= `boring`, with proofs).** For real x and 0 < λ < 1:
- the identity |1 + λ(e^{ix} − 1)|² = 1 − 2Λ(1 − cos x), which is ≥ 0 since 2Λ(1 − cos x) ≤ 4Λ ≤ 1;
- (a) |1 + λ(e^{ix} − 1)| ≤ exp(−(2/π²)Λ|x|²_{2π}), and 2/π² > 1/5;
- (b) |1 + λ(e^{ix} − 1)| ≤ exp(−½Λx² + (1/24)Λx⁴).
*Proof.*
- The identity: (1 − λ + λcos x)² + λ²sin²x = 1 − 2λ(1 − λ) + 2λ(1 − λ)cos x.
- (a) 1 − cos x = 2sin²(x̃/2) with x̃ := |x|_{2π} ∈ [0, π]. By Jordan's inequality, sin y ≥ 2y/π on [0, π/2], so
  1 − cos x ≥ 2x̃²/π². Then 1 − u ≤ e^{−u} gives |·|² ≤ e^{−4Λx̃²/π²}.
- (b) cos x ≤ 1 − x²/2 + x⁴/24 for all real x (alternating Taylor bound). Hence |·|² ≤ exp(−2Λ(x²/2 − x⁴/24)). ∎

**E2 (= `lambdarange`, explicit threshold).** Let m₀^{(2)} := ⌈(8/(B(1 − e^{−C})))^{1/(1+σ)}⌉. For m ≥ max(4, m₀^{(2)}):
e^{−3C}λ ≤ λ_jk ≤ e^{3C}λ, e^{−3C}(1 − λ) ≤ 1 − λ_jk ≤ e^{3C}(1 − λ), and hence e^{−6C}Λ ≤ w_jk ≤ e^{6C}Λ.
*Proof.*
1. *The edge average.* Summing d_j + δ_j = Σ_{k: jk∈G}λ_jk over j, the average λ̄ of λ_jk over E(G) equals
   λ + Σ_jδ_j/(2|E|). So |λ̄ − λ| ≤ 4/(2|E|) ≤ 8/m².
2. *Logistic ratios.* For s ≤ t: λ(t)/λ(s) = e^{t−s}(1 + e^s)/(1 + e^t) ≤ e^{t−s}, and
   (1 − λ(s))/(1 − λ(t)) = (1 + e^t)/(1 + e^s) ≤ e^{t−s}.
3. *Comparison.* All λ_jk, and their average λ̄, lie in [λ(2β_min), λ(2β_max)], an interval with argument spread ≤ 2C.
   Hence λ_jk ≤ e^{2C}λ̄ ≤ e^{2C}(λ + 8/m²).
4. *Absorbing 8/m².* 8/m² ≤ (e^C − 1)λ holds when m^{1+σ} ≥ 8/(B(e^C − 1)), because λ ≥ Λ ≥ Bm^{σ−1}. That gives the
   upper bound.
5. *The other bounds.* The lower bound uses (1 − e^{−C}) ≤ (e^C − 1) and is the binding one, which defines m₀^{(2)}. The
   bounds on 1 − λ_jk are the same with 1 − λ ≥ Λ. ∎

**E3 (= `ckbound`, with proof).** For ℓ ≥ 2 and 0 < λ < 1, the Taylor coefficients c_ℓ(λ) of
f_λ(z) := ln(1 + λ(e^{iz} − 1)) satisfy |c_ℓ(λ)| ≤ 8λ(1 − λ). Hence |c_ℓ(λ_jk)| ≤ 8e^{6C}Λ for m ≥ m₀^{(2)}.
*Proof.*
1. *Symmetry.* f_{1−λ}(z) = iz + f_λ(−z), because e^{−iz} + (1 − λ)(1 − e^{−iz}) = 1 + λ(e^{−iz} − 1). So
   |c_ℓ(1 − λ)| = |c_ℓ(λ)| for ℓ ≥ 2, and we may assume λ ≤ ½.
2. *Analyticity.* For |z| < ln(1 + 1/λ), which is ≥ ln 3 > 1, |λ(e^{iz} − 1)| ≤ λ(e^{|z|} − 1) < 1. So f_λ is analytic on a
   disc of radius > 1, and Cauchy's estimate gives |c_ℓ| ≤ max_{|z|=1}|f_λ(z)| ≤ −ln(1 − (e − 1)λ).
3. *Comparison.* g(λ) := 8λ(1 − λ) + ln(1 − (e − 1)λ) is concave on [0, ½], with g(0) = 0 and
   g(½) = 2 + ln((3 − e)/2) = 0.0403… > 0. So g ≥ 0 there. ∎
(Numerically the bound is loose: max|c_ℓ|/(8λ(1 − λ)) = 0.0625 over ℓ ≤ 39.)

**E4 (the quadratic form for K_m-type hosts).** IM define A by Σ_{jk∈G}c₂(λ_jk)(θ_j + θ_k)² = −½Λnθᵀ Aθ, and
c₂ = −½λ(1 − λ). Hence ΛnA = Q_w, the signless Laplacian of G with weights w_jk, and A = Q_w/(Λm) (here n = m). For
m ≥ max(12, m₀^{(2)}):
- diagonal: A_jj ∈ [e^{−6C}(m − 3)/m, e^{6C}(m − 1)/m];
- off-diagonal: 0 ≤ A_jk ≤ e^{6C}/m;
- least eigenvalue: μ_min(A) ≥ e^{−6C}(m − 6)/m ≥ ½e^{−6C};
- largest eigenvalue: μ_max(A) ≤ 2e^{6C}.

*Proof.*
- The entries follow from E2, since each j has between m − 3 and m − 1 neighbours.
- *Least eigenvalue.* θᵀQ_wθ = Σ_{jk∈G}w_jk(θ_j + θ_k)² ≥ w_min·Σ_{jk∈G}(θ_j + θ_k)² ≥ w_min·q(G)‖θ‖².
  - q(K_m) = m − 2, from the spectrum {2(m − 1), m − 2} of the signless Laplacian.
  - Deleting an edge subtracts (θ_j + θ_k)² ≤ 2‖θ‖², so q(G) ≥ m − 6.
- *Largest eigenvalue:* bounded by the maximal row sum. ∎

*Inputs to Theorem A.1* (`matrixthm1`, cited from [mother, Lem. 4.9] with explicit formulas): M = A, D = diag(A), and
- d_min ≥ e^{−6C}(m − 3)/m ≥ ½e^{−6C};
- d_max ≤ e^{6C};
- μ_min ≥ ½e^{−6C};
- r := e^{6C}/d_min ≤ 2e^{12C}.

So, for example, ‖A^{−1}‖_∞ ≤ (rd_max + μ_min)/(μ_mind_min) ≤ 4e^{12C}(2e^{18C} + 1). Parts (b)–(e) give the T-bounds by
substitution. *To do:* check [mother, Lem. 4.9]'s proof, or re-prove (a)–(e) directly. QINV (full_proof.md II.2) already
re-proves a version of (a).

*Check.* experiments/im_step1_check.py (results/im_step1_check.txt):
- E1 (a) and (b) on a 400 × 1201 grid in (λ, x): ratio ≤ 1, with equality at x = 0;
- E3 for ℓ ≤ 39 on 199 values of λ: ratio ≤ 0.0625. The concavity function's minimum on [0, ½] is 0 (at λ = 0);
- E4 on 200 random tame instances of K_m minus ≤ 2 edges: all bounds hold.

## Step 2 (iteration 131): explicit cumulant bounds

**Lemma QINV′ (inverse of a weighted signless Laplacian of K_m minus ≤ 2 edges).** Let G be K_m minus a set of at most
two edges, with m ≥ 7, and let Q = D + W be its weighted signless Laplacian with weights in [w_min, w_max] on E(G).
Put α := w_min/w_max and α″ := (m − 6)α/(m − 1). Then:
- |(Q^{−1})_jk| ≤ (3π_max/2 + 2P_max/α″)/D_min for j ≠ k;
- 0 < (Q^{−1})_jj ≤ (1 + π_max/2 + 2P_max/α″)/D_min;

where D_min ≥ (m − 3)w_min, π_max ≤ (m − 1)/(αm(m − 3)) and P_max ≤ 1/(α(m − 3)).

*Proof.* This is QINV's proof (full_proof.md II.2, corrected in §112) with three changes.
1. Degrees lie in [(m − 3)w_min, (m − 1)w_max].
2. P := D^{−1}W has P_jk ≥ α/(m − 1) on edges.
3. Any two vertices j ≠ j′ have at least m − 6 common neighbours outside {j, j′}. So Dobrushin's coefficient is
   ≤ 1 − α″.

Steps 3–5 of QINV are then unchanged: the series for (I + P)^{−1}, including its t = 0 term, and Q^{−1} = (I + P)^{−1}D^{−1}. ∎
(Checked: experiments/im_step1_check.py::qinv_prime_check, 300 random instances, max ratio 0.90.)

**Corollary COV (covariance constants).**
- *Setting.* Let A = Q_w/(Λm) with w_jk = λ_jk(1 − λ_jk) (step 1, E4). Let Y have covariance (ΛmA)^{−1} = Q_w^{−1}, and put
  Y_jk := (Λm)^{1/2}(Y_j + Y_k). Then Cov(Y_jk, Y_uv) = (A^{−1})_ju + (A^{−1})_jv + (A^{−1})_ku + (A^{−1})_kv.
- *Inputs.* By E2, w ∈ [e^{−6C}Λ, e^{6C}Λ], so α ≥ e^{−12C}. Since A^{−1} = ΛmQ_w^{−1}, QINV′ gives, for
  m ≥ m₀^{(COV)} := max(24, ⌈4e^{24C}⌉, m₀^{(2)}):
  - a₀ := max_j(A^{−1})_jj ≤ (8/7)e^{6C}(1 + 4e^{24C}/m) ≤ 3e^{6C};
  - max_{j≠k}|(A^{−1})_jk| ≤ a₁/m with a₁ := 6e^{30C}.
  - *Arithmetic for m ≥ 24:* (m − 1)/((m − 3)(m − 6)) ≤ 23/378 ≤ 1.46/m, so 2P_max/α″ ≤ 3e^{24C}/m. Also
    π_max ≤ 1.1e^{12C}/m and m/(m − 3) ≤ 8/7.
- *Conclusion.* |Cov(Y_jk, Y_uv)| ≤ S when {j, k} ∩ {u, v} ≠ ∅, and ≤ S/m otherwise, with **S := 24e^{30C}** (≥ 4a₀ and
  ≥ 4a₁).

**Lemma EC (explicit `maxcumcor`).**
- *Setting.* Let {Y_jk}_{1≤j≤k≤n} be jointly Gaussian with mean 0, |Cov(Y_jk, Y_uv)| ≤ S when the index pairs meet, and
  ≤ S/n otherwise. Let
  Y := Σ_jc^{(1)}_{jj}Y_jj + Σ_{j≤k}c^{(2)}_{jk}Y_jk² + Σ_{ℓ=3}^{ℓ̂}Σ_{j<k}c^{(ℓ)}_{jk}Y_jk^ℓ,
  with |c^{(1)}_{jj}| ≤ nC₁, |c^{(2)}_{jj}| ≤ nC₂, |c^{(2)}_{jk}| ≤ C₂ (j < k), and |c^{(ℓ)}_{jk}| ≤ C_ℓ (ℓ ≥ 3).
- *Claim.* For every r ≥ 1,
  |κ_r(Y)| ≤ n^{r+1}·K_r(ℓ̂, S)·max_{ℓ⃗}Π_{i=1}^rC_{ℓ_i}, where K_r(ℓ̂, S) := Bell(2r)·ℓ̂^r·(rℓ̂ − 1)!!·max(1, S)^{rℓ̂/2}.
  The max is over ℓ⃗ ∈ [ℓ̂]^r with Σℓ_i even.
*Proof.*
1. *Expansion.* By multilinearity, κ_r(Y) is a sum, over ℓ⃗ ∈ [ℓ̂]^r and over index pairs (j_i, k_i), of
   Π_ic^{(ℓ_i)}_{j_ik_i}·κ(Y^{ℓ_1}_{j_1k_1}, …, Y^{ℓ_r}_{j_rk_r}).
2. *Grouping by pattern.* Group the index choices by the set partition of the 2r slots (j_1, k_1, …, j_r, k_r) into
   classes of equal value. There are ≤ Bell(2r) patterns.
3. *The pattern graph.* For a pattern, let K be the graph on the classes with one edge j_ik_i per i (a loop if
   j_i = k_i). Let it have v vertices, t loops and c components. Each component with e non-loop edges has ≤ e + 1
   vertices, so v ≤ (r − t) + c. The pattern is realised by ≤ n^v index choices.
4. *Coefficients.* Loops occur only for ℓ ∈ {1, 2}, where the coefficient bound carries a factor n. So
   |Π_ic^{(ℓ_i)}| ≤ n^t·Π_iC_{ℓ_i}.
5. *The cumulant (Theorem `cums`).* κ(Y^{ℓ_1}_{j_1k_1}, …) is a sum over the pairings of L := Σℓ_i points whose block graph
   is connected. There are ≤ (L − 1)!! of them, and κ = 0 if L is odd.
   - In such a pairing, at least c − 1 pairs join different components of K. Their index pairs are disjoint, so each
     contributes a covariance ≤ S/n.
   - Hence each term is ≤ max(1, S)^{L/2}·n^{−(c−1)}.
   - Wick's formula holds for any jointly Gaussian family, degenerate or not.
6. *Collecting.* Each pattern contributes ≤ n^{r−t+c}·n^t·n^{−(c−1)}·(L − 1)!!·max(1, S)^{L/2}·ΠC_{ℓ_i}. Use L ≤ rℓ̂ and sum
   over ≤ Bell(2r) patterns and ≤ ℓ̂^r vectors ℓ⃗. ∎

**Lemma ECD (explicit `cumdiff`).**
- *Setting.* Let Ỹ be built like Y from a second Gaussian family {Ỹ_jk} with the same covariance bounds, and coefficients
  c̃ with the same bounds.
- *Hypotheses (as in [IM]).*
  - (1/n!)Σ_{g∈S_n}|σ_{g(j)g(k),g(u)g(v)} − σ̃_{g(j)g(k),g(u)g(v)}| ≤ μ (meeting pairs), or ≤ μ/n (disjoint pairs).
  - Σ_j|c^{(1)}_{jj} − c̃^{(1)}_{jj}| ≤ μ₁n²C₁, Σ_j|c^{(2)}_{jj} − c̃^{(2)}_{jj}| ≤ μ₂n²C₂, and
    Σ_{j<k}|c^{(ℓ)}_{jk} − c̃^{(ℓ)}_{jk}| ≤ μ_ℓn²C_ℓ.
- *Claim.*
  |κ_r(Y) − κ_r(Ỹ)| ≤ n^{r+1}·K_r(ℓ̂, S)·max_{ℓ⃗}[Π_iC_{ℓ_i}·((rℓ̂/2)·μ + 4Σ_{i=1}^rμ_{ℓ_i})],
  where μ is understood relative to the normalisation max(1, S) (replace μ by μ/max(1, S) if S > 1).
*Proof.*
1. *Telescoping.* Telescope first in the ≤ L/2 ≤ rℓ̂/2 covariance factors (passing through Ŷ, which has Y's
   coefficients and Ỹ's variables), then in the r coefficient factors, exactly as in [IM].
2. *Symmetrisation.* Every bound used in Lemma EC depends on the index choice only through its pattern. Summing over
   all index choices is invariant under relabelling by g ∈ S_n, so a single difference factor may be replaced by its
   average over S_n.
3. *Covariance factor.* Its average is ≤ μ times the covariance bound.
4. *Coefficient factors.* An off-diagonal coefficient factor averages to
   (2/(n(n − 1)))Σ_{u<v}|Δc_uv| ≤ 2μ_ℓn²C_ℓ/(n(n − 1)) ≤ 4μ_ℓC_ℓ, for n ≥ 2. A diagonal one averages to
   (1/n)Σ|Δc_jj| ≤ μ_ℓ·nC_ℓ, which matches its bound nC_ℓ. ∎
- The optional μ′₁ variant of [IM] carries over with the same factor 4.

*Size of K_r at FULL's parameters.* With p = 1 and σ = 1/4 (ℓ₀ = 16, r₁ = 32), cumulants are needed up to r ≤ r₁ with
truncation ℓ̂ ≤ ℓ₁ = ⌊22/σ²⌋ = 352 in `truncatedsum`, and ℓ̂ ≤ ℓ₀ after `genbox`. The constants
K_r ≤ Bell(64)·352^{32}·(32·352)!!·S^{5632} are astronomically large but explicit. Only n₀ depends on them, through
"K_r·n^{−(power)} ≤ target".

## Sources from [mother] (iteration 131): read and explicit

[mother] = M. Isaev and B. D. McKay, *Complex martingales and asymptotic enumeration*, Random Structures Algorithms
52 (2018). I read the TeX source of [arXiv:1604.08305](https://arxiv.org/abs/1604.08305) (final version, 2017).

- **[mother, Lem. 4.1] (`truncated`).**
  - *Setting.* X has density π^{−n/2}|A|^{1/2}e^{−xᵀAx}. Let f satisfy |f(x)| ≤ e^{(b/n)xᵀAx}. Let p := P(X ∉ Ω), with
    p ≤ 3/4 and n ≥ b + b².
  - *Claim.* |E(f(X) | X ∈ Ω) − E f(X)| ≤ 15e^{b/2}p^{1−b/n}. The variance analogue is 112e^b·p^{1−2b/n}, for
    n ≥ 2b + 4b².
  - *Proof:* complete and explicit. It uses the Laurent–Massart χ² tail F_n(n + 2√(un) + 2u) ≤ e^{−u}.
  - *Use in IM `truncatedsum`.* The functions are monomials of bounded degree in the Gaussian coordinates; after scaling
    they satisfy the growth condition with explicit b. Also p ≤ 2n·exp(−t₁²n^{2ε}/2) for the cuboid ⊇ U_n(t₁ρ).
    Explicit.
- **[mother, Lem. 4.9] (`diagonal`) = IM Theorem A.1.**
  - Explicit bounds on ‖A_D^{−1}‖_∞, ‖A_D^{−1} − D^{−1}‖_max and on T with TᵀA_DT = I (‖T‖_{1,∞}, ‖T^{−1}‖_{1,∞}, ‖T − D^{−1/2}‖_max,
    ‖T^{−1} − D^{1/2}‖_max), in terms of r, γ, d_min, d_max and n_⊥.
  - The proof is complete: a Neumann-type bound for (t²D + A_D)^{−1} and the integral formula
    (B + P)^{−1/2} = (2/π)∫₀^∞(t²I + B + P)^{−1}dt.
  - IM's Theorem A.1 is the case n_⊥ = 0 with γ ≥ μ_min/d_max. The formulas agree: for example (r + γ)/(γd_min) becomes
    (rd_max + μ_min)/(μ_mind_min).
- Status: both previously "cited, to check" items are read and explicit. I have not re-derived them line by line; their
  structure is elementary.

## Step 3a (iteration 132): `applydaughter` with explicit constants

*Setting* ([IM] §3, Assumptions 3.1).
- The integrand is exp(−½Λnθᵀ Ãθ + R̃(θ)), with R̃(θ) = Σ_jα_jθ_j + Σ_{j≤k}γ_jk(θ_j + θ_k)² + Σ_{ℓ≥3}Σ_{jk∈G}c^{(ℓ)}_{jk}(θ_j + θ_k)^ℓ.
- φ := T^{−1}θ with TᵀÃT = I. 𝒞 is a cuboid in φ-coordinates with U_n(t₁ρ) ⊆ 𝒞 ⊆ U_n(t₂ρ), where ρ := Λ^{−1/2}n^{−1/2+ε}.
- X̂ is the Gaussian with density ∝ e^{−½Λn|x|²}, truncated to 𝒞, and g(φ) := R̃(Tφ).
- Explicit inputs:
  - b := max(‖T‖₁, ‖T‖_∞). By [mother, Lem. 4.9] and step 1 (r ≤ 2e^{12C}, γ ≥ μ_min/d_max ≥ ½e^{−12C},
    d_min ≥ ½e^{−6C}), b ≤ (r + γ^{1/2})/(γ^{1/2}d_min^{1/2}) ≤ 6e^{21C}.
  - |c^{(ℓ)}| ≤ 8e^{6C}Λ (E3), so each row sum of (c^{(ℓ)}_{jk})_k is ≤ 8e^{6C}Λn.
  - ‖α‖_∞ ≤ a_lin (in `inbox`: α = iδ with ‖δ‖_∞ ≤ 1, so a_lin = 1).
  - |γ_jj| ≤ γ_max·n, |γ_jk| ≤ γ_max (j ≠ k). In `inbox`, γ ≡ 0.

**Lemma AD (explicit `applydaughter`).** Fix p > 0, σ ∈ (0, 1), ε ∈ (0, σ/16], and s := ⌊4(p + 1)/σ⌋. Put
x := 2bt₂ρ and q := (8bt₂/√B)·n^{−σ/2+ε}, and
  E := 2bt₂B^{−1/2}a_lin + 3584e^{6C}(bt₂)³B^{−1/2} + 8e^{6C}B·(8bt₂/√B)³ (in the case γ ≡ 0).
Suppose n ≥ n_AD, where n_AD is the least n with:
- (i) n^{σ/2−ε} ≥ 16bt₂/√B, which gives x ≤ ½ and q ≤ 1/16;
- (ii) n^{σ/2−4ε} ≥ 100, which gives α := n^{−σ/2+4ε} ≤ 1/100;
- (iii) n^ε ≥ 150·2^s·E;
- (iv) n^{(s+1)σ/4 − (p+1)} ≥ 4·100^{s+1}. The exponent is > 0 because s + 1 > 4(p + 1)/σ.

Then |E e^{g(X̂)}/exp(Σ_{r=1}^sκ_r(g(X̂))/r!) − 1| ≤ n^{−p}.

*Proof.*
1. *Δ̂_t via `Deltabound`.* Each interval of 𝒞 has length ≤ z := 2t₂ρ. On T(𝒞) ⊆ U_n(bt₂ρ), [IM]'s bounds (diff1) and
   (diff2) apply. (diff2)'s factor 2^{ℓ−1} comes from the 2^{t−1} choices of (u₂, …, u_t) ∈ {u₁, k}^{t−1} together with
   |θ_{u₁} + θ_k| ≤ 2bt₂ρ.
   - Use Σ_{ℓ≥t}(ℓ)_tx^ℓ = t!x^t/(1 − x)^{t+1} ≤ t!x^t2^{t+1} for x ≤ ½, and Σ_{ℓ≥3}(ℓ)_tx^ℓ < 28x³ for t ∈ {1, 2}.
   - Use Λ ≥ Bn^{σ−1}, with the exponent 1 − t/2 < 0 for t ≥ 3.
   - Results:
     - Δ̂₁ ≤ 2bt₂B^{−1/2}a_lin·n^{−σ/2+ε} + 1792e^{6C}(bt₂)³B^{−1/2}n^{−σ/2+3ε};
     - Δ̂₂ ≤ 3584e^{6C}(bt₂)³B^{−1/2}n^{−σ/2+3ε};
     - Δ̂_t ≤ 8e^{6C}·t·B·(8bt₂/√B)^t·n^{−(t/2−1)σ+tε} = 8e^{6C}·tB·q^t·n^σ for t ≥ 3.
   - Hence Δ̂_t ≤ E·t·n^{−σ/2+3ε}·q^{max(t−3,0)} for every t ≥ 1.
2. *Condition (alphaneed).* For u ≤ s and α ≤ 1/100, use C(t − 1, u − 1) ≤ 2^{t−1}, t ≤ 2^t and e^{3αt/2} ≤ e^{3t/200}:
   Σ_{t≥u}C(t − 1, u − 1)e^{3αt/2}2^uΔ̂_t ≤ 2^uE·n^{−σ/2+3ε}·[Σ_{t≤3}3·2^{t−1}e^{9/200} + Σ_{t≥4}4^te^{3t/200}q^{t−3}]
   ≤ 150·2^u·E·n^{−σ/2+3ε},
   since q ≤ 1/16. By (iii) this is ≤ n^{−σ/2+4ε} = α.
3. *Conclusion of `daughterthm`.* |K| ≤ e^{(100α)^{s+1}} − 1 ≤ 2(100α)^{s+1}. Then
   |(1 + K)^n − 1| ≤ e^{2n(100α)^{s+1}} − 1 ≤ 4n·100^{s+1}n^{−(s+1)(σ/2−4ε)}.
   With ε ≤ σ/16, (s + 1)(σ/2 − 4ε) ≥ (s + 1)σ/4, so (iv) makes this ≤ n^{−p}. ∎

*Remarks.*
- *With γ ≠ 0* (used in [IM] §4.3), assume |γ_jj| ≤ g_γΛn^{1−σ/2} and |γ_jk| ≤ g_γΛn^{−σ/2}.
  - The γ-part contributes only to t ∈ {1, 2}. The diagonal terms 4γ_jjθ_j² go through (diff1), with |b_u| ≤ 4γ_maxn. The
    off-diagonal terms go through (diff2) at ℓ = 2, with row sums ≤ nγ_max.
  - So its derivative sum is ≤ 24γ_maxn(bt₂ρ)^{2−t}, and its contribution to Δ̂_t is ≤ 96(bt₂)²γ_maxΛ^{−1}n^{2ε}
    ≤ 96(bt₂)²g_γn^{−σ/2+2ε}.
  - Hence Lemma AD holds verbatim with E replaced by E + E_γ, where E_γ := 96(bt₂)²g_γ.
- In FULL's application, every quantity in n_AD is an explicit function of (p, σ, ε, B, C).

## Step 3b (iteration 132): `truncatedsum`, `better`, `genbox`, `inbox` with explicit constants (case γ ≡ 0, as in `inbox`)

Notation as in step 3a. Put L₀ := bt₂ and x = 2L₀ρ ≤ ½ (condition (i)).

**Lemma TS (explicit `truncatedsum`).** Let ℓ₁ := ⌊11(p + 1)/σ²⌋ and s as in Lemma AD. Put
- R_max := (L₀ + 64e^{6C}L₀³)·B^{−1/2}·n^{1−σ/2+3ε},
- Δ_m := 8e^{6C}(2L₀)^{m+1}B^{(1−m)/2}·n^{1+σ(1−m)/2+(m+1)ε}.
Then for n ≥ n_AD:
1. *Size.* sup_{φ∈𝒞}|R̃(Tφ)| ≤ R_max (assuming a_lin ≤ 1).
   - *Proof.* Use |θ_j| ≤ L₀ρ, Σ_{ℓ≥3}x^ℓ ≤ 2x³, |c^{(ℓ)}| ≤ 8e^{6C}Λ, and Λ ≥ Bn^{σ−1}.
2. *Truncation.* sup_{φ∈𝒞}|R̃(Tφ) − R̃_m(Tφ)| ≤ Δ_m for every m ≥ 3.
   - *Proof.* The tail is Σ_{ℓ>m}(n²/2)·8e^{6C}Λx^ℓ ≤ 8e^{6C}Λn²x^{m+1}, then substitute ρ and Λ ≥ Bn^{σ−1}.
3. *Cumulants are Lipschitz in the variable.* For bounded random variables Z, Z′ with |Z|, |Z′| ≤ R and |Z − Z′| ≤ δ_Z,
   |κ_r(Z) − κ_r(Z′)| ≤ Bell(r)·(r − 1)!·r·δ_Z·R^{r−1}.
   - *Proof.* κ_r = Σ_{π⊢[r]}(−1)^{|π|−1}(|π| − 1)!Π_{B∈π}E Z^{|B|}. Telescope each product, using
     |E Z^i − E Z′^i| ≤ iδ_ZR^{i−1}. ∎
4. *Choice of truncation.* With m = ℓ₁ and r ≤ s, Bell(r)·r!·Δ_{ℓ₁}·R_max^{r−1} ≤ n^{−p}/(4s) once n ≥ n_TS1. The exponent
   1 + σ(1 − ℓ₁)/2 + (ℓ₁ + 1)ε + (r − 1)(1 − σ/2 + 3ε) is < −p − c_TS for an explicit c_TS > 0. This is [IM]'s
   check, done with ε ≤ σ/16. n_TS1 is the least n with n^{c_TS} ≥ 4s·Bell(s)·s!·(constants).
5. *Untruncating X̂.* κ_r(R̃_{ℓ₁}(TX̂)) is a polynomial in the moments E[R̃_{ℓ₁}(TX̂)^i], i ≤ r. Each moment is a sum of
   ≤ (#monomials)^i monomials in the X̂_j of degree ≤ iℓ₁.
   - *Rescaling a monomial.* X has density ∝ e^{−(Λn/2)|x|²}, which is [mother]'s form with A = (Λn/2)I. A monomial f
     of degree k satisfies |f(x)| ≤ |x|₂^k ≤ (k/(eΛb))^{k/2}·e^{(bΛ/2)|x|²}, by y^k ≤ (k/(2eβ))^{k/2}e^{βy²} with β = bΛ/2.
     With b := k, the function (eΛ)^{k/2}·f meets [mother]'s growth condition |·| ≤ e^{(b/n)xᵀAx}.
   - The escape probability is p_out := P(X ∉ 𝒞) ≤ 2n·exp(−t₁²n^{2ε}/2). For p_out ≤ ¾ and n ≥ k + k², each moment
     difference is ≤ 15e^{k/2}(eΛ)^{−k/2}p_out^{1−k/n} = 15Λ^{−k/2}p_out^{1−k/n}. That is exp(−Ω(n^{2ε})) with explicit
     constants, since Λ^{−k/2} ≤ (n/B)^{k/2}.
   - Summed over the polynomially many monomials, this is ≤ n^{−p}/(4s) for n ≥ n_TS2 (explicit).

Conclusion (n ≥ n_TS := max(n_AD, n_TS1, n_TS2)):
  E e^{R̃(TX̂)} = (1 + θ₁)·exp(Σ_{r=1}^sκ_r(R̃_{ℓ₁}(TX))/r!),  |θ₁| ≤ 3n^{−p}.

**Lemma BT (explicit `better`).** Let Y be the Gaussian with covariance (ΛnÃ)^{−1}, and Y_jk := (Λn)^{1/2}(Y_j + Y_k).
- In these variables the coefficients of R̃_ℓ̂(Y) are bounded by
  - C₁ := ½a_linΛ^{−1/2}n^{−3/2};
  - C₂ := γ_maxΛ^{−1}n^{−1} (= 0 in `inbox`);
  - C_ℓ := 8e^{6C}Λ(Λn)^{−ℓ/2} for ℓ ≥ 3.
- All of these are ≤ C* := max(½, 8e^{6C})·max(B^{−1/2}, B^{−1})·n^{−1−σ/2}, using Λ ≥ Bn^{σ−1}.
- With COV's S (step 2) and Lemma EC:
  |κ_r(R̃_ℓ̂(Y))| ≤ K_r(ℓ̂, S)·n^{r+1}·(C*)^r = K_r(ℓ̂, S)·(C*n^{1+σ/2})^r·n^{1−rσ/2}.
- When γ ≡ 0, only ℓ⃗ with Σℓ_i even contribute, and even ℓ ≥ 4 gives C_ℓ ≤ 8e^{6C}B^{−1}n^{−1−σ}. This yields
  [IM]'s improved bound K_r·(const)^r·n^{1−⌈r/2⌉σ}.

**Theorem GB (explicit `genbox` / `inbox`).** For n ≥ n_GB (explicit; it contains n_TS, the threshold that absorbs
Lemma ECD's constant for the truncation ℓ₁ → ℓ₀ := 2⌈(p + 1)/σ⌉, and the threshold that drops cumulants r₀ < r ≤ s
using Lemma BT):
  ∫_{T𝒞}F̃ = (1 + θ)·(2π)^{n/2}(Λn)^{−n/2}|Ã|^{−1/2}·exp(Σ_{r=1}^{r₀}κ_r(R̃_{ℓ₀}(Y))/r!),  |θ| ≤ 8n^{−p}.

*Proof.*
1. ∫_{T𝒞}F̃ = |T|·(2π/(Λn))^{n/2}·P(X ∈ 𝒞)·E e^{R̃(TX̂)}, with |T| = |Ã|^{−1/2} and P(X ∈ 𝒞) ≥ 1 − p_out.
2. Lemma TS gives the cumulant form with ℓ₁ and s.
3. Lemma ECD with μ = 0, μ_ℓ = 0 for ℓ ≤ ℓ₀ and μ_ℓ = 1 for ℓ > ℓ₀ replaces ℓ₁ by ℓ₀. The terms are bounded as in [IM],
   with explicit K_r: C_ℓ for ℓ ≥ ℓ₀ + 2 is ≤ 8e^{6C}B^{1−ℓ/2}n^{−2−p}, and r = 1 needs ℓ ≥ ℓ₀ + 2 by parity.
4. Lemma BT drops r₀ < r ≤ s (`inbox`, γ ≡ 0): there κ_r = O(n^{1−⌈r/2⌉σ}) ≤ n^{−p}/(4s).
5. Each step costs ≤ n^{−p} relative. ∎

*What remains in step 3:* nothing structural. The thresholds n_TS1, n_TS2 and n_GB are defined as "least n
such that (explicit inequality)", and each inequality has a positive exponent margin. A script that evaluates them
numerically for given (p, σ, ε, B, C) is to be written with the assembly (step 6).

## Step 4 (iteration 133): [IM] §4.1–4.2 with explicit constants (K_m-type hosts, n = m)

Throughout: m ≥ m₀^{(COV)} from step 2, n = m, ε ≤ σ/16, and ρ = Λ^{−1/2}n^{−1/2+ε}, so Λnρ² = n^{2ε}.

**Lemma J0 (explicit two-sided size of J₀ := ∫_{ℬ₀}F_β).** For n ≥ n_GB,
  ½·(2π)^{n/2}(Λn)^{−n/2}(2e^{6C})^{−n/2}e^{−K_J n^{1−σ}} ≤ |J₀| ≤ 2·(2π)^{n/2}(Λn)^{−n/2}(½e^{−6C})^{−n/2}e^{K_J n^{1−σ}},
where K_J := Σ_{r≤r₀}K_r(ℓ₀, S)·max(1, C̃)^r/r!, and C̃ is the constant of Lemma BT.
- *Proof.* Theorem GB with 𝒞 = U_n(ρ). Bound |Ã| between μ_min^n and μ_max^n (step 1: ½e^{−6C} ≤ μ ≤ 2e^{6C}). Lemma BT bounds
  each |κ_r(R_{ℓ₀}(Y))| by K_r·max(1, C̃)^r·n^{1−σ} (r ≥ 1). The factor |1 + θ| lies in [½, 2]. ∎

**Lemma CUT1 (explicit `firstcut`, K_m-type hosts).** Let η ∈ (0, 1] and c_η := η²e^{−6C}/(8π²). Let ℬ′ be the set of
θ ∈ [−π, π]^n with more than ½n^{1−ε/2} coordinates in [ηρ, π − ηρ] ∪ [−π + ηρ, −ηρ]. Then
  ∫_{ℬ′}|F_β| ≤ 2(2π)^n·exp(−c_η n^{1+ε}),
which is ≤ exp(−½c_η n^{1+ε})|J₀| once n ≥ n_C1 := the least n with ½c_ηn^{1+ε} ≥ n(½ln n + 2 + 3C) + K_Jn^{1−σ} + 3.
- *Proof.*
  1. *One sign.* For at least ¼n^{1−ε/2} coordinates θ_j, say the set U, all lie in [ηρ, π − ηρ], or all lie in the
     negative interval. In the negative case, apply θ ↦ −θ, which maps |F| to itself.
  2. *One edge suffices.* For j, k ∈ U, θ_j + θ_k ∈ [2ηρ, 2π − 2ηρ], so |θ_j + θ_k|_{2π} ≥ 2ηρ. In K_m-type hosts every pair
     j, k ∈ U is an edge, except at most two. So no odd walks are needed (cf. [IM] `oddpaths`).
  3. *Bound on the integrand.* By E1(a) with w_jk ≥ e^{−6C}Λ,
     |F_β(θ)| ≤ exp(−(2/π²)e^{−6C}Λ·(|U|²/4)·4η²ρ²) ≤ exp(−c_ηn^{1+ε}),
     using |U|²/4 ≥ n^{2−ε}/64 and C(|U|, 2) − 2 ≥ |U|²/4 for |U| ≥ 4.
  4. *Volume.* The region has volume ≤ (2π)^n, and the sign choice gives a factor 2. Compare with Lemma J0's lower
     bound, using Λ ≤ ¼. ∎

**Lemma CUT2 (explicit `secondcut`).** Let ℬ″ be the set of θ with at most ½n^{1−ε/2} coordinates in the middle ranges,
and at least Λ^{−1}log²n coordinates in each of U₁ := [−ηρ, ηρ] and U₂ := π + [−ηρ, ηρ]. Then for ηρ ≤ π/4,
  ∫_{ℬ″}|F_β| ≤ 2(2π)^n·exp(−e^{−6C}n log²n/7),
which is ≤ exp(−e^{−6C}n log²n/14)|J₀| once n ≥ n_C2 (explicit, of the form log n ≥ 14e^{6C}(…)).
- *Proof.*
  1. *Cross edges.* For j ∈ U₁ and k ∈ U₂, |θ_j + θ_k|_{2π} ≥ π − 2ηρ ≥ π/2, and jk is an edge except for at most two
     pairs. So E1(a) gives |F| ≤ exp(−½e^{−6C}Λ(|U₁||U₂| − 2)).
  2. *Sizes.* |U₁| + |U₂| ≥ n − ½n^{1−ε/2} ≥ 2n/3, so max(|U₁|, |U₂|) ≥ n/3 and |U₁||U₂| ≥ (n/3)Λ^{−1}log²n. ∎
  - No paths of length 3 are needed (cf. [IM] `shortpaths`).

**Lemma CUT3 (explicit `thirdcut`).**
- *Setting.* After CUT1, CUT2 and the symmetry θ ↦ θ + (π, …, π), at least n − n^{1−ε/2} coordinates lie in
  M₀ := {|θ_j| ≤ ½ηρ}. Put M₂ := {|θ_j| > ηρ}, and let ℬ‴ be the set where Σ_{j∈M₂}θ_j² ≥ bn^{−σ}Λ^{−1}.
- *Claim.* There is an explicit b(η) such that for b ≥ b(η) and n ≥ n_C3 (explicit),
  ∫_{ℬ‴}|F_β| ≤ 2exp(−n^{2ε})·|J₀|.
- *Explicit ingredients.*
  1. *Per-edge bounds.*
     - Inside M₀ ∪ M₁, use E1(b) with the edge's own w_jk.
     - For j ∈ M₂ and k ∈ M₀, |θ_j + θ_k|_{2π} ≥ ½|θ_j|. (If θ_j + θ_k ≤ π this is ≥ |θ_j| − ½ηρ ≥ ½|θ_j|. Otherwise it is
       2π − θ_j − θ_k ≥ π − ½ηρ ≥ ½|θ_j|.) So E1(a) gives exp(−(e^{−6C}/(2π²))Λθ_j²).
     - Every other edge contributes a factor ≤ 1.
     - Each j ∈ M₂ has ≥ |M₀| − 2 ≥ n/2 neighbours in M₀ (n ≥ 16), so I₁(m) ≤ (2π)^m·exp(−c₂Λn·Σ_{j≤m}θ_j²), with
       c₂ := e^{−6C}/(4π²).
     - On ℬ‴, Σθ_j² ≥ max(bn^{−σ}Λ^{−1}, mη²ρ²), so I₁(m) ≤ (2π)^m·exp(−½c₂(bn^{1−σ} + mη²n^{2ε})).
  2. *The quartic term.*
     - Σ_{jk}(w_jk/24)(θ_j + θ_k)⁴ ≤ (2/3)e^{6C}Λn·Σ_jθ_j⁴.
     - Change variables θ̌ = T_mφ̌. The bounds of [mother, Lem. 4.9] apply to A_m, the host K_{n−m} minus ≤ 2 edges, with
       the same constants up to the factor (n − m)/n ≥ ½ (m ≤ n^{1−ε/2} ≤ n/2). They give t_d := max|(T_m)_jj| and
       t_o := n·max_{j≠k}|(T_m)_jk|.
     - Then θ_j⁴ ≤ 8(t_d⁴φ_j⁴ + (t_o/n)⁴(Σ_k|φ_k|)⁴) and (Σ|φ_k|)⁴ ≤ n³Σφ_k⁴, so Σθ_j⁴ ≤ 8(t_d⁴ + t_o⁴)Σφ_j⁴. Hence
       η̄ := (16/3)e^{6C}(t_d⁴ + t_o⁴).
     - Put η̌ := η·‖T_m^{−1}‖_∞. For n with η̄η̌⁴B^{−1}n^{−σ+4ε} ≤ 1, e^{y} ≤ 1 + 2y applies, and
       I₂(m) ≤ |A_m|^{−1/2}(2π/(Λn))^{(n−m)/2}·exp(6η̄/Λ).
  3. *Determinant comparison* (in place of [IM]'s diagonal-dominance argument).
     - Write A = [[Â, Āᵀ], [Ā, A_m + diag(Ā)]]. Then |A| = |Â|·|S| with Schur complement S ⪯ A_m + diag(Ā).
     - Since det(I + X) ≤ e^{tr X} for X ⪰ 0,
       |A|/|A_m| ≤ |Â|·exp(tr(A_m^{−1}diag(Ā))) ≤ (2e^{6C})^m·exp(a₀′e^{6C}m),
       where a₀′ ≤ 2·3e^{6C} bounds the diagonal of A_m^{−1} (QINV′ at n − m ≥ n/2).
     - So |A_m|^{−1/2} ≤ e^{c₃m}|A|^{−1/2} with c₃ := ½(ln(2e^{6C}) + 6e^{12C}).
  4. *Collecting.*
     - Relative to |J₀| (Lemma J0's lower bound), I₂ leaves a factor (Λn/(2π))^{m/2}·e^{c₃m}. So
       I₁I₂/|J₀| ≤ 2·(2πΛn·e^{2c₃}·exp(−c₂η²n^{2ε}))^{m/2}·exp(−½c₂bn^{1−σ} + 6η̄B^{−1}n^{1−σ} + K_Jn^{1−σ}).
       *(Corrected in the same iteration: the factor Λn had been dropped. [IM] has the same factor, as
       (2πe^{O(1)}Λn·e^{−2b′n^{2ε}})^{m/2}.)*
     - Choose b(η) := (2/c₂)(6η̄B^{−1} + K_J + 1). The n^{1−σ} terms then total −n^{1−σ}.
     - The per-coordinate factor is ≤ e^{−c₂η²n^{2ε}/4} once n^{2ε} ≥ (4/(c₂η²))·ln(2πn·e^{2c₃}).
     - Sum over M₂ with Σ_mC(n, m)e^{−mc₂η²n^{2ε}/4} ≤ (1 + e^{−c₂η²n^{2ε}/4})^n − 1 ≤ 2ne^{−c₂η²n^{2ε}/4}.
       This is ≤ 2e^{−n^{2ε}}·(stated form) for n large, with explicit n_C3 (the constant c₂η²/4 replaces 1 in the
       exponent). ∎

**Corollary BL (explicit `bigLambda`, dense case σ > 1 − 2ε).** CUT1–CUT3 already cover everything outside
U_n(ηρ) ∪ (U_n(ηρ) + π). So ∫_{[−π,π]^n}F_β = (2 + θ)∫_{ℬ₀}F_β, with |θ| ≤ 6e^{−c n^{2ε}} for explicit c and n ≥ max(n_C1, n_C2, n_C3).
- In this case §4.3 and Appendix B are not needed. For FULL that covers formula nodes with Λ ≥ Bn^{−2ε}, i.e. only the
  dense end. The sparser formula nodes need step 5.

**Lemma GP (explicit `goodplaces`).** Let u bound |(T^{−1})_jj| and n·|(T^{−1})_jk| (j ≠ k); by [mother, Lem. 4.9] with
step 1's inputs, u ≤ (r + 1)(r + γ^{1/2})d_max^{1/2}/γ^{1/2} + (the max-norm bound)·n, which is explicit. Take
ρ₀ := (min_jt_jj/(9max_jt_jj))·ρ and η := ρ₀/(3uρ). Then T^{−1}ℬ_θ(η) ⊆ ℬ_φ for n ≥ n_GP, where n_GP is the least n
with 2uη + (explicit)·n^{−σ−2ε} ≤ ρ₀/ρ and (6 + 1/2)u²b(η) ≤ n^{ε}.
- *Proof.* [IM]'s argument, with every "o(1)" replaced by its explicit bound from part (a):
  |M(θ, ηρ)| ≤ b(η)n^{1−σ−2ε}/η² and Σ_{M}|θ_j| ≤ b(η)ρn^{1−σ−2ε}/η. ∎

*Status of step 4.* [IM] §4.1–4.2 is explicit for K_m-type hosts. Simplifications relative to [IM]:
- direct edges replace `oddpaths` and `shortpaths`;
- a PSD Schur bound replaces the diagonal-dominance argument for |I + Ǎ|.
The thresholds n_C1, n_C2, n_C3 and n_GP are "least n with (explicit inequality)" and enter the threshold script of
step 6. Next: step 5 (§4.3 and Appendix B).

## Step 5a (iteration 134): [IM] §4.3 (shifted boxes) with explicit constants

**Case split, replacing [IM]'s "Λ = o(1)".**
- If Λ ≥ Bn^{−ε}, take σ′ := 1 − ε in place of σ. This is allowed, since Λ ≥ Bn^{σ′−1}, and σ′ > 1 − 2ε, so Corollary BL
  (step 4) gives the whole integral without §4.3 or Appendix B. *(The constants of steps 1–4 must then be evaluated at
  σ′ too. Both cases enter the threshold script.)*
- Otherwise Λ < Bn^{−ε}. With λ ≤ ½ we have λ ≤ 2Λ, so λ_jk ≤ e^{3C}λ ≤ 2Be^{3C}n^{−ε} ≤ ¼ for n ≥ n_SP := ⌈(8Be^{3C})^{1/ε}⌉.
  **Assume this case below.**

**Lemma LT (λ̃ and its coefficients).**
- *Setting.* For real ζ, put λ̃ := λe^{iζ}/(1 + λ(e^{iζ} − 1)), with λ ≤ ¼. Then:
- (a) |1 + λ(e^{iζ} − 1)| ≥ 1 − 2λ ≥ ½, so |λ̃| ≤ 2λ.
- (b) f_{λ̃}(y) = f_λ(y + ζ) − f_λ(ζ). This is [IM]'s factorisation (lambdatilde).
- (c) |c_ℓ(λ̃)| ≤ 25λ for every ℓ ≥ 1.
- (d) |c_ℓ(λ̃) − c_ℓ(λ)| ≤ 25(ℓ + 1)λ|ζ|.

*Proof.*
- (a): |1 + λ(e^{iζ} − 1)| ≥ 1 − λ|e^{iζ} − 1| ≥ 1 − 2λ.
- (c): For |y| ≤ 1, u := |λ̃(e^{iy} − 1)| ≤ 2λ(e − 1) ≤ 0.859. So f_{λ̃} is analytic on a disc of radius > 1, and Cauchy's
  estimate gives |c_ℓ(λ̃)| ≤ −ln(1 − u) ≤ u/(1 − u) ≤ 7.1u ≤ 7.1·2(e − 1)λ ≤ 25λ.
- (d): By (b), c_ℓ(λ̃(ζ)) is the ℓ-th Taylor coefficient of f_λ at ζ. So (d/dζ)c_ℓ(λ̃(ζ)) = (ℓ + 1)c_{ℓ+1}(λ̃(ζ)). Integrate
  along [0, ζ] and use (c) at each point. ∎

**Lemma RD (explicit `redistribution`).**
- *Setting* (Assumptions 4.1 of [IM]):
  - |φ_j| ≥ ρ₀ for j ≤ m, and Σ_{j≤m}φ_j² ≤ Λ^{−1}n^{−σ+ε};
  - S₁ := Σ_{j≤m}|φ_j| ≤ min(ρn^{1−σ−ε}, m) (Lemma GP);
  - |z_j| ≤ u(|φ_j|[j ≤ m] + S₁/n), with u from GP.
- *(Constant corrected in step 6f, Correction 7: a_RD := 1500e^{3C}uτ_J².)*
- *Claim.* The coefficients in [IM]'s decomposition satisfy
  - |α_j| ≤ a_RD·ΛS₁ and |γ_jj| ≤ a_RD·ΛS₁;
  - |γ_jk| ≤ a_RD·ΛS₁/n (j ≠ k);
  with a_RD := 100e^{3C}u³·τ_J, where τ_J bounds the M_property constants of T_J (l:Mtrans, below).
- *Proof.*
  1. Lemma LT(d) at ℓ = 1, 2 with |ζ| = |z_j + z_k| gives coefficient changes ≤ 75λ_jk|z_j + z_k|.
  2. Expanding (Ỹ_j + Ỹ_k)^ℓ in the variables Ỹ via T_J^{−1} ([IM]'s proof) distributes these with the row and column
     sums of T_J^{−1} as weights. Those are bounded by τ_J.
  3. Σ_k|z_j + z_k| ≤ n|z_j| + Σ_k|z_k| ≤ u(n|φ_j| + 2S₁).
  4. Collect, using λ_jk ≤ 2e^{3C}Λ. ∎

**Lemma MT (explicit `l:Mtrans`).** Let M have diagonal entries in [κ_d, K_d] and off-diagonal entries ≤ κ_o/n, and the
same for M^{−1} with constants (κ′_d, K′_d, κ′_o). If |J| ≤ ζn with ζ ≤ κ_d/(2κ_o), then:
- ‖M_J^{−1}‖_∞ ≤ 2/κ_d;
- ‖M_J^{−1} − D_J^{−1}‖_max ≤ (2/κ_d)(κ_o/n)(1/κ_d)·n/n = 2κ_o/(κ_d²n).

(The case |J| ≥ (1 − ζ)n is analogous, with M̂ = M·diag(…).)
*Proof.* ‖M_Jx‖_∞ ≥ κ_d‖x‖_∞ − |J|(κ_o/n)‖x‖_∞ ≥ (κ_d/2)‖x‖_∞. Then [IM]'s identity. ∎

**Lemma FC (explicit `fewcumulants`).** Apply Theorem GB (step 3b) with three inputs.
- *Coefficients:* the complex c_ℓ(λ̃_jk), with |c_ℓ(λ̃_jk)| ≤ 25λ_jk ≤ 50e^{3C}Λ (Lemma LT(c) and E2). The constant 8e^{6C} of steps 1–3
  is then replaced by 50e^{3C} + 8e^{6C}.
- *Quadratic terms:* the γ-terms of Lemma RD.
  - S₁ ≤ m ≤ n^{1−σ−ε}, so |γ_jj| ≤ a_RDΛS₁ ≤ a_RDΛn^{1−σ/2} and |γ_jk| ≤ a_RDΛS₁/n ≤ a_RDΛn^{−σ/2}.
  - So Lemma AD's γ-hypothesis holds with g_γ := a_RD.
- *Linear terms:* iδ_j + α_j.
  - |δ_j| ≤ 1 ≤ B^{−1/2}Λ^{1/2}n^{1/2−σ/2}, since Λn ≥ Bn^σ.
  - |α_j| ≤ a_RDΛS₁ ≤ a_RDΛρn^{1−σ−ε} = a_RDΛ^{1/2}n^{1/2−σ} ≤ a_RDΛ^{1/2}n^{1/2−σ/2}.
  - So ‖iδ + α‖_∞ ≤ āΛ^{1/2}n^{1/2−σ/2} with ā := B^{−1/2} + a_RD. In Lemma AD the linear term then contributes
    2bt₂ā·n^{−σ/2+ε} to Δ̂₁; that is, read a_lin as āB^{1/2} there.

GB then gives [IM]'s stated form with relative error ≤ 8n^{−p} for n ≥ n_FC. This is n_GB evaluated with E + E_γ, ā and the
coefficient constant 50e^{3C} + 8e^{6C}.

**Lemma CD (explicit `cumdifference`).** E e^{f(X̊)} = e^{θ}E e^{R(TX)} with |θ| ≤ K_CD·(mn^ε + ΛS₁²), where
  K_CD := Σ_{r≤r₁}K_r(ℓ₀, S)·max(1, C̃)^r·(r ℓ₀/2·μ̂ + 4Σμ̂_ℓ)/r!
and μ̂, μ̂_ℓ are [IM]'s μ, μ_ℓ with their O(·) replaced by:
- μ ≤ 2u²·m/n, from σ − σ̃ = Σ_{s≤m}(t_js + t_ks)(t_{j′s} + t_{k′s}) with |t_js| ≤ u/n off the diagonal and ≤ u on it;
- the μ_ℓ by the coefficient bounds of RD and LT(d).

*Proof.* [IM]'s case analysis, with every O(·) replaced as above, through Lemma ECD (step 2). The final line uses
S₁ ≤ min(ρn^{1−σ−ε}, m) and the GP bound. ∎

**Corollary IB (explicit `Ibound`).** |I(φ₁, …, φ_m)| ≤ 2exp(−m(c_In^{2ε} − 2K_CDn^ε))·|A|^{1/2}|J₀|·W_n, where
c_I := (e^{−6C}/(4π²))·(ρ₀/(uρ))². Here W_n := (|J₀|'s upper bound)/(|J₀|'s lower bound) is the two-sided factor of Lemma J0. For
n ≥ n_IB (n^ε ≥ 4K_CD/c_I, S₁/n ≤ ρ₀/(4u²), and W_n absorbed as in CUT3), this is ≤ 2e^{−mc_In^{2ε}/2}|A|^{1/2}|J₀|.

*Superseded in step 6d (Correction 2).* The factor W_n is e^{Θ(n)} and cannot be absorbed. The corrected statement
uses the exact proportionality between J₀ and E e^{R(TX̂)}: |I| ≤ 16e^{−mc_In^{2ε}/2}|A|^{1/2}|J₀| under condition (IB) of step 6d.

*Proof.*
1. *Bounds on z.* For j ≤ m, |z_j| ≥ ‖T^{−1}‖_∞^{−1}ρ₀ ≥ ρ₀/u and |z_j| ≤ π + O(ρ). For k > m, |z_k| ≤ uS₁/n. Hence
   |z_j + z_k|_{2π} ≥ ρ₀/u − 2uS₁/n ≥ ρ₀/(2u).
2. *The product.* Each j ≤ m has ≥ n/2 neighbours k > m (K_m-type host, m ≤ n/2). E1(a) with w_jk ≥ e^{−6C}Λ gives
   Π_{jk∈G}|1 + λ_jk(e^{i(z_j+z_k)} − 1)| ≤ exp(−(2/π²)e^{−6C}Λ·(n/2)·m·(ρ₀/(2u))²) = exp(−c_I·m·n^{2ε}),
   using Λρ² = n^{−1+2ε}.
3. *Lemma CD.* It contributes e^{|θ|} with |θ| ≤ K_CD(mn^ε + ΛS₁²). Use S₁ ≤ m^{1/2}Λ^{−1/2}n^{−σ/2+ε/2} (Cauchy–Schwarz with
   Σφ_j² ≤ Λ^{−1}n^{−σ+ε}) twice: ΛS₁² ≤ m·n^{−σ+ε} ≤ m. So |θ| ≤ 2K_CDmn^ε.
4. *Collect* with [IM]'s (Jm) and (Jmbound), and Lemma J0 for |J₀|. ∎

## Step 5b (iteration 135): Appendix B (`MishaMagic`) with explicit smallness conditions

*Constants (`M_property`, made explicit).*
- M has diagonal entries in [κ_d, K_d] and off-diagonal entries ≤ κ_o/n.
- M^{−1} has diagonal entries in [κ′_d, K′_d] and off-diagonal entries ≤ κ′_o/n.
- Put K := K_d + κ_o ≥ ‖M‖_∞ and K′ := K′_d + κ′_o ≥ ‖M^{−1}‖_∞.
- In the application M = 2πT^{−1}, all of these follow from [mother, Lem. 4.9] with step 1's inputs. *([IM]'s table says
  2πT; the lattice of periods in φ-coordinates is generated by 2πT^{−1}e_j. Either way is fine, because `M_property` is
  symmetric under M ↔ M^{−1}.)*

*Derived constants.*
- c_a := (2K′_d + 2κ′_o)/3 + 1. This is l:oneU(a): Σ_{j∈J}|t_j| ≤ c_aζnρ, from (crit_bound) and ρ_J^+ ≤ ρ.
- c_s := (2/κ_d)(2 + 2κ_o)/3. This is S-lemma's (sumtjbound), via Lemma MT (step 5a).
- c_w := 2K′κ_o(1 + 2K/κ_d). This is l:inter: |w_j| ≤ c_w(ρ/n)|J − K| for j ∉ J.
  - *Proof:* write u := Σ_{j∈J−K}t_jf_j, with |t_j| ≤ 2K′ρ (from x − ξ − y ∈ U(2ρ)) and ‖u‖₁ ≤ 2K′ρK|J − K|. Split
    u = v + w with v ∈ span{f_i : i ∈ J ∩ K} and w vanishing on J ∩ K. The coefficients s of v satisfy
    ‖s‖₁ ≤ (2/κ_d)‖u‖₁ (Lemma MT for the submatrix). Then for j ∉ J, |w_j| ≤ |u_j| + (κ_o/n)‖s‖₁ ≤ (κ_o/n)(2K′ρ|J − K| + (2/κ_d)‖u‖₁).

**The complete list of smallness conditions.**

| # | Where | Condition |
|---|---|---|
| Z0 | Lemma MT (`l:Mtrans`) | ζ ≤ κ_d/(2κ_o) |
| Z1 | l:oneU(b): m_jjρ_J^− ≤ ρ/4, and need ρ/4 + κ_oc_aζρ < ρ/3 | ζ < 1/(12κ_oc_a) |
| Z2 | l:oneU(c): m_jjρ/(6max m) − κ_o(c_a + 2K′)ζρ > m_jjρ/(9max m) *(corrected, Correction 9)* | ζ < κ_d/(18K_dκ_o(c_a + 2K′)) |
| Z3 | l:inter P2: ρ\|J − K\|/(2ζn) ≥ max\|w_j\| | ζ ≤ 1/(2c_w) |
| Z4 | l:inter P3: ρ\|J − K\|/(12ζK_dn) > K′c_wρ\|J − K\|/n | ζ < 1/(12K_dK′c_w) |
| Z5 | l:manyU(c): intervals I_{k,j} between [−ρ/3, ρ/3] and [−4ρ/3, 4ρ/3], since ρ_J^+ ∈ [ρ/2, ρ] | ζ ≤ 1/(6κ_oc_a) (implied by Z1) |
| Z6 | S-lemma(a): \|w_j\| ≤ ρ/3 + κ_oc_sζρ < ρ/2, and \|t_j\| > ρ/(4max m) ≥ ρ_J^− *(corrected, Correction 10)* | ζ ≤ 1/(12κ_oc_s) |
| R1 | l:pi, l:oneU(c): diam ≤ 2ρ < 1/(2K′) | ρ ≤ 1/(4K′) |
| R2 | l:manyU(b, c): U_n(10ρ/3) ⊆ B, i.e. (10/3)ρK′ < ½ | ρ < 3/(20K′) |
| R3 | l:inter, S-lemma: "½ − O(ρ)" exceeds ρ_J^−, and ‖z‖_∞ ≥ (½ − 4K′ρ)/K′ > 4ρ/3 | ρ ≤ min(1/(16K′(1 + K′)), κ_d/2) |

- The main proof (inclusion–exclusion over the tiles S_J) adds no condition. It uses |M_J| ≤ ‖M‖_∞^{|J|}, that the measure of
  Ω′_J in t-coordinates is ≤ 1, B ⊆ U_n(½‖M‖_∞), and ≤ n^j families with |∪J_k| = j.
- **Conclusion (explicit `MishaMagic`).** If ζ ≤ ζ* := min(Z0–Z6) and ρ ≤ ρ* := min(R1–R3), then
  |∫_{B−U_n(ρ)}H| ≤ ∫_{B_abs}|H| + Σ_j(n‖M‖_∞)^jL(j), with no hidden constant.

**Application (explicit `boxingOK`), with two corrections to [IM]'s constants.**
1. *ζ.* [IM] takes ζ := n^{−σ−ε}. But the S-property needs every φ ∈ ℬ_φ to satisfy
   Σ_{|φ_j|>ρ/3}|φ_j| ≤ ⅓ζnρ, while the available bound is
   Σ_{|φ_j|>ρ/3}|φ_j| ≤ (3/ρ)Σφ_j² ≤ (3/ρ)Λ^{−1}n^{−σ+ε} = 3ρn^{1−σ−ε}, using Λ^{−1} = ρ²n^{1−2ε}. So take
   **ζ := 9n^{−σ−ε}**. ([IM]'s text writes ⅓n^{1−σ}ρ, which corresponds to ζ = n^{−σ}; that also works, for n^ε ≥ 9.)
2. *|J|.* [IM] writes |J| ≤ n^{1−σ−ε}. In fact |J| ≤ Σw_j²/ρ₀² ≤ (ρ/ρ₀)²·n^{1−σ−ε}, with (ρ/ρ₀)² ≥ 81. Corollary IB
   applies for all m ≤ n/2, which holds for n ≥ ((ρ/ρ₀)²·2)^{1/(σ+ε)}.

Both corrections only change constants. With them:
- ζ ≤ ζ* holds once 9n^{−σ−ε} ≤ ζ*;
- ρ ≤ ρ* holds once B^{−1/2}n^{−σ/2+ε} ≤ ρ* (in the case Λ < Bn^{−ε} of step 5a);
- the theorem's sum is ≤ Σ_{j≥1}(n‖M‖_∞)^j·2e^{−jc_In^{2ε}/2}|A|^{1/2}|J₀| ≤ 4n‖M‖_∞e^{−c_In^{2ε}/2}|A|^{1/2}|J₀|, once
  n‖M‖_∞e^{−c_In^{2ε}/2} ≤ ½.

Together with Lemma GP (step 4) and the F* reduction (`F*lemma`, an exact identity), this gives
  ∫_{[−π,π]^n}F_β = (2 + θ)J₀,  |θ| ≤ 8n‖M‖_∞e^{−c_In^{2ε}/2} + 4e^{−c′log²n} (explicit c′ from CUT2)
for n ≥ n_BOX, the maximum of all thresholds of steps 3–5.

## Step 6a (iteration 136): explicit Theorem 1.2 (EIM) for K_m-type hosts

**Setting.**
- G = K_n − F with |F| ≤ 2. Degrees d; a vector β with max β − min β ≤ C; δ := F(β) − d with ‖δ‖_∞ ≤ 2 and ‖δ‖₁ ≤ 4.
- Λ := λ(1 − λ) with λ := Σd/Σg ≤ 0.6 and Λ ≥ Bn^{σ−1}. Parameters p ≥ 1, σ ∈ (0, 1), ε ∈ (0, σ/16].
- Throughout steps 3–5 read a_lin := 2 (not 1).
  - In Lemma TS(1), R_max becomes (2L₀ + 64e^{6C}L₀³)B^{−1/2}n^{1−σ/2+3ε}.
  - In Lemma FC, ā := 2B^{−1/2} + a_RD.
  - Nothing else changes: a_lin enters every other bound linearly, through E and C₁.

**Dropping r₀ < r ≤ s when δ ≠ 0 (the one place where [IM]'s `inbox` uses γ ≡ 0).**
- In Lemma BT's variables, C₁ = ½a_linΛ^{−1/2}n^{−3/2} ≤ B^{−1/2}n^{−1−σ/2} (a_lin = 2).
- For ℓ ≥ 3, C_ℓ = 8e^{6C}n^{−1}(Λn)^{1−ℓ/2}. With Λn ≥ Bn^σ ≥ 1 (add n^σ ≥ 1/B to the thresholds):
  - odd ℓ ≥ 3: C_ℓ ≤ 8e^{6C}n^{−1}(Λn)^{−1/2} ≤ 8e^{6C}B^{−1/2}n^{−1−σ/2};
  - even ℓ ≥ 4: C_ℓ ≤ 8e^{6C}n^{−1}(Λn)^{−1} ≤ 8e^{6C}B^{−1}n^{−1−σ}.
- Only ℓ⃗ with Σℓ_i even contribute (Lemma EC, step 5), so the number o of odd entries is even. Each odd entry gives
  n^{−σ/2} and each even entry gives n^{−σ}, so the total power of n^{−σ} is (r − o) + o/2 = r − o/2.
  - If r is even, o ≤ r, so r − o/2 ≥ r/2 = ⌈r/2⌉.
  - If r is odd, o ≤ r − 1, so r − o/2 ≥ (r + 1)/2 = ⌈r/2⌉.
  - Hence Π_iC_{ℓ_i} ≤ (C^♯)^r n^{−r−⌈r/2⌉σ}, with C^♯ := 8e^{6C}·max(1, B^{−1}).
- So |κ_r(R_{ℓ₀}(Y))| ≤ K_r(ℓ₀, S)(C^♯)^r n^{1−⌈r/2⌉σ}, exactly as in [IM]'s `inbox` with γ ≡ 0. For r > r₀ = ℓ₀ − 2 we have
  ⌈r/2⌉σ ≥ (ℓ₀/2)σ ≥ 1 + p, so each dropped term is ≤ K_r(C^♯)^r n^{−p}·n^{−(⌈r/2⌉σ−1−p)}. Theorem GB's step 4 applies verbatim.

**The two branches.**
- *Sparse* (Λ < Bn^{−ε}): steps 3–5 at (p, σ, ε, B, C).
- *Dense* (Λ ≥ Bn^{−ε}): steps 3 and 4 at σ′ := 1 − ε for the region outside ℬ₀ (Corollary BL). Step 3 at σ evaluates
  J₀ := ∫_{ℬ₀}F_β, which is legitimate because Λ ≥ Bn^{−ε} ≥ Bn^{σ−1}. ℬ₀ = TU_n(ρ) and ρ = Λ^{−1/2}n^{−1/2+ε} do not
  depend on σ. So both branches give the same formula, with the same (ℓ₀, r₀) computed from σ.

*(Step 6d, Correction 1: read (ℓ₀, r₀) below as (ℓ₀⁺, r₀⁺) = (ℓ₀ + 2, r₀ + 2). With [IM]'s ℓ₀ the constant 17 is not
justified when (1 + p)/σ ∈ ℤ.)*

**Theorem EIM.** Let ε_box(n) be the explicit bound on |θ_box| in ∫_{[−π,π]^n}F_β = (2 + θ_box)J₀:
- sparse branch: step 5b's 8n‖M‖_∞e^{−c_In^{2ε}/2} + 4e^{−c′log²n};
- dense branch: Corollary BL's 6e^{−cn^{2ε}}.

Let n_EIM(p, σ, ε, B, C) be the least n such that:
- n is at least every threshold of steps 1–5, in both branches;
- ε_box(n) ≤ ½n^{−p};
- n^p ≥ 34.

Then for n ≥ n_EIM and every (G, d, β) as in the setting,
  N(G, d) = 2M(G, d)(2π)^{−n/2}|Q_w|^{−1/2}·exp(Σ_{r=1}^{r₀}κ_r(R_{ℓ₀}(Y))/r! + θ),  |θ| ≤ 17n^{−p},
where Y ~ N(0, Q_w^{−1}) and θ ∈ ℂ (θ ∈ ℝ when δ = 0, since the κ_r are then real).

*Proof.*
1. *Integral representation.* Cauchy's formula with x_j = e^{β_j+iθ_j} gives N(G, d) = (2π)^{−n}M(G, d)∫_{[−π,π]^n}F_β.
   Here F_β(θ) = Π_{jk∈G}(1 + λ_jk(e^{i(θ_j+θ_k)} − 1))·e^{−iΣd_jθ_j}. The linear Taylor terms combine to iδᵀθ, because
   c₁(λ) = iλ.
2. *Outside ℬ₀.* ∫F_β = (2 + θ_box)J₀ (step 5b or Corollary BL), with |θ_box| ≤ ε_box(n) ≤ ½n^{−p}.
3. *Inside ℬ₀.* Theorem GB, with the r > r₀ terms dropped as above, gives
   J₀ = (1 + θ_GB)(2π)^{n/2}|Q_w|^{−1/2}exp(Σ_{r≤r₀}κ_r/r!), with |θ_GB| ≤ 8n^{−p}. Here (Λn)^{n/2}|A|^{1/2} = |Q_w|^{1/2}.
4. *Combining.* N/(formula without θ) = (1 + θ_box/2)(1 + θ_GB) =: 1 + x, with |x| ≤ ¼n^{−p} + 8n^{−p} + 2n^{−2p} ≤ 8.5n^{−p} ≤ ½.
   Put θ := Log(1 + x). Then |θ| ≤ |x|/(1 − |x|) ≤ 2|x| ≤ 17n^{−p}. ∎

So [IM] Theorem 1.2, for FULL's hosts, holds with **c_p* := 17 and m₀* := n_EIM**. Both are explicit.

## Step 6b (iteration 136): explicit Theorem 1.4 (EEP)

**Theorem EEP.** Let G = K_n − F with |F| ≤ 1, degrees d, β with spread ≤ C, δ := F(β) − d with ‖δ‖_∞ ≤ 1 and ‖δ‖₁ ≤ 2, and
Λ = Λ(G, d) ≥ Bn^{σ−1}. Put
  c_Δ := Σ_{r=2}^{r₀}2^{r+1}K_r(ℓ₀, S)(8e^{6C})^r/r!,  c_ξ := 2c_Δ + 9,  c′ := 4c_ξ,
with (ℓ₀, r₀) computed at p = 1. Let n ≥ n_EEP, the least n with:
- n ≥ n_EIM(1, σ, ε, B/2, C);
- n ≥ 4 and n^{1+σ} ≥ 16/B;
- n^σ ≥ 2/B;
- n^σ ≥ 2c_ξ/B.

Then for every edge uw of G, the uniform random d-factor H of G satisfies
  P(uw ∈ H) = λ_uw(β)(1 + θ_uw),  |θ_uw| ≤ c′/(Λn).

*Proof.*
1. *Ratio.* P/(1 − P) = N(G′, d − e)/N(G′, d), with G′ := G − uw and e := e_u + e_w ([IM] §6, exact).
2. *Hypotheses of EIM for G′.*
   - G′ is K_n minus ≤ 2 edges. The same β serves for both degree sequences.
   - The δ's are δ′ := δ − λ_uwe (for d) and δ″ := δ + (1 − λ_uw)e (for d − e). Both have ‖·‖_∞ ≤ 2 and ‖·‖₁ ≤ 4.
   - *Λ.* Σg′ = Σg − 2 and Σd changes by ≤ 2, so λ moves by ≤ 2/(Σg − 2) ≤ 4/(n(n − 1) − 4). Since Λ is 1-Lipschitz in λ,
     Λ′, Λ″ ≥ Λ/2 once Bn^{σ−1} ≥ 8/(n(n − 1) − 4). That holds for n ≥ 4 with n^{1+σ} ≥ 16/B. So EIM applies with B/2.
3. *EIM at p = 1.* M(G′, d − e)/M(G′, d) = e^{β_u+β_w} = λ_uw/(1 − λ_uw) exactly. Q_w(G′) is the same matrix for both
   sequences, so the prefactors cancel. Hence
   log[P/(1 − P)] = log[λ_uw/(1 − λ_uw)] + Σ_{r≤r₀}(κ_r(Z + W) − κ_r(Z))/r! + θ″ − θ′,
   where Z := R_{ℓ₀}(Y) for d, W := i(Y_u + Y_w), and |θ′|, |θ″| ≤ 17/n.
4. *Cumulant difference (a restricted-index form of Lemma EC).*
   - By multilinearity, κ_r(Z + W) − κ_r(Z) = Σ_{k=1}^{r}C(r, k)κ(W, …, W, Z, …, Z), with k copies of W.
   - Use Lemma EC's variables Y_jk := (Λ′n)^{1/2}(Y_j + Y_k). Then W = ½i(Λ′n)^{−1/2}(Y_uu + Y_ww), a loop term whose
     coefficient bound ½(Λ′n)^{−1/2} =: nC_W carries no factor n.
   - In EC's pattern count (step 3), every class that contains a W-slot takes one of 2 values (u or w) instead of n.
     With k ≥ 1 there is at least one such class, so the count is ≤ 2n^{v−1} in place of n^v. EC's bound therefore holds
     with an extra factor 2/n.
   - The coefficient bounds, all written as C_ℓ ≤ C°n^{−1}(Λ′n)^{−1/2}, are:
     - Z's linear term: ½‖δ′‖_∞(Λ′n)^{−1/2} ≤ (Λ′n)^{−1/2}, i.e. C° ≥ 1;
     - ℓ ≥ 3: 8e^{6C}Λ′(Λ′n)^{−ℓ/2} = 8e^{6C}n^{−1}(Λ′n)^{(2−ℓ)/2} ≤ 8e^{6C}n^{−1}(Λ′n)^{−1/2}, using Λ′n ≥ 1 (n^σ ≥ 2/B);
     - W: C_W = ½n^{−1}(Λ′n)^{−1/2}.
     So C° := 8e^{6C} works for every factor.
   - Hence |κ(W^k, Z^{r−k})| ≤ (2/n)·n^{r+1}K_r(ℓ₀, S)(C°)^r n^{−r}(Λ′n)^{−r/2} = 2K_r(C°)^r(Λ′n)^{−r/2}.
   - Summing over k gives ≤ 2^{r+1}K_r(C°)^r(Λ′n)^{−r/2}.
   - For r = 1 the difference is E W = 0. For r ≥ 2, (Λ′n)^{−r/2} ≤ (Λ′n)^{−1}.
   - So |Σ_r(κ_r(Z + W) − κ_r(Z))/r!| ≤ c_Δ/(Λ′n) ≤ 2c_Δ/(Λn).
5. *Log-odds.* ξ := log[P/(1 − P)] − log[λ_uw/(1 − λ_uw)] satisfies |ξ| ≤ 2c_Δ/(Λn) + 34/n ≤ (2c_Δ + 9)/(Λn) = c_ξ/(Λn),
   since 1/n = Λ/(Λn) ≤ ¼/(Λn).
6. *Probability.* P/λ_uw = e^ξ/(1 + λ_uw(e^ξ − 1)). The denominator lies between 1 and e^ξ, so |log(P/λ_uw)| ≤ 2|ξ|.
   Since 2|ξ| ≤ 1 (n^σ ≥ 2c_ξ/B), |θ_uw| = |e^{log(P/λ)} − 1| ≤ 4|ξ| ≤ 4c_ξ/(Λn) = c′/(Λn). ∎

Both of FULL's uses are covered:
- (IM2): F = ∅, δ = 0;
- (IM2′): F = {av}, δ = (1 − p_av)(e_a + e_v).

## Step 6c (iteration 136): FULL's derived constants c₂ (MV), c₁ (SWAP) and K₃ (TILT)

All of the following are for a C-tame sequence x on K_{m′}, with λ_res := Σx/(m′(m′ − 1)) ≤ 0.6, β := β*(x) and
p_uv := λ(β_u + β_v).

**Basic ranges.** e^{−2C}λ_res ≤ p_uv ≤ e^{2C}λ_res and 1 − p_uv ≥ e^{−2C}(1 − λ_res) ≥ 0.4e^{−2C}.
- *Proof.* The p_uv average to λ_res. Any two values of β_u + β_v differ by ≤ 2C, and t ↦ log λ(t) and t ↦ log(1 − λ(t))
  are 1-Lipschitz. ∎

**c₂ (MV, unit perturbation).** If ‖Δ‖_∞ ≤ 1 and m′ ≥ 100, then ‖β*(x + Δ) − β‖_∞ ≤ c₂/(λ_res m′), with
**c₂ := 400e^{10C+20}**, provided c₂/(λ_res m′) < 1.
- *Proof.* MV with T = 1 and FULL's Scale bounds: w̲ ≥ λ_res e^{−2C−4}/4 and w̄ ≤ λ_res e^{2C+4}. So α ≥ e^{−4C−8}/4 and
  Ξ ≤ 6/α² ≤ 96e^{8C+16}. Then ρ_∞ ≤ 96e^{8C+16}·4e^{2C+4}/(λ_res(m′ − 2)) ≤ 384·(100/98)e^{10C+20}/(λ_res m′).
- *Scale bounds, checked.* On [min(β_j + β_k) − 2, max + 2]:
  - λ ≥ λ_res e^{−2C−2} and 1 − λ ≥ 0.4e^{−2C−2} at the endpoints, so w̲ ≥ 0.4e^{−2C−2}λ_res ≥ λ_res e^{−2C−4}/4;
  - w̄ ≤ λ(max + 2) ≤ λ_res e^{2C+2}. ∎
- *Exposure step (MV (a)).* The base point is the parent's β restricted to the m − 1 child vertices, with ‖r‖_∞ ≤ 1.
  - The Scale bounds still hold with the *parent's* λ_res, because the β_j + β_k range only shrinks.
  - QINV is applied on m − 1 vertices, so the denominator is m − 3, and 384·100/97 ≤ 400.
  - So ‖β*(child) − β|‖_∞ ≤ c₂/(λ_res m) with the same c₂, for m ≥ 100.
- *Child density.* λ_res(child) = (Σy − 2y₁)/((m − 1)(m − 2)) ≥ (1 − 2y₁/Σy)λ_res ≥ (1 − 2e^{2C}/m)λ_res ≥ λ_res/2 for
  m ≥ 4e^{2C}.

**c₁ (SWAP (ii)).** Let x′ := x + e_a − e_b, also C-tame. Then N(x′)/N(x) = e^{β_b−β_a}(1 + θ) with |θ| ≤ c₁/(λ_res m′), where
  c″ := 2c′,  c₁ := 2(40c″e^{9C} + 8c₂),
for m′ ≥ m_SW, the least m′ ≥ max(n_EEP at B/2, 100) with (40c″e^{9C} + 8c₂)/(λ_res(m′ − 2)) ≤ ¼ (λ_res ≥ Bm′^{σ−1}/2).
- *Proof (FULL II.5 (ii), with each O(·) made explicit).*
  1. *Inputs.* EEP on (K_{m′}, x), with δ = 0: |θ_uv| ≤ c′/(Λm′).
     - EEP on (K_{m′} − av, x − e_a − e_v): ‖δ‖_∞ ≤ 1 and ‖δ‖₁ ≤ 2.
     - Its Λ is ≥ Λ_x/2 (as in EEP step 2), so P(bv | av) = p_bv(1 + θ′_v) with |θ′_v| ≤ c″/(Λ_xm′).
     - Here Λ_x = λ_res(1 − λ_res).
  2. *Codegree.* E_x codeg(a, b) = Σ_{v≠a,b}p_avp_bv(1 + θ_av)(1 + θ′_v). With c″/(Λ_xm′) ≤ 1 the error is
     ≤ m′e^{4C}λ_res²·3c″/(Λ_xm′) = 3c″e^{4C}λ_res/(1 − λ_res) ≤ 7.5c″e^{4C}λ_res.
  3. *Left side.* x_b = Σ_{v≠b}p_bv exactly (δ = 0) and P(ab) = p_ab(1 + θ_ab), so
     E_x[x_b − codeg − 1{ab}] = S_b + E₂, where S_b := Σ_{v≠a,b}p_bv(1 − p_av) and
     |E₂| ≤ 7.5c″e^{4C}λ_res + e^{2C}λ_res·c′/(Λ_xm′) ≤ 8c″e^{4C}λ_res.
  4. *Right side.* Likewise E_{x′}[x′_a − codeg − 1{ab}] = S′_a + E₂′ with |E₂′| ≤ 8c″e^{4C}λ_res. (Σx′ = Σx, so λ′_res = λ_res.)
     - By c₂ with Δ = e_a − e_b, ‖β′ − β‖_∞ ≤ c₂/(λ_res m′) =: η.
     - Each term p′_av(1 − p′_bv) is p_av(1 − p_bv)e^{t} with |t| ≤ 4η (1-Lipschitz logs).
     - So S′_a = S_a(1 + θ̄) with |θ̄| ≤ 8η when 4η ≤ 1. Here S_a := Σ_{v≠a,b}p_av(1 − p_bv).
  5. *Exact symmetry.* S_b = e^{β_b−β_a}S_a, because p/(1 − p) = e^{β_u+β_v}.
  6. *Divide.* S_a ≥ (m′ − 2)e^{−2C}λ_res·0.4e^{−2C}. So:
     - |E₂|/(e^{β_b−β_a}S_a) ≤ 8c″e^{4C}λ_res·e^{C}/(0.4(m′ − 2)e^{−4C}λ_res) = 20c″e^{9C}/(m′ − 2) =: |u₁|-bound;
     - |E₂′|/S_a ≤ 20c″e^{8C}/(m′ − 2) =: |u₂|-bound;
     - N(x′)/N(x) = e^{β_b−β_a}(1 + u₁)/(1 + θ̄ + u₂).
     Put X := (40c″e^{9C} + 8c₂)/(λ_res(m′ − 2)) ≥ |u₁| + |u₂| + |θ̄| (using λ_res ≤ 1), and assume X ≤ ¼.
     - |log(1 + z)| ≤ (4/3)|z| for |z| ≤ ¼, so L := log(N(x′)/N(x)) − (β_b − β_a) satisfies |L| ≤ (4/3)X ≤ ⅓.
     - Then |θ| = |e^L − 1| ≤ |L|e^{|L|} ≤ 1.87X.
     - With m′ ≥ 100, X ≤ 1.03·(40c″e^{9C} + 8c₂)/(λ_res m′).
     So both |θ| and |L| are ≤ c₁/(λ_res m′) with **c₁ := 2(40c″e^{9C} + 8c₂)**. ∎

**K₃ (TILT).** Use TILT's proof with explicit constants.
- SWAP (ii) is applied at x = child_S on m′ = m − 1 vertices. Its |L| is ≤ c₁/(λ_res(child)(m − 1)) ≤ 2c₁/(λ_res(m − 1)).
- MV (a) contributes ≤ 2c₂/(λ_res m).
- So each swap changes LR by a factor e^{±κ}, with κ ≤ (2c₁ + 2c₂)/(λ_res(m − 2)).
- There are ≤ y₁ ≤ λ_res(m − 1)e^{2C} swaps. Hence
  **K₃ := 2.1(c₁ + c₂)e^{2C}** (since 2(m − 1)/(m − 2) ≤ 2.1 for m ≥ 100).

**Summary: every literature constant of FULL is now an explicit expression.**

| FULL constant | Value | Source |
|---|---|---|
| c_p (IM1) | 17 | Theorem EIM |
| c′ (IM2, IM2′) | 8c_Δ + 36 | Theorem EEP |
| c₂ (MV) | 400e^{10C+20} | step 6c |
| c₁ (SWAP) | 2(80c′e^{9C} + 8c₂) | step 6c (c″ = 2c′) |
| K₃ (TILT) | 2.1(c₁ + c₂)e^{2C} | step 6c |
| B* | 2e^{K₃} | FULL V.1(3) |
| Γ | 3 | FB-SUCC(b), explicit (§108) |
| m₁ | max(n_EIM(3, ⅛, ε, B/4, C), n_EEP, m_SW, FULL V.1(7) cutoffs) | steps 1–6 |

The thresholds are explicit but astronomically large, because K_r(ℓ₀, S) contains Bell(2r)·(rℓ₀ − 1)!!·S^{rℓ₀/2} with
S = 24e^{30C}. This does not affect expected polynomial time: m₁ is a constant, and nodes with m ≤ m₀ are BASE nodes.
Next: the threshold script (log-scale evaluation of every "least n with …" condition), then the constructive restatement
of FULL.

## Step 6d (iteration 137): closed forms for the remaining constants, and three corrections

This step replaces every remaining "(explicit)" in steps 1–5 by a formula, so that a script can evaluate each threshold.
It found three errors, all at the level of constants.

### Correction 1: ℓ₀ needs a positive exponent margin

- *The problem.* Theorem GB claims each step costs ≤ n^{−p}/(4s). That needs a positive power of n to spare. With
  [IM]'s ℓ₀ = 2⌈(1 + p)/σ⌉ the margin is zero whenever (1 + p)/σ is an integer. FULL's p = 3, σ = ⅛ is such a case.
  - The first dropped cumulant r = r₀ + 1 = ℓ₀ − 1 has ⌈r/2⌉σ = ℓ₀σ/2 = 1 + p, so its bound is K_r(C^♯)^r·n^{−p}.
  - The first truncated Taylor term (r = 1, ℓ = ℓ₀ + 2) is 8e^{6C}B^{−ℓ₀/2}K₁·n^{−p}.
  - Neither constant is ≤ 1/(4s).
  - [IM]'s O(n^{−p}) is still true, with a large constant. Only my "c_p* = 17" was wrong.
- *Fix.* Use ℓ₀⁺ := 2⌈(1 + p)/σ⌉ + 2 and r₀⁺ := ℓ₀⁺ − 2 in the formula.
  - Then the first dropped cumulant has ⌈r/2⌉σ ≥ 1 + p + σ.
  - In the truncation, r = 1 needs ℓ ≥ ℓ₀⁺ + 2, and r ≥ 2 gives exponent ≤ 1 − σℓ₀⁺/2 ≤ −p − σ.
  - So every step has margin n^{−σ}, and "≤ n^{−p}/(4s)" holds for n ≥ an explicit threshold.
  - Also r₀⁺ ≤ 2(1 + p)/σ + 2 ≤ s = ⌊4(p + 1)/σ⌋ (since 2(p + 1)/σ ≥ 3) and ℓ₀⁺ ≤ ℓ₁, so Lemma TS covers the new orders.
- *Consequence.* Theorem EIM holds with c_p* = 17 for the formula F_p⁺ built from (ℓ₀⁺, r₀⁺). FULL's F_p must use
  (ℓ₀⁺, r₀⁺). For p = 3, σ = ⅛ these are (66, 64). The same applies to Lemma FC (ℓ₀ → ℓ₀⁺) and to c_Δ in EEP (r₀ → r₀⁺ at
  p = 1).

### Correction 2: Corollary IB does not need (and cannot afford) the factor W_n

- *The problem.* Step 5a's IB carried W_n := (upper bound of |J₀|)/(lower bound of |J₀|). That is e^{Θ(n)}, which
  e^{−mc_In^{2ε}} cannot absorb for m = 1.
- *Fix.* J₀ is exactly proportional to the truncated expectation:
  J₀ = |A|^{−1/2}(2π/(Λn))^{n/2}·P(X ∈ U_n(ρ))·E e^{R(TX̂)}, with X̂ := X conditioned on U_n(ρ).
  [IM]'s `cumdifference` compares E e^{f(X̊)} with this same E e^{R(TX̂)} (its proof compares the cumulants of R_{ℓ₀}(TX̂)).
- *(Jmbound), explicitly.* Î = (2π/(Λn))^{(n−m)/2}·(P(X ∈ U_m(ρ) × U)/P_m)·E e^{f(X̊)}, where P_m := P(N(0, (Λn)^{−1}I_m) ∈ U_m(ρ)).
  Since P_m ≥ 1 − 2me^{−n^{2ε}/2} ≥ ½, the bracket is ≤ 2.
- *Corrected IB.* By FC and GB both expectations are exp(Σκ_r/r!)(1 + θ) with |θ| ≤ ½. So
  |I(φ₁, …, φ_m)| ≤ 16·exp(−m(c_In^{2ε} − K_CD′))·(Λn/(2π))^{m/2}·|A|^{1/2}|J₀|,
  where K_CD′ := K_CD(1 + πb′) (Lemma CD′ below).
- With Λn ≤ n/4, this is ≤ 16e^{−mc_In^{2ε}/2}|A|^{1/2}|J₀| once
  **(IB)** c_In^{2ε}/2 ≥ K_CD′ + ½ln(n/(8π)).
  So L(j) := 16e^{−jc_In^{2ε}/2}|A|^{1/2}|J₀|, and the Appendix B sum is ≤ 32n‖M‖_∞e^{−c_In^{2ε}/2}|A|^{1/2}|J₀| when
  n‖M‖_∞e^{−c_In^{2ε}/2} ≤ ½.
- *Also checked:* |z_j + z_k|_{2π} ≥ ρ₀/(2u) for j ≤ m < k. Here |z_j| ≥ ρ₀/u, |z_j| ≤ π + (4/3)t_oρ (since |y_j| ≤ (t_o/n)Σ|φ_ℓ|) and
  |z_k| ≤ uS₁/n. The bound holds when uS₁/n ≤ ρ₀/(2u) and (4/3)t_oρ + uS₁/n ≤ π/2.

### Correction 3: Lemma GP's conditions (constant 9, not 6.5)

Take η := ρ₀/(3uρ). For j ∉ M(θ, ηρ), |φ_j| ≤ u|θ_j| + (u/n)Σ_k|θ_k| ≤ 2uηρ + u·b(η)ρn^{−σ−2ε}/η. This is ≤ ρ₀ iff
**(GP1)** n^{σ+2ε} ≥ 9u²b(η)(ρ/ρ₀)².
For j ∈ M(θ, ηρ), (x + y + z)² ≤ 3(x² + y² + z²) with z ≤ ρ₀/3 = uηρ gives Σφ_j² ≤ 3u²Σθ_j² + 6u²|M|η²ρ² ≤ 9u²Σ_Mθ_j². So
ℬ_θ(η) maps into ℬ_φ iff **(GP2)** n^ε ≥ 9u²b(η).

### Closed forms for the matrix constants (from [mother, Lem. 4.9], n_⊥ = 0)

*Inputs (step 1).* r ≤ 2e^{12C}, g := γ^{−1/2} ≤ √2e^{6C}, d_min ≥ ½e^{−6C}, d_max ≤ e^{6C}.

[mother, Lem. 4.9] (d) gives, verbatim:
- ‖T‖_{1,∞} ≤ (rg + 1)d_min^{−1/2};
- ‖T^{−1}‖_{1,∞} ≤ (r + 1)(rg + 1)d_max^{1/2};
- ‖T − D^{−1/2}‖_max ≤ ((r² + r)/2 + r²g)d_min^{−1/2}/n;
- ‖T^{−1} − D^{1/2}‖_max ≤ (3r/2 + r²(½ + 2g))d_max^{1/2}/n.

Substituting:

| Symbol | Meaning | Bound |
|---|---|---|
| b | ‖T‖_{1,∞} | 6e^{21C} |
| b′ | ‖T^{−1}‖_{1,∞} | 12e^{33C} |
| t_o | n·max_{j≠k}\|T_jk\| | 13e^{33C} |
| t_d, t_min | max and min of T_jj | 2e^{3C} and ½e^{−3C}, for n ≥ n_T |
| u | bounds \|(T^{−1})_jj\| and n\|(T^{−1})_jk\| | 17e^{33C} |
| u_min | min (T^{−1})_jj | ½e^{−3C}, for n ≥ n_T |
| n_T | | ⌈83e^{36C}⌉ |
| ρ₀/ρ | t_min/(9t_d) | e^{−6C}/36 |
| η | ρ₀/(3uρ) | e^{−39C}/1836 |
| ‖M‖_∞ | for M = 2πT or 2πT^{−1} | ≤ 2πb′ = 24πe^{33C} |

*M_property for M = 2πT^{−1}* (the case M = 2πT is the same with the roles swapped):
- κ_d = πe^{−3C}, K_d = 4πe^{3C}, κ_o = 34πe^{33C};
- κ′_d = e^{−3C}/(4π), K′_d = e^{3C}/π, κ′_o = 13e^{33C}/(2π).

*CUT3's T_m (dimension n − m ≥ n/2, n ≥ 24).* d_min ≥ ¼e^{−6C}, r_m ≤ 4e^{12C} and γ_m ≥ ¼e^{−12C}. Hence:
- t_o^{(m)} ≤ 168e^{33C};
- t_d^{(m)} ≤ 3e^{3C} for n ≥ 168e^{36C};
- ‖T_m^{−1}‖_∞ ≤ 45e^{33C};
- η̄ ≤ (16/3)e^{6C}(81e^{12C} + 168⁴e^{132C}) ≤ 4.3·10⁹·e^{138C}.

*τ_J (Lemma RD).* T_J = [[I, T₁₂], [0, T₂₂]], so T_J^{−1} = [[I, −T₁₂T₂₂^{−1}], [0, T₂₂^{−1}]].
- Write N := T^{−1}. By the block-inverse formula, T₂₂^{−1} = N₂₂ − N₂₁N₁₁^{−1}N₁₂.
- Lemma MT bounds ‖N₁₁^{−1}‖_∞ ≤ 2/u_min when m ≤ ζn with ζ ≤ u_min/(2u).
- So ‖T₂₂^{−1}‖_∞ ≤ u + u + (ζu)(2/u_min)u ≤ 3u, and ‖T_J^{−1}‖_{1,∞} ≤ 1 + 3u(b + 1).
- Hence **τ_J := 1 + 3u(b + 1) ≤ 358e^{54C}** and a_RD = 100e^{3C}u³τ_J ≤ 1.76·10⁸·e^{156C}. *(Both corrected in step 6f:
  τ_J = 663e^{66C} (Correction 6) and a_RD = 1500e^{3C}uτ_J² (Correction 7).)*

*(Superseded by step 6f, Correction 5: the linear-coefficient bound below is wrong when Λn ≫ n^{2σ}; use K_CD″.)*
**Lemma CD′ (explicit `cumdifference`, with ‖δ‖_∞ ≤ 2).** |θ_CD| ≤ K_CD′·m, where:
- K_CD′ := K_CD(1 + πb′) (using S₁ ≤ πb′m);
- K_CD := Σ_{r≤r₁}K_r(ℓ₀⁺, S_*)(C^♭)^r[(rℓ₀⁺/2)μ₀ + rν]/r!;
- S_* := 1508e^{66C};
- C^♭ := max(1 + a_RD/2, 50e^{3C} + 8e^{6C});
- μ₀ := 8t_d² + 32t_dt_o + 4t_o² ≤ 1540e^{66C};
- ν := 8(ℓ₀⁺ + 1)u + 4a_RD + a_RD².

*Proof.* Lemma ECD with these inputs. Every coefficient bound has the form C_ℓ ≤ C^♭n^{−1}(Λn)^{−1/2}, using Λn ≥ 1:
- linear: |iδ_j + α_j|·½(Λn)^{−1/2} ≤ (1 + a_RD/2)(Λn)^{−1/2}, since ΛS₁(Λn)^{−1/2} ≤ n^{−σ};
- quadratic: C₂ := ½a_RDS₁/n², via Ỹ_jỸ_k = (Λn)^{−1}(Y_jk² − Y_jj²/4 − Y_kk²/4)/2;
- ℓ ≥ 3: (50e^{3C} + 8e^{6C})Λ(Λn)^{−ℓ/2}.

The differences, with the S_n-average for the covariances, are:
- *Covariance.* Σ_{s≤m}(t_js + t_ks)(t_j′s + t_k′s) averages to ≤ (m/n)μ₀ for meeting pairs and ≤ (m/n)μ₀/n for disjoint pairs.
  So μ = (m/n)μ₀, and its contribution is ≤ (rℓ₀⁺/2)(C^♭)^rμ₀m.
- *Linear.* μ₁n²C₁ = (a_RD/2)Λ^{1/2}n^{1/2}S₁. By parity a second odd factor is present. If it is ℓ ≥ 3 the term is
  ≤ 2a_RD(C^♭)^{r−1}S₁; if it is another linear factor, ≤ (2a_RD + a_RD²)(C^♭)^{r−2}S₁. (No μ′₁ variant is needed, because
  ‖δ‖_∞ ≤ 2.)
- *Quadratic.* μ₂ = 1, giving ≤ 2a_RD(C^♭)^{r−1}S₁.
- *ℓ ≥ 3.* By LT(d), Σ_{j<k}|Δc^{(ℓ)}| ≤ 100(ℓ + 1)e^{3C}Λ(Λn)^{−ℓ/2}·nuS₁, so μ_ℓ ≤ 2(ℓ + 1)uS₁/n, giving ≤ 8(ℓ₀⁺ + 1)u(C^♭)^rS₁.
- *Covariance constant.* {Ỹ_jk} has |Cov| ≤ 9t_d² (meeting) and ≤ (32t_dt_o + 4t_o²)/n (disjoint), so S_* covers both
  families. ∎

### The complete threshold list (one branch; the script evaluates both)

All inequalities below are in n, with constants from the table above and steps 1–5. Each has a positive margin (a power
n^{c}, c > 0, or an exponential) against a constant, so "least n with …" is well defined.

| Id | Source | Inequality |
|---|---|---|
| T1 | step 1, E2/E4 | n ≥ max(24, m₀^{(2)}, ⌈4e^{24C}⌉, n_T, 168e^{36C}) |
| T2 | Lemma AD (i)–(iv) | as stated, with t₂ = 1 (inbox) and t₂ = 4/3 (shifted boxes), E with a_lin = 2 (+E_γ, g_γ = a_RD) |
| T3 | Lemma TS(4) | s·Bell(s)·s!·Δ_{ℓ₁}·R_max^{s−1} ≤ n^{−p}/(4s) |
| T4 | Lemma TS(5) | s·Bell(s)·s!·D_s·(2R_max + 1)^s ≤ n^{−p}/(4s), with D_s := 30(4ℓ₁n²e^{6C}(2b)^{ℓ₁}·2)^s·(n/B)^{sℓ₁/2}·(2n)^{1/2}e^{−t₁²n^{2ε}/4}, and n ≥ sℓ₁ + (sℓ₁)², p_out ≤ ¾ |
| T5 | GB, ECD ℓ₁ → ℓ₀⁺ | Σ_{r≤s}(4r/r!)K_r(ℓ₁, S)(C^♯)^r·max(1, B^{−1})^{ℓ₀⁺/2+1}·n^{−p−σ} ≤ n^{−p}/4 (for ℓ > ℓ₀⁺ + 2 use (Λn)^{1−ℓ/2} ≤ (Λn)^{−ℓ₀⁺/2} since Λn ≥ 1) |
| T6 | GB, drop r₀⁺ < r ≤ s | Σ_{r₀⁺<r≤s}K_r(ℓ₀⁺, S)(C^♯)^r·n^{−p−σ}/r! ≤ n^{−p}/4 |
| T7 | CUT1 | ½c_ηn^{ε} ≥ ½ln n + 2 + 3C + K_Jn^{−σ} + 3/n |
| T8 | CUT2 | e^{−6C}log²n/14 ≥ ½ln(πe^{6C}n) + K_Jn^{−σ} + (ln 4)/n |
| T9 | CUT3 | n^{2ε} ≥ (4/(c₂η²))ln(2πn·e^{2c₃}); η̄η̌⁴B^{−1}n^{−σ+4ε} ≤ 1 |
| T10 | GP | (GP1), (GP2) |
| T11 | case split | n ≥ n_SP = ⌈(8Be^{3C})^{1/ε}⌉ (sparse); n^ε > b(η)/η² (dense, Corollary BL) |
| T12 | IB | (IB); S₁/n ≤ ρ₀/(4u²); (4/3)t_oρ + uS₁/n ≤ π/2; m ≤ ζn with ζ ≤ u_min/(2u) and ζ ≤ ζ* |
| T13 | Appendix B | 9n^{−σ−ε} ≤ ζ*; B^{−1/2}n^{−σ/2+ε} ≤ ρ*; n‖M‖_∞e^{−c_In^{2ε}/2} ≤ ½; n^{σ+ε} ≥ 2(ρ/ρ₀)² |
| T14 | EIM | ε_box ≤ ½n^{−p}, where ε_box := 2(ε_C1 + ε_C2 + ε_C3) + 64n‖M‖_∞e^{−c_In^{2ε}/2} (sparse) or 2(ε_C1 + ε_C2 + ε_C3) (dense); n^p ≥ 34 |

Here:
- ε_C1 := e^{−½c_ηn^{1+ε}};
- ε_C2 := e^{−e^{−6C}n log²n/14};
- ε_C3 := 4n·e^{−c₂η²n^{2ε}/4};
- c_η = η²e^{−6C}/(8π²), c₂ = e^{−6C}/(4π²);
- c_I = (e^{−6C}/(4π²))(ρ₀/(uρ))² (from E1(a) with |z_j + z_k|_{2π} ≥ ρ₀/(2u), ≥ n/2 cross edges per j, and Λnρ² = n^{2ε}).
EEP and step 6c add the thresholds listed there.

## Step 6e (iteration 138): Correction 4 (CUT2's cut-off) and the evaluated thresholds

### Correction 4: CUT2 with cut-off ½n^{1−ε/2} instead of Λ^{−1}log²n

- *The problem.* With [IM]'s cut-off Λ^{−1}log²n, CUT2's bound is e^{−e^{−6C}n log²n/7}. Comparing it with the lower
  bound of |J₀|, which carries e^{O(n)}·e^{3Cn}, needs log n ≳ 7e^{6C}. That threshold is doubly exponential in C:
  about 10^{63} for C ≈ 24. It is finite, so this is not an error. But it is avoidable, and it dominated everything
  else.
- *Fix.* Apply CUT1 and CUT2 with η/2, as [IM]'s `goodplaces` proof does, and take the CUT2 cut-off g := ½n^{1−ε/2}.
  - Outside CUT1 ∪ CUT2 there are ≤ ½n^{1−ε/2} middle coordinates, and one of U₁, U₂ has < g coordinates. So the other
    has ≥ n − n^{1−ε/2}, which is exactly CUT3's setting.
  - Coordinates near π that remain are in M(θ, ηρ). They are handled by CUT3 if Σθ_j² ≥ bn^{−σ}Λ^{−1}, and by the tiles
    otherwise, unchanged.
  - The F* lemma is unchanged, since one of U₁, U₂ has more than n/2 coordinates.
- *New bound (CUT2′).* |U₁||U₂| ≥ (n/3)g = n^{2−ε/2}/6, so
  ∫_{ℬ″}|F_β| ≤ 2(2π)^n·exp(−½e^{−6C}Λ(n^{2−ε/2}/6 − 2)).
  Relative to |J₀| this is ≤ ε_C2 := exp(−e^{−6C}Bn^{1+σ−ε/2}/26) once
  e^{−6C}Bn^{σ−ε/2}/23 ≥ ½ln(πe^{6C}n) + K_Jn^{−σ} + (ln 4 + 2)/n.
  The threshold is now polynomial in e^C and K_J.

### Evaluated thresholds (experiments/im_thresholds.py, results/im_thresholds.txt)

*Parameters.* FULL's p = 3, σ = ⅛, ε = σ/16, B = 1. C = 2C₁ + 2 = 24.02, from TAME-λ with band (ε_F, K) = (⅛, 2).
EIM is evaluated at B/4 (the worst case used), EEP at B/2.

| Quantity | Value |
|---|---|
| ln n_EIM (max of T1–T14, both branches) | ≤ 2.32·10⁹. Dominated by GB-T5 for shifted boxes: K_r(ℓ₁, S_*) at r ≤ s = 128, ℓ₁ = 2816 |
| ln n_EEP | ≤ 5.8·10⁸ |
| ln c_Δ, ln c′ | 4.019·10⁵ |
| ln c₂, ln c₁, ln K₃ | 266.2, 4.021·10⁵, 4.022·10⁵ |
| B* = 2e^{K₃} | K₃ = e^{402180} |
| ln m₁ ([IM]-dependent part) | ≤ 2.32·10⁹, i.e. m₁ ≤ 10^{1.005·10⁹} |
| c_p | 17, with (ℓ₀⁺, r₀⁺) = (66, 64) |

These are crude and astronomically large. They come mainly from Lemma EC's factor max(1, S)^{rℓ̂/2} with S ≈ e^{30C}–e^{66C}.
For constructiveness only finiteness and explicitness matter. They are constants, so they do not affect expected
polynomial time in n.

*What the script certifies and what it does not.*
- It evaluates the inequalities listed in step 6d (with Correction 4) on a fine grid L = ln n ∈ [1, 10¹⁸], and reports
  the last failure.
- Each inequality is eventually monotone in L: a positive power or exponential against logarithms. So the reported
  values are upper bounds on the thresholds.
- It does not re-check the derivations of the inequalities; those are in steps 1–6d.
- test_im_thresholds_all_finite checks that every threshold is finite.

## Step 6f (iteration 139): second check pass — Correction 5 (Lemma CD′) and script fixes

### Correction 5: the linear coefficient in Lemma CD′

- *The error.* Step 6d bounded the linear coefficient by C₁ ≤ (1 + a_RD/2)n^{−1}(Λn)^{−1/2}, "since ΛS₁(Λn)^{−1/2} ≤ n^{−σ}".
  That inequality only gives
  nC₁ = ½(Λn)^{−1/2}·max_j|iδ_j + α_j| ≤ (Λn)^{−1/2} + (a_RD/2)ΛS₁(Λn)^{−1/2} ≤ (Λn)^{−1/2} + (a_RD/2)n^{−σ}.
  This is not O((Λn)^{−1/2}) when Λn ≫ n^{2σ}.
- *Correct uniform bound.* Every coefficient bound is ≤ C^♭n^{−1−σ/2}, with
  **C^♭ := max(1, B^{−1/2} + a_RD/2, cc·B^{−1/2})** and cc := 50e^{3C} + 8e^{6C}.
  - Linear: as above, with (Λn)^{−1/2} ≤ B^{−1/2}n^{−σ/2}.
  - Quadratic: C₂ = ½a_RDS₁/n² ≤ ½a_RDρn^{−1−σ−ε} ≤ ½a_RDB^{−1/2}n^{−1−3σ/2}.
  - ℓ ≥ 3: ccΛ(Λn)^{−ℓ/2} ≤ cc·n^{−1}(Λn)^{−1/2}.
  This is [IM]'s C_ℓ = O(n^{−1−σ/2}).
- *The terms of Lemma ECD, recomputed.* With ΠC over the factors that do not carry the difference:
  - *Covariance:* n^{r+1}(C^♭n^{−1−σ/2})^r·(rℓ₀⁺/2)(m/n)μ₀ ≤ (C^♭)^r(rℓ₀⁺/2)μ₀m.
  - *Linear difference with a second linear factor* (r ≥ 2). The pair contributes exactly
    (nC₁)(μ₁n²C₁) = ¼(Λn)^{−1}(2 + a_RDΛS₁)·n·a_RDΛS₁ = ½a_RDS₁ + ¼a_RD²ΛS₁².
    With the factor 4 and the other r − 2 factors this is ≤ (C^♭)^{r−2}(2a_RDS₁ + a_RD²ΛS₁²). This is [IM]'s O(n^εS₁) + O(ΛS₁²),
    without the n^ε.
  - *Linear difference with an odd ℓ ≥ 3 factor:* 4·½a_RDΛS₁(Λn)^{−1/2}n^{−1}·cc·n^{−1}(Λn)^{−1/2}·n^{r+1}(C^♭n^{−1})^{r−2}
    ≤ 2a_RD·cc·(C^♭)^{r−2}S₁.
  - For r = 1 the linear difference has mean 0.
  - *Quadratic (μ₂ = 1):* ≤ 2a_RD(C^♭)^{r−1}S₁.
  - *ℓ ≥ 3:* μ_ℓ ≤ 2(ℓ + 1)uS₁/n relative to C_ℓ = ccΛ(Λn)^{−ℓ/2}, giving ≤ 8(ℓ₀⁺ + 1)u·cc·(C^♭)^{r−1}S₁.
- *Collecting,* with S₁ ≤ πb′m and ΛS₁² ≤ m (Corollary IB, proof step 3):
  |θ_CD| ≤ K_CD″·m,
  K_CD″ := Σ_{r≤r₁}(K_r(ℓ₀⁺, S_*)(C^♭)^r/r!)·[(rℓ₀⁺/2)μ₀ + r(ν′πb′ + a_RD²)],
  ν′ := 4a_RD + 2a_RD·cc + 8(ℓ₀⁺ + 1)u·cc.
  K_CD″ replaces K_CD′ in condition (IB). The form |θ_CD| = O(m) is unchanged.

### Script fixes (experiments/im_thresholds.py) for shifted boxes

For shifted boxes the script had used the in-box coefficient bounds. Corrected:
- *Lemma AD.* The linear coefficient is a_lin = 2 + a_RD√B (Lemma FC's ā). This was already dominated by E_γ.
- *R_max.* Adds the α term a_RDL₀n^{1−σ/2+ε} and the γ term 8a_RDL₀²n^{1−σ/2+2ε}.
- *T4's growth constant.* Includes the γ and α coefficient sums.
- *T5.* The other factors use C^♭.
- *GB-T6 (dropping r₀⁺ < r ≤ s)* is applied only in the box: Lemma FC keeps all r ≤ r₁. Keeping it would be harmless.

The maximum moves from 2.3136·10⁹ to 2.3173·10⁹ (the shifted-box T5). K_CD″ changes the IB threshold (below).

### Correction 6: τ_J must also bound the off-diagonal entries of T_J^{−1}

- *What was missed.* Lemma RD uses T_J^{−1} to move the coefficients of Ỹ_j (j ≤ m) onto the other variables. For this the
  entries must be O(1/n), not only the row and column sums. "τ_J bounds the M_property constants of T_J" includes
  n·max|off-diagonal entry|.
- *The entry bounds.* The block −T₁₂T₂₂^{−1} has entries |Σ_ℓT_{jℓ}(T₂₂^{−1})_{ℓk}| ≤ (t_o/n)·‖T₂₂^{−1}‖₁ ≤ 3ut_o/n, since row j ≤ m
  of T₁₂ contains no diagonal entry of T. The off-diagonal entries of T₂₂^{−1} = N₂₂ − N₂₁N₁₁^{−1}N₁₂ are ≤ (u + 2ζu²/u_min)/n ≤ 2u/n.
- *Corrected value.* **τ_J := max(1 + 3u(b + 1), 3ut_o) = 3ut_o ≤ 663e^{66C}**, not 358e^{54C}. Hence
  a_RD ≤ 100e^{3C}u³τ_J ≤ 3.3·10⁸·e^{168C}.
- This changes only the shifted-box thresholds (through a_RD in E_γ, C^♭ and K_CD″), and the maximum only slightly
  (re-run below).

### Correction 7: Lemma RD's constant, re-derived

Notation: W := −T₁₂T₂₂^{−1}, so Ỹ_j = Σ_{ℓ>m}W_{jℓ}Ỹ_ℓ for j ≤ m, with |W_{jℓ}| ≤ τ_J/n and row sums ≤ τ_J (Correction 6).
By LT(d) and E2, for ℓ ∈ {1, 2},
  |Δc_{ℓ,jk}| ≤ 75λ_jk|z_j + z_k| ≤ 150e^{3C}Λu(|φ_j|[j ≤ m] + |φ_k|[k ≤ m] + 2S₁/n).
Hence Σ_k|Δc_{ℓ,jk}| ≤ 150e^{3C}Λu(n|φ_j|[j ≤ m] + 3S₁).

- *Linear.*
  - For k > m, the direct coefficient is ≤ 450e^{3C}uΛS₁.
  - Coefficients at j ≤ m (size ≈ Λnu|φ_j|) are moved through W and add ≤ Σ_{j≤m}150e^{3C}Λu(n|φ_j| + 3S₁)·τ_J/n
    ≤ 600e^{3C}uτ_JΛS₁ (m ≤ n).
  - So |α| ≤ 1050e^{3C}uτ_JΛS₁.
- *Quadratic.* Substitute into (Ỹ_j + Ỹ_k)²:
  - direct diagonal terms: ≤ 450e^{3C}uΛS₁;
  - direct off-diagonal terms: ≤ 2·150e^{3C}Λu·3S₁/n;
  - terms with one W factor: ≤ 2Σ_{j≤m}150e^{3C}Λu(|φ_j| + 2S₁/n)τ_J/n ≤ 900e^{3C}uτ_JΛS₁/n;
  - terms with two W factors: ≤ Σ_{j≤m}Σ_k|Δc_{2,jk}|(τ_J/n)² ≤ 600e^{3C}uτ_J²ΛS₁/n.
  The diagonal γ_ℓℓ collects at most n of the off-diagonal-size terms, which is still ≤ 1500e^{3C}uτ_J²ΛS₁.

**a_RD := 1500e^{3C}uτ_J²** covers every case. The step 5a value 100e^{3C}u³τ_J does not dominate the two-W term once
τ_J > u², which holds after Correction 6. With u = 17e^{33C} and τ_J = 663e^{66C}: a_RD ≤ 1.13·10¹⁰·e^{168C}. The form
of Lemma RD is unchanged.

### Correction 8: the lattice wrap in Appendix B's condition P2 (a gap in [IM]'s application, closed with a margin)

- *The gap.* [IM]'s proof of `boxingOK` says that conditions (i) and (ii) of `MishaMagic` imply |w_j| > ρ₀ and
  Σ_{j∈J}w_j² ≤ Λ^{−1}n^{−σ+ε}. That holds if the point x′ ∈ B − B_abs supplied by (ii) (equivalently P2 in the definition
  of Ω_J) satisfies x′_j = w_j on J. But (ii) is stated with τ_B, which may wrap.
  - A tile's base point x = Σ_{j∈J}t_jf_j has θ = Tx = 2πt, supported on J.
  - If some |θ_i| > π − bρ (i ∈ J), then x + y with y ∈ U_J(ρ) can leave B. In that case x′ = x + y − ℓ with
    ℓ = 2πT^{−1}k ≠ 0.
  - Such tiles exist in the sparse branch, since ℬ_φ allows a few coordinates near ±π in θ.
- *The fix.* Let W ⊆ J be the wrapped indices, e_i := Σ_{s≠i}(T^{−1})_{is}θ_s, and c_a as in Appendix B.
  - *Errors.* l:oneU(a) gives Σ_J|t_j| ≤ c_aζnρ. Hence |e_i| ≤ 2πuc_aζρ and |W| ≤ 4c_aζnρ (wrapped |t_j| ≥ ¼).
  - *Non-wrapped i ∈ J:* x′_i = x_i − ℓ_i with |ℓ_i| ≤ 2π|W|u/n ≤ 8πuc_aζρ.
  - *Wrapped i:* x′_i = (T^{−1})_{ii}(θ_i − 2πk_i) + e_i − Σ_{s∈W∖i}2π(T^{−1})_{is}k_s, and |θ_i − 2πk_i| = 2π − |θ_i| ≥ |θ_i|. So
    |x′_i| ≥ |x_i| − 2|e_i| − 2π|W|u/n.
  - In both cases **|w_i| ≤ |x′_i| + c_wrζρ with c_wr := 12πuc_a**.
- *Margins.* Define ℬ_φ (hence B_abs, GP and the tiles' P2) with **ρ₀^{GP} := ρ₀/2 = ρe^{−6C}/72**, and keep (i)'s
  threshold ρe^{−6C}/36 for Corollary IB's c_I. Add the condition
  **(WR) c_wrζ ≤ 0.01·e^{−6C}/72**, i.e. 9n^{−σ−ε}·12πuc_a ≤ e^{−6C}/7200.
  - Then for j ∈ J, |x′_j| ≥ ρe^{−6C}/36 − c_wrζρ ≥ ρ₀^{GP}, so J ⊆ M(x′, ρ₀^{GP}).
  - Also (|x′_j| + c_wrζρ)² ≤ 1.03x′_j², so Σ_Jw_j² ≤ 1.03Λ^{−1}n^{−σ+ε} and |J| ≤ 1.03(ρ/ρ₀^{GP})²n^{1−σ−ε}.
  - Corollary IB's inputs change by these factors only. ΛS₁² ≤ 1.03m·n^{−σ+ε} ≤ m still holds for n^{σ−ε} ≥ 1.03.
- *Effect on the constants.* GP uses ρ₀^{GP} (η := ρ₀^{GP}/(3uρ), which is half as large), and the |J| bounds get the
  factor 4.12. The threshold script is updated.
- *Why this is a gap and not an error in [IM]'s theorem.* `MishaMagic` itself is correct as stated. The gap is in
  checking its hypothesis (ii) ⇒ IB's assumptions (b) in the application, and the margin closes it.

### Correction 9: condition Z2 (l:oneU(c))

In l:oneU(c), a wrapped index (k_j ≠ 0) has |t_j| ≥ ½ − K′ρ, because the tile moves t by at most ‖M^{−1}‖_∞ρ_J^+ ≤ K′ρ. So
|t_j + k_j| = 1 − |t_j| ≤ |t_j| + 2K′ρ, and Σ_{[n]}|t_j + k_j| ≤ (c_a + 2K′)ζnρ, not (c_a + 2)ζnρ. Z2 becomes
ζ < κ_d/(18K_dκ_o(c_a + 2K′)). Z1 and c_a were re-derived from the proof (S-property bound Σ_J|a_j| ≤ ⅔ζnρ and
‖a‖₁ ≤ (1 + ζ)nρ/3) and are unchanged. Constant-level.

### Correction 10: S-lemma (a), an inequality in [IM]'s proof, closed by a stronger condition Z6

- *The problem.* [IM]'s proof of S-lemma (a) concludes |t_j| > ρ/(6m_jj) > ρ_J^−. But
  ρ_J^− = (ρ/(6max m))(1 + |J|/(2ζn)) ranges over [ρ/(6max m), ρ/(4max m)]. So when m_jj is close to max m and |J| > 0, we
  have ρ/(6m_jj) < ρ_J^−, and the second inequality fails.
- *The fix.* The same estimate gives |t_j| ≥ (ρ/3 − κ_oc_sζρ)/m_jj ≥ (ρ/3)(1 − 3κ_oc_sζ)/max m. This is
  > ρ/(4max m) ≥ ρ_J^− as soon as κ_oc_sζ < 1/12.
- *The new condition.* **Z6′: ζ < 1/(12κ_oc_s)** replaces Z6. It also keeps |w_j| ≤ ρ/3 + κ_oc_sζρ < ρ/2.
- c_s was re-checked: t = M[J, J]^{−1}y_J gives Σ_J|t_j| ≤ (2/κ_d)·⅓ζnρ. The value used, (2/κ_d)(2 + 2κ_o)/3, is
  conservative.
- l:oneU (b) and (c) use ρ_J^− ≤ ρ/(4max m) correctly (checked above). S-lemma (b)–(d) add no numerical conditions.

## Ledger
- *Iteration 130:* effectiveness audit complete (above). No ineffective steps. Dependency map written.
- *Iteration 130 (continued):* step 1 done: E1–E4 with proofs and explicit thresholds; Theorem A.1 inputs explicit
  (its cited proof is still to check). Next: step 2, the explicit cumulant counting (`maxcumcor`, `cumdiff`).
- *Iteration 131:* step 2 done: QINV′ (K_m minus ≤ 2 edges; numeric max ratio 0.90), COV (S = 24e^{30C}), EC and ECD with
  explicit K_r(ℓ̂, S) = Bell(2r)·ℓ̂^r·(rℓ̂ − 1)!!·max(1, S)^{rℓ̂/2}. Next: step 3, Section 3 (`applydaughter`, `truncatedsum` with [mother,
  Lem. 4.1], `genbox`, `inbox`).
- *Iteration 131 (continued):* read [mother] Lemmas 4.1 and 4.9 in source: complete, explicit proofs. Step 3 (Section 3) has all
  its external inputs explicit.
- *Iteration 132:* step 3a done: Lemma AD (explicit `applydaughter`), with b ≤ 6e^{21C}, uniform combinatorial constant
  150·2^u, and explicit n_AD from four conditions. Next: `truncatedsum` (via [mother, Lem. 4.1]), `better`, `genbox`, `inbox`.
- *Iteration 132 (continued):* step 3b written: TS (explicit truncation, cumulant Lipschitz bound, untruncation via [mother,
  Lem. 4.1]), BT (explicit `better` via EC), GB (explicit `genbox`/`inbox` with |θ| ≤ 8n^{−p}). Section 3 of [IM] is explicit
  for K_m-type hosts. Next: step 4 (§4.2: the three cuts, `goodplaces`).
- *Iteration 133:* step 4 done: J0 (two-sided), CUT1–CUT3, BL and GP with explicit constants. K_m-type hosts allow direct
  edges instead of odd walks or short paths, and a PSD Schur bound for the determinant ratio. Next: step 5 (§4.3: `redistribution`,
  `fewcumulants`, `cumdifference`, `Ibound`; Appendix B: `MishaMagic` and six lemmas).
- *Iteration 134:* step 5a written:
  - the case split Λ ≥ Bn^{−ε} (dense corollary BL) vs Λ < Bn^{−ε} (then λ_jk ≤ ¼ explicitly), replacing [IM]'s "Λ = o(1)";
  - Lemma LT (λ̃ identity; |c_ℓ(λ̃)| ≤ 25λ and |Δc_ℓ| ≤ 25(ℓ + 1)λ|ζ|);
  - RD, MT, FC, CD and IB with explicit constants;
  - Lemma AD's γ-term (E_γ = 96(bt₂)²g_γ).
  Step 5b started: M_property constants; explicit conditions for l:MJdet, l:pi and l:oneU. The remaining ≈ 8 conditions follow the same
  pattern.
- *Iteration 135:* step 5b done: all ten Appendix B smallness conditions (Z0–Z6, R1–R3) explicit; the main proof adds none.
  Two constant-level corrections to [IM]'s application: ζ := 9n^{−σ−ε} (not n^{−σ−ε}), and |J| ≤ (ρ/ρ₀)²n^{1−σ−ε}. Also M ↔ 2πT should
  read 2πT^{−1}, which is harmless. Explicit `boxingOK` assembled. Next: step 6 (explicit Theorems 1.2 and 1.4 for K_m-type hosts, the
  threshold script, and substitution into FULL).
- *Iteration 136:* step 6a–6c.
  - Theorem EIM: c_p* = 17, m₀* = n_EIM explicit. The δ ≠ 0 parity argument for dropping r > r₀ is written out; the dense branch evaluates J₀ at σ.
  - Theorem EEP: c′ = 8c_Δ + 36, via a restricted-index form of Lemma EC (extra factor 2/n).
  - FULL's c₂, c₁ and K₃ are explicit (step 6c). Next: the threshold script and the constructive restatement of FULL.
- *Iteration 137:* step 6d. Closed forms for the matrix constants, τ_J, a_RD and K_CD′, and the full threshold list (T1–T14).
  Three corrections, all at the level of constants:
  - ℓ₀ → ℓ₀⁺ = ℓ₀ + 2 (zero exponent margin when (1 + p)/σ ∈ ℤ, which made "c_p* = 17" false for [IM]'s ℓ₀);
  - IB's factor W_n dropped (J₀ is exactly proportional to E e^{R(TX̂)});
  - GP's constant is 9.
- *Iteration 138:* step 6e.
  - Correction 4: CUT2's cut-off becomes ½n^{1−ε/2}; [IM]'s Λ^{−1}log²n gave a threshold doubly exponential in C.
  - experiments/im_thresholds.py evaluates every threshold: ln m₁ ≤ 2.32·10⁹ for FULL's parameters; c_p = 17; K₃ = e^{4.02·10⁵}.
  - test_im_thresholds_all_finite added.
- *Iteration 139:* second check pass, part 1. Correction 5: Lemma CD′'s linear coefficient; K_CD″ replaces K_CD′, and the O(m) form is unchanged. The script's shifted-box coefficient bounds are fixed.
- *Iteration 139 (continued):* FULL's own cutoffs (V.1 (7), IV.6, JOINT-λ, FB-SUCC′(b)) evaluated by `full_cutoffs`. The largest is ln m ≥ 3.22·10⁶ (JOINT-λ's D₀, linear in K₃). Overall ln m₁ ≤ 2.3173·10⁹, still set by the shifted-box GB-T5.
- *Iteration 139 (continued):* Corrections 6 (τ_J must bound n·|off-diagonal entries| of T_J^{−1}: 663e^{66C}) and 7 (a_RD re-derived as 1500e^{3C}uτ_J²). Only the shifted-box thresholds move.
- *Iteration 140:* Correction 8 (Appendix B's wrap τ_B: with a wrap, w's J-coordinates match x′'s only up to O(ζρ); closed by ρ₀^{GP} := ρ₀/2, condition (WR) and a factor 1.03). Constant-level.
- *Iteration 141:* second check pass, part 3.
  - Lemma MT matches [IM]'s l:Mtrans, reading min(κ_d, 1) for κ_d; here κ_d = πe^{−3C} < 1.
  - The large-|J| case of l:Mtrans is used only in RD, where Correction 6's block inverse makes it explicit.
  - Lemma FC holds: λ ≤ ½ in the sparse branch by n_SP, so |c_ℓ(λ̃)| ≤ 25λ_jk ≤ 50e^{3C}Λ; the box has t₁ = ⅓ and t₂ = 4/3.
  - FULL's exactness chain (E1)–(E4) re-traced with the explicit constants (full_proof.md V.5′). FB-SUCC′(a)'s conditions
    are added to the script (ln m ≥ 505).
  - Remaining: a line-by-line re-check of the six Appendix B lemmas (Z0–Z6, R1–R3).- *Iteration 141 (continued):* l:oneU re-checked line by line. Z1 and c_a confirmed; Correction 9 (Z2 needs c_a + 2K′).
- *Iteration 141 (continued):* l:inter's proof (P1, P2) re-checked line by line.
  - |t_j| ≤ 2K′ρ on J − K, from x − ξ − y ∈ U(2ρ).
  - ‖u‖₁ ≤ 2K′ρK|J − K|, using column sums ≤ K.
  - The principal-submatrix solve ‖s‖₁ ≤ (2/κ_d)‖u‖₁ is Lemma MT applied to Mᵀ (M_property is symmetric in rows and
    columns).
  - Hence c_w = 2K′κ_o(1 + 2K/κ_d), and Z3 (ζ ≤ 1/(2c_w)) is confirmed.
  - Remaining for the second pass: l:inter P3 (Z4, R3), l:manyU (R2, Z5) and S-lemma (b)–(d).
- *Iteration 141 (continued):* l:inter P3 re-checked.
  - The exact requirement is κ′_o(c_w + 2)ζ < 1/(12K_d), from |(M^{−1}w)_j| ≤ κ′_o‖w‖₁/n with ‖w‖₁ ≤ (c_w + 2)ρ|J − K|.
    Z4 is now stated as ζ < 1/(12K_d·max(K′c_w, κ′_o(c_w + 2))). The old form implied it at these constant sizes.
  - R3 confirmed: ‖z‖_∞ ≥ (½ − 4K′ρ)/K′ > 4ρ/3.
  - The step |x_j| < 4ρ/3 for j ∉ J ∩ K is implied by Z1.
  - Remaining for the second pass: l:manyU (R2, Z5) and S-lemma (b)–(d).
- *Iteration 142:* second check pass completed.
  - l:manyU re-checked: R2 (U_n(10ρ/3) ⊆ B) and Z5 confirmed.
  - S-lemma (a)–(d) re-checked. Correction 10: [IM]'s "ρ/(6m_jj) > ρ_J^−" is false when m_jj ≈ max m; it is closed by
    Z6′ = 1/(12κ_oc_s).
  - Total from the second pass: Corrections 5–10, all constant-level.
