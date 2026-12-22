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

## Ledger
- *Iteration 130:* effectiveness audit complete (above). No ineffective steps. Dependency map written. Next: step 1.
