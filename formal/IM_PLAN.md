# M4: formalizing [IM] Theorems 1.2 and 1.4

[IM] = M. Isaev and B. D. McKay, *Asymptotic enumeration of graph factors by cumulant expansion*,
[arXiv:2508.18731](https://arxiv.org/abs/2508.18731) (v1, 3918 lines of TeX).

**Goal.** Prove the two leaves of `Analysis/IM.lean`: `count_formula` (Thm 1.2) and `edge_probability` (Thm 1.4). Part IV
and the node lemmas (TILT, RD, SWAP (ii)) now depend on `edge_probability` alone; II.1 (`im1_tame`) and the `Split`
leaves need `count_formula`.

**Scope (what we can specialise).**
- Hosts are near-complete: `K_m` minus at most 2 edges (`IMHyp e` with `e ≤ 2`).
  - Appendix A's path lemmas (`oddpaths`, `shortpaths`, `l:edges_sub`) become direct constructions.
  - Assumption (d) of [IM] (Cheeger constant and algebraic bipartiteness) holds for `m` large.
- The matrix bounds of Theorem A.1 (`matrixthm1`) come from QINV and the signless Laplacian of `K_m`.
- `β` is `C`-tame, `‖δ‖_∞ ≤ a`, `‖δ‖₁ ≤ b`, density `≤ 3/5`, and `Λ ≥ B m^{σ−1}`.

## External results that must also be formalized

| Source | Result used | Where |
|---|---|---|
| [daughter] M. Isaev, [arXiv:2508.16952](https://arxiv.org/abs/2508.16952) | `daughterthm`: `E e^{g(X)} = (1+K) exp(Σ_{r≤s} κ_r/r!)`, `|K| ≤ e^{n(100α)^{s+1}} − 1` (restated, see `DAUGHTER_PLAN.md`) for independent `X` under the `Δ̂_t` condition | box integrals (§3) |
| [eulerian] Isaev–McKay–Zhang, JCTB 172 (2025) | `Deltabound`: `Δ̂_t(g)` from derivative bounds under a linear change of variables | §3 |
| [mother] Isaev–McKay, RSA 52 (2018), Lemma 4.1 | moments of a truncated Gaussian | `truncatedsum` |

## Layers (Lean files under `Analysis/IMProof/`)

| Layer | File | [IM] results | Notes |
|---|---|---|---|
| L1 | `Fourier.lean` | Cauchy/Fourier representation `N = (2π)^{−m} M ∫ F_β`; invariance under `θ ↦ θ + π·1` | exact; no estimates |
| L2 | `Elementary.lean` | `lambdarange`, `ckbound`, `boring` | `ckbound` needs Cauchy estimates for `log(1 + λ(e^{iz} − 1))` |
| L3 | `Gauss.lean` | Gaussian integral `∫ e^{−xᵀAx/2}`, Isserlis (`wick` = Gaussian moments) | ties `formulaF` to probability |
| L4 | `Cumulants.lean` | `cums`, `exactcum`, `maxcumcor`, `cumdiff` | combinatorics of pairings |
| L5 | `Daughter.lean` | `daughterthm`, `Deltabound` | external papers |
| L6 | `Box.lean` | `quadform`, `applydaughter`, `truncatedsum`, `better`, `genbox`, `inbox` | §3 and §4.1 |
| L7 | `Outside1.lean` | `firstcut`, `secondcut`, `thirdcut`, `goodplaces` | §4.2 |
| L8 | `Outside2.lean` | `redistribution`, `fewcumulants`, `cumdifference`, `Ibound` | §4.3 |
| L9 | `Tiling.lean` | Appendix B: `MishaMagic` and its six lemmas | geometric |
| L10 | `Main.lean` | `F*lemma`, `boxingOK`, `mainthm`; §6 `edgeprob` | assembly |

The corrections recorded in `notes/im_explicit.md` (Corrections 1–10) apply. In particular Corrections 8–10 close gaps
in [IM]'s Appendix B and must be followed, not the paper's text.

## Order
1. L1 (exact identity), L2, L3: foundations, with no dependence on the external papers.
2. State L4–L10 as a typechecked tree of sorry'd lemmas, specialised to near-complete hosts. Check the
   statements against the paper before proving anything.
3. Prove bottom-up: L4, L5 (fetch and read [daughter] first), L6, L7, L9, L8, L10.

## Status
- L1: the representation `∫_{[−π,π]^m} M F_β = (2π)^m N(G, y)` is proved (`integral_bigM_Fbeta`).
- L2: proved (`Analysis/IMProof/Elementary.lean`): `boring` (a) with constant `2/π²` and (b); `ckbound` as
  `|c_ℓ(λ)| ≤ 25 λ(1 − λ)` for all `ℓ ≥ 2` (Cauchy estimate on the unit circle; for `λ > 1/2` via
  `f_λ(z) − iz = f_{1−λ}(−z)`); `lambdarange` (all three parts) from the edge average `λ + Σδ/(2|E|)`.
- L3: proved (`Analysis/IMProof/Gauss.lean`), for positive definite symmetric `Q` on `Fin n → ℝ`:
  `integral_gw` (`∫ e^{−xᵀQx/2} = (2π)^{n/2} det(Q)^{−1/2}`, via the spectral theorem and
  `Real.map_matrix_volume_pi_eq_smul_volume_pi`), `stein` (integration by parts along any direction `v`),
  `isserlis` (`∫ ∏_{a∈l} x_a e^{−xᵀQx/2} = wick Q⁻¹ l · ∫ e^{−xᵀQx/2}`) and
  `gaussExp_mul_integral` (`gaussExp Q⁻¹ P · ∫ e^{−xᵀQx/2} = ∫ P(x) e^{−xᵀQx/2}`), which links `formulaF` to
  analysis. Standard axioms only.
- L10 spine (`Analysis/IMProof/Main.lean`): `count_formula` and `edge_probability` are proved from four leaves.
  - `IMCore` is `IMHyp` without the density cap `λ ≤ 3/5`, which is SAR-FULL's restriction and not [IM]'s
    (Assumptions 1.1 have none). §6 needs Theorem 1.2 on `G − uw`, where the density can exceed 3/5 slightly.
  - Proved: `count_formula_main` (L1 + L3 + `integral_F_asymp`), `count_split`
    (`N(G, y) = N(G − uw, y) + N(G − uw, y − e_u − e_w)`), `formulaF_remSeq` (exact ratio of formulas,
    `M(y − e)/M(y) = e^{β_u+β_w}`), `ratio_bound` (`|P − λ| ≤ 2λ‖ξ‖`), `edge_probability_main`.
  - Leaves: `Qw_posDef` (L6), `integral_F_asymp` (L4–L9: `boxingOK` + `inbox`), `core_remove` (§6, from
    `lambdarange`), `cum_diff` (§6, from L4's `cumdiff`).
  - Edge-removal counting moved to `Analysis/EdgeCount.lean`, and `IMHyp`/`ell0`/`Host.remove` to
    `Analysis/IMDefs.lean`, so that `IM.lean` can import the proofs without a cycle.
- Second level (`IMProof/Core.lean`, `IMProof/Box.lean`): `integral_F_asymp` is proved from
  `exists_goodT` ([IM] Lemma `quadform` (c)), `inbox` and `boxing` ([IM] Theorem `boxingOK`).
  - Interface: `GoodT Q (Λm) K T` is `quadform` (c) (`TᵀÃT = I`, `‖T‖_∞, ‖T⁻¹‖_∞ ≤ K`, `T`, `T⁻¹` within `K/m` of
    `D^{∓1/2}`), `rho = Λ^{−1/2} m^{−1/2+ε}`, `B0 T ρ = T U_m(ρ)`. `inbox` and `boxing` hold for every good `T` and
    every `ε ∈ (0, ε₀]`.
  - `Qw_posDef` proved for `m ≥ 7`: `xᵀQ_wx ≥ w_min(m − 6)|x|²`, from `Σ_{j≠k}(x_j + x_k)² = 2(m − 2)|x|² + 2(Σx)²`
    (`MVAux.sum_sq_pairs`) minus at most 4 missing ordered pairs, each `≤ 2|x|²`.
  - `core_remove` proved (`IMProof/Remove.lean`): `lambdarange` under `IMCore 2` for large `m` (edge average within
    `2b/m²` of `λ`), hence `2 ≤ y_v` and `y_v + 2 ≤ g_v`; `δ' = δ − λ_uw(e_u + e_w)`, `δ'' = δ + (1 − λ_uw)(e_u + e_w)`;
    the densities move by `≤ 2/(N − 2) ≤ 8/m² ≤ Λ/2`, and `x(1 − x)` is 1-Lipschitz on `[0, 1]`.
  - Current leaves (4): `exists_goodT`, `inbox` (Box.lean); `boxing`, `cum_diff` (Main.lean).
- Third level for `inbox` (`IMProof/Inbox.lean`): `inbox` is proved from the six steps of [IM] Theorem `genbox`'s
  proof, each stated with the combinator `BoxEv` (every `K`, small `ε`, large `m`, `IMCore 2`, good `T`; error
  `c m^{−p}`): `box_change`, `gauss_box`, `applydaughter`, `truncatedsum`, `cum_trunc` (`ℓ₁ → ℓ₀`), `cum_drop`
  (`r₀ < r ≤ r₁`). New definitions: `Rfull` (`R(θ)` with the series summed, via `f3 = f_λ − iλz + λ(1−λ)z²/2`),
  `cube`, `Ehat` (truncated Gaussian expectation), `cumHat`, `r1 = ⌊4(p+1)/σ⌋`, `ell1 = ⌊11(p+1)/σ²⌋`.
  - Checked the daughter theorem against its source: [Isaev, arXiv:2508.16952, Theorem 1.2] ("A tail bound for
    cumulant series for complex functions of independent random variables"). It matches [IM]'s quote, except that
    the alternating sum is over `f(x ▷_W y)` ([IM] prints `x ▷_V y`, a typo) and the paper allows `0 ≤ α ≤ 1/100`.
    Its cumulants are defined by the same moment–cumulant recursion as `cumulant`.
- L4 statements (`IMProof/Cumulants.lean`): `kappaPoly` (cumulants of `P(Y)` from the Wick moments), `CovBounds`
  ([IM] (covarbounds) for `Y_jk = τ^{1/2}(Y_j + Y_k)`), `pairPoly` ([IM]'s `Y = Σ c¹ Y_jj + Σ c² Y_jk² + Σ c^{(ℓ)} Y_jk^ℓ`),
  `CoefBounds`, `ProdBound`; leaves `maxcumcor` and `cumdiff_coef` ([IM] Theorem `cumdiff` with a common covariance).
- Bridge (`IMProof/CumBounds.lean`): `polyR_eq_pairPoly` (with `coefR`: `c¹_jj = iδ_j/(2τ^{1/2})`,
  `c^{(ℓ)}_jk = c_ℓ(λ_jk) τ^{−ℓ/2}`), `param_bounds` (`τ = Λm ≥ max(1, Bm^σ)`, `|c_ℓ(λ_jk)| ≤ 25e^{6C}Λ`),
  `coefR_bounds`, and **[IM] Lemma `better`** (`κ_r(R_ℓ(Y)) = O(m^{1−⌈r/2⌉σ})`), proved from `maxcumcor` with the parity
  count `r − (#odd ℓ_i)/2 ≥ ⌈r/2⌉`. Leaf: `covbounds_Qw` ([IM] Lemma `quadform` (d), Corollary COV from QINV′).
- `cum_drop` (step 6 of `inbox`) is proved from `better` (`⌈r/2⌉σ ≥ ⌈(1+p)/σ⌉σ ≥ 1 + p` for `r > r₀`, and `r₀ ≤ r₁`).
- `cum_trunc` (step 5 of `inbox`, `ℓ₁ → ℓ₀`) is proved from `cumdiff_coef` with `μ_ℓ = [ℓ > ℓ₀]` and the bounds
  `m C_ℓ = O(m^{−σ(ℓ−2)/2})`; the exponent is `≤ 1 − σℓ₀/2 ≤ −p` (for `r = 1` parity forces `ℓ ≥ ℓ₀ + 2`).
  Generic tool: `prodBound_gen`.
- `cum_diff` is proved (`IMProof/CumDiff.lean`): `R_{ℓ₀}(y − e_u − e_w) = R_{ℓ₀}(y) + i(θ_u + θ_w)` (`polyR_remSeq`);
  `κ₁` changes by `E[i(Y_u + Y_w)] = 0` exactly (`gaussExp` is linear and vanishes on degree-1 monomials); for
  `r ≥ 2`, `cumdiff_coef` with `μ₁ = 2/((a + 1)m)` and `m C_ℓ ≤ D τ^{−1/2}` gives `O(τ^{−r/2}) ≤ O(1/(Λm))`.
- **Leaves now (9), exactly those `IM.count_formula` and `IM.edge_probability` depend on** (checked by walking the
  dependency graph): `exists_goodT` (Theorem A.1 / `quadform` (c)), `covbounds_Qw` (`quadform` (d)), `maxcumcor`,
  `cumdiff_coef` (L4), `box_change`, `gauss_box`, `applydaughter` (daughter theorem + `Deltabound`), `truncatedsum`
  ([mother, Lemma 4.1]), `boxing` (`boxingOK`, §4 and Appendix B).
- `applydaughter` is proved (`IMProof/ApplyDaughter.lean`) from the L5 leaves (`IMProof/Daughter.lean`):
  - `daughterthm` = [Isaev, arXiv:2508.16952, Theorem 1.2], for product probability measures on `ℝ^n`, with the
    deterministic `Δ_V` bounds (`DeltaBounds`, `DhatBounds`, `AlphaNeed`; cumulants `cumMeasure`);
  - `deltabound` = [IM] Lemma `Deltabound` for `g = f ∘ T` on a box (row sums `≤ b_∞`, column sums `≤ b₁`, partial
    derivatives `pderiv` via `iteratedFDeriv`);
  and three L6 inputs: `truncGauss_facts` (the truncated Gaussian `X̂` is a product measure; `Ehat` is its integral),
  `rfull_derivs` ([IM] (diff1), (diff2) with `ckbound`: smoothness of `R` on `|θ_j| < 1/4` and the derivative sums
  `≤ MR t X`), `alpha_check` (the arithmetic of Lemma AD: (alphaneed) with `α = m^{−σ/2+4ε}`, `s = r₁`, and
  `(1 + K)^m = 1 + O(m^{−p})`). `GoodT` now also records the column sums (`‖T‖₁ ≤ K`), as [IM] uses
  `b = max(‖T‖₁, ‖T‖_∞)`. Measurability of `R ∘ T` is by `fun_prop`; boundedness on the cube by compactness.
- **Leaves now (13)**, exactly those `IM.count_formula` and `IM.edge_probability` depend on: `exists_goodT`,
  `covbounds_Qw`, `maxcumcor`, `cumdiff_coef`, `daughterthm`, `deltabound`, `truncGauss_facts`, `rfull_derivs`,
  `alpha_check`, `box_change`, `gauss_box`, `truncatedsum`, `boxing`.
- `truncatedsum` is proved (`IMProof/TruncSum.lean`) by two cumulant comparisons through the moments, both by the L4
  leaf `cumulant_lip` (cumulants are Lipschitz in the moments: `|κ_r − κ'_r| ≤ c_r δ M^r` if `|μ_s|, |μ'_s| ≤ M^s`,
  `|μ_s − μ'_s| ≤ δ M^s`):
  1. series truncation under `X̂`: `rfull_poly_bounds` (`|R| ≤ R_max`, `|R − R_{ℓ₁}| ≤ Δ` on `|θ_j| ≤ Kρ`) gives moment
     differences `≤ s M^{s−1} Δ`, so the cumulants move by `O(Δ M^{r₁−1})`; `trunc_arith` checks `Δ M^{r₁−1} ≤ m^{−p}`
     and `M ≤ m` ([IM]'s exponent count with `ℓ₁ = ⌊11(p+1)/σ²⌋`);
  2. untruncation `X̂ → X`: `untrunc_moments` ([mother, Lemma 4.1]; uniform `O(m^{−q})` for every `q`, used with
     `q = p + r₁`) and `gaussExp_eq_Efull` (`E P(TX) = gaussExp Q_w⁻¹ P`, L3 with `θ = Tφ`).
  Proved helpers: `‖Ehat h‖ ≤ R` from `‖h‖ ≤ R` on the cube, linearity of `Ehat`, `‖aˢ − bˢ‖ ≤ s R^{s−1}‖a − b‖`.
- **Leaves now (17)**, exactly those `IM.count_formula` and `IM.edge_probability` depend on: `exists_goodT`,
  `covbounds_Qw`; `maxcumcor`, `cumdiff_coef`, `cumulant_lip` (L4); `daughterthm`, `deltabound` (L5);
  `truncGauss_facts`, `rfull_derivs`, `alpha_check`; `rfull_poly_bounds`, `gaussExp_eq_Efull`, `untrunc_moments`,
  `trunc_arith`; `box_change`, `gauss_box`; `boxing`.
- `boxing` is proved (`IMProof/Boxing.lean`) by splitting `[−π, π]^m` by `c(θ) = #{j : |θ_j| < π/2}` into
  `N₀ = {2c > m}`, `N_π = {2c < m}`, `N_tie = {2c = m}` (measurable: `c` is a sum of indicators):
  `∫_box F = 2 ∫_{N₀} F + ∫_{N_tie} F` by `integral_Npi`; `N_tie ⊆ 𝓑′(1) ∪ 𝓑″(1)` by counting (`tie_sub`: of the
  `m/2` coordinates with `|θ_j| < π/2` all but `cntMid` lie in `[−ρ, ρ]`, of the other `m/2` all but `cntMid` lie in
  `π ± [0, ρ]`); then `2J₀ + D = (2 + D/J₀) J₀` (`absorb`; the case `J₀ = 0` forces `D = 0`). New leaves:
  - `integral_Npi`: `∫_{N_π} F = ∫_{N₀} F` (exact; `θ ↦ θ + π·1` wrapped into the box, `Σ y_j` even);
  - `firstcut`, `secondcut`: [IM] Lemmas `firstcut`, `secondcut`, `∫_{𝓑′(η)} |F|, ∫_{𝓑″(η)} |F| ≤ O(m^{−p}) |J₀|`;
  - `near0`: `|∫_{N₀} F − J₀| ≤ O(m^{−p}) |J₀|` (Theorem `MishaMagic`, Corollary `Ibound`, Lemmas `goodplaces`,
    `thirdcut`, `F*lemma`);
  - `tie_arith`: `ρ ≤ π/2` and `Λ^{−1} log² m ≤ m/2 − ½ m^{1−ε/2}` for large `m`.
  Note: [IM]'s table in the proof of `boxingOK` pairs `MishaMagic`'s `M` with `2πT`; since `B = T⁻¹[−π, π]^n`, the
  lattice basis is `2πT⁻¹` (a typo; both satisfy (M_property)).
- **Leaves now (21)**, exactly those `IM.count_formula` and `IM.edge_probability` depend on: `exists_goodT`,
  `covbounds_Qw`; `maxcumcor`, `cumdiff_coef`, `cumulant_lip` (L4); `daughterthm`, `deltabound` (L5);
  `truncGauss_facts`, `rfull_derivs`, `alpha_check`; `rfull_poly_bounds`, `gaussExp_eq_Efull`, `untrunc_moments`,
  `trunc_arith`; `box_change`, `gauss_box`; `integral_Npi`, `firstcut`, `secondcut`, `near0`, `tie_arith`.
- `near0` is proved (`IMProof/Near0.lean`, `near0_proof`) from [IM] Appendix B and §4.2–4.4. In `φ = T⁻¹θ`
  coordinates `H(φ) = F*(Tφ)` is periodic for the lattice `M ℤ^m`, `M = 2πT⁻¹`, whose cell is `B = T⁻¹(−π, π]^m`
  (`cellB_Mlat`). Proved glue: the change of variables `∫_{T⁻¹S} g(Tφ) = |det T|^{−1} ∫_S g`
  (`setIntegral_comp_mulVec`, from `Real.map_matrix_volume_pi_eq_smul_volume_pi`); `∫_{N₀} F − J₀ = |det T| ∫_{B − U(ρ)} H`
  (`near0_eq`; `(−π, π]^m =ᵐ [−π, π]^m`, and `cos θ_j > 0 ↔ |θ_j| < π/2` on the box); periodicity, measurability and
  `|F*| ≤ |F| ≤ 1`; `(S_property)` with `ζ = 9 m^{−σ−ε}` (`s_property`, exact: `ρ² = Λ^{−1} m^{−1+2ε}`); the bound
  `|det T| ∫_{B_abs} |H| ≤ ∫_{box − 𝓑_θ − 𝓑_θ^π} |F|` (`babs_bound`); and (i) `⇒ |w_j| > ρ/(9κ²)`. New leaves:
  - `mishaMagic` (`IMProof/Misha.lean`): [IM] Theorem `MishaMagic` in the appendix's own notation (`MProp κ M` for
    (M_property), `cellB`, `wrapB` = `τ_B`, `UJ`, tiles `Tile` with slice integrals `sliceInt` over the coordinates
    outside `J`); the sum is `Σ_j (2κn)^j L(j)` (`‖M‖_∞ ≤ 2κ`);
  - `mprop_goodT`: `2πT⁻¹` satisfies (M_property);
  - `goodplaces_b`, `goodplaces_c`: [IM] Lemma `goodplaces` (b), (c) (`𝓑_θ(η)`, `𝓑_θ^π(η)`, `𝓑_φ` as `Btheta`,
    `BthetaPi`, `Bphi`; `𝓑_φ` with threshold `ρ/(18κ²)`, half of what (i) gives, per Correction 8);
  - `fstar_pi` (`F* = 0` on `𝓑_θ^π(η)`), `fstar_tile` (`F* = F` on tiles);
  - `tile_sum`: (ii) `⇒ Σ_{j∈J} w_j² ≤ 2 m^{−σ+ε} Λ^{−1}` (Correction 8, the lattice wrap);
  - `ibound`: [IM] Corollary `Ibound`. It needs the base point in `B + U(ρ/3)` (as tiles are): [IM]'s proof uses
    `|z_j| ≤ π + O(ρ)`, and without it `w = (2π/t₁₁) e₁` is a counterexample;
  - `rho_small`, `tiles_sum_small` (arithmetic).
  Note: [IM] §4.4 defines `F*` by `#{j : |θ_j|_{2π} ≤ π/2} ≤ n/2`; for `MishaMagic` to apply `F*` must vanish near
  `π·1`, so the inequality must be reversed (`> n/2`). Our `Fstar` uses `> m/2` (via `cos θ_j > 0`), matching `N₀`.
- **Leaves now (30)**, exactly those `IM.count_formula` and `IM.edge_probability` depend on: `exists_goodT`,
  `covbounds_Qw`; `maxcumcor`, `cumdiff_coef`, `cumulant_lip` (L4); `daughterthm`, `deltabound` (L5);
  `truncGauss_facts`, `rfull_derivs`, `alpha_check`; `rfull_poly_bounds`, `gaussExp_eq_Efull`, `untrunc_moments`,
  `trunc_arith`; `box_change`, `gauss_box`; `integral_Npi`, `firstcut`, `secondcut`, `tie_arith`; `mishaMagic`,
  `mprop_goodT`, `goodplaces_b`, `goodplaces_c`, `fstar_pi`, `fstar_tile`, `tile_sum`, `ibound`, `rho_small`,
  `tiles_sum_small`.
- **Elementary leaves proved** (this round), with the shared helpers in `IMProof/Asymp.lean` (bounds on `ρ` under
  `IMCore`, `m^a → 0`, `m^k e^{−cm^ε} → 0`, `log m ≤ m^δ/δ`, `ρ² = Λ^{−1}m^{−1+2ε}`, the change of variables
  `θ = Tφ`):
  - arithmetic: `rho_small`, `tiles_sum_small`, `tie_arith`, `trunc_arith` (exponent count `trunc_exponent`),
    `alpha_check` ((alphaneed) via `C(t−1,u−1) e^{3αt/2} 2^u ≤ 12^t` and `Fser` bounds; `‖(1+κ)^m − 1‖ ≤ (1+‖κ‖)^m − 1`);
  - counting and matrix entries: `fstar_pi`, `fstar_tile`, `goodplaces_c`, `mprop_goodT` (via `Qw_diag_bounds`:
    `diag(Q_w)/(Λm) ∈ [e^{−6C}/2, e^{6C}]`);
  - `cumulant_lip` (induction on the moment–cumulant recursion, `C(r,i) ≤ 2^r`);
  - `integral_Npi` (`x ↦ x ± π` on the two halves of `(−π, π]` preserves Lebesgue measure; `Measure.pi_map_pi`);
  - `gaussExp_eq_Efull` (L3 and `θ = Tφ`), `truncGauss_facts` (product of densities via `Measure.pi_eq` on boxes),
    `box_change` (`F_β = exp(−θᵀQ_wθ/2 + R)` when `|θ_j + θ_k| ≤ 1`: each factor is `exp f_λ`), `gauss_box`
    (Chernoff for the 1-D tail and a union bound).
- **Leaves now (15)**, exactly those `IM.count_formula` and `IM.edge_probability` depend on: `exists_goodT`,
  `covbounds_Qw` (Lemma `quadform`); `maxcumcor`, `cumdiff_coef` (L4); `daughterthm`, `deltabound` (L5);
  `rfull_derivs`, `rfull_poly_bounds` (derivative and series bounds for `R`); `untrunc_moments`; `firstcut`,
  `secondcut`, `goodplaces_b`; `mishaMagic`; `tile_sum` (Correction 8); `ibound`.
- **Analytic leaves proved** (this round): `rfull_poly_bounds` (Taylor series of `f₃` with `|c_k| ≤ 25e^{6C}Λ`, in
  `IMProof/Taylor.lean`) and `untrunc_moments`. The latter goes through `IMProof/GaussTail.lean` (weighted Gaussian
  integrals `∫ e^{−τ|x|²/2} e^{c x_j} 1_{|x_k|>ρ} ≤ 2e^{−τρ²/2+|c|ρ+c²/(2τ)} G₁^m` as products of 1-D integrals) and the
  generic `ehat_sub_efull_le`: if `|h(φ)| ≤ W Σ_j (e^{φ_j} + e^{−φ_j})` then `|E h(X̂) − E h(X)| ≤ 60 W m² e^{−τρ²/2}`
  (for `τ ≥ 1`, `ρ ≤ 1`, `4m e^{−τρ²/2} ≤ 1`). For `h = R_{ℓ₁}(Tφ)^s`: `|R_ℓ(Tφ)| ≤ m² A (1 + ‖φ‖_∞)^ℓ` and
  `(1+x)^N ≤ N! e^{1+x}`, so `W = m^{2r₁} A^{r₁} N! e`; `τρ² = m^{2ε}` makes the bound `O(m^{−q})` for every `q`.
- **Leaves now (13)**: `exists_goodT`, `covbounds_Qw`; `maxcumcor`, `cumdiff_coef` (L4); `daughterthm`, `deltabound`
  (L5); `rfull_derivs`; `firstcut`, `secondcut`, `goodplaces_b`; `mishaMagic`; `tile_sum`; `ibound`.
- `rfull_derivs` is proved (`IMProof/F3Deriv.lean` and `ApplyDaughter.lean`). One edge: `s ↦ f₃(λ, s)` has the real
  power series `Σ_{ℓ≥3} c_ℓ s^ℓ` on `|s| < 1` (`f3Series`, `mkPiRing` coefficients); re-expanding at `x`
  (`HasFPowerSeriesOnBall.changeOrigin`, `nnNorm_changeOrigin_le`) and `factorial_smul` give
  `|∂^n f₃(λ, x)| ≤ n! Σ_l C(n+l, l)|c_{n+l}||x|^l ≤ c_L Fser n w` (`fser_hasSum`: the sum is `Fser n w / n!`, from
  `Σ_l C(n+l, l) w^l = (1−w)^{−n−1}`). All of `R`: `R = iD + Σ_q H_q ∘ E_q` with linear forms `D`, `E_q = θ_j + θ_k`,
  so `∂^{t+1}R(θ)[e_{u_0}, …, e_{u_t}] = [t = 0] i δ_{u_0} + Σ_q Π_i E_q(e_{u_i}) H_q^{(t+1)}(E_q θ)`
  (`iteratedFDeriv_comp_form_apply`); summing over `u` with `u_0 = u₁` gives `2^t deg(u₁) ≤ 2^t m` per edge
  (`sum_filter_head`, `edges_deg_le`).
- **Leaves now (12)**: `exists_goodT`, `covbounds_Qw`; `maxcumcor`, `cumdiff_coef` (L4); `daughterthm`, `deltabound`
  (L5); `firstcut`, `secondcut`, `goodplaces_b`; `mishaMagic`; `tile_sum`; `ibound`.
- `deltabound` is proved (`IMProof/DeltaBound.lean`). `Δ_{insert w V'}(g)(x, y) = Δ_{V'}(g)(x, y) − Δ_{V'}(g)(x[w := y_w], y)`
  (`altSum_insert`), and `s ↦ Δ_{V'}(g)(x[w := s], y)` has derivative `Δ_{V'}(∂_w g)(x[w := s], y)`, so the mean value
  theorem and induction give `|Δ_V(g)| ≤ z^t sup_box |∂_{v_1} ⋯ ∂_{v_t} g|` for every ordering `v` of `V`
  (`altSum_le_of_deriv`; `∂^{k+1}g(snoc m w) = ∂^k(∂_w g)(m)`). With the chain rule through `T`, `D_V` is `z^t/t!` times
  the sum over the (at least `t!`) orderings of `Σ_u Π_i |T_{u_i v_i}| dB(u)`; summing over `V ∋ j` regroups by the
  position `p` with `v_p = j`, and each position costs `‖T‖_∞^{t−1}‖T‖₁ M_t`. The statement now asks `dB` to be
  symmetric (`dB(u ∘ π) = dB(u)`, true for `rfull_derivs`' bound), which moves the sum over `u_p = u₁` to `u_0 = u₁`.
- **Leaves now (11)**: `exists_goodT`, `covbounds_Qw`; `maxcumcor`, `cumdiff_coef` (L4); `daughterthm` (L5);
  `firstcut`, `secondcut`, `goodplaces_b`; `mishaMagic`; `tile_sum`; `ibound`.
- `covbounds_Qw` is proved (`IMProof/InvBounds.lean`, `IMProof/QwBounds.lean`), without QINV′. For symmetric `A` with
  `xᵀAx ≥ μ|x|²`, `A_jj > 0` and `|A_jk| ≤ ω` (`InvAux.inv_bounds`): `Ay = b` gives `μ²|y|² ≤ |b|²`; column `k` of
  `A⁻¹` minus `e_k/A_kk` solves `Ay = e_k − Ae_k/A_kk` with `|b|² ≤ mω²/A_kk²`, so by Cauchy–Schwarz
  `Σ_l |A⁻¹_lk| ≤ (1 + mω/μ)/A_kk`; row `j` of `AA⁻¹ = I` then gives `|A⁻¹_jk| ≤ (ω/A_jj)Σ_l |A⁻¹_lk|` for `j ≠ k`.
  For `Q_w`: `μ = e^{−6C}Λ(m − 6)` (`Qw_quad_ge`, the quantitative form of `Qw_posDef`), `ω = e^{6C}Λ`,
  `A_jj ≥ e^{−6C}Λm/2`, so `Λm|S_{··}| ≤ c₀ = 2e^{6C}(1 + 2e^{12C})` and off-diagonal `Λm|S_jk| ≤ 2e^{12C}c₀/m`;
  `A = 8e^{12C}c₀`.
- **Leaves now (10)**: `exists_goodT`; `maxcumcor`, `cumdiff_coef` (L4); `daughterthm` (L5); `firstcut`,
  `secondcut`, `goodplaces_b`; `mishaMagic`; `tile_sum`; `ibound`.
- `exists_goodT` is proved (`IMProof/SqrtBounds.lean`, `IMProof/GoodT.lean`), re-deriving [IM] Theorem A.1's case
  `n_⊥ = 0`: `T = A^{−1/2}` for `A = Q_w/(Λm)`, built from the spectral theorem as `U diag(λ_i^{−1/2}) Uᵀ`
  (`fm`), so `T` is symmetric with `TᵀAT = 1`. Since `∫_0^∞ (t² + λ)⁻¹ dt = (π/2)λ^{−1/2}` (from
  `integral_Ioi_inv_one_add_sq`), `T_jk = (2/π)∫_0^∞ ((t² + A)⁻¹)_jk dt`, and `InvAux.inv_bounds` for `t² + A`
  (`μ + t²`, diagonal `≥ d + t²`, off-diagonal `≤ ω'/m`) gives `|((t² + A)⁻¹)_jk − δ_jk/(t² + A_jj)| ≤
  (ω'γ/(md))(t² + d)⁻¹`; integrating, `|T_jk − δ_jk A_jj^{−1/2}| ≤ ω'(1 + ω'/μ) d^{−3/2}/m`. Then `T⁻¹ = AT`, row sums
  `≤ d^{−1/2} + ε`, and `|(AT)_jk − δ_jk A_jj^{1/2}| ≤ (e^{6C}ε + e^{6C}K₁)/m`.
- **Leaves now (9)**: `maxcumcor`, `cumdiff_coef` (L4); `daughterthm` (L5); `firstcut`, `secondcut`,
  `goodplaces_b`; `mishaMagic`; `tile_sum`; `ibound`.
- `firstcut`, `secondcut` are proved (`IMProof/Cuts.lean`, `Boxing.lean`; notes/im_explicit.md, CUT1 and CUT2).
  `J0_lower`: `|J₀| ≥ (2π/R)^{m/2} e^{−K₁m}`, `R = 2e^{6C}Λm`, from `inbox` (`J₀ = ∫gw · e^{Σκ_r/r!} · e^θ`), `better`
  (`|κ_r| ≤ Km`) and `∫ gw ≥ (2π/R)^{m/2}` (`xᵀQx ≤ R|x|²` by row sums; no determinant). Pointwise: on `𝓑′` the
  middle coordinates of the more frequent sign (`exists_pairs_mid`) have pairwise sums `≥ 2ηρ` from `2πℤ`, so
  `|F_β| ≤ e^{−c_η m^{1+ε}}` (`norm_Fbeta_le_of_pairs`, all but two pairs are edges); on `𝓑″` the cross pairs of
  `{|θ_j| ≤ ηρ}` and `{|θ_j| ≥ π − ηρ}` have sums `≥ π/2` from `2πℤ` (`ηρ ≤ π/4`), so `|F_β| ≤ e^{−e^{−6C} m log²m/7}`
  (`norm_Fbeta_le_of_cross`). `cut_compare` turns `∫ ≤ (2π)^m e^{−X}` into `≤ m^{−p}|J₀|` once
  `X ≥ m log 2π + (m/2) log(Cm/2π) + K₁m + p log m`; both `X`'s beat `O(m log m)`.
- **Leaves now (7)**: `maxcumcor`, `cumdiff_coef` (L4); `daughterthm` (L5); `goodplaces_b`; `mishaMagic`; `tile_sum`;
  `ibound`.
- **`tile_sum` proved** (`IMProof/TileSum.lean`, `tile_sum_core`). Correction 8 is closed without the S-property.
  - Every wrapped coordinate of `x′ = τ_B(w + y)` has `|x′_i| ≥ 1/(4κ)`, so there are at most `16κ² cap` of them.
  - On `J` the shift then moves `w` by at most `2κδ + 2·off + κ|W|/n`, and `|w_j| ≤ (7/5)|x′_j|`.
  - It needs only `ρ ≤ 1/(280κ³)` and `cap ≤ nρ/(4320κ⁵)`, where `cap/(nρ) = ρ m^{−σ−ε} → 0`.
- **Leaves now (6)**: `maxcumcor`, `cumdiff_coef` (L4); `daughterthm` (L5); `goodplaces_b`; `mishaMagic`; `ibound`.

- **L4 proved** (`maxcumcor`, `cumdiff_coef`). [IM]'s pattern count (Lemmas `exactcum`, EC, ECD) is replaced by a
  spanning-tree bound on connected Wick sums.
  - `Wick.lean`, `Pairings.lean`: Isserlis as a sum over pairings, and the Stein identity.
  - `JointCum.lean`: the joint cumulant `jk` is multilinear (`jkML`). `jk_eq_ConnW`: the joint cumulant of products of
    linear forms equals the connected Wick sum. `Connected.lean` does the component decomposition (`Wsum_decomp`).
  - `TreeSum.lean`, `CumBound.lean`: a greedy order of the vertices, `pw_le_tree` (one covariance factor per tree edge,
    the rest bounded by `A`), and `conn_sum_bound`.
  - `Cumulants.lean`: `kappaPoly_expand` (`κ_r(pairPoly) = Σ_α (Π c_α) ConnW_α`). Then `root_bound` (`≤ 2n²C_ℓ`),
    `other_bound` (`≤ 10nC_ℓ`), `#connPairs ≤ (rL)!`, and parity from `IsPairing.even_card`.
  - `cumdiff_coef` telescopes `Π a − Π b` (`norm_prod_sub_prod_le`) and roots the tree at the vertex that differs
    (`root_bound_diff`, `≤ 2μ_ℓ n² C_ℓ`).
  - **Statement fix**: `cumdiff_coef` now assumes `2 ≤ ℓ̂`. Without it the statement is false: for `ℓ̂ ≤ 1` nothing
    bounds the off-diagonal `Δc²`, but `pairPoly` still contains those terms. Both callers have `ℓ̂ ≥ ℓ₀ ≥ 2`.
- **Leaves now (4)**: `daughterthm` (L5); `goodplaces_b`; `mishaMagic`; `ibound`.
- **`goodplaces_b` proved**, via a new Lemma `thirdcut` (`IMProof/ThirdCut.lean`; notes/im_explicit.md, CUT3).
  - The region outside `𝓑_θ ∪ 𝓑_θ^π` is covered by four sets (`goodplaces_incl`): `𝓑′(η/2)`, `𝓑″(η/2)`, `𝓑‴`, and
    the preimage of `𝓑‴` under the shift `θ ↦ θ + π·1` (`lintegral_Gpi_preimage`).
  - `thirdcut` has four ingredients:
    - Pointwise (`norm_Fbeta_le_third`): with `S = {|θ_j| > ηρ}`, edges inside `Sᶜ` give
      `exp(−φᵀQ'φ/2 + V(φ))` for the host restricted to `Sᶜ` (`induceHost`). Edges from `S` to the small coordinates
      give `exp(−c Λ m Σ_S θ_j²)`.
    - Quartic (`Quartic.lean`, `quartic_bound`): `∫_{[−r,r]^N} e^{−φᵀQ'φ/2 + V} ≤ e^{K/Λ} ∫ e^{−φᵀQ'φ/2}`. It
      changes variables by a good `T` for the sub-host (`goodT_of_weights`), then uses `e^y ≤ 1 + 2y` coordinatewise.
    - Comparison (`SubHost.lean`, `gauss_compare`): `∫ e^{−φᵀQ'φ/2} ≤ e^{e^{12C}|S|}(C Λ m)^{|S|/2} ∫ e^{−θᵀQθ/2}`.
      Reflecting the `S`-coordinates removes the cross terms (in place of [IM]'s determinant comparison).
      `lintegral_split` does Fubini over `S` and `Sᶜ`.
    - Sum over `S` (`thirdcut_cover`, `sum_pow_card_le`): `Σ_S x^{|S|} ≤ 2mx`. This is compared with
      `|J₀| ≥ e^{−K m^{1−σ}} ∫ e^{−θᵀQθ/2}` (`J0_lower_sharp`, from `inbox` and `better`).
- **Leaves now (3)**: `daughterthm` (L5); `mishaMagic`; `ibound`.

**Appendix B (`mishaMagic`) proved**, without inclusion–exclusion (`MishaGeom`, `MishaNest`, `MishaPiece`, `MishaFD`,
`MishaInt`, `MishaMagic`).
- [IM]'s own Lemma `l:inter` already makes the pieces `S_J` pairwise disjoint:
  - if a `J`-fiber meets a `K`-fiber, the whole `J`-fiber lies in a `(J ∩ K)`-fiber;
  - by minimality of the type, `J ∩ K = J = K`.
  So Lemma `l:manyU` and S-lemma (c, d) are not needed. The pieces are the points of minimal type (`Piece J`), and each
  piece is replaced by its slab (`Slab J`, whole fibers). This gives a second fundamental domain `D*` of `𝓛`.
- P2 and P3 are replaced by explicit *sliding* conditions on the base coefficients `t`:
  - `Σ|t_j| ≤ (κζn + ζn − |J|)ρ`;
  - `|t_j| > ρ(1 + |J|/(2ζn))/(6μ)` on `J`.
  Both are hereditary under nesting (`nest`), and every set is Borel. Measurability of the tubes and slabs uses
  Lusin–Souslin (`MeasurableSet.image_of_continuousOn_injOn`), with injectivity from uniqueness (`uniq`).
- Fibers that miss `B − B_abs` are bounded by `∫_{fiber} |H|·1_{B_abs}∘τ_B` (`inner_bound`), so the slab sets need no
  "hit" condition. These error terms and `∫_{rest}|H|` add up to `∫_{B_abs}|H|`, by the same change of fundamental
  domain.
- Explicit smallness: `ζ ≤ 1/(100κ⁴)`, `ρ ≤ 1/(10κ)`. The statement is unchanged; it moved from `Misha.lean`
  (definitions only now) to `MishaMagic.lean`.
- **Leaves now (2)**: `daughterthm` (L5); `ibound`.

### `ibound` proved
- [IM] Corollary `Ibound` is proved in `Analysis/IMProof/TileIBound.lean` (`IBoundAux.ibound_proof`), following the
  revised architecture of `IBOUND_PLAN.md`: one λ̃-factorization for all densities (regimes `λ ≤ ¼`, `λ ≥ ¾`,
  or `|ζ| ≤ 1/10`), the generic box theorem `genbox` for both the tile and `J₀`, and the cumulant comparison
  `O(|J| + S₁ + ΛS₁²) = O(|J|)`. `IBoundDense.lean` is no longer used.
- **Leaves now (1)**: `daughterthm` (L5).

### `daughterthm` proved
- [daughter] Theorem 1.2 is proved in the `D*` files of `Analysis/IMProof/` (`daughter_proof` in
  `DaughterProof.lean`, plan and file map in `DAUGHTER_PLAN.md`). It uses a decomposition algebra, a Γ-calculus with
  doubled Möbius coefficients, power-series exp/log, and majorant partial sums. The bound is `e^{n(16α)^{s+1}} − 1`
  under `Σ_t 12^t Δ̂_t ≤ α ≤ 1/100`.
- **Leaves now (0)**: [IM] Theorems 1.2 and 1.4 (`count_formula`, `edge_probability`) are proved without `sorry`.
