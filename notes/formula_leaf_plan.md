# Plan: the formula leaf (M5, last `sorry`)

Status at commit 517d964: every node-body part is implemented on the machine except formula nodes
(`formula_leaf` in `formal/RegularSampling/Full/NodeLeaves.lean`). This note plans that leaf.

## What must be implemented

At an OUT-OF-BAND or TAME node `v` (exposed vertex `u`), the node body runs `stepProg`:
`work(f, f)` with `f = (m+1)^140`, then `sarbfStep q coinFor B̃ δ`, mapped through `expose u`.

Already on the machine (generic, proved):
- `sarbfRS_impl` (RSSarbf): SAR-BF step (base coins, Huber's factory, acceptance loop), given machines `qRS`, `cRS`
  implementing the proposal `q` and the coins `coinFor`;
- `apxCoinRS_realCoin` (RSApprox): `realCoin x c` from a deterministic program writing integers `A j` with
  `|A j − 2^j x| ≤ 1` within `work c (c + j)`;
- rational Bernoulli, uniform index, FB run (fb leaf), BASE count (base leaf), classification (cls leaf).

Missing:
1. **Proposal** `q = 0.95·condBernoulli(w) + 0.05·uniform(nbhds)`, `w_j = exp(β*_j)`:
   - conditional Bernoulli as a sequence of real coins with biases `w_a e_{k−1}(rest)/e_k(list)`;
   - uniform over the `y_u`-subsets of the candidates (subset unranking).
2. **Coins** `coinFor u S` at the child `c = expose u S`:
   - classify `c` (cls program on the child's state);
   - BASE/BASE-fallback child: `U(c) = N(c)` exactly (BASE counting);
   - HAND-OFF child: `U(c) = 1/cFB′(c)`, a rational from the CPROB recursion `sigma` (exact rationals);
   - FB-fallback child: one FB run, then a real coin with bias `1/(cFB(c) q(S) U(v) B̃)`;
   - formula child: `U(c) = Γ F_p(c) K_{m−1}`;
   - bias `U(c)/(q(S) U(v) B̃)` approximated to `j` bits.
3. **Certified numerics** for `β*`, `exp(β*)`, `q(S)`, `F_p` (the hard part).
4. Exposure output, cost bound, embedding, `formula_leaf`.

## Certified numerics: the approach

Split every numerical routine in two:
- (math) a Lean function on integers/dyadics, with a proof that it approximates the real quantity to `2^{−p}`, in
  `poly(m, p)` operations on `poly(m, p)`-bit numbers;
- (machine) a LOOP program computing exactly that function (run lemmas, step bounds), as for BASE.

### β* by averaged CDS iteration (no Newton, no homotopy)

`φ_j(β)` := the unique `b` with `Σ_{k≠j} λ(b + β_k) = y_j` (Chatterjee–Diaconis–Sly). On `K_m`:
- `φ(β* + t·1) = β* − t·1` exactly, and `φ` is antitone, so `‖φ(β) − β*‖∞ ≤ ‖β − β*‖∞`;
- by the 1-D mean value theorem, `φ_j(β* + η) − β*_j = −Σ_{k≠j} ω_jk η_k` with weights
  `ω_jk = w̃_jk / Σ_l w̃_jl`, `w̃ = λ′(ξ) ∈ [w̲, w̄]` on the window;
- the averaged map `ψ = (id + φ)/2` satisfies `‖ψ(β) − β*‖∞ ≤ osc(η)/2` and
  `osc(ψ(β) − β*) ≤ (1 − α/2) osc(η)`, `α = (m−2)w̲/((m−1)w̄)` (Dobrushin: two averages with weights bounded below
  share mass `≥ α`).

So `‖ψ^t(β⁰) − β*‖∞ ≤ (1 − α/2)^{t−1} ‖β⁰ − β*‖∞`: linear convergence at a constant rate, iterates stay in the ball
`‖β − β*‖∞ ≤ ‖β⁰ − β*‖∞`. Each `φ_j` is a 1-D monotone root (bisection, derivative `≥ (m−1)w̲`). Errors from
rounding and approximate `exp` add a geometric series. Inputs: tameness at formula nodes (`formula_IIone`: `β*`
exists, spread `≤ C`), a bound on `‖β⁰ − β*‖∞` for `β⁰ = b₀·1`.

A posteriori check (optional): MV + QINV + `sol_unique` give `‖β − β*‖∞ ≤ ‖δ(β)‖∞ Ξ/((m−1)w̲)`.

### F_p

`F_p = Re[2M(2π)^{−m/2} det(Q_w)^{−1/2} exp(Σ_{r≤62} κ_r/r!)]`, evaluated in the log domain (the coin bias is a
ratio of `F_p` values at `m` and `m − 1`):
- `log M = Σ_{j<k} log(1 + e^{β_j+β_k}) − Σ y_j β_j` (stationary in `β` at `β*`);
- `Q_w` at rational approximations of the weights; exact rational inversion and determinant (fraction-free
  elimination); perturbation bounds from QINV, which applies to the perturbed matrix too (same window);
- moments `μ_s = E[R(Y)^s]` by Wick: expand `R^s` over `s`-tuples of terms of `R` (`O(m^{2s})` tuples), each a
  Gaussian moment of a product of linear forms `Y_j + Y_k`, a pairing sum over at most `64·62` slots (constant);
  error by multilinearity;
- cumulants by the recursion; `Re exp(z) = e^{Re z} cos(Im z)`.
The budget is generous: one coin bit `j` may cost `f(f + j + 1)^e ≥ (m+1)^{140(e+1)}`.

### Elementary functions

Dyadic approximations with error `≤ 2^{−p}`: `exp` (range reduction + Taylor with remainder), `log`
(by `exp` and bisection, or atanh series), `π` (Machin), `sqrt` (integer square root), `cos`.

## Order of work

1. Math: dyadic approximation calculus and elementary functions.
2. Math: the β* iteration with its convergence proof.
3. Math: `F_p`, weights, `q(S)` approximations with error bounds.
4. Exact rationals: `cFB`, `cFB′` (CPROB recursion).
5. Machine: LOOP programs for 1–4 (generators as for BASE).
6. Probability layer: conditional Bernoulli, uniform subsets, proposal, coins; `sarbfRS_impl` instance.
7. Cost bound, embedding, `formula_leaf`.


## Progress and revised machine strategy (update)

Math (Lean, `formal/RegularSampling/Analysis/`):
- `BetaIter`, `BetaAlg`, `BetaParams`: the β* algorithm on offset naturals, its convergence theorem, and an explicit
  polynomial parameter choice `bP c₀ m p`, `bT c₀ m p` with error `≤ 2^{−p}` (`betaParam`; `c₀ ≥ C + 2`).
- `FixExp`: fixed-point `exp` (`expFix`) and logistic (`lamFix`) with error bounds.
- `TaylorPoly`: `c_{n+1}(λ) = i^{n+1} bp_n(λ)/(n+1)!` with integer polynomials `bp_n`.
- `WickSum`, `FpReal`, `FpForm`: moments as pairing sums (`momF`), reality at δ = 0, `F_p` as a positive real product.
- `WickPert`, `MomPert`, `MatPert`, `FpInputs`: perturbation bounds (pairings, moments, inverse, determinant, inputs).
- `FpStageA` (covariance from approximate logistic values), `FpStageB` (moments), `FpStageC` (exponent `Σ κ_r/r!`).

Machine: instead of hand-written LOOP programs with bit-level run lemmas (as for BASE/FB), the numerics are written in
**HL** (`Machine/RM/HL.lean`): a structured language over signed integers with arrays (three-address operations
`+ − × ÷ mod < =`, array reads/writes, conditionals, counted loops), compiled to LOOP with a verified compiler:
offset code `x + O` for variables, zigzag codes packed in base `4O` for arrays. `compile_run` gives result, operation
count (`HS.steps`) and register sizes (`< (4O)^{L+1}`) from a run that is `Safe` (all values below `O`, indices below
`L`). `HLLib` has loop invariants and safety/step lemmas; `HLExp` is the pilot (`expFix` with semantics, safety and
`O(N)` steps).

Remaining (in order):
1. Math: weights `e^{β*_j}` with relative error (BetaParams + FixExp); esymm ratios (condBernoulli biases, `q(S)`).
2. HL programs: node parsing (from `n, d, encE, encA`), β* iteration, weights, esymm DP; their safety/step bounds.
3. I/O wrapper: HL program inside an approximation program `apx : RS (7 + ab)` (input `j`, output `A j`).
4. condBernoulli machine from approximation programs; uniform `y_u`-subsets; the proposal machine.
5. `F_p` pipeline: `λ̃`, `Q̂`, exact det/adjugate (bordering), `Ŝ`, coefficients, moments, cumulants, `exp`, `π`
   (nested square roots, Mathlib's `Real.pi_gt_sqrtTwoAddSeries`/`pi_lt_sqrtTwoAddSeries`), square roots; error
   assembly (log-error calculus); coin biases for every child type (BASE count, `1/c_FB′`, FB-fallback, formula).
6. Coin machine, `sarbfRS_impl` instance, setup/output/embedding, cost bound, `formula_leaf`.

## Status after `setup_part` (update)

Proved: `setup_part` (`Full/FormSet.lean`, HL program `HL.setP` in `Machine/RM/HLSet.lean` with safety and step
bounds in `HLSetSafe.lean`), `out_part` (`Full/FormOut.lean`), and the assembly `formula_leaf_of_specs`. The only
remaining `sorry` is `coin_part` (`Full/NodeLeaves.lean`).

### Plan for `coin_part`

The coin machine runs on `ABr X = 7 + (64 + (2 + X))`. The first seven registers are the coin registers of
`apxCoinRS` (`Pout` starts with `cr 0 … 0`), so `apxCoinRS apx` runs in place with `σ` = proposal block + flags +
scratch. Shape:

    cRS = det tyL ; ite (type(c) = FB-fallback)
            (fbRun ; ite success (apxCoinRS apxFB) (det writeFalse))
            (apxCoinRS apxGen) ; det (copy result to oF, clear)

Leaves (each a separate spec):
1. `tyL` (LS): child data `expose u S` (HL `xP`/`xEP`, as in `FormOut`) and its type code (the classification
   program of `cls_leaf`, renamed onto scratch), polynomial run.
2. `fbRun` (RS): one FB run on the child (`FBRun.runRS`, renamed), implementing `(resDS d c).fbGraph`'s success flag.
3. `apxGen`, `apxFB` (approximation programs, the `hapx` hypothesis of `apxCoinRS_realCoin`): `A j` within `1` of
   `2^j x` for `x = U(c)/(q(S) U(v) B̃)` resp. `1/(c_FB(c) q(S) U(v) B̃)`, within `work c (c + j)`:
   - `U(v) = Γ F_p(v) K_m`, `U(c)` per child type: formula (`F_p`), BASE (`N(c)`, the BASE DP), hand-off
     (`1/c_FB′`, exact rational from the strata recursion `sigma`), FB-fallback (`c_FB`, same);
   - `q(S)` from the weights `e^{β*}` (as in the proposal coins, `HLCB`) and `|nbhds|`;
   - `B̃` exact (`setup`).
4. Glue (`coin_part_of_specs`): `Impl` composition with `apxCoinRS_realCoin`.

## Status after the coin glue (update)

Proved: `coin_part_of_specs` (`Full/CoinPart.lean`), the type flag `coin_ty` (`Full/CoinTy.lean`: exposure wrappers on
any layout, the child's node state `chL`, the classification renamed onto scratch), the FB run `coin_fb`
(`Full/CoinFB.lean`, `Full/CoinFBCost.lean`: child parity `even_M_child`, setup + one run renamed onto scratch, and the
`PB2` bound calculus `poly(n)·(b+1)^53`), and `apxSpec_of_bias` (`Full/CoinApx.lean`). The FB coin's approximation is
only required when the child has graphs (`fbGraph_dist`).

The only remaining `sorry` is `coin_bias` (`Full/NodeLeaves.lean`): deterministic LOOP programs `sG`, `sF` on the coin's
registers writing `A j` with `|A j − 2^j x| ≤ 1` (`ApxRun`) in `P(n)(j+1)^{DS}` steps on `P(n)(j+1)^{DW}`-bit
registers, `DS + 53·DW ≤ coinE` (`coinE` may be raised if needed).

### Plan for `coin_bias`

`x_G = U(c)/(q(S) U(v) B̃)`, `x_F = 1/(c_FB(c) q(S) U(v) B̃)`; with log-errors `≤ 2^{−j−5}` for each factor,
`round_approx` (`CBias`) gives `A j = (2^{j+1} N + D)/(2D)`.
1. Math `FpAlg y p` (FORM-6): β* (`BetaAlg`), weights (`WeightApx`), logistic values (`aL`), exact covariance by
   bordering (`cov_exact`), exponent `numE/denE` (`expoT_exact`) with `stageC`, `exp` (`expQ`), `M̃` (`Mtil_lerr`),
   `√(det·(2π)^m)` (`det_ratio`, `piApx`, `Nat.sqrt`), assembled by `Fp_lerr`. Wick sums `wickC` by mixed-radix pairing
   enumeration (as `PairDec`).
2. Math `qpA`: `q(S) = 0.95 ∏_{S} w / e_k(w) + 0.05/|nbhds|` from the weights (`CBApx`, `lerr_esymm`).
3. Exact: `N(c)` at BASE children (the BASE DP), `c_FB′(c)`, `c_FB(c)` by the strata recursion `sigma`
   (`blo`, `fbar` as in the FB/FB′ steps), `K_m`, `Γ`, `B̃` (`setP`).
4. HL programs for 1–3 with safety and step bounds; the classification and BASE count run as LOOP before the HL wrapper.
5. `sG`, `sF` and `BiasSpec`.

### Progress on `coin_bias` (machine numerics)

Done (each block on `HS 96 24` with a triple, plus its node glue):
* `F_p`: `fpProg_HT` (FpProg), error `fpProg_lerr` (FpProgM), size hypotheses `fpOK` at `O = 2^κ` (FpOKB).
* `q(S)`: `qProg_HT` (FpQ: `k`, `∏_S w`, `e_k` as a base-`B` digit of `∏(B + w)` by Vieta, binomial),
  glue `qN_div_qD`, error `q_lerr` (Full/QGlue).
* `c_FB`, `c_FB′`: closed path sums (Graph/SigmaClosed), block `fbProg_HT` (FpFB), glue `cFB_mach`, `cFBp_mach`
  (Full/FBGlue).
* `K_m`: block `kProg_HT` (FpK), glue `Kfac_mach` (Full/KGlue).
* `B̃`: the setup program `setP` (HLSetSafe), with the parent's type code as input.

Remaining:
1. The composite HL program per coin (`sG`, `sF`) on a large layout: the blocks renamed into regions, then the
   combination `x̃ = U(c)/(q U(v) B̃)` resp. `1/(c_FB q U(v) B̃)` and the clamped rounding
   `A j = min(2^j, (2^{j+1} N + D)/(2D))` (`round_approx`), precision `p = j + 5`.
2. LOOP prefix: parent type code (classification), child state (`chL`), child type code, BASE count at BASE-type
   children; `hlWrap`; cleanup.
3. Polynomial bounds on `κ` and the step counts; `coinE` will be raised to `2(DS + 53 DW)` (it is only used
   monotonically).
4. `BiasSpec` and `coin_bias`.

### Progress on `coin_bias` (continued)

Done since:
* `aJ` (clamped rounding) correctness: `aJ_approx`, `aJ_range`, `aJ_size` (Full/CoinRound).
* BASE child validity flag `vlB` (FpVld) as `chG`'s third branch; `ucN` at BASE children is `N_c · flag` (the
  counting table is the completion count only when every residual degree is below `m`).
* Bias math: `Fp_pos`, `lerr_coin`, `lerr_budget` (CoinBias); `fp_node`, `q_node`, `xG_ratio`, `xF_ratio`,
  `coin_lerr` (CoinNode).
* Polynomial bounds: `W_le`, `WA_le`, `cb_le` (HLExDeg); `PolyI` framework, `poly_κ`, `poly_Kf`, `poly_La`,
  `poly_fpS` (FpPoly); `fpOK_ge` (FpOK at any larger offset/array bound).
* `chL_run_gen` (CoinTy).

Plan for the LOOP side (`coinL cls Kx P` on the coin's scratch registers, `X ≥ 310 + w`):
1. parent's node state into the block, `cls`, save `t_v` (48+w), clear the block;
2. `chL`, `cls`, save `t_c` (49+w), `E'` (50+w), `A'` (51+w);
3. if `t_c < 2`: `bPre` renamed (top registers = the block's, the rest at 53+w…119+w), save the lookup to `N_c`
   (52+w), clear;
4. clear the block; `hlWrap` (HL registers at 120+w…308+w, `rT` at 309+w) with inputs `96–107`;
5. clear `t_v, t_c, E', A', N_c`.

### Progress on `coin_bias` (3): uniform degree, LOOP wrapper done

Found: `exists_machine` fixes the size exponent `e` before the parameters `Θ`, so the bias programs' exponents
`DS, DW` (and hence `coinE`) must not depend on `Θ`. `coin_bias` is now stated as
`∃ cE, coinE ≤ cE ∧ ∀ Θ, Supported → ExactAll → ∃ X₀, … 2 (DS + 53 DW) ≤ cE ∧ BiasSpec …`;
`formula_leaf`, `node_leaf` take `cE` (`formE cE`). Everything else builds; `coin_bias` is the only `sorry`.

`FpPoly.PolyI ℓ₀ r₀ f := ∃ D, ∀ c₀ c₁ p₀ C, ∃ K E, ∀ I, FixI … I → f I ≤ K (n+1)^E (p+1)^D`: the degree in the
precision is uniform (n-degree and factor may depend on `Θ`). Constants of `Θ` enter only through `PolyI.cst`
(`c0 c1 p0`); `XE` (depends on `C`) replaced by `NE/DE` (`poly_nd`).

LOOP side done (`Full/CoinLoop`): `coinL cls Kx P`, `coinL_run`, `coinL_apx` (from `apE (cdat …) (j,u)` to
`apA … A j u`, given an HL triple `HT O L Pre P Post SP` at `O = 2^κ`, `Kx` evaluating to `κ`, `Good`/`Pre` of
`initSt inpH (pSt …)` and `Post → s 128 = A j`).

Remaining:
1. HL programs `PG = coinPr (vBlk …) (setP Θ.setK) (chG (cBlk …) hBlk vlB) (combG Γn Γd)`,
   `PF = coinPr … (chS hBlk 49 50) (combF Γn Γd)`; `CVals` at a node (`a` = parent `Fn Fd qN qD kN kD`,
   `b` = `B̃` num/den from `setP`, `c` by child type, `res = aJ j xN xD`); triple from the blocks' OK predicates
   at a common `O = 2^κ*`, `L*` (FpOK via `fpOK_ge`; setP hyps as in `FormSet.fset_run`).
2. `κ* = K (n+1)^E (j+6)^D` from `PolyI` bounds of every block's requirement; `Kx` an LE over `pRC 0` (n) and
   `vA 0` (j). Steps and width `≤ P(n) (c (j+1))^{DS/DW}` with `DS, DW` uniform.
3. Math: `|A j − 2^j x| ≤ 1` (`aJ_approx`; formula child via `fp_node`/`q_node`/`coin_lerr`/`lerr_budget`,
   hand-off and BASE exact; `x = 0` cases give `A j = 0`).
4. `BiasSpec` and `coin_bias` (uniform `cE` from the uniform degrees).

### Progress on `coin_bias` (4): proved, no `sorry` left

`coin_bias` is proved (`Full/CoinSpec.coin_bias_proof`); the project builds without `sorry` and
`#print axioms exists_exact_poly_time_regular_sampler` gives only `propext, Classical.choice, Quot.sound`.

- `Full/CoinMath`: `coin_parent` (the parent's values: `K_m`, `B̃` exact, `F_p`, `q(S)` within their errors),
  `child_est` (per child type: formula child via `fp_node`; hand-off child exact via `cFBp_mach`; BASE child exact
  via `vld_count`; zero cases give a nonpositive numerator), `round_G`, `coin_resG`, `coin_resF`
  (`|aJ − 2^j x| ≤ 1` via `coin_lerr`, `lerr_budget`, `aJ_approx` / `aJ_zero`).
- `Full/CoinRun`: `runG` / `runF` (LOOP prefix + HL coin program + cleanup) from the requirement bundles
  `ReqG` / `ReqF` at offset `κ` and array bound `Lst n = La[m := n]`.
- `Full/CoinNodeHT`: the generic coin's step count includes the formula child's `F_p` cost only when the child is
  a formula node (so no `F_p` bound is needed at non-formula children).
- `Full/CoinBound`: `RB D f` (`f n j c ≤ K (n+2)^E (c (j+1))^D`, closed under `+ * ^`); `mstF` (κ, the
  fraction's sizes, `qμ`, `fpS` at `LfI`), `poly_mstF` with a uniform precision degree `D₀`; the explicit bounds
  `Gκ` (offset), `SGn`/`SGj` (operation counts), node lemmas `reqG_of`, `reqF_of`, `stG_le`, `stF_le`,
  `preSteps_le` (BASE child count via `SPre_le` against `coinSize = 8^m (m+1)^4`), `VB_le`.
- `Full/CoinSpec`: `κ(n, j) = K (n+2)^E (j+1)^{Dκ}` computed by `κLE` from the registers of `n` and `j`;
  `Dκ = D₀ + 1 + dW`, `DS = 6 + Dκ + D₀ + dK`, `DW = Dκ + 1`, `cE = max coinE (2 (DS + 53 DW))` — all independent
  of `Θ` (`dW`, `dK` are the combination expressions' degrees, independent of their constants by `rfl`).
