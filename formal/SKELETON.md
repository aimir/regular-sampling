# Skeleton: status and leaves

`RegularSampling/Main.lean` proves `exists_exact_poly_time_regular_sampler : MainStatement` with no `sorry` of its
own. It uses three top-level leaves in `Full/Leaves.lean` plus the generic SAR theorems. Everything below is a Lean
statement with `sorry`; the definitions it talks about are all complete (no `sorry` in any definition).

`lake build` passes. `#print axioms` on the main theorem gives the standard three plus `sorryAx`.

**Status: M2 done; M3 in progress.** `Prob/` and `Sampler/` are sorry-free: the `Rand` calculus, the basic samplers,
the geometric draw, Huber's factory (exactness and cost), SAR, the SAR-BF step and CPROB. B4 (`exact_of_conds`, in
`Full/Exact.lean`) is proved from the exposure-tree and switching leaves. In M3 so far, the exposure tree and all of
CPROB's hypotheses for FB and FB′ are proved (`Graph/Exposure.lean`, `Graph/Pairing.lean`, `Graph/Inverse.lean`), so
`fbGraph_dist`, `fbpGraph_dist`, `fbGraph_mass` and `fbpGraph_mass` are sorry-free. FB-SUCC′ (`fb_succ`, `fbp_succ`)
is proved too, through the Lu–Székely local lemma for canonical matching events ([LS],
[arXiv:0905.3983](https://arxiv.org/abs/0905.3983), Theorems 1 and 3). `#print axioms` on each of these gives only
`propext`, `Classical.choice` and `Quot.sound`.

**M3.4 status.** `exists_params` is proved, with no `sorry` of its own, from three leaves in `Full/Split.lean`
(`exact_of_design`, `visit_of_design`, `pathCost_of_design`), `exists_design` (proved, `Full/Design.lean`) and
`Sampler/PathCost.lean` (proved). `exact_of_design` (V.3) and `visit_of_design` (V.3 (ii), `A = 2Γe^{2(1+3c_p)}`)
are proved in `Full/ExactDesign.lean` (`design_core`) from II.1, TILT and FB-SUCC′, with formula validity (TAME-λ at
formula nodes and their children) in `Full/FormulaNode.lean`. `pathCost_of_design` (V.5) is proved in
`Full/PathSum.lean` (`pathCost_main`): node program costs in `Full/NodeCost.lean` (FB/FB′ run costs in
`Graph/FBCost.lean`, switching-chain costs in `Sampler/SwitchCost.lean`), the per-node bound
`P(n) + Q(n)(E(m)[near at m] + E(m+1)[near at m+1])` in `Full/NodeBound.lean` (`node_bound`; path helpers in
`Full/PathBound.lean`), the summability of the near weights `E` against `Rare.near_rare` in `Analysis/NearSum.lean`, and
polynomial bookkeeping in `Analysis/PolyBd.lean`.
`lake build` reports 1 `declaration uses sorry`: `rs_sampler` in `Full/MachineTop.lean`, the implementation leaf
behind `exists_machine` (a statement about one random LOOP program's `Rand` meaning) (Parts II and V are proved, `im1_tame` from
`count_formula`). [IM] is fully proved: `ibound` ([IM] Corollary `Ibound`) in `Analysis/IMProof/TileIBound.lean`,
and `daughterthm` (L5, Isaev arXiv:2508.16952, Theorem 1.2) in the `D*` files (`DAUGHTER_PLAN.md`). **Part IV and the node lemmas are proved modulo [IM] Theorem 1.4 only**: before the spine was added,
walking the dependency graph of `Rare.near_rare`, `order`, `kfold`, `joint` for declarations that use `sorryAx`
found exactly `IM.edge_probability`. The chain is RD ← TILT ← SWAP (ii) ← [IM] 1.4, with MV, uniqueness,
SWAP (i), QINV and Darroch's bound all proved.

- **Cost model** (`Prob/Rand.lean`):
  - Programs declare deterministic work as `work c s` (`c` steps on `s`-bit data).
  - `cost e` charges `c·(s+1)^e`. This is how exact counting and the factory's growing numbers are paid for.

## Leaves

| Group | File | Leaves | Milestone |
|---|---|---|---|
| Basic samplers | `Prob/Basic.lean` | `bernoulli_dist/_cost`, `bernoulliPow_dist/_cost`, `uniform_dist/_cost`, `realCoin_dist/_cost`, `condBernoulli_dist/_cost`, `map_dist_injective`, `map_cost` | M2, **proved** |
| Factory | `Prob/Factory.lean`, `Prob/FactoryCost.lean` | `geometric_dist`, `huber_dist`, `huber_cost` | M2, **proved** |
| SAR | `Sampler/SAR.lean` | `attempt_dist`, `sampler_uniform`, `sampler_cost` | M2, **proved** |
| SAR-BF | `Sampler/Step.lean` | `sarbfStep_dist`, `sarbfStep_cost` | M2, **proved** |
| CPROB | `Sampler/Switching.lean` | `SwitchSystem.run_dist` | M2, **proved** |
| Exposure tree | `Graph/Exposure.lean` | `consistent_root`, `consistent_child`, `completions_partition`, `completions_eq_fill`, `complAdj_regAdj` | M3, **proved** |
| Switchings | `Graph/SwitchSamplers.lean` (definitions in `Graph/Switchings.lean`) | `fbGraph_dist`, `fbpGraph_dist`, `fbGraph_mass`, `fbpGraph_mass`, `cFB_nonneg`, `cFBp_nonneg` | M3, **proved** |
| Switching combinatorics | `Graph/Pairing.lean`, `Graph/Inverse.lean` | `fb_init`, `fbp_init`, `fb_slots`, `fbp_slots`, `fb_move`, `fbp_move` (switchings move down one stratum), `fb_blo` (FB-B), `fbp_blo` (FB-L and FB-B), `final_graphOf_mem`, `card_final_graphOf` (the `Π y_j!` count), `fbp_final_iff` | M3, **proved** |
| FB-SUCC′ | `Graph/FBSucc.lean`; uses `Prob/LocalLemma.lean` ([LS] Thm 1), `Graph/Canonical.lean` ([LS] Thm 3), `Graph/Init.lean` (FB-INIT), `Graph/SuccCount.lean` and `Graph/Success.lean` (FB-F, FB-L forward, `σ` recursion), `Sampler/SwitchingBounds.lean`, `Graph/SuccNumerics.lean` (real estimates) | `fb_succ` (FB-SUCC′ (a)), `fbp_succ` (FB-SUCC′ (b)) | M3, **proved** |
| [IM] | `Analysis/IM.lean` (statements; `IMHyp` in `Analysis/IMDefs.lean`); proofs in `Analysis/IMProof/` (see `IM_PLAN.md`) | `count_formula` (Thm 1.2), `edge_probability` (Thm 1.4), both **proved** from the [IM] leaves listed above (`exists_goodT` in `IMProof/Box.lean`; `inbox`, `boxing`, `cum_diff` are proved in `IMProof/Inbox.lean`, `IMProof/Boxing.lean`, `IMProof/CumDiff.lean`); `core_remove` is proved in `IMProof/Remove.lean` | M4 |
| Part II, sequences | `Analysis/Tame.lean` (statements); definitions and SWAP (i) in `Analysis/TameDefs.lean`; proofs in `Analysis/Qinv.lean` (QINV), `Analysis/MVProof.lean` (MV, uniqueness), `Analysis/TamePair.lean` (pair bounds), `Analysis/SwapProof.lean` (SWAP (ii)), `Analysis/TameLambda.lean` (TAME-λ), `Analysis/IM1Tame.lean` (II.1) and `Analysis/PoissonBinomial.lean` (Darroch's mode theorem) | `im1_tame` (II.1, **proved** from [IM] 1.2), `qinv` (QINV, **proved**), `mv` (MV, **proved**), `sol_unique` (**proved**), `tame_lambda` (TAME-λ, **proved**), `swap_identity` (SWAP (i), **proved**), `swap_asymp` (SWAP (ii), **proved** from [IM] 1.4), `pb_mode` ([Da] plus Chebyshev, for RD, **proved**) | M4 |
| Part II, nodes | `Full/Tilt.lean` (statements); proofs in `Full/TiltProof.lean`, `Full/CondBern.lean`, `Full/NodeCount.lean` | `tilt` (TILT, **proved** from SWAP (ii), MV, uniqueness), `rd_step` (RD (ii), **proved** from TILT and [Da]) | M4 |
| Part IV | `Full/Rare.lean` (statements; definitions in `Full/RareDefs.lean`); proofs in `Full/Hyp.lean` (HYP, via `Graph/NbhdSymm.lean` and `Prob/Hypergeom.lean`), `Full/RowDom.lean` + `Analysis/NearReg.lean` + `Full/KFold.lean` (RD along rows, KFOLD-λ), `Full/Joint.lean` (JOINT-λ), `Full/Queue.lean` (QUEUE), `Full/Order.lean` + `Full/OrderProb.lean` (ORDER), `Full/NearRare.lean` ((Q) and (Z)) | `hyp_dev`, `hyp_rate` (HYP, **proved**), `kfold` (KFOLD-λ, **proved** from `rd_step`, `mv`, `sol_unique`), `joint` (JOINT-λ, **proved** from the same), `queue` (QUEUE, deterministic, **proved**), `order` (ORDER, **proved** from KFOLD-λ and HYP), `near_rare` ((Q) and (Z), **proved** from QUEUE, ORDER, KFOLD-λ, JOINT-λ) | M3.4 |
| Part V | `Full/Split.lean` (statements); proofs in `Full/ExactDesign.lean`, `Full/FormulaNode.lean`, `Full/NodeCost.lean`, `Full/PathBound.lean`, `Full/NodeBound.lean`, `Full/PathSum.lean` | `exact_of_design` (V.3), `visit_of_design` (`U ≤ A·N`), `pathCost_of_design` (V.5), `exists_design`, all **proved** | M3.4/M4 |
| Top level | `Full/Leaves.lean` | `exact_of_conds` (B4, **proved** in `Full/Exact.lean`), `exists_params` (**proved** from `Full/Split.lean` and `Sampler/PathCost.lean`), `exists_machine` (F4 with A2, in `Full/MachineTop.lean`, **proved** from the leaf `rs_sampler`) | M2, M3/M4, M5 |

**How `exists_params` is assembled.** The constants are chosen in the order of V.1. Design constants
`(ε, K, η_Z, δ_Z, B)` satisfy `Design` (V.1 (1)–(2), TAME-λ's conditions at `(ε/4, 4K)`); `exists_design` gives
`ε = 1/8`, `K = 2`, `η_Z = δ_Z = 10⁻⁸⁰`, `B = 1`. `pathCost_of_design e` gives the fallback split `C_*` (it depends
on `e` because BASE costs `8^{m(e+1)}`). `exact_of_design` and `visit_of_design` then give lower thresholds for
`(c_p, B*, C_env, m₁)` (with `Γ ≥ 3` and `2c_p ≤ m₁³`). By V.5′ raising these only weakens (E1)–(E4), so the glue
takes maxima. `pathCost_of_design` gives the last threshold on `m₁` and assumes the exactness conditions (the
factory's cost bound needs them). `weightedCost_le_pathCost` combines `U ≤ A·N` with the path costs.

`Sampler/PathCost.lean` (proved) reduces the cost half of `exists_params` to path costs: if `U ≤ A·N` at every
visitable node, the weighted cost is at most `A·Σ_G pathCost(G)`, i.e. `A·N` times the expected path cost of a
uniform graph (V.5).

## Leaf changes made during M2

- `completions_partition` assumes the node has a residual vertex, not that it has children. This makes the leaf
  stronger, and it is still true: in any completion, the exposed vertex's residual neighbourhood is a candidate
  neighbourhood. B4 needs it to conclude that a node with a completion has children.
- `fbGraph_mass` and `fbpGraph_mass` are new: the switching samplers terminate almost surely. `SARHyp` needs it at
  FB-fallback and HAND-OFF nodes. They follow from the same hypotheses as `SwitchSystem.run_dist`, since a run is a
  ranked iteration.
- `huber_cost` and `sarbfStep_cost` have the polynomial form `K ((C/ε)(|C| + |ε|))^K (…)` (see below).

## Leaf changes made during M3

- **[IM] leaves: `IMHyp` now includes `y_j > 0`, `Σ y_j` even and `y_j ≤ g_j`.** [IM] Assumptions 1.1
  ([arXiv:2508.18731](https://arxiv.org/abs/2508.18731), §1.1) ask for "a positive integer sequence d … with even sum"
  and (a) "d_j ⩽ g_j"; Theorems 1.2 and 1.4 adopt them. Without them `count_formula` was false: for an odd sum, or
  `y_j > g_j`, the count is 0 while `F_p ≠ 0`. All three hold wherever SAR-FULL applies [IM] (tame sequences have
  `0 < y_j < m − 1`, and residual degree sums are even when `nd` is).
- **`fb_succ` and `fbp_succ` quantify the vertex count inside the constants.** They read `∃ C m₀, ∀ D : DegSeq n, …`
  with `n` fixed outside, so `m₀ := n + 1` made them vacuous (`|R| ≤ n`). They now read `∃ C m₀, ∀ n (D : DegSeq n), …`,
  which is what `exists_params` needs.
- **`fb_succ` and `fbp_succ` assume a graph exists (`D.graphs.Nonempty`).** Without it they are false: if the
  degree sum `M` is odd there are no pairings, so the success probability is `0`. SAR-FULL only runs FB and FB′ at
  nodes with completions, where this holds.
- **`expose` sets the diagonal entry to `false`.** It used to copy `A u u`, which made `completions_partition` false at
  inconsistent nodes. The diagonal of a node's matrix plays no role in the algorithm otherwise.
- **`SwitchSystem.run` fails on an empty state space.** It used to draw from `uniform ∅`, which has mass 0, so
  `fbGraph_mass` was false when `M` is odd (no pairings). `run_eq` (for nonempty states) and `run_empty` replace the
  old unfolding lemma.
- The switching leaves of M1 (`fbGraph_dist` etc.) are now proved from finer leaves, all proved: the CPROB hypotheses
  for FB and FB′ (`Graph/Pairing.lean`, `Graph/Inverse.lean`) and the count of simple pairings per graph.
- **`hyp_dev` and `hyp_rate` assume `k ≤ n`.** For `k > n` the suffix `R_k` is all of `V` (only `n` vertices), so
  `y_j(k) ≤ n − 1` while `D_k = λ(k − 1)` keeps growing, and the lower tails fail. Part IV only uses stages `k ≤ n`.
- **How RD is proved (`Full/KFold.lean`, `rd_main`).** Below every stage-`s` node satisfying `Typ_s`, the rows of
  `J ⊆ R_s` (`|J| ≤ η₁ D_s`) are exposed in increasing order. Every node met is near-regular (residual degrees within
  `3η₁ D_s` of `λ(m − 1)`), so MV from the regular point plus uniqueness (`Analysis/NearReg.lean`) give II.1 at the
  node and its children, and edge probabilities `λ(1 ± ε)`. `rd_step` then bounds each row by the product law, and
  `row_iter` multiplies the per-row bounds. II.1's even degree sum comes from `even_resSum` (residual degree sums have
  the parity of `nd`).
- **KFOLD-λ and JOINT-λ (`Full/KFold.lean`, `Full/Joint.lean`)** use explicit constants: `h₁ = 1/50` and `ε = 1/100` for
  KFOLD; `θ = ε = η/8` for JOINT, with the double-counting identity `Σ_J y_j(m) = Σ_J X_j` (weight 2 for later rows).
- **How MV and uniqueness are proved (`Analysis/MVProof.lean`).** Secant weights `w_jk = λ′(ξ_jk)` (mean value
  theorem) give `F(x + u) − F(x) = Q_w u` exactly, and `uᵀQ_w u = ½ Σ_{j≠k} w_jk (u_j + u_k)² ≥ w̲(m − 2)‖u‖₂²`.
  Uniqueness: `F(β + u) = F(β)` forces `u_j + u_k = 0` for all `j ≠ k`, so `u = 0` (`m ≥ 3`). Existence replaces the
  paper's implicit-function continuation. `F` is the gradient of the convex `Φ(x) = ½ Σ_{j≠k} log(1 + e^{x_j + x_k})`.
  A minimiser of `Φ(x₀ + u) − ⟨t, u⟩` over a Euclidean ball satisfies Minty's inequality. With strong monotonicity
  this puts it in the interior, where it solves `F(x₀ + u) = t` (`local_step`). `N` such steps of size `Δ/N` reach
  `F(β) + Δ`, and QINV keeps every intermediate solution within `ρ < T` (`apriori`), as in the paper.
- **How TILT is proved (`Full/TiltProof.lean`).** `N(v) = N(K_m, resSeq v)` at consistent nodes (`NodeCount`). For
  rows `S, S − a + b`, the child sequences differ by `e_a − e_b`, so SWAP (ii) at the child and MV at the exposure step
  (`β*(child) = β| + η`, `‖η‖_∞ ≤ ρ`) give `L(S − a + b) ≤ e^{2ρ + t} L(S)` for `L(S) = N(child_S)/Π_{j∈S} e^{β_j}`.
  Any two rows are `≤ y_u` swaps apart, and `Σ_S L(S) Π_S e^{β_j} = N(v)`, so `N(child_S) ≤ e^{y_u(2ρ + t)} q_β(S) N(v)`.
  Tameness (`TamePair`: pair sums within `2C`) bounds `y_u ≤ e^{2C} λ (m − 1)`, `ρ = O(1/(λ m))` and the child
  density `≥ λ/2`, so `K₃ = 10 Ξ e^{2C} + 2|c₁| e^{2C}`.
- **How SWAP (ii) is proved (`Analysis/SwapProof.lean`).** Deleting an edge `uw` is a bijection from the factors
  containing `uw` onto the factors of `G − uw` with degrees `y − e_u − e_w`, so `P(sv)` and `P(tv | sv)` are count
  ratios. [IM] 1.4 at `(K_m, z, β*(z))` and at `(K_m − sv, z − e_s − e_v, β*(z))` (one missing edge, `‖δ‖_∞ ≤ 1`,
  `‖δ‖₁ ≤ 2`, `Λ` drops by at most half) gives `E_z[z_t − codeg(s, t) − 1{st}] = Σ_{v≠s,t} p_tv (1 − p_sv) + O(1)`.
  SWAP (i) equates `N(x)` times this at `(a, b)` with `N(x′)` times it at `(b, a)`; `p_bv (1 − p_av) =
  e^{β_b − β_a} p_av (1 − p_bv)`, and MV (b) moves the `x′` terms by `e^{±4ρ}`.
- **ORDER (`Full/Order.lean`, `Full/OrderProb.lean`).** The deterministic part (`order_det`) uses no leaf. The union
  bound takes `J ⊆ R_s` directly (`s = min(n, ⌈L m̂/λ⌉)`), which removes the paper's `|X| ≤ x* + 2` bookkeeping.
  Stages above `s` are handled one vertex at a time by HYP (b).
- **(Q) and (Z) (`Full/NearRare.lean`).** The deterministic part reduces a near-severe (resp. near-Z2) formula node `v`
  at stage `m` under ORDER's `𝒢_m` to an extreme set (resp. a `J` with a large joint deviation) inside the fixed suffix
  `R_s`, `s = min(n, ⌈L m/λ⌉)`, at a stage `k ∈ [m, 3m]`. For (Q), QUEUE runs at the ancestor `T′` stages up;
  `window_fits` shows `m + T′ ≤ n` from the root's degree ratios, and the cap `|X| ≤ η₁ D` relaxes the stage-`k` sets
  to `R_s`. The probabilistic part is a union bound over `k` and `J` (`nearTerm`), with KFOLD-λ for (Q) and JOINT-λ
  (at `η_J = η_Z/2`) for (Z); `near_core` takes all numeric facts as hypotheses, so `near_rare_main` only fixes the
  constants (`η₁` = a min of the three leaves' thresholds and `ε/16, 1/(16K), η_Z/16, 1/64`; `L = max(3, 3(a+3)/η₁²)`).
- **`queue` no longer assumes the start node is consistent.** The hypothesis was unused, so the leaf is stronger.
- **How HYP is proved.** `card_nbhd_prop`: relabelling vertices by a transposition fixing `j` preserves `regAdj`, so
  every `d`-subset of `V ∖ j` is the neighbourhood of `j` equally often. Then `y_j(k) = |S ∩ T|` for a uniform
  `d`-subset `S` of `U = V ∖ j` and `T = R_k ∖ j`. Tails come from the MGF bound
  `Σ_S e^{φ|S∩T|} ≤ C(u, r)(1 + (r/u)(e^φ − 1))^{|T|}` (expand `e^{φ|S∩T|} = Σ_{A⊆S∩T}(e^φ − 1)^{|A|}` and count
  supersets), Markov, and the complement `U ∖ S` for lower tails and for `r̄`. The right side is the binomial MGF, the
  bound Hoeffding gets by comparing with sampling with replacement ([Ho] Thm 4,
  [doi:10.1080/01621459.1963.10500830](https://doi.org/10.1080/01621459.1963.10500830)); the proof here is direct.
- FB-B and FB-L are proved by the crude counting of III.1: an injection from the good inverse tuples into the forward
  switchings landing on `π′`, and one bound per bad event. FB-B uses `16j′ΔM₂` for the created-double events, inside
  the paper's `24j′ΔM₂`.

## Deviations from the paper, all deliberate

- **β\* exactly.** The proposal uses the exact `β*`, and coins with real bias are flipped by lazy comparison. The paper
  uses a rational approximation `β̃`. This removes the `1 ± 2m⁻³` factor from (E2). Expected running time absorbs the
  unbounded precision of the lazy comparisons.
- **Envelope growth** `3^{⌈C_env D⌉}` instead of `e^{C′_FB D}`, so that `B̃` is rational. Take
  `C_env ≥ C′_FB / ln 3`.
- **Logarithms in the caps** `J` and `L₀`: `⌊log₂ m⌋ + 1 ≥ ln m`. The caps are larger, which only helps FB-SUCC′'s
  Markov step, and the constants are existential.
- **Huber's `R` coin** is drawn as `i` coins of probability `1/(1 + ε/2)`. The law is the same, and the numbers stay
  small.
- **Huber's cost is bounded polynomially, not sharply.** `huber_cost` gives
  `cost ≤ K ((C/ε)(|C| + |ε|))^K (cost(base) + 1)` with `K` depending only on the size exponent, not Huber's
  `9.5 C/ε` base coins. The proof bounds the walk's upward drift below by `ε₀³/(3C)` (from `C_s ≤ C e^{ε₀}` and
  `e^x ≤ 1 + x + x²`), uses an exponential potential for the walk, and sums the phases against the continuation
  probability `≤ 10/33`. The slack in SAR-FULL is `ε = m⁻²/2`, so any polynomial in `C/ε` suffices.
- **Range split** `2d ≤ n − 1` vs complement (this also covers `n = 0`, where every `d` is vacuously regular).
