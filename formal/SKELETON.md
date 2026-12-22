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
`propext`, `Classical.choice` and `Quot.sound`. 4 leaves remain (`lake build` reports 4 `declaration uses sorry`):
`count_formula`, `edge_probability` ([IM]), `exists_params` and `exists_machine`.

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
| [IM] | `Analysis/IM.lean` | `count_formula` (Thm 1.2), `edge_probability` (Thm 1.4) | M4 |
| Top level | `Full/Leaves.lean` | `exact_of_conds` (B4, **proved** in `Full/Exact.lean` from the M3 leaves above), `exists_params` (D9 and Part IV), `exists_machine` (F4 with A2) | M2, M3/M4, M5 |

`Sampler/PathCost.lean` (proved) reduces the cost half of `exists_params` to path costs: if `U ≤ A·N` at every visitable node, the weighted cost is at most `A·Σ_G pathCost(G)`, i.e. `A·N` times the expected path cost of a uniform graph (V.5).

`exists_params` is still coarse. In M3/M4 it is proved from the [IM] leaves, `fb_succ`, `fbp_succ`, and the β-model
lemmas (TAME-λ, MV, SWAP, TILT) and Part IV lemmas (HYP, RD, KFOLD-λ, JOINT-λ, QUEUE, ORDER), which get their own
statements when that work starts.

## Leaf changes made during M2

- `completions_partition` assumes the node has a residual vertex, not that it has children. This makes the leaf
  stronger, and it is still true: in any completion, the exposed vertex's residual neighbourhood is a candidate
  neighbourhood. B4 needs it to conclude that a node with a completion has children.
- `fbGraph_mass` and `fbpGraph_mass` are new: the switching samplers terminate almost surely. `SARHyp` needs it at
  FB-fallback and HAND-OFF nodes. They follow from the same hypotheses as `SwitchSystem.run_dist`, since a run is a
  ranked iteration.
- `huber_cost` and `sarbfStep_cost` have the polynomial form `K ((C/ε)(|C| + |ε|))^K (…)` (see below).

## Leaf changes made during M3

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
