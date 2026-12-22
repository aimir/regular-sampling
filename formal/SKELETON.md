# Skeleton: status and leaves

`RegularSampling/Main.lean` proves `exists_exact_poly_time_regular_sampler : MainStatement` with no `sorry` of its
own. It uses three top-level leaves in `Full/Leaves.lean` plus the generic SAR theorems. Everything below is a Lean
statement with `sorry`; the definitions it talks about are all complete (no `sorry` in any definition).

`lake build` passes. `#print axioms` on the main theorem gives the standard three plus `sorryAx`.

**Status: M2 done.** `Prob/` and `Sampler/` are sorry-free: the `Rand` calculus, the basic samplers, the geometric
draw, Huber's factory (exactness and cost), SAR, the SAR-BF step and CPROB. `#print axioms` on each of these gives
only `propext`, `Classical.choice` and `Quot.sound`. B4 (`exact_of_conds`, in `Full/Exact.lean`) is proved from the
exposure-tree and switching leaves. 17 leaves remain, all in M3–M5 (`lake build` reports 17 `declaration uses
sorry`).

## How the main theorem is assembled (`Main.lean`)

1. `exists_machine` gives a size exponent `e` such that every parameter choice `Θ` is realized by a coin machine with a
   polynomial-time transition map.
2. `exists_params e` gives parameters `Θ` for which the exactness conditions (E1)–(E4) hold at every visitable node, and
   the expected cost is polynomial (for that `e`).
3. `exact_of_conds` turns (E1)–(E4) into the SAR hypotheses. `sampler_uniform` and `sampler_cost` then give exact
   uniformity and the cost bound.
4. For `d > (n − 1)/2` the sampler complements an (n − 1 − d)-regular sample (`complAdj_regAdj`).

The order of quantifiers matters. A machine step costs a polynomial in the state length whose degree `e` depends on the
implementation. BASE nodes then cost about `8^{m(e+1)}`, so the fallback split `C_*` must be chosen after `e`.

## The algorithm, as defined (`Full/Algorithm.lean`)

- **Parameters** `FullParams`: ε, K, ηZ, δZ, B, m₁, c_p, Γ, B*, C_env, C_*. p = 3 and σ = 1/8 are fixed.
- **Exposure tree** (`Graph/Exposure.lean`), with an adaptive exposure rule.
  - A node records the exposed set `E` and the decided entries.
  - A child exposes one residual vertex `u` with a neighbourhood `S` of size `y_u`, among the residual vertices of
    positive residual degree.
- **Classification** (V.2), first rule wins:
  - BASE if `m ≤ max(m₁, 3 log₂ n)`;
  - FALLBACK if some vertex is severe or (Z2) holds. It is BASE-fallback if `C_*² m ≤ D²`, and FB-fallback otherwise;
  - HAND-OFF if `D⁸ < (6B)⁸ m`, or at the root when `d⁴ ≤ n`;
  - OUT-OF-BAND, which exposes the vertex of largest score;
  - TAME, which exposes the least residual vertex.
- **U:**
  - `N` at BASE and FALLBACK nodes;
  - `1/c_FB′` at HAND-OFF nodes;
  - `max(0, Γ·F_p·K_m)` at formula nodes. Here `F_p` is `IM.formulaF` on `K_m` at the β-model estimate `β*` (exact,
    not an approximation).
- **Formula steps** (SAR-BF):
  - Proposal: `0.95·q_{β*} + 0.05·uniform`, where `q_{β*}` is the conditional-Bernoulli law with weights `e^{β*_j}`.
  - Factory: Huber's, with constant `B̃` and slack `m⁻²/2`.
  - `B̃ = B*·3^{⌈C_env·D⌉}` if the node may have an FB-fallback child, and `B*` otherwise.
  - Base coins: `realCoin(U(c)/(q(S)U(v)B̃))`. At FB-fallback children the coin is one FB run AND
    `realCoin(1/(c_FB q(S) U(v) B̃))`, which is LEAF-COIN.
- **Terminal programs:**
  - BASE: uniform over the completions, with declared work `8^m·poly(m)`;
  - FB-fallback: FB until it succeeds;
  - HAND-OFF: one FB′ run.
- **Switching samplers** (`Graph/Switchings.lean`):
  - The configuration model, d- and l-switchings, and FB and FB′ as instances of a generic f/b-rejection sampler
    (`Sampler/Switching.lean`).
  - Their exact per-graph probability `c = σ(final)·Π y_j!` is the CPROB recursion.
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
| Exposure tree | `Graph/Exposure.lean` | `consistent_root`, `consistent_child`, `completions_partition`, `completions_eq_fill`, `complAdj_regAdj` | M3 |
| Switchings | `Graph/Switchings.lean` | `fbGraph_dist`, `fbpGraph_dist` (CPROB with FB-B, FB-L and the `Π y_j!` count), `fbGraph_mass`, `fbpGraph_mass` (termination), `cFB_nonneg`, `cFBp_nonneg`, `fb_succ` (FB-SUCC′ (a)), `fbp_succ` (FB-SUCC′ (b)) | M3 |
| [IM] | `Analysis/IM.lean` | `count_formula` (Thm 1.2), `edge_probability` (Thm 1.4) | M4 |
| Top level | `Full/Leaves.lean` | `exact_of_conds` (B4, **proved** in `Full/Exact.lean` from the M3 leaves above), `exists_params` (D9 and Part IV), `exists_machine` (F4 with A2) | M2, M3/M4, M5 |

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
