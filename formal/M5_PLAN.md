# M5: the implementation leaf `exists_machine`

`exists_machine` (`Full/Leaves.lean`) is the last `sorry`. Its statement: one `CoinMachine` per parameter choice `Θ`.
- Its transition map is computable by a CSLib multi-tape TM in polynomial time and space.
- It `Realizes` `Θ.sampler n d`: the same output law, and expected cost at most `poly(n) · (P.cost e + 1)`.

The sampler is a mathematical `Rand` program. It branches on, and flips coins with, real numbers: `U = Γ F_p K_m`,
`β*`, the weights `e^{β*_j}` in `condBernoulli`, and the coin biases `U(c)/(q(S) U(v) B̃)`. So M5 has to deliver:
1. TM engineering.
2. An implementation of every node program.
3. Certified arbitrary-precision numerics for every real number that reaches `realCoin`.

## Interface (three independent layers)
1. **Bridge (A2, pure semantics).**
   - A *step program* is `next : Bits → Bool → Bits ⊕ Bits`: from a state and one fair coin, either the next state or
     the halting output.
   - Run as the coin machine `M.step (b :: s) = encode (next s b)`, its output law and expected cost equal those of the
     `Rand` program `iter s₀ (fun s => work c(|s|) >>= coin >>= pure ∘ next s)`.
   - This needs no Turing machines.
2. **Polynomial time (F1, F2).**
   - `PolyTime f` means: some CSLib TM computes `f : Bits → Bits` in polynomial time and space.
   - It is closed under composition, pairing, conditionals and bounded iteration.
   - It contains list and bit operations (CSLib), and binary `+ − × divmod` and comparison on `ℕ`, `ℤ`, `ℚ`.
   - Then `PolyTime (encode ∘ next)` gives the TM clause of `exists_machine`.
3. **Implementation (F3, F4).**
   - A step program for SAR-FULL, written as ordinary Lean functions on structured states with encodings.
   - Each function is shown `PolyTime` by the closure lemmas.
   - Its `iter` program is shown equal in law to `Θ.sampler n d`, with cost at most `poly(n)` times the cost of the
     sampler, using the `Rand` calculus already in `Prob/`.
   - Real coins use interval comparison: draw fair bits of `U` until its dyadic interval separates from a certified
     enclosure of `x`. This has the law of `realCoin x`, with cost `O(Σ_k 2^{−k} poly(m, k))`.
   - The certified numerics produce enclosures of width `2^{−k}` in time `poly(m, k)` for: `β*` (contraction or
     Newton iteration, with the QINV bounds), `e^x`, `λ_jk`, `|Q_w|^{−1/2}` (rational elimination plus perturbation
     bounds), the Wick sums for the cumulants of `R_{ℓ₀}`, and the exponential of the cumulant sum.

## Order of work
1. The bridge, stated with `sorry` and then proved.
2. The `PolyTime` calculus:
   - TM composition through CSLib's `inputFromTape`;
   - encodings;
   - binary arithmetic.
3. Implementation of the node programs in increasing difficulty:
   - Bernoulli, uniform and geometric coins;
   - Huber's factory;
   - BASE counting;
   - FB/FB′ switching runs;
   - formula nodes with the numerics.
4. Assembly into `exists_machine`.

## Scale
Likely tens of thousands of lines (PLAN.md risk R3), the largest remaining part of the project.

## Architecture as built (updated)
Layers, each a refinement of the one below through `ACode` (law through an abstraction map, cost domination):
- **L0 registers** (`Machine/RM/Core … Level0`): bit-sliced registers `Fin r → ℕ`. The micro-ops are copy, zero,
  add, sub, shift and coin; the tests are `<`, `= 0` and odd. A coin-machine step is two subsequential transducers, so
  it is TM-computable in linear time (`machine_computable`). `code_machine` turns any structured `Code` into a
  coin machine with its law and cost.
- **Composition** (`Abs`, `Det`, `DetA`, `Loop`, `LawCost`): abstract programs `ACode`, deterministic programs `DetA`
  with ranked loops, and `Sim` (law through a map, cost domination), closed under bind and iteration.
- **LS symbol stacks** (`Lift`, `Stack`): each register holds a stack over `{0, 1, sep}` (base-4 digits 2, 3, 1).
  Push, pop and coin-push are two micro-ops each; tests read the two low bits.
- **LV value-stack VM**: register 0 holds a stack of bit-string items. The other registers are scratch. Primitives
  are item operations (push constant, drop, dup, swap, pick, append, reverse, cons/tail bit) and tests on the top bit.
  Every primitive costs at most `vK(size)`, so a program costs at most (#steps) × vK(max size).
- **Typed layer**: encodings of ℕ, ℤ, ℚ, pairs and lists into items. `Impl f N S`: the function `f` runs in `N`
  steps and `S` extra space, with closure lemmas, so algorithms are ordinary Lean functions.
- **Top level**: an `ACode` over the VM, mirroring `Θ.sampler` with `Sim` (bind ↦ seq, iter ↦ loop, real coins by
  certified enclosures).
`exists_machine` will be restated for parameter choices satisfying the design conditions (the ones `exists_params`
produces), since certified numerics for `β*` need tameness at the visited formula nodes.

## Status (current)
Proven (no `sorry`):
- **VM arithmetic** (`VMNat`, `VMNat2`): canonical `+ − × divmod <` on bit-string items, with step and space bounds.
- **Assembly** (`Assemble`, `NAssemble`): the input phase (raw input bits to the VM state `[bits x]`) and the output
  phase (top item to raw output register 2), both at level 0. `vm_machine` / `vm_machineN`: a VM (resp. N-level)
  program that `Sim`s `P` from the input state gives a coin machine realizing `P`. The overhead is `κ` × (input and
  output phases + the `Sim` constant).
- **N level** (`NCode`): programs over `k` natural-number variables kept on the VM stack (variable 0 on top). The
  three-address operations `:= c`, `:= ν j`, `+ − × / % <` and coin cost `nK (nA k c) (nsz ν)`. The test is
  `ν 0 ≠ 0`.
- **Loops** (`NSim`): `Sim.loopA` — a test-first loop entered with the test true simulates `iter s body` through
  delayed iterations.
- **LOOP programs** (`NLoop`): deterministic programs over `a` natural variables (assignments of `+ − × / % <`
  expressions, conditionals, counted loops) with a total Lean semantics `LS.exec`. The compiler places the variables
  in registers via an injection and uses the registers above them as scratch; `LS.code_det`: on clean states the code
  computes `exec`, at cost at most `steps · opc k B` for values of at most `B` bits.
- **Random LOOP programs** (`NRand`): coins, conditionals and while loops over LOOP blocks. `RS.den` is the meaning as
  a `Rand` program over the variables (each compiled operation declares its cost as `work c 0`); `RS.ref`: the
  compiled code refines it (same law through `put ρ 0`, cost at most).
- **Bridge** (`NBridge`): `vmProg_sim` turns a `Sim` of `RS.den` against a target into the N-level `Sim` from
  `nInit` that `vm_machineN` needs.
- `exists_machine` (`Full/MachineTop`): derived from the single leaf `rs_sampler`, which asks for one random LOOP
  program whose meaning `Sim`s `Θ.sampler n d` from the input number, with polynomial overhead in `n + d` and
  polynomially bounded variables at exit. It is a statement about `Rand` programs only.

### Component pattern (RS level)
Each random primitive of `Θ.sampler` gets a random LOOP program over its own variables, embedded by renaming
(`RS.den_rename`), and an `Impl` statement against the `Rand` program it replaces:
- the law is proved compositionally with law-only implementations (`Impl … ⊤`), from the laws of sub-components;
- the cost is bounded block by block (`NCost`, `NBound`, `NLoopCost`), and absorbed into the replaced program's
  declared work with the scaling bounds of `NPoly` (`opc k B ≤ opc k 0 (B + 1)^53`), which needs `e ≥ 54`;
- where the implementation's structure differs from the replaced program (e.g. unnormalized fractions), the
  component first implements a *twin* with its own structure, and a `Rand`-level lemma relates the twin to the
  replaced program (`Impl.trans_law`: same law, cost within a constant).

Done: bit drawing (`RSBits`), bit length (`RSSize`), Bernoulli `N/D` (`RSBern`: `bernRS_bernoulli`), uniform index
below `D` and `Rand.uniform s` through an indexing of `s` (`RSUnif`: `unifRS_uniform`).

**Ambient size (design note).** Every machine operation costs a polynomial in the size of the *whole* state (the
L0 coin machine scans the full tape each step), so a component's constant has the form `K⁰ · (b₀ + 1)^c`, where `b₀`
bounds the variables outside the component (e.g. `KR k b₀`). Two ways to pay for `b₀` inside a loop whose live
variables grow:
- *absolute costs*: components whose expected cost is a fixed-degree polynomial in their parameter sizes (Bernoulli,
  uniform, geometric with bias `≥ 1/2`) are used through that polynomial (e.g. `bernRS_cost_abs`); a product
  `(b₀ + 1)^c · poly(L)` is then at most `(b₀ + 1)^{2c} + poly(L)^2`, paid by the enclosing round's declared work
  once `e` is large (`RSPow`, `RSGeom`);
- *inflation*: where a sub-program's cost is not a fixed polynomial (Huber's base coin), the algorithm declares the
  surrounding size: `Rand.inflate a p` (`Prob/Inflate`) raises every declared size of `p` by `a`, keeps the law, and
  costs at least `(a + 1)^c · cost_{e−c}(p)`. Huber's walk inflates its base coin and geometric draw by
  `sz + log₂ max(i, ⌈k⌉)`, and each phase its coin `R` by the phase size (`Factory`); `huber_cost` keeps its
  statement. The position `i` is in the inflation because a phase can start above `k` (the previous walk's overshoot
  `i − 1 + G`), and the machine holds `i` while it runs the base coin: that costs poly(size i) × base cost, a
  product the declared work alone (`work (sz + log₂ i)`) cannot pay. Inside a walk `i < k`, so the amount is the old
  `sz + log₂ ⌈k⌉`; only a phase's first step changes, which puts its base and geometric cost into the phase's
  `i`-coefficient (`phaseAlphaB`); the per-phase constant `γ_t ≤ 10⁶ (b+1) 2^t M_t³` absorbs it. Likewise the
  coin `R ~ Bernoulli(q^{i'})` is inflated by `s.size + log₂ i'`: the machine keeps the exit position `i'` (the next
  phase's start) while it flips the `i'` coins. Bounding the inflated coin directly (`inflate_bernoulliPow_cost`,
  each round paying `(a + log₂ r + 1)^e` and the inflated `Bernoulli(q)`) keeps the phase cost linear in
  `(log₂ i + 2)^e`.
Loops whose result stays in the state pay the final test in the exiting round (`RS.loop_cost_le_x`), in expectation
over the round when the exit state's size is random (`RS.loop_cost_le_xi`, which also allows a state invariant).

Done since: `Bernoulli(q^i)` (`RSPow`), geometric draws (`RSGeom`), Euclid's algorithm (`RSGcd`), Huber's walk step
(`RSHuberWalk`, `RSWalkCost`) and walk loop (`RSHuberLoop`: `walkRS_impl`, from any position).

Done since: Huber's phase (`RSHuberPhase`, `RSHuberPhaseCost`: `phaseStep_impl`), the phase loop and the first
phase (`RSHuber`: `huberLoop_impl` from any state with `C ≥ 2, ε > 0, k > 0`; `huber_impl` for reduced inputs with
`2 ≤ C`, `0 < ε ≤ 0.644`, so `ε₀ = ε`; the sampler's slack is `1/(2m²) ≤ 1/2`).

**Real coins (design).** `realCoin x c` now declares `work c c` before its comparison loop (`realCoin0`): a machine
must approximate `x` once even to find `x ≤ 0` or `x ≥ 1` (law and `realCoin_cost` unchanged; `realCoin_cost_ge`).
The machine flips the twin `approxCoin A c` (`Prob/ApproxCoin`): a lazy comparison of a uniform real with integers
`A k` within `1` of `2^k x` (at most two prefixes per level stay undecided). `approxCoin_dist_eq`: same law as
`realCoin x c`; `approxCoin_cost_le_realCoin`: cost within `8 Σ_j 2^{−j}(j + 1)^e` of it, whatever the
approximations. So every real coin reduces to a deterministic program computing `A k` in `poly(c + k)`.
On the machine (`RSApprox`): `apxCoinRS apx` (seven registers next to the data region) implements `approxCoin`
(`apxCoinRS_impl`) and hence `realCoin x c` (`apxCoinRS_realCoin`), given a program `apx` that implements the round's
declared work `work c (c + k)` while writing `A k` (with `|A k| < 2^{c + k + 1}` and `c ≥ 1`).

SAR-BF on the machine (`RSSarbf`): `bcRS` (draw `i`, flip `coinFor i`, clear) implements the base coin
`q >>= coinFor`; `accRS` the acceptance stage `Rand.loop (accBody q coinFor)`; `sarbfRS` (Huber over `bcRS`, then
`accRS` on heads) implements `sarbfStep q coinFor B̃ ε` (`sarbfRS_impl`), given machine implementations of the
proposal and of the coins as families over the ambient bit bound.

Next: the node data and the node programs (proposal: `bernRS`, `condBernoulli`, uniform neighbourhoods; coins; BASE
counting; switching samplers); the numerics producing `A k` for the coins; the attempt and sampler loops.

**Top level (done).** `rs_sampler` is proved (`Full/RSTop*`, `Full/MachineTop`): input parsing, the sampler loop
around the attempt loop around a node body, and the output complement; it takes the exactness conditions from
`exists_params` (`ExactAll`), so the machine works at visited nodes with `U > 0` only. The node body classifies the
node (type code in a scratch register) and dispatches to four parts (`Full/RSNode`, `nodeSpec_of_parts`).

Remaining leaves (`Full/NodeLeaves`), each for every large enough scratch width and every `e ≥ 60`:
1. ~~`cls_leaf`~~ (proved: `Full/ClsMath`, `Full/ClsProg`, `Full/ClsLeaf`, `Full/ClsCost`).
2. `fb_leaf`: FB runs until success at FB-fallback nodes. Needs: pairings on the machine, a uniform pairing (twin of
   `Rand.uniform pairings`), strata, uniform slots (rejection), d-switchings, the exact inverse count `bcount` as a
   count of inverse tuples at the new pairing (bijection with `Graph/Inverse`'s tuples), the rational coin
   `b̲/b` (`bernRS`), `graphOf` and `fill`.
3. `handoff_leaf`: one FB′ run (adds l-switchings).
4. `base_leaf`: uniform completion by exact counting (Lemma BASE: recursion over degree multisets with a memo table,
   `8^m poly(m)`), within `baseWork`.
5. `formula_leaf`: one SAR-BF step (proposal, base coins, Huber's factory, acceptance): the generic `sarbfRS_impl` with
   machine proposals (`bernRS`, conditional Bernoulli, uniform neighbourhoods) and coins (`apxCoinRS` with certified
   approximations of `U(c)/(q U(v) B̃)`: `β*`, `exp`, `esymm`, `F_p`, `K_m`, counts at BASE children, `c_FB`).

Cost principle: an `Impl` constant may be any polynomial in `n`, so a part whose machine cost per attempt step is
polynomial in `n` needs no comparison with the declared work; only BASE (exponential in `m`) and the loops (FB until
success, Huber's walk) use the declared costs.

Old leaf tree (before the top-level assembly), for reference:
Remaining leaf tree under `rs_sampler` (all at the level of `Rand` programs over LOOP variables):
1. Parse `n, d` from the input number; complement handling (`n ≤ 2d`); output in variable 0. Deterministic, paid by
   the `Sim` constant.
2. The sampler loop (`Rand.loop (attempt …)`) and the attempt loop over nodes: `Sim.loopA` twice, given (3)–(4).
3. Node data: `RegNode n` = (exposed set `E`, decided entries `A`) as two naturals; the residual degrees, `m`, and the
   classification `nodeType` (exact rational comparisons) as deterministic programs.
4. Node programs:
   - `termProg`: BASE (`uniform (completions)` via DP counting and unranking within `baseWork`), FB-fallback (loop
     over `fbGraph`), HAND-OFF (`fbpGraph`).
   - `stepProg`: Huber's factory over base coins (`proposal`, `coinFor`).
5. Coins: rational `bernoulli`, `bits`/`uniform`, `bernoulliPow`, `realCoin x` by enclosures of `x` (law
   `Bernoulli(clamp x)`, lazy comparison), and `condBernoulli` with weights `e^{β*}`.
6. Certified numerics: enclosures of `β*` (Newton with QINV bounds), `exp`, `log`, `π`, `F_p` (cumulants by Wick
   sums), `esymm`, `Kfac`, and exact counts `N(c)`, `c_FB`, `c_FB′`.

The main statement now assumes `0 < n` (the user's choice; at `n = 0` it was false, since the input length `d + 1`
is unbounded in `n`). `exists_machine` (`Full/MachineTop`) has overhead `k(n + d)`, and `Main.lean` bounds it by
`k(2n)` using `d < n`.
