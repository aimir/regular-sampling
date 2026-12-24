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
