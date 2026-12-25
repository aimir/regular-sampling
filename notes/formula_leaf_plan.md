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
