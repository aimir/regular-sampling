# Plan for `ibound` ([IM] Corollary `Ibound`, §4.3)

Statement: `Analysis/IMProof/Near0.lean`, `ibound`. A tile `(J, lo, hi, w)` has:
- `w` supported on `J`, with `|w_j| > ρ/(9κ²)` on `J` and `Σ_J w_j² ≤ 2m^{−σ+ε}/Λ`;
- the cuboid `Π_{j∉J}[lo_j, hi_j]` between `[−ρ/3, ρ/3]` and `[−4ρ/3, 4ρ/3]`;
- `w` within `ρ/3` of the cell `B`.

The goal is `‖∫_{cuboid} F_β(T(w + y)) dy‖ ≤ C′e^{−c|J|m^ε}·|det T|^{−1}‖J₀‖`. Note that `|det T|^{−1}J₀ = ∫_{U(ρ)} F_β(Tφ)dφ`.

## Why no shortcut works (checked)
- `|J₀|` carries an oscillation factor `|exp(Σκ_r/r!)|`. Its real part can be `−Θ(1/Λ)`, from the variance of the
  imaginary cubic term. So `|J₀| ≪ ∫_{U(ρ)}|F|` is possible.
- Any bound through `|F|` loses `e^{Θ(1/Λ)} = e^{Θ(m^{1−σ})}`. The tile gain is only `e^{−c|J|m^{2ε}}`.
- Enlarging the inner box works only for `σ > 3/4`.

## Case split (notes/im_explicit.md, Step 5a)
1. **Dense, `Λ ≥ B m^{−ε}`.** `IMCore` then holds with `σ′ = 1 − ε`, so `J0_lower_sharp` (ThirdCut) gives
   `|J₀| ≥ ∫gw·e^{−K m^{ε}}`. The crude route works, as in `thirdcut`:
   - pointwise (`norm_Fbeta_le_third`-style): edges `J`–`J^c` give `e^{−cΛm Σ_J θ_j²} ≤ e^{−c|J|m^{2ε}}`;
   - `quartic_bound` with the sub-host Gaussian, which loses `e^{K/Λ} ≤ e^{Km^ε}`;
   - `gauss_compare` (Fischer) gives `C^{|J|}(Λm)^{|J|/2}`;
   - change of variables `y ↦ θ_{J^c}`, via the Jacobi complementary minor
     `det T_{J^cJ^c}/det T = det (T^{−1})_{JJ} ≤ (2u)^{|J|}`.
   - Because `|J| ≥ 1`, the loss `e^{Km^ε}` is absorbed by `e^{−c|J|m^{2ε}/2}`.
   - **Caveat (found while starting).** `J0_lower_sharp` is stated for a fixed `σ`, with constants depending on `σ`.
     Re-instantiating at `σ′ = 1 − ε` is circular (ε₀ depends on σ′). Two ways out:
     - (D1) Prove the `Λ`-form `|J₀| ≥ ∫gw·e^{−K/Λ − 1}`. Rework `better` with explicit `Λ`: every term
       `n^{r+1}ΠC_{ℓ_i}` is `O(1/Λ)`. Then in the dense case `1/Λ ≤ m^ε/B`.
     - (D2) Restructure `near0_proof` so the dense case uses no tiles ([IM] Corollary BL). This needs explicit ε₀.
     D1 looks simpler. Work in `φ`-coordinates to avoid Jacobians: for `e ⊆ J^c`,
     `Σ_{e ⊆ J^c} w_e u_e² ≥ τ|y|²(1 − O(|J|/m))`, because `uᵀQu = τ|y|²`.
   - Done: `IBoundDense.lean`, `J0_lower_gen`. It is quantified as `∀ K ∃ ε₀ ∀ σ′ ∃ Kc ∀ ε ≤ ε₀`, so σ′ = 1 − ε can be
     chosen after ε. This settles the J₀ side of D1.
   - **Second caveat (tile side).** The pointwise crossing bound fails in `y`-coordinates. For `j ∈ J`,
     `θ_j = z_j + u_j` with `u_j = Σ_{l∉J}T_jl y_l`, which is `O(Kρ)` in the worst case, while `|z_j| ≥ t_min ρ/(9κ²)`
     only. On average `u_j` is `O(Kρ/√m)`.
     - Fix: split `y` into good (`|u_j| ≤ |z_j|/2` for all `j ∈ J`) and bad. On good, use the crossing bound. On bad,
       use the Gaussian tail of the linear forms `u_j` under the `|F|`-weight (variance `O(K²/(mτ))`). The weight
       carries the quartic loss `e^{K/Λ} ≤ e^{Km^ε}`.
     - The λ̃-factorization is not usable in the dense case: `1 + λ(e^{iζ} − 1)` can vanish (λ = ½, ζ = π).
   - Done: `IBoundFactor.lean`: `lamTil`, `edge_factor`, `Fbeta_add` (the factorization), `norm_Fbeta_le_cross`
     (crossing edges alone).
2. **Sparse, `Λ < B m^{−ε}`.** Then `λ_jk ≤ ¼` for large `m`. Follow [IM]:
   - **LT** (`λ̃`): `λ̃ = λe^{iζ}/(1 + λ(e^{iζ} − 1))`, and
     `1 + λ(e^{i(ζ+x)} − 1) = (1 + λ(e^{iζ} − 1))(1 + λ̃(e^{ix} − 1))`.
     Bounds: `|λ̃| ≤ 2λ`, `|c_ℓ(λ̃)| ≤ 25λ`, `|c_ℓ(λ̃) − c_ℓ(λ)| ≤ 25(ℓ + 1)λ|ζ|`.
   - **Factorization**: `F(T(w + y)) = P(w)·F̃(y)`, with `z := Tw` and `P(w) = Π_e(1 + λ_e(e^{iz_e} − 1))e^{−i d·z}`.
   - **Product bound** (`boring_a`, `GoodPlaces`/`GoodT` facts): `|P(w)| ≤ e^{−c|J|m^{2ε}}`.
     For `j ∈ J`: `|z_j| ≥ ρ₀/u`, `|z_j| ≤ π + O(ρ)` (from near-`B`), and `|z_k| ≤ uS₁/m` for `k ∉ J`.
   - **Expansion of the tile**:
     `∫_{cuboid} F̃ = (2π/τ)^{(m−|J|)/2}·(prob. factor)·E e^{f(X̊)}`, where `X̊` adds Gaussian dummies on `J`.
     Then the daughter theorem plus truncation give `|E e^{f(X̊)}| ≤ 2|exp(Σ_{r≤r₁}κ_r(f̃_{ℓ₁}(X))/r!)|`.
     This needs the `applydaughter`/`truncatedsum` pipeline for the edge function
     `φ(μ, λ, u) = log(1 + μ(e^{iu} − 1)) − iλu + λ(1 − λ)u²/2`, with `μ = λ̃` and linear map `U = T·P_{J^c}`.
     (`R` itself is the case `μ = λ`, `U = T`.)
   - **Cumulant comparison** `|Σ_r(κ_r(f̃) − κ_r(R))/r!| ≤ K|J|m^ε` ([IM] `cumdifference`):
     - Generalize `pairPoly` to arbitrary linear forms per pair (`linPairPoly`, forms `b_p`). `kappaPoly_expand`
       already goes through `jk_eq_ConnW` with arbitrary forms.
     - Generalize `maxcumcor`/`cumdiff_coef` to a hypothesis `|covL(S, b_p, b_q)| ≤ A·gK(p, q)`.
     - **New: `cumdiff_cov`.** Same coefficients, forms `b` vs `b̃ = b·P_{J^c}`. Telescope the products of
       covariances. The difference factor satisfies:
       - `O(1)` if `p, q` share a vertex in `J`;
       - `O(1/m)` if they touch `J` otherwise;
       - `O(|J|/m²)` else.
       Symmetrize over relabelings (all other bounds are invariant): the average is `≤ A·gK·O(|J|/m)`, so the
       difference is `≤ O(|J|/m)·(maxcumcor bound)`.
     - Coefficient changes `c_ℓ(λ̃) − c_ℓ(λ)` go through `cumdiff_coef` (μ_ℓ from LT(d) and `S₁ ≤ |J|^{1/2}…`).
   - **Assembly**:
     `|tile| ≤ |P(w)|·(2π/τ)^{−|J|/2}·2·e^{K|J|m^ε}·|E e^{R(TX̂)}|·…`, and inbox gives
     `|det T|^{−1}|J₀| = (2π/τ)^{m/2}P(X ∈ U)·|E e^{R(TX̂)}|`.

## `cumdiff_cov`, in detail (checked against `Cumulants.lean`/`CumBound.lean`)
- `kappaPoly_expand` gives `κ_r = Σ_α Πcoef·ConnW(cov)` with `ConnW = Σ_{σ ∈ connPairs} pw(cov)(σ)`. `pw` is a
  product over the pairs of σ.
- Telescoping (`norm_prod_sub_prod_le` already exists): `pw(c) − pw(c′)` is a sum over marked pairs, with
  `c` before and `c′` after the mark.
- Bound every unmarked factor by `A·gK`, and the marked factor `|cov − cov′|(p, q)` by `A·gK(p, q)·η(p, q)`, where
  `η ≤ Σ_{v ∈ p ∪ q} 1[v ∈ J] + |J|/n`.
- Bound the coefficients by the relabeling-invariant `U(p) = (n if p₁ = p₂ else 1)·Cval`. The summand `G(f)·η(f)` is
  then invariant except for `η`. Average over `π ∈ Perm(Fin n)`: `(1/n!)Σ_π 1[π v ∈ J] = |J|/n`. So the sum is
  `≤ (C|J|/n)·Σ_f G(f)`.
- Finish with `conn_sum_bound` and `cv := A·gK` (pointwise `|cv| ≤ A·gK`).
- Linear forms: `conn_sum_bound` is already abstract in `cv`. `kappaPoly_expand` goes through `jk_eq_ConnW` with
  arbitrary forms `b`. Only `covL_le` (CovBounds) is specific to `bvec`. Replace it by the hypothesis
  `‖covL S (b p) (b q)‖ ≤ A·gK p q`. Use the base Gaussian `X ~ N(0, I/τ)` (PosDef), with forms
  `b_p = τ^{1/2}(t_j + t_k)` for `R` and `b̃_p = b_p·P_{J^c}` for `f`.

## Order of work
1. LT, factorization, product bound (small, independent).
2. Dense case (reuses ThirdCut).
3. `linPairPoly` generalization of the cumulant bounds, then `cumdiff_cov`.
4. The f-pipeline (daughter + truncation) for `φ(μ, λ, ·)` and `U`.
5. Assembly of the sparse case; then `ibound`.
