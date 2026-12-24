# `daughterthm` (Isaev, arXiv:2508.16952, Theorem 1.2): proof and file map

**Status: proved** (`Analysis/IMProof/Daughter.lean`, `daughterthm := daughter_proof …`), with no `sorry`.

Sources:
- M. Isaev, *A tail bound for cumulant series for complex functions of independent random variables*,
  [arXiv:2508.16952](https://arxiv.org/abs/2508.16952), §3 (decompositions).
- M. Isaev, B. D. McKay, R.-R. Zhang, *Cumulant expansion for counting Eulerian orientations*, JCTB 172 (2025),
  [arXiv:2309.15473](https://arxiv.org/abs/2309.15473), §6 (Lemmas 6.1–6.7, which the first paper reuses).

## Statement proved
Let `X` have independent components with laws `μ_i` carried by `S_i`. Let `g` be measurable and bounded on `Π S_i`, with
`|Σ_{W⊆V} (−1)^{|W|} g(x ▷_W y)| ≤ Δ_V` and `Σ_{|V|=t, V∋j} Δ_V ≤ Δ̂_t`. Assume
`Σ_{t=1}^n 12^t Δ̂_t ≤ α ≤ 1/100` and `s ≥ 1`. Then

`E e^{g(X)} = (1 + K) exp(Σ_{r≤s} κ_r(g(X))/r!)`, with `|K| ≤ e^{n(16α)^{s+1}} − 1 ≤ e^{n(100α)^{s+1}} − 1`.

[IM] verifies the hypothesis in `alpha_check`/`gen_alpha_arith` through `alpha_sum12_le`.

## Problems found in the sources, and how the formal proof avoids them
1. **`(1+δ)^n` for complex `f`.** Theorem `T:decompositions` only proves
   `|E e^{f − Σκ_r/r!} − 1| ≤ e^{n(100α)^{s+1}} − 1`. The step "so this is `(1+δ)^n` with
   `|δ| ≤ e^{(100α)^{s+1}} − 1`" fails. Take `w = −1`: it meets the first bound once `e^{nc} ≥ 2`, yet every `n`-th
   root of `−1` has `|δ| ≥ |e^{iπ/n} − 1| ≈ π/n`. We state the `(1 + K)` form, which is what [IM] uses.
2. **Cauchy integral in Lemma `l:cumulants` ([eulerian] Lemma 6.7).** The contour `|z| = 1/(80α)` gives
   `|F(1)| ≲ 0.1 (80α)^m`, not `(100α)^{m+1}`. We bound the tail with majorants and partial sums instead
   (`DMaj.lean`, `DMain.tail_bound`).
3. **Mixed levels in Lemma `l:d-cumulant1`.** That lemma sums the `Δ_{V₁ ∋ i,k}(κ^{≥k+1})` over `k`, which are
   quantities at different levels, while the induction controls one level at a time. We induct instead on the mixed
   quantity `Z_b(i) = Σ_{j'} Σ_{A ⊆ [0,j')} [i ∈ A ∪ {j'}] Γ_{A∪{j'}}(κ_{j'+1,b})` (`DBounds.lean`).

## The formal route
- **Decompositions** are stored by their partial sums `Π(U) = Σ_{V⊆U} π(V)`.
  - They are families `X U x` that are measurable, bounded and local, forming a ℂ-subalgebra with pointwise
    operations (`DAlg`).
  - The norm is `‖X‖_γ = Σ_V e^{γ|V|} sup_x |mob X V x|` (`DNorm`). It is submultiplicative.
  - `E^k` contracts the norm and gains `e^{−γ}` on `k`-restricted families.
  - The split into `k`-free and `k`-restricted parts is additive (`DNorm2`).
- **`Γ_W(X)`** is `Σ_U e^{γ|U|} sup_{x,y} |dc X W U x y|`, with the doubled Möbius coefficient `dc` (`DGamma`).
  - Leibniz: `Γ_W(XY) ≤ Σ_{W₁∪W₂=W} Γ_{W₁}(X) Γ_{W₂}(Y)`.
  - For `k ∉ W`: `Γ_W(E^kX) ≤ Γ_W(X)` and `Γ_W(X − E^kX) ≤ Γ_{W∪{k}}(X)`.
- **Levels** (`DLevels`).
  - `kap n = P z` and `kap k = E^k kap(k+1) + log E^k exp(kap(k+1) − E^k kap(k+1))`, as power series
    (`DExp`: `pexp`, `plog`).
  - `exp(kap j) = E^{[j,n)} exp(P z)`, and `E^j exp(kap(j+1) − kap j) = 1`.
- **Majorants** (`DMaj`, `DTfun`).
  - The partial evaluations `ev_B x = Σ_{q≤B} R^q T(x_q)` use the level functionals `T_L = Σ_{W⊆L} Γ_W` and
    `T_{L,i}`.
  - They bound `δ = log E e^h`: `ev_B δ ≤ μ/(1−μ)` and `ev^i_B δ ≤ (e^y−1) y_i/(1−μ)`, where `y = ev_{B−1} h`.
- **Scalar induction** (`DBounds2`): `Σ_{b≤B} R^b Z_b(i) ≤ 1/4` for all `B`, with `R = 1/(4a)` and `a = 2α`.
- **Increments and tail** (`DIncr`, `DMain`).
  - `Σ_{r≤B} R^r ‖d_r‖ ≤ 1/3` and `‖d_1‖ ≤ Γ_{{j}}(P)`, so `Σ_{r≤s} ‖d_r‖ ≤ a`.
  - `‖E^j e^{d} − 1‖ ≤ 2(4a)^{s+1}` (`hasSum_pexp_poly` evaluates `exp` at `z = 1`).
  - The λ-induction gives `‖λ_0‖ ≤ e^{n(8a)^{s+1}} − 1` (`lam_zero_bound`).
- **Hoeffding decomposition and identification** (`DMeasure`, `DHoeff`, `DHoeff2`, `DCumId`, `DAbstract`).
  - `Π_f(U) = E^{U^c} f` satisfies `|dc Π_f W U| ≤ Δ_{U∪W}`, hence
    `Σ_{W∋i} Γ_W(Π_f) ≤ Σ_t (4e^a)^t Δ̂_t ≤ α = a/2`.
  - `log Σ μ_q z^q/q! = Σ κ_r z^r/r!` (`plog_moments`).
  - `E^{[0,n)} X(∅) = ∫ X([n])`.
- **Transfer** (`DaughterProof`): from `ℝ^n` with supports `S_i` to the product of the subtypes `S_i`. The case
  `α = 0` is a limit.
