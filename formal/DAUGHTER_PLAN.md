# Plan for `daughterthm` (Isaev, arXiv:2508.16952, Theorem 1.2)

Sources: M. Isaev, *A tail bound for cumulant series for complex functions of independent random variables*,
[arXiv:2508.16952](https://arxiv.org/abs/2508.16952) (§3, decompositions); M. Isaev, B. D. McKay, R.-R. Zhang,
*Cumulant expansion for counting Eulerian orientations*, JCTB 172 (2025),
[arXiv:2309.15473](https://arxiv.org/abs/2309.15473) (§6, Lemmas 6.1–6.7, which the first paper reuses).

## Problems found in the sources (and how the formal proof avoids them)
1. **`(1+δ)^n` (complex case).** For complex `f`, Theorem `T:decompositions` only proves
   `|E e^{f − Σκ_r/r!} − 1| ≤ e^{n(100α)^{m+1}} − 1`. The step "this implies `(1+δ)^n` with
   `|δ| ≤ e^{(100α)^{m+1}} − 1`" fails: `w = −1` satisfies the first bound once `e^{nc} ≥ 2`, and any `n`-th root of
   `−1` has `|δ| ≥ |e^{iπ/n} − 1| ≈ π/n`. `daughterthm` now states `E e^g = (1 + K) exp(Σ_{r≤s} κ_r/r!)` with
   `|K| ≤ e^{n(Cα)^{s+1}} − 1`, which is what [IM] uses (`applydaughter`, `genbox` were adapted).
2. **Cauchy integral in Lemma `l:cumulants` ([eulerian] Lemma 6.7).** With the contour `|z| = 1/(80α)`, the estimate
   gives `|F(1)| ≤ max|F/(z−1)|·(80α)^m ≈ 0.1(80α)^m`, not `(100α)^{m+1}` (for small `α` the latter is smaller).
   Fix: the coefficients `a_k` of `F` vanish for `1 ≤ k ≤ m`, and each `a_k` (`k > m`) is a sum of products of the
   `d_r` (`r ≤ m`) of total degree `k`, so `Σ_{k>m} ‖a_k‖ ≤ Σ_{k>m} [z^k] exp(Σ_r ‖d_r‖ z^r) = O(α^{m+1})`.
3. **Mixed levels in Lemma `l:d-cumulant1`.** The step
   `Σ_k Σ_{V₁ ∋ i,k} Δ_{V₁}(κ^{≥k+1}) ≤ ℏ(v₁+1, ·)` sums over `k` quantities at different levels, while the induction
   hypothesis bounds `S_v(κ^{≥j+1})` one level at a time. Fix: induct on the mixed quantity
   `M_W(r) = Γ_W(κ_r^{≥ max W + 1})`; each set `Y = V₁ ∪ {k}` is then counted once, with `k = max Y`.

## Formal route (deviates from the papers; no set partitions, no joint cumulants)
Notation: `κ̃_r = κ_r/r!` (normalized cumulants). Ordinary generating functions in `z` with these coefficients.

* **Exp/Log of sequences.** `Exp x` (`s·E_s = Σ_t t x_t E_{s−t}`, `E_0 = 1`) and `Log m` (the inverse recursion).
  `Exp (x + y) = Exp x ⋆ Exp y` (Cauchy product), `Exp (Log m) = m`, `Log (Exp x) = x`. Normalized cumulants are
  `Log` of normalized moments; `cumulant μ r / r! = Log (μ/·!) r`.
* **Decompositions (ζ-picture).** `Π : Finset (Fin n) → (Ω → ℂ)` with pointwise ring operations; `f_Π = Π univ`;
  Möbius coefficients `c Π V = Σ_{W⊆V} (−1)^{|V∖W|} Π W`; norm `N_γ Π = Σ_V e^{γ|V|} sup |c Π V|`
  (submultiplicative since `c(ΠΩ)V = Σ_{V₁∪V₂=V} cΠV₁·cΩV₂`); `E^k Π U = E_k[Π (insert k U)]`;
  `R^W_y Π U x = Π (U ∪ W) (W.piecewise y x)`; `∂^V_y = Σ_{W⊆V} (−1)^{|W|} R^W_y`; `Γ_V Π = sup_y N_γ(∂^V_y Π)`.
  Hoeffding decomposition: `Π_f U = E^{U^c} f`.
* **Levels.** `κ̃^{(k)} = Log` of the moments `E^{≥k}(Π^s)/s!` (`E^{≥n} = id`). The increment
  `δ^{(k)} = κ̃^{(k)} − E^k κ̃^{(k+1)}` satisfies `Exp δ^{(k)} = E^k[Exp h]` with `h = (I − E^k) κ̃^{(k+1)}`.
* **Majorants.** For level `k` and point `i`: `T(X) = Σ_{V⊆[0,k)} Γ_V X`, `T_i(X) = Σ_{V⊆[0,k), V∋i} Γ_V X`, as a dual
  number `T + εT_i` (submultiplicative). Then `T + εT_i` of `δ^{(k)}_r` is `≤ Σ_{p≥2} φ_p [z^r] Y^p` with
  `Y_b = T(shift_k κ̃^{(k+1)}_b) + ε T_i(shift_k κ̃^{(k+1)}_b)` and `p φ_p ≤ (3/2)^p`
  (`−log(1 − (e^Y − 1 − Y))` majorized by comparing `z d/dz` recursions).
* **Scalar recursion.** `u_r = max_i Σ_{W∋i} M_W(r)` satisfies `u_1 ≤ ᾱ = max_i Σ_{W∋i} Γ_W(Π_f)` and
  `u_r ≤ Σ_{p≥2} (3/2)^p [z^r] U^p`, hence `u_r ≤ ᾱ^r 24^{r−1}/r²` (using `Σ_{b ∈ Comp(r,p)} Π 1/b_t² ≤ 6^{p−1}/r²`).
* **Main induction** (`λ_k = E^{≥k} exp(Π − Σ_{r≤s} κ̃_r^{(k)}) − 1`): `‖d_r‖ ≤ 2ᾱ^r 24^{r−1}/r²`,
  `N(Σ_r d_r) ≤ 3α = γ`, `‖E^k exp(Σ d_r) − 1‖ ≤ 0.15(24α)^{s+1}`, so `‖λ_0‖ ≤ e^{n(25α)^{s+1}} − 1`.
* **Hypothesis** (replaces `AlphaNeed`): `Σ_{t=1}^n 2·3^{t−1} e^{3αt} Δ̂_t ≤ α ≤ 1/50`; then
  `ᾱ ≤ max_i Σ_{W'∋i} Δ_{W'} e^{γ|W'|} 2·3^{|W'|−1} ≤ α`.

## Files (planned)
`DExp` (Exp/Log), `DMaj` (dual-number majorants, `φ_p`), `DComb` (compositions, `u_r` bound), `DFun` (expectation
operators on bounded measurable functions), `DDec` (decompositions, norm, operators), `DGamma` (`Γ`-calculus,
Hoeffding), `DCum` (levels, increments), `DMain` (λ-induction), `Daughter` (final statement and transfer).
