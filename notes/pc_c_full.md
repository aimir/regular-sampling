# Theorem PC-c: self-contained write-up (in progress)

Status: Part I (setup, algorithm, exactness) is complete. Parts II–IV (efficiency) are to be transcribed from
exact_sampling.md §18–§59, with every step written out. PC-c is **not yet claimed**; see §59 of
exact_sampling.md for the caveats.

---

## Part I. Setup, algorithm, exactness

### I.1 Pairings and strata

- *Points and pairings.* Let n, d ≥ 1 with nd even. There are M = nd points, and point p lies in vertex
  ⌊p/d⌋. A *pairing* is a perfect matching of the points. Its *multigraph* has multiplicity
  M_{uv} = #{pairs between u and v} for u ≠ v, and ℓ_u = #{pairs inside u} (loops).
- *Simple pairings.* A pairing is *simple* if every ℓ_u = 0 and every M_{uv} ≤ 1. Every simple d-regular
  graph G on [n] corresponds to exactly (d!)ⁿ simple pairings, so a uniform simple pairing yields a uniform
  simple graph.
- *Defect statistics.*
  - L := Σℓ_u (loops);
  - D₂ := #{loop pairs at vertices with ℓ_u = 2};
  - j, t, w := the numbers of vertex pairs with multiplicity 2, 3, 4;
  - Λ := j + 2t + 3w.
- *State space.* Ω consists of the pairings with ℓ_u ≤ 2 for all u, all M_{uv} ≤ 4, and Λ ≤ H := ⌊nd/24⌋.
  The *initial set* 𝒜 ⊆ Ω is the same set (the caps are exactly these). The *output set* Ω₀ consists of the
  simple pairings.
- *Strata.*
  - Phase L: σ = (L, D₂) for pairings with L > 0.
  - Phase M: σ = (j, t, w) for pairings with L = 0 and Λ > 0.
  - Ω₀ is a single stratum.
  - A pairing's stratum is determined by its statistics.

### I.2 Switchings

- *Phase L (completed loop switching).* Given a loop pair {p₁, p₂} at v, oriented as (p₁, p₂), and two
  oriented non-loop pairs (p₃, p₄), (p₅, p₆) such that v, v(p₃), v(p₄), v(p₅), v(p₆) are distinct: replace
  the pairs {p₁p₂, p₃p₄, p₅p₆} with {p₁p₃, p₄p₆, p₂p₅}. The move is *valid* if the result lies in Ω.
  - Types:
    - *main*: both further pairs are non-loop, as above;
    - *loop-jump*: the same replacement, but (p₃, p₄) is a loop pair at a vertex w ∉ {v, v(p₅), v(p₆)}
      (so v(p₃) = v(p₄) = w), and (p₅, p₆) is non-loop.
- *Phase M (completed d-switching).* Given an ordered choice of two distinct pairs (p₁, p₂), (p₃, p₄) of a
  multi-edge u₁v₁ with p₁, p₃ in u₁, and two oriented pairs (p₅, p₆), (p₇, p₈) such that u₁, v₁, v(p₅),
  v(p₆), v(p₇), v(p₈) are six distinct vertices: replace {p₁p₂, p₃p₄, p₅p₆, p₇p₈} with
  {p₁p₅, p₃p₇, p₂p₆, p₄p₈}. The move is valid if the result lies in Ω.
  - *Type* = (multiplicity of u₁v₁; multiplicity class of each of the two further pairs). Type "main" means
    multiplicity 2 and both further pairs single.
- *Counts.* For a pairing x and a type τ, f_τ(x) is the number of valid moves of type τ from x. For a
  pairing y, the *inverse anchors* of y are the pairs (x, S) with S a valid move from x to y. Each anchor
  determines x and τ.

### I.3 Weighted acceptance

- *Parameters.* For every stratum σ and type τ: numbers UB_τ(σ) ≥ max_{x∈σ} f_τ(x) and ρ_τ(σ) ≥ 0 with
  Σ_τ ρ_τ(σ) ≤ 1. For every stratum: h(σ) > 0 and L(σ) ≥ 0. Write w(S) := ρ_τ(σ(x))/UB_τ(σ(x)) for a move
  S of type τ out of x.
- *Inflow.* For a pairing y, W(y) := Σ_{anchors (x,S) of y} h(σ(x))·w(S).
- *Validity conditions.*
  - (V1) h(σ) = m(σ) + L(σ) for every σ, where m(σ) := N_P⁻¹·[σ ⊆ 𝒜] is the initial mass per state and
    N_P = (M − 1)!! is the number of pairings. (Step 1 draws a uniform pairing and restarts if it is not
    in 𝒜.)
  - (V2) L(σ) ≤ min_{y∈σ} W(y) for every σ.

**Algorithm REG″(n, d; parameters).**
1. Draw a uniform pairing x. If x ∉ 𝒜, restart.
2. Repeat:
   - If x ∈ Ω₀: output x with probability h_min(Ω₀)/h(Ω₀) (= 1, since Ω₀ is one stratum), and stop.
   - Otherwise choose type τ with probability ρ_τ(σ(x)). With the remaining probability 1 − Σρ, restart.
   - Choose a uniform valid move S of type τ from x (if f_τ(x) = 0, restart). Then restart with probability
     1 − f_τ(x)/UB_τ(σ(x)).
   - Let y be the result. Compute W(y) by enumerating its inverse anchors. Accept with probability
     L(σ(y))/W(y); otherwise restart. If accepted, set x := y.

### I.4 Exactness

**Theorem I (exactness).** If (V1) and (V2) hold, and one attempt of REG″ terminates almost surely, then one
attempt outputs each simple pairing with the same probability h(Ω₀). Hence, conditional on success, and
therefore for the restarting algorithm, the output is exactly uniform on Ω₀. The success probability per
attempt is |Ω₀|·h(Ω₀).

*Proof.*
- *The visit equation.* Within one attempt, let V(y) be the expected number of visits to y, counting the
  initial draw. Let m̃(y) := N_P⁻¹·[y ∈ 𝒜] be the probability that the initial draw is y, and Q the
  substochastic kernel of one step (all rejections removed). Then V = m̃ + VQ, and this is the unique
  solution because termination is almost sure (Q is transient).
- *The candidate solution.* Let h̃(y) := h(σ(y)). A step from x performs a specific move S of type τ with
  probability ρ_τ·(1/f_τ(x))·(f_τ(x)/UB_τ) = w(S), and then accepts with probability L(σ(y))/W(y). So, if
  W(y) > 0,
  (h̃Q)(y) = Σ_{(x,S) anchor of y} h̃(x)·w(S)·L(σ(y))/W(y) = L(σ(y)).
  If W(y) = 0, then (h̃Q)(y) = 0 = L(σ(y)) by (V2).
- *Conclusion.* So h̃ = m̃ + h̃Q by (V1) and the definition of m, and V = h̃ by uniqueness. Since Ω₀ is
  absorbing (output on first visit), the output probability of y ∈ Ω₀ is V(y) = h(Ω₀), the same for all y. ∎

**Remarks.**
1. *Termination.* In phase L every valid move lowers L by ≥ 1. In phase M, Λ ≤ H and moves either lower Λ or
   (on coincidences) keep it or raise it, within Ω. Termination a.s. follows from Lemma SV′ (Part III),
   or, for exactness alone, from the positive per-step restart probability whenever the parameters make some
   rejection probability positive. Exactness needs only *some* termination guarantee, and Part III gives the
   quantitative one.
2. *Computing parameters.* Any parameters satisfying (V1) and (V2) give exactness. The efficient choice
   (Part II) computes h, L, ρ by the monotone iteration of Lemma WA-iter. Each iterate satisfies (V1) and
   (V2) by monotonicity, with L(σ) = ℓ_σ(h) for an explicit monotone lower bound ℓ_σ(h) ≤ min W.
3. *Checks.* Theorem I is the content of Lemmas WA-cyc and WA-iter (exact_sampling.md §19). It is verified
   exactly on random abstract instances and on the d = 2 pipeline (§49: n = 6, 7, output spread ≤ 3e-15),
   and by the harness tests test_lemma_WA_* and test_route1pp_pipeline_exact_uniformity.

---

## Parts II–IV (to be written out)

- **II. Parameters:** the closed-form counts (F-loop, F-main, F-jump, F-multi, B-loop, B-range″, N-LJ, NT,
  NT′); explicit UB and B_lo; the rates from Lemma BR (main/jump) and the caps (multi-part, loop-jump,
  RP); (★) for s ≤ nd/24.
- **III. Running time per attempt:** Lemmas SV′ and LP (ii); the cost per step (anchor enumeration, at most
  n²d⁴).
- **IV. Success probability:** Lemmas INIT′, COMB′ and UW, with the loss terms (B-range″, NC*, NT′, RP, TRI,
  CODEG, f side, phase L) and the explicit-constant evaluation (§59).
