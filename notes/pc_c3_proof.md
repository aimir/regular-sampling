# Theorem PC-c‴: constructive exact sampling for d ≤ n^{3/5−δ} (consolidated proof, in progress)

**Status (iteration 124).** Part I (the algorithm, now design G) and Part II (exactness) are written. Parts III–V
(counts, efficiency, theorem) are next. Every lemma is to appear in final form with its proof or a precise citation into exact_sampling.md
§18–§69, route1ppp_audit.md or pc_c_prime_check.md, followed by a line-by-line check. **Not claimed.** The best claimed
constructive result remains PC-b.

**Target statement.** For every δ > 0 there are an explicit algorithm REG‴ and n₀(δ) with the following properties.
- For all n, and 39 ≤ d ≤ n^{3/5−δ} with nd even, REG‴ outputs an exactly uniform d-regular graph on [n]. This holds for
  every n, and is checkable at run time.
- Its expected running time is poly(n) for n ≥ n₀.
For d < 39, PC-b applies. For small n, enumeration applies.

---

## Part I. The algorithm REG‴

### I.1 Pairings, statistics, state space

- *Points and multigraphs.*
  - M := nd points; point p lies in vertex ⌊p/d⌋. A pairing is a perfect matching of the points.
  - Its multigraph has multiplicities M_{uv} (u ≠ v) and loop counts ℓ_u.
  - A pairing is *simple* if every ℓ_u = 0 and every M_{uv} ≤ 1.
  - Each simple d-regular graph corresponds to exactly (d!)ⁿ simple pairings.
- *Statistics.*
  - L := Σℓ_u, and D₂ := #{loop pairs at vertices with ℓ_u = 2};
  - j, t, w := the numbers of vertex pairs with multiplicity 2, 3, 4, and Λ := j + 2t + 3w;
  - k_v := the number of doubles at v, and q := Σ_vC(k_v, 2);
  - Tri := the number of triangles of the underlying simple graph (vertex pairs with M ≥ 1);
  - a_v := the number of points of v in multi-edges.
- *State space.* Ω := the pairings with ℓ_u ≤ 2 for all u, M_{uv} ≤ 4 for all u ≠ v, and Λ ≤ H := ⌊nd/24⌋.
- *Sets.* The initial set is 𝒜 := Ω, and the output set is Ω₀ := the simple pairings.

### I.2 Phases and strata

- *Phase L:* L > 0, with strata σ = (L, D₂).
- *Phase M:* L = 0 and Λ > 0, with strata σ = (j, t, w, q, Tri). Its *level* is Λ, and within a slice (t, w, q, Tri) the
  level is indexed by j.
- *Output:* Ω₀, a single stratum.

### I.3 Moves

- *Phase L (completed loop switching)* exactly as pc_c_full.md I.2: types *main* and *loop-jump*.
- *Phase M (completed d-switching)*, as pc_c_full.md I.2.
  - Choose an ordered pair of distinct pairs (p₁, p₂), (p₃, p₄) of a multi-edge u₁v₁ (multiplicity μ ≥ 2, p₁ and p₃ at u₁),
    and oriented pairs (p₅, p₆), (p₇, p₈), such that u₁, v₁, v(p₅), v(p₆), v(p₇), v(p₈) are six distinct vertices.
  - Replace {p₁p₂, p₃p₄, p₅p₆, p₇p₈} by {p₁p₅, p₃p₇, p₂p₆, p₄p₈}.
  - *Types, by removal pattern:*
    - *main*: μ = 2, both further pairs single;
    - *jump*: μ = 2, exactly one further pair a double-half;
    - *triple-part, quadruple-part*: μ = 3, 4, further pairs single;
    - *RP types*: further pairs halves of triples or quadruples (§59).
  - *Coincidence count* k(S) ∈ {0, …, 4}: the number of new pairs p₁p₅, p₃p₇, p₂p₆, p₄p₈ whose vertex pair already had
    multiplicity ≥ 1 in the source.
- *Validity.*
  - The result lies in Ω.
  - **(D2)** If the source is in phase M at a level with j ≤ j*, then k(S) ≤ 1.
  - Here j* := ⌈144·t̄μ²/(n²d)⌉ with t̄ := ⌈d³/(6n)⌉ + d and μ := ⌈(d − 1)²/4⌉. This choice is explicit, and route1ppp_audit.md
    explains it.
- *Counts.* f_τ(x) := the number of valid moves of type τ from x. An *anchor* of y is a pair (x, S) with S a valid move
  from x to y.

### I.4 Parameters and the sampler

*Parameters* (per stratum σ and type τ):
- UB_τ(σ) ≥ max_{x∈σ}f_τ(x), from explicit forward-count formulas (III);
- rates ρ_τ(σ) ≥ 0 with Σ_τρ_τ(σ) = 1;
- densities h(σ) > 0, and acceptance levels L(σ) ≥ 0.
The per-anchor weight of a move S of type τ from x is w(S) := h(σ(x))ρ_τ(σ(x))/UB_τ(σ(x)), and
W(y) := Σ_{anchors (x, S) of y}w(S).

*Sampler* (one attempt; exactly pc_c_full.md I.3):
1. Draw a uniform pairing x. If x ∉ 𝒜, fail.
2. Repeat:
   - if x ∈ Ω₀, output x;
   - otherwise choose τ with probability ρ_τ(σ(x)), then a uniform valid move S of type τ from x. Fail if
     f_τ(x) = 0; otherwise fail with probability 1 − f_τ(x)/UB_τ(σ(x));
   - let y be the result. Compute W(y) by enumerating y's anchors, and continue from y with probability L(σ(y))/W(y),
     failing otherwise.
On failure, restart. Output the graph of the final pairing.

### I.5 Computing the parameters (design G: rates first, then densities by max-iteration)

*(Iteration 124. This replaces the first version, assume, solve, verify. That version was exact, but its assumed
weights cost (1 − ŵ/w)·share per step, which is unbounded past √n. See exact_sampling.md §110.)*

*Stage 1: rates.*
- For each slice ξ = (t, w, q, Tri), solve the **self-model**. This is Lemma BR in D1 form on the levels of ξ, using
  explicit count formulas (Part III) and own-slice weights for every class:
  m + c^ξ_sB₀,lo(s, ξ) = c^ξ_{s−1}(UB_m − N₁,lo)(s, ξ) + c^ξ_{s−2}(UB_J − N₂,lo)(s, ξ) + w_T(s, ξ)UB_T(s, ξ) − ι^ξ(s).
  Here w_T(s, ξ) := min(c^ξ_{s−2}, the largest value keeping the BR masses ≥ 0), and ι^ξ(s) is the multi-part inflow at
  the slice's own weight.
- From its outflows set ρ_main(σ) ∝ c^ξ_{s−1}UB_m(σ), ρ_jump(σ) ∝ c^ξ_{s−2}UB_J(σ) and ρ_T(σ) ∝ w_T(σ)UB_T(σ), normalised
  to Σ_τρ_τ(σ) = 1 − η with η := n^{−4}. The slack η is a deliberate per-step restart probability: it makes
  termination trivial and costs o(1).
- If any self-model quantity in slice ξ is negative, use the fallback ρ_main ≡ 1 on that slice. Exactness does not
  depend on the rates.
- Phase L: the rates of pc_c_full.md II.3 (main and loop-jump), normalised the same way.

*Stage 2: densities (Lemma WA-max).*
- Stage 2 runs on a box of strata that includes *virtual* (empty) strata, as fixed in IV.3: q ≤ Q_box, Tri ≤ T_box.
  Virtual strata get the same m := 1/#pairings and their self-model rates (formulas evaluated there).
  - This changes nothing for exactness. A virtual stratum has no states, so its h enters only through window minima
    in ℓ, where including it can only lower ℓ.
  - It makes the fixed-point equation the same polynomial recursion on both sides of the feasibility boundary, which
    the shift-covariance of the analysis (IV.3) needs.
- Start with L ≡ 0 and h ≡ m. Sweep the strata top-down in (L, Λ), and within a level in any fixed order. At each
  stratum σ set
  L(σ) := max(L(σ), ℓ(h)(σ)),  h(σ) := m + L(σ).
- Perform I := n² sweeps. Any I ≥ 1 is exact; I only affects efficiency.
- Here ℓ(h)(σ) is the explicit lower bound defined next. It satisfies (VB): ℓ(h)(σ) ≤ min_{y∈σ}W_h(y) for **every** h ≥ 0.

*The lower bound ℓ (phase M; target σ at level s).*
- Anchor classes are κ = (source stratum σ′, type τ, coincidence count k). Every anchor of κ carries
  w_κ(h) := h(σ′)ρ_τ(σ′)/UB_τ(σ′).
- *Main group* (types main and jump, k = 0, source in the same (t, w)).
  - Each anchor a has Δ_a := q(σ′) − q(σ) ≥ 0. Put w^τ_Δ(h) := min{w_κ(h) : κ of type τ with that Δ and
    |Tri(σ′) − Tri(σ)| ≤ 7d}, for τ ∈ {M, J}.
  - With the proved count bounds B₀,lo ≤ B₀(y) (all main-group anchors), N_J,lo ≤ N_J(y) ≤ N_J,hi (jump anchors),
    N_M,lo := B₀,lo − N_J,hi, and D_hi ≥ D(y) := Σ_aΔ_a, define the **monotone split-merge bound**
    ℓ_main(h)(σ) := max{ G(α_M, α_J) − β·D_hi(σ) : α_M, α_J, β ≥ 0, α_τ − βΔ ≤ w^τ_Δ(h) for all Δ ≤ Δ_max, τ ∈ {M, J} },
    G(α_M, α_J) := min{ α_M(B₀,lo − N_J,lo) + α_J·N_J,lo , α_M·N_M,lo + α_J·N_J,hi }.
  - *Validity:* Σ_a w_a ≥ Σ_{a∈M}(α_M − βΔ_a) + Σ_{a∈J}(α_J − βΔ_a) = α_M B₀ + (α_J − α_M)N_J − βD.
    - If α_J ≥ α_M this is ≥ α_M B₀,lo + (α_J − α_M)N_J,lo − βD_hi, the first form.
    - If α_J < α_M it equals α_J B₀ + (α_M − α_J)N_M ≥ α_J B₀,lo + (α_M − α_J)N_M,lo − βD_hi, the second form.
    - In each case the relevant form is the smaller of the two, so it equals G.
  - *Structure:* G is the minimum of two linear forms with nonnegative coefficients (given N_M,lo ≥ 0), so it is
    monotone, concave and positively homogeneous. The constraint set is jointly convex in (α, β, h), because each
    w^τ_Δ(h) is a minimum of linear functions of h. Hence ℓ_main is **monotone, concave and positively homogeneous in
    h**. To first order it responds to the jump weights with coefficient ≈ N_J/B₀ (their share), not through a
    minimum. This is what keeps the main/jump mismatch local (IV.3).
  - It is a 3-variable LP (two LPs, one per linear form of G).
- *Every other class* — k = 1, 2 (main and jump), multi-part, RP, cap-boundary, upward coincidence — enters as
  Σ_Δ[min_{κ∈group(Δ)} w_κ(h)]·N_{group(Δ),lo}(σ), split by Δ (and by type and k). Classes with k ≥ 3 are omitted, and
  so are classes whose count lower bound is 0.
- ℓ(h)(σ) := ℓ_main(h)(σ) + (the other classes). By construction ℓ(h)(σ) ≤ min_{y∈σ}W_h(y) for every h, given the count
  bounds of Part III. Every term is monotone, concave and positively homogeneous in h, and depends only on h over the
  source strata 𝒮(σ). With monotone ℓ, Stage 2 is the ordinary monotone iteration (the max in WA-max is then
  automatic), and h increases to the least fixed point h* = m + ℓ(h*).
- *Phase L:* ℓ(h)(σ) := Σ_{classes}[min source weight]·(count lower bound), with classes main and loop-jump (Lemma LP's
  form).

*Cost of the computation.*
- Strata: poly(n) (Tri ≤ nd²/6, q ≤ nd², j, t, w ≤ nd/24).
- Each evaluation of ℓ(h)(σ) is poly(n): poly(n) source strata, the count formulas, and a 2-variable LP.
- Stage 1 is one BR solve per slice. Total: poly(n).

---

## Part II. Exactness

**Lemma WA-max.** Let the rates satisfy Σ_τρ_τ ≤ 1 and UB_τ(σ) ≥ max_{x∈σ}f_τ(x), and let ℓ satisfy (VB). After any finite
number of updates of Stage 2, (h, L) satisfies (V1) h = m + L and (V2) L(σ) ≤ min_{y∈σ}W_h(y) for every σ.
- *Proof.* (V1) holds by construction. For (V2) the invariant is L(σ′) ≤ min_{y∈σ′}W_h(y) for all σ′. It holds at the
  start, since L ≡ 0.
  - An update of σ only raises h(σ). Each W_h(y) is a nonnegative combination of the values h(·), so it does not
    decrease. Hence the invariant persists for every σ′ ≠ σ.
  - For σ itself, the new L(σ) is either the old one (≤ min W_{h_old} ≤ min W_{h_new}) or ℓ(h_old)(σ), which is
    ≤ min W_{h_old} ≤ min W_{h_new} by (VB). ∎

**Theorem II (exactness; every n and d).** With the parameters of I.5, one attempt of REG‴ terminates almost surely, and
each simple pairing is output with the same probability h(Ω₀) per attempt. Hence the restarting algorithm outputs an
**exactly uniform** d-regular graph.
- *Proof.*
  1. *(V1) and (V2).* These hold by Lemma WA-max, with (VB) from the count bounds of Part III and UB ≥ f from the
     forward bounds of Part III.
  2. *Termination.* Stage 1 normalises the rates to Σ_τρ_τ(σ) = 1 − η with η := n^{−4} (I.5). So every step of every
     non-output state restarts with probability ≥ η, the substochastic kernel satisfies ‖Q‖_∞ ≤ 1 − η, and an attempt
     ends a.s. after at most Geometric(η) steps. Hence V = m̃ + VQ has the unique solution V = h̃ (Theorem I of
     pc_c_full.md, WA-cyc). (The slack η costs ≤ η·E[#steps] = o(1) in success probability; Lemma SV′ gives the actual
     length ≈ d²/2 for d ≤ n/408.)
  3. *Conclusion.* Theorem I (pc_c_full.md I.4): with (V1) and (V2), the expected visits are V = h̃. Ω₀ is absorbing and
     output on first visit, so each simple pairing is output with probability h(Ω₀). Each graph has (d!)ⁿ pairings. ∎

**Remarks.**
- *What exactness uses:*
  - Theorem I (WA-cyc);
  - Lemma WA-max;
  - the deterministic count bounds of Part III: N_lo ≤ N, D_hi ≥ D, UB ≥ f, and the Tri-window |ΔTri| ≤ 7d.
- *What it does not use:* any asymptotic estimate; any property of the rates beyond Σρ ≤ 1; nonnegativity of the
  self-model; convergence of stage 2. So exactness is **constructive** for every n and d.
- *Exact check.* experiments/design_g_exact.py runs the d = 2 pipeline with strata (L, j, #components), so that
  flows cross strata within a level. It uses random rates (including Σρ = 0.9), four different lower bounds ℓ
  (per class; per type at the min weight; a single global min; split-merge), and 1, 3 or 30 sweeps. The output is
  exactly uniform in every combination (results/design_g_exact.txt).

---

## Part III. Counts (inventory; proofs to be written one lemma at a time)

Exactness uses only the inequalities marked **(X)**. Efficiency also uses the size of each variation bound V.

| # | Statement | Role | Source | Status |
|---|---|---|---|---|
| III.1 | UB_τ(σ) ≥ max_{x∈σ}f_τ(x) for τ ∈ {main, jump, triple-part, quadruple-part, loop, loop-jump}: exact closed forms F-multi, F-main, F-jump, F-loop plus explicit local-term bounds | (X); f-side loss | pc_c_full.md II.1; §27, §32, §34, §37, §52 | formulas machine-checked; local bounds to write |
| III.2 | B(y) exact (all completed anchors), and B_lo(σ) ≤ B(y) ≤ B_hi(σ) | (X); class-1 loss | B-range″ (§51) | **proved: Lemma B-SPLIT below** (exact split, machine-checked) |
| III.3 | Tri window: a move changes Tri by at most 7d | (X) | I.5 | proved in I.5 |
| III.4 | k = 1 anchors: N₁,lo ≤ N₁(y) ≤ N₁,hi, with N₁,hi − N₁,lo ≤ C·d³(q + ℓ + (t + w)d) + (Tri-terms) | (X); class 2 | NC* (§55, §68), C2-var method | to write (as C2-var) |
| III.5 | k = 2 anchors: N₂,lo, N₂,hi (Lemma C2-var (a)–(c), two-sided) | (X); class 3 | route1ppp_audit.md | proved one-sided (lower); upper side is F₂ |
| III.6 | k ≥ 3 anchors: N_{≥3} ≤ N_{≥3,hi} (crude) | (X) via B₀,lo; class 4 | — | to write (crude) |
| III.7 | Jump anchors: N_J(y) ≤ N_J,hi(σ) (crude, ≈ 2nd⁵ + local) | (X) for N_M,lo = B₀,lo − N_J,hi | — | to write (crude) |
| III.8 | Multi-part anchors (triple-, quadruple-part): N_T(y) exact simple part, with multigraph bounds; two-sided in σ with Tri fixed | (X); classes 5, 6 | §45, NT′ (§54, §68) | simple part machine-checked; codegree moment lemma pending |
| III.9 | Upward coincidence anchors (a double becomes a triple): two-sided bounds | (X); class 7 | — | to write |
| III.10 | RP and cap-boundary anchors: upper bounds | (X) via B₀,lo; classes 8, 9 | §59, §67 | to recheck |
| III.11 | D-bounds: D_G(y) := Σ_{a∈G}Δ_a ≤ D_{G,hi}(σ) for each group G that uses the affine minorant | (X) | R1-c identity (§62) | identity machine-checked; residual bound to write |
| III.12 | B₀,lo := B_lo − N_{≥1,hi} − N_multi,hi − N_RP,hi − N_capb,hi | (X) | III.2–III.10 | assembly |
| III.13 | Phase L: B-loop exact, N-LJ exact, F-loop exact; two-sided bounds in (L, D₂) | (X); phase-L loss | §37, §38, §53 | verified (ledger items 4–7) |

*Principle for the write-up.* Every (X) inequality must hold for every y in the stratum, with a proof. Crude constants
are acceptable for exactness, since only efficiency depends on their size. Each lemma gets a machine check on random
multigraphs (exact anchor enumeration at small n), like the existing *_check.py scripts.

### III.2 Lemma B-SPLIT (the completed inverse count, split into stratum function + 4-cycle term + remainder)

*Setting.* y is a loopless multigraph target with multiplicities ≤ m (m = 4), and M is its multiplicity matrix.
- k_x, t_x, w_x are the numbers of doubles, triples and quadruples at x, and e₁, j, t, w the numbers of vertex pairs
  of multiplicity 1, 2, 3, 4.
- q := Σ_xC(k_x, 2), so Σ_xk_x² = 2q + 2j.
- Tri is the number of triangles of the underlying simple graph.
- σ_x := Σ_yM_{xy}² = d + z_x with z_x := 2k_x + 6t_x + 12w_x, and F := Σ_x(d² − σ_x) = nd² − nd − 4j − 12t − 24w.
- c̃ := M² is the multiplicity-weighted codegree, and B(y) is the completed anchor count of Lemma B-range″ (§51; exact,
  machine-checked against brute force).

**Lemma B-SPLIT.** B(y) = Φ₀(σ) + 2Q4(y) + R(y), where:
- Φ₀(σ) := F² − 9[n(d² − d)² − 2(d² − d)Σz + 4(2q + 2j)]
          + 16[e₁(d − 1)² + 4j(d − 2)² + 9t(d − 3)² + 16w(d − 4)²] + (48(d − 1) − 24)·Tri + 2F
          − 2[nd² + 2dΣz + 4(2q + 2j)] + 4(e₁ + 16j + 81t + 256w),
  with Σz = 4j + 12t + 24w. This is a function of the stratum (j, t, w, q, Tri) alone.
- Q4(y) := Σ_{u≠w}c̃_{uw}(c̃_{uw} − 1) satisfies 0 ≤ Q4 ≤ (md − 1)F.
- |R(y)| ≤ R̄(σ) := 11X_max + 48m³d²(j + t + w) + 24m⁴d(j + t + w), with
  X_max := 2t(12d + 12d + 36d) + 2w(36d + 24d + 48d) = 120td + 216wd.

Hence B_lo(σ) := Φ₀(σ) − R̄(σ) ≤ B(y) ≤ B_hi(σ) := Φ₀(σ) + 2(md − 1)F + R̄(σ) for every y ∈ σ.

*Proof.* Expand the five groups of terms of Lemma B-range″.
1. F² is a stratum function.
2. −9Σ_x(d² − σ_x)² = −9[n(d² − d)² − 2(d² − d)Σz + Σz²], with
   Σz² = 4Σk² + X = 4(2q + 2j) + X, where
   X := 36Σt_x² + 144Σw_x² + 24Σk_xt_x + 48Σk_xw_x + 144Σt_xw_x ≥ 0.
   - Each triple contributes to t_x at both ends, so Σt_x = 2t, and t_x ≤ d/3, k_x ≤ d/2, w_x ≤ d/4.
   - Hence Σt_x² ≤ (d/3)·2t, Σk_xt_x ≤ (d/2)·2t, Σt_xw_x ≤ (d/4)·2t and similarly for w.
   - This gives 0 ≤ X ≤ X_max.
3. 2Σ_{u,v}M(d − M)[4M(d − M) + 2c̃] (ordered pairs) = 16Σ_{pairs}M²(d − M)² + 4S₁, and the first part equals
   16[e₁(d − 1)² + 4j(d − 2)² + 9t(d − 3)² + 16w(d − 4)²]. Here S₁ := Σ_{u,v,x}M_{uv}(d − M_{uv})M_{ux}M_{xv}.
4. Σ_{u≠w}c̃[4M(d − M) + 2c̃] = 4S₁ + 2Σ_{u≠w}c̃². Moreover Σ_{u≠w}c̃_{uw} = Σ_x[(Σ_uM_{ux})² − Σ_uM_{ux}²] = F, so
   2Σc̃² = 2F + 2Q4.
5. −2[Σ_v(σ_v² − Σ_uM⁴_{uv}) + Σ_{u≠w}M(NM + MN)]:
   - Σσ_v² = nd² + 2dΣz + Σz²;
   - Σ_{u,v}M⁴ = 2(e₁ + 16j + 81t + 256w);
   - by symmetry of M, Σ_{u≠w}M_{uw}((NM)_{uw} + (MN)_{uw}) = 2S₂, with S₂ := Σ_{u,w,x}M_{uw}M_{ux}²M_{xw}.
6. *Triangle sums.* Let 𝒯 be the set of ordered triangles (u, v, x) of the underlying simple graph, so |𝒯| = 6·Tri.
   - S₁ and S₂ are sums over 𝒯 of M_{uv}(d − M_{uv})M_{ux}M_{xv} and M_{uv}M_{ux}²M_{xv}. For all-single triangles these
     weights are d − 1 and 1.
   - So S₁ − 6(d − 1)Tri and S₂ − 6Tri are sums over 𝒯_m, the ordered triangles containing a multi-pair.
   - The summands lie in [−(d − 1), m³(d − 1)] and [0, m⁴], using M(d − M) ≤ m(d − 1) for M ≤ m ≤ d/2.
   - |𝒯_m| ≤ 6d(j + t + w): choose the multi-pair (j + t + w ways), its orientation (2), its position in the ordered
     triple (3), and the third vertex as a common neighbour (≤ d).
   - Hence |S₁ − 6(d − 1)Tri| ≤ 6m³d²(j + t + w) and 0 ≤ S₂ − 6Tri ≤ 6m⁴d(j + t + w).
7. *Collecting.* B = Φ₀ + 2Q4 + R with R := −11X + 8(S₁ − 6(d − 1)Tri) − 4(S₂ − 6Tri). The coefficient −11 is −9 from
   step 2 plus −2 from step 5. Then |R| ≤ 11X_max + 48m³d²(j + t + w) + 24m⁴d(j + t + w).
8. *Bounds on Q4.* Q4 ≥ 0 since c̃ ∈ ℤ_{≥0}. Also c̃_{uw} ≤ Σ_xM_{ux}M_{xw} ≤ m·d, so Q4 ≤ (md − 1)Σc̃ = (md − 1)F. ∎

*Machine check.* experiments/b_split_check.py verifies B = Φ₀ + 2Q4 + R *exactly* against Lemma B-range″ on random
and planted multigraphs, 84 in all, with doubles, triples and quadruples. It also checks the bounds: max |R|/R̄ = 0.017
and max Q4/((md − 1)F) = 0.39 (results/b_split_check.txt; test_lemma_B_split).

*Size (efficiency only).*
- B_hi − B_lo = 2(md − 1)F + 2R̄. With F ≤ nd², j ≤ nd/24 and t, w ≤ j this is ≤ 2mnd³ + O(m⁴nd³), relative to
  B_lo ≥ n²d⁴(1 − o(1)): O(m⁴/(nd)) per step.
- This is the class-1 variation. It sums to O(m⁴d/n) over the run. The constants are crude; the typical E Q4 is ≈ d⁴,
  not mnd³.
- Φ₀'s q-slope is −88 (negligible), and its Tri-slope is 48d − 72, which is what class 1b's Tri-slope estimate used.

## Part IV. Efficiency of design G (plan; G1–G4)

**IV.0 Loss accounting (exact; COMB).** V is constant on strata, so the lumped killed chain applies (pc_c_full.md
IV.1; ledger item 14). Its b-side kill rate at σ is ε(σ) = 1 − ℓ(h)(σ)/E_{unif(σ)}W_h, and its f-side kill rate is
φ(σ) = η + Σ_τρ_τ(1 − E f_τ/UB_τ). By Jensen, P(success) ≥ P(𝒜)·exp(−(1 + o(1))E[Σ_steps(ε + φ)]). Only the *gaps*
between ℓ and the actual inflow count; the absolute level of h does not.

**IV.1 Decomposition of ε(σ).** By the construction of ℓ (I.5), E W − ℓ is at most the sum of:
- (a) the minorant gap in each group: Σ_a[w(Δ_a) − (α − βΔ_a)] ≈ ½s²·Σ_a(Δ_a − Δ̄)²;
- (b) the window spread within each Δ-group (sources with |ΔTri| ≤ 7d): (max − min of w)·N;
- (c) the count variations: w·(E N − N_lo) per group, and β(D_hi − E D);
- (d) the main/jump split: |w^J − w^M|·(the heavier type's E N − N_lo);
- (e) omitted classes: their full inflow (k ≥ 3, and any class whose lower bound is 0).

**IV.2 (G1) Self-model slopes.** For the BR solutions c^ξ_s of Stage 1:
- |Δ_q ln c^ξ_s| ≤ s_q(s) := (4 + o(1))ln(eμ/s)/n (R1-b: §63, §65, §66);
- |Δ_Tri ln c^ξ_s| ≤ s_T := C/(n²d) (class 1b);
- second differences ≤ s_q(s)·O(1/(nd²) + 1/s).

**IV.3 (G2) Fixed-point comparison.**

*Notation.*
- h^self is the self-model density, h* the Stage-2 fixed point, and F := ln(h*/h^self).
- θ(σ) := L^self(σ)/h^self(σ) ∈ [0, 1], so 1 − θ = m/h^self is the initial-mass share.
- D(σ) := ℓ(h^self)(σ)/L^self(σ) is the *self-defect*: ℓ evaluated at the self-model densities, which carry the true
  cross-slice weights, relative to the self-model's own-slice inflow.
- Every per-anchor weight at h* equals (1 − η)e^{F(source)}·(self-model weight), so it suffices to control F.

**Lemma SSW (share-weighted sandwich).** Let ℓ be any finite sum over groups G of terms of the form
"(min over G's sources of the weight) × (count bound)", or of the monotone split-merge form. For σ and any F, let
F_±(G) be the max and min of F over G's sources, and let π_G(σ) be G's share of ℓ(h^self)(σ). Then
  Σ_Gπ_G F_−(G) − 0 ≤ ln[ℓ(h^self e^F)(σ)/ℓ(h^self)(σ)] ≤ Σ_Gπ_G F_+(G) + ⅛(max_G F_+(G) − min_G F_+(G))².
- *Proof.*
  - Each group term is monotone and positively homogeneous in its sources' densities. So it lies between
    e^{F_−(G)} and e^{F_+(G)} times its value at h^self.
  - Summing gives ℓ(h^self e^F) ∈ [Σπ_Ge^{F_−(G)}, Σπ_Ge^{F_+(G)}]·ℓ(h^self). Then Jensen gives the lower bound, and
    Hoeffding's lemma (ln E e^X ≤ E X + (b − a)²/8) gives the upper bound.
  - The split-merge term needs care. At equal self-model weights α_M = α_J = α, both linear forms of G equal αB₀,lo.
    Scaling the main weights by e^a and the jump weights by e^b gives
    G = αB₀,lo·[(1 − π)e^a + πe^b],
    with jump share π = N_J,lo/B₀,lo if b ≥ a and π = N_J,hi/B₀,lo if b < a. In both cases π = O(d/n), so the same
    share-weighted sandwich holds with that π. ∎

**Lemma FP (fixed-point recursion).** For every σ,
  F(σ) = ln[(1 − θ(σ)) + θ(σ)·D(σ)·e^{Φ(σ)}],  Φ(σ) := ln[ℓ(h*)(σ)/ℓ(h^self)(σ)],
and Φ(σ) obeys Lemma SSW with F evaluated at h*.
- *Proof.* h* = m + ℓ(h*) and h^self = m + L^self. Divide, and write ℓ(h*) = ℓ(h^self)·e^Φ = L^self·D·e^Φ. ∎
- The map x ↦ ln[(1 − θ) + θe^x] is nondecreasing with derivative in [0, 1]. So
  |F(σ) − Φ(σ) − ln D(σ)| ≤ (1 − θ(σ))·|Φ(σ) + ln D(σ)|.

**Lemma LD (level differences are local).** Let σ′ ∈ 𝒮(σ) be a main-group source of σ. Then
  |F(σ) − F(σ′)| ≤ |ln D(σ)| + (1 − θ(σ))|Φ(σ) + ln D(σ)| + Sp(σ) + ⅛Sp(σ)²,
where Sp(σ) is the share-weighted spread of F over 𝒮(σ):
  Sp(σ) := Σ_Gπ_G(F_+(G) − F_−(G)) + Σ_Gπ_G|F_+(G) − F(σ′)|.
- *Proof.* Lemma FP, Lemma SSW, and the triangle inequality. ∎
- *What enters Sp.*
  - The main group carries share ≈ 1 − 2d/n − (k ≥ 1 shares). Its sources are at level s + 1 in a Δ-range and a Tri
    window, so it contributes the q/Tri shift differences (Lemma SD).
  - The jump part carries share ≈ 2d/n, and its sources are one level higher. It contributes
    (2d/n)·(level difference one level up).
  - The k = 1 groups carry share ≈ d/n with sources at the same level (lateral), and the k = 2 groups share ≈ d²/n²
    with sources one level down.
  - So level differences enter Sp only through shares O(d/n). The recursion
    L(s) ≤ |ln D| + (1 − θ)|Φ + ln D| + (q/Tri spreads) + O(d/n)·max(L(s + 1), L(s), L(s − 1))
    does not accumulate.

**Lemma SD (q- and Tri-shift differences; maximum principle).** For a shift π ∈ {e_q, e_Tri}, let
M_π(s) := sup_{σ at level s}|F(σ + π) − F(σ)|. Then
  M_π(s) ≤ 2Σ_{s′≥s−1}δ̄_π(s′),
where δ̄_π(s′) bounds, over all strata at level s′, the π-sensitivity of the coefficients:
  |Δ_π ln D| + |Δ_π θ|·|e^{Φ}D − 1|/((1 − θ) + θe^{Φ}D) + (the π-change of the shares and count bounds)·(spread).
- *Proof.*
  - The source structure is shift-covariant: the sources of σ + π are the π-shifts of the sources of σ, with the same
    (type, k, Δ). Applying Lemma FP at σ and σ + π and subtracting gives
    M_π(s) ≤ δ̄_π(s) + (1 − ε_lat − ε_up)·max(M_π(s + 1), M_π(s + 2)) + ε_lat·M_π(s) + ε_up·M_π(s − 1),
    with ε_lat ≈ d/n and ε_up ≈ d²/n² the lateral and upward shares.
  - Ψ(s) := 2Σ_{s′≥s−1}δ̄_π(s′) is a supersolution of this recursion when δ̄ varies slowly and ε_lat + ε_up ≤ 1/4. The
    check is δ̄(s) + ε_upΨ-increment ≤ (1 − ε)·2δ̄(s − 1).
  - At the top level F = 0 (only initial mass). Hence M_π ≤ Ψ by the maximum principle. ∎
- *Sizes.*
  - δ̄_{e_q} ≈ s_q·|Δ_qΔ̄| + (1 − θ)s_q|F| ≈ (4 ln/n)(8/(nd²)) + (1 − θ)s_q|F|. Summed over ≈ μ levels this is O(ln n/n²).
  - δ̄_{e_Tri} = O(1/(n²d³)) per level, which is O(1/(n²d)) in total.

**Corollary G2.**
- (i) *Main/jump mismatch.* For the main and jump sources of a common target with equal Δ,
  |1 − r_J| ≤ |ln D| + (1 − θ)|Φ + ln D| + O(d ln n/n²).
  - Here |ln D| ≈ s_qΔ̄ + η + (per-step gaps) = O(d² ln n/n²).
  - The term (1 − θ)|Φ + ln D| is the initial-mass share times the accumulated drift. In the bulk (1 − θ) ≲ 1/√μ, and
    the drift accumulated above the bulk is ≲ (t* − μ + C√μ)·16μ/n² = O(d³/n²). Below the bulk (1 − θ) is
    exponentially small. So this term is O(d² ln n/n²) as well.
- (ii) *Window spreads.* Inside Δ-groups and Tri windows the spreads are O(Δ_max ln n/n² + d/(n²d)) = O(d ln n/n²).
- (iii) *Drift.* The drift of F itself (≈ −Σs_qΔ̄ ≈ −d⁴ ln n/n² from top to bottom) is **not** a loss. It enters W and
  ℓ alike.

*Boundary convention (needed for SD's shift-covariance).*
- Stage 2 computes h on a full box of virtual strata: (s, t, w) as before, q ∈ [0, Q_box], Tri ∈ [0, T_box]. The
  formulas are polynomials and can be evaluated at virtual strata. Window minima in ℓ range over all box strata in
  the window.
- This is still a valid lower bound: virtual strata contain no states, so they contribute no anchors, and a minimum
  over a superset of the true sources is smaller. (VB) for a virtual target is vacuous.
- Choose Q_box := nd² + (H + n)Δ_max and T_box := nd²/6 + 7d(H + n). Lateral sources (k ≥ 1 at the same level) can
  raise q or Tri without lowering the level, so no region is exactly closed under taking sources.
  - Instead, shift-covariance holds exactly at every box stratum whose window stays inside the box.
  - A nonempty stratum reaches the box boundary only through ≥ n lateral or upward source steps. Each such step carries
    share ≤ 2d/n in Lemma SSW, so the boundary's influence on F at nonempty strata is ≤ (2d/n)^n·A, where A is the crude
    a-priori bound |F| ≤ A = O(H log n). That is negligible.
  - SD's maximum principle is applied with this additive error. (To be written out with the explicit A.)
- The box has poly(n) strata.

*Status of IV.3.* SSW, FP and LD are proved as stated. SD's supersolution check and the sizes of δ̄ need the explicit
slope bounds of G1 and the explicit count formulas (Part III). These are written as estimates above, with constants to
be fixed.

**IV.4 (G3) Class costs.** As in route1ppp_audit.md, with every class at its true weight. That removes the
assumption losses of the first design. In addition:
- (a) ≈ 8 ln²(μ/s)·d²/n³ per step;
- (d) ≈ (d² log n/n²)·(2d/n) per step;
- (b) ≈ O(d log n/n²) per step.
Over ≤ d² steps these total O(d⁴ log² n/n³ + d⁵ log n/n³ + d³ log n/n²) = o(1) for d ≤ n^{3/5−δ}.

**IV.5 (G4) Summation.** COMB′ (≤ 2 visits per level), VIS-t, VIS-q, VIS-Tri, INIT (m = 4), and phase L.

## Part V. Theorem and dependencies (to be written)
