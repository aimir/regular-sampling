# REG²: second switching layer for exact sampling (specification, in progress)

Goal: an exact sampler for d-regular graphs in expected polynomial time up to
d ≈ n^{2/3}/polylog(n). It extends Theorem PC-b (notes/pc_b_theorem.md). Background and
motivation: notes/exact_sampling.md §10 and §13.

## 1. State space of the double-edge phase

Φ₃ consists of the pairings with:
* no loops;
* D ≤ B_D double edges;
* T ≤ 1 triple edge (t ∈ {0, 1});
* no edge of multiplicity ≥ 4.

Strata are S_(j,t) with j doubles and t triples. Level ℓ(j, t) = j + 2t, so a triple counts as
two doubles. The exit is S_(0,0). Earlier phases (0, 1, 2 of REG⁺) are unchanged, except that
phase 2 leaves at most one triple for phase 3 to handle.

## 2. Switching types

All types are variants of the d-switching. Points 1, 3 lie in u₁ and 2, 4 in v₁, where {1,2},
{3,4} are two pairs of a *multi-edge* u₁v₁. The free pairs are {5,6} (u₂, v₂) and {7,8} (u₃, v₃).
The result is {1,5}, {3,7}, {2,6}, {4,8}. Types are distinguished by the multiplicities they use:

| Type | m(u₁v₁) before | Free pairs taken from | Typical effect on (j, t) |
|---|---|---|---|
| I (GW) | 2 | single edges | (j−1, t) + created doubles |
| I_T | 3 (two of its three pairs) | single edges | (j+1, t−1) + created doubles |
| I_D | 2 | one free pair from a double edge | (j−2, t) + created doubles |
| II (GW booster) | as in GW | | (j+1, t) |

"Created doubles" means the new edges u₁u₂, u₁u₃, v₁v₂, v₁v₃ that were already present as single
edges. Triples created from existing doubles move t.

**Classes** are defined by the reverse configuration they leave in the target:
* A: no new multi-edge;
* B: one new double (GW);
* C: two new doubles in 4-cycle position (u₁u₃, v₁v₃);
* B′: one new triple;
* further classes for each remaining combination with at most two new multi-edges.

## 3. The design constraint from equalising (proved in notes §13, option A)

GW's (equaliseclass) requires, for every (target stratum, class),

  q_α(target) = σ(s′)·ρ_τ(s′)/UB_τ(s′)  for *every* source (s′, τ) of that class.

* If one type τ, from several source strata, feeds the same (target, class), then ρ_τ is forced
  to be proportional to UB_τ/σ across those strata. The t-rejection then reproduces the spread
  of UB_τ (option-A obstruction).
* **Design rule.** Every (target stratum, class) pair must have at most one source (type, offset).
  Different sources must be *different types* with their own ρ, which is the GW type I / type II
  pattern.

Checking the rule for the table above:
* A class-C arrival into (j, 0) comes from type I at (j−1, 0) (the standard d-switching). Its
  complementary reverse configurations, in which one of the conditions u₂ ≁ v₂, u₃ ≁ v₃,
  u₁ ≁ v₁ fails, come from I_D at (j, 0) or (j+1, 0) and from I_T at (j−2, 1).
* These are different types, so the rule holds *provided* each complementary configuration is
  assigned its own class label (C₁, C₂, C₃, …) rather than being merged into C.
* The complementation needed for Lemma S4 then applies to the *sum* over the C-labels. So Lemma
  S4 must be applied per label, with the deficiency of each label measured separately.

**Open point (the next thing to settle).** Whether per-label deficiencies are small. Each label
on its own is a constrained count (for example "u₂ ~ v₂" configurations), which fluctuates like the
quantity it complements. Complementation only works for the *sum*.
* If the labels must be separate (design rule) but only their sum is flat, the scheme fails in
  the same way as option A.
* The way out would be a single type whose ρ can still vary by target. That is impossible in GW's
  framework, because ρ depends on the source only.
* So either (i) a generalisation of the framework in which ρ may depend on the chosen switching's
  class, decided before the b-rejection, is needed; or (ii) the second layer is blocked within GW's
  framework.

## 4. Generalised framework (to examine next)

Let the acceptance in step (iii) depend on the class: accept with probability
LB_α(j)/b_α(P′)·κ_α, with class-dependent factors κ_α ≤ 1 chosen to equalise.
* This adds freedom per (source, class) rather than per (source, type).
* Uniformity (GW Lemma `l:equalised`) only needs the expected number of visits to be constant on
  strata, and its proof goes through with q_α(target) = σ(s′)·ρ_τ(s′)·κ_α(s′)/UB_τ(s′).
* So the equalising constraints become per (source, class) and can be met by κ.
* The cost is an extra "class rejection" 1 − κ_α, which is lost mass. It is small only if the
  required κ's are close to 1, i.e. if σ·ρ/UB is already nearly constant across a class's sources.
  That is the same quantitative question as before, moved one level down.

Status: specification incomplete. The decisive question is whether the complementary labels can be
equalised at cost O((d²/n²)²) per level. Section 3 shows that GW's framework as stated cannot do
this when labels must be separate. Section 4's generalisation can enforce exactness, but its cost
equals the spread of σρ/UB across sources, and that still has to be estimated.
