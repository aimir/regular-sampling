/-
  Generic sequential acceptance–rejection (SAR) over an exposure tree (full_proof.md I.2, I.3, I.7, I.8).
  The tree, the per-node programs and the upper bounds `U` are abstract here; `Concrete/` instantiates them.
-/
import RegularSampling.Prob.Rand

namespace RegularSampling

open scoped ENNReal

/-- An exposure tree with nodes `ν` and leaf objects `β`.
* `children v`: the children of `v` (empty at leaves);
* `leaves v`: the objects in the subtree of `v`;
* `rank`: strictly decreases from a node to each of its children, so every descent is finite. -/
structure ExpTree (ν β : Type) [DecidableEq β] where
  children : ν → Finset ν
  leaves : ν → Finset β
  rank : ν → ℕ
  rank_lt : ∀ v, ∀ c ∈ children v, rank c < rank v
  /-- The children's subtrees partition the subtree of an internal node. -/
  leaves_partition : ∀ v, (children v).Nonempty →
    (∀ c₁ ∈ children v, ∀ c₂ ∈ children v, c₁ ≠ c₂ → Disjoint (leaves c₁) (leaves c₂)) ∧
    leaves v = (children v).biUnion leaves

/-- How a node is handled: by a terminal sampler (BASE, FB-fallback, HAND-OFF), or by one SAR step to a child. -/
structure NodePrograms (ν β : Type) where
  isTerminal : ν → Bool
  /-- Terminal sampler: returns a completed object, or `none` (the whole attempt is rejected). -/
  term : ν → Rand (Option β)
  /-- One SAR step: returns a child, or `none` (the whole attempt is rejected). -/
  step : ν → Rand (Option ν)

/-- One attempt: descend from `v` until a terminal node, then run its sampler. -/
def attempt {ν β : Type} (P : NodePrograms ν β) (root : ν) : Rand (Option β) :=
  .iter root fun v =>
    if P.isTerminal v then .bind (P.term v) fun o => .pure (.inr o)
    else .bind (P.step v) fun o => .pure (match o with | none => .inr none | some c => .inl c)

/-- The sampler: repeat attempts until one succeeds. -/
def sampler {ν β : Type} (P : NodePrograms ν β) (root : ν) : Rand β :=
  Rand.loop (attempt P root)

/-- Nodes the SAR process can visit: the root, and the children of visited step (non-terminal) nodes. -/
inductive Visitable {ν β : Type} [DecidableEq β] (T : ExpTree ν β) (P : NodePrograms ν β) (root : ν) : ν → Prop
  | root : Visitable T P root root
  | child {v c : ν} : Visitable T P root v → P.isTerminal v = false → c ∈ T.children v → Visitable T P root c

open Classical in
/-- The SAR hypotheses at the nodes the process can visit from `root`, with upper bounds `U : ν → ℝ≥0∞`.
* `U v < ∞` everywhere, and `0 < U v` wherever the subtree of `v` is nonempty;
* terminal nodes with `0 < U v` output each object of their subtree with probability exactly `1 / U v`, and nothing
  else;
* step nodes with `0 < U v` move to each child `c` with probability exactly `U c / U v`, and nowhere else.
Nodes with `U v = 0` are reached with probability 0, so nothing is required of them. Superadditivity (E1) is implicit:
the step probabilities are probabilities, so `Σ_c U c ≤ U v`. -/
structure SARHyp {ν β : Type} [DecidableEq β] (T : ExpTree ν β) (P : NodePrograms ν β) (U : ν → ℝ≥0∞)
    (root : ν) : Prop where
  U_lt_top : ∀ v, Visitable T P root v → U v < ⊤
  U_pos : ∀ v, Visitable T P root v → (T.leaves v).Nonempty → 0 < U v
  term_law : ∀ v, Visitable T P root v → 0 < U v → P.isTerminal v = true →
    ∀ b, (P.term v).dist (some b) = if b ∈ T.leaves v then (U v)⁻¹ else 0
  step_law : ∀ v, Visitable T P root v → 0 < U v → P.isTerminal v = false →
    ∀ c, (P.step v).dist (some c) = if c ∈ T.children v then U c / U v else 0

/-! ### Skeleton leaves (to be proved in M2) -/

/-- **Lemma SAR (B1).** Under the SAR hypotheses, one attempt outputs each object of the root's subtree with
probability exactly `1 / U root`, and nothing else. -/
theorem attempt_dist {ν β : Type} [DecidableEq β] (T : ExpTree ν β) (P : NodePrograms ν β) (U : ν → ℝ≥0∞)
    (root : ν) (h : SARHyp T P U root) (hroot : 0 < U root) (b : β) :
    (attempt P root).dist (some b) = if b ∈ T.leaves root then (U root)⁻¹ else 0 := by
  sorry

/-- **Exactness of the sampler.** If the root's subtree is nonempty, the sampler outputs every object of it with the
same probability, and these probabilities sum to 1. -/
theorem sampler_uniform {ν β : Type} [DecidableEq β] (T : ExpTree ν β) (P : NodePrograms ν β) (U : ν → ℝ≥0∞)
    (root : ν) (h : SARHyp T P U root) (hne : (T.leaves root).Nonempty) :
    (∀ b₁ ∈ T.leaves root, ∀ b₂ ∈ T.leaves root, (sampler P root).dist b₁ = (sampler P root).dist b₂) ∧
      ∑ b ∈ T.leaves root, (sampler P root).dist b = 1 := by
  sorry

/-- `U`-weighted cost (size exponent `e`) of the subtree of `v`: `U v · cost(v)`, plus `Σ_c (weighted cost of c)` at
step nodes. By Lemma SAR, an attempt
reaches `w` with probability `U w / U root`, so the expected cost of one attempt is (this quantity at the root) /
`U root`. -/
noncomputable def weightedCost {ν β : Type} [DecidableEq β] (e : ℕ) (T : ExpTree ν β) (P : NodePrograms ν β)
    (U : ν → ℝ≥0∞) (v : ν) : ℝ≥0∞ :=
  if P.isTerminal v then U v * (P.term v).cost e
  else U v * (P.step v).cost e + ∑ c ∈ (T.children v).attach, weightedCost e T P U c
termination_by T.rank v
decreasing_by exact T.rank_lt v c.1 c.2

/-- **Cost of the sampler (B5).** Expected attempts are `U root / #leaves`, so the expected number of coins is at most
(weighted cost at the root) / #leaves. -/
theorem sampler_cost {ν β : Type} [DecidableEq β] (e : ℕ) (T : ExpTree ν β) (P : NodePrograms ν β)
    (U : ν → ℝ≥0∞) (root : ν) (h : SARHyp T P U root) (hne : (T.leaves root).Nonempty) :
    (sampler P root).cost e ≤ weightedCost e T P U root / (T.leaves root).card := by
  sorry

end RegularSampling
