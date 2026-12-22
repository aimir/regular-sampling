/-
  The weighted cost of SAR as an average over the objects (full_proof.md V.5): if `U ≤ A · N` at every visitable node,
  where `N(v)` is the number of objects below `v`, then the `U`-weighted cost is at most `A` times the sum, over the
  objects `b`, of the costs of the programs along `b`'s path. For SAR-FULL the objects are the d-regular graphs, so
  the expected cost of an attempt is at most `A` times the expected path cost of a uniform graph.
-/
import RegularSampling.Sampler.SAR

namespace RegularSampling

open scoped ENNReal

/-- The cost along the path of the object `b` below `v`: the costs of the programs (size exponent `e`) at the nodes
of the subtree of `v` whose subtree contains `b`, down to the first terminal node. -/
noncomputable def pathCost {ν β : Type} [DecidableEq β] (e : ℕ) (T : ExpTree ν β) (P : NodePrograms ν β) (b : β)
    (v : ν) : ℝ≥0∞ :=
  if b ∈ T.leaves v then
    (if P.isTerminal v then (P.term v).cost e
     else (P.step v).cost e + ∑ c ∈ (T.children v).attach, pathCost e T P b c)
  else 0
termination_by T.rank v
decreasing_by exact T.rank_lt v c.1 c.2

section PathCost
variable {ν β : Type} [DecidableEq β] (e : ℕ) (T : ExpTree ν β) (P : NodePrograms ν β) (U : ν → ℝ≥0∞)

theorem pathCost_of_not_mem {b : β} {v : ν} (h : b ∉ T.leaves v) : pathCost e T P b v = 0 := by
  rw [pathCost, ite_eq_right h]

theorem pathCost_terminal {b : β} {v : ν} (h : b ∈ T.leaves v) (ht : P.isTerminal v = true) :
    pathCost e T P b v = (P.term v).cost e := by
  rw [pathCost, ite_eq_left h, ite_eq_left ht]

theorem pathCost_step {b : β} {v : ν} (h : b ∈ T.leaves v) (ht : P.isTerminal v = false) :
    pathCost e T P b v = (P.step v).cost e + ∑ c ∈ T.children v, pathCost e T P b c := by
  rw [pathCost, ite_eq_left h, ite_eq_right (by simp [ht]), Finset.sum_attach (T.children v) (fun c => pathCost e T P b c)]

/-- **Weighted cost as a path average.** If `U w ≤ A · #(objects below w)` at every node visitable from `root`, then
the `U`-weighted cost at `root` is at most `A · Σ_b pathCost(b)`. -/
theorem weightedCost_le_pathCost (A : ℝ≥0∞) (root : ν)
    (hU : ∀ w, Visitable T P root w → U w ≤ A * (T.leaves w).card) :
    weightedCost e T P U root ≤ A * ∑ b ∈ T.leaves root, pathCost e T P b root := by
  suffices h : ∀ k, ∀ v, T.rank v = k → Visitable T P root v →
      weightedCost e T P U v ≤ A * ∑ b ∈ T.leaves v, pathCost e T P b v from h _ root rfl Visitable.root
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro v hk hv
  by_cases ht : P.isTerminal v = true
  · rw [weightedCost, ite_eq_left ht]
    have hsum : ∑ b ∈ T.leaves v, pathCost e T P b v = (T.leaves v).card * (P.term v).cost e := by
      rw [Finset.sum_congr rfl fun b hb => pathCost_terminal e T P hb ht, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, ← mul_assoc]
    gcongr
    exact hU v hv
  · have ht' : P.isTerminal v = false := by simpa using ht
    rw [weightedCost, ite_eq_right ht, Finset.sum_attach (T.children v) (fun c => weightedCost e T P U c)]
    -- children's bounds
    have hc : ∀ c ∈ T.children v, weightedCost e T P U c ≤ A * ∑ b ∈ T.leaves v, pathCost e T P b c := by
      intro c hcv
      have hlt := T.rank_lt v c hcv
      refine (ih (T.rank c) (hk ▸ hlt) c rfl (Visitable.child hv ht' hcv)).trans ?_
      have hsub : T.leaves c ⊆ T.leaves v := by
        rw [((T.leaves_partition v ⟨c, hcv⟩).2)]
        exact Finset.subset_biUnion_of_mem T.leaves hcv
      gcongr
    have hsum : ∑ b ∈ T.leaves v, pathCost e T P b v =
        (T.leaves v).card * (P.step v).cost e + ∑ c ∈ T.children v, ∑ b ∈ T.leaves v, pathCost e T P b c := by
      rw [Finset.sum_congr rfl fun b hb => pathCost_step e T P hb ht', Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, Finset.sum_comm]
    rw [hsum, mul_add, ← mul_assoc, Finset.mul_sum]
    gcongr with c hcv
    · exact hU v hv
    · exact hc c hcv

end PathCost

end RegularSampling
