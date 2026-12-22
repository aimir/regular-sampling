/-
  The exposure tree for labelled d-regular graphs on `Fin n` (full_proof.md I.1): a node has its first `k` rows
  decided; a child decides row `k` (and, by symmetry, column `k`) on the columns `j > k`.
-/
import RegularSampling.Statement
import RegularSampling.Sampler.SAR

namespace RegularSampling

/-- A node of the exposure tree: the rows `i < k` of the adjacency matrix `A` are decided above the diagonal; all other
entries of `A` are ignored (the rest of a graph follows by symmetry). -/
structure RegNode (n : ℕ) where
  k : ℕ
  A : Fin n → Fin n → Bool
  deriving DecidableEq

/-- The root: nothing decided. -/
def rootNode (n : ℕ) : RegNode n := ⟨0, fun _ _ => false⟩

/-- The child of `v` that sets row `k` and column `k` to `r` on the indices `j > k`. -/
def childOf {n : ℕ} (v : RegNode n) (r : Fin n → Bool) : RegNode n :=
  ⟨v.k + 1, fun i j =>
    if i.val = v.k ∧ v.k < j.val then r j
    else if j.val = v.k ∧ v.k < i.val then r i
    else v.A i j⟩

/-- Children: all choices of row `k` (none once all rows are decided). -/
def regChildren {n : ℕ} (v : RegNode n) : Finset (RegNode n) :=
  if v.k < n then (Finset.univ : Finset (Fin n → Bool)).image (childOf v) else ∅

open Classical in
/-- The d-regular graphs that agree with the decided entries of `v` (rows `i < k`, columns `j > i`). -/
noncomputable def completions (n d : ℕ) (v : RegNode n) : Finset (Fin n → Fin n → Bool) :=
  (regAdj n d).filter (fun G => ∀ i j : Fin n, i.val < v.k → i.val < j.val → G i j = v.A i j)

theorem regChildren_rank {n : ℕ} (v : RegNode n) : ∀ c ∈ regChildren v, n - c.k < n - v.k := by
  intro c hc
  unfold regChildren at hc
  split_ifs at hc with h
  · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hc
    simp only [childOf]
    omega
  · simp at hc

/-- **Skeleton leaf.** The children's completions partition the completions of an internal node. -/
theorem completions_partition (n d : ℕ) (v : RegNode n) (hne : (regChildren v).Nonempty) :
    (∀ c₁ ∈ regChildren v, ∀ c₂ ∈ regChildren v, c₁ ≠ c₂ →
      Disjoint (completions n d c₁) (completions n d c₂)) ∧
    completions n d v = (regChildren v).biUnion (completions n d) := by
  sorry

/-- The exposure tree for d-regular graphs on `Fin n`. -/
noncomputable def regTree (n d : ℕ) : ExpTree (RegNode n) (Fin n → Fin n → Bool) where
  children := regChildren
  leaves := completions n d
  rank v := n - v.k
  rank_lt := regChildren_rank
  leaves_partition v hne := completions_partition n d v hne

theorem completions_root (n d : ℕ) : completions n d (rootNode n) = regAdj n d := by
  simp [completions, rootNode]

end RegularSampling
