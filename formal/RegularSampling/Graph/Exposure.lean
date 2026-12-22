/-
  The vertex-exposure tree for labelled d-regular graphs on `Fin n` (full_proof.md I.1), with an arbitrary
  deterministic exposure rule. A node records the exposed vertices `E` and the decided entries of the adjacency
  matrix (the pairs meeting `E`); a child exposes one residual vertex `u` by choosing its residual neighbourhood `S`.
-/
import RegularSampling.Statement
import RegularSampling.Sampler.SAR

namespace RegularSampling

/-- A node: the exposed vertices `E`, and an adjacency matrix `A` whose entries on pairs meeting `E` are decided
(the other entries are `false` and ignored). -/
structure RegNode (n : ℕ) where
  E : Finset (Fin n)
  A : Fin n → Fin n → Bool
  deriving DecidableEq

open Classical in
/-- The simple graphs on `R ⊆ Fin n` with degrees `y` (adjacency matrices on `Fin n`, empty outside `R`). -/
noncomputable def DegSeqGraphs {n : ℕ} (R : Finset (Fin n)) (y : Fin n → ℕ) : Finset (Fin n → Fin n → Bool) :=
  Finset.univ.filter fun H =>
    (∀ i j, H i j = H j i) ∧ (∀ i, H i i = false) ∧ (∀ i j, i ∉ R → H i j = false) ∧
      ∀ i ∈ R, (Finset.univ.filter fun j => H i j = true).card = y i

namespace RegNode

variable {n : ℕ}

/-- The root: nothing exposed. -/
def root (n : ℕ) : RegNode n := ⟨∅, fun _ _ => false⟩

/-- The residual (unexposed) vertices. -/
def residual (v : RegNode n) : Finset (Fin n) := Finset.univ \ v.E

/-- The number of residual vertices. -/
def m (v : RegNode n) : ℕ := v.residual.card

/-- Residual degree of `j` for target degree `d`: `d` minus the number of decided edges at `j`. -/
def resDeg (d : ℕ) (v : RegNode n) (j : Fin n) : ℕ :=
  d - (v.E.filter (fun i => v.A i j = true)).card

/-- Expose `u` with residual neighbourhood `S`: decide the entries `(u, j)` and `(j, u)` for residual `j ≠ u`. -/
def expose (v : RegNode n) (u : Fin n) (S : Finset (Fin n)) : RegNode n :=
  ⟨insert u v.E, fun i j =>
    if i = u ∧ j ∉ v.E ∧ j ≠ u then decide (j ∈ S)
    else if j = u ∧ i ∉ v.E ∧ i ≠ u then decide (i ∈ S)
    else v.A i j⟩

/-- The vertex exposed at `v` (which has a residual vertex) by the rule `rule`: `rule v` if it is a residual vertex,
otherwise the least residual vertex. -/
def exposed (rule : RegNode n → Option (Fin n)) (v : RegNode n) (h : v.residual.Nonempty) : Fin n :=
  match rule v with
  | some u => if u ∈ v.residual then u else v.residual.min' h
  | none => v.residual.min' h

/-- The possible neighbours of the exposed vertex `u`: the other residual vertices of positive residual degree. -/
def cands (d : ℕ) (v : RegNode n) (u : Fin n) : Finset (Fin n) :=
  (v.residual.erase u).filter fun j => 0 < v.resDeg d j

/-- The candidate neighbourhoods of the exposed vertex `u`: sets of `y_u` possible neighbours. -/
def nbhds (d : ℕ) (v : RegNode n) (u : Fin n) : Finset (Finset (Fin n)) :=
  (cands d v u).powersetCard (v.resDeg d u)

/-- The children of `v` (none at a leaf). -/
def children (d : ℕ) (rule : RegNode n → Option (Fin n)) (v : RegNode n) : Finset (RegNode n) :=
  if h : v.residual.Nonempty then (nbhds d v (exposed rule v h)).image (expose v (exposed rule v h)) else ∅

open Classical in
/-- The d-regular graphs that agree with the decided entries of `v`. -/
noncomputable def completions (d : ℕ) (v : RegNode n) : Finset (Fin n → Fin n → Bool) :=
  (regAdj n d).filter (fun G => ∀ i j : Fin n, (i ∈ v.E ∨ j ∈ v.E) → G i j = v.A i j)

/-- The full adjacency matrix made of the decided entries of `v` and a graph `H` on the residual vertices. -/
def fill (v : RegNode n) (H : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  fun i j => if i ∈ v.E ∨ j ∈ v.E then v.A i j else H i j

theorem residual_nonempty_of_children (d : ℕ) (rule : RegNode n → Option (Fin n)) (v : RegNode n)
    (h : (children d rule v).Nonempty) : v.residual.Nonempty := by
  unfold children at h
  split_ifs at h with hr
  · exact hr
  · simp at h

theorem exposed_mem (rule : RegNode n → Option (Fin n)) (v : RegNode n) (h : v.residual.Nonempty) :
    exposed rule v h ∈ v.residual := by
  unfold exposed
  split
  · split_ifs with h'
    · exact h'
    · exact Finset.min'_mem _ h
  · exact Finset.min'_mem _ h

theorem children_rank (d : ℕ) (rule : RegNode n → Option (Fin n)) (v : RegNode n) :
    ∀ c ∈ children d rule v, n - c.E.card < n - v.E.card := by
  intro c hc
  unfold children at hc
  split_ifs at hc with h
  · obtain ⟨S, -, rfl⟩ := Finset.mem_image.1 hc
    have hu : exposed rule v h ∉ v.E := by simpa [residual] using exposed_mem rule v h
    simp only [expose, Finset.card_insert_of_notMem hu]
    have : v.E.card < n := by
      obtain ⟨w, hw⟩ := h
      have hlt : v.E ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.2
        ⟨Finset.subset_univ _, fun he => by simp [residual, he] at hw⟩
      simpa using Finset.card_lt_card hlt
    omega
  · simp at hc

/-- A node is consistent with degree `d` if its decided entries are symmetric and loopless, every exposed vertex has
exactly `d` decided edges, and every residual vertex at most `d`. Every node of the exposure tree is consistent. -/
def Consistent (d : ℕ) (v : RegNode n) : Prop :=
  (∀ i j, (i ∈ v.E ∨ j ∈ v.E) → v.A i j = v.A j i) ∧ (∀ i, v.A i i = false) ∧
    (∀ i ∈ v.E, (Finset.univ.filter fun j => v.A i j = true).card = d) ∧
    ∀ j ∉ v.E, (v.E.filter fun i => v.A i j = true).card ≤ d

/-! ### Skeleton leaves (milestone M3) -/

theorem consistent_root (d : ℕ) : (root n).Consistent d := by
  sorry

theorem consistent_child (d : ℕ) (rule : RegNode n → Option (Fin n)) (v : RegNode n) (hv : v.Consistent d) :
    ∀ c ∈ children d rule v, c.Consistent d := by
  sorry

/-- **The exposure tree partitions the completions** (for any exposure rule): at a node with a residual vertex, every
completion lies below exactly one child (the residual neighbourhood of the exposed vertex in that completion is a
candidate neighbourhood). -/
theorem completions_partition (d : ℕ) (rule : RegNode n → Option (Fin n)) (v : RegNode n)
    (hres : v.residual.Nonempty) :
    (∀ c₁ ∈ children d rule v, ∀ c₂ ∈ children d rule v, c₁ ≠ c₂ →
      Disjoint (completions d c₁) (completions d c₂)) ∧
    completions d v = (children d rule v).biUnion (completions d) := by
  sorry

end RegNode

/-- The exposure tree for d-regular graphs on `Fin n` under the exposure rule `rule`. -/
noncomputable def regTree (n d : ℕ) (rule : RegNode n → Option (Fin n)) : ExpTree (RegNode n) (Fin n → Fin n → Bool) where
  children := RegNode.children d rule
  leaves := RegNode.completions d
  rank v := n - v.E.card
  rank_lt := RegNode.children_rank d rule
  leaves_partition v hne :=
    RegNode.completions_partition d rule v (RegNode.residual_nonempty_of_children d rule v hne)

/-- **Skeleton leaf.** The completions of `v` are the graphs on the residual vertices with the residual degrees,
filled in with the decided entries of `v`. -/
theorem completions_eq_fill {n : ℕ} (d : ℕ) (v : RegNode n) (hv : v.Consistent d) :
    RegNode.completions d v = (DegSeqGraphs v.residual (v.resDeg d)).image v.fill ∧
      Set.InjOn v.fill (DegSeqGraphs v.residual (v.resDeg d)) := by
  sorry

theorem completions_root (n d : ℕ) : RegNode.completions d (RegNode.root n) = regAdj n d := by
  simp [RegNode.completions, RegNode.root]

/-! ### Complementation (d > (n − 1)/2 is reduced to n − 1 − d) -/

/-- Complement off the diagonal (the diagonal is kept, so this is an involution). -/
def complAdj {n : ℕ} (A : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  fun i j => if i = j then A i j else !A i j

theorem complAdj_complAdj {n : ℕ} (A : Fin n → Fin n → Bool) : complAdj (complAdj A) = A := by
  funext i j; by_cases h : i = j <;> simp [complAdj, h]

theorem complAdj_injective {n : ℕ} : Function.Injective (complAdj (n := n)) :=
  Function.LeftInverse.injective complAdj_complAdj

/-- **Skeleton leaf.** Complementation maps the (n − 1 − d)-regular graphs onto the d-regular graphs (when the
latter exist; for `n = 0` both sets are the single empty matrix). -/
theorem complAdj_regAdj (n d : ℕ) (hne : (regAdj n d).Nonempty) :
    (regAdj n (n - 1 - d)).image complAdj = regAdj n d := by
  sorry

/-- A d-regular graph on `n ≥ 1` vertices has `d ≤ n − 1`. -/
theorem le_of_regAdj_nonempty {n d : ℕ} (hn : 0 < n) (hne : (regAdj n d).Nonempty) : d ≤ n - 1 := by
  obtain ⟨A, hA⟩ := hne
  simp only [regAdj, Finset.mem_filter, Finset.mem_univ, true_and] at hA
  obtain ⟨-, hdiag, hrow⟩ := hA
  let i : Fin n := ⟨0, hn⟩
  rw [← hrow i]
  have hsub : (Finset.univ.filter fun j => A i j = true) ⊆ Finset.univ.erase i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩
    rw [h, hdiag i] at hj
    exact Bool.false_ne_true hj
  calc _ ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
    _ = n - 1 := by simp

end RegularSampling
