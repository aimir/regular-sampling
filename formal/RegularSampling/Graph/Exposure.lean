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

/-- Expose `u` with residual neighbourhood `S`: decide the entries `(u, j)` and `(j, u)` for residual `j ≠ u`, and
the diagonal entry `(u, u)` (no loop). -/
def expose (v : RegNode n) (u : Fin n) (S : Finset (Fin n)) : RegNode n :=
  ⟨insert u v.E, fun i j =>
    if i = u ∧ j = u then false
    else if i = u ∧ j ∉ v.E ∧ j ≠ u then decide (j ∈ S)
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

/-! ### Entries of an exposed node -/

section ExposeEntries

variable {v : RegNode n} {u : Fin n} {S : Finset (Fin n)}

theorem expose_E : (expose v u S).E = insert u v.E := rfl

theorem expose_A_of_mem (hu : u ∉ v.E) {i j : Fin n} (h : i ∈ v.E ∨ j ∈ v.E) : (expose v u S).A i j = v.A i j := by
  have hi : i ∈ v.E → i ≠ u := fun hi he => hu (he ▸ hi)
  have hj : j ∈ v.E → j ≠ u := fun hj he => hu (he ▸ hj)
  simp only [expose]
  rcases h with h | h
  · simp [hi h, h]
  · simp [hj h, h]

theorem expose_A_u {j : Fin n} (hj : j ∉ v.E) (hju : j ≠ u) : (expose v u S).A u j = decide (j ∈ S) := by
  simp [expose, hj, hju]

theorem expose_A_u' {j : Fin n} (hj : j ∉ v.E) (hju : j ≠ u) : (expose v u S).A j u = decide (j ∈ S) := by
  simp [expose, hj, hju]

theorem expose_A_uu : (expose v u S).A u u = false := by simp [expose]

theorem expose_A_diag (hv : ∀ i, v.A i i = false) (i : Fin n) : (expose v u S).A i i = false := by
  by_cases h : i = u
  · subst h; exact expose_A_uu
  · simp [expose, h, hv i]

end ExposeEntries

theorem mem_cands {d : ℕ} {v : RegNode n} {u j : Fin n} :
    j ∈ cands d v u ↔ j ∉ v.E ∧ j ≠ u ∧ 0 < resDeg d v j := by
  simp only [cands, Finset.mem_filter, Finset.mem_erase, residual, Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto

/-- Splitting a row of an adjacency matrix at the exposed set. -/
theorem card_row_split (E : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = (E.filter p).card + ((Finset.univ \ E).filter p).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext j; by_cases hj : j ∈ E <;> simp [hj]
  · exact Finset.disjoint_filter_filter (Finset.disjoint_sdiff)

/-! ### Skeleton leaves (milestone M3) -/

theorem consistent_root (d : ℕ) : (root n).Consistent d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [root]

theorem consistent_child (d : ℕ) (rule : RegNode n → Option (Fin n)) (v : RegNode n) (hv : v.Consistent d) :
    ∀ c ∈ children d rule v, c.Consistent d := by
  classical
  intro c hc
  unfold children at hc
  split_ifs at hc with hres
  swap
  · simp at hc
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hc
  have hu0 := exposed_mem rule v hres
  generalize exposed rule v hres = u at hS hu0 ⊢
  have hu : u ∉ v.E := by simpa [residual] using hu0
  obtain ⟨hSc, hScard⟩ := Finset.mem_powersetCard.1 hS
  obtain ⟨h1, h2, h3, h4⟩ := hv
  refine ⟨?_, expose_A_diag h2, ?_, ?_⟩
  · -- symmetry on pairs meeting `insert u E`
    intro i j hij
    rw [expose_E, Finset.mem_insert, Finset.mem_insert] at hij
    by_cases hi : i ∈ v.E
    · rw [expose_A_of_mem hu (Or.inl hi), expose_A_of_mem hu (Or.inr hi)]; exact h1 i j (Or.inl hi)
    by_cases hj : j ∈ v.E
    · rw [expose_A_of_mem hu (Or.inr hj), expose_A_of_mem hu (Or.inl hj)]; exact h1 i j (Or.inr hj)
    by_cases hiu : i = u
    · rw [hiu]
      by_cases hju : j = u
      · rw [hju]
      · rw [expose_A_u hj hju, expose_A_u' hj hju]
    · have hju : j = u := by tauto
      rw [hju, expose_A_u' hi hiu, expose_A_u hi hiu]
  · -- every exposed vertex has `d` decided edges
    intro i hi
    rw [expose_E, Finset.mem_insert] at hi
    rcases hi with hi | hi
    · rw [hi]
      have hrow : (Finset.univ.filter fun j => (expose v u S).A u j = true) =
          S ∪ v.E.filter (fun j => v.A u j = true) := by
        ext j
        by_cases hjE : j ∈ v.E
        · have hjS : j ∉ S := fun h => (mem_cands.1 (hSc h)).1 hjE
          simp [expose_A_of_mem hu (Or.inr hjE), hjE, hjS]
        · by_cases hju : j = u
          · rw [hju]
            have : u ∉ S := fun h => (mem_cands.1 (hSc h)).2.1 rfl
            simp [expose_A_uu, this, hu]
          · simp [expose_A_u hjE hju, hjE]
      rw [hrow, Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun j hjS hjE =>
        (mem_cands.1 (hSc hjS)).1 (Finset.mem_filter.1 hjE).1), hScard]
      have hsym : v.E.filter (fun j => v.A u j = true) =
          v.E.filter (fun i => v.A i u = true) :=
        Finset.filter_congr fun j hj => by rw [h1 _ _ (Or.inr hj)]
      rw [hsym]
      have := h4 _ hu
      unfold resDeg
      omega
    · have : (Finset.univ.filter fun j => (expose v u S).A i j = true) =
          Finset.univ.filter fun j => v.A i j = true :=
        Finset.filter_congr fun j _ => by rw [expose_A_of_mem hu (Or.inl hi)]
      rw [this]; exact h3 i hi
  · -- every residual vertex has at most `d` decided edges
    intro j hj
    rw [expose_E, Finset.mem_insert, not_or] at hj
    obtain ⟨hju, hjE⟩ := hj
    rw [expose_E, Finset.filter_insert, expose_A_u hjE hju]
    have hE : v.E.filter (fun i => (expose v u S).A i j = true) =
        v.E.filter fun i => v.A i j = true :=
      Finset.filter_congr fun i hi => by rw [expose_A_of_mem hu (Or.inl hi)]
    by_cases hjS : j ∈ S
    · simp only [hjS, decide_true, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (fun h => hu (Finset.mem_filter.1 h).1), hE]
      have := (mem_cands.1 (hSc hjS)).2.2
      unfold resDeg at this
      omega
    · simp only [hjS, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hE]; exact h4 j hjE

/-- **The exposure tree partitions the completions** (for any exposure rule): at a node with a residual vertex, every
completion lies below exactly one child (the residual neighbourhood of the exposed vertex in that completion is a
candidate neighbourhood). -/
theorem completions_partition (d : ℕ) (rule : RegNode n → Option (Fin n)) (v : RegNode n)
    (hres : v.residual.Nonempty) :
    (∀ c₁ ∈ children d rule v, ∀ c₂ ∈ children d rule v, c₁ ≠ c₂ →
      Disjoint (completions d c₁) (completions d c₂)) ∧
    completions d v = (children d rule v).biUnion (completions d) := by
  classical
  have hch : children d rule v = (nbhds d v (exposed rule v hres)).image (expose v (exposed rule v hres)) := by
    unfold children; rw [dif_pos hres]
  have hu0 := exposed_mem rule v hres
  generalize exposed rule v hres = u at hch hu0
  have hu : u ∉ v.E := by simpa [residual] using hu0
  have hmem : ∀ (c : RegNode n) (G : Fin n → Fin n → Bool), G ∈ completions d c ↔
      G ∈ regAdj n d ∧ ∀ i j, (i ∈ c.E ∨ j ∈ c.E) → G i j = c.A i j := by
    intro c G; simp [completions]
  have hreg : ∀ G ∈ regAdj n d, IsRegAdj n d G := fun G hG => by simpa [regAdj] using hG
  refine ⟨?_, ?_⟩
  · -- different neighbourhoods give disjoint completions
    intro c₁ hc₁ c₂ hc₂ hne
    rw [hch] at hc₁ hc₂
    obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.1 hc₁
    obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.1 hc₂
    have hS : S₁ ≠ S₂ := fun h => hne (h ▸ rfl)
    refine Finset.disjoint_left.2 fun G hG₁ hG₂ => hS ?_
    rw [hmem] at hG₁ hG₂
    have h₁ := (Finset.mem_powersetCard.1 hS₁).1
    have h₂ := (Finset.mem_powersetCard.1 hS₂).1
    ext j
    by_cases hj : j ∈ cands d v u
    · obtain ⟨hjE, hju, -⟩ := mem_cands.1 hj
      have e₁ := hG₁.2 u j (Or.inl (Finset.mem_insert_self _ _))
      have e₂ := hG₂.2 u j (Or.inl (Finset.mem_insert_self _ _))
      rw [expose_A_u hjE hju] at e₁ e₂
      rw [e₁] at e₂
      simpa using e₂
    · exact ⟨fun h => absurd (h₁ h) hj, fun h => absurd (h₂ h) hj⟩
  · ext G
    rw [Finset.mem_biUnion, hch]
    constructor
    · intro hG
      rw [hmem] at hG
      obtain ⟨hGreg, hGA⟩ := hG
      obtain ⟨hsym, hdiag, hdeg⟩ := hreg G hGreg
      set S := (cands d v u).filter fun j => G u j = true with hSdef
      -- the residual neighbours of `u` in `G` are candidates
      have hres_nb : ∀ j, j ∉ v.E → G u j = true → j ∈ cands d v u := by
        intro j hjE hGj
        have hju : j ≠ u := fun h => by rw [h, hdiag] at hGj; exact Bool.false_ne_true hGj
        refine mem_cands.2 ⟨hjE, hju, ?_⟩
        -- `j` has at most `d - 1` decided edges: `u` is one more neighbour
        have hrow := hdeg j
        have hsub : insert u (v.E.filter fun i => v.A i j = true) ⊆ Finset.univ.filter fun i => G j i = true := by
          intro i hi
          rw [Finset.mem_insert] at hi
          rcases hi with hi | hi
          · rw [hi]; simp [hsym j u, hGj]
          · obtain ⟨hiE, hA⟩ := Finset.mem_filter.1 hi
            simp [hsym j i, hGA i j (Or.inl hiE), hA]
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (fun h => hu (Finset.mem_filter.1 h).1), hrow] at this
        unfold resDeg; omega
      have hSeq : S = (Finset.univ \ v.E).filter fun j => G u j = true := by
        ext j
        simp only [hSdef, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hj, hGj⟩; exact ⟨(mem_cands.1 hj).1, hGj⟩
        · rintro ⟨hjE, hGj⟩; exact ⟨hres_nb j hjE hGj, hGj⟩
      have hScard : S.card = resDeg d v u := by
        have hsplit := RegNode.card_row_split v.E (fun j => G u j = true)
        rw [hdeg u, ← hSeq] at hsplit
        have hEu : (v.E.filter fun j => G u j = true) = v.E.filter fun i => v.A i u = true :=
          Finset.filter_congr fun j hj => by rw [hsym, hGA j u (Or.inl hj)]
        rw [hEu] at hsplit
        unfold resDeg; omega
      refine ⟨expose v u S, Finset.mem_image.2 ⟨S, Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, hScard⟩, rfl⟩,
        (hmem _ _).2 ⟨hGreg, ?_⟩⟩
      intro i j hij
      rw [expose_E, Finset.mem_insert, Finset.mem_insert] at hij
      by_cases hi : i ∈ v.E
      · rw [expose_A_of_mem hu (Or.inl hi)]; exact hGA i j (Or.inl hi)
      by_cases hj : j ∈ v.E
      · rw [expose_A_of_mem hu (Or.inr hj)]; exact hGA i j (Or.inr hj)
      by_cases hiu : i = u
      · rw [hiu]
        by_cases hju : j = u
        · rw [hju, expose_A_uu, hdiag]
        · rw [expose_A_u hj hju]
          by_cases hGj : G u j = true
          · simp [hSdef, hGj, hres_nb j hj hGj]
          · simp [hSdef, hGj]
      · have hju : j = u := by tauto
        rw [hju, expose_A_u' hi hiu, hsym]
        by_cases hGi : G u i = true
        · simp [hSdef, hGi, hres_nb i hi hGi]
        · simp [hSdef, hGi]
    · rintro ⟨c, hc, hG⟩
      obtain ⟨S, -, rfl⟩ := Finset.mem_image.1 hc
      rw [hmem] at hG ⊢
      refine ⟨hG.1, fun i j hij => ?_⟩
      rw [hG.2 i j (by rw [expose_E]; rcases hij with h | h <;> simp [h]), expose_A_of_mem hu hij]

end RegNode

/-- The exposure tree for d-regular graphs on `Fin n` under the exposure rule `rule`. -/
noncomputable def regTree (n d : ℕ) (rule : RegNode n → Option (Fin n)) : ExpTree (RegNode n) (Fin n → Fin n → Bool) where
  children := RegNode.children d rule
  leaves := RegNode.completions d
  rank v := n - v.E.card
  rank_lt := RegNode.children_rank d rule
  leaves_partition v hne :=
    RegNode.completions_partition d rule v (RegNode.residual_nonempty_of_children d rule v hne)

/-- The completions of `v` are the graphs on the residual vertices with the residual degrees, filled in with the
decided entries of `v`. -/
theorem completions_eq_fill {n : ℕ} (d : ℕ) (v : RegNode n) (hv : v.Consistent d) :
    RegNode.completions d v = (DegSeqGraphs v.residual (v.resDeg d)).image v.fill ∧
      Set.InjOn v.fill (DegSeqGraphs v.residual (v.resDeg d)) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := hv
  have hR : ∀ i, i ∈ v.residual ↔ i ∉ v.E := fun i => by simp [RegNode.residual]
  have hDSG : ∀ H, H ∈ DegSeqGraphs v.residual (v.resDeg d) ↔ (∀ i j, H i j = H j i) ∧ (∀ i, H i i = false) ∧
      (∀ i j, i ∉ v.residual → H i j = false) ∧
      ∀ i ∈ v.residual, (Finset.univ.filter fun j => H i j = true).card = v.resDeg d i := fun H => by
    simp [DegSeqGraphs]
  -- graphs on the residual vertices vanish on pairs meeting `E`
  have hvan : ∀ H ∈ DegSeqGraphs v.residual (v.resDeg d), ∀ i j, (i ∈ v.E ∨ j ∈ v.E) → H i j = false := by
    intro H hH i j hij
    obtain ⟨hs, -, hz, -⟩ := (hDSG H).1 hH
    rcases hij with hi | hj
    · exact hz i j (by rw [hR]; exact not_not.2 hi)
    · rw [hs]; exact hz j i (by rw [hR]; exact not_not.2 hj)
  have hsymE : ∀ i, (v.E.filter fun j => v.A i j = true) = v.E.filter fun k => v.A k i = true := fun i =>
    Finset.filter_congr fun j hj => by rw [h1 i j (Or.inr hj)]
  refine ⟨?_, ?_⟩
  · ext G
    simp only [RegNode.completions, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hGreg, hGA⟩
      have hG : IsRegAdj n d G := by simpa [regAdj] using hGreg
      obtain ⟨hs, hdg, hdeg⟩ := hG
      refine ⟨fun i j => if i ∈ v.E ∨ j ∈ v.E then false else G i j, (hDSG _).2 ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro i j; by_cases h : i ∈ v.E ∨ j ∈ v.E
        · have h' : j ∈ v.E ∨ i ∈ v.E := h.symm
          simp [h, h']
        · have h' : ¬ (j ∈ v.E ∨ i ∈ v.E) := fun h'' => h h''.symm
          simp only [h, h', ↓reduceIte]; exact hs i j
      · intro i; by_cases h : i ∈ v.E <;> simp [h, hdg]
      · intro i j hi; rw [hR, not_not] at hi; simp [hi]
      · intro i hi
        rw [hR] at hi
        have hsplit := RegNode.card_row_split v.E (fun j => G i j = true)
        rw [hdeg i] at hsplit
        have hE : (v.E.filter fun j => G i j = true) = v.E.filter fun k => v.A k i = true :=
          Finset.filter_congr fun j hj => by rw [hs, hGA j i (Or.inl hj)]
        have hres : (Finset.univ.filter fun j => (if i ∈ v.E ∨ j ∈ v.E then false else G i j) = true) =
            (Finset.univ \ v.E).filter fun j => G i j = true := by
          ext j; by_cases hj : j ∈ v.E <;> simp [hi, hj]
        rw [hres]; rw [hE] at hsplit
        unfold RegNode.resDeg; omega
      · funext i j
        by_cases h : i ∈ v.E ∨ j ∈ v.E
        · simp only [RegNode.fill, h, ↓reduceIte]; exact (hGA i j h).symm
        · simp [RegNode.fill, h]
    · rintro ⟨H, hH, rfl⟩
      obtain ⟨hs, hdg, hz, hdeg⟩ := (hDSG H).1 hH
      refine ⟨?_, fun i j hij => by simp [RegNode.fill, hij]⟩
      simp only [regAdj, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_⟩
      · by_cases h : i ∈ v.E ∨ j ∈ v.E
        · have h' : j ∈ v.E ∨ i ∈ v.E := h.symm
          simp only [RegNode.fill, h, h', ↓reduceIte]; exact h1 i j h
        · have h' : ¬ (j ∈ v.E ∨ i ∈ v.E) := fun h'' => h h''.symm
          simp only [RegNode.fill, h, h', ↓reduceIte]; exact hs i j
      · by_cases h : i ∈ v.E <;> simp [RegNode.fill, h, h2, hdg]
      · by_cases hi : i ∈ v.E
        · have : (Finset.univ.filter fun j => v.fill H i j = true) = Finset.univ.filter fun j => v.A i j = true :=
            Finset.filter_congr fun j _ => by simp [RegNode.fill, hi]
          rw [this]; exact h3 i hi
        · have hsplit := RegNode.card_row_split v.E (fun j => v.fill H i j = true)
          have hE : (v.E.filter fun j => v.fill H i j = true) = v.E.filter fun k => v.A k i = true := by
            rw [← hsymE]; exact Finset.filter_congr fun j hj => by simp [RegNode.fill, hj]
          have hres : ((Finset.univ \ v.E).filter fun j => v.fill H i j = true) =
              Finset.univ.filter fun j => H i j = true := by
            ext j
            by_cases hj : j ∈ v.E
            · simp [hj, hvan H hH i j (Or.inr hj)]
            · simp [RegNode.fill, hi, hj]
          rw [hsplit, hE, hres, hdeg i (by rw [hR]; exact hi)]
          have := h4 i hi
          unfold RegNode.resDeg; omega
  · intro H₁ h₁ H₂ h₂ he
    funext i j
    by_cases h : i ∈ v.E ∨ j ∈ v.E
    · rw [hvan H₁ h₁ i j h, hvan H₂ h₂ i j h]
    · have := congrFun (congrFun he i) j
      simpa [RegNode.fill, h] using this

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

/-- Complementing a `k`-regular graph gives an `(n − 1 − k)`-regular graph. -/
theorem complAdj_mem_regAdj {n k : ℕ} (hk : k ≤ n - 1) {A : Fin n → Fin n → Bool} (hA : A ∈ regAdj n k) :
    complAdj A ∈ regAdj n (n - 1 - k) := by
  classical
  simp only [regAdj, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
  obtain ⟨hs, hdg, hdeg⟩ := hA
  refine ⟨fun i j => ?_, fun i => by simp [complAdj, hdg], fun i => ?_⟩
  · by_cases h : i = j
    · subst h; rfl
    · simp [complAdj, h, Ne.symm h, hs i j]
  · have hsub : (Finset.univ.filter fun j => A i j = true) ⊆ Finset.univ.erase i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_erase.2 ⟨fun h => by rw [h, hdg] at hj; exact Bool.false_ne_true hj, Finset.mem_univ _⟩
    have hc : (Finset.univ.filter fun j => complAdj A i j = true) =
        Finset.univ.erase i \ Finset.univ.filter fun j => A i j = true := by
      ext j
      by_cases h : j = i
      · subst h; simp [complAdj, hdg]
      · simp [complAdj, Ne.symm h, h]
    rw [hc, Finset.card_sdiff_of_subset hsub, hdeg i, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]

/-- Complementation maps the (n − 1 − d)-regular graphs onto the d-regular graphs (when the latter exist; for
`n = 0` both sets are the single empty matrix). -/
theorem complAdj_regAdj (n d : ℕ) (hne : (regAdj n d).Nonempty) :
    (regAdj n (n - 1 - d)).image complAdj = regAdj n d := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- both sets contain the single matrix on `Fin 0`
    have hall : ∀ k, regAdj 0 k = Finset.univ := fun k => by
      ext A; simp [regAdj, IsRegAdj]
    rw [hall, hall]
    ext A; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨A, Subsingleton.elim _ _⟩
  · have hd : d ≤ n - 1 := le_of_regAdj_nonempty hn hne
    ext B
    constructor
    · intro hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
      have := complAdj_mem_regAdj (Nat.sub_le (n - 1) d) hA
      rwa [Nat.sub_sub_self hd] at this
    · intro hB
      exact Finset.mem_image.2 ⟨complAdj B, complAdj_mem_regAdj hd hB, complAdj_complAdj B⟩

end RegularSampling
