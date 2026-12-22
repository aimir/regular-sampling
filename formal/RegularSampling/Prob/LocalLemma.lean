/-
  The lopsided Lovász local lemma (Erdős–Spencer), in counting form on a finite set of outcomes with the uniform
  measure. This is the form of [LS] Theorem 1 (Lu–Székely, arXiv:0905.3983) that FB-INIT uses, with the explicit
  weights `x_i` left to the caller (FB-INIT takes `x_i = 2 Pr(A_i)`, i.e. `y = 2`).

  Events are finite sets `A i`, outcomes are drawn from `U`. A relation `Γ` is a *negative dependency graph* when, for
  every event `A i` and every family `S` of events not adjacent to `i`,
  `Pr(A_i ∧ ⋀_{j ∈ S} Ā_j) ≤ Pr(A_i) Pr(⋀_{j ∈ S} Ā_j)`.
-/
import Mathlib

namespace RegularSampling

namespace LLL

variable {Ω ι : Type*} [DecidableEq Ω] [DecidableEq ι]

/-- The outcomes of `U` avoiding every event of `S`. -/
def avoid (U : Finset Ω) (A : ι → Finset Ω) (S : Finset ι) : Finset Ω :=
  U.filter fun ω => ∀ i ∈ S, ω ∉ A i

variable {U : Finset Ω} {A : ι → Finset Ω}

omit [DecidableEq ι] in
theorem avoid_empty : avoid U A ∅ = U := by
  simp [avoid]

omit [DecidableEq ι] in
theorem avoid_subset (S : Finset ι) : avoid U A S ⊆ U := Finset.filter_subset _ _

omit [DecidableEq ι] in
theorem avoid_anti {S T : Finset ι} (h : S ⊆ T) : avoid U A T ⊆ avoid U A S := by
  intro ω hω
  simp only [avoid, Finset.mem_filter] at hω ⊢
  exact ⟨hω.1, fun i hi => hω.2 i (h hi)⟩

/-- Avoiding one more event: `|avoid (S ∪ {j})| = |avoid S| − |A_j ∩ avoid S|`. -/
theorem card_avoid_insert (S : Finset ι) (j : ι) :
    (avoid U A (insert j S)).card + (A j ∩ avoid U A S).card = (avoid U A S).card := by
  have h : avoid U A (insert j S) = (avoid U A S).filter fun ω => ω ∉ A j := by
    ext ω
    simp only [avoid, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
    tauto
  have h2 : A j ∩ avoid U A S = (avoid U A S).filter fun ω => ω ∈ A j := by
    ext ω
    simp only [Finset.mem_inter, Finset.mem_filter]
    tauto
  rw [h, h2, add_comm, Finset.card_filter_add_card_filter_not]

omit [DecidableEq ι] in
theorem inter_avoid_of_mem {S : Finset ι} {i : ι} (hi : i ∈ S) : A i ∩ avoid U A S = ∅ := by
  ext ω
  simp only [avoid, Finset.mem_inter, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hA _ h
  exact h i hi hA

section Main

variable (U A) (I : Finset ι) (Γ : ι → ι → Prop) [DecidableRel Γ] (x : ι → ℝ)

/-- The hypotheses of the lopsided local lemma: weights in `[0, 1]`, `Γ` a negative dependency graph, and
`Pr(A_i) ≤ x_i Π_{j ∼ i} (1 − x_j)`. -/
structure Hyp : Prop where
  x_nonneg : ∀ i ∈ I, 0 ≤ x i
  x_le_one : ∀ i ∈ I, x i ≤ 1
  lop : ∀ i ∈ I, ∀ S ⊆ I, (∀ j ∈ S, ¬ Γ i j) →
    ((A i ∩ avoid U A S).card : ℝ) * U.card ≤ (U ∩ A i).card * (avoid U A S).card
  prob : ∀ i ∈ I, ((U ∩ A i).card : ℝ) ≤ x i * (∏ j ∈ I.filter (Γ i), (1 - x j)) * U.card

variable {U A I Γ x}

/-- The induction of the local lemma: for every `S ⊆ I`, (a) `Pr(A_i | avoid S) ≤ x_i` and (b) the chain bound
`|avoid S| ≥ Π_{S ∖ R} (1 − x) |avoid R|` for `R ⊆ S`. -/
theorem induction (h : Hyp U A I Γ x) : ∀ S ⊆ I,
    (∀ i ∈ I, ((A i ∩ avoid U A S).card : ℝ) ≤ x i * (avoid U A S).card) ∧
      ∀ R ⊆ S, (∏ j ∈ S \ R, (1 - x j)) * (avoid U A R).card ≤ (avoid U A S).card := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  intro hS
  -- (b) the chain bound, from (a) on smaller sets
  have hchain : ∀ R ⊆ S, (∏ j ∈ S \ R, (1 - x j)) * (avoid U A R).card ≤ (avoid U A S).card := by
    intro R hR
    by_cases hRS : R = S
    · subst hRS; simp
    obtain ⟨j, hjS, hjR⟩ : ∃ j ∈ S, j ∉ R := by
      by_contra hc
      push Not at hc
      exact hRS (Finset.Subset.antisymm hR hc)
    set S' := S.erase j with hS'
    have hS'lt : S' ⊂ S := Finset.erase_ssubset hjS
    have hS'I : S' ⊆ I := (Finset.erase_subset _ _).trans hS
    obtain ⟨ha, hb⟩ := ih S' hS'lt hS'I
    have hRS' : R ⊆ S' := fun r hr => Finset.mem_erase.2 ⟨fun h => hjR (h ▸ hr), hR hr⟩
    have hins : insert j S' = S := Finset.insert_erase hjS
    have hcard := card_avoid_insert (U := U) (A := A) S' j
    rw [hins] at hcard
    have hjI : j ∈ I := hS hjS
    have hA := ha j hjI
    have hprod : ∏ j ∈ S \ R, (1 - x j) = (1 - x j) * ∏ j ∈ S' \ R, (1 - x j) := by
      have : S \ R = insert j (S' \ R) := by
        ext k
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, S']
        constructor
        · rintro ⟨hk, hkR⟩
          by_cases hkj : k = j
          · exact Or.inl hkj
          · exact Or.inr ⟨⟨hkj, hk⟩, hkR⟩
        · rintro (rfl | ⟨⟨_, hk⟩, hkR⟩)
          · exact ⟨hjS, hjR⟩
          · exact ⟨hk, hkR⟩
      rw [this, Finset.prod_insert (by simp [S'])]
    rw [hprod]
    have hx1 : 0 ≤ 1 - x j := by linarith [h.x_le_one j hjI]
    have hcard' : ((avoid U A S).card : ℝ) = (avoid U A S').card - (A j ∩ avoid U A S').card := by
      rw [← hcard]; push_cast; ring
    calc (1 - x j) * (∏ j ∈ S' \ R, (1 - x j)) * (avoid U A R).card
        = (1 - x j) * ((∏ j ∈ S' \ R, (1 - x j)) * (avoid U A R).card) := by ring
      _ ≤ (1 - x j) * (avoid U A S').card := mul_le_mul_of_nonneg_left (hb R hRS') hx1
      _ ≤ (avoid U A S).card := by rw [hcard']; nlinarith
  refine ⟨fun i hi => ?_, hchain⟩
  -- (a) split `S` into the neighbours `S₁` and the rest `S₂` of `i`
  set S2 := S.filter fun j => ¬ Γ i j with hS2
  have hS2S : S2 ⊆ S := Finset.filter_subset _ _
  have hS2I : S2 ⊆ I := hS2S.trans hS
  have hsd : S \ S2 = S.filter (Γ i) := by
    ext k
    simp only [S2, Finset.mem_sdiff, Finset.mem_filter, not_and, not_not]
    tauto
  have hc := hchain S2 hS2S
  rw [hsd] at hc
  have hlop := h.lop i hi S2 hS2I fun j hj => (Finset.mem_filter.1 hj).2
  have hP := h.prob i hi
  have hxi := h.x_nonneg i hi
  have hsub : ((A i ∩ avoid U A S).card : ℝ) ≤ (A i ∩ avoid U A S2).card := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left (avoid_anti hS2S))
  -- `Π_{j ∼ i} (1 − x_j) ≤ Π_{j ∈ S₁} (1 − x_j)`
  have hprod : (∏ j ∈ I.filter (Γ i), (1 - x j)) ≤ ∏ j ∈ S.filter (Γ i), (1 - x j) := by
    have hsubI : S.filter (Γ i) ⊆ I.filter (Γ i) := Finset.filter_subset_filter _ hS
    rw [← Finset.prod_sdiff hsubI]
    have h1 : ∏ j ∈ I.filter (Γ i) \ S.filter (Γ i), (1 - x j) ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj => by
        have : j ∈ I := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hj).1).1
        linarith [h.x_le_one j this]) (fun j hj => by
        have : j ∈ I := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hj).1).1
        linarith [h.x_nonneg j this])
    have h2 : 0 ≤ ∏ j ∈ S.filter (Γ i), (1 - x j) :=
      Finset.prod_nonneg fun j hj => by linarith [h.x_le_one j (hS (Finset.mem_filter.1 hj).1)]
    nlinarith
  have hprod0 : 0 ≤ ∏ j ∈ I.filter (Γ i), (1 - x j) :=
    Finset.prod_nonneg fun j hj => by linarith [h.x_le_one j (Finset.mem_filter.1 hj).1]
  rcases Nat.eq_zero_or_pos U.card with hU | hU
  · have hU0 : U = ∅ := Finset.card_eq_zero.1 hU
    have : avoid U A S = ∅ := Finset.subset_empty.1 (hU0 ▸ avoid_subset S)
    simp [this]
  have hU' : (0 : ℝ) < U.card := by exact_mod_cast hU
  -- `|A_i ∩ avoid S₂| ≤ x_i Π_{j ∼ i}(1 − x_j) |avoid S₂|`
  have h2 : ((A i ∩ avoid U A S2).card : ℝ) ≤ x i * (∏ j ∈ I.filter (Γ i), (1 - x j)) * (avoid U A S2).card := by
    have : ((A i ∩ avoid U A S2).card : ℝ) * U.card ≤
        (x i * (∏ j ∈ I.filter (Γ i), (1 - x j)) * (avoid U A S2).card) * U.card := by
      calc ((A i ∩ avoid U A S2).card : ℝ) * U.card ≤ (U ∩ A i).card * (avoid U A S2).card := hlop
        _ ≤ (x i * (∏ j ∈ I.filter (Γ i), (1 - x j)) * U.card) * (avoid U A S2).card :=
          mul_le_mul_of_nonneg_right hP (Nat.cast_nonneg _)
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hU'
  calc ((A i ∩ avoid U A S).card : ℝ) ≤ (A i ∩ avoid U A S2).card := hsub
    _ ≤ x i * (∏ j ∈ I.filter (Γ i), (1 - x j)) * (avoid U A S2).card := h2
    _ ≤ x i * (∏ j ∈ S.filter (Γ i), (1 - x j)) * (avoid U A S2).card := by
        gcongr
    _ = x i * ((∏ j ∈ S.filter (Γ i), (1 - x j)) * (avoid U A S2).card) := by ring
    _ ≤ x i * (avoid U A S).card := mul_le_mul_of_nonneg_left hc hxi

/-- **The lopsided local lemma**: `|avoid S| ≥ Π_{i ∈ S} (1 − x_i) |U|`. -/
theorem card_avoid_ge (h : Hyp U A I Γ x) {S : Finset ι} (hS : S ⊆ I) :
    (∏ i ∈ S, (1 - x i)) * U.card ≤ (avoid U A S).card := by
  have := (induction h S hS).2 ∅ (Finset.empty_subset _)
  rwa [Finset.sdiff_empty, avoid_empty] at this

/-- **Conditioning on a further event `B`** that is negatively dependent on the events not adjacent to it:
`Pr(B | avoid I) ≤ Pr(B) / Π_{j ∼ B} (1 − x_j)`, in the form
`|B ∩ avoid I| · Π_{j ∼ B} (1 − x_j) · |U| ≤ |U ∩ B| · |avoid I|`. -/
theorem card_inter_avoid_le (h : Hyp U A I Γ x) (B : Finset Ω) (ΓB : ι → Prop) [DecidablePred ΓB]
    (hlopB : ∀ S ⊆ I, (∀ j ∈ S, ¬ ΓB j) →
      ((B ∩ avoid U A S).card : ℝ) * U.card ≤ (U ∩ B).card * (avoid U A S).card) :
    ((B ∩ avoid U A I).card : ℝ) * (∏ j ∈ I.filter ΓB, (1 - x j)) * U.card ≤
      (U ∩ B).card * (avoid U A I).card := by
  set S2 := I.filter fun j => ¬ ΓB j
  have hS2I : S2 ⊆ I := Finset.filter_subset _ _
  have hsd : I \ S2 = I.filter ΓB := by
    ext k
    simp only [S2, Finset.mem_sdiff, Finset.mem_filter, not_and, not_not]
    tauto
  have hc := (induction h I subset_rfl).2 S2 hS2I
  rw [hsd] at hc
  have hl := hlopB S2 hS2I fun j hj => (Finset.mem_filter.1 hj).2
  have hsub : ((B ∩ avoid U A I).card : ℝ) ≤ (B ∩ avoid U A S2).card := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left (avoid_anti hS2I))
  have hp0 : 0 ≤ ∏ j ∈ I.filter ΓB, (1 - x j) :=
    Finset.prod_nonneg fun j hj => by linarith [h.x_le_one j (Finset.mem_filter.1 hj).1]
  calc ((B ∩ avoid U A I).card : ℝ) * (∏ j ∈ I.filter ΓB, (1 - x j)) * U.card
      ≤ ((B ∩ avoid U A S2).card : ℝ) * (∏ j ∈ I.filter ΓB, (1 - x j)) * U.card := by gcongr
    _ = ((B ∩ avoid U A S2).card * U.card : ℝ) * (∏ j ∈ I.filter ΓB, (1 - x j)) := by ring
    _ ≤ ((U ∩ B).card * (avoid U A S2).card : ℝ) * (∏ j ∈ I.filter ΓB, (1 - x j)) := by gcongr
    _ = (U ∩ B).card * ((∏ j ∈ I.filter ΓB, (1 - x j)) * (avoid U A S2).card) := by ring
    _ ≤ (U ∩ B).card * (avoid U A I).card := by gcongr

end Main

end LLL

end RegularSampling
