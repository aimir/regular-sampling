/-
  Edge removal and factor counts: deleting the edge `uw` is a bijection from the `y`-factors of `G` containing `uw`
  onto the `(y − e_u − e_w)`-factors of `G − uw` (`card_filter_edge`). Used by SWAP (ii) and by [IM] §6.
-/
import RegularSampling.Analysis.TameDefs

namespace RegularSampling.IM

open Finset

namespace SwapAux

variable {m : ℕ}

open Classical

theorem count_eq_card (G : Host m) (y : Fin m → ℕ) : count G y = (factors G y).card := rfl

theorem mem_factors {G : Host m} {y : Fin m → ℕ} {A : Fin m → Fin m → Bool} :
    A ∈ factors G y ↔ (∀ j k, A j k = A k j) ∧ (∀ j k, A j k = true → G.adj j k = true) ∧
      ∀ j, (univ.filter fun k => A j k = true).card = y j := by
  unfold factors; simp

/-- `y − e_u − e_w`. -/
def remSeq (y : Fin m → ℕ) (u w : Fin m) : Fin m → ℕ := fun j => if j = u ∨ j = w then y j - 1 else y j

/-- Delete / add the edge `uw`. -/
def delEdge (A : Fin m → Fin m → Bool) (u w : Fin m) : Fin m → Fin m → Bool :=
  fun i j => if (i = u ∧ j = w) ∨ (i = w ∧ j = u) then false else A i j

def addEdge (A : Fin m → Fin m → Bool) (u w : Fin m) : Fin m → Fin m → Bool :=
  fun i j => if (i = u ∧ j = w) ∨ (i = w ∧ j = u) then true else A i j

theorem row_delEdge {A : Fin m → Fin m → Bool} {u w : Fin m} (huw : u ≠ w) (hA : A u w = true)
    (hA' : A w u = true) (i : Fin m) :
    (univ.filter fun k => delEdge A u w i k = true).card + (if i = u ∨ i = w then 1 else 0) =
      (univ.filter fun k => A i k = true).card := by
  by_cases hiu : i = u
  · subst hiu
    have h : (univ.filter fun k => delEdge A i w i k = true) = (univ.filter fun k => A i k = true).erase w := by
      ext k; simp only [delEdge, mem_filter, mem_univ, true_and, mem_erase]
      by_cases hk : k = w
      · subst hk; simp
      · simp [hk, huw]
    rw [h, card_erase_of_mem (by simp [hA]), if_pos (Or.inl rfl)]
    have : 1 ≤ (univ.filter fun k => A i k = true).card := card_pos.2 ⟨w, by simp [hA]⟩
    omega
  by_cases hiw : i = w
  · subst hiw
    have h : (univ.filter fun k => delEdge A u i i k = true) = (univ.filter fun k => A i k = true).erase u := by
      ext k; simp only [delEdge, mem_filter, mem_univ, true_and, mem_erase]
      by_cases hk : k = u
      · subst hk; simp
      · simp [hk, huw.symm]
    rw [h, card_erase_of_mem (by simp [hA']), if_pos (Or.inr rfl)]
    have : 1 ≤ (univ.filter fun k => A i k = true).card := card_pos.2 ⟨u, by simp [hA']⟩
    omega
  · rw [if_neg (by tauto), add_zero]
    congr 1
    ext k
    simp [delEdge, hiu, hiw]

theorem row_addEdge {A : Fin m → Fin m → Bool} {u w : Fin m} (huw : u ≠ w) (hA : A u w = false)
    (hA' : A w u = false) (i : Fin m) :
    (univ.filter fun k => addEdge A u w i k = true).card =
      (univ.filter fun k => A i k = true).card + (if i = u ∨ i = w then 1 else 0) := by
  by_cases hiu : i = u
  · subst hiu
    have h : (univ.filter fun k => addEdge A i w i k = true) = insert w (univ.filter fun k => A i k = true) := by
      ext k; simp only [addEdge, mem_filter, mem_univ, true_and, mem_insert]
      by_cases hk : k = w
      · subst hk; simp
      · simp [hk, huw]
    rw [h, card_insert_of_notMem (by simp [hA]), if_pos (Or.inl rfl)]
  by_cases hiw : i = w
  · subst hiw
    have h : (univ.filter fun k => addEdge A u i i k = true) = insert u (univ.filter fun k => A i k = true) := by
      ext k; simp only [addEdge, mem_filter, mem_univ, true_and, mem_insert]
      by_cases hk : k = u
      · subst hk; simp
      · simp [hk, huw.symm]
    rw [h, card_insert_of_notMem (by simp [hA']), if_pos (Or.inr rfl)]
  · rw [if_neg (by tauto), add_zero]
    congr 1
    ext k
    simp [addEdge, hiu, hiw]

/-- **Removing an edge.** For `uw ∈ G` with `y_u, y_w ≥ 1`, deleting `uw` is a bijection from the factors containing
`uw` (and satisfying an edge-blind property `R`) onto the factors of `G − uw` with degrees `y − e_u − e_w`. -/
theorem card_filter_edge (G : Host m) (y : Fin m → ℕ) {u w : Fin m} (huw : u ≠ w) (hG : G.adj u w = true)
    (hu : 1 ≤ y u) (hw : 1 ≤ y w) (R : (Fin m → Fin m → Bool) → Prop) [DecidablePred R]
    (hR : ∀ A, R (delEdge A u w) ↔ R A) :
    ((factors G y).filter fun A => A u w = true ∧ R A).card =
      ((factors (G.remove u w) (remSeq y u w)).filter R).card := by
  have hpair : ∀ i j : Fin m, ((i = u ∧ j = w) ∨ (i = w ∧ j = u)) → G.adj i j = true := by
    rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hG
    · rw [G.symm]; exact hG
  have hrem : ∀ i j, (G.remove u w).adj i j = (G.adj i j && !((i = u ∧ j = w) ∨ (i = w ∧ j = u))) := fun _ _ => rfl
  refine card_nbij' (fun A => delEdge A u w) (fun A => addEdge A u w) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [coe_filter, Set.mem_setOf_eq] at hA ⊢
    obtain ⟨hAf, hAuw, hRA⟩ := hA
    obtain ⟨hs, hsub, hdeg⟩ := mem_factors.1 hAf
    have hAwu : A w u = true := by rw [hs]; exact hAuw
    refine ⟨mem_factors.2 ⟨fun i j => ?_, fun i j hij => ?_, fun i => ?_⟩, (hR A).2 hRA⟩
    · simp only [delEdge]
      by_cases h : (i = u ∧ j = w) ∨ (i = w ∧ j = u)
      · rw [if_pos h, if_pos (by tauto)]
      · rw [if_neg h, if_neg (by tauto), hs]
    · simp only [delEdge] at hij
      by_cases h : (i = u ∧ j = w) ∨ (i = w ∧ j = u)
      · rw [if_pos h] at hij; exact absurd hij Bool.false_ne_true
      · rw [if_neg h] at hij
        rw [hrem, hsub i j hij]
        simp [h]
    · have := row_delEdge huw hAuw hAwu i
      rw [hdeg i] at this
      unfold remSeq
      split_ifs at this ⊢ with h <;> omega
  · intro A hA
    simp only [coe_filter, Set.mem_setOf_eq] at hA ⊢
    obtain ⟨hAf, hRA⟩ := hA
    obtain ⟨hs, hsub, hdeg⟩ := mem_factors.1 hAf
    have hAuw : A u w = false := by
      by_contra h
      have := hsub u w (by simpa using h)
      rw [hrem] at this; simp at this
    have hAwu : A w u = false := by rw [hs]; exact hAuw
    have hdel : delEdge (addEdge A u w) u w = A := by
      funext i j; simp only [delEdge, addEdge]
      by_cases h : (i = u ∧ j = w) ∨ (i = w ∧ j = u)
      · rw [if_pos h]
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hAuw.symm
        · exact hAwu.symm
      · rw [if_neg h, if_neg h]
    refine ⟨mem_factors.2 ⟨fun i j => ?_, fun i j hij => ?_, fun i => ?_⟩, by simp [addEdge], ?_⟩
    · simp only [addEdge]
      by_cases h : (i = u ∧ j = w) ∨ (i = w ∧ j = u)
      · rw [if_pos h, if_pos (by tauto)]
      · rw [if_neg h, if_neg (by tauto), hs]
    · simp only [addEdge] at hij
      by_cases h : (i = u ∧ j = w) ∨ (i = w ∧ j = u)
      · exact hpair i j h
      · rw [if_neg h] at hij
        have := hsub i j hij
        rw [hrem] at this; simp only [Bool.and_eq_true] at this; exact this.1
    · rw [row_addEdge huw hAuw hAwu i, hdeg i]
      unfold remSeq
      by_cases h : i = u ∨ i = w
      · rw [if_pos h, if_pos h]
        rcases h with rfl | rfl <;> omega
      · rw [if_neg h, if_neg h, add_zero]
    · rw [← hR, hdel]; exact hRA
  · intro A hA
    simp only [coe_filter, Set.mem_setOf_eq] at hA
    obtain ⟨hAf, hAuw, -⟩ := hA
    obtain ⟨hs, -, -⟩ := mem_factors.1 hAf
    have hAwu : A w u = true := by rw [hs]; exact hAuw
    funext i j; simp only [delEdge, addEdge]
    by_cases h : (i = u ∧ j = w) ∨ (i = w ∧ j = u)
    · rw [if_pos h]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hAuw.symm
      · exact hAwu.symm
    · rw [if_neg h, if_neg h]
  · intro A hA
    simp only [coe_filter, Set.mem_setOf_eq] at hA
    obtain ⟨hAf, -⟩ := hA
    obtain ⟨hs, hsub, -⟩ := mem_factors.1 hAf
    have hAuw : A u w = false := by
      by_contra h
      have := hsub u w (by simpa using h)
      rw [hrem] at this; simp at this
    have hAwu : A w u = false := by rw [hs]; exact hAuw
    funext i j; simp only [delEdge, addEdge]
    by_cases h : (i = u ∧ j = w) ∨ (i = w ∧ j = u)
    · rw [if_pos h]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hAuw.symm
      · exact hAwu.symm
    · rw [if_neg h, if_neg h]

end SwapAux

end RegularSampling.IM
