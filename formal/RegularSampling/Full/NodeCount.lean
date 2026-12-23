/-
  The completions of a consistent node are counted by [IM]'s `N(K_m, y)`: `|completions(v)| = N(K_m, resSeq v)`.
  (Graphs on the residual vertices with the residual degrees, relabelled by the order isomorphism `Fin m ≃ R`.)
-/
import RegularSampling.Full.Algorithm

namespace RegularSampling

open Finset

variable {n : ℕ}

namespace NodeCount

/-- Graphs on `R` with degrees `y`, relabelled to `Fin |R|`, are the `y ∘ e`-factors of `K_{|R|}`. -/
theorem card_degSeqGraphs (R : Finset (Fin n)) (y : Fin n → ℕ) :
    (DegSeqGraphs R y).card = IM.count (IM.completeHost R.card) (fun i => y (R.orderEmbOfFin rfl i)) := by
  classical
  set e := R.orderEmbOfFin rfl with he
  set iso := R.orderIsoOfFin rfl with hiso
  have hei : ∀ a, e a = (iso a : Fin n) := fun a => rfl
  have heR : ∀ a, e a ∈ R := fun a => R.orderEmbOfFin_mem rfl a
  have hinv : ∀ x (hx : x ∈ R), e (iso.symm ⟨x, hx⟩) = x := fun x hx => by
    rw [hei, OrderIso.apply_symm_apply]
  have hinv' : ∀ a, iso.symm ⟨e a, heR a⟩ = a := fun a => by
    rw [show (⟨e a, heR a⟩ : R) = iso a from Subtype.ext (hei a), OrderIso.symm_apply_apply]
  have hDSG : ∀ H, H ∈ DegSeqGraphs R y ↔ (∀ i j, H i j = H j i) ∧ (∀ i, H i i = false) ∧
      (∀ i j, i ∉ R → H i j = false) ∧ ∀ i ∈ R, (univ.filter fun j => H i j = true).card = y i := fun H => by
    simp [DegSeqGraphs]
  unfold IM.count
  refine card_nbij' (fun H a b => H (e a) (e b))
    (fun A x z => if hx : x ∈ R then if hz : z ∈ R then A (iso.symm ⟨x, hx⟩) (iso.symm ⟨z, hz⟩) else false
      else false) ?_ ?_ ?_ ?_
  · intro H hH
    obtain ⟨hs, hl, hz, hdeg⟩ := (hDSG H).1 hH
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, IM.completeHost, decide_eq_true_eq]
    refine ⟨fun a b => hs _ _, fun a b hab heq => ?_, fun a => ?_⟩
    · subst heq; rw [hl] at hab; exact Bool.false_ne_true hab
    · have hrow : (univ.filter fun j => H (e a) j = true) = (univ.filter fun b => H (e a) (e b) = true).map e.toEmbedding := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_map, RelEmbedding.coe_toEmbedding]
        constructor
        · intro hj
          have hjR : j ∈ R := by
            by_contra hjR
            rw [hs, hz j _ hjR] at hj
            exact Bool.false_ne_true hj
          exact ⟨iso.symm ⟨j, hjR⟩, by rw [hinv]; exact hj, hinv j hjR⟩
        · rintro ⟨b, hb, rfl⟩; exact hb
      have := hdeg (e a) (heR a)
      rw [hrow, card_map] at this
      exact this
  · intro A hA
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, IM.completeHost, decide_eq_true_eq] at hA
    obtain ⟨hs, hadj, hdeg⟩ := hA
    rw [mem_coe, hDSG]
    refine ⟨fun x z => ?_, fun x => ?_, fun x z hx => by simp [hx], fun x hx => ?_⟩
    · by_cases hx : x ∈ R <;> by_cases hz : z ∈ R <;> simp [hx, hz, hs]
    · by_cases hx : x ∈ R
      · simp only [hx, ↓reduceDIte]
        by_contra h
        exact hadj _ _ (Bool.not_eq_false _ ▸ h) rfl
      · simp [hx]
    · have hrow : (univ.filter fun z => (if hx : x ∈ R then if hz : z ∈ R then
          A (iso.symm ⟨x, hx⟩) (iso.symm ⟨z, hz⟩) else false else false) = true) =
          (univ.filter fun b => A (iso.symm ⟨x, hx⟩) b = true).map e.toEmbedding := by
        ext z
        simp only [hx, ↓reduceDIte, mem_filter, mem_univ, true_and, mem_map, RelEmbedding.coe_toEmbedding]
        constructor
        · intro h
          by_cases hz : z ∈ R
          · simp only [hz, ↓reduceDIte] at h
            exact ⟨iso.symm ⟨z, hz⟩, h, hinv z hz⟩
          · simp [hz] at h
        · rintro ⟨b, hb, rfl⟩
          simp only [heR b, ↓reduceDIte, hinv']
          exact hb
      rw [hrow, card_map, hdeg, hinv]
  · intro H hH
    obtain ⟨hs, -, hz, -⟩ := (hDSG H).1 hH
    funext x z
    by_cases hx : x ∈ R
    · by_cases hzR : z ∈ R
      · simp only [hx, hzR, ↓reduceDIte, hinv]
      · simp only [hx, hzR, ↓reduceDIte]
        rw [hs, hz z x hzR]
    · simp only [hx, ↓reduceDIte]
      rw [hz x z hx]
  · intro A _
    funext a b
    simp only [heR a, heR b, ↓reduceDIte, hinv']

/-- **`N(v) = N(K_m, resSeq v)`** at a consistent node. -/
theorem card_completions (d : ℕ) (v : RegNode n) (hv : v.Consistent d) :
    (v.completions d).card = IM.count (IM.completeHost v.m) (FullParams.resSeq d v) := by
  obtain ⟨h1, h2⟩ := completions_eq_fill d v hv
  rw [h1, card_image_of_injOn h2]
  exact card_degSeqGraphs v.residual (v.resDeg d)

end NodeCount

end RegularSampling
