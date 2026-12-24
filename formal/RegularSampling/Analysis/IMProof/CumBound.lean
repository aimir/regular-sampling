/-
  [IM] layer L4: Lemma EC (`maxcumcor`) and Lemma ECD (`cumdiff`), with the spanning-tree count in place of [IM]'s
  pattern count. A connected pairing gives an order of the vertices (from any root) in which every later vertex is
  paired with an earlier one; `tree_sum` then bounds the sum over index choices by `n² (6n)^{r−1}`.
-/
import RegularSampling.Analysis.IMProof.JointCum
import RegularSampling.Analysis.IMProof.TreeSum

namespace RegularSampling.IM

namespace CumAux

open Finset

variable {H V : Type*} [Fintype H] [DecidableEq H] [LinearOrder H] [Fintype V] [DecidableEq V]
variable {A : Finset H} {vl : H → V}

omit [LinearOrder H] in
/-- **Greedy order**: a connected pairing of all vertices lets us list `m` distinct vertices from any root, each
later one paired with an earlier one. -/
theorem greedy {σ : Equiv.Perm H} (hσ : IsPairing (hz A vl univ) σ) (hc : Conn A vl univ σ) (ρ : V) :
    ∀ m, 1 ≤ m → m ≤ Fintype.card V → ∃ s : Fin m → V, Function.Injective s ∧ (∀ h : 0 < m, s ⟨0, h⟩ = ρ) ∧
      ∀ k : Fin m, k.val ≠ 0 → ∃ k' : Fin m, k' < k ∧ ∃ x ∈ A, vl x = s k ∧ vl (σ x) = s k' := by
  intro m hm1 hmV
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨fun _ => ρ, fun a b _ => Fin.ext (by omega), fun _ => rfl, fun k hk => ?_⟩
      exact absurd (by omega) hk
    obtain ⟨s, hinj, hroot, hpar⟩ := ih hm (by omega)
    set I := univ.image s with hI
    have hIcard : I.card = m := by rw [hI, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    -- `I` is not closed
    have hnc : ¬ Closed A vl σ I := by
      intro hcl
      have := hc I (subset_univ _) ⟨s ⟨0, hm⟩, mem_image_of_mem _ (mem_univ _)⟩ hcl
      have h2 := congrArg card this
      rw [hIcard, card_univ] at h2
      omega
    simp only [Closed, not_forall, exists_prop] at hnc
    obtain ⟨x, hx, hxo⟩ := hnc
    obtain ⟨hxA, hxI⟩ := mem_hz.1 hx
    obtain ⟨j₀, -, hj₀⟩ := mem_image.1 hxI
    refine ⟨Fin.snoc (α := fun _ => V) s (vl (σ x)), ?_, ?_, ?_⟩
    · intro a b hab
      induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last => rfl
        | cast b =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd (hab ▸ mem_image_of_mem s (mem_univ b)) hxo
      | cast a =>
        induction b using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd (hab.symm ▸ mem_image_of_mem s (mem_univ a)) hxo
        | cast b =>
          simp only [Fin.snoc_castSucc] at hab
          rw [hinj hab]
    · intro h
      have : (⟨0, h⟩ : Fin (m + 1)) = Fin.castSucc ⟨0, hm⟩ := rfl
      rw [this, Fin.snoc_castSucc, hroot]
    · intro k hk
      induction k using Fin.lastCases with
      | last =>
        refine ⟨j₀.castSucc, Fin.castSucc_lt_last _, σ x, ?_, ?_, ?_⟩
        · exact (mem_hz.1 ((hσ.mem_iff x).2 (mem_hz.2 ⟨hxA, mem_univ _⟩))).1
        · simp
        · rw [hσ.1 x, Fin.snoc_castSucc, hj₀]
      | cast k =>
        obtain ⟨k', hk', y, hyA, hy1, hy2⟩ := hpar k hk
        refine ⟨k'.castSucc, Fin.castSucc_lt_castSucc_iff.2 hk', y, hyA, ?_, ?_⟩
        · rw [Fin.snoc_castSucc, hy1]
        · rw [Fin.snoc_castSucc, hy2]

end CumAux

end RegularSampling.IM
