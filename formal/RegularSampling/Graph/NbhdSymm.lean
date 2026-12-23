/-
  The neighbourhood of a fixed vertex of a uniform d-regular graph is a uniform `d`-subset of the other vertices
  (full_proof.md IV.1): relabelling by a transposition `(a b)` with `a, b ≠ j` maps the graphs with `N(j) = S`
  bijectively to those with `N(j) = (a b)S`, and any two `d`-subsets of `V ∖ j` are joined by such transpositions.
-/
import RegularSampling.Statement

namespace RegularSampling

open Finset

variable {n : ℕ}

/-- The neighbourhood of `j` in `A`. -/
def nbhd (A : Fin n → Fin n → Bool) (j : Fin n) : Finset (Fin n) := univ.filter fun i => A j i = true

/-- Relabel by a permutation: `A^σ i k = A (σ i) (σ k)`. -/
def relabel (σ : Equiv.Perm (Fin n)) (A : Fin n → Fin n → Bool) : Fin n → Fin n → Bool := fun i k => A (σ i) (σ k)

theorem relabel_mem {d : ℕ} (σ : Equiv.Perm (Fin n)) {A : Fin n → Fin n → Bool} (hA : A ∈ regAdj n d) :
    relabel σ A ∈ regAdj n d := by
  classical
  unfold regAdj at hA ⊢
  rw [mem_filter] at hA ⊢
  obtain ⟨-, h1, h2, h3⟩ := hA
  refine ⟨mem_univ _, fun i k => h1 _ _, fun i => h2 _, fun i => ?_⟩
  rw [← h3 (σ i)]
  refine card_nbij' (fun k => σ k) (fun k => σ.symm k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_coe, mem_filter] at hk ⊢
    exact ⟨mem_univ _, hk.2⟩
  · intro k hk
    rw [mem_coe, mem_filter] at hk ⊢
    refine ⟨mem_univ _, ?_⟩
    show A (σ i) (σ (σ.symm k)) = true
    rw [Equiv.apply_symm_apply]; exact hk.2
  · intro k _; simp
  · intro k _; simp

theorem nbhd_relabel_swap (A : Fin n → Fin n → Bool) {j a b : Fin n} (ha : a ≠ j) (hb : b ≠ j) :
    nbhd (relabel (Equiv.swap a b) A) j = (nbhd A j).image (Equiv.swap a b) := by
  classical
  have hj : Equiv.swap a b j = j := Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm hb)
  ext k
  simp only [nbhd, relabel, mem_filter, mem_univ, true_and, mem_image, hj]
  constructor
  · intro h; exact ⟨Equiv.swap a b k, h, Equiv.swap_apply_self a b k⟩
  · rintro ⟨i, hi, rfl⟩; rwa [Equiv.swap_apply_self]

theorem relabel_relabel_swap (A : Fin n → Fin n → Bool) (a b : Fin n) :
    relabel (Equiv.swap a b) (relabel (Equiv.swap a b) A) = A := by
  funext i k; simp [relabel, Equiv.swap_apply_self]

/-- The number of d-regular graphs with `N(j) = S`. -/
noncomputable def nbhdCount (n d : ℕ) (j : Fin n) (S : Finset (Fin n)) : ℕ :=
  ((regAdj n d).filter fun A => nbhd A j = S).card

theorem nbhdCount_swap (d : ℕ) {j a b : Fin n} (ha : a ≠ j) (hb : b ≠ j) (S : Finset (Fin n)) :
    nbhdCount n d j S = nbhdCount n d j (S.image (Equiv.swap a b)) := by
  classical
  unfold nbhdCount
  refine card_nbij' (relabel (Equiv.swap a b)) (relabel (Equiv.swap a b)) ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_coe, mem_filter] at hA ⊢
    exact ⟨relabel_mem _ hA.1, by rw [nbhd_relabel_swap A ha hb, hA.2]⟩
  · intro A hA
    rw [mem_coe, mem_filter] at hA ⊢
    refine ⟨relabel_mem _ hA.1, ?_⟩
    rw [nbhd_relabel_swap A ha hb, hA.2, image_image]
    have : (Equiv.swap a b) ∘ (Equiv.swap a b) = id := by funext x; simp
    rw [this, image_id]
  · intro A _; exact relabel_relabel_swap A a b
  · intro A _; exact relabel_relabel_swap A a b

/-- **The count is the same for all `d`-subsets of `V ∖ j`.** -/
theorem nbhdCount_const (d : ℕ) (j : Fin n) :
    ∀ k : ℕ, ∀ S S' : Finset (Fin n), S ∈ (univ.erase j).powersetCard d → S' ∈ (univ.erase j).powersetCard d →
      (S \ S').card = k → nbhdCount n d j S = nbhdCount n d j S' := by
  classical
  intro k
  induction k with
  | zero =>
    intro S S' hS hS' hk
    have hsub : S ⊆ S' := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hk)
    rw [eq_of_subset_of_card_le hsub (by rw [(mem_powersetCard.1 hS).2, (mem_powersetCard.1 hS').2])]
  | succ k ih =>
    intro S S' hS hS' hk
    obtain ⟨hSj, hSc⟩ := mem_powersetCard.1 hS
    obtain ⟨hS'j, hS'c⟩ := mem_powersetCard.1 hS'
    obtain ⟨a, ha⟩ : (S \ S').Nonempty := card_pos.1 (by omega)
    have hcard : (S' \ S).card = (S \ S').card := by
      have h1 := card_sdiff_add_card_inter S S'
      have h2 := card_sdiff_add_card_inter S' S
      rw [inter_comm] at h2; omega
    obtain ⟨b, hb⟩ : (S' \ S).Nonempty := card_pos.1 (by omega)
    obtain ⟨haS, haS'⟩ := mem_sdiff.1 ha
    obtain ⟨hbS', hbS⟩ := mem_sdiff.1 hb
    have haj : a ≠ j := ne_of_mem_erase (hSj haS)
    have hbj : b ≠ j := ne_of_mem_erase (hS'j hbS')
    have hab : a ≠ b := fun h => hbS (h ▸ haS)
    have himg : S.image (Equiv.swap a b) = insert b (S.erase a) := by
      ext x
      simp only [mem_image, mem_insert, mem_erase]
      constructor
      · rintro ⟨y, hy, rfl⟩
        by_cases hya : y = a
        · subst hya; left; simp
        · by_cases hyb : y = b
          · exact absurd (hyb ▸ hy) hbS
          · right; rw [Equiv.swap_apply_of_ne_of_ne hya hyb]; exact ⟨hya, hy⟩
      · rintro (rfl | ⟨hxa, hx⟩)
        · exact ⟨a, haS, by simp⟩
        · have hxb : x ≠ b := fun h => hbS (h ▸ hx)
          exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hxa hxb⟩
    have hS1 : S.image (Equiv.swap a b) ∈ (univ.erase j).powersetCard d := by
      rw [himg, mem_powersetCard]
      refine ⟨insert_subset (hS'j hbS') ((erase_subset _ _).trans hSj), ?_⟩
      rw [card_insert_of_notMem (fun h => hbS (mem_of_mem_erase h)), card_erase_of_mem haS]
      have : 0 < S.card := card_pos.2 ⟨a, haS⟩
      omega
    have hk1 : (S.image (Equiv.swap a b) \ S').card = k := by
      rw [himg]
      have : insert b (S.erase a) \ S' = (S \ S').erase a := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hxa, hx⟩, hxS'⟩
          · exact absurd hbS' hxS'
          · exact ⟨hxa, hx, hxS'⟩
        · rintro ⟨hxa, hx, hxS'⟩; exact ⟨Or.inr ⟨hxa, hx⟩, hxS'⟩
      rw [this, card_erase_of_mem ha]; omega
    rw [nbhdCount_swap d haj hbj S]
    exact ih _ S' hS1 hS' hk1

theorem nbhd_mem_powersetCard {d : ℕ} {A : Fin n → Fin n → Bool} (hA : A ∈ regAdj n d) (j : Fin n) :
    nbhd A j ∈ (univ.erase j).powersetCard d := by
  classical
  unfold regAdj at hA
  rw [mem_filter] at hA
  obtain ⟨-, -, h2, h3⟩ := hA
  rw [mem_powersetCard]
  refine ⟨fun i hi => mem_erase.2 ⟨fun h => ?_, mem_univ _⟩, h3 j⟩
  subst h; simp [nbhd, h2] at hi

/-- **The neighbourhood of `j` is a uniform `d`-subset of `V ∖ j`:** for every property `P` of sets,
`#{A : P(N(j))} · C(n − 1, d) = #{S ⊆ V ∖ j : |S| = d, P S} · |regAdj|`. -/
theorem card_nbhd_prop (n d : ℕ) (j : Fin n) (P : Finset (Fin n) → Prop) [DecidablePred P] :
    ((regAdj n d).filter fun A => P (nbhd A j)).card * (n - 1).choose d =
      (((univ.erase j).powersetCard d).filter P).card * (regAdj n d).card := by
  classical
  set pc := (univ.erase j).powersetCard d with hpc
  have hmaps : ∀ A ∈ regAdj n d, nbhd A j ∈ pc := fun A hA => nbhd_mem_powersetCard hA j
  have hpcard : pc.card = (n - 1).choose d := by
    rw [hpc, card_powersetCard, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
  rcases pc.eq_empty_or_nonempty with h0 | ⟨S₀, hS₀⟩
  · have : regAdj n d = ∅ := eq_empty_of_forall_notMem fun A hA => by
      have := hmaps A hA; rw [h0] at this; simp at this
    simp [this]
  set c₀ := nbhdCount n d j S₀
  have hconst : ∀ S ∈ pc, nbhdCount n d j S = c₀ := fun S hS =>
    nbhdCount_const d j _ S S₀ hS hS₀ rfl
  have hN : (regAdj n d).card = pc.card * c₀ := by
    rw [card_eq_sum_card_fiberwise hmaps, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun S hS => hconst S hS
  have hP : ((regAdj n d).filter fun A => P (nbhd A j)).card = (pc.filter P).card * c₀ := by
    rw [card_eq_sum_card_fiberwise (fun A hA => hmaps A (mem_filter.1 hA).1), ← smul_eq_mul, ← sum_const,
      sum_filter]
    refine sum_congr rfl fun S hS => ?_
    split_ifs with hPS
    · rw [← hconst S hS, nbhdCount, filter_filter]
      congr 1
      refine filter_congr fun A _ => ?_
      constructor
      · rintro ⟨-, he⟩; exact he
      · intro he; exact ⟨he ▸ hPS, he⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro A hA he; exact hPS (he ▸ (mem_filter.1 hA).2)
  rw [hP, hN, ← hpcard]; ring

end RegularSampling
