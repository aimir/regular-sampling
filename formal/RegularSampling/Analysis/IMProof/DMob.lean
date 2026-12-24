/-
  Daughter theorem, layer D2a: Möbius inversion on the subsets of a finite set. A decomposition `π` of [Isaev,
  arXiv:2508.16952, §3.1] is stored through its partial sums `Π(U) = Σ_{V ⊆ U} π(V)`; `mob Π = π` recovers it, and
  the product of decompositions (union convolution of the `π`'s) is the pointwise product of the `Π`'s.
-/
import Mathlib

namespace RegularSampling.IM.DMob

open Finset

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R]

/-- The Möbius transform `mob g V = Σ_{W ⊆ V} (−1)^{|V ∖ W|} g W`. -/
def mob (g : Finset ι → R) (V : Finset ι) : R := ∑ W ∈ V.powerset, (-1) ^ (V \ W).card * g W

theorem mob_empty (g : Finset ι → R) : mob g ∅ = g ∅ := by simp [mob]

theorem mob_add (f g : Finset ι → R) (V : Finset ι) : mob (f + g) V = mob f V + mob g V := by
  simp only [mob, Pi.add_apply, mul_add, sum_add_distrib]

theorem mob_sub (f g : Finset ι → R) (V : Finset ι) : mob (f - g) V = mob f V - mob g V := by
  simp only [mob, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem mob_neg (f : Finset ι → R) (V : Finset ι) : mob (-f) V = -mob f V := by
  simp only [mob, Pi.neg_apply, mul_neg, sum_neg_distrib]

theorem mob_mul_const (c : R) (f : Finset ι → R) (V : Finset ι) : mob (fun W => c * f W) V = c * mob f V := by
  simp only [mob, mul_sum]; exact sum_congr rfl fun _ _ => by ring

theorem mob_sum {κ : Type*} (s : Finset κ) (f : κ → Finset ι → R) (V : Finset ι) :
    mob (fun W => ∑ a ∈ s, f a W) V = ∑ a ∈ s, mob (f a) V := by
  simp only [mob, mul_sum]; exact sum_comm

theorem sum_superset_neg_one {U W : Finset ι} (h : U ⊆ W) :
    ∑ V ∈ W.powerset.filter (U ⊆ ·), ((-1 : R) ^ (V \ U).card) = if U = W then 1 else 0 := by
  have e : ∑ V ∈ W.powerset.filter (U ⊆ ·), ((-1 : R) ^ (V \ U).card) =
      ∑ T ∈ (W \ U).powerset, (-1 : R) ^ T.card := by
    refine sum_nbij' (fun V => V \ U) (fun T => U ∪ T) ?_ ?_ ?_ ?_ ?_
    · intro V hV
      rw [mem_filter, mem_powerset] at hV
      rw [mem_powerset]
      exact sdiff_subset_sdiff hV.1 le_rfl
    · intro T hT
      rw [mem_powerset] at hT
      rw [mem_filter, mem_powerset]
      exact ⟨union_subset h (hT.trans sdiff_subset), subset_union_left⟩
    · intro V hV
      rw [mem_filter, mem_powerset] at hV
      exact union_sdiff_of_subset hV.2
    · intro T hT
      rw [mem_powerset] at hT
      exact union_sdiff_cancel_left (disjoint_of_subset_right hT disjoint_sdiff)
    · intro V _; rfl
  have hz := congrArg (Int.cast : ℤ → R) (sum_powerset_neg_one_pow_card (x := W \ U))
  push_cast at hz
  rw [e, hz]
  by_cases hUW : U = W
  · subst hUW; simp
  · rw [if_neg, if_neg hUW]
    intro h'
    exact hUW (subset_antisymm h (sdiff_eq_empty_iff_subset.mp h'))

/-- Möbius inversion: `Σ_{V ⊆ W} mob g V = g W`. -/
theorem zeta_mob (g : Finset ι → R) (W : Finset ι) : ∑ V ∈ W.powerset, mob g V = g W := by
  unfold mob
  rw [sum_comm' (t' := W.powerset) (s' := fun U => W.powerset.filter (U ⊆ ·))]
  · have : ∀ U ∈ W.powerset, ∑ V ∈ W.powerset.filter (U ⊆ ·), (-1 : R) ^ (V \ U).card * g U =
        if U = W then g U else 0 := fun U hU => by
      rw [← sum_mul, sum_superset_neg_one (mem_powerset.mp hU)]
      split_ifs <;> simp
    rw [sum_congr rfl this, sum_ite_eq']
    simp
  · intro V U
    simp only [mem_powerset, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, h2.trans h1⟩
    · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h1, h2⟩

theorem neg_one_pow_sdiff {U W V : Finset ι} (hUW : U ⊆ W) (hWV : W ⊆ V) :
    (-1 : R) ^ (V \ W).card = (-1) ^ (V \ U).card * (-1) ^ (W \ U).card := by
  have h1 := card_sdiff_add_card_eq_card hUW
  have h2 := card_sdiff_add_card_eq_card hWV
  have h3 := card_sdiff_add_card_eq_card (hUW.trans hWV)
  rw [show (V \ U).card = (V \ W).card + (W \ U).card by omega, pow_add, mul_assoc, ← pow_add, ← two_mul,
    pow_mul]
  simp

/-- Möbius inversion, the other way. -/
theorem mob_zeta (h : Finset ι → R) (V : Finset ι) : mob (fun W => ∑ U ∈ W.powerset, h U) V = h V := by
  unfold mob
  simp only [mul_sum]
  rw [sum_comm' (t' := V.powerset) (s' := fun U => V.powerset.filter (U ⊆ ·))]
  · have : ∀ U ∈ V.powerset, ∑ W ∈ V.powerset.filter (U ⊆ ·), (-1 : R) ^ (V \ W).card * h U =
        if U = V then h U else 0 := fun U hU => by
      rw [← sum_mul]
      have e : ∑ W ∈ V.powerset.filter (U ⊆ ·), (-1 : R) ^ (V \ W).card =
          (-1) ^ (V \ U).card * ∑ W ∈ V.powerset.filter (U ⊆ ·), (-1 : R) ^ (W \ U).card := by
        rw [mul_sum]
        refine sum_congr rfl fun W hW => ?_
        simp only [mem_filter, mem_powerset] at hW
        exact neg_one_pow_sdiff hW.2 hW.1
      rw [e, sum_superset_neg_one (mem_powerset.mp hU)]
      split_ifs with hUV
      · subst hUV; simp
      · simp
    rw [sum_congr rfl this, sum_ite_eq']
    simp
  · intro W U
    simp only [mem_powerset, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, h2.trans h1⟩
    · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h1, h2⟩

theorem mob_eq_of_zeta {g h : Finset ι → R} (hz : ∀ W, g W = ∑ U ∈ W.powerset, h U) (V : Finset ι) :
    mob g V = h V := by
  rw [show g = fun W => ∑ U ∈ W.powerset, h U from funext hz, mob_zeta]

/-- A transform that does not see `k` vanishes on sets containing `k`. -/
theorem mob_free {f : Finset ι → R} {k : ι} (hf : ∀ W, f (insert k W) = f W) {V : Finset ι} (hk : k ∈ V) :
    mob f V = 0 := by
  obtain ⟨V', hV', rfl⟩ : ∃ V', k ∉ V' ∧ V = insert k V' :=
    ⟨V.erase k, notMem_erase k V, (insert_erase hk).symm⟩
  unfold mob
  rw [sum_powerset_insert hV', ← sum_add_distrib]
  refine sum_eq_zero fun W hW => ?_
  have hW' : k ∉ W := fun h => hV' (mem_powerset.mp hW h)
  rw [hf W, insert_sdiff_of_notMem _ hW', card_insert_of_notMem (fun h => hV' (mem_sdiff.mp h).1),
    insert_sdiff_insert, sdiff_insert_of_notMem hV']
  ring

/-- `mob f (V ∪ {k}) = mob (f ∘ insert k) V − mob f V` for `k ∉ V`. -/
theorem mob_insert (f : Finset ι → R) {k : ι} {V : Finset ι} (hk : k ∉ V) :
    mob f (insert k V) = mob (fun W => f (insert k W)) V - mob f V := by
  unfold mob
  rw [sum_powerset_insert hk, add_comm, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun W _ => ?_
    rw [insert_sdiff_insert, sdiff_insert_of_notMem hk]
  · refine sum_congr rfl fun W hW => ?_
    have hW' : k ∉ W := fun h => hk (mem_powerset.mp hW h)
    rw [insert_sdiff_of_notMem _ hW', card_insert_of_notMem (fun h => hk (mem_sdiff.mp h).1)]
    ring

theorem mob_const (c : R) (V : Finset ι) : mob (fun _ => c) V = if V = ∅ then c else 0 := by
  split_ifs with hV
  · subst hV; exact mob_empty _
  · obtain ⟨k, hk⟩ := ne_empty_iff_nonempty.mp hV
    exact mob_free (fun _ => rfl) hk

/-- Restricting to sets without `k`. -/
theorem mob_erase (f : Finset ι → R) (k : ι) (V : Finset ι) :
    mob (fun W => f (W.erase k)) V = if k ∈ V then 0 else mob f V := by
  split_ifs with hk
  · exact mob_free (fun W => by rw [erase_insert_eq_erase]) hk
  · unfold mob
    refine sum_congr rfl fun W hW => ?_
    show _ * f (W.erase k) = _
    rw [erase_eq_of_notMem (fun h => hk (mem_powerset.mp hW h))]

variable [Fintype ι]

/-- The product of transforms is the union convolution of their Möbius transforms. -/
theorem mob_mul (f g : Finset ι → R) (V : Finset ι) :
    mob (f * g) V = ∑ V₁, ∑ V₂, if V₁ ∪ V₂ = V then mob f V₁ * mob g V₂ else 0 := by
  refine mob_eq_of_zeta (h := fun U => ∑ V₁, ∑ V₂, if V₁ ∪ V₂ = U then mob f V₁ * mob g V₂ else 0)
    (fun W => ?_) V
  have hp : univ.filter (· ⊆ W) = W.powerset := by ext; simp
  calc (f * g) W = (∑ V₁ ∈ W.powerset, mob f V₁) * ∑ V₂ ∈ W.powerset, mob g V₂ := by
        rw [Pi.mul_apply, zeta_mob, zeta_mob]
    _ = ∑ V₁, ∑ V₂, if V₁ ⊆ W ∧ V₂ ⊆ W then mob f V₁ * mob g V₂ else 0 := by
        have e1 : ∀ G : Finset ι → R, ∑ V ∈ W.powerset, G V = ∑ V, if V ⊆ W then G V else 0 := fun G => by
          rw [← sum_filter, hp]
        rw [sum_mul_sum, e1]
        refine sum_congr rfl fun V₁ _ => ?_
        rw [e1]
        by_cases h1 : V₁ ⊆ W
        · simp [h1]
        · simp [h1]
    _ = ∑ V₁, ∑ V₂, ∑ U ∈ W.powerset, if V₁ ∪ V₂ = U then mob f V₁ * mob g V₂ else 0 := by
        refine sum_congr rfl fun V₁ _ => sum_congr rfl fun V₂ _ => ?_
        rw [sum_ite_eq]
        simp only [mem_powerset, union_subset_iff]
    _ = ∑ V₁, ∑ U ∈ W.powerset, ∑ V₂, if V₁ ∪ V₂ = U then mob f V₁ * mob g V₂ else 0 :=
        sum_congr rfl fun V₁ _ => sum_comm
    _ = _ := sum_comm

end RegularSampling.IM.DMob
