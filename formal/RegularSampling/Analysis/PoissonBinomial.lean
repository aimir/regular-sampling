/-
  The Poisson-binomial law `P(Σ_i Bernoulli(p_i) = k)` and the mode bound used by RD (full_proof.md IV.2 (ii)):
  * **Darroch's theorem** ([Da]: J. N. Darroch, On the distribution of the number of successes in independent
    trials, Ann. Math. Statist. 35 (1964) 1317–1321): an integer mean `μ` is a mode. Proved here by Hoeffding's
    smoothing: the law is affine in each `p_i`; with `p_a + p_b` fixed it is affine in `p_a p_b`; a maximizer of
    `f(k) − f(μ)` over `{p ∈ [0,1]^N : Σ p = μ}` with the most coordinates in `{0,1}` has all other coordinates
    equal, so the law is a shifted binomial, whose mode is its (integer) mean.
  * Chebyshev: `P(|X − μ| > 2√V) ≤ 1/4`, so `P(X = μ) ≥ (3/4)/(4√V + 1)`.
-/
import Mathlib

namespace RegularSampling.IM

open Finset

variable {N : ℕ}

/-- `P(Σ_i Bernoulli(p_i) = k)` for independent Bernoulli variables. -/
noncomputable def pbProb (p : Fin N → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => S.card = k),
    (∏ i ∈ S, p i) * ∏ i ∈ Sᶜ, (1 - p i)

namespace PBAux

/-- The weight of a set `S`. -/
noncomputable def wt (p : Fin N → ℝ) (S : Finset (Fin N)) : ℝ := (∏ i ∈ S, p i) * ∏ i ∈ Sᶜ, (1 - p i)

theorem pbProb_eq (p : Fin N → ℝ) (k : ℕ) :
    pbProb p k = ∑ S ∈ (univ : Finset (Finset (Fin N))).filter (fun S => S.card = k), wt p S := rfl

theorem one_sub_update (p : Fin N → ℝ) (a : Fin N) (x : ℝ) :
    (fun i => 1 - Function.update p a x i) = Function.update (fun i => 1 - p i) a (1 - x) := by
  funext i; by_cases h : i = a
  · subst h; simp
  · simp [h]

/-- The weight is affine in each coordinate. -/
theorem wt_update (p : Fin N → ℝ) (a : Fin N) (x : ℝ) (S : Finset (Fin N)) :
    wt (Function.update p a x) S = (1 - x) * wt (Function.update p a 0) S + x * wt (Function.update p a 1) S := by
  unfold wt
  have e : ∀ y, ∏ i ∈ Sᶜ, (1 - Function.update p a y i) = ∏ i ∈ Sᶜ, Function.update (fun i => 1 - p i) a (1 - y) i :=
    fun y => by rw [← one_sub_update]
  simp only [e]
  by_cases ha : a ∈ S
  · have hc : a ∉ Sᶜ := by simp [ha]
    rw [prod_update_of_mem ha, prod_update_of_mem ha, prod_update_of_mem ha, prod_update_of_notMem hc,
      prod_update_of_notMem hc, prod_update_of_notMem hc]
    ring
  · have hc : a ∈ Sᶜ := by simp [ha]
    rw [prod_update_of_notMem ha, prod_update_of_notMem ha, prod_update_of_notMem ha, prod_update_of_mem hc,
      prod_update_of_mem hc, prod_update_of_mem hc]
    ring

theorem pb_update (p : Fin N → ℝ) (a : Fin N) (x : ℝ) (k : ℕ) :
    pbProb (Function.update p a x) k =
      (1 - x) * pbProb (Function.update p a 0) k + x * pbProb (Function.update p a 1) k := by
  simp only [pbProb_eq, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun S _ => wt_update p a x S

/-- `pbProb` is invariant under permuting the probabilities. -/
theorem pb_perm (p : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (k : ℕ) : pbProb (p ∘ σ) k = pbProb p k := by
  classical
  simp only [pbProb_eq]
  refine sum_nbij' (fun S => S.map σ.toEmbedding) (fun T => T.map σ.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro S hS; simp only [mem_filter, mem_univ, true_and] at hS ⊢; rw [card_map]; exact hS
  · intro T hT; simp only [mem_filter, mem_univ, true_and] at hT ⊢; rw [card_map]; exact hT
  · intro S _; ext i; simp
  · intro T _; ext i; simp
  · intro S _
    unfold wt
    have h1 : ∏ i ∈ S, (p ∘ σ) i = ∏ j ∈ S.map σ.toEmbedding, p j := by rw [prod_map]; rfl
    have h2 : (S.map σ.toEmbedding)ᶜ = Sᶜ.map σ.toEmbedding := by
      ext j; simp only [mem_compl, mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro h; exact ⟨σ.symm j, fun h' => h ⟨σ.symm j, h', by simp⟩, by simp⟩
      · rintro ⟨i, hi, rfl⟩ ⟨i', hi', he⟩; exact hi (σ.injective he ▸ hi')
    have h3 : ∏ i ∈ Sᶜ, (1 - (p ∘ σ) i) = ∏ j ∈ (S.map σ.toEmbedding)ᶜ, (1 - p j) := by rw [h2, prod_map]; rfl
    rw [h1, h3]

/-- **Pair form.** With all other coordinates fixed, `pbProb` is `A (1−x)(1−y) + B (x(1−y) + (1−x)y) + C xy` in
the coordinates `a ≠ b`. -/
theorem pb_pair (p : Fin N → ℝ) {a b : Fin N} (hab : a ≠ b) (k : ℕ) (x y : ℝ) :
    pbProb (Function.update (Function.update p a x) b y) k =
      (1 - x) * (1 - y) * pbProb (Function.update (Function.update p a 0) b 0) k +
      (x * (1 - y) + (1 - x) * y) * pbProb (Function.update (Function.update p a 1) b 0) k +
      x * y * pbProb (Function.update (Function.update p a 1) b 1) k := by
  have hc : ∀ u v, Function.update (Function.update p a u) b v = Function.update (Function.update p b v) a u :=
    fun u v => Function.update_comm hab u v p
  have hsw : pbProb (Function.update (Function.update p a 0) b 1) k = pbProb (Function.update (Function.update p a 1) b 0) k := by
    rw [← pb_perm (Function.update (Function.update p a 1) b 0) (Equiv.swap a b)]
    congr 1
    funext i
    simp only [Function.comp_apply]
    by_cases hia : i = a
    · subst hia; simp [Equiv.swap_apply_left, hab, Function.update_apply]
    · by_cases hib : i = b
      · subst hib; simp [Equiv.swap_apply_right, hab, Ne.symm hab, Function.update_apply]
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib]; simp [hia, hib, Function.update_apply]
  rw [pb_update, hc x 0, hc x 1, pb_update (Function.update p b 0), pb_update (Function.update p b 1),
    ← hc 0 0, ← hc 1 0, ← hc 0 1, ← hc 1 1, hsw]
  ring

/-- **Configurations with values in `{0, 1, c}`** give a shifted binomial. -/
theorem pb_config (q : Fin N → ℝ) (c : ℝ) (O I : Finset (Fin N)) (hOI : Disjoint O I)
    (hO : ∀ i ∈ O, q i = 1) (hI : ∀ i ∈ I, q i = c) (hZ : ∀ i, i ∉ O → i ∉ I → q i = 0) (k : ℕ) :
    pbProb q k = if O.card ≤ k then ((I.card.choose (k - O.card) : ℕ) : ℝ) * c ^ (k - O.card) *
      (1 - c) ^ (I.card - (k - O.card)) else 0 := by
  classical
  rw [pbProb_eq]
  -- the weight of each set
  have hw : ∀ S : Finset (Fin N), wt q S =
      if O ⊆ S ∧ S ⊆ O ∪ I then c ^ (S ∩ I).card * (1 - c) ^ (I \ S).card else 0 := by
    intro S
    unfold wt
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      have hS : S = O ∪ (S ∩ I) := by
        ext i; constructor
        · intro hi; rcases mem_union.1 (h2 hi) with h | h
          · exact mem_union_left _ h
          · exact mem_union_right _ (mem_inter.2 ⟨hi, h⟩)
        · intro hi; rcases mem_union.1 hi with h | h
          · exact h1 h
          · exact (mem_inter.1 h).1
      have hd : Disjoint O (S ∩ I) := disjoint_of_subset_right inter_subset_right hOI
      have e1 : ∏ i ∈ S, q i = c ^ (S ∩ I).card := by
        conv_lhs => rw [hS]
        rw [prod_union hd, prod_congr rfl hO, prod_congr rfl fun i hi => hI i (mem_inter.1 hi).2]
        simp
      have hc : Sᶜ = (I \ S) ∪ (Sᶜ \ I) := by
        ext i; simp only [mem_compl, mem_union, mem_sdiff]; tauto
      have hd2 : Disjoint (I \ S) (Sᶜ \ I) := by
        rw [disjoint_left]; intro i h1 h2; exact (mem_sdiff.1 h2).2 (mem_sdiff.1 h1).1
      have p1 : ∏ i ∈ I \ S, (1 - q i) = (1 - c) ^ (I \ S).card := by
        rw [prod_congr rfl fun i hi => by rw [hI i (mem_sdiff.1 hi).1]]; simp
      have p2 : ∏ i ∈ Sᶜ \ I, (1 - q i) = 1 := prod_eq_one fun i hi => by
        have hiS : i ∉ S := mem_compl.1 (mem_sdiff.1 hi).1
        have hiO : i ∉ O := fun h => hiS (h1 h)
        rw [hZ i hiO (mem_sdiff.1 hi).2]; ring
      have e2 : ∏ i ∈ Sᶜ, (1 - q i) = (1 - c) ^ (I \ S).card := by
        rw [hc, prod_union hd2, p1, p2, mul_one]
      rw [e1, e2]
    · rw [not_and_or] at h
      rcases h with h | h
      · obtain ⟨i, hiO, hiS⟩ := not_subset.1 h
        have : ∏ i ∈ Sᶜ, (1 - q i) = 0 := prod_eq_zero (mem_compl.2 hiS) (by rw [hO i hiO]; ring)
        rw [this, mul_zero]
      · obtain ⟨i, hiS, hiOI⟩ := not_subset.1 h
        rw [mem_union, not_or] at hiOI
        have : ∏ i ∈ S, q i = 0 := prod_eq_zero hiS (hZ i hiOI.1 hiOI.2)
        rw [this, zero_mul]
  simp_rw [hw]
  rw [← sum_filter]
  split_ifs with hk
  · -- bijection with `I.powersetCard (k − |O|)`
    rw [show ((I.card.choose (k - O.card) : ℕ) : ℝ) * c ^ (k - O.card) * (1 - c) ^ (I.card - (k - O.card)) =
        ∑ T ∈ I.powersetCard (k - O.card), c ^ T.card * (1 - c) ^ (I \ T).card by
      rw [sum_congr rfl fun T hT => by
        rw [(mem_powersetCard.1 hT).2, card_sdiff_of_subset (mem_powersetCard.1 hT).1, (mem_powersetCard.1 hT).2]]
      rw [sum_const, card_powersetCard, nsmul_eq_mul]; ring]
    refine sum_nbij' (fun S => S ∩ I) (fun T => O ∪ T) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_univ, true_and] at hS
      obtain ⟨hcard, h1, h2⟩ := hS
      refine mem_powersetCard.2 ⟨inter_subset_right, ?_⟩
      have hS : S = O ∪ (S ∩ I) := by
        ext i; constructor
        · intro hi; rcases mem_union.1 (h2 hi) with h | h
          · exact mem_union_left _ h
          · exact mem_union_right _ (mem_inter.2 ⟨hi, h⟩)
        · intro hi; rcases mem_union.1 hi with h | h
          · exact h1 h
          · exact (mem_inter.1 h).1
      have hd : Disjoint O (S ∩ I) := disjoint_of_subset_right inter_subset_right hOI
      have := card_union_of_disjoint hd
      rw [← hS] at this; omega
    · intro T hT
      obtain ⟨hTI, hTc⟩ := mem_powersetCard.1 hT
      simp only [mem_filter, mem_univ, true_and]
      have hd : Disjoint O T := disjoint_of_subset_right hTI hOI
      refine ⟨by rw [card_union_of_disjoint hd, hTc]; omega, subset_union_left, union_subset_union subset_rfl hTI⟩
    · intro S hS
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hS
      obtain ⟨-, h1, h2⟩ := hS
      ext i; constructor
      · intro hi; rcases mem_union.1 hi with h | h
        · exact h1 h
        · exact (mem_inter.1 h).1
      · intro hi; rcases mem_union.1 (h2 hi) with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_inter.2 ⟨hi, h⟩)
    · intro T hT
      have hTI := (mem_powersetCard.1 (mem_coe.1 hT)).1
      ext i; simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hi⟩
        · exact absurd hi (disjoint_left.1 hOI h)
        · exact h
      · intro h; exact ⟨Or.inr h, hTI h⟩
    · intro S hS
      simp only [mem_filter, mem_univ, true_and] at hS
      obtain ⟨-, h1, h2⟩ := hS
      rw [show I \ (S ∩ I) = I \ S by ext i; simp only [mem_sdiff, mem_inter]; tauto]
  · rw [sum_eq_zero]
    intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    exact absurd (hS.1 ▸ card_le_card hS.2.1) hk

/-- The binomial point masses. -/
noncomputable def bin (r : ℕ) (c : ℝ) (j : ℕ) : ℝ := ((r.choose j : ℕ) : ℝ) * c ^ j * (1 - c) ^ (r - j)

theorem bin_nonneg (r : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (j : ℕ) : 0 ≤ bin r c j := by
  unfold bin; have : 0 ≤ 1 - c := by linarith
  positivity

theorem bin_step (r : ℕ) (c : ℝ) {j : ℕ} (hj : j < r) :
    bin r c (j + 1) * ((j + 1) * (1 - c)) = bin r c j * ((r - j : ℕ) * c) := by
  unfold bin
  have h1 : ((r.choose (j + 1) : ℕ) : ℝ) * ((j : ℝ) + 1) = ((r.choose j : ℕ) : ℝ) * ((r - j : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq r j
  have h2 : (1 - c) ^ (r - j) = (1 - c) ^ (r - (j + 1)) * (1 - c) := by
    rw [← pow_succ]; congr 1; omega
  rw [h2, pow_succ]
  linear_combination (c ^ j * c * (1 - c) ^ (r - (j + 1)) * (1 - c)) * h1

theorem chain_up (f : ℕ → ℝ) (a b : ℕ) (h : ∀ i, a ≤ i → i + 1 ≤ b → f i ≤ f (i + 1)) (hab : a ≤ b) :
    f a ≤ f b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih => exact (ih fun i h1 h2 => h i h1 (by omega)).trans (h b hb le_rfl)

theorem chain_down (f : ℕ → ℝ) (a b : ℕ) (h : ∀ i, a ≤ i → f (i + 1) ≤ f i) (hab : a ≤ b) : f b ≤ f a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih => exact (h b hb).trans ih

/-- **Binomial mode at an integer mean.** -/
theorem binom_mode (r μ' : ℕ) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (hμ : (r : ℝ) * c = μ') (j : ℕ) :
    bin r c j ≤ bin r c μ' := by
  have hμr : μ' ≤ r := by
    have : (μ' : ℝ) ≤ r := by rw [← hμ]; nlinarith
    exact_mod_cast this
  have h1c : 0 < 1 - c := by linarith
  have hnn := bin_nonneg r hc0.le hc1.le
  -- increasing up to `μ'`
  have hup : ∀ i, i + 1 ≤ μ' → bin r c i ≤ bin r c (i + 1) := by
    intro i hi
    have hir : i < r := by omega
    have hs := bin_step r c hir
    have hpos : 0 < ((i : ℝ) + 1) * (1 - c) := by positivity
    have hle : ((i : ℝ) + 1) * (1 - c) ≤ ((r - i : ℕ) : ℝ) * c := by
      push_cast [Nat.cast_sub hir.le]
      have : ((i : ℝ) + 1) ≤ μ' := by exact_mod_cast hi
      nlinarith
    have := mul_le_mul_of_nonneg_left hle (hnn i)
    push_cast at hs
    nlinarith [hnn (i + 1)]
  -- decreasing from `μ'`
  have hdown : ∀ i, μ' ≤ i → bin r c (i + 1) ≤ bin r c i := by
    intro i hi
    by_cases hir : i < r
    · have hs := bin_step r c hir
      have hpos : 0 < ((i : ℝ) + 1) * (1 - c) := by positivity
      have hle : ((r - i : ℕ) : ℝ) * c ≤ ((i : ℝ) + 1) * (1 - c) := by
        push_cast [Nat.cast_sub hir.le]
        have : (μ' : ℝ) ≤ i := by exact_mod_cast hi
        nlinarith
      have := mul_le_mul_of_nonneg_left hle (hnn i)
      push_cast at hs
      nlinarith [hnn (i + 1)]
    · have : r.choose (i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      unfold bin; rw [this]; simp only [Nat.cast_zero, zero_mul]; exact hnn i
  rcases le_total j μ' with h | h
  · exact chain_up (bin r c) j μ' (fun i _ hi => hup i hi) h
  · exact chain_down (bin r c) μ' j (fun i hi => hdown i hi) h

theorem pb_continuous (k : ℕ) : Continuous fun q : Fin N → ℝ => pbProb q k := by
  unfold pbProb
  exact continuous_finsetSum _ fun S _ => (continuous_finsetProd _ fun i _ => continuous_apply i).mul
    (continuous_finsetProd _ fun i _ => continuous_const.sub (continuous_apply i))

/-- The number of coordinates in `{0, 1}`. -/
noncomputable def bdry (q : Fin N → ℝ) : ℕ := (univ.filter fun i => q i = 0 ∨ q i = 1).card

theorem bdry_le (q : Fin N → ℝ) : bdry q ≤ N := by
  unfold bdry; exact (card_filter_le _ _).trans (by simp)

/-- **Darroch's theorem** (integer mean is a mode), by Hoeffding's smoothing: maximize `f(k) − f(μ)` over
`{q ∈ [0,1]^N : Σ q = μ}`, then among maximizers maximize the number of coordinates in `{0,1}`. By the pair form,
two different interior coordinates could be moved (keeping the sum) to increase the objective or, if it is flat,
to create a boundary coordinate. So all interior coordinates are equal and the law is a shifted binomial. -/
theorem pb_mode_of_int (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (μ : ℕ) (hμ : ∑ i, p i = μ) (k : ℕ) :
    pbProb p k ≤ pbProb p μ := by
  classical
  set Ω : Set (Fin N → ℝ) := Set.Icc 0 1 ∩ {q | ∑ i, q i = μ} with hΩ
  have hcomp : IsCompact Ω :=
    isCompact_Icc.inter_right (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hmemΩ : ∀ q : Fin N → ℝ, q ∈ Ω ↔ (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧ ∑ i, q i = μ := by
    intro q; simp only [hΩ, Set.mem_inter_iff, Set.mem_Icc, Set.mem_setOf_eq, Pi.le_def, Pi.zero_apply,
      Pi.one_apply]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨fun i => ⟨h1 i, h2 i⟩, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨fun i => (h1 i).1, fun i => (h1 i).2⟩, h3⟩
  have hpΩ : p ∈ Ω := (hmemΩ p).2 ⟨hp, hμ⟩
  set F : (Fin N → ℝ) → ℝ := fun q => pbProb q k - pbProb q μ with hF
  have hFc : Continuous F := (pb_continuous k).sub (pb_continuous μ)
  obtain ⟨qs, hqs, hmax⟩ := hcomp.exists_isMaxOn ⟨p, hpΩ⟩ hFc.continuousOn
  set Ωm : Set (Fin N → ℝ) := {q | q ∈ Ω ∧ F q = F qs} with hΩm
  have hex : ∃ j, ∃ q ∈ Ωm, N ≤ bdry q + j := ⟨N, qs, ⟨hqs, rfl⟩, by omega⟩
  obtain ⟨q, hqm, hqb⟩ := Nat.find_spec hex
  have hbmax : ∀ q' ∈ Ωm, bdry q' ≤ bdry q := by
    intro q' hq'
    by_contra hlt
    push Not at hlt
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · have := bdry_le q'; omega
    · exact Nat.find_min hex (Nat.sub_lt hpos one_pos) ⟨q', hq', by omega⟩
  obtain ⟨hqΩ, hqF⟩ := hqm
  obtain ⟨hq01, hqsum⟩ := (hmemΩ q).1 hqΩ
  have hFmax : ∀ q' ∈ Ω, F q' ≤ F q := fun q' hq' => hqF ▸ hmax hq'
  -- all interior coordinates are equal
  have hint : ∀ a b, 0 < q a → q a < 1 → 0 < q b → q b < 1 → q a = q b := by
    intro a b ha0 ha1 hb0 hb1
    by_contra hne
    have hab : a ≠ b := fun h => hne (h ▸ rfl)
    set x := q a; set y := q b
    set s := x + y
    set A := pbProb (Function.update (Function.update q a 0) b 0) k - pbProb (Function.update (Function.update q a 0) b 0) μ
    set B := pbProb (Function.update (Function.update q a 1) b 0) k - pbProb (Function.update (Function.update q a 1) b 0) μ
    set C := pbProb (Function.update (Function.update q a 1) b 1) k - pbProb (Function.update (Function.update q a 1) b 1) μ
    have hform : ∀ u v, F (Function.update (Function.update q a u) b v) =
        A + (u + v) * (B - A) + u * v * (A - 2 * B + C) := by
      intro u v
      simp only [hF]
      rw [pb_pair q hab k u v, pb_pair q hab μ u v]
      ring
    have hq_eq : Function.update (Function.update q a x) b y = q := by
      simp [x, y]
    have hmemupd : ∀ u v, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → u + v = s →
        Function.update (Function.update q a u) b v ∈ Ω := by
      intro u v hu0 hu1 hv0 hv1 huv
      refine (hmemΩ _).2 ⟨fun i => ?_, ?_⟩
      · by_cases hib : i = b
        · subst hib; simp [hv0, hv1]
        · by_cases hia : i = a
          · subst hia; simp [hib, hu0, hu1]
          · simp [hia, hib, hq01 i]
      · set U := Function.update (Function.update q a u) b v with hU
        have hrest : ∑ i ∈ (univ.erase b).erase a, U i = ∑ i ∈ (univ.erase b).erase a, q i :=
          sum_congr rfl fun i hi => by
            have hia := ne_of_mem_erase hi
            have hib := ne_of_mem_erase (mem_of_mem_erase hi)
            simp [hU, hia, hib]
        have hmem : a ∈ univ.erase b := mem_erase.2 ⟨hab, mem_univ a⟩
        have h1 := add_sum_erase univ U (mem_univ b)
        have h2 := add_sum_erase (univ.erase b) U hmem
        have h3 := add_sum_erase univ q (mem_univ b)
        have h4 := add_sum_erase (univ.erase b) q hmem
        have hUb : U b = v := by simp [hU]
        have hUa : U a = u := by simp [hU, hab]
        rw [hUb] at h1; rw [hUa] at h2
        linarith
    have hEq := hform x y
    rw [hq_eq] at hEq
    -- equalized
    have h0 := hFmax _ (hmemupd (s / 2) (s / 2) (by linarith) (by linarith) (by linarith) (by linarith) (by ring))
    rw [hform, hEq] at h0
    have hgap : x * y < s / 2 * (s / 2) := by
      have : 0 < (x - y) ^ 2 := by
        have : x - y ≠ 0 := sub_ne_zero.2 hne
        positivity
      nlinarith
    have hE1 : A - 2 * B + C ≤ 0 := by nlinarith
    -- pushed apart
    by_cases hs1 : s ≤ 1
    · have hm := hmemupd s 0 (by linarith) hs1 le_rfl zero_le_one (by ring)
      have h1 := hFmax _ hm
      rw [hform, hEq] at h1
      have hE2 : 0 ≤ A - 2 * B + C := by nlinarith [mul_pos ha0 hb0]
      have hE : A - 2 * B + C = 0 := le_antisymm hE1 hE2
      have hFe : F (Function.update (Function.update q a s) b 0) = F q := by rw [hform, hEq, hE]; ring
      have hle := hbmax _ ⟨hm, hFe.trans hqF⟩
      have hlt : bdry q < bdry (Function.update (Function.update q a s) b 0) := by
        unfold bdry
        apply card_lt_card
        rw [ssubset_iff_of_subset]
        · refine ⟨b, by simp, ?_⟩
          simp only [mem_filter, mem_univ, true_and, not_or]
          exact ⟨hb0.ne', hb1.ne⟩
        · intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi ⊢
          have hia : i ≠ a := by rintro rfl; rcases hi with h | h <;> linarith
          have hib : i ≠ b := by rintro rfl; rcases hi with h | h <;> linarith
          simpa [hia, hib] using hi
      omega
    · push Not at hs1
      have hm := hmemupd 1 (s - 1) zero_le_one le_rfl (by linarith) (by linarith) (by ring)
      have h1 := hFmax _ hm
      rw [hform, hEq] at h1
      have hgap2 : 1 * (s - 1) < x * y := by nlinarith [mul_pos (sub_pos.2 ha1) (sub_pos.2 hb1)]
      have hE2 : 0 ≤ A - 2 * B + C := by nlinarith
      have hE : A - 2 * B + C = 0 := le_antisymm hE1 hE2
      have hFe : F (Function.update (Function.update q a 1) b (s - 1)) = F q := by rw [hform, hEq, hE]; ring
      have hle := hbmax _ ⟨hm, hFe.trans hqF⟩
      have hlt : bdry q < bdry (Function.update (Function.update q a 1) b (s - 1)) := by
        unfold bdry
        apply card_lt_card
        rw [ssubset_iff_of_subset]
        · refine ⟨a, by simp [hab], ?_⟩
          simp only [mem_filter, mem_univ, true_and, not_or]
          exact ⟨ha0.ne', ha1.ne⟩
        · intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi ⊢
          have hia : i ≠ a := by rintro rfl; rcases hi with h | h <;> linarith
          have hib : i ≠ b := by rintro rfl; rcases hi with h | h <;> linarith
          simpa [hia, hib] using hi
      omega
  -- the maximizer is a shifted binomial
  set O := univ.filter fun i => q i = 1 with hO
  set I := univ.filter fun i => 0 < q i ∧ q i < 1 with hI
  obtain ⟨c, hc0, hc1, hcI⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ i ∈ I, q i = c := by
    by_cases hIne : I.Nonempty
    · obtain ⟨a, ha⟩ := hIne
      have ha' := (mem_filter.1 ha).2
      exact ⟨q a, ha'.1, ha'.2, fun i hi => hint i a (mem_filter.1 hi).2.1 (mem_filter.1 hi).2.2 ha'.1 ha'.2⟩
    · exact ⟨1 / 2, by norm_num, by norm_num, fun i hi => absurd ⟨i, hi⟩ hIne⟩
  have hOI : Disjoint O I := by
    rw [disjoint_left]; intro i h1 h2
    have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2; linarith
  have hZ : ∀ i, i ∉ O → i ∉ I → q i = 0 := by
    intro i h1 h2
    simp only [hO, hI, mem_filter, mem_univ, true_and, not_and_or, not_lt] at h1 h2
    rcases h2 with h | h
    · linarith [(hq01 i).1]
    · exact absurd (le_antisymm (hq01 i).2 h) h1
  have hconf := pb_config q c O I hOI (fun i hi => (mem_filter.1 hi).2) hcI hZ
  -- the mean
  have hsum : (O.card : ℝ) + I.card * c = μ := by
    rw [← hqsum]
    have : ∑ i, q i = ∑ i ∈ O, q i + ∑ i ∈ I, q i := by
      rw [← sum_union hOI]
      refine (sum_subset (subset_univ _) fun i _ hi => ?_).symm
      rw [mem_union, not_or] at hi; exact hZ i hi.1 hi.2
    rw [this, sum_congr rfl fun i hi => (mem_filter.1 hi).2, sum_congr rfl hcI, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have hOμ : O.card ≤ μ := by
    have : (O.card : ℝ) ≤ μ := by rw [← hsum]; nlinarith [hc0]
    exact_mod_cast this
  have hμ' : (I.card : ℝ) * c = ((μ - O.card : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hOμ]; linarith
  have hFq : F q ≤ 0 := by
    simp only [hF]
    rw [hconf k, hconf μ, if_pos hOμ]
    split_ifs with hk
    · have := binom_mode I.card (μ - O.card) c hc0 hc1 hμ' (k - O.card)
      unfold bin at this; linarith
    · have := bin_nonneg I.card hc0.le hc1.le (μ - O.card)
      unfold bin at this; linarith
  have hFp := hFmax p hpΩ
  simp only [hF] at hFp hFq
  linarith

/-! ### Moments and the Chebyshev window -/

theorem sum_wt_sup (p : Fin N → ℝ) (T : Finset (Fin N)) :
    ∑ S : Finset (Fin N), (if T ⊆ S then wt p S else 0) = ∏ i ∈ T, p i := by
  classical
  set g : Fin N → ℝ := fun j => if j ∈ T then 0 else 1 - p j with hg
  have h := prod_add (s := (univ : Finset (Fin N))) (fun i => p i) g
  rw [powerset_univ] at h
  have hl : ∏ i, (p i + g i) = ∏ i ∈ T, p i := by
    rw [← prod_subset (subset_univ T) (fun i _ hi => by simp [hg, hi])]
    · exact prod_congr rfl fun i hi => by simp [hg, hi]
  rw [hl] at h
  rw [h]
  refine sum_congr rfl fun S _ => ?_
  unfold wt
  have hc : univ \ S = Sᶜ := (compl_eq_univ_sdiff S).symm
  rw [hc]
  split_ifs with hT
  · congr 1
    exact prod_congr rfl fun i hi => by
      have : i ∉ T := fun h => (mem_compl.1 hi) (hT h)
      simp [hg, this]
  · obtain ⟨i, hiT, hiS⟩ := not_subset.1 hT
    have : ∏ i ∈ Sᶜ, g i = 0 := prod_eq_zero (mem_compl.2 hiS) (by simp [hg, hiT])
    rw [this, mul_zero]

theorem pb_sum_fun (p : Fin N → ℝ) (f : ℕ → ℝ) :
    ∑ k ∈ range (N + 1), f k * pbProb p k = ∑ S : Finset (Fin N), f S.card * wt p S := by
  classical
  simp only [pbProb_eq, mul_sum]
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (Finset (Fin N)))) (t := range (N + 1)) (g := Finset.card)
    (fun S _ => mem_range.2 (Nat.lt_succ_of_le (card_le_univ S |>.trans (by simp))))]
  refine sum_congr rfl fun k _ => sum_congr rfl fun S hS => ?_
  rw [(mem_filter.1 hS).2]

theorem pb_total (p : Fin N → ℝ) : ∑ k ∈ range (N + 1), pbProb p k = 1 := by
  have := pb_sum_fun p (fun _ => 1)
  simp only [one_mul] at this
  rw [this]
  have h := sum_wt_sup p ∅
  simp only [empty_subset, if_true, prod_empty] at h
  exact h

theorem pb_mean (p : Fin N → ℝ) : ∑ k ∈ range (N + 1), (k : ℝ) * pbProb p k = ∑ i, p i := by
  classical
  rw [pb_sum_fun p (fun k => (k : ℝ))]
  have e : ∀ S : Finset (Fin N), (S.card : ℝ) * wt p S = ∑ i, if {i} ⊆ S then wt p S else 0 := by
    intro S
    rw [← sum_filter, sum_const, nsmul_eq_mul, show (univ.filter fun i => ({i} : Finset (Fin N)) ⊆ S) = S by
      ext i; simp]
  simp_rw [e]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [sum_wt_sup]; simp

theorem pb_second (p : Fin N → ℝ) :
    ∑ k ∈ range (N + 1), (k : ℝ) ^ 2 * pbProb p k = (∑ i, p i) ^ 2 + ∑ i, p i * (1 - p i) := by
  classical
  rw [pb_sum_fun p (fun k => (k : ℝ) ^ 2)]
  have e : ∀ S : Finset (Fin N), (S.card : ℝ) ^ 2 * wt p S =
      ∑ i, ∑ j, if {i, j} ⊆ S then wt p S else 0 := by
    intro S
    have : (S.card : ℝ) ^ 2 = ∑ i, ∑ j, if i ∈ S ∧ j ∈ S then (1 : ℝ) else 0 := by
      rw [sq]
      have h1 : (S.card : ℝ) = ∑ i, if i ∈ S then (1 : ℝ) else 0 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; congr 2; ext i; simp
      rw [h1, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> simp_all
    rw [this, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    have hsub : ({i, j} : Finset (Fin N)) ⊆ S ↔ i ∈ S ∧ j ∈ S := by
      rw [insert_subset_iff, singleton_subset_iff]
    by_cases h : i ∈ S ∧ j ∈ S
    · rw [if_pos h, if_pos (hsub.2 h), one_mul]
    · rw [if_neg h, if_neg (fun h' => h (hsub.1 h')), zero_mul]
  simp_rw [e]
  rw [sum_comm]
  have e2 : ∀ i, ∑ S : Finset (Fin N), ∑ j, (if {i, j} ⊆ S then wt p S else 0) =
      ∑ j, if i = j then p i else p i * p j := by
    intro i
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_wt_sup]
    split_ifs with h
    · subst h; simp
    · rw [prod_pair h]
  simp_rw [e2]
  have e3 : ∀ i, ∑ j, (if i = j then p i else p i * p j) = p i * (∑ j, p j) + p i * (1 - p i) := by
    intro i
    rw [← sum_erase_add _ _ (mem_univ i), if_pos rfl, ← sum_erase_add (s := univ) (f := p) (mem_univ i),
      mul_add, sum_congr rfl fun j hj => if_neg (Ne.symm (ne_of_mem_erase hj)), ← mul_sum]
    ring
  simp_rw [e3]
  rw [sum_add_distrib, ← sum_mul, sq]

/-- **The Poisson-binomial mode bound.** -/
theorem pb_mode (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (μ : ℕ) (hμ : ∑ i, p i = μ) :
    (3 / 4) / (4 * Real.sqrt (∑ i, p i * (1 - p i)) + 1) ≤ pbProb p μ := by
  classical
  set V := ∑ i, p i * (1 - p i) with hV
  have hV0 : 0 ≤ V := sum_nonneg fun i _ => mul_nonneg (hp i).1 (by linarith [(hp i).2])
  have hnn : ∀ k, 0 ≤ pbProb p k := fun k => sum_nonneg fun S _ =>
    mul_nonneg (prod_nonneg fun i _ => (hp i).1) (prod_nonneg fun i _ => by linarith [(hp i).2])
  -- variance
  have hvar : ∑ k ∈ range (N + 1), ((k : ℝ) - μ) ^ 2 * pbProb p k = V := by
    have h1 := pb_total p; have h2 := pb_mean p; have h3 := pb_second p
    have : ∑ k ∈ range (N + 1), ((k : ℝ) - μ) ^ 2 * pbProb p k =
        ∑ k ∈ range (N + 1), (k : ℝ) ^ 2 * pbProb p k - 2 * μ * ∑ k ∈ range (N + 1), (k : ℝ) * pbProb p k +
          μ ^ 2 * ∑ k ∈ range (N + 1), pbProb p k := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [this, h1, h2, h3, hμ]; ring
  set a := 2 * Real.sqrt V with ha
  have ha0 : 0 ≤ a := by positivity
  have ha2 : a ^ 2 = 4 * V := by rw [ha, mul_pow, Real.sq_sqrt hV0]; norm_num
  set W := (range (N + 1)).filter fun k : ℕ => |(k : ℝ) - μ| ≤ a with hW
  -- mass outside the window
  have hout : ∑ k ∈ (range (N + 1)).filter (fun k : ℕ => ¬ |(k : ℝ) - μ| ≤ a), pbProb p k ≤ 1 / 4 := by
    rcases hV0.lt_or_eq with hVpos | hV0'
    · have : ∑ k ∈ (range (N + 1)).filter (fun k : ℕ => ¬ |(k : ℝ) - μ| ≤ a), 4 * V * pbProb p k ≤ V := by
        calc _ ≤ ∑ k ∈ (range (N + 1)).filter (fun k : ℕ => ¬ |(k : ℝ) - μ| ≤ a), ((k : ℝ) - μ) ^ 2 * pbProb p k :=
              sum_le_sum fun k hk => by
                have hk' := (mem_filter.1 hk).2
                push Not at hk'
                have : a ^ 2 ≤ ((k : ℝ) - μ) ^ 2 := by
                  rw [← sq_abs ((k : ℝ) - μ)]; exact pow_le_pow_left₀ ha0 hk'.le 2
                rw [← ha2]; exact mul_le_mul_of_nonneg_right this (hnn k)
          _ ≤ ∑ k ∈ range (N + 1), ((k : ℝ) - μ) ^ 2 * pbProb p k :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => mul_nonneg (sq_nonneg _) (hnn k)
          _ = V := hvar
      rw [← mul_sum] at this
      nlinarith
    · have hz : ∀ k ∈ (range (N + 1)).filter (fun k : ℕ => ¬ |(k : ℝ) - μ| ≤ a), pbProb p k = 0 := by
        intro k hk
        have hk' := (mem_filter.1 hk).2
        push Not at hk'
        have hpos : 0 < ((k : ℝ) - μ) ^ 2 := by
          have : 0 < |(k : ℝ) - μ| := lt_of_le_of_lt ha0 hk'
          rw [← sq_abs]; positivity
        have hle : ((k : ℝ) - μ) ^ 2 * pbProb p k ≤ V := by
          rw [← hvar]
          exact single_le_sum (f := fun k : ℕ => ((k : ℝ) - μ) ^ 2 * pbProb p k)
            (fun k _ => mul_nonneg (sq_nonneg _) (hnn k)) (mem_filter.1 hk).1
        rw [← hV0'] at hle
        have := mul_nonneg hpos.le (hnn k)
        have h0 : ((k : ℝ) - μ) ^ 2 * pbProb p k = 0 := le_antisymm hle this
        rcases mul_eq_zero.1 h0 with h | h
        · linarith
        · exact h
      rw [sum_eq_zero hz]; norm_num
  have hin : 3 / 4 ≤ ∑ k ∈ W, pbProb p k := by
    have := sum_filter_add_sum_filter_not (range (N + 1)) (fun k : ℕ => |(k : ℝ) - μ| ≤ a) (fun k => pbProb p k)
    rw [pb_total] at this; linarith
  -- the window has at most `2a + 1` points, each of mass `≤ P(X = μ)`
  have hcard : (W.card : ℝ) ≤ 2 * a + 1 := by
    set r := ⌊a⌋₊ with hr
    have hsub : W ⊆ Icc (μ - r) (μ + r) := by
      intro k hk
      have hk' := (mem_filter.1 hk).2
      rw [abs_le] at hk'
      rw [mem_Icc]
      have h1 : (k : ℝ) - μ ≤ r := by
        have : ((k : ℤ) - μ : ℤ) ≤ (r : ℤ) := by
          have h := Nat.floor_le ha0
          have : ((k : ℤ) - μ : ℝ) ≤ a := by push_cast; linarith
          have hfl : ((k : ℤ) - μ : ℤ) ≤ ⌊a⌋ := Int.le_floor.2 (by exact_mod_cast this)
          rw [hr, Int.natCast_floor_eq_floor ha0]; exact hfl
        exact_mod_cast this
      have h2 : (μ : ℝ) - k ≤ r := by
        have : ((μ : ℤ) - k : ℤ) ≤ (r : ℤ) := by
          have : ((μ : ℤ) - k : ℝ) ≤ a := by push_cast; linarith
          have hfl : ((μ : ℤ) - k : ℤ) ≤ ⌊a⌋ := Int.le_floor.2 (by exact_mod_cast this)
          rw [hr, Int.natCast_floor_eq_floor ha0]; exact hfl
        exact_mod_cast this
      constructor
      · have : ((μ : ℤ) - r : ℤ) ≤ k := by
          have : ((μ : ℤ) - k : ℤ) ≤ (r : ℤ) := by exact_mod_cast h2
          omega
        omega
      · have : (k : ℤ) ≤ μ + r := by
          have : ((k : ℤ) - μ : ℤ) ≤ (r : ℤ) := by exact_mod_cast h1
          omega
        omega
    have h1 := card_le_card hsub
    rw [Nat.card_Icc] at h1
    have h2 : μ + r + 1 - (μ - r) ≤ 2 * r + 1 := by omega
    have h3 : (r : ℝ) ≤ a := Nat.floor_le ha0
    have : (W.card : ℝ) ≤ 2 * r + 1 := by exact_mod_cast h1.trans h2
    linarith
  have hmode : ∑ k ∈ W, pbProb p k ≤ W.card * pbProb p μ := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun k _ => pb_mode_of_int p hp μ hμ k
  have hden : 0 < 4 * Real.sqrt V + 1 := by positivity
  rw [div_le_iff₀ hden]
  have hμnn := hnn μ
  calc 3 / 4 ≤ W.card * pbProb p μ := hin.trans hmode
    _ ≤ (2 * a + 1) * pbProb p μ := mul_le_mul_of_nonneg_right hcard hμnn
    _ = pbProb p μ * (4 * Real.sqrt V + 1) := by rw [ha]; ring

end PBAux

end RegularSampling.IM
