/-
  Lemma BASE (full_proof.md I.8), the counting part: the number of labelled simple graphs on `Fin k` with degree
  vector `y`, by removing vertex `0` and summing over its neighbourhoods (`gc`). The count depends only on the multiset
  of degrees (`gc_perm`), which is what makes memoization over degree multisets possible.
-/
import Mathlib

namespace RegularSampling

namespace BaseCount

open Finset

/-- Labelled simple graphs on `Fin k` with degree vector `y`. -/
def graphsOf (k : ℕ) (y : Fin k → ℕ) : Finset (Fin k → Fin k → Bool) :=
  univ.filter fun H => (∀ i j, H i j = H j i) ∧ (∀ i, H i i = false) ∧
    ∀ i, (univ.filter fun j => H i j = true).card = y i

theorem mem_graphsOf {k : ℕ} {y : Fin k → ℕ} {H : Fin k → Fin k → Bool} :
    H ∈ graphsOf k y ↔ (∀ i j, H i j = H j i) ∧ (∀ i, H i i = false) ∧
      ∀ i, (univ.filter fun j => H i j = true).card = y i := by
  simp [graphsOf]

/-- The degree vector of the rest after removing vertex `0` with neighbourhood `S` (positions in the rest). -/
def dec {k : ℕ} (y : Fin (k + 1) → ℕ) (S : Finset (Fin k)) : Fin k → ℕ :=
  fun i => y i.succ - if i ∈ S then 1 else 0

/-- **The counting recursion**: remove vertex `0`, sum over its neighbourhoods of the right size whose members have
positive degree. -/
def gc : (k : ℕ) → (Fin k → ℕ) → ℕ
  | 0, _ => 1
  | k + 1, y => ∑ S ∈ (univ : Finset (Fin k)).powersetCard (y 0),
      if (∀ i ∈ S, 1 ≤ y i.succ) then gc k (dec y S) else 0

/-! ### The count is the number of graphs -/

/-- The degree of a vertex splits into its adjacency to `0` and to the rest. -/
theorem deg_succ {k : ℕ} (H : Fin (k + 1) → Fin (k + 1) → Bool) (a : Fin (k + 1)) :
    (univ.filter fun j => H a j = true).card =
      (H a 0).toNat + (univ.filter fun j : Fin k => H a j.succ = true).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  cases H a 0 <;> simp

/-- The neighbourhood of `0` among the rest. -/
def nbr {k : ℕ} (H : Fin (k + 1) → Fin (k + 1) → Bool) : Finset (Fin k) := univ.filter fun i => H 0 i.succ = true

/-- The graph on the rest. -/
def rest {k : ℕ} (H : Fin (k + 1) → Fin (k + 1) → Bool) : Fin k → Fin k → Bool := fun i j => H i.succ j.succ

/-- The graph with vertex `0` joined to `S`, and `H'` on the rest. -/
def ext {k : ℕ} (S : Finset (Fin k)) (H' : Fin k → Fin k → Bool) : Fin (k + 1) → Fin (k + 1) → Bool :=
  fun a b => Fin.cases (Fin.cases false (fun j => decide (j ∈ S)) b) (fun i => Fin.cases (decide (i ∈ S)) (fun j => H' i j) b) a

@[simp] theorem ext_zero_zero {k : ℕ} (S : Finset (Fin k)) (H' : Fin k → Fin k → Bool) : ext S H' 0 0 = false := rfl
@[simp] theorem ext_zero_succ {k : ℕ} (S : Finset (Fin k)) (H' : Fin k → Fin k → Bool) (j : Fin k) :
    ext S H' 0 j.succ = decide (j ∈ S) := rfl
@[simp] theorem ext_succ_zero {k : ℕ} (S : Finset (Fin k)) (H' : Fin k → Fin k → Bool) (i : Fin k) :
    ext S H' i.succ 0 = decide (i ∈ S) := rfl
@[simp] theorem ext_succ_succ {k : ℕ} (S : Finset (Fin k)) (H' : Fin k → Fin k → Bool) (i j : Fin k) :
    ext S H' i.succ j.succ = H' i j := rfl

theorem ext_nbr_rest {k : ℕ} {H : Fin (k + 1) → Fin (k + 1) → Bool} (hs : ∀ i j, H i j = H j i)
    (hl : ∀ i, H i i = false) : ext (nbr H) (rest H) = H := by
  funext a b
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · simp [hl]
  · simp [nbr]
  · simp [nbr, hs i.succ 0]
  · simp [rest]

theorem nbr_ext {k : ℕ} (S : Finset (Fin k)) (H' : Fin k → Fin k → Bool) : nbr (ext S H') = S := by
  ext i; simp [nbr]

theorem rest_ext {k : ℕ} (S : Finset (Fin k)) (H' : Fin k → Fin k → Bool) : rest (ext S H') = H' := rfl

theorem card_nbr {k : ℕ} {y : Fin (k + 1) → ℕ} {H : Fin (k + 1) → Fin (k + 1) → Bool} (hH : H ∈ graphsOf (k + 1) y) :
    (nbr H).card = y 0 := by
  obtain ⟨-, hl, hd⟩ := mem_graphsOf.1 hH
  have := deg_succ H 0
  rw [hd 0, hl 0] at this
  simpa [nbr] using this.symm

theorem rest_mem {k : ℕ} {y : Fin (k + 1) → ℕ} {H : Fin (k + 1) → Fin (k + 1) → Bool} (hH : H ∈ graphsOf (k + 1) y) :
    (∀ i ∈ nbr H, 1 ≤ y i.succ) ∧ rest H ∈ graphsOf k (dec y (nbr H)) := by
  obtain ⟨hs, hl, hd⟩ := mem_graphsOf.1 hH
  have hdeg : ∀ i : Fin k, y i.succ = (H i.succ 0).toNat + ((univ.filter fun j : Fin k => rest H i j = true).card) :=
    fun i => by rw [← hd i.succ, deg_succ]; rfl
  refine ⟨fun i hi => ?_, mem_graphsOf.2 ⟨fun i j => hs _ _, fun i => hl _, fun i => ?_⟩⟩
  · simp only [nbr, mem_filter, mem_univ, true_and] at hi
    rw [hdeg i, hs i.succ 0, hi]; simp
  · unfold dec
    rw [hdeg i]
    have hmem : (i ∈ nbr H) ↔ H i.succ 0 = true := by simp [nbr, hs i.succ 0]
    by_cases h : H i.succ 0 = true
    · rw [if_pos (hmem.2 h), h]; simp
    · rw [if_neg (fun hm => h (hmem.1 hm))]
      simp only [Bool.not_eq_true] at h
      rw [h]; simp

theorem ext_mem {k : ℕ} {y : Fin (k + 1) → ℕ} {S : Finset (Fin k)} (hS : S.card = y 0) (hok : ∀ i ∈ S, 1 ≤ y i.succ)
    {H' : Fin k → Fin k → Bool} (hH' : H' ∈ graphsOf k (dec y S)) : ext S H' ∈ graphsOf (k + 1) y := by
  obtain ⟨hs, hl, hd⟩ := mem_graphsOf.1 hH'
  refine mem_graphsOf.2 ⟨fun a b => ?_, fun a => ?_, fun a => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;> simp [hs]
  · refine Fin.cases ?_ (fun i => ?_) a <;> simp [hl]
  · rw [deg_succ]
    refine Fin.cases ?_ (fun i => ?_) a
    · simp [hS]
    · have h2 : (univ.filter fun j : Fin k => ext S H' i.succ j.succ = true) = univ.filter fun j => H' i j = true := rfl
      rw [h2, hd i, ext_succ_zero]
      unfold dec
      by_cases hi : i ∈ S
      · have := hok i hi; simp [hi]; omega
      · simp [hi]

/-- **The recursion counts the graphs.** -/
theorem gc_eq_card : ∀ (k : ℕ) (y : Fin k → ℕ), gc k y = (graphsOf k y).card
  | 0, y => by
    rw [gc]
    symm
    rw [Finset.card_eq_one]
    refine ⟨fun i => i.elim0, ?_⟩
    ext H
    simp only [mem_graphsOf, mem_singleton]
    constructor
    · intro _; funext i; exact i.elim0
    · intro _; exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | k + 1, y => by
    classical
    rw [gc]
    let t : Finset (Fin k) → Finset (Fin k → Fin k → Bool) := fun S =>
      if (∀ i ∈ S, 1 ≤ y i.succ) then graphsOf k (dec y S) else ∅
    have hsum : (∑ S ∈ (univ : Finset (Fin k)).powersetCard (y 0),
        if (∀ i ∈ S, 1 ≤ y i.succ) then gc k (dec y S) else 0) =
        ∑ S ∈ (univ : Finset (Fin k)).powersetCard (y 0), (t S).card := by
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [t]
      split_ifs <;> simp [gc_eq_card k]
    rw [hsum, ← Finset.card_sigma]
    symm
    refine Finset.card_bij' (fun H _ => (⟨nbr H, rest H⟩ : Σ _ : Finset (Fin k), Fin k → Fin k → Bool))
      (fun p _ => ext p.1 p.2) (fun H hH => ?_) (fun p hp => ?_) (fun H hH => ?_) (fun p _ => ?_)
    · obtain ⟨hok, hr⟩ := rest_mem hH
      simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, t, if_pos hok]
      exact ⟨card_nbr hH, hr⟩
    · simp only [mem_sigma, mem_powersetCard, subset_univ, true_and, t] at hp
      obtain ⟨hS, hp⟩ := hp
      split_ifs at hp with hok
      · exact ext_mem hS hok hp
      · simp at hp
    · obtain ⟨hs, hl, -⟩ := mem_graphsOf.1 hH
      exact ext_nbr_rest hs hl
    · rw [nbr_ext, rest_ext]

/-! ### Relabelling -/

/-- **The count depends only on the multiset of degrees.** -/
theorem gc_perm {k : ℕ} (y : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) : gc k (y ∘ σ) = gc k y := by
  rw [gc_eq_card, gc_eq_card]
  refine Finset.card_bij' (fun H _ => fun a b => H (σ.symm a) (σ.symm b)) (fun H _ => fun a b => H (σ a) (σ b))
    (fun H hH => ?_) (fun H hH => ?_) (fun H _ => ?_) (fun H _ => ?_)
  · obtain ⟨hs, hl, hd⟩ := mem_graphsOf.1 hH
    refine mem_graphsOf.2 ⟨fun a b => hs _ _, fun a => hl _, fun a => ?_⟩
    have h := hd (σ.symm a)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
    rw [← h]
    refine Finset.card_bij' (fun j _ => σ.symm j) (fun j _ => σ j) (fun j hj => ?_) (fun j hj => ?_)
      (fun j _ => by simp) (fun j _ => by simp)
    · simpa using hj
    · simpa using hj
  · obtain ⟨hs, hl, hd⟩ := mem_graphsOf.1 hH
    refine mem_graphsOf.2 ⟨fun a b => hs _ _, fun a => hl _, fun a => ?_⟩
    have h := hd (σ a)
    simp only [Function.comp_apply] at h ⊢
    rw [← h]
    refine Finset.card_bij' (fun j _ => σ j) (fun j _ => σ.symm j) (fun j hj => ?_) (fun j hj => ?_)
      (fun j _ => by simp) (fun j _ => by simp)
    · simpa using hj
    · simpa using hj
  · funext a b; simp
  · funext a b; simp

/-! ### Masks -/

/-- The subset of `Fin k` with indicator bits `mask`. -/
def maskSet (k mask : ℕ) : Finset (Fin k) := univ.filter fun i => mask.testBit i

theorem maskSet_injOn (k : ℕ) : Set.InjOn (maskSet k) (Finset.range (2 ^ k) : Set ℕ) := by
  intro a ha b hb h
  simp only [coe_range, Set.mem_Iio] at ha hb
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · have := congrArg (fun S => (⟨i, hi⟩ : Fin k) ∈ S) h
    simpa [maskSet] using this
  · rw [Nat.testBit_eq_false_of_lt (ha.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_eq_false_of_lt (hb.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem maskSet_bijOn (k : ℕ) :
    Set.BijOn (maskSet k) (Finset.range (2 ^ k) : Set ℕ) ((univ : Finset (Finset (Fin k))) : Set (Finset (Fin k))) := by
  refine ⟨fun _ _ => by simp, maskSet_injOn k, ?_⟩
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range (2 ^ k)) (t := (univ : Finset (Finset (Fin k))))
    (fun a _ => maskSet k a) (fun _ _ => mem_univ _) (fun a b ha hb h => maskSet_injOn k ha hb h)
    (by simp [Finset.card_univ, Fintype.card_finset])
  intro S _
  obtain ⟨a, ha, h⟩ := hsurj S (mem_univ _)
  exact ⟨a, ha, h.symm⟩

/-- The weight of a mask: the count of the rest if the mask is a valid neighbourhood of vertex `0`. -/
def wt (k : ℕ) (y : Fin (k + 1) → ℕ) (mask : ℕ) : ℕ :=
  if (maskSet k mask).card = y 0 ∧ ∀ i ∈ maskSet k mask, 1 ≤ y i.succ then gc k (dec y (maskSet k mask)) else 0

/-- **The recursion over masks.** -/
theorem gc_succ_masks (k : ℕ) (y : Fin (k + 1) → ℕ) : gc (k + 1) y = ∑ mask ∈ Finset.range (2 ^ k), wt k y mask := by
  classical
  rw [gc]
  have h1 : (∑ S ∈ (univ : Finset (Fin k)).powersetCard (y 0), if (∀ i ∈ S, 1 ≤ y i.succ) then gc k (dec y S) else 0) =
      ∑ S : Finset (Fin k), if S.card = y 0 ∧ ∀ i ∈ S, 1 ≤ y i.succ then gc k (dec y S) else 0 := by
    rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
    refine Finset.sum_congr (by simp) fun S _ => ?_
    by_cases h : S.card = y 0 <;> simp [h]
  rw [h1]
  symm
  exact Finset.sum_nbij (maskSet k) (fun a ha => mem_univ _) (maskSet_injOn k) (by
      intro S _
      obtain ⟨a, ha, h⟩ := (maskSet_bijOn k).2.2 (mem_univ S)
      exact ⟨a, ha, h⟩) (fun a _ => rfl)

/-! ### Unranking -/

/-- Pick by cumulative weights: the first `a` in the list with `r < Σ_{prefix} w + w a`, and the remainder. -/
def pick : List ℕ → (ℕ → ℕ) → ℕ → ℕ × ℕ
  | [], _, r => (0, r)
  | a :: l, w, r => if r < w a then (a, r) else pick l w (r - w a)

theorem pick_spec : ∀ (l : List ℕ) (w : ℕ → ℕ) (r : ℕ), r < (l.map w).sum →
    (pick l w r).1 ∈ l ∧ (pick l w r).2 < w (pick l w r).1
  | [], w, r, h => by simp at h
  | a :: l, w, r, h => by
    unfold pick
    split_ifs with h1
    · exact ⟨List.mem_cons_self, h1⟩
    · simp only [List.map_cons, List.sum_cons] at h
      obtain ⟨h2, h3⟩ := pick_spec l w (r - w a) (by omega)
      exact ⟨List.mem_cons_of_mem _ h2, h3⟩

theorem pick_inj : ∀ (l : List ℕ) (w : ℕ → ℕ), l.Nodup → ∀ r₁ r₂, r₁ < (l.map w).sum → r₂ < (l.map w).sum →
    pick l w r₁ = pick l w r₂ → r₁ = r₂
  | [], w, _, r₁, r₂, h₁, _, _ => by simp at h₁
  | a :: l, w, hnd, r₁, r₂, h₁, h₂, h => by
    simp only [List.map_cons, List.sum_cons] at h₁ h₂
    have hnd' := List.nodup_cons.1 hnd
    unfold pick at h
    split_ifs at h with c1 c2 c2
    · exact (Prod.mk.inj h).2
    · obtain ⟨hm, -⟩ := pick_spec l w (r₂ - w a) (by omega)
      have := congrArg Prod.fst h
      simp only at this
      rw [← this] at hm
      exact absurd hm hnd'.1
    · obtain ⟨hm, -⟩ := pick_spec l w (r₁ - w a) (by omega)
      have := congrArg Prod.fst h
      simp only at this
      rw [this] at hm
      exact absurd hm hnd'.1
    · have := pick_inj l w hnd'.2 (r₁ - w a) (r₂ - w a) (by omega) (by omega) h
      omega

theorem sum_range_list (k : ℕ) (f : ℕ → ℕ) : ((List.range k).map f).sum = ∑ a ∈ Finset.range k, f a := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- **Unranking**: the graph of rank `r`. -/
def unrank : (k : ℕ) → (Fin k → ℕ) → ℕ → (Fin k → Fin k → Bool)
  | 0, _, _ => fun i _ => i.elim0
  | k + 1, y, r =>
    let p := pick (List.range (2 ^ k)) (wt k y) r
    ext (maskSet k p.1) (unrank k (dec y (maskSet k p.1)) p.2)

theorem unrank_succ (k : ℕ) (y : Fin (k + 1) → ℕ) (r : ℕ) :
    unrank (k + 1) y r = ext (maskSet k (pick (List.range (2 ^ k)) (wt k y) r).1)
      (unrank k (dec y (maskSet k (pick (List.range (2 ^ k)) (wt k y) r).1)) (pick (List.range (2 ^ k)) (wt k y) r).2) :=
  rfl

theorem pick_valid {k : ℕ} {y : Fin (k + 1) → ℕ} {r : ℕ} (h : r < gc (k + 1) y) :
    (pick (List.range (2 ^ k)) (wt k y) r).1 < 2 ^ k ∧
      ((maskSet k (pick (List.range (2 ^ k)) (wt k y) r).1).card = y 0 ∧
        ∀ i ∈ maskSet k (pick (List.range (2 ^ k)) (wt k y) r).1, 1 ≤ y i.succ) ∧
      (pick (List.range (2 ^ k)) (wt k y) r).2 < gc k (dec y (maskSet k (pick (List.range (2 ^ k)) (wt k y) r).1)) := by
  have hs : r < ((List.range (2 ^ k)).map (wt k y)).sum := by rw [sum_range_list, ← gc_succ_masks]; exact h
  obtain ⟨hm, hlt⟩ := pick_spec _ _ _ hs
  generalize pick (List.range (2 ^ k)) (wt k y) r = p at hm hlt ⊢
  have hv : (maskSet k p.1).card = y 0 ∧ ∀ i ∈ maskSet k p.1, 1 ≤ y i.succ := by
    by_contra hv; unfold wt at hlt; rw [if_neg hv] at hlt; omega
  unfold wt at hlt
  rw [if_pos hv] at hlt
  exact ⟨List.mem_range.1 hm, hv, hlt⟩

/-- Unranking lands in the graphs. -/
theorem unrank_mem : ∀ (k : ℕ) (y : Fin k → ℕ) (r : ℕ), r < gc k y → unrank k y r ∈ graphsOf k y
  | 0, y, r, _ => by
    refine mem_graphsOf.2 ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | k + 1, y, r, h => by
    obtain ⟨-, hv, hlt⟩ := pick_valid h
    rw [unrank_succ]
    exact ext_mem hv.1 hv.2 (unrank_mem k _ _ hlt)

/-- Unranking is injective on the ranks. -/
theorem unrank_inj : ∀ (k : ℕ) (y : Fin k → ℕ) (r₁ r₂ : ℕ), r₁ < gc k y → r₂ < gc k y →
    unrank k y r₁ = unrank k y r₂ → r₁ = r₂
  | 0, y, r₁, r₂, h₁, h₂, _ => by simp only [gc] at h₁ h₂; omega
  | k + 1, y, r₁, r₂, h₁, h₂, h => by
    obtain ⟨ha₁, -, hlt₁⟩ := pick_valid h₁
    obtain ⟨ha₂, -, hlt₂⟩ := pick_valid h₂
    rw [unrank_succ, unrank_succ] at h
    have hS := congrArg nbr h
    rw [nbr_ext, nbr_ext] at hS
    have ha : (pick (List.range (2 ^ k)) (wt k y) r₁).1 = (pick (List.range (2 ^ k)) (wt k y) r₂).1 :=
      maskSet_injOn k (by simpa using ha₁) (by simpa using ha₂) hS
    have hR := congrArg rest h
    rw [rest_ext, rest_ext, hS] at hR
    rw [hS] at hlt₁
    have hrem := unrank_inj k _ _ _ hlt₁ hlt₂ hR
    have hs₁ : r₁ < ((List.range (2 ^ k)).map (wt k y)).sum := by rw [sum_range_list, ← gc_succ_masks]; exact h₁
    have hs₂ : r₂ < ((List.range (2 ^ k)).map (wt k y)).sum := by rw [sum_range_list, ← gc_succ_masks]; exact h₂
    exact pick_inj _ _ (List.nodup_range) r₁ r₂ hs₁ hs₂ (Prod.ext ha hrem)

/-- **Unranking is a bijection** from the ranks onto the graphs. -/
theorem unrank_bijOn (k : ℕ) (y : Fin k → ℕ) :
    Set.BijOn (unrank k y) (Finset.range (gc k y) : Set ℕ) (graphsOf k y : Set (Fin k → Fin k → Bool)) := by
  refine ⟨fun r hr => unrank_mem k y r (by simpa using hr), fun r₁ h₁ r₂ h₂ h => unrank_inj k y r₁ r₂
    (by simpa using h₁) (by simpa using h₂) h, ?_⟩
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range (gc k y)) (t := graphsOf k y)
    (fun r hr => unrank k y r) (fun r hr => unrank_mem k y r (by simpa using hr))
    (fun r₁ r₂ h₁ h₂ h => unrank_inj k y r₁ r₂ (by simpa using h₁) (by simpa using h₂) h)
    (by rw [Finset.card_range, gc_eq_card])
  intro H hH
  obtain ⟨r, hr, h⟩ := hsurj H hH
  exact ⟨r, hr, h.symm⟩

open Classical in
/-- The rank of a graph. -/
noncomputable def rank (k : ℕ) (y : Fin k → ℕ) (H : Fin k → Fin k → Bool) : ℕ :=
  Function.invFunOn (unrank k y) (Finset.range (gc k y) : Set ℕ) H

theorem rank_spec {k : ℕ} {y : Fin k → ℕ} {H : Fin k → Fin k → Bool} (hH : H ∈ graphsOf k y) :
    rank k y H < gc k y ∧ unrank k y (rank k y H) = H := by
  have hs := (unrank_bijOn k y).surjOn hH
  have h1 := Function.invFunOn_mem hs
  have h2 := Function.invFunOn_eq hs
  refine ⟨?_, h2⟩
  unfold rank
  simpa using h1

theorem rank_injOn (k : ℕ) (y : Fin k → ℕ) : Set.InjOn (rank k y) (graphsOf k y : Set (Fin k → Fin k → Bool)) := by
  intro H₁ h₁ H₂ h₂ h
  rw [← (rank_spec h₁).2, ← (rank_spec h₂).2, h]

end BaseCount

end RegularSampling
