/-
  Certified numerics: Wick pairing sums over slot bitmasks.

  `wickC cv Z` is the pairing recursion of `wickF` with arbitrary pair weights `cv`: pair the least slot of `Z` with
  each other slot. It equals `wickF` for the covariance weights (`wickF_eq_wickC`), scales by `c^{|Z|/2}` when the
  weights scale by `c` (`wickC_smul`), and commutes with ring maps (`wickC_map`). On the slot set `bset K Z` of a
  bitmask `Z < 2^K` the recursion reads off bits: the least slot is the lowest set bit, and erasing slots subtracts
  powers of two (`wickC_bits`), so a table indexed by masks in increasing order computes it.
-/
import RegularSampling.Analysis.MomPert

namespace RegularSampling.IM

namespace CumAux

open Finset

/-! ### The generic recursion -/

section Generic

variable {R : Type*} [CommRing R]

/-- **Wick's recursion with pair weights `cv`.** -/
noncomputable def wickC (cv : ℕ → ℕ → R) (Z : Finset ℕ) : R :=
  if h : Z.Nonempty then
    ∑ y ∈ (Z.erase (Z.min' h)).attach, cv (Z.min' h) y * wickC cv ((Z.erase (Z.min' h)).erase y)
  else 1
termination_by Z.card
decreasing_by
  have h1 := card_erase_lt_of_mem y.2
  have h2 := card_erase_lt_of_mem (Z.min'_mem h)
  omega

theorem wickC_empty (cv : ℕ → ℕ → R) : wickC cv ∅ = 1 := by rw [wickC]; simp

theorem wickC_nonempty (cv : ℕ → ℕ → R) {Z : Finset ℕ} (h : Z.Nonempty) :
    wickC cv Z = ∑ y ∈ Z.erase (Z.min' h), cv (Z.min' h) y * wickC cv ((Z.erase (Z.min' h)).erase y) := by
  rw [wickC, dif_pos h]
  exact sum_attach (Z.erase (Z.min' h)) (fun y => cv (Z.min' h) y * wickC cv ((Z.erase (Z.min' h)).erase y))

theorem card_erase_erase {Z : Finset ℕ} {a b : ℕ} (ha : a ∈ Z) (hb : b ∈ Z.erase a) :
    ((Z.erase a).erase b).card + 2 = Z.card := by
  rw [card_erase_of_mem hb, card_erase_of_mem ha]
  have := card_pos.2 ⟨a, ha⟩
  have := card_pos.2 ⟨b, hb⟩
  rw [card_erase_of_mem ha] at this
  omega

/-- **Scaling**: weights `c · cv` multiply the sum by `c^{⌊|Z|/2⌋}`. -/
theorem wickC_smul (c : R) (cv : ℕ → ℕ → R) :
    ∀ Z : Finset ℕ, wickC (fun z y => c * cv z y) Z = c ^ (Z.card / 2) * wickC cv Z := by
  intro Z
  induction h : Z.card using Nat.strong_induction_on generalizing Z with
  | _ k ih =>
    by_cases hZ : Z.Nonempty
    · rw [wickC_nonempty _ hZ, wickC_nonempty _ hZ, Finset.mul_sum]
      refine sum_congr rfl fun y hy => ?_
      have hc := card_erase_erase (Z.min'_mem hZ) hy
      rw [ih _ (by omega) _ rfl, show k / 2 = ((Z.erase (Z.min' hZ)).erase y).card / 2 + 1 by omega, pow_succ]
      ring
    · rw [not_nonempty_iff_eq_empty] at hZ
      subst hZ
      simp only [card_empty] at h
      subst h
      simp [wickC_empty]

/-- Ring maps commute with the recursion. -/
theorem wickC_map {R' : Type*} [CommRing R'] (f : R →+* R') (cv : ℕ → ℕ → R) :
    ∀ Z : Finset ℕ, f (wickC cv Z) = wickC (fun z y => f (cv z y)) Z := by
  intro Z
  induction h : Z.card using Nat.strong_induction_on generalizing Z with
  | _ k ih =>
    by_cases hZ : Z.Nonempty
    · rw [wickC_nonempty _ hZ, wickC_nonempty _ hZ, map_sum]
      refine sum_congr rfl fun y hy => ?_
      have hc := card_erase_erase (Z.min'_mem hZ) hy
      rw [map_mul, ih _ (by omega) _ rfl]
    · rw [not_nonempty_iff_eq_empty] at hZ
      subst hZ
      simp [wickC_empty]

end Generic

theorem wickF_eq_wickC {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (b : ℕ → Fin n → ℂ) :
    ∀ Z : Finset ℕ, wickF S b Z = wickC (fun z y => covL S (b z) (b y)) Z := by
  intro Z
  induction h : Z.card using Nat.strong_induction_on generalizing Z with
  | _ k ih =>
    by_cases hZ : Z.Nonempty
    · rw [wickF_nonempty S b hZ, wickC_nonempty _ hZ]
      refine sum_congr rfl fun y hy => ?_
      have hc := card_erase_erase (Z.min'_mem hZ) hy
      rw [ih _ (by omega) _ rfl]
    · rw [not_nonempty_iff_eq_empty] at hZ
      subst hZ
      rw [wickF_empty, wickC_empty]

/-! ### Bitmasks -/

/-- The slots of a bitmask below `K`. -/
def bset (K Z : ℕ) : Finset ℕ := (range K).filter fun j => Z.testBit j = true

theorem mem_bset {K Z j : ℕ} : j ∈ bset K Z ↔ j < K ∧ Z.testBit j = true := by simp [bset]

theorem testBit_sub_two_pow {Z i : ℕ} (hi : Z.testBit i = true) (j : ℕ) :
    (Z - 2 ^ i).testBit j = (Z.testBit j && decide (j ≠ i)) := by
  have hge := Nat.ge_two_pow_of_testBit hi
  obtain ⟨x, rfl⟩ : ∃ x, Z = 2 ^ i + x := ⟨Z - 2 ^ i, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have hxi : x.testBit i = false := by
    rw [Nat.testBit_two_pow_add_eq] at hi; simpa using hi
  rcases lt_trichotomy j i with h | rfl | h
  · rw [Nat.testBit_two_pow_add_gt h]; simp [h.ne]
  · simp [hxi]
  · have hdec := Nat.div_add_mod x (2 ^ (i + 1))
    set q := x / 2 ^ (i + 1)
    set r := x % 2 ^ (i + 1)
    have hr1 : r < 2 ^ (i + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hr : r < 2 ^ i := by
      by_contra hc
      have h1 := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (not_lt.1 hc) hr1
      have h2 : r.testBit i = (decide (i < i + 1) && x.testBit i) := Nat.testBit_mod_two_pow x (i + 1) i
      rw [h1, hxi] at h2; simp at h2
    have e1 : 2 ^ i + x = 2 ^ (i + 1) * q + (2 ^ i + r) := by omega
    have hr2 : 2 ^ i + r < 2 ^ (i + 1) := by rw [pow_succ]; omega
    rw [e1, Nat.testBit_two_pow_mul_add q hr2, ← hdec, Nat.testBit_two_pow_mul_add q hr1]
    simp [show ¬ j < i + 1 by omega, h.ne']

theorem bset_sub {K Z i : ℕ} (hi : Z.testBit i = true) : bset K (Z - 2 ^ i) = (bset K Z).erase i := by
  ext j
  simp only [mem_bset, mem_erase, testBit_sub_two_pow hi, Bool.and_eq_true, decide_eq_true_eq]
  tauto

theorem ex_testBit {Z : ℕ} (hZ : Z ≠ 0) : ∃ t, Z.testBit t = true := by
  have h1 : Z ≥ 2 ^ 0 := by rw [pow_zero]; omega
  obtain ⟨i, -, hi⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h1
  exact ⟨i, hi⟩

theorem ex_low (Z : ℕ) : ∃ t, Z.testBit t = true ∨ Z = 0 := by
  by_cases hZ : Z = 0
  · exact ⟨0, Or.inr hZ⟩
  · obtain ⟨t, ht⟩ := ex_testBit hZ; exact ⟨t, Or.inl ht⟩

/-- The lowest set bit. -/
def lowB (Z : ℕ) : ℕ := Nat.find (ex_low Z)

theorem lowB_spec {Z : ℕ} (hZ : Z ≠ 0) : Z.testBit (lowB Z) = true ∧ ∀ t < lowB Z, Z.testBit t = false := by
  have h1 := Nat.find_spec (ex_low Z)
  refine ⟨h1.resolve_right hZ, fun t ht => ?_⟩
  have := Nat.find_min (ex_low Z) ht
  simp only [not_or] at this
  simpa using this.1

theorem bset_nonempty {K Z : ℕ} (hZ : Z ≠ 0) (hK : Z < 2 ^ K) : (bset K Z).Nonempty := by
  obtain ⟨h1, -⟩ := lowB_spec hZ
  refine ⟨lowB Z, mem_bset.2 ⟨?_, h1⟩⟩
  by_contra hc
  have := Nat.testBit_lt_two_pow (hK.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc)))
  rw [h1] at this; exact absurd this (by simp)

theorem min'_bset {K Z : ℕ} (hZ : Z ≠ 0) (h : (bset K Z).Nonempty) : (bset K Z).min' h = lowB Z := by
  obtain ⟨h1, h2⟩ := lowB_spec hZ
  have hm := (bset K Z).min'_mem h
  rw [mem_bset] at hm
  refine le_antisymm ?_ ?_
  · refine (bset K Z).min'_le _ (mem_bset.2 ⟨?_, h1⟩)
    by_contra hc
    have := h2 _ (lt_of_lt_of_le hm.1 (not_lt.1 hc))
    rw [hm.2] at this; exact absurd this (by simp)
  · by_contra hc
    have := h2 _ (not_le.1 hc)
    rw [hm.2] at this; exact absurd this (by simp)

/-- **Wick's recursion on bitmasks.** -/
theorem wickC_bits {R : Type*} [CommRing R] (cv : ℕ → ℕ → R) {K Z : ℕ} (hZ : Z ≠ 0) (hK : Z < 2 ^ K) :
    wickC cv (bset K Z) = ∑ y ∈ range K, if Z.testBit y = true ∧ y ≠ lowB Z then
      cv (lowB Z) y * wickC cv (bset K (Z - 2 ^ lowB Z - 2 ^ y)) else 0 := by
  have hne := bset_nonempty hZ hK
  have hlow := (lowB_spec hZ).1
  rw [wickC_nonempty _ hne, min'_bset hZ hne, ← sum_filter]
  have hset : (bset K Z).erase (lowB Z) = (range K).filter fun y => Z.testBit y = true ∧ y ≠ lowB Z := by
    ext y; simp only [mem_erase, mem_bset, mem_filter, mem_range]; tauto
  rw [hset]
  refine sum_congr rfl fun y hy => ?_
  rw [mem_filter] at hy
  have hy2 : (Z - 2 ^ lowB Z).testBit y = true := by
    rw [testBit_sub_two_pow hlow]; simp [hy.2.1, hy.2.2]
  rw [bset_sub hy2, bset_sub hlow, ← hset]

end CumAux

end RegularSampling.IM
