/-
  Definitions of Part II (tameness, II.1's hypotheses, `F_p` of a sequence, factors, codegrees, `x + e_a − e_b`), and
  the proof of SWAP (i) (the switching `G ↦ G − bv + av`). The leaf statements are in `Analysis/Tame.lean`.
-/
import RegularSampling.Analysis.MVProof

namespace RegularSampling.IM

open scoped BigOperators

variable {m : ℕ}

/-! ### Definitions -/

/-! `degMap` and `logisticDeriv` are defined in `Analysis/MVProof.lean`. -/

/-- `y` is **`C`-tame**: `β*(y)` solves the degree equations on `K_m` and has spread at most `C`. -/
def Tame (C : ℝ) (y : Fin m → ℕ) : Prop :=
  (∀ j, delta (completeHost m) y (betaStar y) j = 0) ∧ ∀ j k, |betaStar y j - betaStar y k| ≤ C

/-- The hypotheses of II.1 on `K_m`: even sum, `C`-tame, density `≤ 3/5` and `Λ ≥ B m^{σ−1}`. (Positivity and
`y_j ≤ m − 1` follow from tameness.) -/
def IIone (σ B C : ℝ) (y : Fin m → ℕ) : Prop :=
  Even (∑ j, y j) ∧ Tame C y ∧ density (completeHost m) y ≤ 3 / 5 ∧
    B * (m : ℝ) ^ (σ - 1) ≤ bigLambda (completeHost m) y

/-- `F_p(y)` on `K_m` at `β*(y)` with [IM]'s truncation orders (real part; it is real, II.1). -/
noncomputable def FpSeq (p : ℕ) (σ : ℝ) (y : Fin m → ℕ) : ℝ :=
  (formulaF (completeHost m) y (betaStar y) (ell0 p σ) (ell0 p σ - 2)).re

open Classical in
/-- The `y`-factors of `G` (so `count G y` is their number). -/
noncomputable def factors (G : Host m) (y : Fin m → ℕ) : Finset (Fin m → Fin m → Bool) :=
  Finset.univ.filter (fun A : Fin m → Fin m → Bool =>
    (∀ j k, A j k = A k j) ∧ (∀ j k, A j k = true → G.adj j k = true) ∧
      ∀ j, (Finset.univ.filter (fun k => A j k = true)).card = y j)

/-- The codegree of `a` and `b` in `A`. -/
def codeg (A : Fin m → Fin m → Bool) (a b : Fin m) : ℕ :=
  (Finset.univ.filter fun v => A a v = true ∧ A b v = true).card

/-- `x + e_a − e_b`. -/
def swapSeq (x : Fin m → ℕ) (a b : Fin m) : Fin m → ℕ :=
  Function.update (Function.update x a (x a + 1)) b (x b - 1)

/-! ### SWAP (i): the switching `G ↦ G − bv + av` -/

theorem mem_factors_complete {A : Fin m → Fin m → Bool} {y : Fin m → ℕ} :
    A ∈ factors (completeHost m) y ↔ (∀ j k, A j k = A k j) ∧ (∀ j, A j j = false) ∧
      ∀ j, (Finset.univ.filter (fun k => A j k = true)).card = y j := by
  classical
  unfold factors
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, completeHost]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun j => ?_, fun j => by convert h3 j⟩
    by_contra h
    have := h2 j j (by simpa using h)
    simp at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun j k hjk => ?_, fun j => by convert h3 j⟩
    simp only [decide_eq_true_eq]
    rintro rfl
    rw [h2] at hjk; exact Bool.false_ne_true hjk

/-- Remove the edge `pv` and add the edge `qv`. -/
def sw (A : Fin m → Fin m → Bool) (p q v : Fin m) : Fin m → Fin m → Bool := fun i j =>
  if (i = p ∧ j = v) ∨ (i = v ∧ j = p) then false
  else if (i = q ∧ j = v) ∨ (i = v ∧ j = q) then true else A i j

section
variable {A : Fin m → Fin m → Bool} {p q v : Fin m}

theorem sw_symm (hs : ∀ j k, A j k = A k j) (i j : Fin m) : sw A p q v i j = sw A p q v j i := by
  unfold sw
  rw [hs i j]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem sw_loop (hl : ∀ j, A j j = false) (hvq : v ≠ q) (i : Fin m) : sw A p q v i i = false := by
  unfold sw
  split_ifs with h1 h2
  · rfl
  · exfalso
    rcases h2 with ⟨h1, h⟩ | ⟨h1, h⟩
    · exact hvq (h.symm.trans h1)
    · exact hvq (h1.symm.trans h)
  · exact hl i

theorem filter_sw_p (hpq : p ≠ q) (hvp : v ≠ p) :
    Finset.univ.filter (fun k => sw A p q v p k = true) = (Finset.univ.filter (fun k => A p k = true)).erase v := by
  ext k
  simp only [sw, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases hk : k = v
  · subst hk; simp [hvp.symm]
  · simp [hk, hpq, Ne.symm hvp]

theorem filter_sw_q (hpq : p ≠ q) (hvq : v ≠ q) :
    Finset.univ.filter (fun k => sw A p q v q k = true) = insert v (Finset.univ.filter (fun k => A q k = true)) := by
  ext k
  simp only [sw, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  by_cases hk : k = v
  · subst hk; simp [hpq.symm, Ne.symm hvq]
  · simp [hk, hpq.symm, Ne.symm hvq]

theorem filter_sw_v (hpq : p ≠ q) (hvp : v ≠ p) (hvq : v ≠ q) :
    Finset.univ.filter (fun k => sw A p q v v k = true) =
      insert q ((Finset.univ.filter (fun k => A v k = true)).erase p) := by
  ext k
  simp only [sw, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
  by_cases hkp : k = p
  · subst hkp; simp [hvp, hpq]
  · by_cases hkq : k = q
    · subst hkq; simp [hvq, hvp, hkp]
    · simp [hkp, hkq, hvp, hvq]

theorem filter_sw_other {i : Fin m} (hip : i ≠ p) (hiq : i ≠ q) (hiv : i ≠ v) :
    Finset.univ.filter (fun k => sw A p q v i k = true) = Finset.univ.filter (fun k => A i k = true) := by
  ext k
  simp [sw, hip, hiq, hiv]

theorem swapSeq_apply (y : Fin m → ℕ) (hpq : p ≠ q) (i : Fin m) :
    swapSeq y q p i = if i = p then y p - 1 else if i = q then y q + 1 else y i := by
  unfold swapSeq
  by_cases hip : i = p
  · subst hip; simp
  · by_cases hiq : i = q
    · subst hiq; simp [hip]
    · simp [hip, hiq]

theorem sw_mem_factors {y : Fin m → ℕ} (hA : A ∈ factors (completeHost m) y) (hpq : p ≠ q) (hvq : v ≠ q)
    (hpv : A p v = true) (hqv : A q v = false) : sw A p q v ∈ factors (completeHost m) (swapSeq y q p) := by
  rw [mem_factors_complete] at hA ⊢
  obtain ⟨hs, hl, hdeg⟩ := hA
  have hvp : v ≠ p := by
    rintro rfl; rw [hl] at hpv; exact Bool.false_ne_true hpv
  refine ⟨sw_symm hs, sw_loop hl hvq, fun i => ?_⟩
  rw [swapSeq_apply y hpq]
  by_cases hip : i = p
  · subst hip
    rw [filter_sw_p hpq hvp, Finset.card_erase_of_mem (by simp [hpv]), hdeg, ite_eq_left rfl]
  · by_cases hiq : i = q
    · subst hiq
      rw [filter_sw_q hpq hvq, Finset.card_insert_of_notMem (by simp [hqv]), hdeg, ite_eq_right hip, ite_eq_left rfl]
    · rw [ite_eq_right hip, ite_eq_right hiq]
      by_cases hiv : i = v
      · subst hiv
        have h1 : p ∈ Finset.univ.filter (fun k => A i k = true) := by simp [hs i p, hpv]
        have h2 : q ∉ (Finset.univ.filter (fun k => A i k = true)).erase p := by simp [hs i q, hqv]
        rw [filter_sw_v hpq hvp hvq, Finset.card_insert_of_notMem h2, Finset.card_erase_of_mem h1, hdeg]
        have : 0 < (Finset.univ.filter (fun k => A i k = true)).card := Finset.card_pos.2 ⟨p, h1⟩
        rw [hdeg] at this; omega
      · rw [filter_sw_other hip hiq hiv, hdeg]

theorem sw_sw (hs : ∀ j k, A j k = A k j) (hpv : A p v = true) (hqv : A q v = false) :
    sw (sw A p q v) q p v = A := by
  funext i j
  unfold sw
  split_ifs with h1 h2
  · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hqv.symm
    · rw [hs]; exact hqv.symm
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpv.symm
    · rw [hs]; exact hpv.symm
  all_goals rfl

theorem deg_split (hl : ∀ j, A j j = false) (p q : Fin m) :
    (Finset.univ.filter (fun k => A p k = true)).card = (if A p q = true then 1 else 0) + codeg A p q +
      (Finset.univ.filter (fun v => A p v = true ∧ A q v = false ∧ v ≠ q)).card := by
  unfold codeg
  simp only [Finset.card_filter]
  have h : ∀ v, (if A p v = true then 1 else 0 : ℕ) = (if v = q then (if A p v = true then 1 else 0) else 0) +
      (if A p v = true ∧ A q v = true then 1 else 0) + (if A p v = true ∧ A q v = false ∧ v ≠ q then 1 else 0) := by
    intro v
    by_cases hv : v = q
    · subst hv; simp [hl]
    · cases h1 : A p v <;> cases h2 : A q v <;> simp [hv]
  rw [Finset.sum_congr rfl fun v _ => h v, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

end

theorem swapSeq_swapSeq (x : Fin m → ℕ) {a b : Fin m} (hab : a ≠ b) (hb : 1 ≤ x b) :
    swapSeq (swapSeq x a b) b a = x := by
  funext i
  rw [swapSeq_apply _ hab]
  have e := swapSeq_apply x hab.symm
  by_cases hia : i = a
  · subst hia; rw [e, e, ite_eq_right hab, ite_eq_left rfl]; simp
  · by_cases hib : i = b
    · subst hib; rw [ite_eq_right hia, ite_eq_left rfl, e, ite_eq_left rfl]; omega
    · rw [ite_eq_right hia, ite_eq_right hib, e, ite_eq_right hib, ite_eq_right hia]

theorem swap_identity_aux (x : Fin m → ℕ) (a b : Fin m) (hab : a ≠ b) (hb : 1 ≤ x b) :
    ∑ A ∈ factors (completeHost m) x, ((x b : ℤ) - codeg A a b - if A a b = true then 1 else 0) =
      ∑ A ∈ factors (completeHost m) (swapSeq x a b),
        ((swapSeq x a b a : ℤ) - codeg A a b - if A a b = true then 1 else 0) := by
  classical
  set S : (Fin m → Fin m → Bool) → Finset (Fin m) :=
    fun A => Finset.univ.filter (fun v => A b v = true ∧ A a v = false ∧ v ≠ a) with hS
  set S' : (Fin m → Fin m → Bool) → Finset (Fin m) :=
    fun A => Finset.univ.filter (fun v => A a v = true ∧ A b v = false ∧ v ≠ b) with hS'
  have hF : ∀ A ∈ factors (completeHost m) x,
      ((x b : ℤ) - codeg A a b - if A a b = true then 1 else 0) = ((S A).card : ℤ) := by
    intro A hA
    obtain ⟨hs, hl, hdeg⟩ := mem_factors_complete.1 hA
    have h := deg_split hl b a
    rw [hdeg, hs b a] at h
    have hc : codeg A b a = codeg A a b := by unfold codeg; congr 1; ext v; simp [and_comm]
    rw [hc] at h
    rw [h]; push_cast; ring
  have hF' : ∀ A ∈ factors (completeHost m) (swapSeq x a b),
      ((swapSeq x a b a : ℤ) - codeg A a b - if A a b = true then 1 else 0) = ((S' A).card : ℤ) := by
    intro A hA
    obtain ⟨hs, hl, hdeg⟩ := mem_factors_complete.1 hA
    have h := deg_split hl a b
    rw [hdeg] at h
    rw [h]; push_cast; ring
  rw [Finset.sum_congr rfl hF, Finset.sum_congr rfl hF', ← Nat.cast_sum, ← Nat.cast_sum, ← Finset.card_sigma,
    ← Finset.card_sigma]
  congr 1
  refine Finset.card_nbij' (fun z => ⟨sw z.1 b a z.2, z.2⟩) (fun z => ⟨sw z.1 a b z.2, z.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨A, v⟩ hz
    rw [Finset.mem_coe, Finset.mem_sigma] at hz
    obtain ⟨hA, hv⟩ := hz
    dsimp only at hA hv
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hbv, hav, hva⟩ := hv
    obtain ⟨hs, hl, -⟩ := mem_factors_complete.1 hA
    have hvb : v ≠ b := by rintro rfl; rw [hl] at hbv; exact Bool.false_ne_true hbv
    rw [Finset.mem_coe, Finset.mem_sigma]
    refine ⟨sw_mem_factors hA hab.symm hva hbv hav, ?_⟩
    show v ∈ S' (sw A b a v)
    rw [hS']
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, hvb⟩
    · simp [sw, hab, hva.symm]
    · simp [sw]
  · rintro ⟨A, v⟩ hz
    rw [Finset.mem_coe, Finset.mem_sigma] at hz
    obtain ⟨hA, hv⟩ := hz
    dsimp only at hA hv
    simp only [hS', Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hav, hbv, hvb⟩ := hv
    obtain ⟨hs, hl, -⟩ := mem_factors_complete.1 hA
    have hva : v ≠ a := by rintro rfl; rw [hl] at hav; exact Bool.false_ne_true hav
    have := sw_mem_factors hA hab hvb hav hbv
    rw [swapSeq_swapSeq x hab hb] at this
    rw [Finset.mem_coe, Finset.mem_sigma]
    refine ⟨this, ?_⟩
    show v ∈ S (sw A a b v)
    rw [hS]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, hva⟩
    · simp [sw, hab.symm, hvb.symm]
    · simp [sw]
  · rintro ⟨A, v⟩ hz
    rw [Finset.mem_coe, Finset.mem_sigma] at hz
    obtain ⟨hA, hv⟩ := hz
    dsimp only at hA hv ⊢
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hs, -, -⟩ := mem_factors_complete.1 hA
    simp only [sw_sw hs hv.1 hv.2.1]
  · rintro ⟨A, v⟩ hz
    rw [Finset.mem_coe, Finset.mem_sigma] at hz
    obtain ⟨hA, hv⟩ := hz
    dsimp only at hA hv ⊢
    simp only [hS', Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨hs, -, -⟩ := mem_factors_complete.1 hA
    simp only [sw_sw hs hv.1 hv.2.1]

end RegularSampling.IM
