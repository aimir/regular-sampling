/-
  Proof of SWAP (ii) (full_proof.md II.5 (ii)) from SWAP (i), [IM] Theorem 1.4, MV and uniqueness.
  * Removing an edge `uw` is a bijection from the factors containing `uw` onto the factors of `G − uw` with degrees
    `y − e_u − e_w` (`card_filter_edge`); hence `P(uw)` and `P(tv | sv)` are ratios of counts.
  * `E_z[z_t − codeg(s, t) − 1{st}] = Σ_{v ≠ s,t} p_tv (1 − p_sv) + O(1)` ([IM] Theorem 1.4 at `K_m` and at
    `K_m − sv`, both at `β*(z)`).
  * MV (b): `β*(x′) = β*(x) + η` with `‖η‖_∞ = O(1/(λ m))`, and `p_bv (1 − p_av) = e^{β_b − β_a} p_av (1 − p_bv)`.
-/
import RegularSampling.Analysis.TamePair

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

/-! ### `E_z[z_t − codeg(s, t) − 1{st}]` -/

theorem logistic_lt_one' (x : ℝ) : logistic x < 1 := by
  unfold logistic; rw [div_lt_one (by positivity)]; linarith

/-- `Σ_A codeg_A(s, t) = Σ_v #{A : sv, tv ∈ A}`. -/
theorem sum_codeg (F : Finset (Fin m → Fin m → Bool)) (s t : Fin m) :
    ∑ A ∈ F, (codeg A s t : ℝ) = ∑ v, ((F.filter fun A => A s v = true ∧ A t v = true).card : ℝ) := by
  unfold codeg
  simp only [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, sum_filter]
  exact sum_comm

theorem codeg_pair {z : Fin m → ℕ} {s t v : Fin m} (hst : s ≠ t) (hvs : v ≠ s) (hvt : v ≠ t)
    (hs : 1 ≤ z s) (ht : 1 ≤ z t) (hv : 2 ≤ z v) :
    ((factors (completeHost m) z).filter fun A => A s v = true ∧ A t v = true).card =
      count (((completeHost m).remove s v).remove t v) (remSeq (remSeq z s v) t v) := by
  have h1 := card_filter_edge (completeHost m) z (u := s) (w := v) hvs.symm (by simp [completeHost, hvs.symm])
    hs (by omega) (fun A => A t v = true) (fun A => by
      simp only [delEdge]
      rw [if_neg (by rintro (⟨h, -⟩ | ⟨h, -⟩) <;> [exact hst h.symm; exact hvt h.symm])])
  refine h1.trans ?_
  have hadj : ((completeHost m).remove s v).adj t v = true := by
    simp [Host.remove, completeHost, hvt.symm, hst.symm]
  have h2 := card_filter_edge ((completeHost m).remove s v) (remSeq z s v) (u := t) (w := v) hvt.symm hadj
    (by simp [remSeq, hst.symm, hvt.symm]; omega) (by simp [remSeq]; omega) (fun _ => True) (fun _ => Iff.rfl)
  simpa [count_eq_card] using h2

theorem edge_count {z : Fin m → ℕ} {s t : Fin m} (hst : s ≠ t) (hs : 1 ≤ z s) (ht : 1 ≤ z t) :
    ((factors (completeHost m) z).filter fun A => A s t = true).card =
      count ((completeHost m).remove s t) (remSeq z s t) := by
  have h := card_filter_edge (completeHost m) z (u := s) (w := t) hst (by simp [completeHost, hst]) hs ht
    (fun _ => True) (fun _ => Iff.rfl)
  simpa [count_eq_card] using h

/-- **The expectation.** If `z` solves the degree equations at `β`, `z ≥ 2`, and the edge probabilities
`P(sv) = N₁/N` and `P(tv | sv) = N₂/N₁` are within a factor `1 ± ε` (`ε ≤ 1`) of `p_sv`, `p_tv`, then `N > 0` and
`|T/N − Σ_{v≠s,t} p_tv (1 − p_sv)| ≤ 1 + 3ε Σ_{v≠s,t} p_sv p_tv`, where
`T = Σ_A (z_t − codeg_A(s, t) − 1{st ∈ A})`. -/
theorem expect_bound (z : Fin m → ℕ) (β : Fin m → ℝ) (hdeg : ∀ j, degMap β j = z j) {s t : Fin m} (hst : s ≠ t)
    (hz : ∀ j, 2 ≤ z j) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε < 1)
    (E1 : ∀ v, v ≠ s → |(count ((completeHost m).remove s v) (remSeq z s v) : ℝ) / count (completeHost m) z -
      logistic (β s + β v)| ≤ ε * logistic (β s + β v))
    (E2 : ∀ v, v ≠ s → v ≠ t →
      |(count (((completeHost m).remove s v).remove t v) (remSeq (remSeq z s v) t v) : ℝ) /
          count ((completeHost m).remove s v) (remSeq z s v) - logistic (β t + β v)| ≤ ε * logistic (β t + β v)) :
    0 < (count (completeHost m) z : ℝ) ∧
      |((∑ A ∈ factors (completeHost m) z, ((z t : ℤ) - codeg A s t - if A s t = true then 1 else 0) : ℤ) : ℝ) /
          count (completeHost m) z -
        ∑ v ∈ (univ.erase s).erase t, logistic (β t + β v) * (1 - logistic (β s + β v))| ≤
        1 + 3 * ε * ∑ v ∈ (univ.erase s).erase t, logistic (β s + β v) * logistic (β t + β v) := by
  set N := (count (completeHost m) z : ℝ) with hN
  set F := factors (completeHost m) z
  have hp0 : ∀ j k, 0 < logistic (β j + β k) := fun j k => logistic_pos' _
  have hp1 : ∀ j k, logistic (β j + β k) < 1 := fun j k => logistic_lt_one' _
  -- `N > 0`
  have hNpos : 0 < N := by
    have h := E1 t hst.symm
    have hN0' : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    rcases hN0'.lt_or_eq with hN0 | hN0
    · exact hN0
    · exfalso
      rw [← hN0, div_zero, zero_sub, abs_neg, abs_of_pos (hp0 s t)] at h
      have := hp0 s t
      nlinarith
  refine ⟨hNpos, ?_⟩
  set U := (univ.erase s).erase t with hU
  set N1 : Fin m → ℝ := fun v => (count ((completeHost m).remove s v) (remSeq z s v) : ℝ) with hN1
  set N2 : Fin m → ℝ := fun v =>
    (count (((completeHost m).remove s v).remove t v) (remSeq (remSeq z s v) t v) : ℝ) with hN2
  have hmemU : ∀ v ∈ U, v ≠ s ∧ v ≠ t := fun v hv => ⟨(mem_erase.1 (mem_erase.1 hv).2).1, (mem_erase.1 hv).1⟩
  -- the loops vanish
  have hloop : ∀ A ∈ F, ∀ j, A j j = false := fun A hA j => by
    obtain ⟨-, hsub, -⟩ := mem_factors.1 hA
    cases h : A j j
    · rfl
    · have := hsub j j h; rw [(completeHost m).loopless j] at this; exact absurd this Bool.false_ne_true
  -- `T = N z_t − Σ_{v∈U} N₂(v) − N₁(t)`
  have hT : ((∑ A ∈ F, ((z t : ℤ) - codeg A s t - if A s t = true then 1 else 0) : ℤ) : ℝ) =
      N * z t - ∑ v ∈ U, N2 v - N1 t := by
    push_cast
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_boole, sum_codeg]
    set f : Fin m → ℝ := fun v => ((F.filter fun A => A s v = true ∧ A t v = true).card : ℝ) with hf
    have hfs : f s = 0 := by
      simp only [hf, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
      rintro A hA ⟨h, -⟩; rw [hloop A hA s] at h; exact Bool.false_ne_true h
    have hft : f t = 0 := by
      simp only [hf, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
      rintro A hA ⟨-, h⟩; rw [hloop A hA t] at h; exact Bool.false_ne_true h
    have hcodeg : ∑ v, f v = ∑ v ∈ U, N2 v := by
      rw [← sum_erase univ hfs, ← sum_erase (univ.erase s) hft]
      refine sum_congr rfl fun v hv => ?_
      obtain ⟨hvs, hvt⟩ := hmemU v hv
      simp only [hf, hN2]
      exact_mod_cast codeg_pair hst hvs hvt (by have := hz s; omega) (by have := hz t; omega) (hz v)
    rw [hcodeg]
    have hst' : ((F.filter fun A => A s t = true).card : ℝ) = N1 t := by
      simp only [hN1]; exact_mod_cast edge_count hst (by have := hz s; omega) (by have := hz t; omega)
    rw [hst', nsmul_eq_mul, hN, count_eq_card]

  -- the degree equation at `t`
  have hzt : (z t : ℝ) = logistic (β t + β s) + ∑ v ∈ U, logistic (β t + β v) := by
    rw [← hdeg t]; unfold degMap
    rw [← add_sum_erase _ _ (mem_erase.2 ⟨hst, mem_univ s⟩), hU, erase_right_comm]
  -- the pieces
  have hN1t : 0 ≤ N1 t ∧ N1 t ≤ N := by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    simp only [hN1, hN]
    rw [← edge_count hst (by have := hz s; omega) (by have := hz t; omega), count_eq_card]
    exact_mod_cast card_filter_le _ _
  have hpair : ∀ v ∈ U, |logistic (β s + β v) * logistic (β t + β v) - N2 v / N| ≤ 3 * ε * (logistic (β s + β v) * logistic (β t + β v)) := by
    intro v hv
    obtain ⟨hvs, hvt⟩ := hmemU v hv
    have e1 := E1 v hvs
    have e2 := E2 v hvs hvt
    set r1 := N1 v / N
    set r2 := N2 v / N1 v
    have hps := hp0 s v
    have hpt := hp0 t v
    have hr1 : (1 - ε) * logistic (β s + β v) ≤ r1 := by rw [abs_le] at e1; linarith
    have hN1pos : 0 < N1 v := by
      have : 0 < r1 := lt_of_lt_of_le (by nlinarith) hr1
      simp only [r1] at this
      exact (div_pos_iff_of_pos_right hNpos).1 this
    have hprod : N2 v / N = r1 * r2 := by simp only [r1, r2]; field_simp
    rw [hprod]
    have h1 : |r1 - logistic (β s + β v)| ≤ ε * logistic (β s + β v) := e1
    have h2 : |r2 - logistic (β t + β v)| ≤ ε * logistic (β t + β v) := e2
    have hr2 : |r2| ≤ (1 + ε) * logistic (β t + β v) := by
      have := abs_sub_abs_le_abs_sub r2 (logistic (β t + β v))
      rw [abs_of_pos hpt] at this; linarith
    calc |logistic (β s + β v) * logistic (β t + β v) - r1 * r2| = |(logistic (β s + β v) - r1) * r2 + logistic (β s + β v) * (logistic (β t + β v) - r2)| := by ring_nf
      _ ≤ |logistic (β s + β v) - r1| * |r2| + logistic (β s + β v) * |logistic (β t + β v) - r2| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_pos hps]
      _ ≤ ε * logistic (β s + β v) * ((1 + ε) * logistic (β t + β v)) + logistic (β s + β v) * (ε * logistic (β t + β v)) := by
          rw [abs_sub_comm (logistic (β s + β v)), abs_sub_comm (logistic (β t + β v))]
          gcongr
      _ ≤ 3 * ε * (logistic (β s + β v) * logistic (β t + β v)) := by
          nlinarith [mul_nonneg (mul_nonneg hε0 (sub_nonneg.2 hε.le)) (mul_pos hps hpt).le]
  have h1 : (N * z t - ∑ v ∈ U, N2 v - N1 t) / N = z t - (∑ v ∈ U, N2 v) / N - N1 t / N := by
    field_simp
  have h4 : ∑ v ∈ U, logistic (β t + β v) * (1 - logistic (β s + β v)) =
      ∑ v ∈ U, logistic (β t + β v) - ∑ v ∈ U, logistic (β s + β v) * logistic (β t + β v) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun v _ => by ring
  have h3 : ∑ v ∈ U, (logistic (β s + β v) * logistic (β t + β v) - N2 v / N) =
      ∑ v ∈ U, logistic (β s + β v) * logistic (β t + β v) - (∑ v ∈ U, N2 v) / N := by
    rw [sum_sub_distrib, sum_div]
  have key : (N * z t - ∑ v ∈ U, N2 v - N1 t) / N -
      ∑ v ∈ U, logistic (β t + β v) * (1 - logistic (β s + β v)) =
      (logistic (β t + β s) - N1 t / N) +
        ∑ v ∈ U, (logistic (β s + β v) * logistic (β t + β v) - N2 v / N) := by
    rw [h1, h4, h3, hzt]; ring
  rw [hT, key]
  have hfirst : |logistic (β t + β s) - N1 t / N| ≤ 1 := by
    have hr0 : 0 ≤ N1 t / N := div_nonneg hN1t.1 hNpos.le
    have hr1 : N1 t / N ≤ 1 := (div_le_one hNpos).2 hN1t.2
    have := hp0 t s
    have := hp1 t s
    rw [abs_le]; constructor <;> linarith
  calc |(logistic (β t + β s) - N1 t / N) +
        ∑ v ∈ U, (logistic (β s + β v) * logistic (β t + β v) - N2 v / N)|
      ≤ |logistic (β t + β s) - N1 t / N| +
          ∑ v ∈ U, |logistic (β s + β v) * logistic (β t + β v) - N2 v / N| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
    _ ≤ 1 + ∑ v ∈ U, 3 * ε * (logistic (β s + β v) * logistic (β t + β v)) :=
        add_le_add hfirst (sum_le_sum hpair)
    _ = 1 + 3 * ε * ∑ v ∈ U, logistic (β s + β v) * logistic (β t + β v) := by rw [mul_sum]

/-! ### [IM]'s hypotheses at `K_m` and at `K_m − sv` -/

theorem tame_deg {C : ℝ} {z : Fin m → ℕ} (ht : Tame C z) (j : Fin m) : degMap (betaStar z) j = z j := by
  have := (MVAux.delta_complete' z (betaStar z) j).symm.trans (ht.1 j); linarith

theorem z_lt {C : ℝ} {z : Fin m → ℕ} (ht : Tame C z) (hm : 2 ≤ m) (j : Fin m) : (z j : ℝ) < (m : ℝ) - 1 := by
  rw [← tame_deg ht j]; unfold degMap
  have hne : (univ.erase j).Nonempty := by
    have : 1 < (univ : Finset (Fin m)).card := by rw [card_univ, Fintype.card_fin]; omega
    obtain ⟨a, -, b, -, hab⟩ := one_lt_card.1 this
    by_cases haj : a = j
    · exact ⟨b, mem_erase.2 ⟨fun h => hab (haj.trans h.symm), mem_univ _⟩⟩
    · exact ⟨a, mem_erase.2 ⟨haj, mem_univ _⟩⟩
  calc ∑ k ∈ univ.erase j, logistic (betaStar z j + betaStar z k) < ∑ _k ∈ univ.erase j, (1 : ℝ) :=
        sum_lt_sum_of_nonempty hne fun k _ => logistic_lt_one' _
    _ = (m : ℝ) - 1 := by
        rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Nat.cast_sub (by omega), Nat.cast_one]

theorem z_le {C : ℝ} {z : Fin m → ℕ} (ht : Tame C z) (hm : 2 ≤ m) (j : Fin m) : z j + 1 ≤ m - 1 := by
  have h := z_lt ht hm j
  have : (z j : ℝ) + 1 ≤ (m : ℝ) - 1 := by
    have h2 : z j < m - 1 := by
      have : (z j : ℝ) < ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]; exact h
      exact_mod_cast this
    have : z j + 1 ≤ m - 1 := h2
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega), ← Nat.cast_add]; exact_mod_cast this
  have h3 : ((z j + 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  exact_mod_cast h3

theorem remove_adj (s v j k : Fin m) :
    ((completeHost m).remove s v).adj j k = (decide (j ≠ k) && !decide ((j = s ∧ k = v) ∨ (j = v ∧ k = s))) := rfl

theorem remove_adj_iff (s v j k : Fin m) :
    ((completeHost m).remove s v).adj j k = true ↔ j ≠ k ∧ ¬((j = s ∧ k = v) ∨ (j = v ∧ k = s)) := by
  rw [remove_adj]; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]

theorem hostDeg_remove {s v : Fin m} (hsv : s ≠ v) (j : Fin m) :
    (hostDeg ((completeHost m).remove s v) j : ℝ) = (m : ℝ) - 1 - (if j = s ∨ j = v then 1 else 0) := by
  have hm : 2 ≤ m := by
    have : 1 < (univ : Finset (Fin m)).card := one_lt_card.2 ⟨s, mem_univ _, v, mem_univ _, hsv⟩
    rwa [card_univ, Fintype.card_fin] at this
  unfold hostDeg
  by_cases hjs : j = s
  · subst hjs
    have : (univ.filter fun k => ((completeHost m).remove j v).adj j k = true) = (univ.erase j).erase v := by
      ext k; rw [mem_filter, remove_adj_iff]
      simp only [mem_erase, mem_univ, and_true, true_and]
      by_cases h1 : k = j
      · subst h1; simp
      · by_cases h2 : k = v
        · subst h2; simp
        · simp [h1, h2, Ne.symm h1]
    rw [this, card_erase_of_mem (mem_erase.2 ⟨hsv.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin, if_pos (Or.inl rfl)]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  by_cases hjv : j = v
  · subst hjv
    have : (univ.filter fun k => ((completeHost m).remove s j).adj j k = true) = (univ.erase j).erase s := by
      ext k; rw [mem_filter, remove_adj_iff]
      simp only [mem_erase, mem_univ, and_true, true_and]
      by_cases h1 : k = j
      · subst h1; simp
      · by_cases h2 : k = s
        · subst h2; simp [hjs]
        · simp [h1, h2, Ne.symm h1, hjs]
    rw [this, card_erase_of_mem (mem_erase.2 ⟨hsv, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin, if_pos (Or.inr rfl)]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  · have : (univ.filter fun k => ((completeHost m).remove s v).adj j k = true) = univ.erase j := by
      ext k; rw [mem_filter, remove_adj_iff]
      simp only [mem_erase, mem_univ, and_true, true_and]
      constructor
      · rintro ⟨h, -⟩; exact Ne.symm h
      · intro h; exact ⟨Ne.symm h, by rintro (⟨h1, -⟩ | ⟨h1, -⟩); exacts [hjs h1, hjv h1]⟩
    rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, if_neg (by tauto),
      Nat.cast_sub (by omega)]
    push_cast; ring

theorem nearComplete_K : (completeHost m).IsNearComplete 1 := by
  unfold Host.IsNearComplete
  refine le_trans (card_le_card (t := (∅ : Finset (Fin m × Fin m))) fun p hp => ?_) (by simp)
  simp only [mem_filter, mem_univ, true_and] at hp
  obtain ⟨h1, h2⟩ := hp
  simp only [completeHost, decide_eq_false_iff_not, not_not] at h2
  exact absurd h2 (ne_of_lt h1)

theorem nearComplete_remove (s v : Fin m) : ((completeHost m).remove s v).IsNearComplete 1 := by
  unfold Host.IsNearComplete
  refine card_le_one.2 fun p hp q hq => ?_
  simp only [mem_filter, mem_univ, true_and] at hp hq
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  have hp3 : ¬(p.1 ≠ p.2 ∧ ¬((p.1 = s ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = s))) := by
    rw [← remove_adj_iff]; simp [hp2]
  have hq3 : ¬(q.1 ≠ q.2 ∧ ¬((q.1 = s ∧ q.2 = v) ∨ (q.1 = v ∧ q.2 = s))) := by
    rw [← remove_adj_iff]; simp [hq2]
  push_neg at hp3 hq3
  have hp4 := hp3 (ne_of_lt hp1)
  have hq4 := hq3 (ne_of_lt hq1)
  rcases hp4 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hq4 with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact Prod.ext (a1.trans b1.symm) (a2.trans b2.symm)
  · exfalso; rw [a1, a2] at hp1; rw [b1, b2] at hq1; exact lt_asymm hp1 hq1
  · exfalso; rw [a1, a2] at hp1; rw [b1, b2] at hq1; exact lt_asymm hp1 hq1
  · exact Prod.ext (a1.trans b1.symm) (a2.trans b2.symm)

theorem filter_remove {s v : Fin m} (hsv : s ≠ v) (j : Fin m) :
    (univ.filter fun k => ((completeHost m).remove s v).adj j k = true) =
      if j = s then (univ.erase j).erase v else if j = v then (univ.erase j).erase s else univ.erase j := by
  ext k; rw [mem_filter, remove_adj_iff]
  by_cases hjs : j = s
  · subst hjs; rw [if_pos rfl]
    simp only [mem_erase, mem_univ, and_true, true_and]
    by_cases h1 : k = j
    · subst h1; simp
    · by_cases h2 : k = v
      · subst h2; simp
      · simp [h1, h2, Ne.symm h1]
  by_cases hjv : j = v
  · subst hjv; rw [if_neg hjs, if_pos rfl]
    simp only [mem_erase, mem_univ, and_true, true_and]
    by_cases h1 : k = j
    · subst h1; simp
    · by_cases h2 : k = s
      · subst h2; simp [hjs]
      · simp [h1, h2, Ne.symm h1, hjs]
  · rw [if_neg hjs, if_neg hjv]
    simp only [mem_erase, mem_univ, and_true, true_and]
    constructor
    · rintro ⟨h, -⟩; exact Ne.symm h
    · intro h; exact ⟨Ne.symm h, by rintro (⟨h1, -⟩ | ⟨h1, -⟩); exacts [hjs h1, hjv h1]⟩

theorem sum_remSeq {s v : Fin m} (hsv : s ≠ v) {z : Fin m → ℕ} (hs : 1 ≤ z s) (hv : 1 ≤ z v) :
    ∑ j, remSeq z s v j + 2 = ∑ j, z j := by
  unfold remSeq
  rw [← add_sum_erase _ _ (mem_univ s), ← add_sum_erase _ _ (mem_erase.2 ⟨hsv.symm, mem_univ v⟩),
    ← add_sum_erase _ _ (mem_univ s), ← add_sum_erase _ _ (mem_erase.2 ⟨hsv.symm, mem_univ v⟩)]
  rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl)]
  have : ∑ x ∈ (univ.erase s).erase v, (if x = s ∨ x = v then z x - 1 else z x) =
      ∑ x ∈ (univ.erase s).erase v, z x := by
    refine sum_congr rfl fun x hx => ?_
    rw [if_neg]; rintro (h | h)
    · exact (mem_erase.1 (mem_erase.1 hx).2).1 h
    · exact (mem_erase.1 hx).1 h
  rw [this]; omega

theorem delta_remove {s v : Fin m} (hsv : s ≠ v) {C : ℝ} {z : Fin m → ℕ} (ht : Tame C z) (hz : ∀ j, 1 ≤ z j)
    (j : Fin m) :
    delta ((completeHost m).remove s v) (remSeq z s v) (betaStar z) j =
      if j = s ∨ j = v then 1 - logistic (betaStar z s + betaStar z v) else 0 := by
  unfold delta
  rw [filter_remove hsv]
  have hdeg := tame_deg ht j
  unfold degMap at hdeg
  unfold lam
  by_cases hjs : j = s
  · subst hjs
    rw [if_pos rfl, if_pos (Or.inl rfl)]
    have h1 := add_sum_erase (univ.erase j) (fun k => logistic (betaStar z j + betaStar z k))
      (mem_erase.2 ⟨hsv.symm, mem_univ v⟩)
    have h2 : ((remSeq z j v j : ℕ) : ℝ) = z j - 1 := by
      unfold remSeq; rw [if_pos (Or.inl rfl), Nat.cast_sub (hz j), Nat.cast_one]
    rw [h2]; linarith
  by_cases hjv : j = v
  · subst hjv
    rw [if_neg hjs, if_pos rfl, if_pos (Or.inr rfl)]
    have h1 := add_sum_erase (univ.erase j) (fun k => logistic (betaStar z j + betaStar z k))
      (mem_erase.2 ⟨hsv, mem_univ s⟩)
    have h2 : ((remSeq z s j j : ℕ) : ℝ) = z j - 1 := by
      unfold remSeq; rw [if_pos (Or.inr rfl), Nat.cast_sub (hz j), Nat.cast_one]
    rw [h2, add_comm (betaStar z s)]; linarith
  · rw [if_neg hjs, if_neg hjv, if_neg (by tauto)]
    have h2 : ((remSeq z s v j : ℕ) : ℝ) = z j := by unfold remSeq; rw [if_neg (by tauto)]
    rw [h2]; linarith

/-- [IM]'s hypotheses at `(K_m, z, β*(z))`. -/
theorem imhyp_K (hm : 2 ≤ m) {σ B C : ℝ} {z : Fin m → ℕ} (hII : IIone σ B C z) (hB : 0 ≤ B)
    (hz : ∀ j, 1 ≤ z j) : IMHyp 1 1 2 σ (B / 2) C (completeHost m) z (betaStar z) where
  pos j := hz j
  even := hII.1
  le_host j := by rw [TiltAux.hostDeg_complete']; have := z_le hII.2.1 hm j; omega
  host := nearComplete_K
  spread := hII.2.1.2
  delta_inf j := by rw [hII.2.1.1 j]; simp
  delta_one := by simp [hII.2.1.1]
  dens := hII.2.2.1
  lam := le_trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hII.2.2.2

theorem lam_shift (S D : ℝ) (hD : 6 ≤ D) (hSD : S ≤ D) (hbig : 4 / (D - 2) ≤ S / D) :
    (S - 2) / (D - 2) ≤ S / D ∧ S / D * (1 - S / D) / 2 ≤ (S - 2) / (D - 2) * (1 - (S - 2) / (D - 2)) := by
  have hD0 : 0 < D := by linarith
  have hD2 : 0 < D - 2 := by linarith
  set l := S / D with hl
  have hl1 : l ≤ 1 := by rw [hl, div_le_one hD0]; exact hSD
  have heq : (S - 2) / (D - 2) = l - 2 * (1 - l) / (D - 2) := by
    rw [hl]; field_simp; ring
  have h2 : 2 * (1 - l) / (D - 2) ≤ 2 / (D - 2) := by
    apply div_le_div_of_nonneg_right _ hD2.le; linarith [show 0 ≤ l from le_trans (by positivity) hbig]
  have h3 : 0 ≤ 2 * (1 - l) / (D - 2) := div_nonneg (by linarith) hD2.le
  have h4 : 2 / (D - 2) = (4 / (D - 2)) / 2 := by ring
  rw [heq]
  constructor
  · linarith
  · have hlow : l / 2 ≤ l - 2 * (1 - l) / (D - 2) := by linarith
    have hq : 1 - l ≤ 1 - (l - 2 * (1 - l) / (D - 2)) := by linarith
    have hl0 : 0 ≤ l := le_trans (by positivity) hbig
    calc l * (1 - l) / 2 = l / 2 * (1 - l) := by ring
      _ ≤ (l - 2 * (1 - l) / (D - 2)) * (1 - (l - 2 * (1 - l) / (D - 2))) :=
          mul_le_mul hlow hq (by linarith) (by linarith)

theorem density_remove {s v : Fin m} (hsv : s ≠ v) (y : Fin m → ℕ) :
    density ((completeHost m).remove s v) y = (∑ j, (y j : ℝ)) / ((m : ℝ) * ((m : ℝ) - 1) - 2) := by
  unfold density
  congr 1
  simp only [hostDeg_remove hsv, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have : ∑ j : Fin m, (if j = s ∨ j = v then (1 : ℝ) else 0) = 2 := by
    rw [sum_boole]
    have : (univ.filter fun j : Fin m => j = s ∨ j = v) = {s, v} := by ext j; simp
    rw [this, card_pair hsv]; norm_num
  rw [this]; ring

/-- [IM]'s hypotheses at `(K_m − sv, z − e_s − e_v, β*(z))`, and `Λ` drops by at most a factor `2`. -/
theorem imhyp_Ksv (hm : 3 ≤ m) {σ B C : ℝ} {z : Fin m → ℕ} (hII : IIone σ B C z) (hB : 0 ≤ B)
    (hz : ∀ j, 2 ≤ z j) {s v : Fin m} (hsv : s ≠ v)
    (hbig : 4 / ((m : ℝ) * ((m : ℝ) - 1) - 2) ≤ density (completeHost m) z) :
    IMHyp 1 1 2 σ (B / 2) C ((completeHost m).remove s v) (remSeq z s v) (betaStar z) ∧
      bigLambda (completeHost m) z / 2 ≤ bigLambda ((completeHost m).remove s v) (remSeq z s v) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hz1 : ∀ j, 1 ≤ z j := fun j => by have := hz j; omega
  have hsum := sum_remSeq hsv (hz1 s) (hz1 v)
  have hsumR : ∑ j, (remSeq z s v j : ℝ) = ∑ j, (z j : ℝ) - 2 := by
    have : ((∑ j, remSeq z s v j + 2 : ℕ) : ℝ) = ((∑ j, z j : ℕ) : ℝ) := by rw [hsum]
    push_cast at this; linarith
  have hden : density (completeHost m) z = (∑ j, (z j : ℝ)) / ((m : ℝ) * ((m : ℝ) - 1)) :=
    TiltAux.density_eq (by omega) z
  have hden' : density ((completeHost m).remove s v) (remSeq z s v) =
      ((∑ j, (z j : ℝ)) - 2) / ((m : ℝ) * ((m : ℝ) - 1) - 2) := by
    rw [density_remove hsv, hsumR]
  have hSD : ∑ j, (z j : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    calc ∑ j, (z j : ℝ) ≤ ∑ _j : Fin m, ((m : ℝ) - 1) := sum_le_sum fun j _ => (z_lt hII.2.1 (by omega) j).le
      _ = (m : ℝ) * ((m : ℝ) - 1) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hshift := lam_shift (∑ j, (z j : ℝ)) ((m : ℝ) * ((m : ℝ) - 1)) (by nlinarith) hSD
    (by rw [← hden]; exact hbig)
  rw [← hden, ← hden'] at hshift
  have hΛ : bigLambda (completeHost m) z / 2 ≤ bigLambda ((completeHost m).remove s v) (remSeq z s v) := by
    unfold bigLambda; linarith [hshift.2]
  refine ⟨⟨fun j => ?_, ?_, fun j => ?_, nearComplete_remove s v, hII.2.1.2, fun j => ?_, ?_, ?_, ?_⟩, hΛ⟩
  · unfold remSeq; split_ifs <;> have := hz j <;> omega
  · have h := hII.1
    rw [← hsum] at h
    exact (Nat.even_add.1 h).2 even_two
  · have h1 := hostDeg_remove hsv j
    have h2 := z_le hII.2.1 (by omega) j
    have h3 : ((remSeq z s v j : ℕ) : ℝ) ≤ (m : ℝ) - 1 - (if j = s ∨ j = v then 1 else 0) := by
      unfold remSeq
      have h4 : ((z j + 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast h2
      rw [Nat.cast_sub (by omega)] at h4; push_cast at h4
      split_ifs with h
      · rw [Nat.cast_sub (hz1 j)]; push_cast; linarith
      · linarith
    rw [← h1] at h3; exact_mod_cast h3
  · rw [delta_remove hsv hII.2.1 hz1]
    have h0 := logistic_pos' (betaStar z s + betaStar z v)
    have h1 := logistic_lt_one' (betaStar z s + betaStar z v)
    split_ifs
    · rw [abs_of_pos (by linarith)]; linarith
    · simp
  · simp only [delta_remove hsv hII.2.1 hz1]
    have h0 := logistic_pos' (betaStar z s + betaStar z v)
    have h1 := logistic_lt_one' (betaStar z s + betaStar z v)
    have : ∑ j : Fin m, |(if j = s ∨ j = v then 1 - logistic (betaStar z s + betaStar z v) else 0)| =
        2 * (1 - logistic (betaStar z s + betaStar z v)) := by
      rw [sum_congr rfl fun j _ => by rw [apply_ite (fun x : ℝ => |x|), abs_zero,
        abs_of_pos (by linarith : (0 : ℝ) < 1 - logistic (betaStar z s + betaStar z v))]]
      rw [sum_ite, sum_const_zero, add_zero, sum_const]
      have : (univ.filter fun j : Fin m => j = s ∨ j = v) = {s, v} := by ext j; simp
      rw [this, card_pair hsv]; simp
    rw [this]; linarith
  · rw [hden']; linarith [hshift.1, hII.2.2.1, hden]
  · have h := hII.2.2.2
    have : B / 2 * (m : ℝ) ^ (σ - 1) = B * (m : ℝ) ^ (σ - 1) / 2 := by ring
    rw [this]; linarith

end SwapAux

end RegularSampling.IM
