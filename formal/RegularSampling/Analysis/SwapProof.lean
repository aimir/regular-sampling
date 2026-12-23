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

end SwapAux

end RegularSampling.IM
