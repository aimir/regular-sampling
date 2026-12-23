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

/-! ### The expectation at a II.1 sequence -/

/-- The conclusion of [IM] Theorem 1.4 with `(a, b) = (1, 2)` and the given constants. -/
def EdgeProb (σ B C c : ℝ) (m₀ : ℕ) : Prop :=
  ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMHyp 1 1 2 σ B C G y β →
    ∀ u w : Fin m, G.adj u w = true →
      |(count (G.remove u w) (fun j => if j = u ∨ j = w then y j - 1 else y j) : ℝ) / count G y - lam β u w| ≤
        c * lam β u w / (bigLambda G y * m)

/-- **The expectation at a II.1 sequence.** With [IM] Theorem 1.4 (constant `c`) and `ε = 2|c|/(Λ m) < 1`,
`|T_z(s, t)/N_z − Σ_{v≠s,t} p_tv (1 − p_sv)| ≤ 1 + 9|c| e^{4C}`. -/
theorem expect_II (hm : 6 ≤ m) {σ B C c : ℝ} {m₀ : ℕ} (hEP : EdgeProb σ (B / 2) C c m₀) (hm₀ : m₀ ≤ m)
    {z : Fin m → ℕ} (hII : IIone σ B C z) (hB : 0 ≤ B) (hz : ∀ j, 2 ≤ z j)
    (hbig : 4 / ((m : ℝ) * ((m : ℝ) - 1) - 2) ≤ density (completeHost m) z)
    (hε : 2 * |c| / (bigLambda (completeHost m) z * m) < 1) (hΛ : 0 < bigLambda (completeHost m) z)
    {s t : Fin m} (hst : s ≠ t) :
    0 < (count (completeHost m) z : ℝ) ∧
      |((∑ A ∈ factors (completeHost m) z, ((z t : ℤ) - codeg A s t - if A s t = true then 1 else 0) : ℤ) : ℝ) /
          count (completeHost m) z -
        ∑ v ∈ (univ.erase s).erase t,
          logistic (betaStar z t + betaStar z v) * (1 - logistic (betaStar z s + betaStar z v))| ≤
        1 + 9 * |c| * Real.exp (4 * C) := by
  set β := betaStar z
  set Λ := bigLambda (completeHost m) z with hΛdef
  set lamd := density (completeHost m) z with hlamd
  set ε := 2 * |c| / (Λ * m) with hεdef
  have hmR : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hz1 : ∀ j, 1 ≤ z j := fun j => by have := hz j; omega
  have hΛm : 0 < Λ * m := by positivity
  have hε0 : 0 ≤ ε := div_nonneg (by positivity) hΛm.le
  have hK := imhyp_K (by omega) hII hB hz1
  have E1 : ∀ v, v ≠ s → |(count ((completeHost m).remove s v) (remSeq z s v) : ℝ) / count (completeHost m) z -
      logistic (β s + β v)| ≤ ε * logistic (β s + β v) := by
    intro v hvs
    have h := hEP m hm₀ (completeHost m) z β hK s v (by simp [completeHost, Ne.symm hvs])
    refine h.trans ?_
    unfold lam
    have hp := logistic_pos' (β s + β v)
    calc c * logistic (β s + β v) / (Λ * m) ≤ 2 * |c| * logistic (β s + β v) / (Λ * m) := by
          apply div_le_div_of_nonneg_right _ hΛm.le
          exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self c, abs_nonneg c]) hp.le
      _ = ε * logistic (β s + β v) := by rw [hεdef]; ring
  have E2 : ∀ v, v ≠ s → v ≠ t →
      |(count (((completeHost m).remove s v).remove t v) (remSeq (remSeq z s v) t v) : ℝ) /
          count ((completeHost m).remove s v) (remSeq z s v) - logistic (β t + β v)| ≤ ε * logistic (β t + β v) := by
    intro v hvs hvt
    obtain ⟨hK', hΛ'⟩ := imhyp_Ksv (by omega) hII hB hz hvs.symm hbig
    have hadj : ((completeHost m).remove s v).adj t v = true := by
      rw [remove_adj_iff]
      exact ⟨Ne.symm hvt, by rintro (⟨h1, -⟩ | ⟨h1, -⟩); exacts [hst h1.symm, hvt h1.symm]⟩
    have h := hEP m hm₀ _ _ β hK' t v hadj
    refine h.trans ?_
    unfold lam
    have hp := logistic_pos' (β t + β v)
    have hΛ'pos : 0 < bigLambda ((completeHost m).remove s v) (remSeq z s v) := by linarith
    rw [hεdef]
    calc c * logistic (β t + β v) / (bigLambda ((completeHost m).remove s v) (remSeq z s v) * m)
        ≤ |c| * logistic (β t + β v) / (Λ / 2 * m) := by
          apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (le_abs_self c) hp.le)
            (by positivity) (mul_le_mul_of_nonneg_right hΛ' (by positivity))
      _ = 2 * |c| / (Λ * m) * logistic (β t + β v) := by field_simp
  obtain ⟨hN, hbound⟩ := expect_bound z β (tame_deg hII.2.1) hst hz ε hε0 hε E1 E2
  refine ⟨hN, hbound.trans ?_⟩
  -- `3 ε Σ p_sv p_tv ≤ 9 |c| e^{4C}`
  have hpair : ∀ v, logistic (β s + β v) * logistic (β t + β v) ≤ (Real.exp (2 * C) * lamd) ^ 2 := by
    intro v
    have h1 := (TiltAux.tame_pair (by omega) hII.2.1 s v).2.1
    have h2 := (TiltAux.tame_pair (by omega) hII.2.1 t v).2.1
    rw [sq]; exact mul_le_mul h1 h2 (logistic_pos' _).le (by linarith [logistic_pos' (β s + β v)])
  have hsum : ∑ v ∈ (univ.erase s).erase t, logistic (β s + β v) * logistic (β t + β v) ≤
      m * (Real.exp (2 * C) * lamd) ^ 2 := by
    calc _ ≤ ∑ _v ∈ (univ.erase s).erase t, (Real.exp (2 * C) * lamd) ^ 2 := sum_le_sum fun v _ => hpair v
      _ ≤ ∑ _v : Fin m, (Real.exp (2 * C) * lamd) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
      _ = m * (Real.exp (2 * C) * lamd) ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlam35 : lamd ≤ 3 / 5 := hII.2.2.1
  have hlam0 : 0 < lamd := by
    by_contra h; push_neg at h
    have : Λ ≤ 0 := by
      rw [hΛdef]; unfold bigLambda
      exact mul_nonpos_of_nonpos_of_nonneg h (by linarith)
    linarith
  have hΛeq : Λ = lamd * (1 - lamd) := rfl
  have he4 : Real.exp (2 * C) ^ 2 = Real.exp (4 * C) := by rw [← Real.exp_nat_mul]; ring_nf
  have key : 3 * ε * (m * (Real.exp (2 * C) * lamd) ^ 2) ≤ 9 * |c| * Real.exp (4 * C) := by
    rw [hεdef, hΛeq]
    have hq : 0 < 1 - lamd := by linarith
    have hmpos : (0 : ℝ) < m := by linarith
    rw [show 3 * (2 * |c| / (lamd * (1 - lamd) * m)) * (m * (Real.exp (2 * C) * lamd) ^ 2) =
        6 * |c| * Real.exp (2 * C) ^ 2 * (lamd / (1 - lamd)) by field_simp; ring, he4]
    have : lamd / (1 - lamd) ≤ 3 / 2 := by rw [div_le_iff₀ hq]; linarith
    have h0 : 0 ≤ 6 * |c| * Real.exp (4 * C) := by positivity
    nlinarith
  have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 3 * ε)
  linarith

/-! ### MV (b) and the ratio -/

theorem weights_II (hm : 2 ≤ m) {σ B C : ℝ} {x : Fin m → ℕ} (hII : IIone σ B C x) (j k : Fin m) (y : ℝ)
    (hy : |y - (betaStar x j + betaStar x k)| ≤ 2) :
    Real.exp (-(4 + 4 * C)) * bigLambda (completeHost m) x ≤ logisticDeriv y ∧
      logisticDeriv y ≤ Real.exp (4 + 4 * C) * bigLambda (completeHost m) x := by
  obtain ⟨p1, p2, p3, p4⟩ := TiltAux.tame_pair hm hII.2.1 j k
  have hnear := logisticDeriv_near (betaStar x j + betaStar x k) y hy
  set lamd := density (completeHost m) x
  set p := logistic (betaStar x j + betaStar x k)
  have hl0 : 0 ≤ lamd := div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hq0 : 0 ≤ 1 - lamd := by linarith [hII.2.2.1]
  have he1 : Real.exp (-(4 + 4 * C)) = Real.exp (-4) * (Real.exp (-(2 * C)) * Real.exp (-(2 * C))) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have he2 : Real.exp (4 + 4 * C) = Real.exp 4 * (Real.exp (2 * C) * Real.exp (2 * C)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  unfold bigLambda
  have hlow : Real.exp (-(2 * C)) * lamd * (Real.exp (-(2 * C)) * (1 - lamd)) ≤ p * (1 - p) :=
    mul_le_mul p1 p3 (by positivity) (by linarith [mul_nonneg (Real.exp_pos (-(2 * C))).le hl0])
  have hhigh : p * (1 - p) ≤ Real.exp (2 * C) * lamd * (Real.exp (2 * C) * (1 - lamd)) :=
    mul_le_mul p2 p4 (by linarith [mul_nonneg (Real.exp_pos (-(2 * C))).le hq0]) (by positivity)
  constructor
  · calc Real.exp (-(4 + 4 * C)) * (lamd * (1 - lamd))
        = Real.exp (-4) * (Real.exp (-(2 * C)) * lamd * (Real.exp (-(2 * C)) * (1 - lamd))) := by rw [he1]; ring
      _ ≤ Real.exp (-4) * (p * (1 - p)) := mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
      _ ≤ logisticDeriv y := hnear.1
  · calc logisticDeriv y ≤ Real.exp 4 * (p * (1 - p)) := hnear.2
      _ ≤ Real.exp 4 * (Real.exp (2 * C) * lamd * (Real.exp (2 * C) * (1 - lamd))) :=
          mul_le_mul_of_nonneg_left hhigh (Real.exp_pos _).le
      _ = Real.exp (4 + 4 * C) * (lamd * (1 - lamd)) := by rw [he2]; ring

/-- **MV (b)**: `β*(x + e_a − e_b) = β*(x) + η` with `‖η‖_∞ ≤ ρ = Ξ e^{4+4C}/((m − 1) Λ)`. -/
theorem mv_shift (hm : 6 ≤ m) {σ B C : ℝ} {x : Fin m → ℕ} (hII : IIone σ B C x) {a b : Fin m} (hab : a ≠ b)
    (hb : 1 ≤ x b) (hΛ : 0 < bigLambda (completeHost m) x)
    (hρ : xi (Real.exp (-(8 + 8 * C))) * Real.exp (4 + 4 * C) / (((m : ℝ) - 1) * bigLambda (completeHost m) x) < 1) :
    ∀ j, |betaStar (swapSeq x a b) j - betaStar x j| ≤
      xi (Real.exp (-(8 + 8 * C))) * Real.exp (4 + 4 * C) / (((m : ℝ) - 1) * bigLambda (completeHost m) x) := by
  set β := betaStar x
  set Λ := bigLambda (completeHost m) x
  set Δ : Fin m → ℝ := fun j => (swapSeq x a b j : ℝ) - x j with hΔ
  have hΔb : ∀ j, |Δ j| ≤ 1 := by
    intro j
    simp only [hΔ]
    rw [swapSeq_apply x (Ne.symm hab) j]
    split_ifs with h1 h2
    · subst h1; rw [Nat.cast_sub hb]; simp
    · subst h2; push_cast; simp
    · simp
  set wlo := Real.exp (-(4 + 4 * C)) * Λ
  set whi := Real.exp (4 + 4 * C) * Λ
  have hwlo : 0 < wlo := by positivity
  have hratio : wlo / whi = Real.exp (-(8 + 8 * C)) := by
    simp only [wlo, whi]; rw [mul_div_mul_right _ _ hΛ.ne', ← Real.exp_sub]; ring_nf
  have hρeq : 1 * xi (wlo / whi) / (((m : ℝ) - 1) * wlo) =
      xi (Real.exp (-(8 + 8 * C))) * Real.exp (4 + 4 * C) / (((m : ℝ) - 1) * Λ) := by
    rw [hratio, one_mul]
    simp only [wlo]
    have hm6 : (6 : ℝ) ≤ m := by exact_mod_cast hm
    have hm1 : ((m : ℝ) - 1) ≠ 0 := by linarith
    rw [Real.exp_neg (4 + 4 * C)]
    field_simp
  have hw : ∀ j k, j ≠ k → ∀ y, |y - (β j + β k)| ≤ 2 * 1 → wlo ≤ logisticDeriv y ∧ logisticDeriv y ≤ whi :=
    fun j k _ y hy => weights_II (by omega) hII j k y (by simpa using hy)
  obtain ⟨η, hη1, hη2, -⟩ := MVAux.mv_main hm β Δ 1 1 wlo whi one_pos hwlo hw hΔb (by rw [hρeq]; exact hρ)
  have hdeg : ∀ j, degMap (β + η) j = swapSeq x a b j := by
    intro j; rw [hη1 j, tame_deg hII.2.1 j]; simp only [hΔ]; ring
  have hβ' := MVAux.sol_unique_main (by omega) (swapSeq x a b) (β + η) hdeg
  intro j
  rw [hβ']
  simp only [Pi.add_apply, add_sub_cancel_left]
  have := hη2 j
  rwa [hρeq] at this

/-- **The ratio.** From `T/N = e^Δ M₀ + R`, `T/N′ = M′ + R′` (`|R|, |R′| ≤ K ≤ M₀/4`) and `M′ ∈ e^{±4ρ} M₀`
(`ρ ≤ 1/16`): `|N′/N − e^Δ| ≤ e^Δ (16ρ + 2K(e^{−Δ} + 1)/M₀)`. -/
theorem ratio_bound (N N' T M₀ M' R R' E ρ K : ℝ) (hN : 0 < N) (hN' : 0 < N') (hT : T / N = E * M₀ + R)
    (hT' : T / N' = M' + R') (hR : |R| ≤ K) (hR' : |R'| ≤ K) (hM₀ : 0 < M₀)
    (hMlo : Real.exp (-(4 * ρ)) * M₀ ≤ M') (hMhi : M' ≤ Real.exp (4 * ρ) * M₀) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 16)
    (hK : 4 * K ≤ M₀) (hE : 0 < E) :
    |N' / N - E| ≤ E * (16 * ρ + 2 * K * (1 / E + 1) / M₀) := by
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) hR
  have he1 : 1 - 4 * ρ ≤ Real.exp (-(4 * ρ)) := by linarith [Real.add_one_le_exp (-(4 * ρ))]
  have he2 : Real.exp (4 * ρ) - 1 ≤ 8 * ρ := by
    have := Real.abs_exp_sub_one_le (x := 4 * ρ) (by rw [abs_of_nonneg (by linarith)]; linarith)
    rw [abs_of_nonneg (by linarith [Real.add_one_le_exp (4 * ρ)]), abs_of_nonneg (by linarith)] at this
    linarith
  have hD : M₀ / 2 ≤ M' + R' := by
    have := (abs_le.1 hR').1
    nlinarith
  have hDpos : 0 < M' + R' := by linarith
  have hTpos : 0 < T := by
    have : 0 < T / N' := by rw [hT']; exact hDpos
    exact (div_pos_iff_of_pos_right hN').1 this
  have hratio : N' / N = (E * M₀ + R) / (M' + R') := by
    rw [← hT, ← hT']; field_simp
  rw [hratio]
  have hnum : |E * M₀ + R - E * (M' + R')| ≤ E * (8 * ρ * M₀) + K + E * K := by
    have h1 : |M₀ - M'| ≤ 8 * ρ * M₀ := by
      rw [abs_le]; constructor <;> nlinarith
    calc |E * M₀ + R - E * (M' + R')| = |E * (M₀ - M') + R - E * R'| := by ring_nf
      _ ≤ |E * (M₀ - M')| + |R| + |E * R'| := by
          refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ E * (8 * ρ * M₀) + K + E * K := by
          rw [abs_mul, abs_mul, abs_of_pos hE]
          gcongr
  rw [show (E * M₀ + R) / (M' + R') - E = (E * M₀ + R - E * (M' + R')) / (M' + R') by field_simp,
    abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]
  calc |E * M₀ + R - E * (M' + R')| ≤ E * (8 * ρ * M₀) + K + E * K := hnum
    _ ≤ E * (16 * ρ + 2 * K * (1 / E + 1) / M₀) * (M₀ / 2) := by
        rw [show E * (16 * ρ + 2 * K * (1 / E + 1) / M₀) * (M₀ / 2) = E * (8 * ρ * M₀) + K + E * K by
          field_simp; ring]
    _ ≤ E * (16 * ρ + 2 * K * (1 / E + 1) / M₀) * (M' + R') :=
        mul_le_mul_of_nonneg_left hD (by positivity)

/-! ### Pieces of the assembly -/

theorem sum_swapSeq (x : Fin m → ℕ) {a b : Fin m} (hab : a ≠ b) (hb : 1 ≤ x b) :
    ∑ j, swapSeq x a b j = ∑ j, x j := by
  have h : ∀ j, (swapSeq x a b j : ℤ) = x j + (if j = a then 1 else 0) - (if j = b then 1 else 0) := by
    intro j
    rw [swapSeq_apply x (Ne.symm hab) j]
    by_cases hjb : j = b
    · subst hjb
      rw [if_pos rfl, if_neg (fun h => hab h.symm), if_pos rfl, Nat.cast_sub hb]; push_cast; ring
    · by_cases hja : j = a
      · subst hja
        rw [if_neg hjb, if_pos rfl, if_pos rfl, if_neg hjb]; push_cast; ring
      · rw [if_neg hjb, if_neg hja, if_neg hja, if_neg hjb]; ring
  have h2 : ((∑ j, swapSeq x a b j : ℕ) : ℤ) = ((∑ j, x j : ℕ) : ℤ) := by
    push_cast
    rw [sum_congr rfl fun j _ => h j, sum_sub_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq']
    simp
  exact_mod_cast h2

theorem density_swap (x : Fin m → ℕ) {a b : Fin m} (hab : a ≠ b) (hb : 1 ≤ x b) :
    density (completeHost m) (swapSeq x a b) = density (completeHost m) x := by
  unfold density
  congr 1
  exact_mod_cast sum_swapSeq x hab hb

theorem z_ge_two (hm : 2 ≤ m) {σ B C : ℝ} {z : Fin m → ℕ} (hII : IIone σ B C z)
    (hbig : 2 * Real.exp (2 * C) ≤ ((m : ℝ) - 1) * density (completeHost m) z) (j : Fin m) : 2 ≤ z j := by
  have hdeg := tame_deg hII.2.1 j
  unfold degMap at hdeg
  have hlow : ∀ k, Real.exp (-(2 * C)) * density (completeHost m) z ≤ logistic (betaStar z j + betaStar z k) :=
    fun k => (TiltAux.tame_pair hm hII.2.1 j k).1
  have h1 : ((m : ℝ) - 1) * (Real.exp (-(2 * C)) * density (completeHost m) z) ≤ z j := by
    rw [← hdeg]
    calc ((m : ℝ) - 1) * (Real.exp (-(2 * C)) * density (completeHost m) z)
        = ∑ _k ∈ univ.erase j, Real.exp (-(2 * C)) * density (completeHost m) z := by
          rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub (by omega), Nat.cast_one]
      _ ≤ _ := sum_le_sum fun k _ => hlow k
  have he : Real.exp (-(2 * C)) * Real.exp (2 * C) = 1 := by rw [← Real.exp_add]; simp
  have h2 : (2 : ℝ) ≤ z j := by
    have : Real.exp (-(2 * C)) * (2 * Real.exp (2 * C)) ≤ Real.exp (-(2 * C)) * (((m : ℝ) - 1) * density (completeHost m) z) :=
      mul_le_mul_of_nonneg_left hbig (Real.exp_pos _).le
    rw [show Real.exp (-(2 * C)) * (2 * Real.exp (2 * C)) = 2 by rw [mul_left_comm, he, mul_one]] at this
    linarith
  exact_mod_cast h2

theorem T_symm (y : Fin m → ℕ) (a b : Fin m) (c : ℕ) :
    ∑ A ∈ factors (completeHost m) y, ((c : ℤ) - codeg A a b - if A a b = true then 1 else 0) =
      ∑ A ∈ factors (completeHost m) y, ((c : ℤ) - codeg A b a - if A b a = true then 1 else 0) := by
  refine sum_congr rfl fun A hA => ?_
  obtain ⟨hs, -, -⟩ := mem_factors.1 hA
  have h1 : codeg A a b = codeg A b a := by unfold codeg; congr 1; ext v; simp [and_comm]
  rw [h1, hs a b]

theorem logistic_swap_identity (x y : ℝ) :
    logistic x * (1 - logistic y) = Real.exp (x - y) * (logistic y * (1 - logistic x)) := by
  unfold logistic
  have h1 : (1 + Real.exp x) ≠ 0 := by positivity
  have h2 : (1 + Real.exp y) ≠ 0 := by positivity
  rw [Real.exp_sub]
  field_simp
  ring

theorem M_identity (β : Fin m → ℝ) (a b : Fin m) (U : Finset (Fin m)) :
    ∑ v ∈ U, logistic (β b + β v) * (1 - logistic (β a + β v)) =
      Real.exp (β b - β a) * ∑ v ∈ U, logistic (β a + β v) * (1 - logistic (β b + β v)) := by
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [logistic_swap_identity]; congr 2; ring

theorem M_shift (β η : Fin m → ℝ) (ρ : ℝ) (hη : ∀ j, |η j| ≤ ρ) (a b : Fin m) (U : Finset (Fin m)) :
    Real.exp (-(4 * ρ)) * ∑ v ∈ U, logistic (β a + β v) * (1 - logistic (β b + β v)) ≤
        ∑ v ∈ U, logistic ((β + η) a + (β + η) v) * (1 - logistic ((β + η) b + (β + η) v)) ∧
      ∑ v ∈ U, logistic ((β + η) a + (β + η) v) * (1 - logistic ((β + η) b + (β + η) v)) ≤
        Real.exp (4 * ρ) * ∑ v ∈ U, logistic (β a + β v) * (1 - logistic (β b + β v)) := by
  have hterm : ∀ v, Real.exp (-(4 * ρ)) * (logistic (β a + β v) * (1 - logistic (β b + β v))) ≤
        logistic ((β + η) a + (β + η) v) * (1 - logistic ((β + η) b + (β + η) v)) ∧
      logistic ((β + η) a + (β + η) v) * (1 - logistic ((β + η) b + (β + η) v)) ≤
        Real.exp (4 * ρ) * (logistic (β a + β v) * (1 - logistic (β b + β v))) := by
    intro v
    simp only [Pi.add_apply]
    have t1 : |η a + η v| ≤ 2 * ρ := (abs_add_le _ _).trans (by linarith [hη a, hη v])
    have t2 : |-(η b + η v)| ≤ 2 * ρ := by rw [abs_neg]; exact (abs_add_le _ _).trans (by linarith [hη b, hη v])
    have e1 : Real.exp |η a + η v| ≤ Real.exp (2 * ρ) := Real.exp_le_exp.2 t1
    have e2 : Real.exp |-(η b + η v)| ≤ Real.exp (2 * ρ) := Real.exp_le_exp.2 t2
    have e3 : Real.exp (-(2 * ρ)) ≤ Real.exp (-|η a + η v|) := Real.exp_le_exp.2 (by linarith)
    have e4 : Real.exp (-(2 * ρ)) ≤ Real.exp (-|-(η b + η v)|) := Real.exp_le_exp.2 (by linarith)
    have a1 := logistic_add_le (β a + β v) (η a + η v)
    have a2 := le_logistic_add (β a + β v) (η a + η v)
    have b1 := logistic_add_le (-(β b + β v)) (-(η b + η v))
    have b2 := le_logistic_add (-(β b + β v)) (-(η b + η v))
    rw [← one_sub_logistic] at b1 b2
    rw [show -(β b + β v) + -(η b + η v) = -(β b + η b + (β v + η v)) by ring, ← one_sub_logistic] at b1 b2
    rw [show β a + η a + (β v + η v) = β a + β v + (η a + η v) by ring]
    have p0 := logistic_pos' (β a + β v)
    have q0 : 0 < 1 - logistic (β b + β v) := by rw [one_sub_logistic]; exact logistic_pos' _
    have p1 := logistic_pos' (β a + β v + (η a + η v))
    have q1 : 0 < 1 - logistic (β b + η b + (β v + η v)) := by rw [one_sub_logistic]; exact logistic_pos' _
    have e8 : Real.exp (4 * ρ) = Real.exp (2 * ρ) * Real.exp (2 * ρ) := by rw [← Real.exp_add]; ring_nf
    have e8' : Real.exp (-(4 * ρ)) = Real.exp (-(2 * ρ)) * Real.exp (-(2 * ρ)) := by rw [← Real.exp_add]; ring_nf
    constructor
    · calc Real.exp (-(4 * ρ)) * (logistic (β a + β v) * (1 - logistic (β b + β v)))
          = (Real.exp (-(2 * ρ)) * logistic (β a + β v)) * (Real.exp (-(2 * ρ)) * (1 - logistic (β b + β v))) := by
            rw [e8']; ring
        _ ≤ (Real.exp (-|η a + η v|) * logistic (β a + β v)) *
              (Real.exp (-|-(η b + η v)|) * (1 - logistic (β b + β v))) := by gcongr
        _ ≤ _ := mul_le_mul a2 b2 (by positivity) p1.le
    · calc logistic (β a + β v + (η a + η v)) * (1 - logistic (β b + η b + (β v + η v)))
          ≤ (Real.exp |η a + η v| * logistic (β a + β v)) *
              (Real.exp |-(η b + η v)| * (1 - logistic (β b + β v))) := mul_le_mul a1 b1 q1.le (by positivity)
        _ ≤ (Real.exp (2 * ρ) * logistic (β a + β v)) * (Real.exp (2 * ρ) * (1 - logistic (β b + β v))) := by
            gcongr
        _ = _ := by rw [e8]; ring
  constructor
  · rw [mul_sum]; exact sum_le_sum fun v _ => (hterm v).1
  · rw [mul_sum]; exact sum_le_sum fun v _ => (hterm v).2

theorem M_lower (hm : 2 ≤ m) {σ B C : ℝ} {x : Fin m → ℕ} (hII : IIone σ B C x) (a b : Fin m) (U : Finset (Fin m)) :
    (U.card : ℝ) * (Real.exp (-(4 * C)) * bigLambda (completeHost m) x) ≤
      ∑ v ∈ U, logistic (betaStar x a + betaStar x v) * (1 - logistic (betaStar x b + betaStar x v)) := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun v _ => ?_
  obtain ⟨p1, -, -, -⟩ := TiltAux.tame_pair hm hII.2.1 a v
  obtain ⟨-, -, q3, -⟩ := TiltAux.tame_pair hm hII.2.1 b v
  have hl0 : 0 ≤ density (completeHost m) x :=
    div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hq0 : 0 ≤ 1 - density (completeHost m) x := by linarith [hII.2.2.1]
  have he : Real.exp (-(4 * C)) = Real.exp (-(2 * C)) * Real.exp (-(2 * C)) := by rw [← Real.exp_add]; ring_nf
  unfold bigLambda
  calc Real.exp (-(4 * C)) * (density (completeHost m) x * (1 - density (completeHost m) x))
      = (Real.exp (-(2 * C)) * density (completeHost m) x) * (Real.exp (-(2 * C)) * (1 - density (completeHost m) x)) := by
        rw [he]; ring
    _ ≤ _ := mul_le_mul p1 q3 (by positivity) (logistic_pos' _).le

/-! ### SWAP (ii) -/

theorem final_ineq (m lam Ξ K₀ E C ρ M₀ : ℝ) (hm : 6 ≤ m) (hl0 : 0 < lam) (hl : lam ≤ 3 / 5) (hE : 0 < E)
    (hE1 : 1 / E ≤ Real.exp C) (hρ : ρ = Ξ / ((m - 1) * (lam * (1 - lam))))
    (hM₀ : (m - 2) * (Real.exp (-(4 * C)) * (lam * (1 - lam))) ≤ M₀) (hΞ0 : 0 ≤ Ξ) (hK0 : 0 ≤ K₀) :
    16 * ρ + 2 * K₀ * (1 / E + 1) / M₀ ≤
      5 * (16 * Ξ + 2 * K₀ * (Real.exp C + 1) * Real.exp (4 * C)) / (lam * m) := by
  have hq : 2 / 5 ≤ 1 - lam := by linarith
  have hΛ : 0 < lam * (1 - lam) := mul_pos hl0 (by linarith)
  have he4 : Real.exp (-(4 * C)) * Real.exp (4 * C) = 1 := by rw [← Real.exp_add]; simp
  have hM₀pos : 0 < (m - 2) * (Real.exp (-(4 * C)) * (lam * (1 - lam))) := by
    have : 0 < m - 2 := by linarith
    positivity
  have hlm : 0 < lam * m := by positivity
  -- `16ρ ≤ 80 Ξ/(λ m)`
  have h1 : 16 * ρ ≤ 5 * (16 * Ξ) / (lam * m) := by
    rw [hρ, mul_div_assoc', div_le_div_iff₀ (by nlinarith) hlm]
    have : lam * m ≤ 5 * ((m - 1) * (lam * (1 - lam))) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 16 * Ξ)]
  -- the second term
  have h2 : 2 * K₀ * (1 / E + 1) / M₀ ≤ 5 * (2 * K₀ * (Real.exp C + 1) * Real.exp (4 * C)) / (lam * m) := by
    have hnum : 2 * K₀ * (1 / E + 1) ≤ 2 * K₀ * (Real.exp C + 1) := by gcongr
    have hden : 2 * K₀ * (Real.exp C + 1) / M₀ ≤
        2 * K₀ * (Real.exp C + 1) / ((m - 2) * (Real.exp (-(4 * C)) * (lam * (1 - lam)))) :=
      div_le_div_of_nonneg_left (by positivity) hM₀pos hM₀
    refine (div_le_div_of_nonneg_right hnum (hM₀pos.le.trans hM₀)).trans (hden.trans ?_)
    rw [div_le_div_iff₀ hM₀pos hlm]
    have hkey : lam * m ≤ 5 * ((m - 2) * (lam * (1 - lam))) := by nlinarith
    have hX : 0 ≤ 2 * K₀ * (Real.exp C + 1) := by positivity
    calc 2 * K₀ * (Real.exp C + 1) * (lam * m)
        ≤ 2 * K₀ * (Real.exp C + 1) * (5 * ((m - 2) * (lam * (1 - lam)))) := mul_le_mul_of_nonneg_left hkey hX
      _ = 5 * (2 * K₀ * (Real.exp C + 1) * Real.exp (4 * C)) *
            ((m - 2) * (Real.exp (-(4 * C)) * (lam * (1 - lam)))) := by
          rw [show (m - 2) * (Real.exp (-(4 * C)) * (lam * (1 - lam))) =
            Real.exp (-(4 * C)) * ((m - 2) * (lam * (1 - lam))) by ring]
          rw [show 5 * (2 * K₀ * (Real.exp C + 1) * Real.exp (4 * C)) * (Real.exp (-(4 * C)) * ((m - 2) * (lam * (1 - lam)))) =
            5 * (2 * K₀ * (Real.exp C + 1)) * ((m - 2) * (lam * (1 - lam))) * (Real.exp (-(4 * C)) * Real.exp (4 * C)) by ring]
          rw [he4]; ring
  calc 16 * ρ + 2 * K₀ * (1 / E + 1) / M₀
      ≤ 5 * (16 * Ξ) / (lam * m) + 5 * (2 * K₀ * (Real.exp C + 1) * Real.exp (4 * C)) / (lam * m) := add_le_add h1 h2
    _ = _ := by ring

/-- **SWAP (ii) at one sequence**, given the size conditions. -/
theorem swap_core (hm6 : 6 ≤ m) {σ B C ce : ℝ} {m₀e : ℕ} (hEP' : EdgeProb σ (B / 2) C ce m₀e) (hme : m₀e ≤ m)
    (hB : 0 < B) {x : Fin m → ℕ} {a b : Fin m} (hab : a ≠ b) (hb : 1 ≤ x b) (hII : IIone σ B C x)
    (hII' : IIone σ B C (swapSeq x a b)) (hΛpos : 0 < bigLambda (completeHost m) x)
    (hε : 2 * |ce| / (bigLambda (completeHost m) x * m) < 1)
    (hz2 : 2 * Real.exp (2 * C) ≤ ((m : ℝ) - 1) * density (completeHost m) x)
    (hbig : 4 / ((m : ℝ) * ((m : ℝ) - 1) - 2) ≤ density (completeHost m) x)
    (hρ1 : xi (Real.exp (-(8 + 8 * C))) * Real.exp (4 + 4 * C) / (((m : ℝ) - 1) * bigLambda (completeHost m) x) ≤
      1 / 16)
    (hK4' : 4 * (1 + 9 * |ce| * Real.exp (4 * C)) * Real.exp (4 * C) ≤
      ((m : ℝ) - 2) * bigLambda (completeHost m) x) :
    |(count (completeHost m) (swapSeq x a b) : ℝ) / count (completeHost m) x -
        Real.exp (betaStar x b - betaStar x a)| ≤
      5 * (16 * (xi (Real.exp (-(8 + 8 * C))) * Real.exp (4 + 4 * C)) +
          2 * (1 + 9 * |ce| * Real.exp (4 * C)) * (Real.exp C + 1) * Real.exp (4 * C)) /
        (density (completeHost m) x * m) * Real.exp (betaStar x b - betaStar x a) := by
  set Ξ := xi (Real.exp (-(8 + 8 * C))) * Real.exp (4 + 4 * C) with hΞ
  set K₀ := 1 + 9 * |ce| * Real.exp (4 * C) with hK₀
  have hΞ0 : 0 ≤ Ξ := by rw [hΞ]; unfold xi; positivity
  have hK00 : 0 ≤ K₀ := by positivity
  have hmR : (6 : ℝ) ≤ m := by exact_mod_cast hm6
  set lamd := density (completeHost m) x with hlamd
  set Λ := bigLambda (completeHost m) x with hΛdef
  have hΛeq : Λ = lamd * (1 - lamd) := rfl
  have hl35 : lamd ≤ 3 / 5 := hII.2.2.1
  have hl0' : 0 ≤ lamd := div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hl0 : 0 < lamd := by
    rcases hl0'.lt_or_eq with h | h
    · exact h
    · rw [hΛeq, ← h] at hΛpos; simp at hΛpos
  -- `x′`
  set x' := swapSeq x a b with hx'
  have hden' : density (completeHost m) x' = lamd := density_swap x hab hb
  have hΛ' : bigLambda (completeHost m) x' = Λ := by unfold bigLambda; rw [hden', hΛeq]
  have hzx : ∀ j, 2 ≤ x j := z_ge_two (by omega) hII hz2
  have hzx' : ∀ j, 2 ≤ x' j := z_ge_two (by omega) hII' (by rw [hden']; exact hz2)
  -- the two expectations
  obtain ⟨hN, hTx⟩ := expect_II hm6 hEP' hme hII hB.le hzx hbig hε hΛpos hab
  obtain ⟨hN', hTx'⟩ := expect_II hm6 hEP' hme hII' hB.le hzx' (by rw [hden']; exact hbig)
    (by rw [hΛ']; exact hε) (by rw [hΛ']; exact hΛpos) (Ne.symm hab)
  -- SWAP (i)
  have hsw := swap_identity_aux x a b hab hb
  rw [T_symm x' a b] at hsw
  set T := ((∑ A ∈ factors (completeHost m) x, ((x b : ℤ) - codeg A a b - if A a b = true then 1 else 0) : ℤ) : ℝ)
    with hTdef
  have hTT : ((∑ A ∈ factors (completeHost m) x', ((x' a : ℤ) - codeg A b a - if A b a = true then 1 else 0) : ℤ) : ℝ) = T := by
    rw [hTdef, hsw]
  rw [hTT] at hTx'
  -- MV (b)
  have hβ := mv_shift hm6 hII hab hb hΛpos (by rw [← hΞ]; linarith)
  rw [← hΞ] at hβ
  set ρ := Ξ / (((m : ℝ) - 1) * Λ) with hρdef
  set β := betaStar x
  set η : Fin m → ℝ := fun j => betaStar x' j - β j with hη
  have hβ' : betaStar x' = β + η := by funext j; simp [hη]
  have hηb : ∀ j, |η j| ≤ ρ := hβ
  -- the main terms
  set U := (univ.erase a).erase b with hU
  set M₀ := ∑ v ∈ U, logistic (β a + β v) * (1 - logistic (β b + β v)) with hM₀
  have hMx := M_identity β a b U
  have hU' : (univ.erase b).erase a = U := by rw [hU, erase_right_comm]
  rw [hU', hβ'] at hTx'
  obtain ⟨hMlo, hMhi⟩ := M_shift β η ρ hηb a b U
  have hcardU : (U.card : ℝ) = (m : ℝ) - 2 := by
    rw [hU, card_erase_of_mem (mem_erase.2 ⟨Ne.symm hab, mem_univ b⟩), card_erase_of_mem (mem_univ a), card_univ,
      Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hMlow := M_lower (by omega) hII a b U
  rw [hcardU] at hMlow
  have hK4 : 4 * K₀ ≤ M₀ := by
    have he : Real.exp (-(4 * C)) * Real.exp (4 * C) = 1 := by rw [← Real.exp_add]; simp
    have h1 : 4 * K₀ = Real.exp (-(4 * C)) * (4 * K₀ * Real.exp (4 * C)) := by
      rw [show Real.exp (-(4 * C)) * (4 * K₀ * Real.exp (4 * C)) = 4 * K₀ * (Real.exp (-(4 * C)) * Real.exp (4 * C)) by
        ring, he, mul_one]
    have h2 : Real.exp (-(4 * C)) * (4 * K₀ * Real.exp (4 * C)) ≤ Real.exp (-(4 * C)) * (((m : ℝ) - 2) * Λ) :=
      mul_le_mul_of_nonneg_left hK4' (Real.exp_pos _).le
    rw [h1]
    calc Real.exp (-(4 * C)) * (4 * K₀ * Real.exp (4 * C)) ≤ Real.exp (-(4 * C)) * (((m : ℝ) - 2) * Λ) := h2
      _ = ((m : ℝ) - 2) * (Real.exp (-(4 * C)) * Λ) := by ring
      _ ≤ M₀ := hMlow
  have hM₀pos : 0 < M₀ := by
    have : 0 < K₀ := by positivity
    linarith
  set E := Real.exp (β b - β a)
  have hE : 0 < E := Real.exp_pos _
  have hm1Λ : 0 < ((m : ℝ) - 1) * Λ := mul_pos (by linarith) hΛpos
  have hratio := ratio_bound (count (completeHost m) x) (count (completeHost m) x') T M₀
    (∑ v ∈ U, logistic ((β + η) a + (β + η) v) * (1 - logistic ((β + η) b + (β + η) v)))
    (T / count (completeHost m) x - E * M₀)
    (T / count (completeHost m) x' - ∑ v ∈ U, logistic ((β + η) a + (β + η) v) * (1 - logistic ((β + η) b + (β + η) v)))
    E ρ K₀ hN hN' (by ring) (by ring) (by rw [hMx] at hTx; exact hTx) hTx' hM₀pos hMlo hMhi
    (div_nonneg hΞ0 hm1Λ.le) hρ1 hK4 hE
  have hE1 : 1 / E ≤ Real.exp C := by
    rw [one_div, ← Real.exp_neg, Real.exp_le_exp, neg_sub]
    exact (le_abs_self _).trans (hII.2.1.2 a b)
  have hfin := final_ineq m lamd Ξ K₀ E C ρ M₀ hmR hl0 hl35 hE hE1 (by rw [hρdef, hΛeq]) (by rw [← hΛeq]; exact hMlow)
    hΞ0 hK00
  calc _ ≤ E * (16 * ρ + 2 * K₀ * (1 / E + 1) / M₀) := hratio
    _ ≤ E * (5 * (16 * Ξ + 2 * K₀ * (Real.exp C + 1) * Real.exp (4 * C)) / (lamd * m)) :=
        mul_le_mul_of_nonneg_left hfin hE.le
    _ = _ := by ring

theorem size_conds (m : ℝ) (hm : 6 ≤ m) (Λ lamd L c Ξ K₀ C : ℝ) (hΛ : 0 < Λ) (hlam : Λ ≤ lamd)
    (hL : L ≤ (m - 2) * Λ) (h1 : 16 * Ξ ≤ L) (h2 : 2 * |c| + 1 ≤ L) (h4 : 2 * Real.exp (2 * C) ≤ L) (h5 : 1 ≤ L)
    (hΞ0 : 0 ≤ Ξ) :
    2 * |c| / (Λ * m) < 1 ∧ 2 * Real.exp (2 * C) ≤ (m - 1) * lamd ∧ 4 / (m * (m - 1) - 2) ≤ lamd ∧
      Ξ / ((m - 1) * Λ) ≤ 1 / 16 := by
  have hm2 : (m - 2) * Λ ≤ (m - 1) * Λ := by nlinarith
  have hm2' : (m - 2) * Λ ≤ Λ * m := by nlinarith
  refine ⟨by rw [div_lt_one (by positivity)]; linarith, by nlinarith, ?_, ?_⟩
  · have hD : 0 < m * (m - 1) - 2 := by nlinarith
    rw [div_le_iff₀ hD]
    have h6 : 1 ≤ (m - 2) * lamd := by nlinarith
    nlinarith
  · rw [div_le_iff₀ (by nlinarith)]; linarith

/-- **SWAP (ii) (II.5)**, from SWAP (i), [IM] Theorem 1.4 (`edge_probability`), MV and uniqueness. -/
theorem swap_main (σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ c₁ : ℝ, ∀ m ≥ m₀, ∀ x : Fin m → ℕ, ∀ a b : Fin m, a ≠ b → 1 ≤ x b →
      IIone σ B C x → IIone σ B C (swapSeq x a b) →
        |(count (completeHost m) (swapSeq x a b) : ℝ) / count (completeHost m) x -
            Real.exp (betaStar x b - betaStar x a)| ≤
          c₁ / (density (completeHost m) x * m) * Real.exp (betaStar x b - betaStar x a) := by
  obtain ⟨m₀e, ce, hEP⟩ := edge_probability 1 2 σ (B / 2) C hσ0 hσ1 (by positivity) hC
  have hEP' : EdgeProb σ (B / 2) C ce m₀e := hEP
  set Ξ := xi (Real.exp (-(8 + 8 * C))) * Real.exp (4 + 4 * C) with hΞ
  set K₀ := 1 + 9 * |ce| * Real.exp (4 * C) with hK₀
  set L := max (max (16 * Ξ) (2 * |ce| + 1)) (max (4 * K₀ * Real.exp (4 * C)) (max (2 * Real.exp (2 * C)) 1))
    with hL
  have hΞ0 : 0 ≤ Ξ := by rw [hΞ]; unfold xi; positivity
  refine ⟨max (max m₀e 6) (⌈(2 * L / B) ^ (1 / σ)⌉₊ + 1),
    5 * (16 * Ξ + 2 * K₀ * (Real.exp C + 1) * Real.exp (4 * C)), ?_⟩
  intro m hm x a b hab hb hII hII'
  have hm6 : 6 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hme : m₀e ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hmR : (6 : ℝ) ≤ m := by exact_mod_cast hm6
  have hmσ : 2 * L / B < (m : ℝ) ^ σ := by
    have h1 := le_trans (le_max_right _ _) hm
    have hA0 : 0 ≤ 2 * L / B := div_nonneg (by positivity) hB.le
    have h2 : (2 * L / B) ^ (1 / σ) < (m : ℝ) := by
      have := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
      exact (Nat.le_ceil _).trans_lt (by exact_mod_cast this)
    have h3 := Real.rpow_lt_rpow (Real.rpow_nonneg hA0 _) h2 hσ0
    rwa [← Real.rpow_mul hA0, one_div_mul_cancel hσ0.ne', Real.rpow_one] at h3
  set lamd := density (completeHost m) x with hlamd
  set Λ := bigLambda (completeHost m) x with hΛdef
  have hΛeq : Λ = lamd * (1 - lamd) := rfl
  have hl35 : lamd ≤ 3 / 5 := hII.2.2.1
  have hl0' : 0 ≤ lamd := div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hBm : 0 < B * (m : ℝ) ^ (σ - 1) := mul_pos hB (Real.rpow_pos_of_pos (by linarith) _)
  have hΛpos : 0 < Λ := lt_of_lt_of_le hBm hII.2.2.2
  have hLle : L ≤ ((m : ℝ) - 2) * Λ := by
    have hpow : (m : ℝ) ^ (σ - 1) = (m : ℝ) ^ σ / m := Real.rpow_sub_one (by positivity) σ
    have h1 : ((m : ℝ) - 2) * (B * (m : ℝ) ^ (σ - 1)) ≤ ((m : ℝ) - 2) * Λ :=
      mul_le_mul_of_nonneg_left hII.2.2.2 (by linarith)
    have h2 : B / 2 * (m : ℝ) ^ σ ≤ ((m : ℝ) - 2) * (B * (m : ℝ) ^ (σ - 1)) := by
      rw [hpow, show ((m : ℝ) - 2) * (B * ((m : ℝ) ^ σ / m)) = B * (m : ℝ) ^ σ * (((m : ℝ) - 2) / m) by
        field_simp]
      have : 1 / 2 ≤ ((m : ℝ) - 2) / m := by rw [le_div_iff₀ (by positivity)]; linarith
      have h6 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ B * (m : ℝ) ^ σ)
      linarith
    have h3 : L < B / 2 * (m : ℝ) ^ σ := by
      have h4 := (div_lt_iff₀ hB).1 hmσ
      have h5 : B / 2 * (m : ℝ) ^ σ = (m : ℝ) ^ σ * B / 2 := by ring
      rw [h5]; linarith
    linarith
  have hlamΛ : Λ ≤ lamd := by rw [hΛeq]; nlinarith
  obtain ⟨hε, hz2, hbig, hρ1⟩ := size_conds (m : ℝ) hmR Λ lamd L ce Ξ K₀ C hΛpos hlamΛ hLle
    (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hΞ0
  exact swap_core hm6 hEP' hme hB hab hb hII hII' hΛpos hε hz2 hbig hρ1
    ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hLle)

end SwapAux

end RegularSampling.IM
