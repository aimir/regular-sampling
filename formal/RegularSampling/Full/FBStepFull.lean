/-
  M5, switching samplers: **FB's switching step on the machine** — from the state of a pairing in stratum `some J`, the
  step program implements FB's switching body (`SwitchSystem.body`).
-/
import RegularSampling.Full.FBStepSlot

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

theorem phA_mc : phA.mc ≤ 5 := by decide
theorem phOK_mc : phOK.mc ≤ 5 := by decide
theorem phCnt_mc : phCnt.mc ≤ 5 := by decide
theorem phFail_mc : phFail.mc ≤ 5 := by decide
theorem phU_mc : phU.mc ≤ 5 := by decide

variable {n : ℕ} (D : DegSeq n)

/-- After the stratum: the current doubles. -/
def stJ (π : D.Pairing) (J : ℕ) : Fin NU → ℕ :=
  uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) n 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (D.M ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0)

/-- After the count. -/
def stC (π : D.Pairing) (J C : ℕ) : Fin NU → ℕ :=
  uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) n 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (D.M ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0)

/-- Before the uniform index. -/
def stU0 (π : D.Pairing) (J C : ℕ) : Fin NU → ℕ :=
  uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) n 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (D.M ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 C 0 0 0 0 0 0 0)

section Runs

variable (π : D.Pairing)

theorem doubles_of_stratum {J : ℕ} (hst : D.fbSystem.stratum π = some J) : D.doubles π = J := by
  have h : D.fbSystem.stratum π = if D.loops π = 0 ∧ ∀ u w, D.mult π u w ≤ 2 then some (D.doubles π) else none := rfl
  rw [h] at hst
  split_ifs at hst
  exact Option.some.inj hst

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_phA_D {J : ℕ} (hst : D.fbSystem.stratum π = some J) :
    LS.Run phA (stE D π) (stJ D π J) (50000 * (D.M + n + 1) ^ 4) (Nat.size (VU D.M n)) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  have h := run_phA (m := D.M) (ow := OWD D) (nv := n) (m2 := D.M2) (dl := D.maxDeg) (sq := D.sumSq) (D.pext π)
    (pext_lt' D π) (OWD_le D) hm2 hdl hsq
  have e : DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = J := by
    unfold OWD; rw [DBLo_eq, ← DegSeq.doubles_eq, doubles_of_stratum D π hst]
  rw [e] at h
  exact h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_phOK_D : LS.Run phOK (stJ D π 0) (stOut D (some π)) 3000 (Nat.size (VU D.M n)) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  exact run_phOK (m := D.M) (ow := OWD D) (nv := n) (m2 := D.M2) (dl := D.maxDeg) (sq := D.sumSq) (J := 0) (D.pext π)
    (pext_lt' D π) (OWD_le D) hm2 hdl hsq (Nat.zero_le _)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_phCnt_D {J : ℕ} (hJ : J ≤ VU D.M n) :
    LS.Run phCnt (stJ D π J) (stC D π J (D.dslots π).card)
      (12 + D.M ^ 4 * ((60 + (144 * D.M + 216 + (200 + (12 + D.M * (36 * D.M + 200) + 100)) + 36) + 6000) + 80) + 4000)
      (Nat.size (VU D.M n)) := by
  classical
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  have h := run_phCnt (m := D.M) (ow := OWD D) (nv := n) (m2 := D.M2) (dl := D.maxDeg) (sq := D.sumSq) (J := J) (D.pext π)
    (pext_lt' D π) (OWD_le D) hm2 hdl hsq hJ
  have e : slotCnt D.M (D.pext π) (OWD D) n = (D.dslots π).card := by
    unfold slotCnt OWD; rw [card_dslots_eq_count]
  rw [e] at h
  exact h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_phFail_D {J C : ℕ} (hJ : J ≤ VU D.M n) (hC : C ≤ VU D.M n) :
    LS.Run phFail (stC D π J C) (stOut D none) 4000 (Nat.size (VU D.M n)) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  exact run_phFail (m := D.M) (ow := OWD D) (nv := n) (m2 := D.M2) (dl := D.maxDeg) (sq := D.sumSq) (J := J) (C := C)
    (D.pext π) (pext_lt' D π) (OWD_le D) hm2 hdl hsq hJ hC

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_phU_D {J C : ℕ} (hJ : J ≤ VU D.M n) (hC : C ≤ VU D.M n) :
    LS.Run phU (stC D π J C) (stU0 D π J C) 1000 (Nat.size (VU D.M n)) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  exact run_phU (m := D.M) (ow := OWD D) (nv := n) (m2 := D.M2) (dl := D.maxDeg) (sq := D.sumSq) (J := J) (C := C)
    (D.pext π) (pext_lt' D π) (OWD_le D) hm2 hdl hsq hJ hC

theorem bernIn_stU0 (J C : ℕ) : bernIn 0 C = stU0 D π J C ∘ kmap := by
  rw [comp_kmap]; unfold stU0 bernIn; usimp

theorem merge_stU0 (J C r : ℕ) : merge kmap (stU0 D π J C) (unifOut C r) = stUnif D π J C r := by
  unfold unifOut stU0 stUnif; rw [merge_kmap]; usimp

end Runs

section Impl

variable (π : D.Pairing)

/-- The uniform index's cost, uniformly. -/
def Kunif (k b₀ M n : ℕ) : ℕ := 24 * KR k (max b₀ (Nat.size (VU M n))) * (4 + 1)

theorem msz_st_facts : D.M + n + 8 ≤ VU D.M n ∧ D.M ^ 4 ≤ VU D.M n ∧ OWD D ≤ VU D.M n ∧
    arr (D.M + 1) (D.pext π) D.M ≤ VU D.M n := by
  have hm : D.M + n + 8 ≤ VU D.M n := le_VU le_rfl
  have hm4 : D.M ^ 4 ≤ VU D.M n := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU D.M n (by norm_num))
  have how' := (VT_le_VU D.M n).trans' (OWD_le D)
  have hg1 : ∀ s < D.M, D.pext π s < D.M + 1 := fun s hs => by have := pext_lt' D π s hs; omega
  exact ⟨hm, hm4, how', arr_le_VU (nv := n) hg1⟩

theorem msz_stU0 {J C : ℕ} (hJ : J ≤ VU D.M n) (hC : C ≤ VU D.M n) : msz (stU0 D π J C) ≤ Nat.size (VU D.M n) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  obtain ⟨hm, hm4, how', hPV⟩ := msz_st_facts D π
  unfold stU0; utac

theorem msz_stC {J C : ℕ} (hJ : J ≤ VU D.M n) (hC : C ≤ VU D.M n) : msz (stC D π J C) ≤ Nat.size (VU D.M n) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  obtain ⟨hm, hm4, how', hPV⟩ := msz_st_facts D π
  unfold stC; utac

theorem msz_stJ {J : ℕ} (hJ : J ≤ VU D.M n) : msz (stJ D π J) ≤ Nat.size (VU D.M n) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  obtain ⟨hm, hm4, how', hPV⟩ := msz_st_facts D π
  unfold stJ; utac

theorem msz_stE : msz (stE D π) ≤ Nat.size (VU D.M n) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  obtain ⟨hm, hm4, how', hPV⟩ := msz_st_facts D π
  unfold stE; utac

theorem card_dslots_le : (D.dslots π).card ≤ D.M ^ 4 := by
  classical
  calc (D.dslots π).card ≤ (Finset.univ : Finset D.DSlot).card := Finset.card_le_univ _
    _ = D.M ^ 4 := by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring

open Classical in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The uniform slot and the rest of the step. -/
theorem impl_unif (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) (hπ : π ∈ D.pairings) {J : ℕ}
    (hst : D.fbSystem.stratum π = some J) (hJc : J ≤ D.capJ) (hJ0 : J ≠ 0) (hJV : J ≤ VU D.M n)
    (hs : (D.dslots π).Nonempty) :
    Impl ((RS.seq (unifRS.rename kmap) (.seq (.det phFwd) (.ite (ev (X 21))
        (.seq (.det phRep) (.seq (bernRS.rename kmap) (.det phDec))) (.det phInv)))).den k b₀
        (stU0 D π J (D.dslots π).card))
      (Rand.bind (Rand.uniform (D.dslots π)) fun z =>
        match D.fbSystem.move π z with
        | none => Rand.pure (Sum.inr none)
        | some x' => Rand.bind (Rand.bernoulli ((D.fbSystem.blo (D.fbSystem.stratum π) (D.fbSystem.stratum x') : ℚ) /
            D.fbSystem.bcount (D.fbSystem.stratum π) x')) fun c => Rand.pure (if c then Sum.inl x' else Sum.inr none))
      (Sum.elim (stE D) (stOut D)) (Kunif k b₀ D.M n + Kslot k b₀ D.M n e) e := by
  obtain ⟨hm, hm4, how', hPV⟩ := msz_st_facts D π
  have hCV : (D.dslots π).card ≤ VU D.M n := (card_dslots_le D π).trans hm4
  have hpr : ∀ z ∈ D.dslots π, slotPr D.M (D.pext π) (OWD D) n (encZ D z) = true := fun z hz => by
    unfold OWD; rw [slotPr_encZ]; simpa using hz
  have hcard : (D.dslots π).card = Nat.count (fun t => slotPr D.M (D.pext π) (OWD D) n t = true) (D.M ^ 4) := by
    unfold OWD; exact card_dslots_eq_count D π
  have hmap : ∀ z ∈ D.dslots π, sIdx D π z < (D.dslots π).card := fun z hz => by
    rw [hcard]; exact Nat.count_strict_mono (hpr z hz) (encZ_lt D z)
  have hinj : Set.InjOn (sIdx D π) (D.dslots π) := fun z hz z' hz' h =>
    encZ_inj D (Nat.count_injective (hpr z hz) (hpr z' hz') h)
  have hu := unifRS_uniform k (max b₀ (mszOut kmap (stU0 D π J (D.dslots π).card))) (D.dslots π) hs (sIdx D π)
    hmap hinj he
  rw [bernIn_stU0 D π J] at hu
  have hr := Impl.rename kmap_inj k b₀ unifRS (stU0 D π J (D.dslots π).card) hu
  have hb := Impl.bind hr (k₁ := (RS.seq (.det phFwd) (.ite (ev (X 21))
      (.seq (.det phRep) (.seq (bernRS.rename kmap) (.det phDec))) (.det phInv))).den k b₀)
    (k₂ := fun z => match D.fbSystem.move π z with
        | none => Rand.pure (Sum.inr none)
        | some x' => Rand.bind (Rand.bernoulli ((D.fbSystem.blo (D.fbSystem.stratum π) (D.fbSystem.stratum x') : ℚ) /
            D.fbSystem.bcount (D.fbSystem.stratum π) x')) fun c => Rand.pure (if c then Sum.inl x' else Sum.inr none))
    (fun z hz => by
      have hzs : z ∈ D.dslots π := by
        rw [uniform_dist _ hs] at hz; by_contra h; exact hz (by simp [h])
      rw [merge_stU0]
      exact impl_slot D k b₀ he hπ hst hJc hJ0 hJV hCV hzs)
  have h1 : mszOut kmap (stU0 D π J (D.dslots π).card) ≤ Nat.size (VU D.M n) :=
    (mszOut_le_msz _).trans (msz_stU0 D π hJV hCV)
  generalize mszOut kmap (stU0 D π J (D.dslots π).card) = X at hb h1
  refine hb.mono (add_le_add ?_ le_rfl)
  have h3 : 24 * KR k (max b₀ X) * (4 + 1) ≤ Kunif k b₀ D.M n :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (KR_mono k (max_le_max (le_refl b₀) h1)))
  calc (24 : ℝ≥0∞) * (KR k (max b₀ X) : ℝ≥0∞) * (4 + 1) = ((24 * KR k (max b₀ X) * (4 + 1) : ℕ) : ℝ≥0∞) := by
        push_cast; ring
    _ ≤ _ := Nat.cast_le.2 h3

end Impl

section Step

/-- The step after the slot is sampled. -/
def stepTail : RS NU :=
  .seq (.det phFwd) (.ite (ev (X 21)) (.seq (.det phRep) (.seq (bernRS.rename kmap) (.det phDec))) (.det phInv))

/-- The step from the uniform index. -/
def stepU : RS NU := .seq (.det phU) (.seq (unifRS.rename kmap) stepTail)

/-- The step from the count. -/
def stepCnt : RS NU := .seq (.det phCnt) (.ite (eeq (ev (X 2)) (ec 0)) (.det phFail) stepU)

theorem stepRS_eq : stepRS = .seq (.det phA) (.ite (eeq (ev (X 0)) (ec 0)) (.det phOK) stepCnt) := rfl


variable (π : D.Pairing)

/-- **The step's cost.** -/
def Kstep (k b₀ M n e : ℕ) : ℕ :=
  detK k b₀ (50000 * (M + n + 1) ^ 4) (Nat.size (VU M n)) 5 phA.nnm +
  detK k b₀ 3000 (Nat.size (VU M n)) 5 phOK.nnm +
  detK k b₀ (12 + M ^ 4 * ((60 + (144 * M + 216 + (200 + (12 + M * (36 * M + 200) + 100)) + 36) + 6000) + 80) + 4000)
    (Nat.size (VU M n)) 5 phCnt.nnm +
  detK k b₀ 4000 (Nat.size (VU M n)) 5 phFail.nnm +
  detK k b₀ 1000 (Nat.size (VU M n)) 5 phU.nnm +
  Kcond k b₀ (eeq (ev (X 0)) (ec 0) : RM.LE NU) (Nat.size (VU M n)) +
  Kcond k b₀ (eeq (ev (X 2)) (ec 0) : RM.LE NU) (Nat.size (VU M n)) +
  Kunif k b₀ M n + Kslot k b₀ M n e

theorem doubles_le : D.doubles π ≤ n * n := by
  rw [DegSeq.doubles_eq]; exact Nat.count_le _

open Classical in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- FB's step after the doubles are known. -/
theorem impl_stepJ (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) (hπ : π ∈ D.pairings) {J : ℕ}
    (hst : D.fbSystem.stratum π = some J) (hJc : J ≤ D.capJ) :
    Impl ((RS.ite (eeq (ev (X 0)) (ec 0)) (.det phOK) stepCnt).den k b₀ (stJ D π J)) (D.fbSystem.body π)
      (Sum.elim (stE D) (stOut D))
      ((Kstep k b₀ D.M n e - detK k b₀ (50000 * (D.M + n + 1) ^ 4) (Nat.size (VU D.M n)) 5 phA.nnm : ℕ) : ℝ≥0∞) e := by
  obtain ⟨hm, hm4, how', hPV⟩ := msz_st_facts D π
  have hJV : J ≤ VU D.M n := by
    rw [← doubles_of_stratum D π hst]
    exact (doubles_le D π).trans ((sq_le_VT D.M n).trans (VT_le_VU D.M n))
  have hCV : (D.dslots π).card ≤ VU D.M n := (card_dslots_le D π).trans hm4
  have hW := msz_stJ D π hJV
  have hc1 : ∀ σ : Fin NU → ℕ, msz σ ≤ Nat.size (VU D.M n) →
      ((condC k b₀ (eeq (ev (X 0)) (ec 0) : RM.LE NU) σ + 2 * opc k (bitsE b₀ (eeq (ev (X 0)) (ec 0) : RM.LE NU) σ) : ℕ) :
        ℝ≥0∞) ≤ (Kcond k b₀ (eeq (ev (X 0)) (ec 0) : RM.LE NU) (Nat.size (VU D.M n)) : ℕ) := fun σ h => by
    exact_mod_cast cond_cost_le k b₀ _ (by decide) h
  have hc2 : ∀ σ : Fin NU → ℕ, msz σ ≤ Nat.size (VU D.M n) →
      ((condC k b₀ (eeq (ev (X 2)) (ec 0) : RM.LE NU) σ + 2 * opc k (bitsE b₀ (eeq (ev (X 2)) (ec 0) : RM.LE NU) σ) : ℕ) :
        ℝ≥0∞) ≤ (Kcond k b₀ (eeq (ev (X 2)) (ec 0) : RM.LE NU) (Nat.size (VU D.M n)) : ℕ) := fun σ h => by
    exact_mod_cast cond_cost_le k b₀ _ (by decide) h
  have hbody : D.fbSystem.body π = if D.fbSystem.final (D.fbSystem.stratum π) then Rand.pure (Sum.inr (some π))
      else if (D.dslots π).Nonempty then
        Rand.bind (Rand.work D.fbSystem.stepWork D.fbSystem.stepSize) fun _ =>
        Rand.bind (Rand.uniform (D.dslots π)) fun z =>
          match D.fbSystem.move π z with
          | none => Rand.pure (Sum.inr none)
          | some x' => Rand.bind (Rand.bernoulli ((D.fbSystem.blo (D.fbSystem.stratum π) (D.fbSystem.stratum x') : ℚ) /
              D.fbSystem.bcount (D.fbSystem.stratum π) x')) fun c => Rand.pure (if c then Sum.inl x' else Sum.inr none)
      else Rand.pure (Sum.inr none) := by
    unfold SwitchSystem.body
    congr!
    funext m x f g; cases x <;> rfl
  have hite : Impl ((RS.ite (eeq (ev (X 0)) (ec 0)) (.det phOK) stepCnt).den k b₀ (stJ D π J))
      (if D.fbSystem.final (D.fbSystem.stratum π) then Rand.pure (Sum.inr (some π))
        else if (D.dslots π).Nonempty then
          Rand.bind (Rand.work D.fbSystem.stepWork D.fbSystem.stepSize) fun _ =>
          Rand.bind (Rand.uniform (D.dslots π)) fun z =>
            match D.fbSystem.move π z with
            | none => Rand.pure (Sum.inr none)
            | some x' => Rand.bind (Rand.bernoulli ((D.fbSystem.blo (D.fbSystem.stratum π) (D.fbSystem.stratum x') : ℚ) /
                D.fbSystem.bcount (D.fbSystem.stratum π) x')) fun c => Rand.pure (if c then Sum.inl x' else Sum.inr none)
        else Rand.pure (Sum.inr none))
      (Sum.elim (stE D) (stOut D))
      ((Kstep k b₀ D.M n e - detK k b₀ (50000 * (D.M + n + 1) ^ 4) (Nat.size (VU D.M n)) 5 phA.nnm : ℕ) : ℝ≥0∞) e := by
    by_cases hJ0 : J = 0
    · subst hJ0
      have hfin : D.fbSystem.final (D.fbSystem.stratum π) = true := by rw [hst]; simp [DegSeq.fbSystem]
      rw [if_pos hfin]
      have hd := Impl.det_run (e := e) (run_phOK_D D π) 5 phOK_mc hW k b₀ (x := Sum.inr (some π))
        (F := Sum.elim (stE D) (stOut D)) rfl
      refine (Impl.ite_pos (c := eeq (ev (X 0)) (ec 0)) (q := stepCnt) (σ := stJ D π 0) (by unfold stJ; usimp; decide) hd
        (hc1 _ hW)).mono ?_
      have : detK k b₀ 3000 (Nat.size (VU D.M n)) 5 phOK.nnm + Kcond k b₀ (eeq (ev (X 0)) (ec 0) : RM.LE NU)
          (Nat.size (VU D.M n)) ≤ Kstep k b₀ D.M n e - detK k b₀ (50000 * (D.M + n + 1) ^ 4) (Nat.size (VU D.M n)) 5 phA.nnm := by
        unfold Kstep; omega
      exact_mod_cast this
    · have hfin : D.fbSystem.final (D.fbSystem.stratum π) = false := by rw [hst]; simp [DegSeq.fbSystem, hJ0]
      rw [if_neg (by simp [hfin])]
      have hC := run_phCnt_D D π hJV
      have hWC := msz_stC D π hJV hCV
      by_cases hs : (D.dslots π).Nonempty
      · rw [if_pos hs]
        have hcard0 : (D.dslots π).card ≠ 0 := Finset.card_ne_zero.2 hs
        have hU := run_phU_D D π hJV hCV
        have hu := impl_unif D π k b₀ he hπ hst hJc hJ0 hJV hs
        have hw := Impl.work_right hu D.fbSystem.stepWork D.fbSystem.stepSize
        have hptU := Impl.pt_bind (k := (RS.seq (unifRS.rename kmap) stepTail).den k b₀)
          (RS.det_point k b₀ phU _) (RS.cost_det_run hU 5 phU_mc hWC k b₀) (by rw [hU.exec]; exact hw)
        have hite2 := Impl.ite_neg (c := eeq (ev (X 2)) (ec 0)) (p := .det phFail) (q := stepU)
          (σ := stC D π J (D.dslots π).card) (by unfold stC; usimp; simp [hcard0]) (show Impl (stepU.den k b₀ _) _ _ _ _ from hptU)
          (hc2 _ hWC)
        have hptC := Impl.pt_bind (k := (RS.ite (eeq (ev (X 2)) (ec 0)) (.det phFail) stepU).den k b₀)
          (RS.det_point k b₀ phCnt _) (RS.cost_det_run hC 5 phCnt_mc hW k b₀) (by rw [hC.exec]; exact hite2)
        refine (Impl.ite_neg (c := eeq (ev (X 0)) (ec 0)) (p := .det phOK) (q := stepCnt) (σ := stJ D π J)
          (by unfold stJ; usimp; simp [hJ0]) (show Impl (stepCnt.den k b₀ _) _ _ _ _ from hptC) (hc1 _ hW)).mono ?_
        have : Kunif k b₀ D.M n + Kslot k b₀ D.M n e + detK k b₀ 1000 (Nat.size (VU D.M n)) 5 phU.nnm +
            Kcond k b₀ (eeq (ev (X 2)) (ec 0) : RM.LE NU) (Nat.size (VU D.M n)) +
            detK k b₀ (12 + D.M ^ 4 * ((60 + (144 * D.M + 216 + (200 + (12 + D.M * (36 * D.M + 200) + 100)) + 36) + 6000) +
              80) + 4000) (Nat.size (VU D.M n)) 5 phCnt.nnm +
            Kcond k b₀ (eeq (ev (X 0)) (ec 0) : RM.LE NU) (Nat.size (VU D.M n)) ≤
            Kstep k b₀ D.M n e - detK k b₀ (50000 * (D.M + n + 1) ^ 4) (Nat.size (VU D.M n)) 5 phA.nnm := by
          unfold Kstep; omega
        calc _ = ((Kunif k b₀ D.M n + Kslot k b₀ D.M n e + detK k b₀ 1000 (Nat.size (VU D.M n)) 5 phU.nnm +
            Kcond k b₀ (eeq (ev (X 2)) (ec 0) : RM.LE NU) (Nat.size (VU D.M n)) +
            detK k b₀ (12 + D.M ^ 4 * ((60 + (144 * D.M + 216 + (200 + (12 + D.M * (36 * D.M + 200) + 100)) + 36) + 6000) +
              80) + 4000) (Nat.size (VU D.M n)) 5 phCnt.nnm +
            Kcond k b₀ (eeq (ev (X 0)) (ec 0) : RM.LE NU) (Nat.size (VU D.M n)) : ℕ) : ℝ≥0∞) := by push_cast; ring
          _ ≤ _ := Nat.cast_le.2 this
      · rw [if_neg hs]
        have hcard0 : (D.dslots π).card = 0 := Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hs)
        have hF := run_phFail_D D π (C := (D.dslots π).card) hJV hCV
        have hd := Impl.det_run (e := e) hF 5 phFail_mc hWC k b₀ (x := Sum.inr none) (F := Sum.elim (stE D) (stOut D)) rfl
        have hite2 := Impl.ite_pos (c := eeq (ev (X 2)) (ec 0)) (q := stepU) (σ := stC D π J (D.dslots π).card)
          (by unfold stC; usimp; simp [hcard0]) hd (hc2 _ hWC)
        have hptC := Impl.pt_bind (k := (RS.ite (eeq (ev (X 2)) (ec 0)) (.det phFail) stepU).den k b₀)
          (RS.det_point k b₀ phCnt _) (RS.cost_det_run hC 5 phCnt_mc hW k b₀) (by rw [hC.exec]; exact hite2)
        refine (Impl.ite_neg (c := eeq (ev (X 0)) (ec 0)) (p := .det phOK) (q := stepCnt) (σ := stJ D π J)
          (by unfold stJ; usimp; simp [hJ0]) (show Impl (stepCnt.den k b₀ _) _ _ _ _ from hptC) (hc1 _ hW)).mono ?_
        have : detK k b₀ 4000 (Nat.size (VU D.M n)) 5 phFail.nnm +
            Kcond k b₀ (eeq (ev (X 2)) (ec 0) : RM.LE NU) (Nat.size (VU D.M n)) +
            detK k b₀ (12 + D.M ^ 4 * ((60 + (144 * D.M + 216 + (200 + (12 + D.M * (36 * D.M + 200) + 100)) + 36) + 6000) +
              80) + 4000) (Nat.size (VU D.M n)) 5 phCnt.nnm +
            Kcond k b₀ (eeq (ev (X 0)) (ec 0) : RM.LE NU) (Nat.size (VU D.M n)) ≤
            Kstep k b₀ D.M n e - detK k b₀ (50000 * (D.M + n + 1) ^ 4) (Nat.size (VU D.M n)) 5 phA.nnm := by
          unfold Kstep; omega
        calc _ = ((detK k b₀ 4000 (Nat.size (VU D.M n)) 5 phFail.nnm +
            Kcond k b₀ (eeq (ev (X 2)) (ec 0) : RM.LE NU) (Nat.size (VU D.M n)) +
            detK k b₀ (12 + D.M ^ 4 * ((60 + (144 * D.M + 216 + (200 + (12 + D.M * (36 * D.M + 200) + 100)) + 36) + 6000) +
              80) + 4000) (Nat.size (VU D.M n)) 5 phCnt.nnm +
            Kcond k b₀ (eeq (ev (X 0)) (ec 0) : RM.LE NU) (Nat.size (VU D.M n)) : ℕ) : ℝ≥0∞) := by push_cast; ring
          _ ≤ _ := Nat.cast_le.2 this
  rw [hbody]
  exact hite

open Classical in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **FB's switching step on the machine.** -/
theorem impl_step (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) (hπ : π ∈ D.pairings) {J : ℕ}
    (hst : D.fbSystem.stratum π = some J) (hJc : J ≤ D.capJ) :
    Impl (stepRS.den k b₀ (stE D π)) (D.fbSystem.body π) (Sum.elim (stE D) (stOut D)) (Kstep k b₀ D.M n e) e := by
  have hA := run_phA_D D π hst
  have hite := impl_stepJ D π k b₀ he hπ hst hJc
  rw [stepRS_eq]
  have h := Impl.pt_bind (k := (RS.ite (eeq (ev (X 0)) (ec 0)) (.det phOK) stepCnt).den k b₀)
    (RS.det_point k b₀ phA _) (RS.cost_det_run hA 5 phA_mc (msz_stE D π) k b₀) (by rw [hA.exec]; exact hite)
  refine h.mono (le_of_eq ?_)
  have : detK k b₀ (50000 * (D.M + n + 1) ^ 4) (Nat.size (VU D.M n)) 5 phA.nnm ≤ Kstep k b₀ D.M n e := by
    unfold Kstep; omega
  rw [← Nat.cast_add, Nat.sub_add_cancel this]

end Step

end

end FullParams

end RegularSampling
