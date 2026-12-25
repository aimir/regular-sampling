/-
  M5, switching samplers: one sampled slot — select and decode it, test validity, then switch (with the coin) or fail.
-/
import RegularSampling.Full.FBStepValid

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-- The cost of testing a condition `c` (constants of at most 5 bits) on states of at most `W` bits. -/
def Kcond (k b₀ : ℕ) {a : ℕ} (c : RM.LE a) (W : ℕ) : ℕ :=
  (c.steps + 2 + 2) * opc k (max b₀ (max 1 (max W (c.nn * (W + 5 + 1)))))

theorem cond_cost_le (k b₀ : ℕ) {a : ℕ} (c : RM.LE a) {σ : Fin a → ℕ} {W : ℕ} (hc : c.mc ≤ 5) (hW : msz σ ≤ W) :
    condC k b₀ c σ + 2 * opc k (bitsE b₀ c σ) ≤ Kcond k b₀ c W := by
  have hb : bitsE b₀ c σ ≤ max b₀ (max 1 (max W (c.nn * (W + 5 + 1)))) := by
    unfold bitsE
    have := RM.LS.mb_le_e hc hW
    omega
  have := opc_mono' (k := k) hb
  unfold condC Kcond
  nlinarith

theorem phFwd_mc : phFwd.mc ≤ 5 := by decide
theorem phInv_mc : phInv.mc ≤ 5 := by decide

variable {n : ℕ} (D : DegSeq n)

/-- The state after the uniform index. -/
def stUnif (π : D.Pairing) (J C r : ℕ) : Fin NU → ℕ :=
  uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) n 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (D.M ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 C 0 r 0 0 0 0 0)

/-- The slot index of a slot. -/
def sIdx (π : D.Pairing) (z : D.DSlot) : ℕ :=
  Nat.count (fun t => slotPr D.M (D.pext π) (OWD D) n t = true) (encZ D z)

/-- Selecting, decoding and testing a slot: its cost. -/
def Kfwd (k b₀ M n : ℕ) : ℕ :=
  detK k b₀ (12 + M ^ 4 * ((60 + (144 * M + 216 + (200 + (12 + M * (36 * M + 200) + 100)) + 36) + 6000) + 80) + 60 +
    (144 * M + 216 + (400 + 6 * (12 + M * (36 * M + 200) + 100)) + 36) + 8000) (Nat.size (VU M n)) 5 phFwd.nnm

open Classical in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_phFwd_D {π : D.Pairing} {J C : ℕ} (hJ : J ≤ VU D.M n) (hC : C ≤ VU D.M n) {z : D.DSlot}
    (hz : z ∈ D.dslots π) :
    LS.Run phFwd (stUnif D π J C (sIdx D π z)) (stRep D π J C z (decide (D.dvalid π z)).toNat)
      (12 + D.M ^ 4 * ((60 + (144 * D.M + 216 + (200 + (12 + D.M * (36 * D.M + 200) + 100)) + 36) + 6000) + 80) + 60 +
        (144 * D.M + 216 + (400 + 6 * (12 + D.M * (36 * D.M + 200) + 100)) + 36) + 8000) (Nat.size (VU D.M n)) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  have hm4 : D.M ^ 4 ≤ VU D.M n :=
    (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU D.M n (by norm_num))
  have hpr : slotPr D.M (D.pext π) (OWD D) n (encZ D z) = true := by
    unfold OWD; rw [slotPr_encZ]; simpa using hz
  have hC0 : 0 < slotCnt D.M (D.pext π) (OWD D) n := by
    unfold slotCnt
    exact lt_of_lt_of_le (Nat.count_strict_mono hpr (encZ_lt D z)) le_rfl |>.trans_le' (Nat.zero_le _)
  have hr : sIdx D π z ≤ VU D.M n := (Nat.count_le _).trans ((encZ_lt D z).le.trans hm4)
  have h := run_phFwd (m := D.M) (ow := OWD D) (nv := n) (m2 := D.M2) (dl := D.maxDeg) (sq := D.sumSq) (J := J) (C := C)
    (r := sIdx D π z) (D.pext π) (pext_lt' D π) (OWD_le D) hm2 hdl hsq hJ hC hr hC0
  have hsel : selC D.M (D.pext π) (OWD D) n (sIdx D π z) = encZ D z := scSel_count D _ z hpr
  obtain ⟨e1, e2, e3, e4⟩ := dec_encZ D z
  rw [hsel, e1, e2, e3, e4] at h
  have hv := validV_eq D π z
  unfold OWD at h hv
  rw [hv] at h
  exact h

/-- A valid switching's cost, uniformly. -/
def Kvalid (k b₀ M n e : ℕ) : ℕ :=
  24 * KR k (max b₀ (Nat.size (VU M n))) * (4 * (Nat.size (VU M n) + 1) ^ e + 1) + Kdec k b₀ M n + Krep k b₀ M n

/-- An invalid slot's cost. -/
def Kinv (k b₀ M n : ℕ) : ℕ := detK k b₀ 10000 (Nat.size (VU M n)) 5 phInv.nnm

/-- One sampled slot's cost, uniformly. -/
def Kslot (k b₀ M n e : ℕ) : ℕ :=
  Kfwd k b₀ M n + (Kvalid k b₀ M n e + Kinv k b₀ M n + Kcond k b₀ (ev (X 21) : RM.LE NU) (Nat.size (VU M n)))

theorem msz_stRep {π : D.Pairing} {J C v : ℕ} (hJ : J ≤ VU D.M n) (hC : C ≤ VU D.M n) (hv : v ≤ VU D.M n) (z : D.DSlot) :
    msz (stRep D π J C z v) ≤ Nat.size (VU D.M n) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  have hm : D.M + n + 8 ≤ VU D.M n := le_VU le_rfl
  have hm4 : D.M ^ 4 ≤ VU D.M n := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU D.M n (by norm_num))
  have how' := (VT_le_VU D.M n).trans' (OWD_le D)
  have hg1 : ∀ s < D.M, D.pext π s < D.M + 1 := fun s hs => by have := pext_lt' D π s hs; omega
  have hPV := arr_le_VU (nv := n) hg1
  have z1 := z.1.2; have z3 := z.2.1.2; have z5 := z.2.2.1.2; have z7 := z.2.2.2.2
  unfold stRep
  utac

theorem msz_stUnif {π : D.Pairing} {J C r : ℕ} (hJ : J ≤ VU D.M n) (hC : C ≤ VU D.M n) (hr : r ≤ VU D.M n) :
    msz (stUnif D π J C r) ≤ Nat.size (VU D.M n) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  have hm : D.M + n + 8 ≤ VU D.M n := le_VU le_rfl
  have hm4 : D.M ^ 4 ≤ VU D.M n := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU D.M n (by norm_num))
  have how' := (VT_le_VU D.M n).trans' (OWD_le D)
  have hg1 : ∀ s < D.M, D.pext π s < D.M + 1 := fun s hs => by have := pext_lt' D π s hs; omega
  have hPV := arr_le_VU (nv := n) hg1
  unfold stUnif
  utac

theorem Kvalid_ge (k b₀ : ℕ) {e : ℕ} (π' : D.Pairing) (J BL BC : ℕ) (hJ : J ≤ VU D.M n) (hBL : BL ≤ VU D.M n)
    (hBC : BC ≤ VU D.M n) :
    (24 * KR k (max b₀ (mszOut kmap (stCoin D π' J BL BC))) * (4 * ((Nat.size BC + 1 : ℕ) : ℝ≥0∞) ^ e + 1) +
      Kdec k b₀ D.M n + Krep k b₀ D.M n : ℝ≥0∞) ≤ Kvalid k b₀ D.M n e := by
  have h1 : mszOut kmap (stCoin D π' J BL BC) ≤ Nat.size (VU D.M n) :=
    (mszOut_le_msz _).trans (msz_stCoinB D π' J BL BC 0 (by omega) hJ hBL hBC)
  have h2 : KR k (max b₀ (mszOut kmap (stCoin D π' J BL BC))) ≤ KR k (max b₀ (Nat.size (VU D.M n))) :=
    KR_mono k (max_le_max le_rfl h1)
  have h3 : Nat.size BC + 1 ≤ Nat.size (VU D.M n) + 1 := by have := Nat.size_le_size hBC; omega
  have hN : 24 * KR k (max b₀ (mszOut kmap (stCoin D π' J BL BC))) * (4 * (Nat.size BC + 1) ^ e + 1) +
      Kdec k b₀ D.M n + Krep k b₀ D.M n ≤ Kvalid k b₀ D.M n e := by
    unfold Kvalid
    have h4 := Nat.pow_le_pow_left h3 e
    have h5 := Nat.mul_le_mul (Nat.mul_le_mul_left 24 h2) (Nat.add_le_add_right (Nat.mul_le_mul_left 4 h4) 1)
    omega
  exact_mod_cast hN

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **One sampled slot.** -/
theorem impl_slot (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) {π : D.Pairing} (hπ : π ∈ D.pairings) {J : ℕ}
    (hst : D.fbSystem.stratum π = some J) (hJc : J ≤ D.capJ) (hJ0 : J ≠ 0) (hJV : J ≤ VU D.M n) {C : ℕ}
    (hC : C ≤ VU D.M n) {z : D.DSlot} (hz : z ∈ D.dslots π) :
    Impl ((RS.seq (.det phFwd) (.ite (ev (X 21)) (.seq (.det phRep) (.seq (bernRS.rename kmap) (.det phDec)))
        (.det phInv))).den k b₀ (stUnif D π J C (sIdx D π z)))
      (match D.fbSystem.move π z with
        | none => Rand.pure (Sum.inr none)
        | some x' => Rand.bind (Rand.bernoulli ((D.fbSystem.blo (D.fbSystem.stratum π) (D.fbSystem.stratum x') : ℚ) /
            D.fbSystem.bcount (D.fbSystem.stratum π) x')) fun c => Rand.pure (if c then Sum.inl x' else Sum.inr none))
      (Sum.elim (stE D) (stOut D)) (Kslot k b₀ D.M n e) e := by
  classical
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  have hm4 : D.M ^ 4 ≤ VU D.M n := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU D.M n (by norm_num))
  have hr : sIdx D π z ≤ VU D.M n := (Nat.count_le _).trans ((encZ_lt D z).le.trans hm4)
  have hrun := run_phFwd_D D hJV hC hz
  have h1V : 1 ≤ VU D.M n := le_VU (m := D.M) (nv := n) (x := 1) (by omega)
  have hbr : Impl ((RS.ite (ev (X 21)) (.seq (.det phRep) (.seq (bernRS.rename kmap) (.det phDec))) (.det phInv)).den
      k b₀ (stRep D π J C z (decide (D.dvalid π z)).toNat))
      (match D.fbSystem.move π z with
        | none => Rand.pure (Sum.inr none)
        | some x' => Rand.bind (Rand.bernoulli ((D.fbSystem.blo (D.fbSystem.stratum π) (D.fbSystem.stratum x') : ℚ) /
            D.fbSystem.bcount (D.fbSystem.stratum π) x')) fun c => Rand.pure (if c then Sum.inl x' else Sum.inr none))
      (Sum.elim (stE D) (stOut D))
      ((Kvalid k b₀ D.M n e + Kinv k b₀ D.M n : ℕ) + (Kcond k b₀ (ev (X 21) : RM.LE NU) (Nat.size (VU D.M n)) : ℝ≥0∞)) e := by
    by_cases hval : D.dvalid π z
    · have hmv : D.fbSystem.move π z = some (D.repair π (dList D π z)) := by
        show D.dmove π z = _; unfold DegSeq.dmove; rw [if_pos hval]; rfl
      rw [hmv]
      simp only [hval, decide_true, Bool.toNat_true]
      have hv := impl_valid D k b₀ he hπ hst hJc hJ0 hJV C 1 hC h1V hz hval
      refine (Impl.ite_pos (c := ev (X 21)) (q := .det phInv) (by unfold stRep; usimp; omega) hv
        (K' := (Kcond k b₀ (ev (X 21) : RM.LE NU) (Nat.size (VU D.M n)) : ℝ≥0∞))
        (by exact_mod_cast cond_cost_le k b₀ (ev (X 21)) (by decide) (msz_stRep D (π := π) (v := 1) hJV hC h1V z))).mono ?_
      refine add_le_add ((Kvalid_ge D k b₀ _ J _ _ hJV ((blV_le _ _ _ _ _ _ _ _).trans hm2sq)
        ((bcN_le _ _ _ _ _).trans hm4)).trans ?_) le_rfl
      exact_mod_cast Nat.le_add_right _ _
    · have hmv : D.fbSystem.move π z = none := by
        show D.dmove π z = _; unfold DegSeq.dmove; rw [if_neg hval]
      rw [hmv]
      simp only [hval, decide_false, Bool.toNat_false]
      have hrun2 := run_phInv (m := D.M) (ow := OWD D) (nv := n) (m2 := D.M2) (dl := D.maxDeg) (sq := D.sumSq) (J := J)
        (C := C) (a := z.1) (b := z.2.1) (c := z.2.2.1) (d := z.2.2.2) (D.pext π) (pext_lt' D π) (OWD_le D) hm2 hdl hsq hJV hC
        ((le_VU (m := D.M) (nv := n) (x := z.1) (by have := z.1.2; omega)))
        ((le_VU (m := D.M) (nv := n) (x := z.2.1) (by have := z.2.1.2; omega)))
        ((le_VU (m := D.M) (nv := n) (x := z.2.2.1) (by have := z.2.2.1.2; omega)))
        ((le_VU (m := D.M) (nv := n) (x := z.2.2.2) (by have := z.2.2.2.2; omega)))
      have hd := Impl.det_run (e := e) hrun2 5 phInv_mc (msz_stRep D (π := π) (v := 0) hJV hC (Nat.zero_le _) z) k b₀
        (x := Sum.inr none) (F := Sum.elim (stE D) (stOut D)) rfl
      refine (Impl.ite_neg (c := ev (X 21)) (p := .seq (.det phRep) (.seq (bernRS.rename kmap) (.det phDec)))
        (by usimp) hd
        (K' := (Kcond k b₀ (ev (X 21) : RM.LE NU) (Nat.size (VU D.M n)) : ℝ≥0∞))
        (by exact_mod_cast cond_cost_le k b₀ (ev (X 21)) (by decide) (msz_stRep D (π := π) (v := 0) hJV hC
          (Nat.zero_le _) z))).mono ?_
      refine add_le_add ?_ le_rfl
      unfold Kinv
      exact_mod_cast Nat.le_add_left _ _
  have h := Impl.pt_bind (RS.det_point k b₀ phFwd _) (RS.cost_det_run hrun 5 phFwd_mc (msz_stUnif D hJV hC hr) k b₀)
    (by rw [hrun.exec]; exact hbr)
  refine h.mono (le_of_eq ?_)
  unfold Kslot Kfwd
  push_cast
  ring

end

end FullParams

end RegularSampling
