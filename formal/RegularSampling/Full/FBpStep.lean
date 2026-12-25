/-
  M5, switching samplers (FB′): **FB′'s switching step on the machine**. The stratum phase computes the doubles and the
  loops; loop-free pairings continue with FB's step (FB′'s d-phase has FB's law, `fbp_body_loopfree`), pairings with
  loops run the l-step: count the l-slots, a uniform l-slot, the l-validity test, the l-re-pairing and FB's coin
  `b̲_L(ℓ − 1, j) / b`.
-/
import RegularSampling.Full.FBpPhase

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

theorem phLA_mc : phLA.mc ≤ 5 := by decide
theorem phLCnt_mc : phLCnt.mc ≤ 5 := by decide
theorem phLFail_mc : phLFail.mc ≤ 5 := by decide
theorem phLU_mc : phLU.mc ≤ 5 := by decide
theorem phLFwd_mc : phLFwd.mc ≤ 5 := by decide
theorem phLRep_mc : phLRep.mc ≤ 5 := by decide
theorem phLInv_mc : phLInv.mc ≤ 5 := by decide

variable {n : ℕ} (D : DegSeq n)

/-- After the stratum: the doubles and the loops. -/
def stJL (π : D.Pairing) (J lp : ℕ) : Fin NU → ℕ :=
  uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) n 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (D.M ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0)

/-- After the l-slot count. -/
def stCL (π : D.Pairing) (J lp C : ℕ) : Fin NU → ℕ :=
  uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) n 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (D.M ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0)

/-- Before the uniform index. -/
def stLU0 (π : D.Pairing) (J lp C : ℕ) : Fin NU → ℕ :=
  uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) n 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (D.M ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 C 0 0 0 0 0 0 0)

/-- After the uniform index. -/
def stLUnif (π : D.Pairing) (J lp C r : ℕ) : Fin NU → ℕ :=
  uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) n 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (D.M ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 C 0 r 0 0 0 0 0)

/-- Before the l-re-pairing. -/
def stLRep (π : D.Pairing) (J lp C : ℕ) (z : D.LSlot) (v : ℕ) : Fin NU → ℕ :=
  uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) n 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (D.M ^ 4) C 0 1 (z.1 : ℕ) (z.2.1 : ℕ) (z.2.2 : ℕ) 0 0 0 0 0 0 0 0 0 0 0 0 0 v 0 0 lp 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0)

theorem stJL_zero (π : D.Pairing) (J : ℕ) : stJL D π J 0 = stJ D π J := rfl

theorem M2M_le : D.M2 * D.M ≤ VU D.M n := by
  have h1 := Nat.mul_le_mul_right D.M (M2_le D)
  have h2 : D.M * D.M * D.M ≤ (D.M + n + 8) ^ 3 := by
    calc D.M * D.M * D.M = D.M ^ 3 := by ring
      _ ≤ _ := Nat.pow_le_pow_left (by omega) 3
  exact h1.trans (h2.trans (poly_le_VU D.M n (by norm_num)))

/-- `b̲_L` in truncated arithmetic is `b̲_L`. -/
theorem bloLN_eq (l j : ℕ) : bloLN D.M D.M2 D.maxDeg l j = D.bloL l j := by
  unfold bloLN DegSeq.bloL
  have h1 : ((D.M2 : ℤ) - l * D.maxDeg ^ 2) * D.M = ((D.M2 * D.M : ℕ) : ℤ) - ((l * (D.maxDeg * D.maxDeg) * D.M : ℕ) : ℤ) := by
    push_cast; ring
  have h2 : (4 * j * D.M : ℤ) = ((4 * j * D.M : ℕ) : ℤ) := by push_cast; ring
  have h3 : (8 * j * D.maxDeg * D.M : ℤ) = ((8 * j * D.maxDeg * D.M : ℕ) : ℤ) := by push_cast; ring
  have h4 : (6 * D.maxDeg * D.M2 : ℤ) = ((6 * D.maxDeg * D.M2 : ℕ) : ℤ) := by push_cast; ring
  have h5 : (2 * l * D.M2 : ℤ) = ((2 * l * D.M2 : ℕ) : ℤ) := by push_cast; ring
  have h6 : (4 * j * D.M2 : ℤ) = ((4 * j * D.M2 : ℕ) : ℤ) := by push_cast; ring
  have h7 : (2 * D.maxDeg ^ 2 * D.M2 : ℤ) = ((2 * (D.maxDeg * D.maxDeg) * D.M2 : ℕ) : ℤ) := by push_cast; ring
  rw [h1, h2, h3, h4, h5, h6, h7]
  omega

section Runs

variable (π : D.Pairing)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_phLA_D {lp J : ℕ} (hst : D.fbpSystem.stratum π = some (lp, J)) :
    LS.Run phLA (stE D π) (stJL D π J lp) (50000 * (D.M + n + 1) ^ 4) (Nat.size (VU D.M n)) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  have h := run_phLA (m := D.M) (ow := OWD D) (nv := n) (m2 := D.M2) (dl := D.maxDeg) (sq := D.sumSq) (D.pext π)
    (pext_lt' D π) (OWD_le D) hm2 hdl hsq
  obtain ⟨e1, -, e3⟩ := (fbp_strat_iff D π lp J).2 hst
  have e1' : LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n / 2 = lp := e1
  have e3' : DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = J := e3
  rw [e1', e3'] at h
  exact h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_phLCnt_D {J lp : ℕ} (hJ : J ≤ VU D.M n) (hL : lp ≤ VU D.M n) :
    LS.Run phLCnt (stJL D π J lp) (stCL D π J lp (D.lslots π).card)
      (12 + D.M ^ 4 * ((60 + (144 * D.M + 216 + (50) + 36) + 6000) + 80) + 4000) (Nat.size (VU D.M n)) := by
  classical
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  have h := run_phLCnt (m := D.M) (ow := OWD D) (nv := n) (m2 := D.M2) (dl := D.maxDeg) (sq := D.sumSq) (J := J)
    (lp := lp) (D.pext π) (pext_lt' D π) (OWD_le D) hm2 hdl hsq hJ hL
  have e : lslotCnt D.M (D.pext π) (OWD D) n = (D.lslots π).card := (card_lslots_eq_count D π).symm
  rw [e] at h
  exact h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_phLFail_D {J lp C : ℕ} (hJ : J ≤ VU D.M n) (hL : lp ≤ VU D.M n) (hC : C ≤ VU D.M n) :
    LS.Run phLFail (stCL D π J lp C) (stOut D none) 5000 (Nat.size (VU D.M n)) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  exact run_phLFail (m := D.M) (ow := OWD D) (nv := n) (m2 := D.M2) (dl := D.maxDeg) (sq := D.sumSq) (J := J)
    (lp := lp) (C := C) (D.pext π) (pext_lt' D π) (OWD_le D) hm2 hdl hsq hJ hL hC

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_phLU_D {J lp C : ℕ} (hJ : J ≤ VU D.M n) (hL : lp ≤ VU D.M n) (hC : C ≤ VU D.M n) :
    LS.Run phLU (stCL D π J lp C) (stLU0 D π J lp C) 1000 (Nat.size (VU D.M n)) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  exact run_phLU (m := D.M) (ow := OWD D) (nv := n) (m2 := D.M2) (dl := D.maxDeg) (sq := D.sumSq) (J := J)
    (lp := lp) (C := C) (D.pext π) (pext_lt' D π) (OWD_le D) hm2 hdl hsq hJ hL hC

/-- The l-slot index of an l-slot. -/
def sIdxL (z : D.LSlot) : ℕ :=
  Nat.count (fun t => lslotPr D.M (D.pext π) (OWD D) n t = true) (encL D z)

open Classical in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_phLFwd_D {J lp C : ℕ} (hJ : J ≤ VU D.M n) (hL : lp ≤ VU D.M n) (hC : C ≤ VU D.M n) {z : D.LSlot}
    (hz : z ∈ D.lslots π) :
    LS.Run phLFwd (stLUnif D π J lp C (sIdxL D π z)) (stLRep D π J lp C z (decide (D.lvalid π z)).toNat)
      (12 + D.M ^ 4 * ((60 + (144 * D.M + 216 + (50) + 36) + 6000) + 80) + 60 +
        (144 * D.M + 216 + (400 + 5 * (12 + D.M * (36 * D.M + 200) + 100)) + 36) + 8000) (Nat.size (VU D.M n)) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  have hm4 : D.M ^ 4 ≤ VU D.M n :=
    (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU D.M n (by norm_num))
  have hpr : lslotPr D.M (D.pext π) (OWD D) n (encL D z) = true := by
    rw [lslotPr_encL]; simpa using hz
  have hC0 : 0 < lslotCnt D.M (D.pext π) (OWD D) n := by
    unfold lslotCnt
    exact lt_of_lt_of_le (Nat.count_strict_mono hpr (encL_lt D z)) le_rfl |>.trans_le' (Nat.zero_le _)
  have hr : sIdxL D π z ≤ VU D.M n := (Nat.count_le _).trans ((encL_lt D z).le.trans hm4)
  have h := run_phLFwd (m := D.M) (ow := OWD D) (nv := n) (m2 := D.M2) (dl := D.maxDeg) (sq := D.sumSq) (J := J)
    (lp := lp) (C := C) (r := sIdxL D π z) (D.pext π) (pext_lt' D π) (OWD_le D) hm2 hdl hsq hJ hL hC hr hC0
  have hsel : selCL D.M (D.pext π) (OWD D) n (sIdxL D π z) = encL D z := scSel_countL D _ z hpr
  obtain ⟨e1, e2, e3, e4⟩ := dec_encL D z
  rw [hsel, e1, e2, e3, e4] at h
  have hv := lvalidV_eq D π z
  unfold OWD at h hv
  rw [hv] at h
  exact h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_phLInv_D {J lp C : ℕ} (hJ : J ≤ VU D.M n) (hL : lp ≤ VU D.M n) (hC : C ≤ VU D.M n) (z : D.LSlot) :
    LS.Run phLInv (stLRep D π J lp C z 0) (stOut D none) 10000 (Nat.size (VU D.M n)) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  exact run_phLInv (m := D.M) (ow := OWD D) (nv := n) (m2 := D.M2) (dl := D.maxDeg) (sq := D.sumSq) (J := J)
    (lp := lp) (C := C) (a := z.1) (b := z.2.1) (c := z.2.2) (d := 0) (D.pext π) (pext_lt' D π) (OWD_le D) hm2 hdl hsq hJ
    hL hC (le_VU (m := D.M) (nv := n) (x := z.1) (by have := z.1.2; omega))
    (le_VU (m := D.M) (nv := n) (x := z.2.1) (by have := z.2.1.2; omega))
    (le_VU (m := D.M) (nv := n) (x := z.2.2) (by have := z.2.2.2; omega)) (Nat.zero_le _)

end Runs

/-! ### The l-move -/

section LMove

theorem lrepair_mem {π : D.Pairing} (hπ : π ∈ D.pairings) {z : D.LSlot} (hnd : (DegSeq.pairPoints (lList D π z)).Nodup) :
    D.repair π (lList D π z) ∈ D.pairings := by
  have hinv := fun p => (DegSeq.mem_pairings.1 hπ p).1
  refine D.repair_mem_pairings hπ _ hnd (fun p hp => ?_)
  rw [pairPoints_lList] at hp ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hinv]

/-- An l-move lands one loop lower. -/
theorem lmove_facts {π π' : D.Pairing} (hπ : π ∈ D.pairings) {lp J : ℕ} (hst : D.fbpSystem.stratum π = some (lp, J))
    (hl0 : 0 < lp) {z : D.LSlot} (hz : z ∈ D.lslots π) (hmv : D.lmove π z = some π') :
    π' ∈ D.pairings ∧ D.fbpSystem.stratum π' = some (lp - 1, J) := by
  obtain ⟨l, rfl⟩ : ∃ l, lp = l + 1 := ⟨lp - 1, by omega⟩
  simpa using DegSeq.lstep_stratum hπ hst hz hmv

theorem lblo_eq {lp J : ℕ} (hl0 : 0 < lp) :
    D.fbpSystem.blo (some (lp, J)) (some (lp - 1, J)) = D.bloL (lp - 1) J := by
  show (if 0 < lp ∧ lp - 1 + 1 = lp ∧ J = J then D.bloL (lp - 1) J
    else if lp = 0 ∧ lp - 1 = 0 ∧ J + 1 = J then D.bloD J else 0) = _
  rw [if_pos ⟨hl0, by omega, rfl⟩]

theorem mem_fbp_strata {l j : ℕ} (hl : l ≤ D.capL) (hj : j ≤ D.capJ) : some (l, j) ∈ D.fbpSystem.strata := by
  show some (l, j) ∈ ((Finset.range (D.capL + 1)) ×ˢ (Finset.range (D.capJ + 1))).image some
  exact Finset.mem_image.2 ⟨(l, j), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩,
    rfl⟩

/-- A switching's own slot counts towards `b`. -/
theorem lbcount_pos {π π' : D.Pairing} (hπ : π ∈ D.pairings) {lp J : ℕ} (hst : D.fbpSystem.stratum π = some (lp, J))
    (hl0 : 0 < lp) {z : D.LSlot} (hz : z ∈ D.lslots π) (hmv : D.lmove π z = some π') :
    0 < D.fbpSystem.bcount (some (lp, J)) π' := by
  classical
  unfold SwitchSystem.bcount
  refine Finset.card_pos.2 ⟨⟨π, Sum.inl z⟩, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_sigma]
  exact ⟨⟨hπ, (DegSeq.fbp_inl_mem D).2 ⟨by rw [loops_of_fbp D hst]; exact hl0, hz⟩⟩, hst, hmv⟩

/-- `b̲_L ≤ b` (Lemma FB-L). -/
theorem lblo_le {π' : D.Pairing} (hπ' : π' ∈ D.pairings) {lp J : ℕ} (hst' : D.fbpSystem.stratum π' = some (lp - 1, J))
    (hl0 : 0 < lp) (hLc : lp ≤ D.capL) (hJc : J ≤ D.capJ) :
    D.bloL (lp - 1) J ≤ D.fbpSystem.bcount (some (lp, J)) π' := by
  have h := D.fbp_blo π' hπ' (by rw [hst']; exact mem_fbp_strata D (by omega) hJc) (some (lp, J))
    (mem_fbp_strata D hLc hJc) (by
      show decide ((some (lp, J) : Option (ℕ × ℕ)) = some (0, 0)) = false
      simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_false_iff_not, not_and]
      omega)
  rwa [hst', lblo_eq D hl0] at h

end LMove

/-! ### The l-step's implementation -/

section Impl

variable (π : D.Pairing)

theorem msz_stJL {J lp : ℕ} (hJ : J ≤ VU D.M n) (hL : lp ≤ VU D.M n) : msz (stJL D π J lp) ≤ Nat.size (VU D.M n) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  obtain ⟨hm, hm4, how', hPV⟩ := msz_st_facts D π
  unfold stJL; utac

theorem msz_stCL {J lp C : ℕ} (hJ : J ≤ VU D.M n) (hL : lp ≤ VU D.M n) (hC : C ≤ VU D.M n) :
    msz (stCL D π J lp C) ≤ Nat.size (VU D.M n) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  obtain ⟨hm, hm4, how', hPV⟩ := msz_st_facts D π
  unfold stCL; utac

theorem msz_stLU0 {J lp C : ℕ} (hJ : J ≤ VU D.M n) (hL : lp ≤ VU D.M n) (hC : C ≤ VU D.M n) :
    msz (stLU0 D π J lp C) ≤ Nat.size (VU D.M n) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  obtain ⟨hm, hm4, how', hPV⟩ := msz_st_facts D π
  unfold stLU0; utac

theorem msz_stLUnif {J lp C r : ℕ} (hJ : J ≤ VU D.M n) (hL : lp ≤ VU D.M n) (hC : C ≤ VU D.M n) (hr : r ≤ VU D.M n) :
    msz (stLUnif D π J lp C r) ≤ Nat.size (VU D.M n) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  obtain ⟨hm, hm4, how', hPV⟩ := msz_st_facts D π
  unfold stLUnif; utac

theorem msz_stLRep {J lp C v : ℕ} (hJ : J ≤ VU D.M n) (hL : lp ≤ VU D.M n) (hC : C ≤ VU D.M n) (hv : v ≤ VU D.M n)
    (z : D.LSlot) : msz (stLRep D π J lp C z v) ≤ Nat.size (VU D.M n) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  obtain ⟨hm, hm4, how', hPV⟩ := msz_st_facts D π
  have z1 := z.1.2; have z3 := z.2.1.2; have z5 := z.2.2.2
  unfold stLRep; utac

/-- The l-re-pairing's cost. -/
def KrepL (k b₀ M n : ℕ) : ℕ :=
  detK k b₀ (12 + M ^ 4 * ((60 + 5000 + 50000 * (M + n + 1) ^ 4) + 80) + 100000 * (M + n + 1) ^ 4) (Nat.size (VU M n)) 5
    phLRep.nnm

/-- A valid l-switching's cost, uniformly. -/
def KvalidL (k b₀ M n e : ℕ) : ℕ :=
  24 * KR k (max b₀ (Nat.size (VU M n))) * (4 * (Nat.size (VU M n) + 1) ^ e + 1) + Kdec k b₀ M n + KrepL k b₀ M n

variable {π}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **A valid l-switching**: re-pair, then the coin `b̲_L(ℓ − 1, j) / b`. -/
theorem impl_lvalid (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) (hπ : π ∈ D.pairings) {lp J : ℕ}
    (hst : D.fbpSystem.stratum π = some (lp, J)) (hl0 : 0 < lp) (hLc : lp ≤ D.capL) (hJc : J ≤ D.capJ)
    (hJV : J ≤ VU D.M n) (hLV : lp ≤ VU D.M n) (C v : ℕ) (hC : C ≤ VU D.M n) (hv : v ≤ VU D.M n) {z : D.LSlot}
    (hz : z ∈ D.lslots π) (hval : D.lvalid π z) :
    Impl ((RS.seq (.det phLRep) (.seq (bernRS.rename kmap) (.det phDec))).den k b₀ (stLRep D π J lp C z v))
      (Rand.bind (Rand.bernoulli ((D.fbpSystem.blo (D.fbpSystem.stratum π)
          (D.fbpSystem.stratum (D.repair π (lList D π z))) : ℚ) /
          D.fbpSystem.bcount (D.fbpSystem.stratum π) (D.repair π (lList D π z))))
        fun c => Rand.pure (if c then Sum.inl (D.repair π (lList D π z)) else Sum.inr none))
      (Sum.elim (stE D) (stOut D)) (KvalidL k b₀ D.M n e) e := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  have hm4 : D.M ^ 4 ≤ VU D.M n := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU D.M n (by norm_num))
  have how := OWD_le D
  have hf := pext_lt' D π
  have hnd := nodup_of_lvalid D hπ hz hval
  have hmv : D.lmove π z = some (D.repair π (lList D π z)) := by rw [lmove_eq, if_pos hval]
  obtain ⟨hπ', hst'⟩ := lmove_facts D hπ hst hl0 hz hmv
  have hh := pext_repairL D π z hnd
  have z1 := z.1.2; have z3 := z.2.1.2; have z5 := z.2.2.2
  generalize D.repair π (lList D π z) = π' at hmv hπ' hst' hh ⊢
  have hrun : LS.Run phLRep (stLRep D π J lp C z v) (stCoin D π' J (bloLN D.M D.M2 D.maxDeg (lp - 1) J)
      (lbcN D.M (D.pext π') (OWD D) n lp J))
      (12 + D.M ^ 4 * ((60 + 5000 + 50000 * (D.M + n + 1) ^ 4) + 80) + 100000 * (D.M + n + 1) ^ 4)
      (Nat.size (VU D.M n)) :=
    run_phLRep (m := D.M) (ow := OWD D) (nv := n) (m2 := D.M2) (dl := D.maxDeg) (sq := D.sumSq) (J := J) (C := C)
      (lp := lp) (a := z.1) (b := z.2.1) (c := z.2.2) (v := v) (D.pext π) (D.pext π') hf how hm2 hdl hsq hJV hLV hC
      (M2M_le D) z1 z3 z5 hv hh
  have hBLe : bloLN D.M D.M2 D.maxDeg (lp - 1) J = D.bloL (lp - 1) J := bloLN_eq D _ _
  have hBCe : lbcN D.M (D.pext π') (OWD D) n lp J = D.fbpSystem.bcount (some (lp, J)) π' :=
    (bcount_eq_countL D hπ' hl0 J).symm
  have hBC : 0 < lbcN D.M (D.pext π') (OWD D) n lp J := by
    rw [hBCe]; exact lbcount_pos D hπ hst hl0 hz hmv
  have hBL : bloLN D.M D.M2 D.maxDeg (lp - 1) J ≤ lbcN D.M (D.pext π') (OWD D) n lp J := by
    rw [hBLe, hBCe]; exact lblo_le D hπ' hst' hl0 hLc hJc
  have hBLV := (bloLN_le D.M D.M2 D.maxDeg (lp - 1) J).trans (M2M_le D)
  have hBCV := (lbcN_le D.M (D.pext π') (OWD D) n lp J).trans hm4
  have hdec := impl_dec D π' J _ _ k b₀ he hBC hBL hJV hBLV hBCV
  rw [show ((bloLN D.M D.M2 D.maxDeg (lp - 1) J : ℕ) : ℚ) / (lbcN D.M (D.pext π') (OWD D) n lp J : ℕ) =
      (D.fbpSystem.blo (D.fbpSystem.stratum π) (D.fbpSystem.stratum π') : ℚ) /
        D.fbpSystem.bcount (D.fbpSystem.stratum π) π' by
    rw [hBLe, hBCe, hst, hst', lblo_eq D hl0]] at hdec
  have hσ : msz (stLRep D π J lp C z v) ≤ Nat.size (VU D.M n) := msz_stLRep D π hJV hLV hC hv z
  have h := Impl.pt_bind (RS.det_point k b₀ phLRep (stLRep D π J lp C z v)) (RS.cost_det_run hrun 5 phLRep_mc hσ k b₀)
    (by rw [hrun.exec]; exact hdec)
  have h1 : mszOut kmap (stCoin D π' J (bloLN D.M D.M2 D.maxDeg (lp - 1) J) (lbcN D.M (D.pext π') (OWD D) n lp J)) ≤
      Nat.size (VU D.M n) :=
    (mszOut_le_msz _).trans (msz_stCoinB D π' J _ _ 0 (by omega) hJV hBLV hBCV)
  generalize mszOut kmap (stCoin D π' J (bloLN D.M D.M2 D.maxDeg (lp - 1) J) (lbcN D.M (D.pext π') (OWD D) n lp J)) = X
    at h h1
  generalize lbcN D.M (D.pext π') (OWD D) n lp J = BC at h hBCV
  refine h.mono ?_
  have h2 : KR k (max b₀ X) ≤ KR k (max b₀ (Nat.size (VU D.M n))) := KR_mono k (max_le_max le_rfl h1)
  have h3 : Nat.size BC + 1 ≤ Nat.size (VU D.M n) + 1 := by have := Nat.size_le_size hBCV; omega
  have hN : 24 * KR k (max b₀ X) * (4 * (Nat.size BC + 1) ^ e + 1) + Kdec k b₀ D.M n + KrepL k b₀ D.M n ≤
      KvalidL k b₀ D.M n e := by
    unfold KvalidL
    have h4 := Nat.pow_le_pow_left h3 e
    have h5 := Nat.mul_le_mul (Nat.mul_le_mul_left 24 h2) (Nat.add_le_add_right (Nat.mul_le_mul_left 4 h4) 1)
    omega
  calc _ = ((24 * KR k (max b₀ X) * (4 * (Nat.size BC + 1) ^ e + 1) + Kdec k b₀ D.M n + KrepL k b₀ D.M n : ℕ) : ℝ≥0∞) := by
        unfold KrepL; push_cast; ring
    _ ≤ _ := Nat.cast_le.2 hN

/-- Selecting, decoding and testing an l-slot: its cost. -/
def KfwdL (k b₀ M n : ℕ) : ℕ :=
  detK k b₀ (12 + M ^ 4 * ((60 + (144 * M + 216 + (50) + 36) + 6000) + 80) + 60 +
    (144 * M + 216 + (400 + 5 * (12 + M * (36 * M + 200) + 100)) + 36) + 8000) (Nat.size (VU M n)) 5 phLFwd.nnm

/-- An invalid l-slot's cost. -/
def KinvL (k b₀ M n : ℕ) : ℕ := detK k b₀ 10000 (Nat.size (VU M n)) 5 phLInv.nnm

/-- One sampled l-slot's cost, uniformly. -/
def KslotL (k b₀ M n e : ℕ) : ℕ :=
  KfwdL k b₀ M n + (KvalidL k b₀ M n e + KinvL k b₀ M n + Kcond k b₀ (ev (X 21) : RM.LE NU) (Nat.size (VU M n)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **One sampled l-slot.** -/
theorem impl_lslot (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) (hπ : π ∈ D.pairings) {lp J : ℕ}
    (hst : D.fbpSystem.stratum π = some (lp, J)) (hl0 : 0 < lp) (hLc : lp ≤ D.capL) (hJc : J ≤ D.capJ)
    (hJV : J ≤ VU D.M n) (hLV : lp ≤ VU D.M n) {C : ℕ} (hC : C ≤ VU D.M n) {z : D.LSlot} (hz : z ∈ D.lslots π) :
    Impl ((RS.seq (.det phLFwd) (.ite (ev (X 21)) (.seq (.det phLRep) (.seq (bernRS.rename kmap) (.det phDec)))
        (.det phLInv))).den k b₀ (stLUnif D π J lp C (sIdxL D π z)))
      (match D.fbpSystem.move π (Sum.inl z) with
        | none => Rand.pure (Sum.inr none)
        | some x' => Rand.bind (Rand.bernoulli ((D.fbpSystem.blo (D.fbpSystem.stratum π) (D.fbpSystem.stratum x') : ℚ) /
            D.fbpSystem.bcount (D.fbpSystem.stratum π) x')) fun c => Rand.pure (if c then Sum.inl x' else Sum.inr none))
      (Sum.elim (stE D) (stOut D)) (KslotL k b₀ D.M n e) e := by
  classical
  have hm4 : D.M ^ 4 ≤ VU D.M n := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU D.M n (by norm_num))
  have hr : sIdxL D π z ≤ VU D.M n := (Nat.count_le _).trans ((encL_lt D z).le.trans hm4)
  have hrun := run_phLFwd_D D π hJV hLV hC hz
  have h1V : 1 ≤ VU D.M n := le_VU (m := D.M) (nv := n) (x := 1) (by omega)
  have hbr : Impl ((RS.ite (ev (X 21)) (.seq (.det phLRep) (.seq (bernRS.rename kmap) (.det phDec))) (.det phLInv)).den
      k b₀ (stLRep D π J lp C z (decide (D.lvalid π z)).toNat))
      (match D.fbpSystem.move π (Sum.inl z) with
        | none => Rand.pure (Sum.inr none)
        | some x' => Rand.bind (Rand.bernoulli ((D.fbpSystem.blo (D.fbpSystem.stratum π) (D.fbpSystem.stratum x') : ℚ) /
            D.fbpSystem.bcount (D.fbpSystem.stratum π) x')) fun c => Rand.pure (if c then Sum.inl x' else Sum.inr none))
      (Sum.elim (stE D) (stOut D))
      ((KvalidL k b₀ D.M n e + KinvL k b₀ D.M n : ℕ) + (Kcond k b₀ (ev (X 21) : RM.LE NU) (Nat.size (VU D.M n)) : ℝ≥0∞))
      e := by
    by_cases hval : D.lvalid π z
    · have hmv : D.fbpSystem.move π (Sum.inl z) = some (D.repair π (lList D π z)) := by
        show D.lmove π z = _; rw [lmove_eq, if_pos hval]
      rw [hmv]
      simp only [hval, decide_true, Bool.toNat_true]
      have hv := impl_lvalid D k b₀ he hπ hst hl0 hLc hJc hJV hLV C 1 hC h1V hz hval
      refine (Impl.ite_pos (c := ev (X 21)) (q := .det phLInv) (by unfold stLRep; usimp; omega) hv
        (K' := (Kcond k b₀ (ev (X 21) : RM.LE NU) (Nat.size (VU D.M n)) : ℝ≥0∞))
        (by exact_mod_cast cond_cost_le k b₀ (ev (X 21)) (by decide) (msz_stLRep D π hJV hLV hC h1V z))).mono ?_
      refine add_le_add ?_ le_rfl
      exact_mod_cast Nat.le_add_right _ _
    · have hmv : D.fbpSystem.move π (Sum.inl z) = none := by
        show D.lmove π z = _; rw [lmove_eq, if_neg hval]
      rw [hmv]
      simp only [hval, decide_false, Bool.toNat_false]
      have hd := Impl.det_run (e := e) (run_phLInv_D D π hJV hLV hC z) 5 phLInv_mc
        (msz_stLRep D π hJV hLV hC (Nat.zero_le _) z) k b₀ (x := Sum.inr none) (F := Sum.elim (stE D) (stOut D)) rfl
      refine (Impl.ite_neg (c := ev (X 21)) (p := .seq (.det phLRep) (.seq (bernRS.rename kmap) (.det phDec)))
        (by unfold stLRep; usimp) hd
        (K' := (Kcond k b₀ (ev (X 21) : RM.LE NU) (Nat.size (VU D.M n)) : ℝ≥0∞))
        (by exact_mod_cast cond_cost_le k b₀ (ev (X 21)) (by decide) (msz_stLRep D π hJV hLV hC
          (Nat.zero_le _) z))).mono ?_
      refine add_le_add ?_ le_rfl
      unfold KinvL
      exact_mod_cast Nat.le_add_left _ _
  have h := Impl.pt_bind (RS.det_point k b₀ phLFwd _)
    (RS.cost_det_run hrun 5 phLFwd_mc (msz_stLUnif D π hJV hLV hC hr) k b₀) (by rw [hrun.exec]; exact hbr)
  refine h.mono (le_of_eq ?_)
  unfold KslotL KfwdL
  push_cast
  ring

end Impl

/-! ### The uniform l-slot and the step -/

section Step

/-- The l-step after the slot is sampled. -/
def stepLTail : RS NU :=
  .seq (.det phLFwd) (.ite (ev (X 21)) (.seq (.det phLRep) (.seq (bernRS.rename kmap) (.det phDec))) (.det phLInv))

/-- The l-step from the uniform index. -/
def stepLU : RS NU := .seq (.det phLU) (.seq (unifRS.rename kmap) stepLTail)

/-- **The l-step**, from the count. -/
def stepL : RS NU := .seq (.det phLCnt) (.ite (eeq (ev (X 2)) (ec 0)) (.det phLFail) stepLU)

/-- **FB′'s switching step**: the stratum, then FB's step on loop-free pairings or the l-step. -/
def stepPRS : RS NU :=
  .seq (.det phLA) (.ite (eeq (ev (X 24)) (ec 0)) (.ite (eeq (ev (X 0)) (ec 0)) (.det phOK) stepCnt) stepL)

variable (π : D.Pairing)

theorem bernIn_stLU0 (J lp C : ℕ) : bernIn 0 C = stLU0 D π J lp C ∘ kmap := by
  rw [comp_kmap]; unfold stLU0 bernIn; usimp

theorem merge_stLU0 (J lp C r : ℕ) : merge kmap (stLU0 D π J lp C) (unifOut C r) = stLUnif D π J lp C r := by
  unfold unifOut stLU0 stLUnif; rw [merge_kmap]; usimp

theorem card_lslots_le : (D.lslots π).card ≤ D.M ^ 3 := by
  classical
  calc (D.lslots π).card ≤ (Finset.univ : Finset D.LSlot).card := Finset.card_le_univ _
    _ = D.M ^ 3 := by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring

theorem card_lslots_le_VU : (D.lslots π).card ≤ VU D.M n :=
  (card_lslots_le D π).trans ((Nat.pow_le_pow_left (by omega) 3).trans (poly_le_VU D.M n (by norm_num)))

variable {π}

open Classical in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The uniform l-slot and the rest of the l-step. -/
theorem impl_lunif (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) (hπ : π ∈ D.pairings) {lp J : ℕ}
    (hst : D.fbpSystem.stratum π = some (lp, J)) (hl0 : 0 < lp) (hLc : lp ≤ D.capL) (hJc : J ≤ D.capJ)
    (hJV : J ≤ VU D.M n) (hLV : lp ≤ VU D.M n) (hs : (D.lslots π).Nonempty) :
    Impl ((RS.seq (unifRS.rename kmap) stepLTail).den k b₀ (stLU0 D π J lp (D.lslots π).card))
      (Rand.bind (Rand.uniform (D.lslots π)) fun z =>
        match D.fbpSystem.move π (Sum.inl z) with
        | none => Rand.pure (Sum.inr none)
        | some x' => Rand.bind (Rand.bernoulli ((D.fbpSystem.blo (D.fbpSystem.stratum π) (D.fbpSystem.stratum x') : ℚ) /
            D.fbpSystem.bcount (D.fbpSystem.stratum π) x')) fun c => Rand.pure (if c then Sum.inl x' else Sum.inr none))
      (Sum.elim (stE D) (stOut D)) (Kunif k b₀ D.M n + KslotL k b₀ D.M n e) e := by
  have hCV : (D.lslots π).card ≤ VU D.M n := card_lslots_le_VU D π
  have hpr : ∀ z ∈ D.lslots π, lslotPr D.M (D.pext π) (OWD D) n (encL D z) = true := fun z hz => by
    rw [lslotPr_encL]; simpa using hz
  have hcard : (D.lslots π).card = Nat.count (fun t => lslotPr D.M (D.pext π) (OWD D) n t = true) (D.M ^ 4) :=
    card_lslots_eq_count D π
  have hmap : ∀ z ∈ D.lslots π, sIdxL D π z < (D.lslots π).card := fun z hz => by
    rw [hcard]; exact Nat.count_strict_mono (hpr z hz) (encL_lt D z)
  have hinj : Set.InjOn (sIdxL D π) (D.lslots π) := fun z hz z' hz' h =>
    encL_inj D (Nat.count_injective (hpr z hz) (hpr z' hz') h)
  have hu := unifRS_uniform k (max b₀ (mszOut kmap (stLU0 D π J lp (D.lslots π).card))) (D.lslots π) hs (sIdxL D π)
    hmap hinj he
  rw [bernIn_stLU0 D π J lp] at hu
  have hr := Impl.rename kmap_inj k b₀ unifRS (stLU0 D π J lp (D.lslots π).card) hu
  have hb := Impl.bind hr (k₁ := stepLTail.den k b₀)
    (k₂ := fun z => match D.fbpSystem.move π (Sum.inl z) with
        | none => Rand.pure (Sum.inr none)
        | some x' => Rand.bind (Rand.bernoulli ((D.fbpSystem.blo (D.fbpSystem.stratum π) (D.fbpSystem.stratum x') : ℚ) /
            D.fbpSystem.bcount (D.fbpSystem.stratum π) x')) fun c => Rand.pure (if c then Sum.inl x' else Sum.inr none))
    (fun z hz => by
      have hzs : z ∈ D.lslots π := by
        rw [uniform_dist _ hs] at hz; by_contra h; exact hz (by simp [h])
      rw [merge_stLU0]
      exact impl_lslot D k b₀ he hπ hst hl0 hLc hJc hJV hLV hCV hzs)
  have h1 : mszOut kmap (stLU0 D π J lp (D.lslots π).card) ≤ Nat.size (VU D.M n) :=
    (mszOut_le_msz _).trans (msz_stLU0 D π hJV hLV hCV)
  generalize mszOut kmap (stLU0 D π J lp (D.lslots π).card) = X at hb h1
  refine hb.mono (add_le_add ?_ le_rfl)
  have h3 : 24 * KR k (max b₀ X) * (4 + 1) ≤ Kunif k b₀ D.M n :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (KR_mono k (max_le_max (le_refl b₀) h1)))
  calc (24 : ℝ≥0∞) * (KR k (max b₀ X) : ℝ≥0∞) * (4 + 1) = ((24 * KR k (max b₀ X) * (4 + 1) : ℕ) : ℝ≥0∞) := by
        push_cast; ring
    _ ≤ _ := Nat.cast_le.2 h3

/-- **The l-step's cost.** -/
def KstepL (k b₀ M n e : ℕ) : ℕ :=
  detK k b₀ (12 + M ^ 4 * ((60 + (144 * M + 216 + (50) + 36) + 6000) + 80) + 4000) (Nat.size (VU M n)) 5 phLCnt.nnm +
  detK k b₀ 5000 (Nat.size (VU M n)) 5 phLFail.nnm + detK k b₀ 1000 (Nat.size (VU M n)) 5 phLU.nnm +
  Kcond k b₀ (eeq (ev (X 2)) (ec 0) : RM.LE NU) (Nat.size (VU M n)) + Kunif k b₀ M n + KslotL k b₀ M n e

theorem RSame.symm {γ : Type} {r₁ r₂ : Rand γ} (h : RSame r₁ r₂) : RSame r₂ r₁ :=
  ⟨fun y => (h.1 y).symm, fun e => (h.2 e).symm⟩

open Classical in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **The l-step on the machine.** -/
theorem impl_stepL (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) (hπ : π ∈ D.pairings) {lp J : ℕ}
    (hst : D.fbpSystem.stratum π = some (lp, J)) (hl0 : 0 < lp) (hLc : lp ≤ D.capL) (hJc : J ≤ D.capJ)
    (hJV : J ≤ VU D.M n) (hLV : lp ≤ VU D.M n) :
    Impl (stepL.den k b₀ (stJL D π J lp)) (D.fbpSystem.body π) (Sum.elim (stE D) (stOut D)) (KstepL k b₀ D.M n e) e := by
  have hCV : (D.lslots π).card ≤ VU D.M n := card_lslots_le_VU D π
  obtain ⟨l, rfl⟩ : ∃ l, lp = l + 1 := ⟨lp - 1, by omega⟩
  have hsl : D.fbpSystem.slots π = (D.lslots π).map Function.Embedding.inl := DegSeq.fbp_slots_l hst
  have hfin : D.fbpSystem.final (D.fbpSystem.stratum π) = false := by
    rw [hst]
    show decide ((some (l + 1, J) : Option (ℕ × ℕ)) = some (0, 0)) = false
    simp
  have hC := run_phLCnt_D D π hJV hLV
  have hWC := msz_stCL D π hJV hLV hCV
  have hW := msz_stJL D π hJV hLV
  have hc2 : ((condC k b₀ (eeq (ev (X 2)) (ec 0) : RM.LE NU) (stCL D π J (l + 1) (D.lslots π).card) +
      2 * opc k (bitsE b₀ (eeq (ev (X 2)) (ec 0) : RM.LE NU) (stCL D π J (l + 1) (D.lslots π).card)) : ℕ) : ℝ≥0∞) ≤
      (Kcond k b₀ (eeq (ev (X 2)) (ec 0) : RM.LE NU) (Nat.size (VU D.M n)) : ℕ) := by
    exact_mod_cast cond_cost_le k b₀ _ (by decide) hWC
  unfold SwitchSystem.body
  rw [if_neg (by rw [hfin]; decide), hsl]
  by_cases hs : (D.lslots π).Nonempty
  · rw [if_pos (Finset.map_nonempty.2 hs)]
    have hcard0 : (D.lslots π).card ≠ 0 := Finset.card_ne_zero.2 hs
    have hU := run_phLU_D D π hJV hLV hCV
    have hu := impl_lunif D k b₀ he hπ hst hl0 hLc hJc hJV hLV hs
    have hw := Impl.work_right hu D.fbpSystem.stepWork D.fbpSystem.stepSize
    have hptU := Impl.pt_bind (k := (RS.seq (unifRS.rename kmap) stepLTail).den k b₀)
      (RS.det_point k b₀ phLU _) (RS.cost_det_run hU 5 phLU_mc hWC k b₀) (by rw [hU.exec]; exact hw)
    have hite2 := Impl.ite_neg (c := eeq (ev (X 2)) (ec 0)) (p := .det phLFail) (q := stepLU)
      (σ := stCL D π J (l + 1) (D.lslots π).card) (by unfold stCL; usimp; simp [hcard0])
      (show Impl (stepLU.den k b₀ _) _ _ _ _ from hptU) hc2
    have hptC := Impl.pt_bind (k := (RS.ite (eeq (ev (X 2)) (ec 0)) (.det phLFail) stepLU).den k b₀)
      (RS.det_point k b₀ phLCnt _) (RS.cost_det_run hC 5 phLCnt_mc hW k b₀) (by rw [hC.exec]; exact hite2)
    refine Impl.congr_q ((show Impl (stepL.den k b₀ _) _ _ _ _ from hptC).mono ?_) ?_
    swap
    · refine RSame.bind fun _ _ => ?_
      refine RSame.trans ?_ (bind_uniform_map _ Function.Embedding.inl hs _).symm
      refine RSame.bind fun z _ => ?_
      rcases hm : D.fbpSystem.move π (Sum.inl z) with _ | x'
      · have hm' : D.fbpSystem.move π (Function.Embedding.inl z) = none := hm
        simp only [hm']
        exact RSame.refl _
      · have hm' : D.fbpSystem.move π (Function.Embedding.inl z) = some x' := hm
        simp only [hm']
        exact RSame.refl _
    have : Kunif k b₀ D.M n + KslotL k b₀ D.M n e + detK k b₀ 1000 (Nat.size (VU D.M n)) 5 phLU.nnm +
        Kcond k b₀ (eeq (ev (X 2)) (ec 0) : RM.LE NU) (Nat.size (VU D.M n)) +
        detK k b₀ (12 + D.M ^ 4 * ((60 + (144 * D.M + 216 + (50) + 36) + 6000) + 80) + 4000) (Nat.size (VU D.M n)) 5
          phLCnt.nnm ≤ KstepL k b₀ D.M n e := by
      unfold KstepL; omega
    calc _ = ((Kunif k b₀ D.M n + KslotL k b₀ D.M n e + detK k b₀ 1000 (Nat.size (VU D.M n)) 5 phLU.nnm +
        Kcond k b₀ (eeq (ev (X 2)) (ec 0) : RM.LE NU) (Nat.size (VU D.M n)) +
        detK k b₀ (12 + D.M ^ 4 * ((60 + (144 * D.M + 216 + (50) + 36) + 6000) + 80) + 4000) (Nat.size (VU D.M n)) 5
          phLCnt.nnm : ℕ) : ℝ≥0∞) := by push_cast; ring
      _ ≤ _ := Nat.cast_le.2 this
  · rw [if_neg (by rwa [Finset.map_nonempty])]
    have hcard0 : (D.lslots π).card = 0 := Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hs)
    have hF := run_phLFail_D D π (C := (D.lslots π).card) hJV hLV hCV
    have hd := Impl.det_run (e := e) hF 5 phLFail_mc hWC k b₀ (x := Sum.inr none) (F := Sum.elim (stE D) (stOut D)) rfl
    have hite2 := Impl.ite_pos (c := eeq (ev (X 2)) (ec 0)) (q := stepLU) (σ := stCL D π J (l + 1) (D.lslots π).card)
      (by unfold stCL; usimp; simp [hcard0]) hd hc2
    have hptC := Impl.pt_bind (k := (RS.ite (eeq (ev (X 2)) (ec 0)) (.det phLFail) stepLU).den k b₀)
      (RS.det_point k b₀ phLCnt _) (RS.cost_det_run hC 5 phLCnt_mc hW k b₀) (by rw [hC.exec]; exact hite2)
    refine (show Impl (stepL.den k b₀ _) _ _ _ _ from hptC).mono ?_
    have : detK k b₀ 5000 (Nat.size (VU D.M n)) 5 phLFail.nnm +
        Kcond k b₀ (eeq (ev (X 2)) (ec 0) : RM.LE NU) (Nat.size (VU D.M n)) +
        detK k b₀ (12 + D.M ^ 4 * ((60 + (144 * D.M + 216 + (50) + 36) + 6000) + 80) + 4000) (Nat.size (VU D.M n)) 5
          phLCnt.nnm ≤ KstepL k b₀ D.M n e := by
      unfold KstepL; omega
    calc _ = ((detK k b₀ 5000 (Nat.size (VU D.M n)) 5 phLFail.nnm +
        Kcond k b₀ (eeq (ev (X 2)) (ec 0) : RM.LE NU) (Nat.size (VU D.M n)) +
        detK k b₀ (12 + D.M ^ 4 * ((60 + (144 * D.M + 216 + (50) + 36) + 6000) + 80) + 4000) (Nat.size (VU D.M n)) 5
          phLCnt.nnm : ℕ) : ℝ≥0∞) := by push_cast; ring
      _ ≤ _ := Nat.cast_le.2 this

/-- **FB′'s step cost.** -/
def KstepP (k b₀ M n e : ℕ) : ℕ :=
  detK k b₀ (50000 * (M + n + 1) ^ 4) (Nat.size (VU M n)) 5 phLA.nnm +
  Kcond k b₀ (eeq (ev (X 24)) (ec 0) : RM.LE NU) (Nat.size (VU M n)) + Kstep k b₀ M n e + KstepL k b₀ M n e

open Classical in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **FB′'s switching step on the machine.** -/
theorem impl_stepP (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) (hπ : π ∈ D.pairings) {lp J : ℕ}
    (hst : D.fbpSystem.stratum π = some (lp, J)) (hLc : lp ≤ D.capL) (hJc : J ≤ D.capJ) :
    Impl (stepPRS.den k b₀ (stE D π)) (D.fbpSystem.body π) (Sum.elim (stE D) (stOut D)) (KstepP k b₀ D.M n e) e := by
  obtain ⟨hst0, hlp, hJ⟩ := DegSeq.fbp_stratum_iff.1 hst
  have hJV : J ≤ VU D.M n := by
    rw [← hJ]; exact (doubles_le D π).trans ((sq_le_VT D.M n).trans (VT_le_VU D.M n))
  have hLV : lp ≤ VU D.M n := by
    obtain ⟨e1, -, -⟩ := (fbp_strat_iff D π lp J).2 hst
    have hlc : LCo D.M (arr (D.M + 1) (D.pext π) D.M) (arr (n + 1) D.ownN D.M) n ≤ D.M := Nat.count_le _
    rw [← e1]; exact le_VU (m := D.M) (nv := n) (by omega)
  have hA := run_phLA_D D π hst
  have hW := msz_stJL D π hJV hLV
  have hc : ((condC k b₀ (eeq (ev (X 24)) (ec 0) : RM.LE NU) (stJL D π J lp) +
      2 * opc k (bitsE b₀ (eeq (ev (X 24)) (ec 0) : RM.LE NU) (stJL D π J lp)) : ℕ) : ℝ≥0∞) ≤
      (Kcond k b₀ (eeq (ev (X 24)) (ec 0) : RM.LE NU) (Nat.size (VU D.M n)) : ℕ) := by
    exact_mod_cast cond_cost_le k b₀ _ (by decide) hW
  have hite : Impl ((RS.ite (eeq (ev (X 24)) (ec 0)) (.ite (eeq (ev (X 0)) (ec 0)) (.det phOK) stepCnt) stepL).den k b₀
      (stJL D π J lp)) (D.fbpSystem.body π) (Sum.elim (stE D) (stOut D))
      ((Kstep k b₀ D.M n e + KstepL k b₀ D.M n e + Kcond k b₀ (eeq (ev (X 24)) (ec 0) : RM.LE NU) (Nat.size (VU D.M n))
        : ℕ) : ℝ≥0∞) e := by
    by_cases hl : lp = 0
    · subst hl
      have hstF : D.fbSystem.stratum π = some J := (fb_fbp_stratum D π J).2 hst
      have hJ' := Impl.congr_q (impl_stepJ D π k b₀ he hπ hstF hJc) (fbp_body_loopfree D hπ hstF).symm
      rw [stJL_zero] at hc ⊢
      refine (Impl.ite_pos (c := eeq (ev (X 24)) (ec 0)) (q := stepL) (σ := stJ D π J)
        (by unfold stJ; usimp; decide) hJ' hc).mono ?_
      have : Kstep k b₀ D.M n e - detK k b₀ (50000 * (D.M + n + 1) ^ 4) (Nat.size (VU D.M n)) 5 phA.nnm +
          Kcond k b₀ (eeq (ev (X 24)) (ec 0) : RM.LE NU) (Nat.size (VU D.M n)) ≤
          Kstep k b₀ D.M n e + KstepL k b₀ D.M n e + Kcond k b₀ (eeq (ev (X 24)) (ec 0) : RM.LE NU)
            (Nat.size (VU D.M n)) := by omega
      exact_mod_cast this
    · have hL := impl_stepL D k b₀ he hπ hst (by omega) hLc hJc hJV hLV
      refine (Impl.ite_neg (c := eeq (ev (X 24)) (ec 0)) (p := .ite (eeq (ev (X 0)) (ec 0)) (.det phOK) stepCnt)
        (σ := stJL D π J lp) (by unfold stJL; usimp; simp [hl]) hL hc).mono ?_
      have : KstepL k b₀ D.M n e + Kcond k b₀ (eeq (ev (X 24)) (ec 0) : RM.LE NU) (Nat.size (VU D.M n)) ≤
          Kstep k b₀ D.M n e + KstepL k b₀ D.M n e + Kcond k b₀ (eeq (ev (X 24)) (ec 0) : RM.LE NU)
            (Nat.size (VU D.M n)) := by omega
      exact_mod_cast this
  have h := Impl.pt_bind (k := (RS.ite (eeq (ev (X 24)) (ec 0)) (.ite (eeq (ev (X 0)) (ec 0)) (.det phOK) stepCnt)
      stepL).den k b₀)
    (RS.det_point k b₀ phLA _) (RS.cost_det_run hA 5 phLA_mc (msz_stE D π) k b₀) (by rw [hA.exec]; exact hite)
  refine (show Impl (stepPRS.den k b₀ _) _ _ _ _ from h).mono (le_of_eq ?_)
  unfold KstepP
  push_cast
  ring

end Step

end

end FullParams

end RegularSampling
