/-
  M5, switching samplers: the machine's coin is FB's continuation coin — `b̲` is `blo` from the current stratum to the
  re-paired pairing's, and `b` is `bcount` (at least one, and at least `b̲`).
-/
import RegularSampling.Full.FBStepDec

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

variable {n : ℕ} (D : DegSeq n)

theorem bloN_eq (j : ℕ) : bloN D.M D.M2 D.maxDeg D.sumSq j = D.bloD j := by
  unfold bloN DegSeq.bloD
  have h1 : ((D.M2 : ℤ) ^ 2) = ((D.M2 * D.M2 : ℕ) : ℤ) := by push_cast; ring
  have h2 : (3 * D.M * D.maxDeg ^ 4 : ℤ) = ((3 * D.M * (D.maxDeg * D.maxDeg * (D.maxDeg * D.maxDeg)) : ℕ) : ℤ) := by
    push_cast; ring
  have h3 : (4 * D.M * D.maxDeg ^ 3 : ℤ) = ((4 * D.M * (D.maxDeg * D.maxDeg * D.maxDeg) : ℕ) : ℤ) := by
    push_cast; ring
  have h4 : (24 * j * D.maxDeg * D.M2 : ℤ) = ((24 * j * D.maxDeg * D.M2 : ℕ) : ℤ) := by push_cast; ring
  rw [h1, h2, h3, h4]
  omega

/-- **The coin's numerator is `blo`.** -/
theorem blV_eq (π' : D.Pairing) (J : ℕ) :
    blV D.M (D.pext π') (OWD D) n J D.M2 D.maxDeg D.sumSq = D.fbSystem.blo (some J) (D.fbSystem.stratum π') := by
  unfold blV OWD
  rw [LCo_eq D π', BADo_eq D π', DBLo_eq D π', DegSeq.fb_stratum_eq, bloN_eq]
  by_cases h : D.loopC π' / 2 = 0 ∧ D.badC π' = 0
  · rw [if_pos h]
    simp only [h.1, h.2, decide_true, Bool.toNat_true, one_mul]
    show _ = if D.dblC π' + 1 = J then D.bloD (D.dblC π') else 0
    by_cases hj : D.dblC π' + 1 = J <;> simp [hj]
  · rw [if_neg h]
    show _ = 0
    by_cases h1 : D.loopC π' / 2 = 0
    · have h2 : ¬ D.badC π' = 0 := fun h2 => h ⟨h1, h2⟩
      simp [h2]
    · simp [h1]

/-- **The coin's denominator is `bcount`.** -/
theorem bcN_eq {π' : D.Pairing} (hπ' : π' ∈ D.pairings) (J : ℕ) :
    bcN D.M (D.pext π') (OWD D) n J = D.fbSystem.bcount (some J) π' := by
  rw [bcount_eq_count D hπ' J]; rfl

open Classical in
/-- A switching's own slot counts towards `b`. -/
theorem bcount_pos {π π' : D.Pairing} (hπ : π ∈ D.pairings) {z : D.DSlot} (hz : z ∈ D.dslots π)
    (hmv : D.dmove π z = some π') : 0 < D.fbSystem.bcount (D.fbSystem.stratum π) π' := by
  unfold SwitchSystem.bcount
  refine Finset.card_pos.2 ⟨⟨π, z⟩, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_sigma, true_and]
  exact ⟨⟨hπ, hz⟩, hmv⟩

/-- `b̲ ≤ b` (Lemma FB-B). -/
theorem blo_le_bcount {π' : D.Pairing} (hπ' : π' ∈ D.pairings) {J : ℕ} (hJ : J ≤ D.capJ) (hJ0 : J ≠ 0) :
    D.fbSystem.blo (some J) (D.fbSystem.stratum π') ≤ D.fbSystem.bcount (some J) π' := by
  by_cases hs : D.fbSystem.stratum π' ∈ D.fbSystem.strata
  · refine D.fb_blo π' hπ' hs (some J) ?_ ?_
    · simp only [DegSeq.fbSystem, Finset.mem_image, Finset.mem_range]; exact ⟨J, by omega, rfl⟩
    · simp [DegSeq.fbSystem, hJ0]
  · have : D.fbSystem.blo (some J) (D.fbSystem.stratum π') = 0 := by
      rcases h : D.fbSystem.stratum π' with _ | j'
      · simp [DegSeq.fbSystem]
      · rw [h] at hs
        show (if j' + 1 = J then D.bloD j' else 0) = 0
        rw [if_neg]
        intro hj
        apply hs
        simp only [DegSeq.fbSystem, Finset.mem_image, Finset.mem_range]
        exact ⟨j', by omega, rfl⟩
    rw [this]; exact Nat.zero_le _

theorem phRep_mc : phRep.mc ≤ 5 := by decide

/-- The state before re-pairing. -/
def stRep (π : D.Pairing) (J C : ℕ) (z : D.DSlot) (v : ℕ) : Fin NU → ℕ :=
  uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) n 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (D.M ^ 4) C 0 1 (z.1 : ℕ) (z.2.1 : ℕ) (z.2.2.1 : ℕ) (z.2.2.2 : ℕ) 0 0 0 0 0 0 0 0 0 0 0 0 v 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0)

/-- The re-pairing's cost. -/
def Krep (k b₀ M n : ℕ) : ℕ :=
  detK k b₀ (12 + M ^ 4 * ((60 + 50000 * (M + n + 1) ^ 4) + 80) + 100000 * (M + n + 1) ^ 4) (Nat.size (VU M n)) 5 phRep.nnm

theorem repair_dList_mem {π : D.Pairing} (hπ : π ∈ D.pairings) {z : D.DSlot} (hnd : (DegSeq.pairPoints (dList D π z)).Nodup) :
    D.repair π (dList D π z) ∈ D.pairings := by
  have hinv := fun p => (DegSeq.mem_pairings.1 hπ p).1
  refine D.repair_mem_pairings hπ _ hnd (fun p hp => ?_)
  rw [pairPoints_dList] at hp ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hinv]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **A valid switching**: re-pair, then FB's continuation coin. -/
theorem impl_valid (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) {π : D.Pairing} (hπ : π ∈ D.pairings) {J : ℕ}
    (hst : D.fbSystem.stratum π = some J) (hJc : J ≤ D.capJ) (hJ0 : J ≠ 0) (hJV : J ≤ VU D.M n) (C v : ℕ)
    (hC : C ≤ VU D.M n) (hv : v ≤ VU D.M n) {z : D.DSlot} (hz : z ∈ D.dslots π) (hval : D.dvalid π z) :
    Impl ((RS.seq (.det phRep) (.seq (bernRS.rename kmap) (.det phDec))).den k b₀ (stRep D π J C z v))
      (Rand.bind (Rand.bernoulli ((D.fbSystem.blo (D.fbSystem.stratum π)
          (D.fbSystem.stratum (D.repair π (dList D π z))) : ℚ) /
          D.fbSystem.bcount (D.fbSystem.stratum π) (D.repair π (dList D π z))))
        fun c => Rand.pure (if c then Sum.inl (D.repair π (dList D π z)) else Sum.inr none))
      (Sum.elim (stE D) (stOut D))
      (24 * KR k (max b₀ (mszOut kmap (stCoin D (D.repair π (dList D π z)) J
          (blV D.M (D.pext (D.repair π (dList D π z))) (OWD D) n J D.M2 D.maxDeg D.sumSq)
          (bcN D.M (D.pext (D.repair π (dList D π z))) (OWD D) n J)))) *
        (4 * ((Nat.size (bcN D.M (D.pext (D.repair π (dList D π z))) (OWD D) n J) + 1 : ℕ) : ℝ≥0∞) ^ e + 1) +
        Kdec k b₀ D.M n + Krep k b₀ D.M n) e := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  have hm : D.M + n + 8 ≤ VU D.M n := le_VU le_rfl
  have hm4 : D.M ^ 4 ≤ VU D.M n := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU D.M n (by norm_num))
  have how := OWD_le D
  have how' := (VT_le_VU D.M n).trans' how
  have hf := pext_lt' D π
  have hf1 : ∀ s < D.M, D.pext π s < D.M + 1 := fun s hs => by have := hf s hs; omega
  have hFV := arr_le_VU (nv := n) hf1
  have hnd := nodup_of_valid D hπ hz hval
  have hπ' := repair_dList_mem D hπ hnd
  have hh := pext_repair D π z hnd
  have z1 := z.1.2; have z3 := z.2.1.2; have z5 := z.2.2.1.2; have z7 := z.2.2.2.2
  have hrun : LS.Run phRep (stRep D π J C z v) (stCoin D (D.repair π (dList D π z)) J
      (blV D.M (D.pext (D.repair π (dList D π z))) (OWD D) n J D.M2 D.maxDeg D.sumSq)
      (bcN D.M (D.pext (D.repair π (dList D π z))) (OWD D) n J))
      (12 + D.M ^ 4 * ((60 + 50000 * (D.M + n + 1) ^ 4) + 80) + 100000 * (D.M + n + 1) ^ 4) (Nat.size (VU D.M n)) :=
    run_phRep (m := D.M) (ow := OWD D) (nv := n) (m2 := D.M2) (dl := D.maxDeg) (sq := D.sumSq) (J := J)
    (C := C) (a := z.1) (b := z.2.1) (c := z.2.2.1) (d := z.2.2.2) (v := v) (D.pext π) (D.pext (D.repair π (dList D π z)))
    hf how hm2 hdl hsq hJV hC hm2sq z1 z3 z5 z7 hv hh
  have hBC : 0 < bcN D.M (D.pext (D.repair π (dList D π z))) (OWD D) n J := by
    rw [bcN_eq D hπ' J, ← hst]
    exact bcount_pos D hπ hz (by unfold DegSeq.dmove; rw [if_pos hval]; rfl)
  have hBL : blV D.M (D.pext (D.repair π (dList D π z))) (OWD D) n J D.M2 D.maxDeg D.sumSq ≤
      bcN D.M (D.pext (D.repair π (dList D π z))) (OWD D) n J := by
    rw [blV_eq, bcN_eq D hπ' J]; exact blo_le_bcount D hπ' hJc hJ0
  have hBLV := (blV_le D.M (D.pext (D.repair π (dList D π z))) (OWD D) n J D.M2 D.maxDeg D.sumSq).trans hm2sq
  have hBCV := (bcN_le D.M (D.pext (D.repair π (dList D π z))) (OWD D) n J).trans hm4
  have hdec := impl_dec D (D.repair π (dList D π z)) J _ _ k b₀ he hBC hBL hJV hBLV hBCV
  rw [show ((blV D.M (D.pext (D.repair π (dList D π z))) (OWD D) n J D.M2 D.maxDeg D.sumSq : ℕ) : ℚ) /
      (bcN D.M (D.pext (D.repair π (dList D π z))) (OWD D) n J : ℕ) =
      (D.fbSystem.blo (D.fbSystem.stratum π) (D.fbSystem.stratum (D.repair π (dList D π z))) : ℚ) /
        D.fbSystem.bcount (D.fbSystem.stratum π) (D.repair π (dList D π z)) by
    rw [blV_eq, bcN_eq D hπ' J, hst]] at hdec
  have hσ : msz (stRep D π J C z v) ≤ Nat.size (VU D.M n) := by unfold stRep; utac
  exact Impl.pt_bind (RS.det_point k b₀ phRep (stRep D π J C z v)) (RS.cost_det_run hrun 5 phRep_mc hσ k b₀)
    (by rw [hrun.exec]; exact hdec)

end

end FullParams

end RegularSampling
