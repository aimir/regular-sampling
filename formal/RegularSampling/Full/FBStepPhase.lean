/-
  M5, switching samplers: the deterministic phases of FB's switching step, as runs on the step registers.
  `phA` computes the current doubles; `phOK` exits with the pairing; `phCnt` counts the slots; `phU` hands the count to
  the uniform index; `phFwd` selects the indexed slot, decodes it and tests validity; `phRep` re-pairs and computes
  `b̲` and `b` for the coin; `phDec` continues or fails on the coin; `phFail`, `phInv` fail.
-/
import RegularSampling.Full.FBStepMath

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp

noncomputable section

/-- `b̲_D(j)` in truncated arithmetic. -/
def bloN (m M2 DL SQ j : ℕ) : ℕ :=
  M2 * M2 - SQ - 3 * m * (DL * DL * (DL * DL)) - 4 * m * (DL * DL * DL) - 24 * j * DL * M2

/-- The coin's numerator: `b̲` from stratum `J` to the stratum of `g`. -/
def blV (m : ℕ) (g : ℕ → ℕ) (ow nv J M2 DL SQ : ℕ) : ℕ :=
  (decide (LCo m (arr (m + 1) g m) ow nv / 2 = 0)).toNat * (decide (BADo m (arr (m + 1) g m) ow nv = 0)).toNat *
    (decide (DBLo m (arr (m + 1) g m) ow nv + 1 = J)).toNat * bloN m M2 DL SQ (DBLo m (arr (m + 1) g m) ow nv)

theorem blV_le (m : ℕ) (g : ℕ → ℕ) (ow nv J M2 DL SQ : ℕ) : blV m g ow nv J M2 DL SQ ≤ M2 * M2 := by
  unfold blV bloN
  have h1 := Bool.toNat_le (decide (LCo m (arr (m + 1) g m) ow nv / 2 = 0))
  have h2 := Bool.toNat_le (decide (BADo m (arr (m + 1) g m) ow nv = 0))
  have h3 := Bool.toNat_le (decide (DBLo m (arr (m + 1) g m) ow nv + 1 = J))
  have h4 : (decide (LCo m (arr (m + 1) g m) ow nv / 2 = 0)).toNat * (decide (BADo m (arr (m + 1) g m) ow nv = 0)).toNat *
      (decide (DBLo m (arr (m + 1) g m) ow nv + 1 = J)).toNat ≤ 1 :=
    nat_mul_le_one (nat_mul_le_one h1 h2) h3
  calc _ ≤ 1 * (M2 * M2 - SQ - 3 * m * (DL * DL * (DL * DL)) - 4 * m * (DL * DL * DL) -
        24 * DBLo m (arr (m + 1) g m) ow nv * DL * M2) := Nat.mul_le_mul_right _ h4
    _ ≤ M2 * M2 := by omega

/-- The slot count. -/
def slotCnt (m : ℕ) (f : ℕ → ℕ) (ow nv : ℕ) : ℕ := Nat.count (fun t => slotPr m f ow nv t = true) (m ^ 4)

/-- FB's `b` on the machine. -/
def bcN (m : ℕ) (g : ℕ → ℕ) (ow nv J : ℕ) : ℕ := Nat.count (fun t => dinvPr m g ow nv J t = true) (m ^ 4)

/-- The selected slot code. -/
def selC (m : ℕ) (f : ℕ → ℕ) (ow nv r : ℕ) : ℕ := scSel (slotPr m f ow nv) r (m ^ 4)

theorem slotCnt_le (m : ℕ) (f : ℕ → ℕ) (ow nv : ℕ) : slotCnt m f ow nv ≤ m ^ 4 := Nat.count_le _
theorem bcN_le (m : ℕ) (g : ℕ → ℕ) (ow nv J : ℕ) : bcN m g ow nv J ≤ m ^ 4 := Nat.count_le _
theorem selC_le (m : ℕ) (f : ℕ → ℕ) (ow nv r : ℕ) : selC m f ow nv r ≤ m ^ 4 := scSel_le _ _ _

/-- The current doubles `jj :=` the stratum count. -/
def phA : LS NU :=
  .seq (stratL.rename L) (.seq (.assign (X 0) (ev (L 8))) (.seq (.assign (L 6) (ec 0)) (.seq (.assign (L 7) (ec 0)) (.assign (L 8) (ec 0)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_phA {m ow nv m2 dl sq : ℕ} (f : ℕ → ℕ) (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hm2 : m2 ≤ VU m nv) (hdl : dl ≤ VU m nv) (hsq : sq ≤ VU m nv) :
    LS.Run phA (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (DBLo m (arr (m + 1) f m) ow nv) (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (50000 * (m + nv + 1) ^ 4) (Nat.size (VU m nv)) := by
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hm4 : m ^ 4 ≤ VU m nv := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU m nv (by norm_num))
  have hVV := VT_le_VU m nv
  have how' := hVV.trans' how
  have hnn : nv * nv ≤ VU m nv := (sq_le_VT m nv).trans hVV
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hFV := arr_le_VU (nv := nv) hf1
  have hFT := arr_le_VT (nv := nv) hf1
  have hlc : LCo m (arr (m + 1) f m) ow nv ≤ m := Nat.count_le _
  have hbad : BADo m (arr (m + 1) f m) ow nv ≤ nv * nv := Nat.count_le _
  have hdbl : DBLo m (arr (m + 1) f m) ow nv ≤ nv * nv := Nat.count_le _
  have c1 := ((run_stratL (m := m) (pa := arr (m + 1) f m) (ow := ow) (nv := nv) hFT how).mono le_rfl (Nat.size_le_size hVV)).liftL
    (x := xS 0 (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0) (by xtac)
  have c2 := (LS.Run.assign (a := NU) (X 0) (ev (L 8)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv (LCo m (arr (m + 1) f m) ow nv) (BADo m (arr (m + 1) f m) ow nv) (DBLo m (arr (m + 1) f m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv (LCo m (arr (m + 1) f m) ow nv) (BADo m (arr (m + 1) f m) ow nv) (DBLo m (arr (m + 1) f m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (DBLo m (arr (m + 1) f m) ow nv) (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c2 := c2.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.assign (a := NU) (L 6) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv (LCo m (arr (m + 1) f m) ow nv) (BADo m (arr (m + 1) f m) ow nv) (DBLo m (arr (m + 1) f m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (DBLo m (arr (m + 1) f m) ow nv) (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 (BADo m (arr (m + 1) f m) ow nv) (DBLo m (arr (m + 1) f m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (DBLo m (arr (m + 1) f m) ow nv) (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c3 := c3.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := (LS.Run.assign (a := NU) (L 7) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 (BADo m (arr (m + 1) f m) ow nv) (DBLo m (arr (m + 1) f m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (DBLo m (arr (m + 1) f m) ow nv) (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 (DBLo m (arr (m + 1) f m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (DBLo m (arr (m + 1) f m) ow nv) (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c4 := c4.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c5 := (LS.Run.assign (a := NU) (L 8) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 (DBLo m (arr (m + 1) f m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (DBLo m (arr (m + 1) f m) ow nv) (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (DBLo m (arr (m + 1) f m) ow nv) (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c5 := c5.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5))))).mono ?_ le_rfl
  have hQ := quad_le_Q m nv
  clear * - hQ
  omega

/-- Exit with the pairing. -/
def phOK : LS NU :=
  .seq (.assign (X 4) (ec 0)) (.seq (.assign (X 21) (ec 1)) (.assign (X 0) (ec 0)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_phOK {m ow nv m2 dl sq J : ℕ} (f : ℕ → ℕ) (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hm2 : m2 ≤ VU m nv) (hdl : dl ≤ VU m nv) (hsq : sq ≤ VU m nv) (hJ : J ≤ VU m nv) :
    LS.Run phOK (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (3000) (Nat.size (VU m nv)) := by
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hm4 : m ^ 4 ≤ VU m nv := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU m nv (by norm_num))
  have hVV := VT_le_VU m nv
  have how' := hVV.trans' how
  have hnn : nv * nv ≤ VU m nv := (sq_le_VT m nv).trans hVV
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hFV := arr_le_VU (nv := nv) hf1
  have hFT := arr_le_VT (nv := nv) hf1

  have c1 := (LS.Run.assign (a := NU) (X 4) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c1 := c1.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.assign (a := NU) (X 21) (ec 1) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c2 := c2.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.assign (a := NU) (X 0) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c3 := c3.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  refine (c1.seq (c2.seq (c3))).mono ?_ le_rfl
  have hQ := quad_le_Q m nv
  clear * - hQ
  omega

/-- `cc :=` the number of slots. -/
def phCnt : LS NU :=
  .seq (scanL slotS (X 26) (X 27) (X 28) (X 29) (X 30) (X 1)) (.seq (.assign (X 2) (ev (X 27))) (.seq (.assign (X 26) (ec 0)) (.seq (.assign (X 27) (ec 0)) (.assign (X 29) (ec 0)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_phCnt {m ow nv m2 dl sq J : ℕ} (f : ℕ → ℕ) (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hm2 : m2 ≤ VU m nv) (hdl : dl ≤ VU m nv) (hsq : sq ≤ VU m nv) (hJ : J ≤ VU m nv) :
    LS.Run phCnt (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) (slotCnt m f ow nv) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (12 + m ^ 4 * ((60 + (144 * m + 216 + (200 + (12 + m * (36 * m + 200) + 100)) + 36) + 6000) + 80) + 4000) (Nat.size (VU m nv)) := by
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hm4 : m ^ 4 ≤ VU m nv := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU m nv (by norm_num))
  have hVV := VT_le_VU m nv
  have how' := hVV.trans' how
  have hnn : nv * nv ≤ VU m nv := (sq_le_VT m nv).trans hVV
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hFV := arr_le_VU (nv := nv) hf1
  have hFT := arr_le_VT (nv := nv) hf1
  have hsc := slotCnt_le m f ow nv
  have hsc' : Nat.count (fun t => slotPr m f ow nv t = true) (m ^ 4) ≤ m ^ 4 := Nat.count_le _
  have hsl := scSel_le (slotPr m f ow nv) 0 (m ^ 4)
  have c1 := run_slotScan (m := m) (ow := ow) (nv := nv) (r := 0) (jj := J) (cc := 0) (rr := 0) (zz := 1) (px := 0) (ps := 0) (bl := 0) (bc := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := 0) (k1 := 0) (k2 := 0) (k3 := 0) (k4 := 0) (k5 := 0) (k6 := 0) (k7 := 0) (k8 := 0) f hf how (by omega)
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have c2 := (LS.Run.assign (a := NU) (X 2) (ev (X 27)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (m ^ 4) (Nat.count (fun t => slotPr m f ow nv t = true) (m ^ 4)) 0 (scSel (slotPr m f ow nv) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) (slotCnt m f ow nv) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (m ^ 4) (Nat.count (fun t => slotPr m f ow nv t = true) (m ^ 4)) 0 (scSel (slotPr m f ow nv) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c2 := c2.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.assign (a := NU) (X 26) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) (slotCnt m f ow nv) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (m ^ 4) (Nat.count (fun t => slotPr m f ow nv t = true) (m ^ 4)) 0 (scSel (slotPr m f ow nv) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) (slotCnt m f ow nv) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (Nat.count (fun t => slotPr m f ow nv t = true) (m ^ 4)) 0 (scSel (slotPr m f ow nv) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c3 := c3.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := (LS.Run.assign (a := NU) (X 27) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) (slotCnt m f ow nv) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (Nat.count (fun t => slotPr m f ow nv t = true) (m ^ 4)) 0 (scSel (slotPr m f ow nv) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) (slotCnt m f ow nv) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (scSel (slotPr m f ow nv) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c4 := c4.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c5 := (LS.Run.assign (a := NU) (X 29) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) (slotCnt m f ow nv) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (scSel (slotPr m f ow nv) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) (slotCnt m f ow nv) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c5 := c5.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5))))).mono ?_ le_rfl
  have hQ := quad_le_Q m nv
  clear * - hQ
  omega

/-- Fail: clear the pairing. -/
def phFail : LS NU :=
  .seq (.assign (X 4) (ec 0)) (.seq (.assign (L 2) (ec 0)) (.seq (.assign (X 0) (ec 0)) (.assign (X 2) (ec 0))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_phFail {m ow nv m2 dl sq J C : ℕ} (f : ℕ → ℕ) (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hm2 : m2 ≤ VU m nv) (hdl : dl ≤ VU m nv) (hsq : sq ≤ VU m nv) (hJ : J ≤ VU m nv) (hC : C ≤ VU m nv) :
    LS.Run phFail (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (uS (tS m (m + 1) 0 ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (4000) (Nat.size (VU m nv)) := by
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hm4 : m ^ 4 ≤ VU m nv := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU m nv (by norm_num))
  have hVV := VT_le_VU m nv
  have how' := hVV.trans' how
  have hnn : nv * nv ≤ VU m nv := (sq_le_VT m nv).trans hVV
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hFV := arr_le_VU (nv := nv) hf1
  have hFT := arr_le_VT (nv := nv) hf1

  have c1 := (LS.Run.assign (a := NU) (X 4) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c1 := c1.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.assign (a := NU) (L 2) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) 0 ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c2 := c2.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.assign (a := NU) (X 0) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) 0 ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) 0 ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) C 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c3 := c3.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := (LS.Run.assign (a := NU) (X 2) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) 0 ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) C 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) 0 ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c4 := c4.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  refine (c1.seq (c2.seq (c3.seq (c4)))).mono ?_ le_rfl
  have hQ := quad_le_Q m nv
  clear * - hQ
  omega

/-- The uniform index's range `k₁ := cc`. -/
def phU : LS NU :=
  .assign (X 36) (ev (X 2))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_phU {m ow nv m2 dl sq J C : ℕ} (f : ℕ → ℕ) (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hm2 : m2 ≤ VU m nv) (hdl : dl ≤ VU m nv) (hsq : sq ≤ VU m nv) (hJ : J ≤ VU m nv) (hC : C ≤ VU m nv) :
    LS.Run phU (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 C 0 0 0 0 0 0 0))
      (1000) (Nat.size (VU m nv)) := by
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hm4 : m ^ 4 ≤ VU m nv := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU m nv (by norm_num))
  have hVV := VT_le_VU m nv
  have how' := hVV.trans' how
  have hnn : nv * nv ≤ VU m nv := (sq_le_VT m nv).trans hVV
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hFV := arr_le_VU (nv := nv) hf1
  have hFT := arr_le_VT (nv := nv) hf1

  have c1 := (LS.Run.assign (a := NU) (X 36) (ev (X 2)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 C 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c1 := c1.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  refine (c1).mono ?_ le_rfl
  have hQ := quad_le_Q m nv
  clear * - hQ
  omega

/-- Select the `r`-th slot, decode it, and test its validity into `fl`. -/
def phFwd : LS NU :=
  .seq (.assign (X 28) (ev (X 38))) (.seq (.assign (X 36) (ec 0)) (.seq (.assign (X 38) (ec 0)) (.seq (scanL slotS (X 26) (X 27) (X 28) (X 29) (X 30) (X 1)) (.seq (.assign (X 26) (ev (X 29))) (.seq (.assign (X 27) (ec 0)) (.seq (.assign (X 29) (ec 0)) (.seq (.assign (X 28) (ec 0)) (.seq (decL) (.seq (.assign (X 26) (ec 0)) (validP))))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_phFwd {m ow nv m2 dl sq J C r : ℕ} (f : ℕ → ℕ) (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hm2 : m2 ≤ VU m nv) (hdl : dl ≤ VU m nv) (hsq : sq ≤ VU m nv) (hJ : J ≤ VU m nv) (hC : C ≤ VU m nv) (hr : r ≤ VU m nv) (hC0 : 0 < slotCnt m f ow nv) :
    LS.Run phFwd (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 C 0 r 0 0 0 0 0))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 (dA m (selC m f ow nv r)) (dB m (selC m f ow nv r)) (dC m (selC m f ow nv r)) (dD m (selC m f ow nv r)) 0 0 0 0 0 0 0 0 0 0 0 0 (validV m (arr (m + 1) f m) ow nv (rd ow (nv + 1) (dA m (selC m f ow nv r))) (rd ow (nv + 1) (f (dA m (selC m f ow nv r)))) (rd ow (nv + 1) (dC m (selC m f ow nv r))) (rd ow (nv + 1) (f (dC m (selC m f ow nv r)))) (rd ow (nv + 1) (dD m (selC m f ow nv r))) (rd ow (nv + 1) (f (dD m (selC m f ow nv r))))) 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (12 + m ^ 4 * ((60 + (144 * m + 216 + (200 + (12 + m * (36 * m + 200) + 100)) + 36) + 6000) + 80) + 60 + (144 * m + 216 + (400 + 6 * (12 + m * (36 * m + 200) + 100)) + 36) + 8000) (Nat.size (VU m nv)) := by
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hm4 : m ^ 4 ≤ VU m nv := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU m nv (by norm_num))
  have hVV := VT_le_VU m nv
  have how' := hVV.trans' how
  have hnn : nv * nv ≤ VU m nv := (sq_le_VT m nv).trans hVV
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hFV := arr_le_VU (nv := nv) hf1
  have hFT := arr_le_VT (nv := nv) hf1
  have hsc' : Nat.count (fun t => slotPr m f ow nv t = true) (m ^ 4) ≤ m ^ 4 := Nat.count_le _
  have hsl := selC_le m f ow nv r
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp [slotCnt] at hC0
    · exact h
  have pa' : dA m (selC m f ow nv r) < m := Nat.mod_lt _ hm0
  have pb' : dB m (selC m f ow nv r) < m := Nat.mod_lt _ hm0
  have pc' : dC m (selC m f ow nv r) < m := Nat.mod_lt _ hm0
  have pd' : dD m (selC m f ow nv r) < m := Nat.mod_lt _ hm0
  have hvv := validV_le m (arr (m + 1) f m) ow nv (rd ow (nv + 1) (dA m (selC m f ow nv r))) (rd ow (nv + 1) (f (dA m (selC m f ow nv r)))) (rd ow (nv + 1) (dC m (selC m f ow nv r))) (rd ow (nv + 1) (f (dC m (selC m f ow nv r)))) (rd ow (nv + 1) (dD m (selC m f ow nv r))) (rd ow (nv + 1) (f (dD m (selC m f ow nv r))))
  have c1 := (LS.Run.assign (a := NU) (X 28) (ev (X 38)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 C 0 r 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 r 0 0 0 m2 dl sq 0 C 0 r 0 0 0 0 0)) (by usimp <;> rfl)
  replace c1 := c1.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.assign (a := NU) (X 36) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 r 0 0 0 m2 dl sq 0 C 0 r 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 r 0 0 0 m2 dl sq 0 0 0 r 0 0 0 0 0)) (by usimp <;> rfl)
  replace c2 := c2.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.assign (a := NU) (X 38) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 r 0 0 0 m2 dl sq 0 0 0 r 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 r 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c3 := c3.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := run_slotScan (m := m) (ow := ow) (nv := nv) (r := r) (jj := J) (cc := C) (rr := 0) (zz := 1) (px := 0) (ps := 0) (bl := 0) (bc := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := 0) (k1 := 0) (k2 := 0) (k3 := 0) (k4 := 0) (k5 := 0) (k6 := 0) (k7 := 0) (k8 := 0) f hf how hr
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have c5 := (LS.Run.assign (a := NU) (X 26) (ev (X 29)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (m ^ 4) (Nat.count (fun t => slotPr m f ow nv t = true) (m ^ 4)) r (selC m f ow nv r) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (selC m f ow nv r) (Nat.count (fun t => slotPr m f ow nv t = true) (m ^ 4)) r (selC m f ow nv r) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c5 := c5.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := (LS.Run.assign (a := NU) (X 27) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (selC m f ow nv r) (Nat.count (fun t => slotPr m f ow nv t = true) (m ^ 4)) r (selC m f ow nv r) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (selC m f ow nv r) 0 r (selC m f ow nv r) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c6 := c6.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c7 := (LS.Run.assign (a := NU) (X 29) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (selC m f ow nv r) 0 r (selC m f ow nv r) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (selC m f ow nv r) 0 r 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c7 := c7.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c8 := (LS.Run.assign (a := NU) (X 28) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (selC m f ow nv r) 0 r 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (selC m f ow nv r) 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c8 := c8.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c9 := run_decL (m := m) (pa := arr (m + 1) f m) (ow := ow) (nv := nv) (t := selC m f ow nv r) (jj := J) (m4 := (m ^ 4)) (cc := C) (rr := 0) (zz := 1) (y1 := 0) (y3 := 0) (y5 := 0) (y7 := 0) (g1 := 0) (g3 := 0) (g5 := 0) (g7 := 0) (h1 := 0) (h3 := 0) (h5 := 0) (h7 := 0) (fl := 0) (px := 0) (ps := 0) (bl := 0) (bc := 0) (c3 := 0) (r3 := 0) (s3 := 0) (b3 := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := 0) (k1 := 0) (k2 := 0) (k3 := 0) (k4 := 0) (k5 := 0) (k6 := 0) (k7 := 0) (k8 := 0) hFT how (by omega)
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have c10 := (LS.Run.assign (a := NU) (X 26) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 (dA m (selC m f ow nv r)) (dB m (selC m f ow nv r)) (dC m (selC m f ow nv r)) (dD m (selC m f ow nv r)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (selC m f ow nv r) 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 (dA m (selC m f ow nv r)) (dB m (selC m f ow nv r)) (dC m (selC m f ow nv r)) (dD m (selC m f ow nv r)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c10 := c10.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c11 := run_validPA (m := m) (ow := ow) (nv := nv) (z1 := dA m (selC m f ow nv r)) (z3 := dB m (selC m f ow nv r)) (z5 := dC m (selC m f ow nv r)) (z7 := dD m (selC m f ow nv r)) (jj := J) (m4 := (m ^ 4)) (cc := C) (rr := 0) (zz := 1) (px := 0) (ps := 0) (bl := 0) (bc := 0) (i3 := 0) (c3 := 0) (r3 := 0) (s3 := 0) (b3 := 0) (tq := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := 0) (k1 := 0) (k2 := 0) (k3 := 0) (k4 := 0) (k5 := 0) (k6 := 0) (k7 := 0) (k8 := 0) f hf how pa' pb' pc' pd'
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9.seq (c10.seq (c11))))))))))).mono ?_ le_rfl
  have hQ := quad_le_Q m nv
  clear * - hQ
  omega

/-- Re-pair the selected slot into `pa`, then `bl := b̲` and `bc := b` for the coin `k₀ / k₁`. -/
def phRep : LS NU :=
  .seq (.assign (X 21) (ec 0)) (.seq (ptGets) (.seq (repCore) (.seq (ptClr) (.seq (.assign (X 5) (ec 0)) (.seq (.assign (X 6) (ec 0)) (.seq (.assign (X 7) (ec 0)) (.seq (.assign (X 8) (ec 0)) (.seq (.assign (L 2) (ev (X 22))) (.seq (.assign (X 22) (ec 0)) (.seq (stratL.rename L) (.seq (.assign (X 24) (emul (emul (emul (eeq (ediv (ev (L 6)) (ec 2)) (ec 0)) (eeq (ev (L 7)) (ec 0))) (eeq (eadd (ev (L 8)) (ec 1)) (ev (X 0)))) (esub (esub (esub (esub (emul (ev (X 32)) (ev (X 32))) (ev (X 34))) (emul (emul (ec 3) (ev (L 0))) (emul (emul (ev (X 33)) (ev (X 33))) (emul (ev (X 33)) (ev (X 33)))))) (emul (emul (ec 4) (ev (L 0))) (emul (emul (ev (X 33)) (ev (X 33))) (ev (X 33))))) (emul (emul (emul (ec 24) (ev (L 8))) (ev (X 33))) (ev (X 32)))))) (.seq (.assign (L 6) (ec 0)) (.seq (.assign (L 7) (ec 0)) (.seq (.assign (L 8) (ec 0)) (.seq (scanL dinvP (X 26) (X 27) (X 28) (X 29) (X 30) (X 1)) (.seq (.assign (X 25) (ev (X 27))) (.seq (.assign (X 26) (ec 0)) (.seq (.assign (X 27) (ec 0)) (.seq (.assign (X 29) (ec 0)) (.seq (.assign (X 2) (ec 0)) (.seq (.assign (X 35) (ev (X 24))) (.assign (X 36) (ev (X 25))))))))))))))))))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_phRep {m ow nv m2 dl sq J C a b c d v : ℕ} (f : ℕ → ℕ) (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hm2 : m2 ≤ VU m nv) (hdl : dl ≤ VU m nv) (hsq : sq ≤ VU m nv) (hJ : J ≤ VU m nv) (hC : C ≤ VU m nv) (hm2sq : m2 * m2 ≤ VU m nv) (pa' : a < m) (pb' : b < m) (pc' : c < m) (pd' : d < m) (hv : v ≤ VU m nv) :
    LS.Run phRep (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 a b c d 0 0 0 0 0 0 0 0 0 0 0 0 v 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) (bcN m (repF f a b c d) ow nv J) 0 0 0 0 0 0 m2 dl sq (blV m (repF f a b c d) ow nv J m2 dl sq) (bcN m (repF f a b c d) ow nv J) 0 0 0 0 0 0 0))
      (12 + m ^ 4 * ((60 + 50000 * (m + nv + 1) ^ 4) + 80) + 100000 * (m + nv + 1) ^ 4) (Nat.size (VU m nv)) := by
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hm4 : m ^ 4 ≤ VU m nv := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU m nv (by norm_num))
  have hVV := VT_le_VU m nv
  have how' := hVV.trans' how
  have hnn : nv * nv ≤ VU m nv := (sq_le_VT m nv).trans hVV
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hFV := arr_le_VU (nv := nv) hf1
  have hFT := arr_le_VT (nv := nv) hf1
  have hG := repF_lt hf pa' pb' pc' pd'
  have hG1 : ∀ s < m, (repF f a b c d) s < m + 1 := fun s hs => by have := hG s hs; omega
  have hGV := arr_le_VU (nv := nv) hG1
  have hGT := arr_le_VT (nv := nv) hG1
  have pfa := hf _ pa'; have pfb := hf _ pb'; have pfc := hf _ pc'; have pfd := hf _ pd'
  have ow1 : ∀ s, rd ow (nv + 1) s < nv + 1 := fun s => rd_lt _ _ _ (by omega)
  have oa := ow1 a; have ob := ow1 b; have oc := ow1 c; have od := ow1 d
  have ofa := ow1 (f a); have ofb := ow1 (f b); have ofc := ow1 (f c); have ofd := ow1 (f d)
  have hlc : LCo m (arr (m + 1) (repF f a b c d) m) ow nv ≤ m := Nat.count_le _
  have hbad : BADo m (arr (m + 1) (repF f a b c d) m) ow nv ≤ nv * nv := Nat.count_le _
  have hdbl : DBLo m (arr (m + 1) (repF f a b c d) m) ow nv ≤ nv * nv := Nat.count_le _
  have hbl := blV_le m (repF f a b c d) ow nv J m2 dl sq
  have hbc := bcN_le m (repF f a b c d) ow nv J
  have hbc' : Nat.count (fun t => dinvPr m (repF f a b c d) ow nv J t = true) (m ^ 4) ≤ m ^ 4 := Nat.count_le _
  have hsl := scSel_le (dinvPr m (repF f a b c d) ow nv J) 0 (m ^ 4)
  have c1 := (LS.Run.assign (a := NU) (X 21) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 a b c d 0 0 0 0 0 0 0 0 0 0 0 0 v 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 a b c d 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c1 := c1.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := run_ptGetsA (m := m) (ow := ow) (nv := nv) (z1 := a) (z3 := b) (z5 := c) (z7 := d) (fl := 0) (jj := J) (m4 := (m ^ 4)) (cc := C) (rr := 0) (zz := 1) (px := 0) (ps := 0) (bl := 0) (bc := 0) (i3 := 0) (c3 := 0) (r3 := 0) (s3 := 0) (b3 := 0) (tq := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := 0) (k1 := 0) (k2 := 0) (k3 := 0) (k4 := 0) (k5 := 0) (k6 := 0) (k7 := 0) (k8 := 0) f hf how pa' pb' pc' pd' (by omega)
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have c3 := (run_repCore (ow := ow) (nv := nv) f hf (xS J (m ^ 4) C 0 1 a b c d (f a) (f b) (f c) (f d) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) c) (rd ow (nv + 1) d) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (f c)) (rd ow (nv + 1) (f d)) 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0) hFT how (by xtac)
    (by usimp; omega) (by usimp; omega) (by usimp; omega) (by usimp; omega) (by usimp) (by usimp) (by usimp) (by usimp)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 a b c d (f a) (f b) (f c) (f d) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) c) (rd ow (nv + 1) d) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (f c)) (rd ow (nv + 1) (f d)) 0 (arr (m + 1) (repF f a b c d) m) 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp)
  have c4 := run_ptClr (m := m) (pa := arr (m + 1) f m) (ow := ow) (nv := nv) (jj := J) (m4 := (m ^ 4)) (cc := C) (rr := 0) (zz := 1) (z1 := a) (z3 := b) (z5 := c) (z7 := d) (y1 := (f a)) (y3 := (f b)) (y5 := (f c)) (y7 := (f d)) (g1 := (rd ow (nv + 1) a)) (g3 := (rd ow (nv + 1) b)) (g5 := (rd ow (nv + 1) c)) (g7 := (rd ow (nv + 1) d)) (h1 := (rd ow (nv + 1) (f a))) (h3 := (rd ow (nv + 1) (f b))) (h5 := (rd ow (nv + 1) (f c))) (h7 := (rd ow (nv + 1) (f d))) (fl := 0) (px := (arr (m + 1) (repF f a b c d) m)) (ps := 0) (bl := 0) (bc := 0) (i3 := 0) (c3 := 0) (r3 := 0) (s3 := 0) (b3 := 0) (tq := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := 0) (k1 := 0) (k2 := 0) (k3 := 0) (k4 := 0) (k5 := 0) (k6 := 0) (k7 := 0) (k8 := 0) hFT how
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have c5 := (LS.Run.assign (a := NU) (X 5) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 a b c d 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) (repF f a b c d) m) 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 b c d 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) (repF f a b c d) m) 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c5 := c5.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := (LS.Run.assign (a := NU) (X 6) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 b c d 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) (repF f a b c d) m) 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 c d 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) (repF f a b c d) m) 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c6 := c6.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c7 := (LS.Run.assign (a := NU) (X 7) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 c d 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) (repF f a b c d) m) 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 d 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) (repF f a b c d) m) 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c7 := c7.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c8 := (LS.Run.assign (a := NU) (X 8) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 d 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) (repF f a b c d) m) 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) (repF f a b c d) m) 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c8 := c8.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c9 := (LS.Run.assign (a := NU) (L 2) (ev (X 22)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) (repF f a b c d) m) 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) (repF f a b c d) m) 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c9 := c9.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c10 := (LS.Run.assign (a := NU) (X 22) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) (repF f a b c d) m) 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c10 := c10.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c11 := ((run_stratL (m := m) (pa := arr (m + 1) (repF f a b c d) m) (ow := ow) (nv := nv) hGT how).mono le_rfl (Nat.size_le_size hVV)).liftL
    (x := xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0) (by xtac)
  have c12 := (LS.Run.assign (a := NU) (X 24) (emul (emul (emul (eeq (ediv (ev (L 6)) (ec 2)) (ec 0)) (eeq (ev (L 7)) (ec 0))) (eeq (eadd (ev (L 8)) (ec 1)) (ev (X 0)))) (esub (esub (esub (esub (emul (ev (X 32)) (ev (X 32))) (ev (X 34))) (emul (emul (ec 3) (ev (L 0))) (emul (emul (ev (X 33)) (ev (X 33))) (emul (ev (X 33)) (ev (X 33)))))) (emul (emul (ec 4) (ev (L 0))) (emul (emul (ev (X 33)) (ev (X 33))) (ev (X 33))))) (emul (emul (emul (ec 24) (ev (L 8))) (ev (X 33))) (ev (X 32))))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv (LCo m (arr (m + 1) (repF f a b c d) m) ow nv) (BADo m (arr (m + 1) (repF f a b c d) m) ow nv) (DBLo m (arr (m + 1) (repF f a b c d) m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv (LCo m (arr (m + 1) (repF f a b c d) m) ow nv) (BADo m (arr (m + 1) (repF f a b c d) m) ow nv) (DBLo m (arr (m + 1) (repF f a b c d) m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c12 := c12.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c13 := (LS.Run.assign (a := NU) (L 6) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv (LCo m (arr (m + 1) (repF f a b c d) m) ow nv) (BADo m (arr (m + 1) (repF f a b c d) m) ow nv) (DBLo m (arr (m + 1) (repF f a b c d) m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 (BADo m (arr (m + 1) (repF f a b c d) m) ow nv) (DBLo m (arr (m + 1) (repF f a b c d) m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c13 := c13.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c14 := (LS.Run.assign (a := NU) (L 7) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 (BADo m (arr (m + 1) (repF f a b c d) m) ow nv) (DBLo m (arr (m + 1) (repF f a b c d) m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 0 (DBLo m (arr (m + 1) (repF f a b c d) m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c14 := c14.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c15 := (LS.Run.assign (a := NU) (L 8) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 0 (DBLo m (arr (m + 1) (repF f a b c d) m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c15 := c15.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c16 := run_invScan (m := m) (ow := ow) (nv := nv) (r := 0) (jj := J) (cc := C) (rr := 0) (zz := 1) (bl := (blV m (repF f a b c d) ow nv J m2 dl sq)) (bc := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := 0) (k1 := 0) (k2 := 0) (k3 := 0) (k4 := 0) (k5 := 0) (k6 := 0) (k7 := 0) (repF f a b c d) hG how (by omega)
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have c17 := (LS.Run.assign (a := NU) (X 25) (ev (X 27)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) 0 (m ^ 4) (Nat.count (fun t => dinvPr m (repF f a b c d) ow nv J t = true) (m ^ 4)) 0 (scSel (dinvPr m (repF f a b c d) ow nv J) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) (bcN m (repF f a b c d) ow nv J) (m ^ 4) (Nat.count (fun t => dinvPr m (repF f a b c d) ow nv J t = true) (m ^ 4)) 0 (scSel (dinvPr m (repF f a b c d) ow nv J) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c17 := c17.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c18 := (LS.Run.assign (a := NU) (X 26) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) (bcN m (repF f a b c d) ow nv J) (m ^ 4) (Nat.count (fun t => dinvPr m (repF f a b c d) ow nv J t = true) (m ^ 4)) 0 (scSel (dinvPr m (repF f a b c d) ow nv J) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) (bcN m (repF f a b c d) ow nv J) 0 (Nat.count (fun t => dinvPr m (repF f a b c d) ow nv J t = true) (m ^ 4)) 0 (scSel (dinvPr m (repF f a b c d) ow nv J) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c18 := c18.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c19 := (LS.Run.assign (a := NU) (X 27) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) (bcN m (repF f a b c d) ow nv J) 0 (Nat.count (fun t => dinvPr m (repF f a b c d) ow nv J t = true) (m ^ 4)) 0 (scSel (dinvPr m (repF f a b c d) ow nv J) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) (bcN m (repF f a b c d) ow nv J) 0 0 0 (scSel (dinvPr m (repF f a b c d) ow nv J) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c19 := c19.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c20 := (LS.Run.assign (a := NU) (X 29) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) (bcN m (repF f a b c d) ow nv J) 0 0 0 (scSel (dinvPr m (repF f a b c d) ow nv J) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) (bcN m (repF f a b c d) ow nv J) 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c20 := c20.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c21 := (LS.Run.assign (a := NU) (X 2) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) (bcN m (repF f a b c d) ow nv J) 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) (bcN m (repF f a b c d) ow nv J) 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c21 := c21.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c22 := (LS.Run.assign (a := NU) (X 35) (ev (X 24)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) (bcN m (repF f a b c d) ow nv J) 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) (bcN m (repF f a b c d) ow nv J) 0 0 0 0 0 0 m2 dl sq (blV m (repF f a b c d) ow nv J m2 dl sq) 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c22 := c22.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c23 := (LS.Run.assign (a := NU) (X 36) (ev (X 25)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) (bcN m (repF f a b c d) ow nv J) 0 0 0 0 0 0 m2 dl sq (blV m (repF f a b c d) ow nv J m2 dl sq) 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) (repF f a b c d) m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (blV m (repF f a b c d) ow nv J m2 dl sq) (bcN m (repF f a b c d) ow nv J) 0 0 0 0 0 0 m2 dl sq (blV m (repF f a b c d) ow nv J m2 dl sq) (bcN m (repF f a b c d) ow nv J) 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c23 := c23.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9.seq (c10.seq (c11.seq (c12.seq (c13.seq (c14.seq (c15.seq (c16.seq (c17.seq (c18.seq (c19.seq (c20.seq (c21.seq (c22.seq (c23))))))))))))))))))))))).mono ?_ le_rfl
  have hQ := quad_le_Q m nv
  clear * - hQ
  omega

/-- Continue with the re-paired pairing. -/
def phCont : LS NU :=
  .seq (.assign (X 35) (ec 0)) (.seq (.assign (X 36) (ec 0)) (.seq (.assign (X 38) (ec 0)) (.seq (.assign (X 24) (ec 0)) (.seq (.assign (X 25) (ec 0)) (.assign (X 0) (ec 0))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_phCont {m ow nv m2 dl sq J BL BC : ℕ} (g : ℕ → ℕ) (hg : ∀ s < m, g s < m) (how : ow ≤ VT m nv) (hm2 : m2 ≤ VU m nv) (hdl : dl ≤ VU m nv) (hsq : sq ≤ VU m nv) (hJ : J ≤ VU m nv) (hBL : BL ≤ VU m nv) (hBC : BC ≤ VU m nv) :
    LS.Run phCont (uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BL BC 0 0 0 0 0 0 m2 dl sq BL BC 0 1 0 0 0 0 0))
      (uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (10000) (Nat.size (VU m nv)) := by
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hm4 : m ^ 4 ≤ VU m nv := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU m nv (by norm_num))
  have hVV := VT_le_VU m nv
  have how' := hVV.trans' how
  have hnn : nv * nv ≤ VU m nv := (sq_le_VT m nv).trans hVV
  have hf1 : ∀ s < m, g s < m + 1 := fun s hs => by have := hg s hs; omega
  have hFV := arr_le_VU (nv := nv) hf1
  have hFT := arr_le_VT (nv := nv) hf1

  have c1 := (LS.Run.assign (a := NU) (X 35) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BL BC 0 0 0 0 0 0 m2 dl sq BL BC 0 1 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BL BC 0 0 0 0 0 0 m2 dl sq 0 BC 0 1 0 0 0 0 0)) (by usimp <;> rfl)
  replace c1 := c1.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.assign (a := NU) (X 36) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BL BC 0 0 0 0 0 0 m2 dl sq 0 BC 0 1 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BL BC 0 0 0 0 0 0 m2 dl sq 0 0 0 1 0 0 0 0 0)) (by usimp <;> rfl)
  replace c2 := c2.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.assign (a := NU) (X 38) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BL BC 0 0 0 0 0 0 m2 dl sq 0 0 0 1 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BL BC 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c3 := c3.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := (LS.Run.assign (a := NU) (X 24) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BL BC 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BC 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c4 := c4.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c5 := (LS.Run.assign (a := NU) (X 25) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BC 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c5 := c5.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := (LS.Run.assign (a := NU) (X 0) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c6 := c6.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6)))))).mono ?_ le_rfl
  have hQ := quad_le_Q m nv
  clear * - hQ
  omega

/-- Fail after the coin. -/
def phFailC : LS NU :=
  .seq (.assign (X 35) (ec 0)) (.seq (.assign (X 36) (ec 0)) (.seq (.assign (X 38) (ec 0)) (.seq (.assign (X 24) (ec 0)) (.seq (.assign (X 25) (ec 0)) (.seq (.assign (X 0) (ec 0)) (.seq (.assign (X 4) (ec 0)) (.assign (L 2) (ec 0))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_phFailC {m ow nv m2 dl sq J BL BC : ℕ} (g : ℕ → ℕ) (hg : ∀ s < m, g s < m) (how : ow ≤ VT m nv) (hm2 : m2 ≤ VU m nv) (hdl : dl ≤ VU m nv) (hsq : sq ≤ VU m nv) (hJ : J ≤ VU m nv) (hBL : BL ≤ VU m nv) (hBC : BC ≤ VU m nv) :
    LS.Run phFailC (uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BL BC 0 0 0 0 0 0 m2 dl sq BL BC 0 0 0 0 0 0 0))
      (uS (tS m (m + 1) 0 ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (10000) (Nat.size (VU m nv)) := by
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hm4 : m ^ 4 ≤ VU m nv := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU m nv (by norm_num))
  have hVV := VT_le_VU m nv
  have how' := hVV.trans' how
  have hnn : nv * nv ≤ VU m nv := (sq_le_VT m nv).trans hVV
  have hf1 : ∀ s < m, g s < m + 1 := fun s hs => by have := hg s hs; omega
  have hFV := arr_le_VU (nv := nv) hf1
  have hFT := arr_le_VT (nv := nv) hf1

  have c1 := (LS.Run.assign (a := NU) (X 35) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BL BC 0 0 0 0 0 0 m2 dl sq BL BC 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BL BC 0 0 0 0 0 0 m2 dl sq 0 BC 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c1 := c1.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.assign (a := NU) (X 36) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BL BC 0 0 0 0 0 0 m2 dl sq 0 BC 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BL BC 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c2 := c2.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.assign (a := NU) (X 38) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BL BC 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BL BC 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c3 := c3.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := (LS.Run.assign (a := NU) (X 24) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BL BC 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BC 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c4 := c4.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c5 := (LS.Run.assign (a := NU) (X 25) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BC 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c5 := c5.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := (LS.Run.assign (a := NU) (X 0) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c6 := c6.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c7 := (LS.Run.assign (a := NU) (X 4) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c7 := c7.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c8 := (LS.Run.assign (a := NU) (L 2) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) 0 ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c8 := c8.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8)))))))).mono ?_ le_rfl
  have hQ := quad_le_Q m nv
  clear * - hQ
  omega

/-- The coin's decision. -/
def phDec : LS NU := .ite (ev (X 38)) phCont phFailC

/-- Fail on an invalid slot. -/
def phInv : LS NU :=
  .seq (.assign (X 5) (ec 0)) (.seq (.assign (X 6) (ec 0)) (.seq (.assign (X 7) (ec 0)) (.seq (.assign (X 8) (ec 0)) (.seq (.assign (X 2) (ec 0)) (.seq (.assign (X 0) (ec 0)) (.seq (.assign (X 4) (ec 0)) (.assign (L 2) (ec 0))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_phInv {m ow nv m2 dl sq J C a b c d : ℕ} (f : ℕ → ℕ) (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hm2 : m2 ≤ VU m nv) (hdl : dl ≤ VU m nv) (hsq : sq ≤ VU m nv) (hJ : J ≤ VU m nv) (hC : C ≤ VU m nv) (pa' : a ≤ VU m nv) (pb' : b ≤ VU m nv) (pc' : c ≤ VU m nv) (pd' : d ≤ VU m nv) :
    LS.Run phInv (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 a b c d 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (uS (tS m (m + 1) 0 ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (10000) (Nat.size (VU m nv)) := by
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hm4 : m ^ 4 ≤ VU m nv := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU m nv (by norm_num))
  have hVV := VT_le_VU m nv
  have how' := hVV.trans' how
  have hnn : nv * nv ≤ VU m nv := (sq_le_VT m nv).trans hVV
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hFV := arr_le_VU (nv := nv) hf1
  have hFT := arr_le_VT (nv := nv) hf1

  have c1 := (LS.Run.assign (a := NU) (X 5) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 a b c d 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 b c d 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c1 := c1.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.assign (a := NU) (X 6) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 b c d 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 c d 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c2 := c2.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.assign (a := NU) (X 7) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 c d 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 d 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c3 := c3.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := (LS.Run.assign (a := NU) (X 8) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 d 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c4 := c4.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c5 := (LS.Run.assign (a := NU) (X 2) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c5 := c5.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := (LS.Run.assign (a := NU) (X 0) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c6 := c6.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c7 := (LS.Run.assign (a := NU) (X 4) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c7 := c7.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c8 := (LS.Run.assign (a := NU) (L 2) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) 0 ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c8 := c8.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8)))))))).mono ?_ le_rfl
  have hQ := quad_le_Q m nv
  clear * - hQ
  omega

end

end FullParams

end RegularSampling
