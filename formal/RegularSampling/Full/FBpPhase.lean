/-
  M5, switching samplers (FB′): the deterministic phases of FB′'s l-step, as runs on the step registers. `phLA`
  computes the doubles `jj` and the loops `bl`; `phLCnt` counts the l-slots; `phLU` hands the count to the uniform
  index; `phLFwd` selects the indexed l-slot, decodes it and tests l-validity; `phLRep` re-pairs, counts the inverse
  l-switchings into `bc` and puts `b̲_L(ℓ − 1, j)` into `bl`, laid out for FB's coin; `phLFail`, `phLInv` fail.
-/
import RegularSampling.Full.FBpBridge

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp

noncomputable section

/-- `b̲_L(ℓ', j)` in truncated arithmetic. -/
def bloLN (m M2 DL l j : ℕ) : ℕ :=
  M2 * m - l * (DL * DL) * m - 4 * j * m - 8 * j * DL * m - 6 * DL * M2 - 2 * l * M2 - 4 * j * M2 - 2 * (DL * DL) * M2

theorem bloLN_le (m M2 DL l j : ℕ) : bloLN m M2 DL l j ≤ M2 * m := by unfold bloLN; omega

/-- The l-slot count. -/
def lslotCnt (m : ℕ) (f : ℕ → ℕ) (ow nv : ℕ) : ℕ := Nat.count (fun t => lslotPr m f ow nv t = true) (m ^ 4)

/-- FB′'s `b` into a stratum with loops, on the machine. -/
def lbcN (m : ℕ) (g : ℕ → ℕ) (ow nv lp J : ℕ) : ℕ := Nat.count (fun t => linvPr m g ow nv lp J t = true) (m ^ 4)

/-- The selected l-slot code. -/
def selCL (m : ℕ) (f : ℕ → ℕ) (ow nv r : ℕ) : ℕ := scSel (lslotPr m f ow nv) r (m ^ 4)

theorem lslotCnt_le (m : ℕ) (f : ℕ → ℕ) (ow nv : ℕ) : lslotCnt m f ow nv ≤ m ^ 4 := Nat.count_le _
theorem lbcN_le (m : ℕ) (g : ℕ → ℕ) (ow nv lp J : ℕ) : lbcN m g ow nv lp J ≤ m ^ 4 := Nat.count_le _
theorem selCL_le (m : ℕ) (f : ℕ → ℕ) (ow nv r : ℕ) : selCL m f ow nv r ≤ m ^ 4 := scSel_le _ _ _

/-- The current doubles `jj` and loops `bl` from the stratum counts. -/
def phLA : LS NU :=
  .seq (stratL.rename L) (.seq (.assign (X 0) (ev (L 8))) (.seq (.assign (X 24) (ediv (ev (L 6)) (ec 2))) (.seq (.assign (L 6) (ec 0)) (.seq (.assign (L 7) (ec 0)) (.assign (L 8) (ec 0))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_phLA {m ow nv m2 dl sq : ℕ} (f : ℕ → ℕ) (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hm2 : m2 ≤ VU m nv) (hdl : dl ≤ VU m nv) (hsq : sq ≤ VU m nv) :
    LS.Run phLA (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (DBLo m (arr (m + 1) f m) ow nv) (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (LCo m (arr (m + 1) f m) ow nv / 2) 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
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
  have hlc2 : LCo m (arr (m + 1) f m) ow nv / 2 ≤ m := (Nat.div_le_self _ _).trans hlc
  have hbad : BADo m (arr (m + 1) f m) ow nv ≤ nv * nv := Nat.count_le _
  have hdbl : DBLo m (arr (m + 1) f m) ow nv ≤ nv * nv := Nat.count_le _
  have c1 := ((run_stratL (m := m) (pa := arr (m + 1) f m) (ow := ow) (nv := nv) hFT how).mono le_rfl (Nat.size_le_size hVV)).liftL
    (x := xS 0 (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0) (by xtac)
  have c2 := (LS.Run.assign (a := NU) (X 0) (ev (L 8)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv (LCo m (arr (m + 1) f m) ow nv) (BADo m (arr (m + 1) f m) ow nv) (DBLo m (arr (m + 1) f m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv (LCo m (arr (m + 1) f m) ow nv) (BADo m (arr (m + 1) f m) ow nv) (DBLo m (arr (m + 1) f m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (DBLo m (arr (m + 1) f m) ow nv) (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c2 := c2.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.assign (a := NU) (X 24) (ediv (ev (L 6)) (ec 2)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv (LCo m (arr (m + 1) f m) ow nv) (BADo m (arr (m + 1) f m) ow nv) (DBLo m (arr (m + 1) f m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (DBLo m (arr (m + 1) f m) ow nv) (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv (LCo m (arr (m + 1) f m) ow nv) (BADo m (arr (m + 1) f m) ow nv) (DBLo m (arr (m + 1) f m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (DBLo m (arr (m + 1) f m) ow nv) (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (LCo m (arr (m + 1) f m) ow nv / 2) 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c3 := c3.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := (LS.Run.assign (a := NU) (L 6) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv (LCo m (arr (m + 1) f m) ow nv) (BADo m (arr (m + 1) f m) ow nv) (DBLo m (arr (m + 1) f m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (DBLo m (arr (m + 1) f m) ow nv) (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (LCo m (arr (m + 1) f m) ow nv / 2) 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 (BADo m (arr (m + 1) f m) ow nv) (DBLo m (arr (m + 1) f m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (DBLo m (arr (m + 1) f m) ow nv) (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (LCo m (arr (m + 1) f m) ow nv / 2) 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c4 := c4.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c5 := (LS.Run.assign (a := NU) (L 7) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 (BADo m (arr (m + 1) f m) ow nv) (DBLo m (arr (m + 1) f m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (DBLo m (arr (m + 1) f m) ow nv) (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (LCo m (arr (m + 1) f m) ow nv / 2) 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 (DBLo m (arr (m + 1) f m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (DBLo m (arr (m + 1) f m) ow nv) (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (LCo m (arr (m + 1) f m) ow nv / 2) 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c5 := c5.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := (LS.Run.assign (a := NU) (L 8) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 (DBLo m (arr (m + 1) f m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (DBLo m (arr (m + 1) f m) ow nv) (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (LCo m (arr (m + 1) f m) ow nv / 2) 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (DBLo m (arr (m + 1) f m) ow nv) (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (LCo m (arr (m + 1) f m) ow nv / 2) 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c6 := c6.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6)))))).mono ?_ le_rfl
  have hQ := quad_le_Q m nv
  clear * - hQ
  omega

/-- `cc :=` the number of l-slots. -/
def phLCnt : LS NU :=
  .seq (scanL lslotS (X 26) (X 27) (X 28) (X 29) (X 30) (X 1)) (.seq (.assign (X 2) (ev (X 27))) (.seq (.assign (X 26) (ec 0)) (.seq (.assign (X 27) (ec 0)) (.assign (X 29) (ec 0)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_phLCnt {m ow nv m2 dl sq J lp : ℕ} (f : ℕ → ℕ) (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hm2 : m2 ≤ VU m nv) (hdl : dl ≤ VU m nv) (hsq : sq ≤ VU m nv) (hJ : J ≤ VU m nv) (hL : lp ≤ VU m nv) :
    LS.Run phLCnt (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) (lslotCnt m f ow nv) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (12 + m ^ 4 * ((60 + (144 * m + 216 + (50) + 36) + 6000) + 80) + 4000) (Nat.size (VU m nv)) := by
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hm4 : m ^ 4 ≤ VU m nv := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU m nv (by norm_num))
  have hVV := VT_le_VU m nv
  have how' := hVV.trans' how
  have hnn : nv * nv ≤ VU m nv := (sq_le_VT m nv).trans hVV
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hFV := arr_le_VU (nv := nv) hf1
  have hFT := arr_le_VT (nv := nv) hf1
  have hsc := lslotCnt_le m f ow nv
  have hsc' : Nat.count (fun t => lslotPr m f ow nv t = true) (m ^ 4) ≤ m ^ 4 := Nat.count_le _
  have hsl := scSel_le (lslotPr m f ow nv) 0 (m ^ 4)
  have c1 := run_lslotScan (m := m) (ow := ow) (nv := nv) (r := 0) (jj := J) (cc := 0) (rr := 0) (zz := 1) (px := 0) (ps := 0) (bl := lp) (bc := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := 0) (k1 := 0) (k2 := 0) (k3 := 0) (k4 := 0) (k5 := 0) (k6 := 0) (k7 := 0) (k8 := 0) f hf how (by omega)
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have c2 := (LS.Run.assign (a := NU) (X 2) (ev (X 27)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 (m ^ 4) (Nat.count (fun t => lslotPr m f ow nv t = true) (m ^ 4)) 0 (scSel (lslotPr m f ow nv) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) (lslotCnt m f ow nv) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 (m ^ 4) (Nat.count (fun t => lslotPr m f ow nv t = true) (m ^ 4)) 0 (scSel (lslotPr m f ow nv) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c2 := c2.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.assign (a := NU) (X 26) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) (lslotCnt m f ow nv) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 (m ^ 4) (Nat.count (fun t => lslotPr m f ow nv t = true) (m ^ 4)) 0 (scSel (lslotPr m f ow nv) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) (lslotCnt m f ow nv) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 (Nat.count (fun t => lslotPr m f ow nv t = true) (m ^ 4)) 0 (scSel (lslotPr m f ow nv) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c3 := c3.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := (LS.Run.assign (a := NU) (X 27) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) (lslotCnt m f ow nv) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 (Nat.count (fun t => lslotPr m f ow nv t = true) (m ^ 4)) 0 (scSel (lslotPr m f ow nv) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) (lslotCnt m f ow nv) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 (scSel (lslotPr m f ow nv) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c4 := c4.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c5 := (LS.Run.assign (a := NU) (X 29) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) (lslotCnt m f ow nv) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 (scSel (lslotPr m f ow nv) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) (lslotCnt m f ow nv) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c5 := c5.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5))))).mono ?_ le_rfl
  have hQ := quad_le_Q m nv
  clear * - hQ
  omega

/-- Fail: clear the pairing. -/
def phLFail : LS NU :=
  .seq (.assign (X 4) (ec 0)) (.seq (.assign (L 2) (ec 0)) (.seq (.assign (X 0) (ec 0)) (.seq (.assign (X 2) (ec 0)) (.assign (X 24) (ec 0)))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_phLFail {m ow nv m2 dl sq J lp C : ℕ} (f : ℕ → ℕ) (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hm2 : m2 ≤ VU m nv) (hdl : dl ≤ VU m nv) (hsq : sq ≤ VU m nv) (hJ : J ≤ VU m nv) (hL : lp ≤ VU m nv) (hC : C ≤ VU m nv) :
    LS.Run phLFail (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (uS (tS m (m + 1) 0 ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (5000) (Nat.size (VU m nv)) := by
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hm4 : m ^ 4 ≤ VU m nv := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU m nv (by norm_num))
  have hVV := VT_le_VU m nv
  have how' := hVV.trans' how
  have hnn : nv * nv ≤ VU m nv := (sq_le_VT m nv).trans hVV
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hFV := arr_le_VU (nv := nv) hf1
  have hFT := arr_le_VT (nv := nv) hf1

  have c1 := (LS.Run.assign (a := NU) (X 4) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c1 := c1.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.assign (a := NU) (L 2) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) 0 ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c2 := c2.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.assign (a := NU) (X 0) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) 0 ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) 0 ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) C 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c3 := c3.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := (LS.Run.assign (a := NU) (X 2) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) 0 ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) C 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) 0 ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c4 := c4.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c5 := (LS.Run.assign (a := NU) (X 24) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) 0 ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) 0 ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c5 := c5.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5))))).mono ?_ le_rfl
  have hQ := quad_le_Q m nv
  clear * - hQ
  omega

/-- The uniform index's range `k₁ := cc`. -/
def phLU : LS NU :=
  .assign (X 36) (ev (X 2))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_phLU {m ow nv m2 dl sq J lp C : ℕ} (f : ℕ → ℕ) (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hm2 : m2 ≤ VU m nv) (hdl : dl ≤ VU m nv) (hsq : sq ≤ VU m nv) (hJ : J ≤ VU m nv) (hL : lp ≤ VU m nv) (hC : C ≤ VU m nv) :
    LS.Run phLU (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 C 0 0 0 0 0 0 0))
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
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 C 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c1 := c1.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  refine (c1).mono ?_ le_rfl
  have hQ := quad_le_Q m nv
  clear * - hQ
  omega

/-- Select the `r`-th l-slot, decode it, and test its l-validity into `fl`. -/
def phLFwd : LS NU :=
  .seq (.assign (X 28) (ev (X 38))) (.seq (.assign (X 36) (ec 0)) (.seq (.assign (X 38) (ec 0)) (.seq (scanL lslotS (X 26) (X 27) (X 28) (X 29) (X 30) (X 1)) (.seq (.assign (X 26) (ev (X 29))) (.seq (.assign (X 27) (ec 0)) (.seq (.assign (X 29) (ec 0)) (.seq (.assign (X 28) (ec 0)) (.seq (decL) (.seq (.assign (X 26) (ec 0)) (lvalidP))))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_phLFwd {m ow nv m2 dl sq J lp C r : ℕ} (f : ℕ → ℕ) (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hm2 : m2 ≤ VU m nv) (hdl : dl ≤ VU m nv) (hsq : sq ≤ VU m nv) (hJ : J ≤ VU m nv) (hL : lp ≤ VU m nv) (hC : C ≤ VU m nv) (hr : r ≤ VU m nv) (hC0 : 0 < lslotCnt m f ow nv) :
    LS.Run phLFwd (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 C 0 r 0 0 0 0 0))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 (dA m (selCL m f ow nv r)) (dB m (selCL m f ow nv r)) (dC m (selCL m f ow nv r)) (dD m (selCL m f ow nv r)) 0 0 0 0 0 0 0 0 0 0 0 0 (lvalidV m (arr (m + 1) f m) ow nv (rd ow (nv + 1) (dA m (selCL m f ow nv r))) (rd ow (nv + 1) (dB m (selCL m f ow nv r))) (rd ow (nv + 1) (f (dB m (selCL m f ow nv r)))) (rd ow (nv + 1) (dC m (selCL m f ow nv r))) (rd ow (nv + 1) (f (dC m (selCL m f ow nv r))))) 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (12 + m ^ 4 * ((60 + (144 * m + 216 + (50) + 36) + 6000) + 80) + 60 + (144 * m + 216 + (400 + 5 * (12 + m * (36 * m + 200) + 100)) + 36) + 8000) (Nat.size (VU m nv)) := by
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hm4 : m ^ 4 ≤ VU m nv := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU m nv (by norm_num))
  have hVV := VT_le_VU m nv
  have how' := hVV.trans' how
  have hnn : nv * nv ≤ VU m nv := (sq_le_VT m nv).trans hVV
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hFV := arr_le_VU (nv := nv) hf1
  have hFT := arr_le_VT (nv := nv) hf1
  have hsc' : Nat.count (fun t => lslotPr m f ow nv t = true) (m ^ 4) ≤ m ^ 4 := Nat.count_le _
  have hsl := selCL_le m f ow nv r
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp [lslotCnt] at hC0
    · exact h
  have pa' : dA m (selCL m f ow nv r) < m := Nat.mod_lt _ hm0
  have pb' : dB m (selCL m f ow nv r) < m := Nat.mod_lt _ hm0
  have pc' : dC m (selCL m f ow nv r) < m := Nat.mod_lt _ hm0
  have pd' : dD m (selCL m f ow nv r) < m := Nat.mod_lt _ hm0
  have hvv := lvalidV_le m (arr (m + 1) f m) ow nv (rd ow (nv + 1) (dA m (selCL m f ow nv r))) (rd ow (nv + 1) (dB m (selCL m f ow nv r))) (rd ow (nv + 1) (f (dB m (selCL m f ow nv r)))) (rd ow (nv + 1) (dC m (selCL m f ow nv r))) (rd ow (nv + 1) (f (dC m (selCL m f ow nv r))))
  have c1 := (LS.Run.assign (a := NU) (X 28) (ev (X 38)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 C 0 r 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 r 0 0 0 m2 dl sq 0 C 0 r 0 0 0 0 0)) (by usimp <;> rfl)
  replace c1 := c1.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.assign (a := NU) (X 36) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 r 0 0 0 m2 dl sq 0 C 0 r 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 r 0 0 0 m2 dl sq 0 0 0 r 0 0 0 0 0)) (by usimp <;> rfl)
  replace c2 := c2.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.assign (a := NU) (X 38) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 r 0 0 0 m2 dl sq 0 0 0 r 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 r 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c3 := c3.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := run_lslotScan (m := m) (ow := ow) (nv := nv) (r := r) (jj := J) (cc := C) (rr := 0) (zz := 1) (px := 0) (ps := 0) (bl := lp) (bc := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := 0) (k1 := 0) (k2 := 0) (k3 := 0) (k4 := 0) (k5 := 0) (k6 := 0) (k7 := 0) (k8 := 0) f hf how hr
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have c5 := (LS.Run.assign (a := NU) (X 26) (ev (X 29)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 (m ^ 4) (Nat.count (fun t => lslotPr m f ow nv t = true) (m ^ 4)) r (selCL m f ow nv r) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 (selCL m f ow nv r) (Nat.count (fun t => lslotPr m f ow nv t = true) (m ^ 4)) r (selCL m f ow nv r) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c5 := c5.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := (LS.Run.assign (a := NU) (X 27) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 (selCL m f ow nv r) (Nat.count (fun t => lslotPr m f ow nv t = true) (m ^ 4)) r (selCL m f ow nv r) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 (selCL m f ow nv r) 0 r (selCL m f ow nv r) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c6 := c6.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c7 := (LS.Run.assign (a := NU) (X 29) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 (selCL m f ow nv r) 0 r (selCL m f ow nv r) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 (selCL m f ow nv r) 0 r 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c7 := c7.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c8 := (LS.Run.assign (a := NU) (X 28) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 (selCL m f ow nv r) 0 r 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 (selCL m f ow nv r) 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c8 := c8.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c9 := run_decL (m := m) (pa := arr (m + 1) f m) (ow := ow) (nv := nv) (t := selCL m f ow nv r) (jj := J) (m4 := (m ^ 4)) (cc := C) (rr := 0) (zz := 1) (y1 := 0) (y3 := 0) (y5 := 0) (y7 := 0) (g1 := 0) (g3 := 0) (g5 := 0) (g7 := 0) (h1 := 0) (h3 := 0) (h5 := 0) (h7 := 0) (fl := 0) (px := 0) (ps := 0) (bl := lp) (bc := 0) (c3 := 0) (r3 := 0) (s3 := 0) (b3 := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := 0) (k1 := 0) (k2 := 0) (k3 := 0) (k4 := 0) (k5 := 0) (k6 := 0) (k7 := 0) (k8 := 0) hFT how (by omega)
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have c10 := (LS.Run.assign (a := NU) (X 26) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 (dA m (selCL m f ow nv r)) (dB m (selCL m f ow nv r)) (dC m (selCL m f ow nv r)) (dD m (selCL m f ow nv r)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 (selCL m f ow nv r) 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 (dA m (selCL m f ow nv r)) (dB m (selCL m f ow nv r)) (dC m (selCL m f ow nv r)) (dD m (selCL m f ow nv r)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c10 := c10.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c11 := run_lvalidPA (m := m) (ow := ow) (nv := nv) (z1 := dA m (selCL m f ow nv r)) (z3 := dB m (selCL m f ow nv r)) (z5 := dC m (selCL m f ow nv r)) (z7 := dD m (selCL m f ow nv r)) (jj := J) (m4 := (m ^ 4)) (cc := C) (rr := 0) (zz := 1) (px := 0) (ps := 0) (bl := lp) (bc := 0) (i3 := 0) (c3 := 0) (r3 := 0) (s3 := 0) (b3 := 0) (tq := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := 0) (k1 := 0) (k2 := 0) (k3 := 0) (k4 := 0) (k5 := 0) (k6 := 0) (k7 := 0) (k8 := 0) f hf how pa' pb' pc' pd'
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9.seq (c10.seq (c11))))))))))).mono ?_ le_rfl
  have hQ := quad_le_Q m nv
  clear * - hQ
  omega

/-- Re-pair the selected l-slot into `pa`, then `bc := b` and `bl := b̲_L(ℓ − 1, j)` for the coin `k₀ / k₁`. -/
def phLRep : LS NU :=
  .seq (.assign (X 21) (ec 0)) (.seq (ptGets) (.seq (lRepCore) (.seq (ptClr) (.seq (.assign (X 5) (ec 0)) (.seq (.assign (X 6) (ec 0)) (.seq (.assign (X 7) (ec 0)) (.seq (.assign (L 2) (ev (X 22))) (.seq (.assign (X 22) (ec 0)) (.seq (scanL linvS (X 26) (X 27) (X 28) (X 29) (X 30) (X 1)) (.seq (.assign (X 25) (ev (X 27))) (.seq (.assign (X 26) (ec 0)) (.seq (.assign (X 27) (ec 0)) (.seq (.assign (X 29) (ec 0)) (.seq (.assign (X 2) (ec 0)) (.seq (.assign (X 24) (esub (esub (esub (esub (esub (esub (esub (emul (ev (X 32)) (ev (L 0))) (emul (emul (esub (ev (X 24)) (ec 1)) (emul (ev (X 33)) (ev (X 33)))) (ev (L 0)))) (emul (emul (ec 4) (ev (X 0))) (ev (L 0)))) (emul (emul (emul (ec 8) (ev (X 0))) (ev (X 33))) (ev (L 0)))) (emul (emul (ec 6) (ev (X 33))) (ev (X 32)))) (emul (emul (ec 2) (esub (ev (X 24)) (ec 1))) (ev (X 32)))) (emul (emul (ec 4) (ev (X 0))) (ev (X 32)))) (emul (emul (ec 2) (emul (ev (X 33)) (ev (X 33)))) (ev (X 32))))) (.seq (.assign (X 35) (ev (X 24))) (.assign (X 36) (ev (X 25)))))))))))))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_phLRep {m ow nv m2 dl sq J C lp a b c v : ℕ} (f h : ℕ → ℕ) (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hm2 : m2 ≤ VU m nv) (hdl : dl ≤ VU m nv) (hsq : sq ≤ VU m nv) (hJ : J ≤ VU m nv) (hL : lp ≤ VU m nv) (hC : C ≤ VU m nv) (hm2m : m2 * m ≤ VU m nv) (pa' : a < m) (pb' : b < m) (pc' : c < m) (hv : v ≤ VU m nv) (hh : ∀ s < m, h s = repL f a b c s) :
    LS.Run phLRep (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 a b c 0 0 0 0 0 0 0 0 0 0 0 0 0 v 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
      (uS (tS m (m + 1) (arr (m + 1) h m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (bloLN m m2 dl (lp - 1) J) (lbcN m (h) ow nv lp J) 0 0 0 0 0 0 m2 dl sq (bloLN m m2 dl (lp - 1) J) (lbcN m (h) ow nv lp J) 0 0 0 0 0 0 0))
      (12 + m ^ 4 * ((60 + 5000 + 50000 * (m + nv + 1) ^ 4) + 80) + 100000 * (m + nv + 1) ^ 4) (Nat.size (VU m nv)) := by
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hm4 : m ^ 4 ≤ VU m nv := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU m nv (by norm_num))
  have hVV := VT_le_VU m nv
  have how' := hVV.trans' how
  have hnn : nv * nv ≤ VU m nv := (sq_le_VT m nv).trans hVV
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hFV := arr_le_VU (nv := nv) hf1
  have hFT := arr_le_VT (nv := nv) hf1
  have hG0 := repL_lt hf pa' pb' pc'
  have hG : ∀ s < m, h s < m := fun s hs => by rw [hh s hs]; exact hG0 s hs
  have hG1 : ∀ s < m, (h) s < m + 1 := fun s hs => by have := hG s hs; omega
  have hGV := arr_le_VU (nv := nv) hG1
  have hGT := arr_le_VT (nv := nv) hG1
  have pf0 := hf 0 (by omega)
  have pfa := hf _ pa'; have pfb := hf _ pb'; have pfc := hf _ pc'
  have ow1 : ∀ s, rd ow (nv + 1) s < nv + 1 := fun s => rd_lt _ _ _ (by omega)
  have oa := ow1 a; have ob := ow1 b; have oc := ow1 c; have o0 := ow1 0
  have ofa := ow1 (f a); have ofb := ow1 (f b); have ofc := ow1 (f c); have of0 := ow1 (f 0)
  have hbl := (bloLN_le m m2 dl (lp - 1) J).trans hm2m
  have hbc := lbcN_le m (h) ow nv lp J
  have hbc' : Nat.count (fun t => linvPr m (h) ow nv lp J t = true) (m ^ 4) ≤ m ^ 4 := Nat.count_le _
  have hsl := scSel_le (linvPr m (h) ow nv lp J) 0 (m ^ 4)
  have c1 := (LS.Run.assign (a := NU) (X 21) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 a b c 0 0 0 0 0 0 0 0 0 0 0 0 0 v 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 a b c 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c1 := c1.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := run_ptGetsA (m := m) (ow := ow) (nv := nv) (z1 := a) (z3 := b) (z5 := c) (z7 := 0) (fl := 0) (jj := J) (m4 := (m ^ 4)) (cc := C) (rr := 0) (zz := 1) (px := 0) (ps := 0) (bl := lp) (bc := 0) (i3 := 0) (c3 := 0) (r3 := 0) (s3 := 0) (b3 := 0) (tq := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := 0) (k1 := 0) (k2 := 0) (k3 := 0) (k4 := 0) (k5 := 0) (k6 := 0) (k7 := 0) (k8 := 0) f hf how pa' pb' pc' (by omega) (by omega)
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have c3 := (run_lRepCore (ow := ow) (nv := nv) f hf (xS J (m ^ 4) C 0 1 a b c 0 (f a) (f b) (f c) (f 0) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) c) (rd ow (nv + 1) 0) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (f c)) (rd ow (nv + 1) (f 0)) 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0) hFT how (by xtac)
    (by usimp; omega) (by usimp; omega) (by usimp; omega) (by usimp) (by usimp) (by usimp)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 a b c 0 (f a) (f b) (f c) (f 0) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) c) (rd ow (nv + 1) 0) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (f c)) (rd ow (nv + 1) (f 0)) 0 (arr (m + 1) h m) 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp; rw [arr_congr hh])
  have c4 := run_ptClr (m := m) (pa := arr (m + 1) f m) (ow := ow) (nv := nv) (jj := J) (m4 := (m ^ 4)) (cc := C) (rr := 0) (zz := 1) (z1 := a) (z3 := b) (z5 := c) (z7 := 0) (y1 := (f a)) (y3 := (f b)) (y5 := (f c)) (y7 := (f 0)) (g1 := (rd ow (nv + 1) a)) (g3 := (rd ow (nv + 1) b)) (g5 := (rd ow (nv + 1) c)) (g7 := (rd ow (nv + 1) 0)) (h1 := (rd ow (nv + 1) (f a))) (h3 := (rd ow (nv + 1) (f b))) (h5 := (rd ow (nv + 1) (f c))) (h7 := (rd ow (nv + 1) (f 0))) (fl := 0) (px := (arr (m + 1) h m)) (ps := 0) (bl := lp) (bc := 0) (i3 := 0) (c3 := 0) (r3 := 0) (s3 := 0) (b3 := 0) (tq := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := 0) (k1 := 0) (k2 := 0) (k3 := 0) (k4 := 0) (k5 := 0) (k6 := 0) (k7 := 0) (k8 := 0) hFT how
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have c5 := (LS.Run.assign (a := NU) (X 5) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 a b c 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) h m) 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 b c 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) h m) 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c5 := c5.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := (LS.Run.assign (a := NU) (X 6) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 b c 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) h m) 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 c 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) h m) 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c6 := c6.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c7 := (LS.Run.assign (a := NU) (X 7) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 c 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) h m) 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) h m) 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c7 := c7.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c8 := (LS.Run.assign (a := NU) (L 2) (ev (X 22)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) h m) 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) h m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) h m) 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c8 := c8.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c9 := (LS.Run.assign (a := NU) (X 22) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) h m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) h m) 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) h m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c9 := c9.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c10 := run_linvScan (m := m) (ow := ow) (nv := nv) (r := 0) (jj := J) (cc := C) (rr := 0) (zz := 1) (bl := lp) (bc := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := 0) (k1 := 0) (k2 := 0) (k3 := 0) (k4 := 0) (k5 := 0) (k6 := 0) (h) hG how (by omega)
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have c11 := (LS.Run.assign (a := NU) (X 25) (ev (X 27)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) h m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 (m ^ 4) (Nat.count (fun t => linvPr m (h) ow nv lp J t = true) (m ^ 4)) 0 (scSel (linvPr m (h) ow nv lp J) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) h m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp (lbcN m (h) ow nv lp J) (m ^ 4) (Nat.count (fun t => linvPr m (h) ow nv lp J t = true) (m ^ 4)) 0 (scSel (linvPr m (h) ow nv lp J) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c11 := c11.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c12 := (LS.Run.assign (a := NU) (X 26) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) h m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp (lbcN m (h) ow nv lp J) (m ^ 4) (Nat.count (fun t => linvPr m (h) ow nv lp J t = true) (m ^ 4)) 0 (scSel (linvPr m (h) ow nv lp J) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) h m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp (lbcN m (h) ow nv lp J) 0 (Nat.count (fun t => linvPr m (h) ow nv lp J t = true) (m ^ 4)) 0 (scSel (linvPr m (h) ow nv lp J) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c12 := c12.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c13 := (LS.Run.assign (a := NU) (X 27) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) h m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp (lbcN m (h) ow nv lp J) 0 (Nat.count (fun t => linvPr m (h) ow nv lp J t = true) (m ^ 4)) 0 (scSel (linvPr m (h) ow nv lp J) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) h m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp (lbcN m (h) ow nv lp J) 0 0 0 (scSel (linvPr m (h) ow nv lp J) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c13 := c13.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c14 := (LS.Run.assign (a := NU) (X 29) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) h m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp (lbcN m (h) ow nv lp J) 0 0 0 (scSel (linvPr m (h) ow nv lp J) 0 (m ^ 4)) 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) h m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp (lbcN m (h) ow nv lp J) 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c14 := c14.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c15 := (LS.Run.assign (a := NU) (X 2) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) h m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp (lbcN m (h) ow nv lp J) 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) h m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp (lbcN m (h) ow nv lp J) 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c15 := c15.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c16 := (LS.Run.assign (a := NU) (X 24) (esub (esub (esub (esub (esub (esub (esub (emul (ev (X 32)) (ev (L 0))) (emul (emul (esub (ev (X 24)) (ec 1)) (emul (ev (X 33)) (ev (X 33)))) (ev (L 0)))) (emul (emul (ec 4) (ev (X 0))) (ev (L 0)))) (emul (emul (emul (ec 8) (ev (X 0))) (ev (X 33))) (ev (L 0)))) (emul (emul (ec 6) (ev (X 33))) (ev (X 32)))) (emul (emul (ec 2) (esub (ev (X 24)) (ec 1))) (ev (X 32)))) (emul (emul (ec 4) (ev (X 0))) (ev (X 32)))) (emul (emul (ec 2) (emul (ev (X 33)) (ev (X 33)))) (ev (X 32)))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) h m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp (lbcN m (h) ow nv lp J) 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) h m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (bloLN m m2 dl (lp - 1) J) (lbcN m (h) ow nv lp J) 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c16 := c16.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c17 := (LS.Run.assign (a := NU) (X 35) (ev (X 24)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) h m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (bloLN m m2 dl (lp - 1) J) (lbcN m (h) ow nv lp J) 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) h m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (bloLN m m2 dl (lp - 1) J) (lbcN m (h) ow nv lp J) 0 0 0 0 0 0 m2 dl sq (bloLN m m2 dl (lp - 1) J) 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c17 := c17.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c18 := (LS.Run.assign (a := NU) (X 36) (ev (X 25)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) h m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (bloLN m m2 dl (lp - 1) J) (lbcN m (h) ow nv lp J) 0 0 0 0 0 0 m2 dl sq (bloLN m m2 dl (lp - 1) J) 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) h m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (bloLN m m2 dl (lp - 1) J) (lbcN m (h) ow nv lp J) 0 0 0 0 0 0 m2 dl sq (bloLN m m2 dl (lp - 1) J) (lbcN m (h) ow nv lp J) 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c18 := c18.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9.seq (c10.seq (c11.seq (c12.seq (c13.seq (c14.seq (c15.seq (c16.seq (c17.seq (c18)))))))))))))))))).mono ?_ le_rfl
  have hQ := quad_le_Q m nv
  clear * - hQ
  omega

/-- Fail on an invalid l-slot. -/
def phLInv : LS NU :=
  .seq (.assign (X 5) (ec 0)) (.seq (.assign (X 6) (ec 0)) (.seq (.assign (X 7) (ec 0)) (.seq (.assign (X 8) (ec 0)) (.seq (.assign (X 2) (ec 0)) (.seq (.assign (X 0) (ec 0)) (.seq (.assign (X 4) (ec 0)) (.seq (.assign (L 2) (ec 0)) (.assign (X 24) (ec 0)))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_phLInv {m ow nv m2 dl sq J C lp a b c d : ℕ} (f : ℕ → ℕ) (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hm2 : m2 ≤ VU m nv) (hdl : dl ≤ VU m nv) (hsq : sq ≤ VU m nv) (hJ : J ≤ VU m nv) (hL : lp ≤ VU m nv) (hC : C ≤ VU m nv) (pa' : a ≤ VU m nv) (pb' : b ≤ VU m nv) (pc' : c ≤ VU m nv) (pd' : d ≤ VU m nv) :
    LS.Run phLInv (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 a b c d 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0))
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
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 a b c d 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 b c d 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c1 := c1.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.assign (a := NU) (X 6) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 b c d 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 c d 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c2 := c2.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.assign (a := NU) (X 7) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 c d 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 d 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c3 := c3.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := (LS.Run.assign (a := NU) (X 8) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 d 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c4 := c4.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c5 := (LS.Run.assign (a := NU) (X 2) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) C 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c5 := c5.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := (LS.Run.assign (a := NU) (X 0) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c6 := c6.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c7 := (LS.Run.assign (a := NU) (X 4) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c7 := c7.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c8 := (LS.Run.assign (a := NU) (L 2) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) 0 ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c8 := c8.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c9 := (LS.Run.assign (a := NU) (X 24) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) 0 ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lp 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) 0 ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (m ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 m2 dl sq 0 0 0 0 0 0 0 0 0)) (by usimp <;> rfl)
  replace c9 := c9.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9))))))))).mono ?_ le_rfl
  have hQ := quad_le_Q m nv
  clear * - hQ
  omega

end

end FullParams

end RegularSampling
