/-
  M5, switching samplers: the two scans of FB's step over codes `t < m⁴` — the slot scan (count the slots, or select
  the `r`-th) and the inverse scan (count the inverse d-switchings, FB's `b`).
-/
import RegularSampling.Full.FBStepInv

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp

noncomputable section

theorem toNat_decide_eq_one {v : ℕ} (h : v ≤ 1) : (decide (v = 1)).toNat = v := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with rfl | rfl <;> rfl

/-- The inverse test at code `t`. -/
def dinvV (m : ℕ) (f : ℕ → ℕ) (ow nv J t : ℕ) : ℕ :=
  dinvW m f (repF f (dA m t) (dB m t) (dC m t) (dD m t)) ow nv J (dA m t) (dB m t) (dC m t) (dD m t)

theorem dinvV_le (m : ℕ) (f : ℕ → ℕ) (ow nv J t : ℕ) : dinvV m f ow nv J t ≤ 1 := dinvW_le _ _ _ _ _ _ _ _ _ _

/-- The slot test at code `t`. -/
def slotC (m : ℕ) (f : ℕ → ℕ) (ow nv t : ℕ) : ℕ :=
  slotV m (arr (m + 1) f m) ow nv (dA m t) (dB m t) (rd ow (nv + 1) (dA m t)) (rd ow (nv + 1) (dB m t))
    (rd ow (nv + 1) (f (dA m t))) (rd ow (nv + 1) (f (dB m t)))

theorem slotC_le (m : ℕ) (f : ℕ → ℕ) (ow nv t : ℕ) : slotC m f ow nv t ≤ 1 := slotV_le _ _ _ _ _ _ _ _ _ _

/-- `b₃ := [`code `i₃` is a slot`]`. -/
def slotS : LS NU :=
  .seq decL (.seq slotP (.seq (.assign (X 30) (ev (X 21))) (.seq (.assign (X 21) (ec 0)) (.seq (.assign (X 5) (ec 0))
    (.seq (.assign (X 6) (ec 0)) (.seq (.assign (X 7) (ec 0)) (.assign (X 8) (ec 0))))))))

section DInvP
variable {m ow nv t jj m4 cc rr zz bl bc c3 r3 s3 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 : ℕ} (f : ℕ → ℕ)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_dinvP (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (ht : t < m ^ 4)
    (hx : ∀ v ∈ [jj, m4, cc, rr, zz, bl, bc, c3, r3, s3, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7], v ≤ VU m nv) :
    LS.Run dinvP (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc t c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 0))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc t c3 r3 s3 (dinvV m f ow nv jj t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 0))
      (60 + 50000 * (m + nv + 1) ^ 4) (Nat.size (VU m nv)) := by
  have hx0 := hx
  simp only [List.forall_mem_cons, and_true] at hx0
  obtain ⟨x_jj, x_m4, x_cc, x_rr, x_zz, x_bl, x_bc, x_c3, x_r3, x_s3, x_m2, x_dl, x_sq, x_k0, x_k1, x_k2, x_k3, x_k4, x_k5, x_k6, x_k7⟩ := hx0
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at ht
    · exact h
  have hm4 : m ^ 4 ≤ VU m nv := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU m nv (by norm_num))
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have h1 := run_decL (m := m) (pa := arr (m + 1) f m) (ow := ow) (nv := nv) (t := t) (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (y1 := 0) (y3 := 0) (y5 := 0) (y7 := 0) (g1 := 0) (g3 := 0) (g5 := 0) (g7 := 0) (h1 := 0) (h3 := 0) (h5 := 0) (h7 := 0) (fl := 0) (px := 0) (ps := 0) (bl := bl) (bc := bc) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := 0) (arr_le_VT hf1) how (by omega)
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have h2 := run_dinvCore (m := m) (ow := ow) (nv := nv) (a := dA m t) (b := dB m t) (c := dC m t) (d := dD m t)
    (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (bl := bl) (bc := bc) (i3 := t) (c3 := c3) (r3 := r3) (s3 := s3) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) f (repF f (dA m t) (dB m t) (dC m t) (dD m t)) hf rfl how
    (Nat.mod_lt _ hm0) (Nat.mod_lt _ hm0) (Nat.mod_lt _ hm0) (Nat.mod_lt _ hm0)
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  exact h1.seq h2
end DInvP

section SlotS
variable {m ow nv t jj m4 cc rr zz px ps bl bc c3 r3 s3 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 : ℕ} (f : ℕ → ℕ)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_slotS (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (ht : t < m ^ 4)
    (hx : ∀ v ∈ [jj, m4, cc, rr, zz, px, ps, bl, bc, c3, r3, s3, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ VU m nv) :
    LS.Run slotS (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 (slotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (60 + (144 * m + 216 + (200 + (12 + m * (36 * m + 200) + 100)) + 36) + 6000) (Nat.size (VU m nv)) := by
  have hx0 := hx
  simp only [List.forall_mem_cons, and_true] at hx0
  obtain ⟨x_jj, x_m4, x_cc, x_rr, x_zz, x_px, x_ps, x_bl, x_bc, x_c3, x_r3, x_s3, x_m2, x_dl, x_sq, x_k0, x_k1, x_k2, x_k3, x_k4, x_k5, x_k6, x_k7, x_k8⟩ := hx0
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at ht
    · exact h
  have hm4 : m ^ 4 ≤ VU m nv := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU m nv (by norm_num))
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hFV := arr_le_VU (nv := nv) hf1
  have how' := (VT_le_VU m nv).trans' how
  have hsc := slotC_le m f ow nv t
  have pa' : dA m t < m := Nat.mod_lt _ hm0
  have pb' : dB m t < m := Nat.mod_lt _ hm0
  have pc' : dC m t < m := Nat.mod_lt _ hm0
  have pd' : dD m t < m := Nat.mod_lt _ hm0
  have h1 := run_decL (m := m) (pa := arr (m + 1) f m) (ow := ow) (nv := nv) (t := t) (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (y1 := 0) (y3 := 0) (y5 := 0) (y7 := 0) (g1 := 0) (g3 := 0) (g5 := 0) (g7 := 0) (h1 := 0) (h3 := 0) (h5 := 0) (h7 := 0) (fl := 0) (px := px) (ps := ps) (bl := bl) (bc := bc) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := k8) (arr_le_VT hf1) how (by omega)
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have h2 := run_slotPA (m := m) (ow := ow) (nv := nv) (z1 := dA m t) (z3 := dB m t) (z5 := dC m t) (z7 := dD m t)
    (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (px := px) (ps := ps) (bl := bl) (bc := bc) (i3 := t) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := 0) (tq := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := k8) f hf how pa' pb' pc' pd'
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have q1 := (LS.Run.assign (a := NU) (X 30) (ev (X 21)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (dA m t) (dB m t) (dC m t) (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 (slotC m f ow nv t) px ps bl bc t c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (dA m t) (dB m t) (dC m t) (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 (slotC m f ow nv t) px ps bl bc t c3 r3 s3 (slotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp <;> rfl)
  replace q1 := q1.mono (S' := 1000) (by simp only [ev, ec, RM.LE.steps] <;> omega) le_rfl
  have q2 := (LS.Run.assign (a := NU) (X 21) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (dA m t) (dB m t) (dC m t) (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 (slotC m f ow nv t) px ps bl bc t c3 r3 s3 (slotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (dA m t) (dB m t) (dC m t) (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 (slotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp <;> rfl)
  replace q2 := q2.mono (S' := 1000) (by simp only [ev, ec, RM.LE.steps] <;> omega) le_rfl
  have q3 := (LS.Run.assign (a := NU) (X 5) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (dA m t) (dB m t) (dC m t) (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 (slotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 (dB m t) (dC m t) (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 (slotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp <;> rfl)
  replace q3 := q3.mono (S' := 1000) (by simp only [ev, ec, RM.LE.steps] <;> omega) le_rfl
  have q4 := (LS.Run.assign (a := NU) (X 6) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 (dB m t) (dC m t) (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 (slotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 (dC m t) (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 (slotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp <;> rfl)
  replace q4 := q4.mono (S' := 1000) (by simp only [ev, ec, RM.LE.steps] <;> omega) le_rfl
  have q5 := (LS.Run.assign (a := NU) (X 7) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 (dC m t) (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 (slotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 (slotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp <;> rfl)
  replace q5 := q5.mono (S' := 1000) (by simp only [ev, ec, RM.LE.steps] <;> omega) le_rfl
  have q6 := (LS.Run.assign (a := NU) (X 8) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 (slotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 (slotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp <;> rfl)
  replace q6 := q6.mono (S' := 1000) (by simp only [ev, ec, RM.LE.steps] <;> omega) le_rfl
  refine (h1.seq (h2.seq (q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6)))))))).mono ?_ le_rfl
  omega
end SlotS

theorem scSt_uS3 (a : Fin 26 → ℕ) (jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 cv sv t : ℕ) :
    scSt (uS a (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (X 26) (X 27) (X 29) cv sv t =
      uS a (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc t cv r3 sv b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) := by
  simp only [scSt]; usimp

/-- The slot test as a predicate on codes. -/
def slotPr (m : ℕ) (f : ℕ → ℕ) (ow nv t : ℕ) : Bool := decide (slotC m f ow nv t = 1)

section slotScan
variable {m ow nv r jj cc rr zz px ps bl bc m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 : ℕ} (f : ℕ → ℕ)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_slotScan (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hr : r ≤ VU m nv)
    (hx : ∀ v ∈ [jj, cc, rr, zz, px, ps, bl, bc, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ VU m nv) :
    LS.Run (scanL slotS (X 26) (X 27) (X 28) (X 29) (X 30) (X 1)) (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj (m ^ 4) cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc 0 0 r 0 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj (m ^ 4) cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc (m ^ 4) (Nat.count (fun t => slotPr m f ow nv t = true) (m ^ 4)) r (scSel (slotPr m f ow nv ) r (m ^ 4)) 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (12 + m ^ 4 * ((60 + (144 * m + 216 + (200 + (12 + m * (36 * m + 200) + 100)) + 36) + 6000) + 80)) (Nat.size (VU m nv)) := by
  have hx0 := hx
  simp only [List.forall_mem_cons, and_true] at hx0
  obtain ⟨x_jj, x_cc, x_rr, x_zz, x_px, x_ps, x_bl, x_bc, x_m2, x_dl, x_sq, x_k0, x_k1, x_k2, x_k3, x_k4, x_k5, x_k6, x_k7, x_k8⟩ := hx0
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hm4 : m ^ 4 ≤ VU m nv := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU m nv (by norm_num))
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hFV := arr_le_VU (nv := nv) hf1
  have how' := (VT_le_VU m nv).trans' how
  have h := LS.Run.scanL (P := slotS) (i := X 26) (c := X 27) (r := X 28) (s := X 29) (b := X 30) (N := X 1)
    (slotPr m f ow nv ) (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj (m ^ 4) cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc 0 0 r 0 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (SP := 60 + (144 * m + 216 + (200 + (12 + m * (36 * m + 200) + 100)) + 36) + 6000) (W := Nat.size (VU m nv))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by usimp)
    (fun cv sv t h1 h2 h3 => by
      rw [scSt_uS3]
      usimp at h3
      have := (run_slotS (m := m) (ow := ow) (nv := nv) (t := t) (jj := jj) (m4 := (m ^ 4)) (cc := cc) (rr := rr) (zz := zz) (px := px) (ps := ps) (bl := bl) (bc := bc) (c3 := cv) (r3 := r) (s3 := sv) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := k8) f hf how h3
        (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)).exec
      rw [this]; usimp; rw [slotPr, toNat_decide_eq_one (slotC_le _ _ _ _ _)])
    (fun cv sv t h1 h2 h3 => by
      rw [scSt_uS3]
      usimp at h3
      refine (run_slotS (m := m) (ow := ow) (nv := nv) (t := t) (jj := jj) (m4 := (m ^ 4)) (cc := cc) (rr := rr) (zz := zz) (px := px) (ps := ps) (bl := bl) (bc := bc) (c3 := cv) (r3 := r) (s3 := sv) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := k8) f hf how h3
        (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)).congr_out ?_
      usimp; rw [slotPr, toNat_decide_eq_one (slotC_le _ _ _ _ _)])
    (by utac) (one_le_size_VU m nv)
  rw [scSt_uS3] at h
  usimp at h
  exact h
end slotScan

/-- The inverse test as a predicate on codes. -/
def dinvPr (m : ℕ) (f : ℕ → ℕ) (ow nv J t : ℕ) : Bool := decide (dinvV m f ow nv J t = 1)

section invScan
variable {m ow nv r jj cc rr zz bl bc m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 : ℕ} (f : ℕ → ℕ)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_invScan (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hr : r ≤ VU m nv)
    (hx : ∀ v ∈ [jj, cc, rr, zz, bl, bc, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7], v ≤ VU m nv) :
    LS.Run (scanL dinvP (X 26) (X 27) (X 28) (X 29) (X 30) (X 1)) (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj (m ^ 4) cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc 0 0 r 0 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 0))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj (m ^ 4) cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc (m ^ 4) (Nat.count (fun t => dinvPr m f ow nv jj t = true) (m ^ 4)) r (scSel (dinvPr m f ow nv jj) r (m ^ 4)) 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 0))
      (12 + m ^ 4 * ((60 + 50000 * (m + nv + 1) ^ 4) + 80)) (Nat.size (VU m nv)) := by
  have hx0 := hx
  simp only [List.forall_mem_cons, and_true] at hx0
  obtain ⟨x_jj, x_cc, x_rr, x_zz, x_bl, x_bc, x_m2, x_dl, x_sq, x_k0, x_k1, x_k2, x_k3, x_k4, x_k5, x_k6, x_k7⟩ := hx0
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hm4 : m ^ 4 ≤ VU m nv := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU m nv (by norm_num))
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hFV := arr_le_VU (nv := nv) hf1
  have how' := (VT_le_VU m nv).trans' how
  have h := LS.Run.scanL (P := dinvP) (i := X 26) (c := X 27) (r := X 28) (s := X 29) (b := X 30) (N := X 1)
    (dinvPr m f ow nv jj ) (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj (m ^ 4) cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc 0 0 r 0 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 0)) (SP := 60 + 50000 * (m + nv + 1) ^ 4) (W := Nat.size (VU m nv))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by usimp)
    (fun cv sv t h1 h2 h3 => by
      rw [scSt_uS3]
      usimp at h3
      have := (run_dinvP (m := m) (ow := ow) (nv := nv) (t := t) (jj := jj) (m4 := (m ^ 4)) (cc := cc) (rr := rr) (zz := zz) (bl := bl) (bc := bc) (c3 := cv) (r3 := r) (s3 := sv) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) f hf how h3
        (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)).exec
      rw [this]; usimp; rw [dinvPr, toNat_decide_eq_one (dinvV_le _ _ _ _ _ _)])
    (fun cv sv t h1 h2 h3 => by
      rw [scSt_uS3]
      usimp at h3
      refine (run_dinvP (m := m) (ow := ow) (nv := nv) (t := t) (jj := jj) (m4 := (m ^ 4)) (cc := cc) (rr := rr) (zz := zz) (bl := bl) (bc := bc) (c3 := cv) (r3 := r) (s3 := sv) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) f hf how h3
        (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)).congr_out ?_
      usimp; rw [dinvPr, toNat_decide_eq_one (dinvV_le _ _ _ _ _ _)])
    (by utac) (one_le_size_VU m nv)
  rw [scSt_uS3] at h
  usimp at h
  exact h
end invScan

end

end FullParams

end RegularSampling
