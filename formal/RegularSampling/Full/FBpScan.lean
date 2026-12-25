/-
  M5, switching samplers (FB′): the l-scans' predicates on codes `t < M⁴` (first three digits a point triple, the
  fourth zero): `lslotS` (an l-slot) and `linvS` (an inverse l-switching landing in stratum `(bl, jj)`).
-/
import RegularSampling.Full.FBpInv

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp

noncomputable section

/-- `b₃ := [`code `i₃` is an l-slot`]`: its first point is a loop point and its fourth digit is zero. -/
def lslotS : LS NU :=
  .seq decL (.seq lslotP (.seq (.assign (X 30) (emul (ev (X 21)) (eeq (ev (X 8)) (ec 0)))) (.seq (.assign (X 21) (ec 0))
    (.seq (.assign (X 5) (ec 0)) (.seq (.assign (X 6) (ec 0)) (.seq (.assign (X 7) (ec 0)) (.assign (X 8) (ec 0))))))))

/-- The l-slot test at code `t`. -/
def lslotC (m : ℕ) (f : ℕ → ℕ) (ow nv t : ℕ) : ℕ :=
  lslotV m (arr (m + 1) f m) ow nv (rd ow (nv + 1) (dA m t)) (rd ow (nv + 1) (f (dA m t))) * (decide (dD m t = 0)).toNat

theorem lslotC_le (m : ℕ) (f : ℕ → ℕ) (ow nv t : ℕ) : lslotC m f ow nv t ≤ 1 :=
  mul_toNat_le_one _ (lslotV_le _ _ _ _ _ _)

section LSlotS
variable {m ow nv t jj m4 cc rr zz px ps bl bc c3 r3 s3 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 : ℕ} (f : ℕ → ℕ)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_lslotS (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (ht : t < m ^ 4)
    (hx : ∀ v ∈ [jj, m4, cc, rr, zz, px, ps, bl, bc, c3, r3, s3, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ VU m nv) :
    LS.Run lslotS (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 (lslotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (60 + (144 * m + 216 + (50) + 36) + 6000) (Nat.size (VU m nv)) := by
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
  have hsc := lslotC_le m f ow nv t
  have hsv := lslotV_le m (arr (m + 1) f m) ow nv (rd ow (nv + 1) (dA m t)) (rd ow (nv + 1) (f (dA m t)))
  have pa' : dA m t < m := Nat.mod_lt _ hm0
  have pb' : dB m t < m := Nat.mod_lt _ hm0
  have pc' : dC m t < m := Nat.mod_lt _ hm0
  have pd' : dD m t < m := Nat.mod_lt _ hm0
  have h1 := run_decL (m := m) (pa := arr (m + 1) f m) (ow := ow) (nv := nv) (t := t) (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (y1 := 0) (y3 := 0) (y5 := 0) (y7 := 0) (g1 := 0) (g3 := 0) (g5 := 0) (g7 := 0) (h1 := 0) (h3 := 0) (h5 := 0) (h7 := 0) (fl := 0) (px := px) (ps := ps) (bl := bl) (bc := bc) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := k8) (arr_le_VT hf1) how (by omega)
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have h2 := run_lslotPA (m := m) (ow := ow) (nv := nv) (z1 := dA m t) (z3 := dB m t) (z5 := dC m t) (z7 := dD m t)
    (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (px := px) (ps := ps) (bl := bl) (bc := bc) (i3 := t) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := 0) (tq := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := k8) f hf how pa' pb' pc' pd'
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have q1 := (LS.Run.assign (a := NU) (X 30) (emul (ev (X 21)) (eeq (ev (X 8)) (ec 0))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (dA m t) (dB m t) (dC m t) (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 (lslotV m (arr (m + 1) f m) ow nv (rd ow (nv + 1) (dA m t)) (rd ow (nv + 1) (f (dA m t)))) px ps bl bc t c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (dA m t) (dB m t) (dC m t) (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 (lslotV m (arr (m + 1) f m) ow nv (rd ow (nv + 1) (dA m t)) (rd ow (nv + 1) (f (dA m t)))) px ps bl bc t c3 r3 s3 (lslotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp <;> rfl)
  replace q1 := q1.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have q2 := (LS.Run.assign (a := NU) (X 21) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (dA m t) (dB m t) (dC m t) (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 (lslotV m (arr (m + 1) f m) ow nv (rd ow (nv + 1) (dA m t)) (rd ow (nv + 1) (f (dA m t)))) px ps bl bc t c3 r3 s3 (lslotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (dA m t) (dB m t) (dC m t) (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 (lslotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp <;> rfl)
  replace q2 := q2.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have q3 := (LS.Run.assign (a := NU) (X 5) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (dA m t) (dB m t) (dC m t) (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 (lslotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 (dB m t) (dC m t) (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 (lslotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp <;> rfl)
  replace q3 := q3.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have q4 := (LS.Run.assign (a := NU) (X 6) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 (dB m t) (dC m t) (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 (lslotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 (dC m t) (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 (lslotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp <;> rfl)
  replace q4 := q4.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have q5 := (LS.Run.assign (a := NU) (X 7) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 (dC m t) (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 (lslotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 (lslotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp <;> rfl)
  replace q5 := q5.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have q6 := (LS.Run.assign (a := NU) (X 8) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 (lslotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc t c3 r3 s3 (lslotC m f ow nv t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp <;> rfl)
  replace q6 := q6.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  refine (h1.seq (h2.seq (q1.seq (q2.seq (q3.seq (q4.seq (q5.seq (q6)))))))).mono ?_ le_rfl
  omega
end LSlotS

/-- `b₃ := [`code `i₃` is an inverse l-switching at the current pairing landing in stratum `(bl, jj)`]`. -/
def linvS : LS NU :=
  .seq decL (.seq (.assign (X 42) (eeq (ev (X 8)) (ec 0))) (.seq (.assign (X 8) (ec 0)) (.seq linvCore
    (.seq (.assign (X 30) (emul (ev (X 30)) (ev (X 42)))) (.assign (X 42) (ec 0))))))

/-- The inverse l-test at code `t`. -/
def linvC (m : ℕ) (f : ℕ → ℕ) (ow nv L J t : ℕ) : ℕ :=
  linvW m f (repL f (dA m t) (dB m t) (dC m t)) ow nv L J (dA m t) (dB m t) (dC m t) * (decide (dD m t = 0)).toNat

theorem linvC_le (m : ℕ) (f : ℕ → ℕ) (ow nv L J t : ℕ) : linvC m f ow nv L J t ≤ 1 :=
  mul_toNat_le_one _ (linvW_le _ _ _ _ _ _ _ _ _ _)

section LInvS
variable {m ow nv t jj m4 cc rr zz bl bc c3 r3 s3 m2 dl sq k0 k1 k2 k3 k4 k5 k6 : ℕ} (f : ℕ → ℕ)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_linvS (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (ht : t < m ^ 4)
    (hx : ∀ v ∈ [jj, m4, cc, rr, zz, bl, bc, c3, r3, s3, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6], v ≤ VU m nv) :
    LS.Run linvS (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc t c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 0 0))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc t c3 r3 s3 (linvC m f ow nv bl jj t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 0 0))
      (60 + 5000 + 50000 * (m + nv + 1) ^ 4) (Nat.size (VU m nv)) := by
  have hx0 := hx
  simp only [List.forall_mem_cons, and_true] at hx0
  obtain ⟨x_jj, x_m4, x_cc, x_rr, x_zz, x_bl, x_bc, x_c3, x_r3, x_s3, x_m2, x_dl, x_sq, x_k0, x_k1, x_k2, x_k3, x_k4, x_k5, x_k6⟩ := hx0
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at ht
    · exact h
  have hm4 : m ^ 4 ≤ VU m nv := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU m nv (by norm_num))
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hFV := arr_le_VU (nv := nv) hf1
  have how' := (VT_le_VU m nv).trans' how
  have hlc := linvC_le m f ow nv bl jj t
  have hlw := linvW_le m f (repL f (dA m t) (dB m t) (dC m t)) ow nv bl jj (dA m t) (dB m t) (dC m t)
  have hdd : (decide (dD m t = 0)).toNat ≤ 1 := Bool.toNat_le _
  have pa' : dA m t < m := Nat.mod_lt _ hm0
  have pb' : dB m t < m := Nat.mod_lt _ hm0
  have pc' : dC m t < m := Nat.mod_lt _ hm0
  have pd' : dD m t < m := Nat.mod_lt _ hm0
  have h1 := run_decL (m := m) (pa := arr (m + 1) f m) (ow := ow) (nv := nv) (t := t) (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (y1 := 0) (y3 := 0) (y5 := 0) (y7 := 0) (g1 := 0) (g3 := 0) (g5 := 0) (g7 := 0) (h1 := 0) (h3 := 0) (h5 := 0) (h7 := 0) (fl := 0) (px := 0) (ps := 0) (bl := bl) (bc := bc) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := 0) (k8 := 0) (arr_le_VT hf1) how (by omega)
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have q1 := (LS.Run.assign (a := NU) (X 42) (eeq (ev (X 8)) (ec 0)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (dA m t) (dB m t) (dC m t) (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc t c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 0 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (dA m t) (dB m t) (dC m t) (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc t c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 ((decide (dD m t = 0)).toNat) 0)) (by usimp <;> rfl)
  replace q1 := q1.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have q2 := (LS.Run.assign (a := NU) (X 8) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (dA m t) (dB m t) (dC m t) (dD m t) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc t c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 ((decide (dD m t = 0)).toNat) 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (dA m t) (dB m t) (dC m t) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc t c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 ((decide (dD m t = 0)).toNat) 0)) (by usimp <;> rfl)
  replace q2 := q2.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have wq1 := run_linvCore (m := m) (ow := ow) (nv := nv) (a := dA m t) (b := dB m t) (c := dC m t) (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (bl := bl) (bc := bc) (i3 := t) (c3 := c3) (r3 := r3) (s3 := s3) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := (decide (dD m t = 0)).toNat) f (repL f (dA m t) (dB m t) (dC m t)) hf rfl how pa' pb' pc'
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have wq2 := (LS.Run.assign (a := NU) (X 30) (emul (ev (X 30)) (ev (X 42))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc t c3 r3 s3 (linvW m f (repL f (dA m t) (dB m t) (dC m t)) ow nv bl jj (dA m t) (dB m t) (dC m t)) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 ((decide (dD m t = 0)).toNat) 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc t c3 r3 s3 (linvC m f ow nv bl jj t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 ((decide (dD m t = 0)).toNat) 0)) (by usimp <;> rfl)
  replace wq2 := wq2.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have wq3 := (LS.Run.assign (a := NU) (X 42) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc t c3 r3 s3 (linvC m f ow nv bl jj t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 ((decide (dD m t = 0)).toNat) 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc t c3 r3 s3 (linvC m f ow nv bl jj t) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 0 0)) (by usimp <;> rfl)
  replace wq3 := wq3.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  refine (h1.seq (q1.seq (q2.seq (wq1.seq (wq2.seq (wq3)))))).mono ?_ le_rfl
  omega
end LInvS


/-- The l-slot test as a predicate on codes. -/
def lslotPr (m : ℕ) (f : ℕ → ℕ) (ow nv t : ℕ) : Bool := decide (lslotC m f ow nv t = 1)

section lslotScan
variable {m ow nv r jj cc rr zz px ps bl bc m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 : ℕ} (f : ℕ → ℕ)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_lslotScan (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hr : r ≤ VU m nv)
    (hx : ∀ v ∈ [jj, cc, rr, zz, px, ps, bl, bc, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ VU m nv) :
    LS.Run (scanL lslotS (X 26) (X 27) (X 28) (X 29) (X 30) (X 1)) (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj (m ^ 4) cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc 0 0 r 0 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj (m ^ 4) cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc (m ^ 4) (Nat.count (fun t => lslotPr m f ow nv t = true) (m ^ 4)) r (scSel (lslotPr m f ow nv ) r (m ^ 4)) 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (12 + m ^ 4 * ((60 + (144 * m + 216 + (50) + 36) + 6000) + 80)) (Nat.size (VU m nv)) := by
  have hx0 := hx
  simp only [List.forall_mem_cons, and_true] at hx0
  obtain ⟨x_jj, x_cc, x_rr, x_zz, x_px, x_ps, x_bl, x_bc, x_m2, x_dl, x_sq, x_k0, x_k1, x_k2, x_k3, x_k4, x_k5, x_k6, x_k7, x_k8⟩ := hx0
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hm4 : m ^ 4 ≤ VU m nv := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU m nv (by norm_num))
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hFV := arr_le_VU (nv := nv) hf1
  have how' := (VT_le_VU m nv).trans' how
  have h := LS.Run.scanL (P := lslotS) (i := X 26) (c := X 27) (r := X 28) (s := X 29) (b := X 30) (N := X 1)
    (lslotPr m f ow nv ) (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj (m ^ 4) cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc 0 0 r 0 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (SP := 60 + (144 * m + 216 + (50) + 36) + 6000) (W := Nat.size (VU m nv))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by usimp)
    (fun cv sv t h1 h2 h3 => by
      rw [scSt_uS3]
      usimp at h3
      have := (run_lslotS (m := m) (ow := ow) (nv := nv) (t := t) (jj := jj) (m4 := (m ^ 4)) (cc := cc) (rr := rr) (zz := zz) (px := px) (ps := ps) (bl := bl) (bc := bc) (c3 := cv) (r3 := r) (s3 := sv) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := k8) f hf how h3
        (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)).exec
      rw [this]; usimp; rw [lslotPr, toNat_decide_eq_one (lslotC_le _ _ _ _ _)])
    (fun cv sv t h1 h2 h3 => by
      rw [scSt_uS3]
      usimp at h3
      refine (run_lslotS (m := m) (ow := ow) (nv := nv) (t := t) (jj := jj) (m4 := (m ^ 4)) (cc := cc) (rr := rr) (zz := zz) (px := px) (ps := ps) (bl := bl) (bc := bc) (c3 := cv) (r3 := r) (s3 := sv) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := k8) f hf how h3
        (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)).congr_out ?_
      usimp; rw [lslotPr, toNat_decide_eq_one (lslotC_le _ _ _ _ _)])
    (by utac) (one_le_size_VU m nv)
  rw [scSt_uS3] at h
  usimp at h
  exact h
end lslotScan

/-- The inverse l-test as a predicate on codes. -/
def linvPr (m : ℕ) (f : ℕ → ℕ) (ow nv L J t : ℕ) : Bool := decide (linvC m f ow nv L J t = 1)

section linvScan
variable {m ow nv r jj cc rr zz bl bc m2 dl sq k0 k1 k2 k3 k4 k5 k6 : ℕ} (f : ℕ → ℕ)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_linvScan (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hr : r ≤ VU m nv)
    (hx : ∀ v ∈ [jj, cc, rr, zz, bl, bc, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6], v ≤ VU m nv) :
    LS.Run (scanL linvS (X 26) (X 27) (X 28) (X 29) (X 30) (X 1)) (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj (m ^ 4) cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc 0 0 r 0 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 0 0))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj (m ^ 4) cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc (m ^ 4) (Nat.count (fun t => linvPr m f ow nv bl jj t = true) (m ^ 4)) r (scSel (linvPr m f ow nv bl jj) r (m ^ 4)) 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 0 0))
      (12 + m ^ 4 * ((60 + 5000 + 50000 * (m + nv + 1) ^ 4) + 80)) (Nat.size (VU m nv)) := by
  have hx0 := hx
  simp only [List.forall_mem_cons, and_true] at hx0
  obtain ⟨x_jj, x_cc, x_rr, x_zz, x_bl, x_bc, x_m2, x_dl, x_sq, x_k0, x_k1, x_k2, x_k3, x_k4, x_k5, x_k6⟩ := hx0
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hm4 : m ^ 4 ≤ VU m nv := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU m nv (by norm_num))
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hFV := arr_le_VU (nv := nv) hf1
  have how' := (VT_le_VU m nv).trans' how
  have h := LS.Run.scanL (P := linvS) (i := X 26) (c := X 27) (r := X 28) (s := X 29) (b := X 30) (N := X 1)
    (linvPr m f ow nv bl jj ) (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj (m ^ 4) cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc 0 0 r 0 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 0 0)) (SP := 60 + 5000 + 50000 * (m + nv + 1) ^ 4) (W := Nat.size (VU m nv))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by usimp)
    (fun cv sv t h1 h2 h3 => by
      rw [scSt_uS3]
      usimp at h3
      have := (run_linvS (m := m) (ow := ow) (nv := nv) (t := t) (jj := jj) (m4 := (m ^ 4)) (cc := cc) (rr := rr) (zz := zz) (bl := bl) (bc := bc) (c3 := cv) (r3 := r) (s3 := sv) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) f hf how h3
        (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)).exec
      rw [this]; usimp; rw [linvPr, toNat_decide_eq_one (linvC_le _ _ _ _ _ _ _)])
    (fun cv sv t h1 h2 h3 => by
      rw [scSt_uS3]
      usimp at h3
      refine (run_linvS (m := m) (ow := ow) (nv := nv) (t := t) (jj := jj) (m4 := (m ^ 4)) (cc := cc) (rr := rr) (zz := zz) (bl := bl) (bc := bc) (c3 := cv) (r3 := r) (s3 := sv) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) f hf how h3
        (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)).congr_out ?_
      usimp; rw [linvPr, toNat_decide_eq_one (linvC_le _ _ _ _ _ _ _)])
    (by utac) (one_le_size_VU m nv)
  rw [scSt_uS3] at h
  usimp at h
  exact h
end linvScan

end

end FullParams

end RegularSampling
