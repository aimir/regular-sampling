/-
  M5, switching samplers (FB′): the l-switching predicates and re-pairing on the step's registers.

  An l-slot `(z₁, z₂, z₃)` sits in the point registers `z₁, z₃, z₅`: `lslotP` tests that `z₁` is a loop point,
  `lvalidP` the validity of the l-switching (five distinct vertices, two single edges, three non-edges), and `lRepCore`
  writes the re-paired array `repL`.
-/
import RegularSampling.Full.FBStepRep

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp

noncomputable section

/-- `[z₁` is a loop point`]`: the owners of `z₁` and of its partner agree. -/
def lslotV (m pa ow nv g1 h1 : ℕ) : ℕ :=
  (decide (g1 = h1)).toNat

theorem lslotV_le (m pa ow nv g1 h1 : ℕ) : lslotV m pa ow nv g1 h1 ≤ 1 := by
  unfold lslotV
  repeat (first | apply mul_toNat_le_one | exact Bool.toNat_le _)

def lslotPCore : LS NU :=
  .assign (X 21) (eeq (ev (X 13)) (ev (X 17)))

def lslotP : LS NU := .seq ptGets (.seq lslotPCore ptClr)

section lslotPRun
variable {m pa ow nv jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 : ℕ}

set_option maxHeartbeats 1000000 in
theorem run_lslotPCore (hpa : pa ≤ VT m nv) (how : ow ≤ VT m nv) (hg : ∀ v ∈ [g1, g3, g5, g7, h1, h3, h5, h7], v ≤ nv)
    (hx : ∀ v ∈ [jj, m4, cc, rr, zz, z1, z3, z5, z7, y1, y3, y5, y7, g1, g3, g5, g7, h1, h3, h5, h7, px, ps, bl, bc, i3, c3, r3, s3, b3, tq, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ VU m nv) :
    LS.Run lslotPCore (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 0 px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 (lslotV m pa ow nv g1 h1) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (50) (Nat.size (VU m nv)) := by
  simp only [List.forall_mem_cons, and_true] at hx hg
  obtain ⟨x_jj, x_m4, x_cc, x_rr, x_zz, x_z1, x_z3, x_z5, x_z7, x_y1, x_y3, x_y5, x_y7, x_g1, x_g3, x_g5, x_g7, x_h1, x_h3, x_h5, x_h7, x_px, x_ps, x_bl, x_bc, x_i3, x_c3, x_r3, x_s3, x_b3, x_tq, x_m2, x_dl, x_sq, x_k0, x_k1, x_k2, x_k3, x_k4, x_k5, x_k6, x_k7, x_k8⟩ := hx
  obtain ⟨n_g1, n_g3, n_g5, n_g7, n_h1, n_h3, n_h5, n_h7⟩ := hg
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hpa' := (VT_le_VU m nv).trans' hpa
  have how' := (VT_le_VU m nv).trans' how
  have a1 := LS.Run.assign (a := NU) (X 21) (eeq (ev (X 13)) (ev (X 17))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 0 px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)
  usimp at a1
  refine a1.mono ?_ le_rfl
  simp only [emul, ev, ec, eeq, eeqz, epos, elt, eadd, esub, ene, RM.LE.steps]
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem run_lslotP (hpa : pa ≤ VT m nv) (how : ow ≤ VT m nv) (hz1 : z1 < m) (hz3 : z3 < m) (hz5 : z5 < m)
    (hz7 : z7 < m) (hx : ∀ v ∈ [jj, m4, cc, rr, zz, px, ps, bl, bc, i3, c3, r3, s3, b3, tq, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ VU m nv) :
    LS.Run lslotP (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 0 (lslotV m pa ow nv (rd ow (nv + 1) z1) (rd ow (nv + 1) (rd pa (m + 1) z1))) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (144 * m + 216 + (50) + 36) (Nat.size (VU m nv)) := by
  have hx0 := hx
  simp only [List.forall_mem_cons, and_true] at hx0
  obtain ⟨x_jj, x_m4, x_cc, x_rr, x_zz, x_px, x_ps, x_bl, x_bc, x_i3, x_c3, x_r3, x_s3, x_b3, x_tq, x_m2, x_dl, x_sq, x_k0, x_k1, x_k2, x_k3, x_k4, x_k5, x_k6, x_k7, x_k8⟩ := hx0
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have e1 : rd pa (m + 1) z1 < m + 1 := rd_lt _ _ _ (by omega)
  have e3 : rd pa (m + 1) z3 < m + 1 := rd_lt _ _ _ (by omega)
  have e5 : rd pa (m + 1) z5 < m + 1 := rd_lt _ _ _ (by omega)
  have e7 : rd pa (m + 1) z7 < m + 1 := rd_lt _ _ _ (by omega)
  have bq1 : rd ow (nv + 1) z1 < nv + 1 := rd_lt _ _ _ (by omega)
  have bq3 : rd ow (nv + 1) z3 < nv + 1 := rd_lt _ _ _ (by omega)
  have bq5 : rd ow (nv + 1) z5 < nv + 1 := rd_lt _ _ _ (by omega)
  have bq7 : rd ow (nv + 1) z7 < nv + 1 := rd_lt _ _ _ (by omega)
  have br1 : rd ow (nv + 1) (rd pa (m + 1) z1) < nv + 1 := rd_lt _ _ _ (by omega)
  have br3 : rd ow (nv + 1) (rd pa (m + 1) z3) < nv + 1 := rd_lt _ _ _ (by omega)
  have br5 : rd ow (nv + 1) (rd pa (m + 1) z5) < nv + 1 := rd_lt _ _ _ (by omega)
  have br7 : rd ow (nv + 1) (rd pa (m + 1) z7) < nv + 1 := rd_lt _ _ _ (by omega)
  have hV := lslotV_le m pa ow nv (rd ow (nv + 1) z1) (rd ow (nv + 1) (rd pa (m + 1) z1))
  have a0 := run_ptGets (fl := 0) hpa how hz1 hz3 hz5 hz7 (by omega) hx
  have a1 := run_lslotPCore (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (z1 := z1) (z3 := z3) (z5 := z5) (z7 := z7) (y1 := (rd pa (m + 1) z1)) (y3 := (rd pa (m + 1) z3)) (y5 := (rd pa (m + 1) z5)) (y7 := (rd pa (m + 1) z7)) (g1 := (rd ow (nv + 1) z1)) (g3 := (rd ow (nv + 1) z3)) (g5 := (rd ow (nv + 1) z5)) (g7 := (rd ow (nv + 1) z7)) (h1 := (rd ow (nv + 1) (rd pa (m + 1) z1))) (h3 := (rd ow (nv + 1) (rd pa (m + 1) z3))) (h5 := (rd ow (nv + 1) (rd pa (m + 1) z5))) (h7 := (rd ow (nv + 1) (rd pa (m + 1) z7))) (px := px) (ps := ps) (bl := bl) (bc := bc) (i3 := i3) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := b3) (tq := tq) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := k8) hpa how
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have a2 := run_ptClr (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (z1 := z1) (z3 := z3) (z5 := z5) (z7 := z7) (y1 := (rd pa (m + 1) z1)) (y3 := (rd pa (m + 1) z3)) (y5 := (rd pa (m + 1) z5)) (y7 := (rd pa (m + 1) z7)) (g1 := (rd ow (nv + 1) z1)) (g3 := (rd ow (nv + 1) z3)) (g5 := (rd ow (nv + 1) z5)) (g7 := (rd ow (nv + 1) z7)) (h1 := (rd ow (nv + 1) (rd pa (m + 1) z1))) (h3 := (rd ow (nv + 1) (rd pa (m + 1) z3))) (h5 := (rd ow (nv + 1) (rd pa (m + 1) z5))) (h7 := (rd ow (nv + 1) (rd pa (m + 1) z7))) (fl := (lslotV m pa ow nv (rd ow (nv + 1) z1) (rd ow (nv + 1) (rd pa (m + 1) z1)))) (px := px) (ps := ps) (bl := bl) (bc := bc) (i3 := i3) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := b3) (tq := tq) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := k8) hpa how
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  exact a0.seq (a1.seq a2)
end lslotPRun

/-- `[`the l-slot is valid`]`: five distinct vertices, two single edges, three non-edges. -/
def lvalidV (m pa ow nv g1 g3 h3 g5 h5 : ℕ) : ℕ :=
  (decide (g1 ≠ g3)).toNat * (decide (g1 ≠ h3)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g3 ≠ h3)).toNat * (decide (g3 ≠ g5)).toNat * (decide (g3 ≠ h5)).toNat * (decide (h3 ≠ g5)).toNat * (decide (h3 ≠ h5)).toNat * (decide (g5 ≠ h5)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g3 h3 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g5 h5 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g1 g3 = 0)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g1 g5 = 0)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) h3 h5 = 0)).toNat

theorem lvalidV_le (m pa ow nv g1 g3 h3 g5 h5 : ℕ) : lvalidV m pa ow nv g1 g3 h3 g5 h5 ≤ 1 := by
  unfold lvalidV
  repeat (first | apply mul_toNat_le_one | exact Bool.toNat_le _)

def lvalidPCore : LS NU :=
  .seq (.assign (X 21) (emul (emul (emul (emul (emul (emul (emul (emul (emul (ene (ev (X 13)) (ev (X 14))) (ene (ev (X 13)) (ev (X 18)))) (ene (ev (X 13)) (ev (X 15)))) (ene (ev (X 13)) (ev (X 19)))) (ene (ev (X 14)) (ev (X 18)))) (ene (ev (X 14)) (ev (X 15)))) (ene (ev (X 14)) (ev (X 19)))) (ene (ev (X 18)) (ev (X 15)))) (ene (ev (X 18)) (ev (X 19)))) (ene (ev (X 15)) (ev (X 19))))) (.seq (mchk (X 14) (X 18) 1) (.seq (mchk (X 15) (X 19) 1) (.seq (mchk (X 13) (X 14) 0) (.seq (mchk (X 13) (X 15) 0) (mchk (X 18) (X 19) 0)))))

def lvalidP : LS NU := .seq ptGets (.seq lvalidPCore ptClr)

section lvalidPRun
variable {m pa ow nv jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 : ℕ}

set_option maxHeartbeats 2000000 in
theorem run_lvalidPCore (hpa : pa ≤ VT m nv) (how : ow ≤ VT m nv) (hg : ∀ v ∈ [g1, g3, g5, g7, h1, h3, h5, h7], v ≤ nv)
    (hx : ∀ v ∈ [jj, m4, cc, rr, zz, z1, z3, z5, z7, y1, y3, y5, y7, g1, g3, g5, g7, h1, h3, h5, h7, px, ps, bl, bc, i3, c3, r3, s3, b3, tq, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ VU m nv) :
    LS.Run lvalidPCore (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 0 px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 (lvalidV m pa ow nv g1 g3 h3 g5 h5) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (400 + 5 * (12 + m * (36 * m + 200) + 100)) (Nat.size (VU m nv)) := by
  simp only [List.forall_mem_cons, and_true] at hx hg
  obtain ⟨x_jj, x_m4, x_cc, x_rr, x_zz, x_z1, x_z3, x_z5, x_z7, x_y1, x_y3, x_y5, x_y7, x_g1, x_g3, x_g5, x_g7, x_h1, x_h3, x_h5, x_h7, x_px, x_ps, x_bl, x_bc, x_i3, x_c3, x_r3, x_s3, x_b3, x_tq, x_m2, x_dl, x_sq, x_k0, x_k1, x_k2, x_k3, x_k4, x_k5, x_k6, x_k7, x_k8⟩ := hx
  obtain ⟨n_g1, n_g3, n_g5, n_g7, n_h1, n_h3, n_h5, n_h7⟩ := hg
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hpa' := (VT_le_VU m nv).trans' hpa
  have how' := (VT_le_VU m nv).trans' how
  have a1 := LS.Run.assign (a := NU) (X 21) (emul (emul (emul (emul (emul (emul (emul (emul (emul (ene (ev (X 13)) (ev (X 14))) (ene (ev (X 13)) (ev (X 18)))) (ene (ev (X 13)) (ev (X 15)))) (ene (ev (X 13)) (ev (X 19)))) (ene (ev (X 14)) (ev (X 18)))) (ene (ev (X 14)) (ev (X 15)))) (ene (ev (X 14)) (ev (X 19)))) (ene (ev (X 18)) (ev (X 15)))) (ene (ev (X 18)) (ev (X 19)))) (ene (ev (X 15)) (ev (X 19)))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 0 px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)
  usimp at a1
  have hf0 : (decide (g1 ≠ g3)).toNat * (decide (g1 ≠ h3)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g3 ≠ h3)).toNat * (decide (g3 ≠ g5)).toNat * (decide (g3 ≠ h5)).toNat * (decide (h3 ≠ g5)).toNat * (decide (h3 ≠ h5)).toNat * (decide (g5 ≠ h5)).toNat ≤ 1 := by repeat (first | apply mul_toNat_le_one | exact Bool.toNat_le _)
  have ck0 := run_mchk 14 18 1 (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 ((decide (g1 ≠ g3)).toNat * (decide (g1 ≠ h3)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g3 ≠ h3)).toNat * (decide (g3 ≠ g5)).toNat * (decide (g3 ≠ h5)).toNat * (decide (h3 ≠ g5)).toNat * (decide (h3 ≠ h5)).toNat * (decide (g5 ≠ h5)).toNat) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) hpa how
    (by usimp; omega) (by usimp; omega) (by xtac)
  usimp at ck0
  have hf1 : (decide (g1 ≠ g3)).toNat * (decide (g1 ≠ h3)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g3 ≠ h3)).toNat * (decide (g3 ≠ g5)).toNat * (decide (g3 ≠ h5)).toNat * (decide (h3 ≠ g5)).toNat * (decide (h3 ≠ h5)).toNat * (decide (g5 ≠ h5)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g3 h3 = 1)).toNat ≤ 1 := by repeat (first | apply mul_toNat_le_one | exact Bool.toNat_le _)
  have ck1 := run_mchk 15 19 1 (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 ((decide (g1 ≠ g3)).toNat * (decide (g1 ≠ h3)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g3 ≠ h3)).toNat * (decide (g3 ≠ g5)).toNat * (decide (g3 ≠ h5)).toNat * (decide (h3 ≠ g5)).toNat * (decide (h3 ≠ h5)).toNat * (decide (g5 ≠ h5)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g3 h3 = 1)).toNat) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) hpa how
    (by usimp; omega) (by usimp; omega) (by xtac)
  usimp at ck1
  have hf2 : (decide (g1 ≠ g3)).toNat * (decide (g1 ≠ h3)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g3 ≠ h3)).toNat * (decide (g3 ≠ g5)).toNat * (decide (g3 ≠ h5)).toNat * (decide (h3 ≠ g5)).toNat * (decide (h3 ≠ h5)).toNat * (decide (g5 ≠ h5)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g3 h3 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g5 h5 = 1)).toNat ≤ 1 := by repeat (first | apply mul_toNat_le_one | exact Bool.toNat_le _)
  have ck2 := run_mchk 13 14 0 (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 ((decide (g1 ≠ g3)).toNat * (decide (g1 ≠ h3)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g3 ≠ h3)).toNat * (decide (g3 ≠ g5)).toNat * (decide (g3 ≠ h5)).toNat * (decide (h3 ≠ g5)).toNat * (decide (h3 ≠ h5)).toNat * (decide (g5 ≠ h5)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g3 h3 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g5 h5 = 1)).toNat) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) hpa how
    (by usimp; omega) (by usimp; omega) (by xtac)
  usimp at ck2
  have hf3 : (decide (g1 ≠ g3)).toNat * (decide (g1 ≠ h3)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g3 ≠ h3)).toNat * (decide (g3 ≠ g5)).toNat * (decide (g3 ≠ h5)).toNat * (decide (h3 ≠ g5)).toNat * (decide (h3 ≠ h5)).toNat * (decide (g5 ≠ h5)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g3 h3 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g5 h5 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g1 g3 = 0)).toNat ≤ 1 := by repeat (first | apply mul_toNat_le_one | exact Bool.toNat_le _)
  have ck3 := run_mchk 13 15 0 (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 ((decide (g1 ≠ g3)).toNat * (decide (g1 ≠ h3)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g3 ≠ h3)).toNat * (decide (g3 ≠ g5)).toNat * (decide (g3 ≠ h5)).toNat * (decide (h3 ≠ g5)).toNat * (decide (h3 ≠ h5)).toNat * (decide (g5 ≠ h5)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g3 h3 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g5 h5 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g1 g3 = 0)).toNat) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) hpa how
    (by usimp; omega) (by usimp; omega) (by xtac)
  usimp at ck3
  have hf4 : (decide (g1 ≠ g3)).toNat * (decide (g1 ≠ h3)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g3 ≠ h3)).toNat * (decide (g3 ≠ g5)).toNat * (decide (g3 ≠ h5)).toNat * (decide (h3 ≠ g5)).toNat * (decide (h3 ≠ h5)).toNat * (decide (g5 ≠ h5)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g3 h3 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g5 h5 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g1 g3 = 0)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g1 g5 = 0)).toNat ≤ 1 := by repeat (first | apply mul_toNat_le_one | exact Bool.toNat_le _)
  have ck4 := run_mchk 18 19 0 (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 ((decide (g1 ≠ g3)).toNat * (decide (g1 ≠ h3)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g3 ≠ h3)).toNat * (decide (g3 ≠ g5)).toNat * (decide (g3 ≠ h5)).toNat * (decide (h3 ≠ g5)).toNat * (decide (h3 ≠ h5)).toNat * (decide (g5 ≠ h5)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g3 h3 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g5 h5 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g1 g3 = 0)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g1 g5 = 0)).toNat) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) hpa how
    (by usimp; omega) (by usimp; omega) (by xtac)
  usimp at ck4
  refine (a1.seq (ck0.seq (ck1.seq (ck2.seq (ck3.seq (ck4)))))).mono ?_ le_rfl
  simp only [emul, ev, ec, eeq, eeqz, epos, elt, eadd, esub, ene, RM.LE.steps]
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem run_lvalidP (hpa : pa ≤ VT m nv) (how : ow ≤ VT m nv) (hz1 : z1 < m) (hz3 : z3 < m) (hz5 : z5 < m)
    (hz7 : z7 < m) (hx : ∀ v ∈ [jj, m4, cc, rr, zz, px, ps, bl, bc, i3, c3, r3, s3, b3, tq, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ VU m nv) :
    LS.Run lvalidP (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 0 (lvalidV m pa ow nv (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) (rd ow (nv + 1) (rd pa (m + 1) z3)) (rd ow (nv + 1) z5) (rd ow (nv + 1) (rd pa (m + 1) z5))) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (144 * m + 216 + (400 + 5 * (12 + m * (36 * m + 200) + 100)) + 36) (Nat.size (VU m nv)) := by
  have hx0 := hx
  simp only [List.forall_mem_cons, and_true] at hx0
  obtain ⟨x_jj, x_m4, x_cc, x_rr, x_zz, x_px, x_ps, x_bl, x_bc, x_i3, x_c3, x_r3, x_s3, x_b3, x_tq, x_m2, x_dl, x_sq, x_k0, x_k1, x_k2, x_k3, x_k4, x_k5, x_k6, x_k7, x_k8⟩ := hx0
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have e1 : rd pa (m + 1) z1 < m + 1 := rd_lt _ _ _ (by omega)
  have e3 : rd pa (m + 1) z3 < m + 1 := rd_lt _ _ _ (by omega)
  have e5 : rd pa (m + 1) z5 < m + 1 := rd_lt _ _ _ (by omega)
  have e7 : rd pa (m + 1) z7 < m + 1 := rd_lt _ _ _ (by omega)
  have bq1 : rd ow (nv + 1) z1 < nv + 1 := rd_lt _ _ _ (by omega)
  have bq3 : rd ow (nv + 1) z3 < nv + 1 := rd_lt _ _ _ (by omega)
  have bq5 : rd ow (nv + 1) z5 < nv + 1 := rd_lt _ _ _ (by omega)
  have bq7 : rd ow (nv + 1) z7 < nv + 1 := rd_lt _ _ _ (by omega)
  have br1 : rd ow (nv + 1) (rd pa (m + 1) z1) < nv + 1 := rd_lt _ _ _ (by omega)
  have br3 : rd ow (nv + 1) (rd pa (m + 1) z3) < nv + 1 := rd_lt _ _ _ (by omega)
  have br5 : rd ow (nv + 1) (rd pa (m + 1) z5) < nv + 1 := rd_lt _ _ _ (by omega)
  have br7 : rd ow (nv + 1) (rd pa (m + 1) z7) < nv + 1 := rd_lt _ _ _ (by omega)
  have hV := lvalidV_le m pa ow nv (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) (rd ow (nv + 1) (rd pa (m + 1) z3)) (rd ow (nv + 1) z5) (rd ow (nv + 1) (rd pa (m + 1) z5))
  have a0 := run_ptGets (fl := 0) hpa how hz1 hz3 hz5 hz7 (by omega) hx
  have a1 := run_lvalidPCore (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (z1 := z1) (z3 := z3) (z5 := z5) (z7 := z7) (y1 := (rd pa (m + 1) z1)) (y3 := (rd pa (m + 1) z3)) (y5 := (rd pa (m + 1) z5)) (y7 := (rd pa (m + 1) z7)) (g1 := (rd ow (nv + 1) z1)) (g3 := (rd ow (nv + 1) z3)) (g5 := (rd ow (nv + 1) z5)) (g7 := (rd ow (nv + 1) z7)) (h1 := (rd ow (nv + 1) (rd pa (m + 1) z1))) (h3 := (rd ow (nv + 1) (rd pa (m + 1) z3))) (h5 := (rd ow (nv + 1) (rd pa (m + 1) z5))) (h7 := (rd ow (nv + 1) (rd pa (m + 1) z7))) (px := px) (ps := ps) (bl := bl) (bc := bc) (i3 := i3) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := b3) (tq := tq) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := k8) hpa how
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have a2 := run_ptClr (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (z1 := z1) (z3 := z3) (z5 := z5) (z7 := z7) (y1 := (rd pa (m + 1) z1)) (y3 := (rd pa (m + 1) z3)) (y5 := (rd pa (m + 1) z5)) (y7 := (rd pa (m + 1) z7)) (g1 := (rd ow (nv + 1) z1)) (g3 := (rd ow (nv + 1) z3)) (g5 := (rd ow (nv + 1) z5)) (g7 := (rd ow (nv + 1) z7)) (h1 := (rd ow (nv + 1) (rd pa (m + 1) z1))) (h3 := (rd ow (nv + 1) (rd pa (m + 1) z3))) (h5 := (rd ow (nv + 1) (rd pa (m + 1) z5))) (h7 := (rd ow (nv + 1) (rd pa (m + 1) z7))) (fl := (lvalidV m pa ow nv (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) (rd ow (nv + 1) (rd pa (m + 1) z3)) (rd ow (nv + 1) z5) (rd ow (nv + 1) (rd pa (m + 1) z5)))) (px := px) (ps := ps) (bl := bl) (bc := bc) (i3 := i3) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := b3) (tq := tq) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := k8) hpa how
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  exact a0.seq (a1.seq a2)
end lvalidPRun


/-! ### The l-switching re-pairing -/

/-- `{p₁p₂, p₃p₄, p₅p₆} → {p₁p₃, p₂p₅, p₄p₆}` on a pairing function: `a ↔ b`, `f a ↔ c`, `f b ↔ f c`. -/
def repL (f : ℕ → ℕ) (a b c : ℕ) : ℕ → ℕ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update f a b) b a) (f a) c) c (f a)) (f b) (f c)) (f c) (f b)

/-- `px :=` the pairing array with `z₁z₃, y₁z₅, y₃y₅` re-paired. -/
def lRepCore : LS NU :=
  .seq (.assign (X 22) (ev (L 2))) (.seq (setL (X 22) (L 1) (X 5) (X 6) (L 24)) (.seq (setL (X 22) (L 1) (X 6) (X 5) (L 24))
    (.seq (setL (X 22) (L 1) (X 9) (X 7) (L 24)) (.seq (setL (X 22) (L 1) (X 7) (X 9) (L 24))
    (.seq (setL (X 22) (L 1) (X 10) (X 11) (L 24)) (setL (X 22) (L 1) (X 11) (X 10) (L 24)))))))

set_option maxHeartbeats 1000000 in
theorem run_lRepCore {m ow nv : ℕ} (f : ℕ → ℕ) (hf : ∀ s < m, f s < m) (x : Fin 44 → ℕ)
    (hpa : arr (m + 1) f m ≤ VT m nv) (how : ow ≤ VT m nv) (hx : msz x ≤ Nat.size (VU m nv)) (hz1 : x 5 < m)
    (hz3 : x 6 < m) (hz5 : x 7 < m) (hy1 : x 9 = f (x 5)) (hy3 : x 10 = f (x 6)) (hy5 : x 11 = f (x 7)) :
    LS.Run lRepCore (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) x)
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (Function.update x 22 (arr (m + 1) (repL f (x 5) (x 6) (x 7)) m)))
      (6 * (12 * m + 40) + 10) (Nat.size (VU m nv)) := by
  have hm : m + nv + 2 ≤ VT m nv := le_VT le_rfl
  have hVV := VT_le_VU m nv
  have h2 := twice_pow_le_VU m nv
  have hszA : ∀ g : ℕ → ℕ, (∀ s < m, g s < m + 1) → Nat.size (arr (m + 1) g m) ≤ Nat.size (VU m nv) := by
    intro g hg; exact Nat.size_le_size (by have := arr_le hg (by omega : 1 ≤ m + 1); omega)
  have hxA : ∀ g : ℕ → ℕ, (∀ s < m, g s < m + 1) → msz (Function.update x 22 (arr (m + 1) g m)) ≤ Nat.size (VU m nv) :=
    fun g hg => RM.msz_update_le' hx 22 (hszA g hg)
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hy1' : f (x 5) < m := hf _ hz1
  have hy3' : f (x 6) < m := hf _ hz3
  have hy5' : f (x 7) < m := hf _ hz5
  have a0 := LS.Run.assign (a := NU) (X 22) (ev (L 2)) (W := Nat.size (VU m nv)) (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) x)
    (msz_uS_of (by ttac) hx)
  usimp at a0
  have hg0 : ∀ s < m, (f) s < m + 1 := hf1
  have a1 := (run_setPX (pa := arr (m + 1) f m) (f) hg0 5 6 (Function.update x 22 (arr (m + 1) (f) m)) hpa how
    (hxA _ hg0) (by simp) (by simp; omega) (by simp; omega)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (Function.update x 22 (arr (m + 1) (Function.update (f) (x 5) (x 6)) m)))
    (by simp [hy1, hy3, hy5])
  have hg1 : ∀ s < m, (Function.update (f) (x 5) (x 6)) s < m + 1 := upd_lt hg0 _ (by omega)
  have a2 := (run_setPX (pa := arr (m + 1) f m) (Function.update (f) (x 5) (x 6)) hg1 6 5 (Function.update x 22 (arr (m + 1) (Function.update (f) (x 5) (x 6)) m)) hpa how
    (hxA _ hg1) (by simp) (by simp; omega) (by simp; omega)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (Function.update x 22 (arr (m + 1) (Function.update (Function.update (f) (x 5) (x 6)) (x 6) (x 5)) m)))
    (by simp [hy1, hy3, hy5])
  have hg2 : ∀ s < m, (Function.update (Function.update (f) (x 5) (x 6)) (x 6) (x 5)) s < m + 1 := upd_lt hg1 _ (by omega)
  have a3 := (run_setPX (pa := arr (m + 1) f m) (Function.update (Function.update (f) (x 5) (x 6)) (x 6) (x 5)) hg2 9 7 (Function.update x 22 (arr (m + 1) (Function.update (Function.update (f) (x 5) (x 6)) (x 6) (x 5)) m)) hpa how
    (hxA _ hg2) (by simp) (by simp; omega) (by simp; omega)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (Function.update x 22 (arr (m + 1) (Function.update (Function.update (Function.update (f) (x 5) (x 6)) (x 6) (x 5)) (f (x 5)) (x 7)) m)))
    (by simp [hy1, hy3, hy5])
  have hg3 : ∀ s < m, (Function.update (Function.update (Function.update (f) (x 5) (x 6)) (x 6) (x 5)) (f (x 5)) (x 7)) s < m + 1 := upd_lt hg2 _ (by omega)
  have a4 := (run_setPX (pa := arr (m + 1) f m) (Function.update (Function.update (Function.update (f) (x 5) (x 6)) (x 6) (x 5)) (f (x 5)) (x 7)) hg3 7 9 (Function.update x 22 (arr (m + 1) (Function.update (Function.update (Function.update (f) (x 5) (x 6)) (x 6) (x 5)) (f (x 5)) (x 7)) m)) hpa how
    (hxA _ hg3) (by simp) (by simp; omega) (by simp; omega)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (Function.update x 22 (arr (m + 1) (Function.update (Function.update (Function.update (Function.update (f) (x 5) (x 6)) (x 6) (x 5)) (f (x 5)) (x 7)) (x 7) (f (x 5))) m)))
    (by simp [hy1, hy3, hy5])
  have hg4 : ∀ s < m, (Function.update (Function.update (Function.update (Function.update (f) (x 5) (x 6)) (x 6) (x 5)) (f (x 5)) (x 7)) (x 7) (f (x 5))) s < m + 1 := upd_lt hg3 _ (by omega)
  have a5 := (run_setPX (pa := arr (m + 1) f m) (Function.update (Function.update (Function.update (Function.update (f) (x 5) (x 6)) (x 6) (x 5)) (f (x 5)) (x 7)) (x 7) (f (x 5))) hg4 10 11 (Function.update x 22 (arr (m + 1) (Function.update (Function.update (Function.update (Function.update (f) (x 5) (x 6)) (x 6) (x 5)) (f (x 5)) (x 7)) (x 7) (f (x 5))) m)) hpa how
    (hxA _ hg4) (by simp) (by simp; omega) (by simp; omega)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (Function.update x 22 (arr (m + 1) (Function.update (Function.update (Function.update (Function.update (Function.update (f) (x 5) (x 6)) (x 6) (x 5)) (f (x 5)) (x 7)) (x 7) (f (x 5))) (f (x 6)) (f (x 7))) m)))
    (by simp [hy1, hy3, hy5])
  have hg5 : ∀ s < m, (Function.update (Function.update (Function.update (Function.update (Function.update (f) (x 5) (x 6)) (x 6) (x 5)) (f (x 5)) (x 7)) (x 7) (f (x 5))) (f (x 6)) (f (x 7))) s < m + 1 := upd_lt hg4 _ (by omega)
  have a6 := (run_setPX (pa := arr (m + 1) f m) (Function.update (Function.update (Function.update (Function.update (Function.update (f) (x 5) (x 6)) (x 6) (x 5)) (f (x 5)) (x 7)) (x 7) (f (x 5))) (f (x 6)) (f (x 7))) hg5 11 10 (Function.update x 22 (arr (m + 1) (Function.update (Function.update (Function.update (Function.update (Function.update (f) (x 5) (x 6)) (x 6) (x 5)) (f (x 5)) (x 7)) (x 7) (f (x 5))) (f (x 6)) (f (x 7))) m)) hpa how
    (hxA _ hg5) (by simp) (by simp; omega) (by simp; omega)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (Function.update x 22 (arr (m + 1) (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (f) (x 5) (x 6)) (x 6) (x 5)) (f (x 5)) (x 7)) (x 7) (f (x 5))) (f (x 6)) (f (x 7))) (f (x 7)) (f (x 6))) m)))
    (by simp [hy1, hy3, hy5])
  refine (a0.seq (a1.seq (a2.seq (a3.seq (a4.seq (a5.seq a6)))))).congr_out ?_ |>.mono ?_ le_rfl
  · rfl
  · simp only [ev, RM.LE.steps]; omega

end

end FullParams

end RegularSampling
