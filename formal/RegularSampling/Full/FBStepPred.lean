/-
  M5, switching samplers: point predicates of FB's switching step on the step registers — the partners and owners of
  a slot's four points (`ptGets`), multiplicity tests (`mchk`), membership in the slot set (`slotP`) and validity
  (`validP`).
-/
import RegularSampling.Full.FBStepBase

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp

noncomputable section

syntax (name := usimpStx) "usimp" (ppSpace Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| usimp $[$loc]?) => `(tactic| simp only [uS_L, uS_X, uS_uL, uS_uX, tS_0, tS_1, tS_2, tS_3, tS_4, tS_5, tS_6, tS_7, tS_8, tS_9, tS_10, tS_11, tS_12, tS_13, tS_14, tS_15, tS_16, tS_17, tS_18, tS_19, tS_20, tS_21, tS_22, tS_23, tS_24, tS_25, tS_u0, tS_u1, tS_u2, tS_u3, tS_u4, tS_u5, tS_u6, tS_u7, tS_u8, tS_u9, tS_u10, tS_u11, tS_u12, tS_u13, tS_u14, tS_u15, tS_u16, tS_u17, tS_u18, tS_u19, tS_u20, tS_u21, tS_u22, tS_u23, tS_u24, tS_u25, xS_0, xS_1, xS_2, xS_3, xS_4, xS_5, xS_6, xS_7, xS_8, xS_9, xS_10, xS_11, xS_12, xS_13, xS_14, xS_15, xS_16, xS_17, xS_18, xS_19, xS_20, xS_21, xS_22, xS_23, xS_24, xS_25, xS_26, xS_27, xS_28, xS_29, xS_30, xS_31, xS_32, xS_33, xS_34, xS_35, xS_36, xS_37, xS_38, xS_39, xS_40, xS_41, xS_42, xS_43, xS_u0, xS_u1, xS_u2, xS_u3, xS_u4, xS_u5, xS_u6, xS_u7, xS_u8, xS_u9, xS_u10, xS_u11, xS_u12, xS_u13, xS_u14, xS_u15, xS_u16, xS_u17, xS_u18, xS_u19, xS_u20, xS_u21, xS_u22, xS_u23, xS_u24, xS_u25, xS_u26, xS_u27, xS_u28, xS_u29, xS_u30, xS_u31, xS_u32, xS_u33, xS_u34, xS_u35, xS_u36, xS_u37, xS_u38, xS_u39, xS_u40, xS_u41, xS_u42, xS_u43, ev_eval, ec_eval, emul_eval, eeq_eval, ene_eval, eadd_eval, esub_eval, ediv_eval, emod_eval, elt_eval] $[$loc]?)

/-- The step's value bound. -/
def VU (m nv : ℕ) : ℕ := (m + nv + 8) ^ (m + nv + 8)

theorem le_VU {m nv x : ℕ} (h : x ≤ m + nv + 8) : x ≤ VU m nv :=
  h.trans (Nat.le_self_pow (by omega) _)

theorem pow_le_VU {m nv B t : ℕ} (hB : B ≤ m + nv + 8) (ht : t ≤ m + nv + 8) : B ^ t ≤ VU m nv :=
  (Nat.pow_le_pow_left hB t).trans (Nat.pow_le_pow_right (by omega) ht)

theorem VT_le_VU (m nv : ℕ) : VT m nv ≤ VU m nv :=
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem poly_le_VU (m nv : ℕ) {k : ℕ} (hk : k ≤ 8) : (m + nv + 8) ^ k ≤ VU m nv :=
  Nat.pow_le_pow_right (by omega) (by omega)

theorem one_le_size_VU (m nv : ℕ) : 1 ≤ Nat.size (VU m nv) := Nat.size_pos.2 (by have := le_VU (m := m) (nv := nv) le_rfl; omega)

/-- Register bounds of step states. -/
theorem msz_uS_tx_le {V : ℕ} {m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 : ℕ}
    (ht : ∀ v ∈ [m, b, pa, ow, bo, nv, lc, bad, dbl, i2, c2, r2, s2, b2, i1, c1, r1, s1, b1, u, w, o1, t, o2, pw, nn], v ≤ V)
    (hx : ∀ v ∈ [jj, m4, cc, rr, zz, z1, z3, z5, z7, y1, y3, y5, y7, g1, g3, g5, g7, h1, h3, h5, h7, fl, px, ps, bl, bc, i3, c3, r3, s3, b3, tq, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ V) :
    msz (uS (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) ≤ Nat.size V := by
  refine (msz_uS_le _ _).trans (max_le (msz_tS_le ht) ?_)
  apply msz_le_size_of_le
  intro k'
  fin_cases k' <;> simp only [xS] <;> exact hx _ (by simp)

/-- Closing register bounds of step states. -/
macro "utac" : tactic => `(tactic| (apply msz_uS_tx_le <;> simp only [List.forall_mem_cons, and_true] <;> (repeat' apply And.intro) <;> (first | exact Nat.zero_le _ | assumption | omega | simp)))
/-- The partners and owners of the slot points: `yᵢ := π zᵢ`, `gᵢ := own zᵢ`, `hᵢ := own yᵢ`. -/
def ptGets : LS NU :=
  .seq (getL (X 9) (L 2) (L 1) (X 5) (L 24)) (.seq (getL (X 10) (L 2) (L 1) (X 6) (L 24)) (.seq (getL (X 11) (L 2) (L 1) (X 7) (L 24)) (.seq (getL (X 12) (L 2) (L 1) (X 8) (L 24)) (.seq (getL (X 13) (L 3) (L 4) (X 5) (L 24)) (.seq (getL (X 14) (L 3) (L 4) (X 6) (L 24)) (.seq (getL (X 15) (L 3) (L 4) (X 7) (L 24)) (.seq (getL (X 16) (L 3) (L 4) (X 8) (L 24)) (.seq (getL (X 17) (L 3) (L 4) (X 9) (L 24)) (.seq (getL (X 18) (L 3) (L 4) (X 10) (L 24)) (.seq (getL (X 19) (L 3) (L 4) (X 11) (L 24)) (getL (X 20) (L 3) (L 4) (X 12) (L 24))))))))))))

def ptClr : LS NU :=
  .seq (.assign (X 9) (ec 0)) (.seq (.assign (X 10) (ec 0)) (.seq (.assign (X 11) (ec 0)) (.seq (.assign (X 12) (ec 0)) (.seq (.assign (X 13) (ec 0)) (.seq (.assign (X 14) (ec 0)) (.seq (.assign (X 15) (ec 0)) (.seq (.assign (X 16) (ec 0)) (.seq (.assign (X 17) (ec 0)) (.seq (.assign (X 18) (ec 0)) (.seq (.assign (X 19) (ec 0)) (.assign (X 20) (ec 0))))))))))))

section Gets
variable {m pa ow nv z1 z3 z5 z7 fl jj m4 cc rr zz px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 : ℕ}

set_option maxHeartbeats 1000000 in
/-- The gathered values. -/
theorem run_ptGets (hpa : pa ≤ VT m nv) (how : ow ≤ VT m nv) (hz1 : z1 < m) (hz3 : z3 < m) (hz5 : z5 < m)
    (hz7 : z7 < m) (hfl : fl ≤ VU m nv) (hx : ∀ v ∈ [jj, m4, cc, rr, zz, px, ps, bl, bc, i3, c3, r3, s3, b3, tq, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ VU m nv) :
    LS.Run ptGets (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) (rd pa (m + 1) z5) (rd pa (m + 1) z7) (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) (rd ow (nv + 1) z5) (rd ow (nv + 1) z7) (rd ow (nv + 1) (rd pa (m + 1) z1)) (rd ow (nv + 1) (rd pa (m + 1) z3)) (rd ow (nv + 1) (rd pa (m + 1) z5)) (rd ow (nv + 1) (rd pa (m + 1) z7)) fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (144 * m + 216) (Nat.size (VU m nv)) := by
  simp only [List.forall_mem_cons, and_true] at hx
  obtain ⟨x_jj, x_m4, x_cc, x_rr, x_zz, x_px, x_ps, x_bl, x_bc, x_i3, x_c3, x_r3, x_s3, x_b3, x_tq, x_m2, x_dl, x_sq, x_k0, x_k1, x_k2, x_k3, x_k4, x_k5, x_k6, x_k7, x_k8⟩ := hx
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hW1 := one_le_size_VU m nv
  have hpa' := (VT_le_VU m nv).trans' hpa
  have how' := (VT_le_VU m nv).trans' how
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
  have a0 := (LS.Run.getL (a := NU) (X 9) (L 2) (L 1) (X 5) (L 24) (by decide) (by decide) (by decide) (by decide)
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp) (W := Nat.size (VU m nv))
    (by utac) hW1 (by usimp; exact Nat.size_le_size (pow_le_VU (by omega) (by omega)))).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) 0 0 0 0 0 0 0 0 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp; rfl)
  have a1 := (LS.Run.getL (a := NU) (X 10) (L 2) (L 1) (X 6) (L 24) (by decide) (by decide) (by decide) (by decide)
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) 0 0 0 0 0 0 0 0 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp) (W := Nat.size (VU m nv))
    (by utac) hW1 (by usimp; exact Nat.size_le_size (pow_le_VU (by omega) (by omega)))).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) 0 0 0 0 0 0 0 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp; rfl)
  have a2 := (LS.Run.getL (a := NU) (X 11) (L 2) (L 1) (X 7) (L 24) (by decide) (by decide) (by decide) (by decide)
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) 0 0 0 0 0 0 0 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp) (W := Nat.size (VU m nv))
    (by utac) hW1 (by usimp; exact Nat.size_le_size (pow_le_VU (by omega) (by omega)))).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) (rd pa (m + 1) z5) 0 0 0 0 0 0 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp; rfl)
  have a3 := (LS.Run.getL (a := NU) (X 12) (L 2) (L 1) (X 8) (L 24) (by decide) (by decide) (by decide) (by decide)
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) (rd pa (m + 1) z5) 0 0 0 0 0 0 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp) (W := Nat.size (VU m nv))
    (by utac) hW1 (by usimp; exact Nat.size_le_size (pow_le_VU (by omega) (by omega)))).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) (rd pa (m + 1) z5) (rd pa (m + 1) z7) 0 0 0 0 0 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp; rfl)
  have a4 := (LS.Run.getL (a := NU) (X 13) (L 3) (L 4) (X 5) (L 24) (by decide) (by decide) (by decide) (by decide)
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) (rd pa (m + 1) z5) (rd pa (m + 1) z7) 0 0 0 0 0 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp) (W := Nat.size (VU m nv))
    (by utac) hW1 (by usimp; exact Nat.size_le_size (pow_le_VU (by omega) (by omega)))).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) (rd pa (m + 1) z5) (rd pa (m + 1) z7) (rd ow (nv + 1) z1) 0 0 0 0 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp; rfl)
  have a5 := (LS.Run.getL (a := NU) (X 14) (L 3) (L 4) (X 6) (L 24) (by decide) (by decide) (by decide) (by decide)
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) (rd pa (m + 1) z5) (rd pa (m + 1) z7) (rd ow (nv + 1) z1) 0 0 0 0 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp) (W := Nat.size (VU m nv))
    (by utac) hW1 (by usimp; exact Nat.size_le_size (pow_le_VU (by omega) (by omega)))).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) (rd pa (m + 1) z5) (rd pa (m + 1) z7) (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) 0 0 0 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp; rfl)
  have a6 := (LS.Run.getL (a := NU) (X 15) (L 3) (L 4) (X 7) (L 24) (by decide) (by decide) (by decide) (by decide)
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) (rd pa (m + 1) z5) (rd pa (m + 1) z7) (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) 0 0 0 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp) (W := Nat.size (VU m nv))
    (by utac) hW1 (by usimp; exact Nat.size_le_size (pow_le_VU (by omega) (by omega)))).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) (rd pa (m + 1) z5) (rd pa (m + 1) z7) (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) (rd ow (nv + 1) z5) 0 0 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp; rfl)
  have a7 := (LS.Run.getL (a := NU) (X 16) (L 3) (L 4) (X 8) (L 24) (by decide) (by decide) (by decide) (by decide)
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) (rd pa (m + 1) z5) (rd pa (m + 1) z7) (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) (rd ow (nv + 1) z5) 0 0 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp) (W := Nat.size (VU m nv))
    (by utac) hW1 (by usimp; exact Nat.size_le_size (pow_le_VU (by omega) (by omega)))).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) (rd pa (m + 1) z5) (rd pa (m + 1) z7) (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) (rd ow (nv + 1) z5) (rd ow (nv + 1) z7) 0 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp; rfl)
  have a8 := (LS.Run.getL (a := NU) (X 17) (L 3) (L 4) (X 9) (L 24) (by decide) (by decide) (by decide) (by decide)
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) (rd pa (m + 1) z5) (rd pa (m + 1) z7) (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) (rd ow (nv + 1) z5) (rd ow (nv + 1) z7) 0 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp) (W := Nat.size (VU m nv))
    (by utac) hW1 (by usimp; exact Nat.size_le_size (pow_le_VU (by omega) (by omega)))).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) (rd pa (m + 1) z5) (rd pa (m + 1) z7) (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) (rd ow (nv + 1) z5) (rd ow (nv + 1) z7) (rd ow (nv + 1) (rd pa (m + 1) z1)) 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp; rfl)
  have a9 := (LS.Run.getL (a := NU) (X 18) (L 3) (L 4) (X 10) (L 24) (by decide) (by decide) (by decide) (by decide)
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) (rd pa (m + 1) z5) (rd pa (m + 1) z7) (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) (rd ow (nv + 1) z5) (rd ow (nv + 1) z7) (rd ow (nv + 1) (rd pa (m + 1) z1)) 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp) (W := Nat.size (VU m nv))
    (by utac) hW1 (by usimp; exact Nat.size_le_size (pow_le_VU (by omega) (by omega)))).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) (rd pa (m + 1) z5) (rd pa (m + 1) z7) (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) (rd ow (nv + 1) z5) (rd ow (nv + 1) z7) (rd ow (nv + 1) (rd pa (m + 1) z1)) (rd ow (nv + 1) (rd pa (m + 1) z3)) 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp; rfl)
  have a10 := (LS.Run.getL (a := NU) (X 19) (L 3) (L 4) (X 11) (L 24) (by decide) (by decide) (by decide) (by decide)
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) (rd pa (m + 1) z5) (rd pa (m + 1) z7) (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) (rd ow (nv + 1) z5) (rd ow (nv + 1) z7) (rd ow (nv + 1) (rd pa (m + 1) z1)) (rd ow (nv + 1) (rd pa (m + 1) z3)) 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp) (W := Nat.size (VU m nv))
    (by utac) hW1 (by usimp; exact Nat.size_le_size (pow_le_VU (by omega) (by omega)))).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) (rd pa (m + 1) z5) (rd pa (m + 1) z7) (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) (rd ow (nv + 1) z5) (rd ow (nv + 1) z7) (rd ow (nv + 1) (rd pa (m + 1) z1)) (rd ow (nv + 1) (rd pa (m + 1) z3)) (rd ow (nv + 1) (rd pa (m + 1) z5)) 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp; rfl)
  have a11 := (LS.Run.getL (a := NU) (X 20) (L 3) (L 4) (X 12) (L 24) (by decide) (by decide) (by decide) (by decide)
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) (rd pa (m + 1) z5) (rd pa (m + 1) z7) (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) (rd ow (nv + 1) z5) (rd ow (nv + 1) z7) (rd ow (nv + 1) (rd pa (m + 1) z1)) (rd ow (nv + 1) (rd pa (m + 1) z3)) (rd ow (nv + 1) (rd pa (m + 1) z5)) 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp) (W := Nat.size (VU m nv))
    (by utac) hW1 (by usimp; exact Nat.size_le_size (pow_le_VU (by omega) (by omega)))).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (rd pa (m + 1) z1) (rd pa (m + 1) z3) (rd pa (m + 1) z5) (rd pa (m + 1) z7) (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) (rd ow (nv + 1) z5) (rd ow (nv + 1) z7) (rd ow (nv + 1) (rd pa (m + 1) z1)) (rd ow (nv + 1) (rd pa (m + 1) z3)) (rd ow (nv + 1) (rd pa (m + 1) z5)) (rd ow (nv + 1) (rd pa (m + 1) z7)) fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp; rfl)
  refine (a0.seq (a1.seq (a2.seq (a3.seq (a4.seq (a5.seq (a6.seq (a7.seq (a8.seq (a9.seq (a10.seq (a11)))))))))))).mono ?_ le_rfl
  usimp
  omega

end Gets

/-! ### Multiplicity tests -/

/-- Step states over stratum registers bounded by `VT` and extra registers within `VU`. -/
theorem msz_uS_of {m nv : ℕ} {a : Fin 26 → ℕ} {x : Fin 44 → ℕ} (ha : msz a ≤ Nat.size (VT m nv))
    (hx : msz x ≤ Nat.size (VU m nv)) : msz (uS a x) ≤ Nat.size (VU m nv) :=
  (msz_uS_le a x).trans (max_le (ha.trans (Nat.size_le_size (VT_le_VU m nv))) hx)

/-- `fl := fl · [mult (A, B) = k]`. -/
def mchk (A B : Fin NU) (k : ℕ) : LS NU :=
  .seq (.assign (L 19) (ev A)) (.seq (.assign (L 20) (ev B)) (.seq (multL.rename L)
    (.seq (.assign (X 21) (emul (ev (X 21)) (eeq (ev (L 15)) (ec k)))) (stClr1.rename L))))

set_option maxHeartbeats 1000000 in
theorem run_mchk (ja jb : Fin 44) (k : ℕ) {m pa ow nv : ℕ} (x : Fin 44 → ℕ) (hpa : pa ≤ VT m nv)
    (how : ow ≤ VT m nv) (ha : x ja ≤ nv) (hb : x jb ≤ nv) (hx : msz x ≤ Nat.size (VU m nv)) :
    LS.Run (mchk (X ja) (X jb) k) (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) x)
      (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
        (Function.update x 21 (x 21 * (decide (mcnt m pa (m + 1) ow (nv + 1) (x ja) (x jb) = k)).toNat)))
      (12 + m * (36 * m + 200) + 100) (Nat.size (VU m nv)) := by
  have hm : m + nv + 2 ≤ VT m nv := le_VT le_rfl
  have hVV := VT_le_VU m nv
  have hc : mcnt m pa (m + 1) ow (nv + 1) (x ja) (x jb) ≤ m := Nat.count_le _
  have hs := scSel_le (prM pa (m + 1) ow (nv + 1) (x ja) (x jb)) 0 m
  have a1 := LS.Run.assign (L 19) (ev (X ja)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) x) (msz_uS_of (by ttac) hx)
  usimp at a1
  have a2 := LS.Run.assign (L 20) (ev (X jb)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 (x ja) 0 0 0 0 0 0) x)
    (msz_uS_of (by ttac) hx)
  usimp at a2
  have a3 := ((run_multL (m := m) (pa := pa) (ow := ow) (nv := nv) (lc := 0) (bad := 0) (dbl := 0) (i2 := 0) (c2 := 0)
    (r2 := 0) (s2 := 0) (b2 := 0) (i1 := 0) (c1 := 0) (s1 := 0) (u := x ja) (w := x jb) (nn := 0)
    (by simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]; omega)).mono le_rfl
    (Nat.size_le_size hVV)).liftL hx
  have hfl' : Nat.size (x 21 * (decide (mcnt m pa (m + 1) ow (nv + 1) (x ja) (x jb) = k)).toNat) ≤
      Nat.size (VU m nv) := by
    have h1 : x 21 * (decide (mcnt m pa (m + 1) ow (nv + 1) (x ja) (x jb) = k)).toNat ≤ x 21 :=
      (Nat.mul_le_mul_left _ (Bool.toNat_le _)).trans (by rw [Nat.mul_one])
    exact (Nat.size_le_size h1).trans ((size_le_msz x 21).trans hx)
  have hx' := RM.msz_update_le' hx 21 hfl'
  have a4 := LS.Run.assign (X 21) (emul (ev (X 21)) (eeq (ev (L 15)) (ec k))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 m (mcnt m pa (m + 1) ow (nv + 1) (x ja) (x jb)) 0
      (scSel (prM pa (m + 1) ow (nv + 1) (x ja) (x jb)) 0 m) 0 (x ja) (x jb) 0 0 0 0 0) x)
    (msz_uS_of (by ttac) hx)
  usimp at a4
  have a5 := ((run_stClr1 (m := m) (pa := pa) (ow := ow) (nv := nv) (lc := 0) (bad := 0) (dbl := 0) (i2 := 0) (c2 := 0)
    (r2 := 0) (s2 := 0) (b2 := 0) (nn := 0) (i1 := m) (c1 := mcnt m pa (m + 1) ow (nv + 1) (x ja) (x jb))
    (s1 := scSel (prM pa (m + 1) ow (nv + 1) (x ja) (x jb)) 0 m) (u := x ja) (w := x jb)
    (by simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]; omega)).mono le_rfl
    (Nat.size_le_size hVV)).liftL hx'
  refine (a1.seq (a2.seq (a3.seq (a4.seq a5)))).mono ?_ le_rfl
  simp only [emul, ev, ec, eeq, eeqz, epos, elt, eadd, esub, RM.LE.steps]
  omega

/-- Register bounds of the extra registers. -/
theorem msz_xS_le {V : ℕ} {jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 : ℕ}
    (hx : ∀ v ∈ [jj, m4, cc, rr, zz, z1, z3, z5, z7, y1, y3, y5, y7, g1, g3, g5, g7, h1, h3, h5, h7, fl, px, ps, bl, bc, i3, c3, r3, s3, b3, tq, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ V) :
    msz (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) ≤ Nat.size V := by
  apply msz_le_size_of_le
  intro k'
  fin_cases k' <;> simp only [xS] <;> exact hx _ (by simp)

macro "xtac" : tactic => `(tactic| (apply msz_xS_le <;> simp only [List.forall_mem_cons, and_true] <;> (repeat' apply And.intro) <;> (first | exact Nat.zero_le _ | assumption | omega | simp)))

theorem mul_toNat_le_one {a : ℕ} (b : Bool) (h : a ≤ 1) : a * b.toNat ≤ 1 := by
  cases b <;> simp <;> omega

section Clr
variable {m pa ow nv jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 : ℕ}

theorem run_ptClr (hpa : pa ≤ VT m nv) (how : ow ≤ VT m nv) (hx : ∀ v ∈ [jj, m4, cc, rr, zz, z1, z3, z5, z7, y1, y3, y5, y7, g1, g3, g5, g7, h1, h3, h5, h7, fl, px, ps, bl, bc, i3, c3, r3, s3, b3, tq, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ VU m nv) :
    LS.Run ptClr (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) 36 (Nat.size (VU m nv)) := by
  simp only [List.forall_mem_cons, and_true] at hx
  obtain ⟨x_jj, x_m4, x_cc, x_rr, x_zz, x_z1, x_z3, x_z5, x_z7, x_y1, x_y3, x_y5, x_y7, x_g1, x_g3, x_g5, x_g7, x_h1, x_h3, x_h5, x_h7, x_fl, x_px, x_ps, x_bl, x_bc, x_i3, x_c3, x_r3, x_s3, x_b3, x_tq, x_m2, x_dl, x_sq, x_k0, x_k1, x_k2, x_k3, x_k4, x_k5, x_k6, x_k7, x_k8⟩ := hx
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hpa' := (VT_le_VU m nv).trans' hpa
  have how' := (VT_le_VU m nv).trans' how
  have a0 := (LS.Run.assign (a := NU) (X 9) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp)
  have a1 := (LS.Run.assign (a := NU) (X 10) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp)
  have a2 := (LS.Run.assign (a := NU) (X 11) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp)
  have a3 := (LS.Run.assign (a := NU) (X 12) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp)
  have a4 := (LS.Run.assign (a := NU) (X 13) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp)
  have a5 := (LS.Run.assign (a := NU) (X 14) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp)
  have a6 := (LS.Run.assign (a := NU) (X 15) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp)
  have a7 := (LS.Run.assign (a := NU) (X 16) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp)
  have a8 := (LS.Run.assign (a := NU) (X 17) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp)
  have a9 := (LS.Run.assign (a := NU) (X 18) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp)
  have a10 := (LS.Run.assign (a := NU) (X 19) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp)
  have a11 := (LS.Run.assign (a := NU) (X 20) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp)
  refine (a0.seq (a1.seq (a2.seq (a3.seq (a4.seq (a5.seq (a6.seq (a7.seq (a8.seq (a9.seq (a10.seq (a11)))))))))))).mono ?_ le_rfl
  simp only [ec, RM.LE.steps]
  all_goals omega
end Clr

/-- `[(z₁, z₃, ·, ·)` is a slot`]` from the owners `g` and partners' owners `h`: distinct points of one vertex whose partners share a vertex, joined by a double. -/
def slotV (m pa ow nv z1 z3 g1 g3 h1 h3 : ℕ) : ℕ :=
  (decide (z1 ≠ z3)).toNat * (decide (g1 = g3)).toNat * (decide (h1 = h3)).toNat * (decide (g1 ≠ h1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g1 h1 = 2)).toNat

theorem slotV_le (m pa ow nv z1 z3 g1 g3 h1 h3 : ℕ) : slotV m pa ow nv z1 z3 g1 g3 h1 h3 ≤ 1 := by
  unfold slotV
  repeat (first | apply mul_toNat_le_one | exact Bool.toNat_le _)

def slotPCore : LS NU :=
  .seq (.assign (X 21) (emul (emul (emul (ene (ev (X 5)) (ev (X 6))) (eeq (ev (X 13)) (ev (X 14)))) (eeq (ev (X 17)) (ev (X 18)))) (ene (ev (X 13)) (ev (X 17))))) (mchk (X 13) (X 17) 2)

def slotP : LS NU := .seq ptGets (.seq slotPCore ptClr)

section slotPRun
variable {m pa ow nv jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 : ℕ}

set_option maxHeartbeats 1000000 in
theorem run_slotPCore (hpa : pa ≤ VT m nv) (how : ow ≤ VT m nv) (hg : ∀ v ∈ [g1, g3, g5, g7, h1, h3, h5, h7], v ≤ nv)
    (hx : ∀ v ∈ [jj, m4, cc, rr, zz, z1, z3, z5, z7, y1, y3, y5, y7, g1, g3, g5, g7, h1, h3, h5, h7, px, ps, bl, bc, i3, c3, r3, s3, b3, tq, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ VU m nv) :
    LS.Run slotPCore (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 0 px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 (slotV m pa ow nv z1 z3 g1 g3 h1 h3) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (200 + (12 + m * (36 * m + 200) + 100)) (Nat.size (VU m nv)) := by
  simp only [List.forall_mem_cons, and_true] at hx hg
  obtain ⟨x_jj, x_m4, x_cc, x_rr, x_zz, x_z1, x_z3, x_z5, x_z7, x_y1, x_y3, x_y5, x_y7, x_g1, x_g3, x_g5, x_g7, x_h1, x_h3, x_h5, x_h7, x_px, x_ps, x_bl, x_bc, x_i3, x_c3, x_r3, x_s3, x_b3, x_tq, x_m2, x_dl, x_sq, x_k0, x_k1, x_k2, x_k3, x_k4, x_k5, x_k6, x_k7, x_k8⟩ := hx
  obtain ⟨n_g1, n_g3, n_g5, n_g7, n_h1, n_h3, n_h5, n_h7⟩ := hg
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hpa' := (VT_le_VU m nv).trans' hpa
  have how' := (VT_le_VU m nv).trans' how
  have a1 := LS.Run.assign (a := NU) (X 21) (emul (emul (emul (ene (ev (X 5)) (ev (X 6))) (eeq (ev (X 13)) (ev (X 14)))) (eeq (ev (X 17)) (ev (X 18)))) (ene (ev (X 13)) (ev (X 17)))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 0 px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)
  usimp at a1
  have hf0 : (decide (z1 ≠ z3)).toNat * (decide (g1 = g3)).toNat * (decide (h1 = h3)).toNat * (decide (g1 ≠ h1)).toNat ≤ 1 := by repeat (first | apply mul_toNat_le_one | exact Bool.toNat_le _)
  have ck0 := run_mchk 13 17 2 (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 ((decide (z1 ≠ z3)).toNat * (decide (g1 = g3)).toNat * (decide (h1 = h3)).toNat * (decide (g1 ≠ h1)).toNat) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) hpa how
    (by usimp; omega) (by usimp; omega) (by xtac)
  usimp at ck0
  refine (a1.seq (ck0)).mono ?_ le_rfl
  simp only [emul, ev, ec, eeq, eeqz, epos, elt, eadd, esub, ene, RM.LE.steps]
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem run_slotP (hpa : pa ≤ VT m nv) (how : ow ≤ VT m nv) (hz1 : z1 < m) (hz3 : z3 < m) (hz5 : z5 < m)
    (hz7 : z7 < m) (hx : ∀ v ∈ [jj, m4, cc, rr, zz, px, ps, bl, bc, i3, c3, r3, s3, b3, tq, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ VU m nv) :
    LS.Run slotP (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 0 (slotV m pa ow nv z1 z3 (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) (rd ow (nv + 1) (rd pa (m + 1) z1)) (rd ow (nv + 1) (rd pa (m + 1) z3))) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (144 * m + 216 + (200 + (12 + m * (36 * m + 200) + 100)) + 36) (Nat.size (VU m nv)) := by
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
  have hV := slotV_le m pa ow nv z1 z3 (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) (rd ow (nv + 1) (rd pa (m + 1) z1)) (rd ow (nv + 1) (rd pa (m + 1) z3))
  have a0 := run_ptGets (fl := 0) hpa how hz1 hz3 hz5 hz7 (by omega) hx
  have a1 := run_slotPCore (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (z1 := z1) (z3 := z3) (z5 := z5) (z7 := z7) (y1 := (rd pa (m + 1) z1)) (y3 := (rd pa (m + 1) z3)) (y5 := (rd pa (m + 1) z5)) (y7 := (rd pa (m + 1) z7)) (g1 := (rd ow (nv + 1) z1)) (g3 := (rd ow (nv + 1) z3)) (g5 := (rd ow (nv + 1) z5)) (g7 := (rd ow (nv + 1) z7)) (h1 := (rd ow (nv + 1) (rd pa (m + 1) z1))) (h3 := (rd ow (nv + 1) (rd pa (m + 1) z3))) (h5 := (rd ow (nv + 1) (rd pa (m + 1) z5))) (h7 := (rd ow (nv + 1) (rd pa (m + 1) z7))) (px := px) (ps := ps) (bl := bl) (bc := bc) (i3 := i3) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := b3) (tq := tq) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := k8) hpa how
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have a2 := run_ptClr (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (z1 := z1) (z3 := z3) (z5 := z5) (z7 := z7) (y1 := (rd pa (m + 1) z1)) (y3 := (rd pa (m + 1) z3)) (y5 := (rd pa (m + 1) z5)) (y7 := (rd pa (m + 1) z7)) (g1 := (rd ow (nv + 1) z1)) (g3 := (rd ow (nv + 1) z3)) (g5 := (rd ow (nv + 1) z5)) (g7 := (rd ow (nv + 1) z7)) (h1 := (rd ow (nv + 1) (rd pa (m + 1) z1))) (h3 := (rd ow (nv + 1) (rd pa (m + 1) z3))) (h5 := (rd ow (nv + 1) (rd pa (m + 1) z5))) (h7 := (rd ow (nv + 1) (rd pa (m + 1) z7))) (fl := (slotV m pa ow nv z1 z3 (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) (rd ow (nv + 1) (rd pa (m + 1) z1)) (rd ow (nv + 1) (rd pa (m + 1) z3)))) (px := px) (ps := ps) (bl := bl) (bc := bc) (i3 := i3) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := b3) (tq := tq) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := k8) hpa how
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  exact a0.seq (a1.seq a2)
end slotPRun

/-- `[`the slot is valid`]`: six distinct vertices, two single edges, four non-edges. -/
def validV (m pa ow nv g1 h1 g5 h5 g7 h7 : ℕ) : ℕ :=
  (decide (g1 ≠ h1)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g1 ≠ g7)).toNat * (decide (g1 ≠ h7)).toNat * (decide (h1 ≠ g5)).toNat * (decide (h1 ≠ h5)).toNat * (decide (h1 ≠ g7)).toNat * (decide (h1 ≠ h7)).toNat * (decide (g5 ≠ h5)).toNat * (decide (g5 ≠ g7)).toNat * (decide (g5 ≠ h7)).toNat * (decide (h5 ≠ g7)).toNat * (decide (h5 ≠ h7)).toNat * (decide (g7 ≠ h7)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g5 h5 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g7 h7 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g1 g5 = 0)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g1 g7 = 0)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) h1 h5 = 0)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) h1 h7 = 0)).toNat

theorem validV_le (m pa ow nv g1 h1 g5 h5 g7 h7 : ℕ) : validV m pa ow nv g1 h1 g5 h5 g7 h7 ≤ 1 := by
  unfold validV
  repeat (first | apply mul_toNat_le_one | exact Bool.toNat_le _)

def validPCore : LS NU :=
  .seq (.assign (X 21) (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (ene (ev (X 13)) (ev (X 17))) (ene (ev (X 13)) (ev (X 15)))) (ene (ev (X 13)) (ev (X 19)))) (ene (ev (X 13)) (ev (X 16)))) (ene (ev (X 13)) (ev (X 20)))) (ene (ev (X 17)) (ev (X 15)))) (ene (ev (X 17)) (ev (X 19)))) (ene (ev (X 17)) (ev (X 16)))) (ene (ev (X 17)) (ev (X 20)))) (ene (ev (X 15)) (ev (X 19)))) (ene (ev (X 15)) (ev (X 16)))) (ene (ev (X 15)) (ev (X 20)))) (ene (ev (X 19)) (ev (X 16)))) (ene (ev (X 19)) (ev (X 20)))) (ene (ev (X 16)) (ev (X 20))))) (.seq (mchk (X 15) (X 19) 1) (.seq (mchk (X 16) (X 20) 1) (.seq (mchk (X 13) (X 15) 0) (.seq (mchk (X 13) (X 16) 0) (.seq (mchk (X 17) (X 19) 0) (mchk (X 17) (X 20) 0))))))

def validP : LS NU := .seq ptGets (.seq validPCore ptClr)

section validPRun
variable {m pa ow nv jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 : ℕ}

set_option maxHeartbeats 2000000 in
theorem run_validPCore (hpa : pa ≤ VT m nv) (how : ow ≤ VT m nv) (hg : ∀ v ∈ [g1, g3, g5, g7, h1, h3, h5, h7], v ≤ nv)
    (hx : ∀ v ∈ [jj, m4, cc, rr, zz, z1, z3, z5, z7, y1, y3, y5, y7, g1, g3, g5, g7, h1, h3, h5, h7, px, ps, bl, bc, i3, c3, r3, s3, b3, tq, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ VU m nv) :
    LS.Run validPCore (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 0 px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 (validV m pa ow nv g1 h1 g5 h5 g7 h7) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (400 + 6 * (12 + m * (36 * m + 200) + 100)) (Nat.size (VU m nv)) := by
  simp only [List.forall_mem_cons, and_true] at hx hg
  obtain ⟨x_jj, x_m4, x_cc, x_rr, x_zz, x_z1, x_z3, x_z5, x_z7, x_y1, x_y3, x_y5, x_y7, x_g1, x_g3, x_g5, x_g7, x_h1, x_h3, x_h5, x_h7, x_px, x_ps, x_bl, x_bc, x_i3, x_c3, x_r3, x_s3, x_b3, x_tq, x_m2, x_dl, x_sq, x_k0, x_k1, x_k2, x_k3, x_k4, x_k5, x_k6, x_k7, x_k8⟩ := hx
  obtain ⟨n_g1, n_g3, n_g5, n_g7, n_h1, n_h3, n_h5, n_h7⟩ := hg
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hpa' := (VT_le_VU m nv).trans' hpa
  have how' := (VT_le_VU m nv).trans' how
  have a1 := LS.Run.assign (a := NU) (X 21) (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (ene (ev (X 13)) (ev (X 17))) (ene (ev (X 13)) (ev (X 15)))) (ene (ev (X 13)) (ev (X 19)))) (ene (ev (X 13)) (ev (X 16)))) (ene (ev (X 13)) (ev (X 20)))) (ene (ev (X 17)) (ev (X 15)))) (ene (ev (X 17)) (ev (X 19)))) (ene (ev (X 17)) (ev (X 16)))) (ene (ev (X 17)) (ev (X 20)))) (ene (ev (X 15)) (ev (X 19)))) (ene (ev (X 15)) (ev (X 16)))) (ene (ev (X 15)) (ev (X 20)))) (ene (ev (X 19)) (ev (X 16)))) (ene (ev (X 19)) (ev (X 20)))) (ene (ev (X 16)) (ev (X 20)))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 0 px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)
  usimp at a1
  have hf0 : (decide (g1 ≠ h1)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g1 ≠ g7)).toNat * (decide (g1 ≠ h7)).toNat * (decide (h1 ≠ g5)).toNat * (decide (h1 ≠ h5)).toNat * (decide (h1 ≠ g7)).toNat * (decide (h1 ≠ h7)).toNat * (decide (g5 ≠ h5)).toNat * (decide (g5 ≠ g7)).toNat * (decide (g5 ≠ h7)).toNat * (decide (h5 ≠ g7)).toNat * (decide (h5 ≠ h7)).toNat * (decide (g7 ≠ h7)).toNat ≤ 1 := by repeat (first | apply mul_toNat_le_one | exact Bool.toNat_le _)
  have ck0 := run_mchk 15 19 1 (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 ((decide (g1 ≠ h1)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g1 ≠ g7)).toNat * (decide (g1 ≠ h7)).toNat * (decide (h1 ≠ g5)).toNat * (decide (h1 ≠ h5)).toNat * (decide (h1 ≠ g7)).toNat * (decide (h1 ≠ h7)).toNat * (decide (g5 ≠ h5)).toNat * (decide (g5 ≠ g7)).toNat * (decide (g5 ≠ h7)).toNat * (decide (h5 ≠ g7)).toNat * (decide (h5 ≠ h7)).toNat * (decide (g7 ≠ h7)).toNat) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) hpa how
    (by usimp; omega) (by usimp; omega) (by xtac)
  usimp at ck0
  have hf1 : (decide (g1 ≠ h1)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g1 ≠ g7)).toNat * (decide (g1 ≠ h7)).toNat * (decide (h1 ≠ g5)).toNat * (decide (h1 ≠ h5)).toNat * (decide (h1 ≠ g7)).toNat * (decide (h1 ≠ h7)).toNat * (decide (g5 ≠ h5)).toNat * (decide (g5 ≠ g7)).toNat * (decide (g5 ≠ h7)).toNat * (decide (h5 ≠ g7)).toNat * (decide (h5 ≠ h7)).toNat * (decide (g7 ≠ h7)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g5 h5 = 1)).toNat ≤ 1 := by repeat (first | apply mul_toNat_le_one | exact Bool.toNat_le _)
  have ck1 := run_mchk 16 20 1 (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 ((decide (g1 ≠ h1)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g1 ≠ g7)).toNat * (decide (g1 ≠ h7)).toNat * (decide (h1 ≠ g5)).toNat * (decide (h1 ≠ h5)).toNat * (decide (h1 ≠ g7)).toNat * (decide (h1 ≠ h7)).toNat * (decide (g5 ≠ h5)).toNat * (decide (g5 ≠ g7)).toNat * (decide (g5 ≠ h7)).toNat * (decide (h5 ≠ g7)).toNat * (decide (h5 ≠ h7)).toNat * (decide (g7 ≠ h7)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g5 h5 = 1)).toNat) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) hpa how
    (by usimp; omega) (by usimp; omega) (by xtac)
  usimp at ck1
  have hf2 : (decide (g1 ≠ h1)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g1 ≠ g7)).toNat * (decide (g1 ≠ h7)).toNat * (decide (h1 ≠ g5)).toNat * (decide (h1 ≠ h5)).toNat * (decide (h1 ≠ g7)).toNat * (decide (h1 ≠ h7)).toNat * (decide (g5 ≠ h5)).toNat * (decide (g5 ≠ g7)).toNat * (decide (g5 ≠ h7)).toNat * (decide (h5 ≠ g7)).toNat * (decide (h5 ≠ h7)).toNat * (decide (g7 ≠ h7)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g5 h5 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g7 h7 = 1)).toNat ≤ 1 := by repeat (first | apply mul_toNat_le_one | exact Bool.toNat_le _)
  have ck2 := run_mchk 13 15 0 (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 ((decide (g1 ≠ h1)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g1 ≠ g7)).toNat * (decide (g1 ≠ h7)).toNat * (decide (h1 ≠ g5)).toNat * (decide (h1 ≠ h5)).toNat * (decide (h1 ≠ g7)).toNat * (decide (h1 ≠ h7)).toNat * (decide (g5 ≠ h5)).toNat * (decide (g5 ≠ g7)).toNat * (decide (g5 ≠ h7)).toNat * (decide (h5 ≠ g7)).toNat * (decide (h5 ≠ h7)).toNat * (decide (g7 ≠ h7)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g5 h5 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g7 h7 = 1)).toNat) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) hpa how
    (by usimp; omega) (by usimp; omega) (by xtac)
  usimp at ck2
  have hf3 : (decide (g1 ≠ h1)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g1 ≠ g7)).toNat * (decide (g1 ≠ h7)).toNat * (decide (h1 ≠ g5)).toNat * (decide (h1 ≠ h5)).toNat * (decide (h1 ≠ g7)).toNat * (decide (h1 ≠ h7)).toNat * (decide (g5 ≠ h5)).toNat * (decide (g5 ≠ g7)).toNat * (decide (g5 ≠ h7)).toNat * (decide (h5 ≠ g7)).toNat * (decide (h5 ≠ h7)).toNat * (decide (g7 ≠ h7)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g5 h5 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g7 h7 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g1 g5 = 0)).toNat ≤ 1 := by repeat (first | apply mul_toNat_le_one | exact Bool.toNat_le _)
  have ck3 := run_mchk 13 16 0 (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 ((decide (g1 ≠ h1)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g1 ≠ g7)).toNat * (decide (g1 ≠ h7)).toNat * (decide (h1 ≠ g5)).toNat * (decide (h1 ≠ h5)).toNat * (decide (h1 ≠ g7)).toNat * (decide (h1 ≠ h7)).toNat * (decide (g5 ≠ h5)).toNat * (decide (g5 ≠ g7)).toNat * (decide (g5 ≠ h7)).toNat * (decide (h5 ≠ g7)).toNat * (decide (h5 ≠ h7)).toNat * (decide (g7 ≠ h7)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g5 h5 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g7 h7 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g1 g5 = 0)).toNat) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) hpa how
    (by usimp; omega) (by usimp; omega) (by xtac)
  usimp at ck3
  have hf4 : (decide (g1 ≠ h1)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g1 ≠ g7)).toNat * (decide (g1 ≠ h7)).toNat * (decide (h1 ≠ g5)).toNat * (decide (h1 ≠ h5)).toNat * (decide (h1 ≠ g7)).toNat * (decide (h1 ≠ h7)).toNat * (decide (g5 ≠ h5)).toNat * (decide (g5 ≠ g7)).toNat * (decide (g5 ≠ h7)).toNat * (decide (h5 ≠ g7)).toNat * (decide (h5 ≠ h7)).toNat * (decide (g7 ≠ h7)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g5 h5 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g7 h7 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g1 g5 = 0)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g1 g7 = 0)).toNat ≤ 1 := by repeat (first | apply mul_toNat_le_one | exact Bool.toNat_le _)
  have ck4 := run_mchk 17 19 0 (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 ((decide (g1 ≠ h1)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g1 ≠ g7)).toNat * (decide (g1 ≠ h7)).toNat * (decide (h1 ≠ g5)).toNat * (decide (h1 ≠ h5)).toNat * (decide (h1 ≠ g7)).toNat * (decide (h1 ≠ h7)).toNat * (decide (g5 ≠ h5)).toNat * (decide (g5 ≠ g7)).toNat * (decide (g5 ≠ h7)).toNat * (decide (h5 ≠ g7)).toNat * (decide (h5 ≠ h7)).toNat * (decide (g7 ≠ h7)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g5 h5 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g7 h7 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g1 g5 = 0)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g1 g7 = 0)).toNat) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) hpa how
    (by usimp; omega) (by usimp; omega) (by xtac)
  usimp at ck4
  have hf5 : (decide (g1 ≠ h1)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g1 ≠ g7)).toNat * (decide (g1 ≠ h7)).toNat * (decide (h1 ≠ g5)).toNat * (decide (h1 ≠ h5)).toNat * (decide (h1 ≠ g7)).toNat * (decide (h1 ≠ h7)).toNat * (decide (g5 ≠ h5)).toNat * (decide (g5 ≠ g7)).toNat * (decide (g5 ≠ h7)).toNat * (decide (h5 ≠ g7)).toNat * (decide (h5 ≠ h7)).toNat * (decide (g7 ≠ h7)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g5 h5 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g7 h7 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g1 g5 = 0)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g1 g7 = 0)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) h1 h5 = 0)).toNat ≤ 1 := by repeat (first | apply mul_toNat_le_one | exact Bool.toNat_le _)
  have ck5 := run_mchk 17 20 0 (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 ((decide (g1 ≠ h1)).toNat * (decide (g1 ≠ g5)).toNat * (decide (g1 ≠ h5)).toNat * (decide (g1 ≠ g7)).toNat * (decide (g1 ≠ h7)).toNat * (decide (h1 ≠ g5)).toNat * (decide (h1 ≠ h5)).toNat * (decide (h1 ≠ g7)).toNat * (decide (h1 ≠ h7)).toNat * (decide (g5 ≠ h5)).toNat * (decide (g5 ≠ g7)).toNat * (decide (g5 ≠ h7)).toNat * (decide (h5 ≠ g7)).toNat * (decide (h5 ≠ h7)).toNat * (decide (g7 ≠ h7)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g5 h5 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g7 h7 = 1)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g1 g5 = 0)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) g1 g7 = 0)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) h1 h5 = 0)).toNat) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) hpa how
    (by usimp; omega) (by usimp; omega) (by xtac)
  usimp at ck5
  refine (a1.seq (ck0.seq (ck1.seq (ck2.seq (ck3.seq (ck4.seq (ck5))))))).mono ?_ le_rfl
  simp only [emul, ev, ec, eeq, eeqz, epos, elt, eadd, esub, ene, RM.LE.steps]
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem run_validP (hpa : pa ≤ VT m nv) (how : ow ≤ VT m nv) (hz1 : z1 < m) (hz3 : z3 < m) (hz5 : z5 < m)
    (hz7 : z7 < m) (hx : ∀ v ∈ [jj, m4, cc, rr, zz, px, ps, bl, bc, i3, c3, r3, s3, b3, tq, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ VU m nv) :
    LS.Run validP (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 0 (validV m pa ow nv (rd ow (nv + 1) z1) (rd ow (nv + 1) (rd pa (m + 1) z1)) (rd ow (nv + 1) z5) (rd ow (nv + 1) (rd pa (m + 1) z5)) (rd ow (nv + 1) z7) (rd ow (nv + 1) (rd pa (m + 1) z7))) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (144 * m + 216 + (400 + 6 * (12 + m * (36 * m + 200) + 100)) + 36) (Nat.size (VU m nv)) := by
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
  have hV := validV_le m pa ow nv (rd ow (nv + 1) z1) (rd ow (nv + 1) (rd pa (m + 1) z1)) (rd ow (nv + 1) z5) (rd ow (nv + 1) (rd pa (m + 1) z5)) (rd ow (nv + 1) z7) (rd ow (nv + 1) (rd pa (m + 1) z7))
  have a0 := run_ptGets (fl := 0) hpa how hz1 hz3 hz5 hz7 (by omega) hx
  have a1 := run_validPCore (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (z1 := z1) (z3 := z3) (z5 := z5) (z7 := z7) (y1 := (rd pa (m + 1) z1)) (y3 := (rd pa (m + 1) z3)) (y5 := (rd pa (m + 1) z5)) (y7 := (rd pa (m + 1) z7)) (g1 := (rd ow (nv + 1) z1)) (g3 := (rd ow (nv + 1) z3)) (g5 := (rd ow (nv + 1) z5)) (g7 := (rd ow (nv + 1) z7)) (h1 := (rd ow (nv + 1) (rd pa (m + 1) z1))) (h3 := (rd ow (nv + 1) (rd pa (m + 1) z3))) (h5 := (rd ow (nv + 1) (rd pa (m + 1) z5))) (h7 := (rd ow (nv + 1) (rd pa (m + 1) z7))) (px := px) (ps := ps) (bl := bl) (bc := bc) (i3 := i3) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := b3) (tq := tq) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := k8) hpa how
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have a2 := run_ptClr (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (z1 := z1) (z3 := z3) (z5 := z5) (z7 := z7) (y1 := (rd pa (m + 1) z1)) (y3 := (rd pa (m + 1) z3)) (y5 := (rd pa (m + 1) z5)) (y7 := (rd pa (m + 1) z7)) (g1 := (rd ow (nv + 1) z1)) (g3 := (rd ow (nv + 1) z3)) (g5 := (rd ow (nv + 1) z5)) (g7 := (rd ow (nv + 1) z7)) (h1 := (rd ow (nv + 1) (rd pa (m + 1) z1))) (h3 := (rd ow (nv + 1) (rd pa (m + 1) z3))) (h5 := (rd ow (nv + 1) (rd pa (m + 1) z5))) (h7 := (rd ow (nv + 1) (rd pa (m + 1) z7))) (fl := (validV m pa ow nv (rd ow (nv + 1) z1) (rd ow (nv + 1) (rd pa (m + 1) z1)) (rd ow (nv + 1) z5) (rd ow (nv + 1) (rd pa (m + 1) z5)) (rd ow (nv + 1) z7) (rd ow (nv + 1) (rd pa (m + 1) z7)))) (px := px) (ps := ps) (bl := bl) (bc := bc) (i3 := i3) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := b3) (tq := tq) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := k8) hpa how
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  exact a0.seq (a1.seq a2)
end validPRun

end

end FullParams

end RegularSampling
