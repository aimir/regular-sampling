/-
  M5, switching samplers: the inverse d-switchings on the machine. A code `t < m⁴` is decoded into four points
  (`decL`); `dinvP` decides whether the decoded tuple is an inverse d-switching at the current pairing landing in the
  current stratum (`DInvOK`), and the count of such codes is FB's `b`.
-/
import RegularSampling.Full.FBStepRep

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp

noncomputable section

theorem rd_arr {m : ℕ} {f : ℕ → ℕ} (hf : ∀ s < m, f s < m) {t : ℕ} (ht : t < m) : rd (arr (m + 1) f m) (m + 1) t = f t :=
  arr_get (fun s hs => by have := hf s hs; omega) ht

theorem arr_le_VU {m nv : ℕ} {f : ℕ → ℕ} (hf : ∀ s < m, f s < m + 1) : arr (m + 1) f m ≤ VU m nv := by
  have := arr_le hf (by omega : 1 ≤ m + 1); have := twice_pow_le_VU m nv; omega

theorem arr_le_VT {m nv : ℕ} {f : ℕ → ℕ} (hf : ∀ s < m, f s < m + 1) : arr (m + 1) f m ≤ VT m nv := by
  have := arr_le hf (by omega : 1 ≤ m + 1)
  have : (m + 1) ^ m ≤ VT m nv := pow_le_VT (by omega) (by omega)
  omega

theorem nat_mul_le_one {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) : a * b ≤ 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl <;> simp [hb]

/-- The decoded points of a code. -/
def dA (m t : ℕ) : ℕ := t % m
def dB (m t : ℕ) : ℕ := t / m % m
def dC (m t : ℕ) : ℕ := t / m / m % m
def dD (m t : ℕ) : ℕ := t / m / m / m % m

/-- `(z₁, z₃, z₅, z₇) :=` the digits of `i₃` in base `m`. -/
def decL : LS NU :=
  .seq (.assign (X 31) (ev (X 26))) (.seq (.assign (X 5) (emod (ev (X 31)) (ev (L 0))))
    (.seq (.assign (X 31) (ediv (ev (X 31)) (ev (L 0)))) (.seq (.assign (X 6) (emod (ev (X 31)) (ev (L 0))))
    (.seq (.assign (X 31) (ediv (ev (X 31)) (ev (L 0)))) (.seq (.assign (X 7) (emod (ev (X 31)) (ev (L 0))))
    (.seq (.assign (X 31) (ediv (ev (X 31)) (ev (L 0)))) (.seq (.assign (X 8) (emod (ev (X 31)) (ev (L 0))))
    (.assign (X 31) (ec 0)))))))))

section Dec
variable {m pa ow nv t jj m4 cc rr zz y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc c3 r3 s3 b3 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 : ℕ}

theorem run_decL (hpa : pa ≤ VT m nv) (how : ow ≤ VT m nv) (ht : t ≤ VU m nv)
    (hx : ∀ v ∈ [jj, m4, cc, rr, zz, y1, y3, y5, y7, g1, g3, g5, g7, h1, h3, h5, h7, fl, px, ps, bl, bc, c3, r3, s3, b3, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ VU m nv) :
    LS.Run decL (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc t c3 r3 s3 b3 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (dA m t) (dB m t) (dC m t) (dD m t) y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc t c3 r3 s3 b3 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) 60 (Nat.size (VU m nv)) := by
  simp only [List.forall_mem_cons, and_true] at hx
  obtain ⟨x_jj, x_m4, x_cc, x_rr, x_zz, x_y1, x_y3, x_y5, x_y7, x_g1, x_g3, x_g5, x_g7, x_h1, x_h3, x_h5, x_h7, x_fl, x_px, x_ps, x_bl, x_bc, x_c3, x_r3, x_s3, x_b3, x_m2, x_dl, x_sq, x_k0, x_k1, x_k2, x_k3, x_k4, x_k5, x_k6, x_k7, x_k8⟩ := hx
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hpa' := (VT_le_VU m nv).trans' hpa
  have how' := (VT_le_VU m nv).trans' how
  have qb1 : t / m ≤ t := Nat.div_le_self _ _
  have qb2 : t / m / m ≤ t / m := Nat.div_le_self _ _
  have qb3 : t / m / m / m ≤ t / m / m := Nat.div_le_self _ _
  have qc1 : t % m ≤ t := Nat.mod_le _ _
  have qc2 : t / m % m ≤ t / m := Nat.mod_le _ _
  have qc3 : t / m / m % m ≤ t / m / m := Nat.mod_le _ _
  have qc4 : t / m / m / m % m ≤ t / m / m / m := Nat.mod_le _ _
  have a0 := (LS.Run.assign (a := NU) (X 31) (ev (X 26)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc t c3 r3 s3 b3 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc t c3 r3 s3 b3 t m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp)
  have a1 := (LS.Run.assign (a := NU) (X 5) (emod (ev (X 31)) (ev (L 0))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc t c3 r3 s3 b3 t m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (t % m) 0 0 0 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc t c3 r3 s3 b3 t m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp)
  have a2 := (LS.Run.assign (a := NU) (X 31) (ediv (ev (X 31)) (ev (L 0))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (t % m) 0 0 0 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc t c3 r3 s3 b3 t m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (t % m) 0 0 0 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc t c3 r3 s3 b3 (t / m) m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp)
  have a3 := (LS.Run.assign (a := NU) (X 6) (emod (ev (X 31)) (ev (L 0))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (t % m) 0 0 0 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc t c3 r3 s3 b3 (t / m) m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (t % m) (t / m % m) 0 0 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc t c3 r3 s3 b3 (t / m) m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp)
  have a4 := (LS.Run.assign (a := NU) (X 31) (ediv (ev (X 31)) (ev (L 0))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (t % m) (t / m % m) 0 0 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc t c3 r3 s3 b3 (t / m) m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (t % m) (t / m % m) 0 0 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc t c3 r3 s3 b3 (t / m / m) m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp)
  have a5 := (LS.Run.assign (a := NU) (X 7) (emod (ev (X 31)) (ev (L 0))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (t % m) (t / m % m) 0 0 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc t c3 r3 s3 b3 (t / m / m) m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (t % m) (t / m % m) (t / m / m % m) 0 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc t c3 r3 s3 b3 (t / m / m) m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp)
  have a6 := (LS.Run.assign (a := NU) (X 31) (ediv (ev (X 31)) (ev (L 0))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (t % m) (t / m % m) (t / m / m % m) 0 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc t c3 r3 s3 b3 (t / m / m) m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (t % m) (t / m % m) (t / m / m % m) 0 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc t c3 r3 s3 b3 (t / m / m / m) m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp)
  have a7 := (LS.Run.assign (a := NU) (X 8) (emod (ev (X 31)) (ev (L 0))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (t % m) (t / m % m) (t / m / m % m) 0 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc t c3 r3 s3 b3 (t / m / m / m) m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (t % m) (t / m % m) (t / m / m % m) (t / m / m / m % m) y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc t c3 r3 s3 b3 (t / m / m / m) m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp)
  have a8 := (LS.Run.assign (a := NU) (X 31) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (t % m) (t / m % m) (t / m / m % m) (t / m / m / m % m) y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc t c3 r3 s3 b3 (t / m / m / m) m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz (t % m) (t / m % m) (t / m / m % m) (t / m / m / m % m) y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc t c3 r3 s3 b3 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8)) (by usimp)
  refine (a0.seq (a1.seq (a2.seq (a3.seq (a4.seq (a5.seq (a6.seq (a7.seq (a8))))))))).mono ?_ le_rfl
  simp only [ev, ec, emod, ediv, RM.LE.steps]
  all_goals omega
end Dec

section ArrForms
variable {m ow nv z1 z3 z5 z7 fl jj m4 cc rr zz px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 : ℕ} (f : ℕ → ℕ)

theorem run_ptGetsA (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hz1 : z1 < m) (hz3 : z3 < m) (hz5 : z5 < m)
    (hz7 : z7 < m) (hfl : fl ≤ VU m nv) (hx : ∀ v ∈ [jj, m4, cc, rr, zz, px, ps, bl, bc, i3, c3, r3, s3, b3, tq, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ VU m nv) :
    LS.Run ptGets (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 0 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 (f z1) (f z3) (f z5) (f z7) (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) (rd ow (nv + 1) z5) (rd ow (nv + 1) z7) (rd ow (nv + 1) (f z1)) (rd ow (nv + 1) (f z3)) (rd ow (nv + 1) (f z5)) (rd ow (nv + 1) (f z7)) fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (144 * m + 216) (Nat.size (VU m nv)) := by
  have h := run_ptGets (pa := arr (m + 1) f m) (arr_le_VT fun s hs => by have := hf s hs; omega) how hz1 hz3 hz5 hz7 hfl hx
  rwa [rd_arr hf hz1, rd_arr hf hz3, rd_arr hf hz5, rd_arr hf hz7] at h

theorem run_slotPA (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hz1 : z1 < m) (hz3 : z3 < m) (hz5 : z5 < m)
    (hz7 : z7 < m) (hx : ∀ v ∈ [jj, m4, cc, rr, zz, px, ps, bl, bc, i3, c3, r3, s3, b3, tq, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ VU m nv) :
    LS.Run slotP (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 0 (slotV m (arr (m + 1) f m) ow nv z1 z3 (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) (rd ow (nv + 1) (f z1)) (rd ow (nv + 1) (f z3))) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (144 * m + 216 + (200 + (12 + m * (36 * m + 200) + 100)) + 36) (Nat.size (VU m nv)) := by
  have h := run_slotP (pa := arr (m + 1) f m) (arr_le_VT fun s hs => by have := hf s hs; omega) how hz1 hz3 hz5 hz7 hx
  rwa [rd_arr hf hz1, rd_arr hf hz3] at h

theorem run_validPA (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hz1 : z1 < m) (hz3 : z3 < m) (hz5 : z5 < m)
    (hz7 : z7 < m) (hx : ∀ v ∈ [jj, m4, cc, rr, zz, px, ps, bl, bc, i3, c3, r3, s3, b3, tq, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ VU m nv) :
    LS.Run validP (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 0 (validV m (arr (m + 1) f m) ow nv (rd ow (nv + 1) z1) (rd ow (nv + 1) (f z1)) (rd ow (nv + 1) z5) (rd ow (nv + 1) (f z5)) (rd ow (nv + 1) z7) (rd ow (nv + 1) (f z7))) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (144 * m + 216 + (400 + 6 * (12 + m * (36 * m + 200) + 100)) + 36) (Nat.size (VU m nv)) := by
  have h := run_validP (pa := arr (m + 1) f m) (arr_le_VT fun s hs => by have := hf s hs; omega) how hz1 hz3 hz5 hz7 hx
  rwa [rd_arr hf hz1, rd_arr hf hz5, rd_arr hf hz7] at h

end ArrForms

theorem repF_lt {m : ℕ} {f : ℕ → ℕ} (hf : ∀ s < m, f s < m) {a b c d : ℕ} (ha : a < m) (hb : b < m) (hc : c < m)
    (hd : d < m) : ∀ s < m, repF f a b c d s < m := by
  have h1 := hf a ha; have h2 := hf b hb; have h3 := hf c hc; have h4 := hf d hd
  unfold repF
  repeat (first | assumption | apply upd_lt)







/-- `[`eight values are distinct`]`. -/
def nd8V (x0 x1 x2 x3 x4 x5 x6 x7 : ℕ) : ℕ := (decide (x0 ≠ x1)).toNat * (decide (x0 ≠ x2)).toNat * (decide (x0 ≠ x3)).toNat * (decide (x0 ≠ x4)).toNat * (decide (x0 ≠ x5)).toNat * (decide (x0 ≠ x6)).toNat * (decide (x0 ≠ x7)).toNat * (decide (x1 ≠ x2)).toNat * (decide (x1 ≠ x3)).toNat * (decide (x1 ≠ x4)).toNat * (decide (x1 ≠ x5)).toNat * (decide (x1 ≠ x6)).toNat * (decide (x1 ≠ x7)).toNat * (decide (x2 ≠ x3)).toNat * (decide (x2 ≠ x4)).toNat * (decide (x2 ≠ x5)).toNat * (decide (x2 ≠ x6)).toNat * (decide (x2 ≠ x7)).toNat * (decide (x3 ≠ x4)).toNat * (decide (x3 ≠ x5)).toNat * (decide (x3 ≠ x6)).toNat * (decide (x3 ≠ x7)).toNat * (decide (x4 ≠ x5)).toNat * (decide (x4 ≠ x6)).toNat * (decide (x4 ≠ x7)).toNat * (decide (x5 ≠ x6)).toNat * (decide (x5 ≠ x7)).toNat * (decide (x6 ≠ x7)).toNat

theorem nd8V_le (x0 x1 x2 x3 x4 x5 x6 x7 : ℕ) : nd8V x0 x1 x2 x3 x4 x5 x6 x7 ≤ 1 := by
  unfold nd8V
  repeat (first | apply mul_toNat_le_one | exact Bool.toNat_le _)

theorem quad_le_Q (m nv : ℕ) : 1 ≤ (m + nv + 1) ^ 4 ∧ m ≤ (m + nv + 1) ^ 4 ∧
    m * (36 * m + 200) ≤ 236 * (m + nv + 1) ^ 4 := by
  have h1 : 1 ≤ (m + nv + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h2 : (m + nv + 1) ^ 2 ≤ (m + nv + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : m + nv + 1 ≤ (m + nv + 1) ^ 2 := by nlinarith
  refine ⟨h1, by omega, ?_⟩
  calc m * (36 * m + 200) ≤ (m + nv + 1) * (236 * (m + nv + 1)) := Nat.mul_le_mul (by omega) (by omega)
    _ = 236 * (m + nv + 1) ^ 2 := by ring
    _ ≤ _ := by omega

/-- The accumulated tests of the inverse check. -/
def stratMul (k m : ℕ) (g : ℕ → ℕ) (ow nv J : ℕ) : ℕ :=
  k * (decide (LCo m (arr (m + 1) g m) ow nv / 2 = 0)).toNat * (decide (BADo m (arr (m + 1) g m) ow nv = 0)).toNat *
    (decide (DBLo m (arr (m + 1) g m) ow nv = J)).toNat

def slotMul (k m : ℕ) (g : ℕ → ℕ) (ow nv a b : ℕ) : ℕ :=
  k * slotV m (arr (m + 1) g m) ow nv a b (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) (g a))
    (rd ow (nv + 1) (g b))

def validMul (k m : ℕ) (f g : ℕ → ℕ) (ow nv a b : ℕ) : ℕ :=
  k * validV m (arr (m + 1) g m) ow nv (rd ow (nv + 1) a) (rd ow (nv + 1) (g a)) (rd ow (nv + 1) (f a))
    (rd ow (nv + 1) (g (f a))) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (g (f b)))

def eqMul (k m : ℕ) (f g : ℕ → ℕ) (a b : ℕ) : ℕ :=
  k * (decide (arr (m + 1) (repF g a b (f a) (f b)) m = arr (m + 1) f m)).toNat

theorem stratMul_le {k : ℕ} (h : k ≤ 1) (m : ℕ) (g : ℕ → ℕ) (ow nv J : ℕ) : stratMul k m g ow nv J ≤ 1 := by
  unfold stratMul; repeat (first | apply mul_toNat_le_one | exact h)

theorem slotMul_le {k : ℕ} (h : k ≤ 1) (m : ℕ) (g : ℕ → ℕ) (ow nv a b : ℕ) : slotMul k m g ow nv a b ≤ 1 := by
  unfold slotMul; exact nat_mul_le_one h (slotV_le _ _ _ _ _ _ _ _ _ _)

theorem validMul_le {k : ℕ} (h : k ≤ 1) (m : ℕ) (f g : ℕ → ℕ) (ow nv a b : ℕ) : validMul k m f g ow nv a b ≤ 1 := by
  unfold validMul; exact nat_mul_le_one h (validV_le _ _ _ _ _ _ _ _ _ _)

theorem eqMul_le {k : ℕ} (h : k ≤ 1) (m : ℕ) (f g : ℕ → ℕ) (a b : ℕ) : eqMul k m f g a b ≤ 1 := by
  unfold eqMul; exact mul_toNat_le_one _ h

/-- **The inverse test** of points `a b c d` at `f`, with `g` the re-paired pairing. -/
def dinvW (m : ℕ) (f g : ℕ → ℕ) (ow nv J a b c d : ℕ) : ℕ :=
  eqMul (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv J) m g ow nv a b) m f g ow nv a b)
    m f g a b

theorem dinvW_le (m : ℕ) (f g : ℕ → ℕ) (ow nv J a b c d : ℕ) : dinvW m f g ow nv J a b c d ≤ 1 :=
  eqMul_le (validMul_le (slotMul_le (stratMul_le (nd8V_le _ _ _ _ _ _ _ _) m g ow nv J) m g ow nv a b) m f g ow nv a b) m f g a b

/-- The inverse test on the points in `z₁ z₃ z₅ z₇`. -/
def dinvCore : LS NU :=
  .seq (ptGets) (.seq (.assign (X 43) (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (ene (ev (X 5)) (ev (X 7))) (ene (ev (X 5)) (ev (X 6)))) (ene (ev (X 5)) (ev (X 8)))) (ene (ev (X 5)) (ev (X 9)))) (ene (ev (X 5)) (ev (X 11)))) (ene (ev (X 5)) (ev (X 10)))) (ene (ev (X 5)) (ev (X 12)))) (ene (ev (X 7)) (ev (X 6)))) (ene (ev (X 7)) (ev (X 8)))) (ene (ev (X 7)) (ev (X 9)))) (ene (ev (X 7)) (ev (X 11)))) (ene (ev (X 7)) (ev (X 10)))) (ene (ev (X 7)) (ev (X 12)))) (ene (ev (X 6)) (ev (X 8)))) (ene (ev (X 6)) (ev (X 9)))) (ene (ev (X 6)) (ev (X 11)))) (ene (ev (X 6)) (ev (X 10)))) (ene (ev (X 6)) (ev (X 12)))) (ene (ev (X 8)) (ev (X 9)))) (ene (ev (X 8)) (ev (X 11)))) (ene (ev (X 8)) (ev (X 10)))) (ene (ev (X 8)) (ev (X 12)))) (ene (ev (X 9)) (ev (X 11)))) (ene (ev (X 9)) (ev (X 10)))) (ene (ev (X 9)) (ev (X 12)))) (ene (ev (X 11)) (ev (X 10)))) (ene (ev (X 11)) (ev (X 12)))) (ene (ev (X 10)) (ev (X 12))))) (.seq (repCore) (.seq (.assign (X 7) (ev (X 9))) (.seq (.assign (X 8) (ev (X 10))) (.seq (ptClr) (.seq (.assign (X 23) (ev (L 2))) (.seq (.assign (L 2) (ev (X 22))) (.seq (.assign (X 22) (ec 0)) (.seq (stratL.rename L) (.seq (.assign (X 43) (emul (emul (emul (ev (X 43)) (eeq (ediv (ev (L 6)) (ec 2)) (ec 0))) (eeq (ev (L 7)) (ec 0))) (eeq (ev (L 8)) (ev (X 0))))) (.seq (.assign (L 6) (ec 0)) (.seq (.assign (L 7) (ec 0)) (.seq (.assign (L 8) (ec 0)) (.seq (slotP) (.seq (.assign (X 43) (emul (ev (X 43)) (ev (X 21)))) (.seq (.assign (X 21) (ec 0)) (.seq (validP) (.seq (.assign (X 43) (emul (ev (X 43)) (ev (X 21)))) (.seq (.assign (X 21) (ec 0)) (.seq (ptGets) (.seq (repCore) (.seq (ptClr) (.seq (.assign (X 43) (emul (ev (X 43)) (eeq (ev (X 22)) (ev (X 23))))) (.seq (.assign (X 22) (ec 0)) (.seq (.assign (L 2) (ev (X 23))) (.seq (.assign (X 23) (ec 0)) (.seq (.assign (X 5) (ec 0)) (.seq (.assign (X 6) (ec 0)) (.seq (.assign (X 7) (ec 0)) (.seq (.assign (X 8) (ec 0)) (.seq (.assign (X 30) (ev (X 43))) (.assign (X 43) (ec 0)))))))))))))))))))))))))))))))))

/-- `b₃ := [`code `i₃` is an inverse d-switching at the current pairing landing in stratum `jj`]`. -/
def dinvP : LS NU := .seq decL dinvCore

section DInv
variable {m ow nv a b c d jj m4 cc rr zz bl bc i3 c3 r3 s3 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 : ℕ} (f g : ℕ → ℕ)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_dinvCore (hf : ∀ s < m, f s < m) (hg : g = repF f a b c d) (how : ow ≤ VT m nv) (pa' : a < m)
    (pb' : b < m) (pc' : c < m) (pd' : d < m) (hx : ∀ v ∈ [jj, m4, cc, rr, zz, bl, bc, i3, c3, r3, s3, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7], v ≤ VU m nv) :
    LS.Run dinvCore (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b c d 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 0))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 (dinvW m f g ow nv jj a b c d) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 0))
      (50000 * (m + nv + 1) ^ 4) (Nat.size (VU m nv)) := by
  have hx0 := hx
  simp only [List.forall_mem_cons, and_true] at hx0
  obtain ⟨x_jj, x_m4, x_cc, x_rr, x_zz, x_bl, x_bc, x_i3, x_c3, x_r3, x_s3, x_m2, x_dl, x_sq, x_k0, x_k1, x_k2, x_k3, x_k4, x_k5, x_k6, x_k7⟩ := hx0
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hW1 := one_le_size_VU m nv
  have hVV := VT_le_VU m nv
  have how' := hVV.trans' how
  have hnn : nv * nv ≤ VU m nv := (sq_le_VT m nv).trans hVV
  have pfa := hf _ pa'
  have pfb := hf _ pb'
  have pfc := hf _ pc'
  have pfd := hf _ pd'
  have hG : ∀ s < m, g s < m := hg ▸ repF_lt hf pa' pb' pc' pd'
  have pga := hG _ pa'
  have pgb := hG _ pb'
  have pgfa := hG _ pfa
  have pgfb := hG _ pfb
  have hG2 := repF_lt hG pa' pb' pfa pfb
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hG1 : ∀ s < m, g s < m + 1 := fun s hs => by have := hG s hs; omega
  have hG21 : ∀ s < m, (repF g a b (f a) (f b)) s < m + 1 := fun s hs => by have := hG2 s hs; omega
  have qF := arr_le_VU (nv := nv) hf1
  have qG := arr_le_VU (nv := nv) hG1
  have qG2 := arr_le_VU (nv := nv) hG21
  have qFT := arr_le_VT (nv := nv) hf1
  have qGT := arr_le_VT (nv := nv) hG1
  have ow1 : ∀ s, rd ow (nv + 1) s < nv + 1 := fun s => rd_lt _ _ _ (by omega)
  have oa := ow1 a; have ob := ow1 b; have oc := ow1 c; have od := ow1 d
  have ofa := ow1 (f a); have ofb := ow1 (f b); have ofc := ow1 (f c); have ofd := ow1 (f d)
  have oga := ow1 (g a); have ogb := ow1 (g b); have ogfa := ow1 (g (f a)); have ogfb := ow1 (g (f b))
  have lcb : LCo m (arr (m + 1) g m) ow nv ≤ m := Nat.count_le _
  have badb : BADo m (arr (m + 1) g m) ow nv ≤ nv * nv := Nat.count_le _
  have dblb : DBLo m (arr (m + 1) g m) ow nv ≤ nv * nv := Nat.count_le _
  have e0 := nd8V_le a c b d (f a) (f c) (f b) (f d)
  have e1 := stratMul_le e0 m g ow nv jj
  have e2 := slotMul_le e1 m g ow nv a b
  have e3 := validMul_le e2 m f g ow nv a b
  have e4 := eqMul_le e3 m f g a b
  have e5 := dinvW_le m f g ow nv jj a b c d
  have es := slotV_le m (arr (m + 1) g m) ow nv a b (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) (g a)) (rd ow (nv + 1) (g b))
  have ev' := validV_le m (arr (m + 1) g m) ow nv (rd ow (nv + 1) a) (rd ow (nv + 1) (g a)) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (g (f a))) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (g (f b)))
  have st1 := run_ptGetsA (m := m) (ow := ow) (nv := nv) (z1 := a) (z3 := b) (z5 := c) (z7 := d) (fl := 0) (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (px := 0) (ps := 0) (bl := bl) (bc := bc) (i3 := i3) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := 0) (tq := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := 0) f hf how pa' pb' pc' pd' (by omega)
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have st2 := (LS.Run.assign (a := NU) (X 43) (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (ene (ev (X 5)) (ev (X 7))) (ene (ev (X 5)) (ev (X 6)))) (ene (ev (X 5)) (ev (X 8)))) (ene (ev (X 5)) (ev (X 9)))) (ene (ev (X 5)) (ev (X 11)))) (ene (ev (X 5)) (ev (X 10)))) (ene (ev (X 5)) (ev (X 12)))) (ene (ev (X 7)) (ev (X 6)))) (ene (ev (X 7)) (ev (X 8)))) (ene (ev (X 7)) (ev (X 9)))) (ene (ev (X 7)) (ev (X 11)))) (ene (ev (X 7)) (ev (X 10)))) (ene (ev (X 7)) (ev (X 12)))) (ene (ev (X 6)) (ev (X 8)))) (ene (ev (X 6)) (ev (X 9)))) (ene (ev (X 6)) (ev (X 11)))) (ene (ev (X 6)) (ev (X 10)))) (ene (ev (X 6)) (ev (X 12)))) (ene (ev (X 8)) (ev (X 9)))) (ene (ev (X 8)) (ev (X 11)))) (ene (ev (X 8)) (ev (X 10)))) (ene (ev (X 8)) (ev (X 12)))) (ene (ev (X 9)) (ev (X 11)))) (ene (ev (X 9)) (ev (X 10)))) (ene (ev (X 9)) (ev (X 12)))) (ene (ev (X 11)) (ev (X 10)))) (ene (ev (X 11)) (ev (X 12)))) (ene (ev (X 10)) (ev (X 12)))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b c d (f a) (f b) (f c) (f d) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) c) (rd ow (nv + 1) d) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (f c)) (rd ow (nv + 1) (f d)) 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b c d (f a) (f b) (f c) (f d) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) c) (rd ow (nv + 1) d) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (f c)) (rd ow (nv + 1) (f d)) 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd8V a c b d (f a) (f c) (f b) (f d)))) (by usimp <;> rfl)
  replace st2 := st2.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st3 := (run_repCore (ow := ow) (nv := nv) f hf (xS jj m4 cc rr zz a b c d (f a) (f b) (f c) (f d) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) c) (rd ow (nv + 1) d) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (f c)) (rd ow (nv + 1) (f d)) 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd8V a c b d (f a) (f c) (f b) (f d))) qFT how (by xtac)
    (by usimp; omega) (by usimp; omega) (by usimp; omega) (by usimp; omega) (by usimp) (by usimp) (by usimp) (by usimp)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b c d (f a) (f b) (f c) (f d) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) c) (rd ow (nv + 1) d) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (f c)) (rd ow (nv + 1) (f d)) 0 (arr (m + 1) g m) 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd8V a c b d (f a) (f c) (f b) (f d)))) (by usimp; rw [hg])
  have st4 := (LS.Run.assign (a := NU) (X 7) (ev (X 9)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b c d (f a) (f b) (f c) (f d) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) c) (rd ow (nv + 1) d) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (f c)) (rd ow (nv + 1) (f d)) 0 (arr (m + 1) g m) 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd8V a c b d (f a) (f c) (f b) (f d)))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) d (f a) (f b) (f c) (f d) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) c) (rd ow (nv + 1) d) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (f c)) (rd ow (nv + 1) (f d)) 0 (arr (m + 1) g m) 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd8V a c b d (f a) (f c) (f b) (f d)))) (by usimp <;> rfl)
  replace st4 := st4.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st5 := (LS.Run.assign (a := NU) (X 8) (ev (X 10)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) d (f a) (f b) (f c) (f d) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) c) (rd ow (nv + 1) d) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (f c)) (rd ow (nv + 1) (f d)) 0 (arr (m + 1) g m) 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd8V a c b d (f a) (f c) (f b) (f d)))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) (f a) (f b) (f c) (f d) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) c) (rd ow (nv + 1) d) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (f c)) (rd ow (nv + 1) (f d)) 0 (arr (m + 1) g m) 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd8V a c b d (f a) (f c) (f b) (f d)))) (by usimp <;> rfl)
  replace st5 := st5.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st6 := run_ptClr (m := m) (pa := arr (m + 1) f m) (ow := ow) (nv := nv) (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (z1 := a) (z3 := b) (z5 := (f a)) (z7 := (f b)) (y1 := (f a)) (y3 := (f b)) (y5 := (f c)) (y7 := (f d)) (g1 := (rd ow (nv + 1) a)) (g3 := (rd ow (nv + 1) b)) (g5 := (rd ow (nv + 1) c)) (g7 := (rd ow (nv + 1) d)) (h1 := (rd ow (nv + 1) (f a))) (h3 := (rd ow (nv + 1) (f b))) (h5 := (rd ow (nv + 1) (f c))) (h7 := (rd ow (nv + 1) (f d))) (fl := 0) (px := (arr (m + 1) g m)) (ps := 0) (bl := bl) (bc := bc) (i3 := i3) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := 0) (tq := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := (nd8V a c b d (f a) (f c) (f b) (f d))) qFT how
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have st7 := (LS.Run.assign (a := NU) (X 23) (ev (L 2)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) g m) 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd8V a c b d (f a) (f c) (f b) (f d)))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) g m) (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd8V a c b d (f a) (f c) (f b) (f d)))) (by usimp <;> rfl)
  replace st7 := st7.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st8 := (LS.Run.assign (a := NU) (L 2) (ev (X 22)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) g m) (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd8V a c b d (f a) (f c) (f b) (f d)))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) g m) (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd8V a c b d (f a) (f c) (f b) (f d)))) (by usimp <;> rfl)
  replace st8 := st8.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st9 := (LS.Run.assign (a := NU) (X 22) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) g m) (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd8V a c b d (f a) (f c) (f b) (f d)))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd8V a c b d (f a) (f c) (f b) (f d)))) (by usimp <;> rfl)
  replace st9 := st9.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st10 := ((run_stratL (m := m) (pa := arr (m + 1) g m) (ow := ow) (nv := nv) qGT how).mono le_rfl (Nat.size_le_size hVV)).liftL
    (x := xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd8V a c b d (f a) (f c) (f b) (f d))) (by xtac)
  have st11 := (LS.Run.assign (a := NU) (X 43) (emul (emul (emul (ev (X 43)) (eeq (ediv (ev (L 6)) (ec 2)) (ec 0))) (eeq (ev (L 7)) (ec 0))) (eeq (ev (L 8)) (ev (X 0)))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv (LCo m (arr (m + 1) g m) ow nv) (BADo m (arr (m + 1) g m) ow nv) (DBLo m (arr (m + 1) g m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd8V a c b d (f a) (f c) (f b) (f d)))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv (LCo m (arr (m + 1) g m) ow nv) (BADo m (arr (m + 1) g m) ow nv) (DBLo m (arr (m + 1) g m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj))) (by usimp <;> rfl)
  replace st11 := st11.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st12 := (LS.Run.assign (a := NU) (L 6) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv (LCo m (arr (m + 1) g m) ow nv) (BADo m (arr (m + 1) g m) ow nv) (DBLo m (arr (m + 1) g m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 (BADo m (arr (m + 1) g m) ow nv) (DBLo m (arr (m + 1) g m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj))) (by usimp <;> rfl)
  replace st12 := st12.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st13 := (LS.Run.assign (a := NU) (L 7) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 (BADo m (arr (m + 1) g m) ow nv) (DBLo m (arr (m + 1) g m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 (DBLo m (arr (m + 1) g m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj))) (by usimp <;> rfl)
  replace st13 := st13.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st14 := (LS.Run.assign (a := NU) (L 8) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 (DBLo m (arr (m + 1) g m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj))) (by usimp <;> rfl)
  replace st14 := st14.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st15 := run_slotPA (m := m) (ow := ow) (nv := nv) (z1 := a) (z3 := b) (z5 := f a) (z7 := f b) (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (px := 0) (ps := (arr (m + 1) f m)) (bl := bl) (bc := bc) (i3 := i3) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := 0) (tq := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj)) g hG how pa' pb' pfa pfb
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have st16 := (LS.Run.assign (a := NU) (X 43) (emul (ev (X 43)) (ev (X 21))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 (slotV m (arr (m + 1) g m) ow nv a b (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) (g a)) (rd ow (nv + 1) (g b))) 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 (slotV m (arr (m + 1) g m) ow nv a b (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) (g a)) (rd ow (nv + 1) (g b))) 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b))) (by usimp <;> rfl)
  replace st16 := st16.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st17 := (LS.Run.assign (a := NU) (X 21) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 (slotV m (arr (m + 1) g m) ow nv a b (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) (g a)) (rd ow (nv + 1) (g b))) 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b))) (by usimp <;> rfl)
  replace st17 := st17.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st18 := run_validPA (m := m) (ow := ow) (nv := nv) (z1 := a) (z3 := b) (z5 := f a) (z7 := f b) (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (px := 0) (ps := (arr (m + 1) f m)) (bl := bl) (bc := bc) (i3 := i3) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := 0) (tq := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b)) g hG how pa' pb' pfa pfb
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have st19 := (LS.Run.assign (a := NU) (X 43) (emul (ev (X 43)) (ev (X 21))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 (validV m (arr (m + 1) g m) ow nv (rd ow (nv + 1) a) (rd ow (nv + 1) (g a)) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (g (f a))) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (g (f b)))) 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 (validV m (arr (m + 1) g m) ow nv (rd ow (nv + 1) a) (rd ow (nv + 1) (g a)) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (g (f a))) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (g (f b)))) 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b))) (by usimp <;> rfl)
  replace st19 := st19.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st20 := (LS.Run.assign (a := NU) (X 21) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 (validV m (arr (m + 1) g m) ow nv (rd ow (nv + 1) a) (rd ow (nv + 1) (g a)) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (g (f a))) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (g (f b)))) 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b))) (by usimp <;> rfl)
  replace st20 := st20.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st21 := run_ptGetsA (m := m) (ow := ow) (nv := nv) (z1 := a) (z3 := b) (z5 := f a) (z7 := f b) (fl := 0) (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (px := 0) (ps := (arr (m + 1) f m)) (bl := bl) (bc := bc) (i3 := i3) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := 0) (tq := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b)) g hG how pa' pb' pfa pfb (by omega)
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have st22 := (run_repCore (ow := ow) (nv := nv) g hG (xS jj m4 cc rr zz a b (f a) (f b) (g a) (g b) (g (f a)) (g (f b)) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (g a)) (rd ow (nv + 1) (g b)) (rd ow (nv + 1) (g (f a))) (rd ow (nv + 1) (g (f b))) 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b)) qGT how (by xtac)
    (by usimp; omega) (by usimp; omega) (by usimp; omega) (by usimp; omega) (by usimp) (by usimp) (by usimp) (by usimp)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) (g a) (g b) (g (f a)) (g (f b)) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (g a)) (rd ow (nv + 1) (g b)) (rd ow (nv + 1) (g (f a))) (rd ow (nv + 1) (g (f b))) 0 (arr (m + 1) (repF g a b (f a) (f b)) m) (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b))) (by usimp)
  have st23 := run_ptClr (m := m) (pa := arr (m + 1) g m) (ow := ow) (nv := nv) (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (z1 := a) (z3 := b) (z5 := (f a)) (z7 := (f b)) (y1 := (g a)) (y3 := (g b)) (y5 := (g (f a))) (y7 := (g (f b))) (g1 := (rd ow (nv + 1) a)) (g3 := (rd ow (nv + 1) b)) (g5 := (rd ow (nv + 1) (f a))) (g7 := (rd ow (nv + 1) (f b))) (h1 := (rd ow (nv + 1) (g a))) (h3 := (rd ow (nv + 1) (g b))) (h5 := (rd ow (nv + 1) (g (f a)))) (h7 := (rd ow (nv + 1) (g (f b)))) (fl := 0) (px := (arr (m + 1) (repF g a b (f a) (f b)) m)) (ps := (arr (m + 1) f m)) (bl := bl) (bc := bc) (i3 := i3) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := 0) (tq := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b)) qGT how
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have st24 := (LS.Run.assign (a := NU) (X 43) (emul (ev (X 43)) (eeq (ev (X 22)) (ev (X 23)))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) (repF g a b (f a) (f b)) m) (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) (repF g a b (f a) (f b)) m) (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMul (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b) m f g a b))) (by usimp <;> rfl)
  replace st24 := st24.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st25 := (LS.Run.assign (a := NU) (X 22) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) (repF g a b (f a) (f b)) m) (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMul (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b) m f g a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMul (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b) m f g a b))) (by usimp <;> rfl)
  replace st25 := st25.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st26 := (LS.Run.assign (a := NU) (L 2) (ev (X 23)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMul (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b) m f g a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMul (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b) m f g a b))) (by usimp <;> rfl)
  replace st26 := st26.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st27 := (LS.Run.assign (a := NU) (X 23) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMul (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b) m f g a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMul (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b) m f g a b))) (by usimp <;> rfl)
  replace st27 := st27.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st28 := (LS.Run.assign (a := NU) (X 5) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMul (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b) m f g a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMul (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b) m f g a b))) (by usimp <;> rfl)
  replace st28 := st28.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st29 := (LS.Run.assign (a := NU) (X 6) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 b (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMul (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b) m f g a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMul (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b) m f g a b))) (by usimp <;> rfl)
  replace st29 := st29.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st30 := (LS.Run.assign (a := NU) (X 7) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMul (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b) m f g a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMul (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b) m f g a b))) (by usimp <;> rfl)
  replace st30 := st30.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st31 := (LS.Run.assign (a := NU) (X 8) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMul (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b) m f g a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMul (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b) m f g a b))) (by usimp <;> rfl)
  replace st31 := st31.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st32 := (LS.Run.assign (a := NU) (X 30) (ev (X 43)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMul (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b) m f g a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 (dinvW m f g ow nv jj a b c d) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMul (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b) m f g a b))) (by usimp <;> rfl)
  replace st32 := st32.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st33 := (LS.Run.assign (a := NU) (X 43) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 (dinvW m f g ow nv jj a b c d) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMul (validMul (slotMul (stratMul (nd8V a c b d (f a) (f c) (f b) (f d)) m g ow nv jj) m g ow nv a b) m f g ow nv a b) m f g a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 (dinvW m f g ow nv jj a b c d) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 0)) (by usimp <;> rfl)
  replace st33 := st33.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  refine (st1.seq (st2.seq (st3.seq (st4.seq (st5.seq (st6.seq (st7.seq (st8.seq (st9.seq (st10.seq (st11.seq (st12.seq (st13.seq (st14.seq (st15.seq (st16.seq (st17.seq (st18.seq (st19.seq (st20.seq (st21.seq (st22.seq (st23.seq (st24.seq (st25.seq (st26.seq (st27.seq (st28.seq (st29.seq (st30.seq (st31.seq (st32.seq (st33))))))))))))))))))))))))))))))))).mono ?_ le_rfl
  have hQ := quad_le_Q m nv
  clear * - hQ
  omega
end DInv

end

end FullParams

end RegularSampling
