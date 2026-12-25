/-
  M5, switching samplers (FB′): the inverse l-switching test (`linvCore`, generated like FB's `dinvCore`).

  At code points `a b c` of the current pairing `f`, it re-pairs by `repL f a b c = g` and tests: six distinct points,
  FB′'s stratum of `g` is `(bl, jj)`, `a` is a loop point of `g`, the forward l-switching at `(a, f a, f b)` is valid at
  `g`, and it re-pairs `g` back to `f`.
-/
import RegularSampling.Full.FBpMath
import RegularSampling.Full.FBStepScan

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp

noncomputable section

theorem repL_lt {m : ℕ} {f : ℕ → ℕ} (hf : ∀ s < m, f s < m) {a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m) :
    ∀ s < m, repL f a b c s < m := by
  have h1 := hf a ha; have h2 := hf b hb; have h3 := hf c hc
  intro s hs
  simp only [repL, Function.update_apply]
  split_ifs <;> first | assumption | exact hf s hs

section LArrForms
variable {m ow nv z1 z3 z5 z7 jj m4 cc rr zz px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 : ℕ} (f : ℕ → ℕ)

theorem run_lslotPA (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hz1 : z1 < m) (hz3 : z3 < m) (hz5 : z5 < m)
    (hz7 : z7 < m) (hx : ∀ v ∈ [jj, m4, cc, rr, zz, px, ps, bl, bc, i3, c3, r3, s3, b3, tq, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ VU m nv) :
    LS.Run lslotP (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 0 (lslotV m (arr (m + 1) f m) ow nv (rd ow (nv + 1) z1) (rd ow (nv + 1) (f z1))) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (144 * m + 216 + (50) + 36) (Nat.size (VU m nv)) := by
  have h := run_lslotP (pa := arr (m + 1) f m) (arr_le_VT fun s hs => by have := hf s hs; omega) how hz1 hz3 hz5 hz7 hx
  rwa [rd_arr hf hz1] at h

theorem run_lvalidPA (hf : ∀ s < m, f s < m) (how : ow ≤ VT m nv) (hz1 : z1 < m) (hz3 : z3 < m) (hz5 : z5 < m)
    (hz7 : z7 < m) (hx : ∀ v ∈ [jj, m4, cc, rr, zz, px, ps, bl, bc, i3, c3, r3, s3, b3, tq, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8], v ≤ VU m nv) :
    LS.Run lvalidP (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 0 0 px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz z1 z3 z5 z7 0 0 0 0 0 0 0 0 0 0 0 0 (lvalidV m (arr (m + 1) f m) ow nv (rd ow (nv + 1) z1) (rd ow (nv + 1) z3) (rd ow (nv + 1) (f z3)) (rd ow (nv + 1) z5) (rd ow (nv + 1) (f z5))) px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8))
      (144 * m + 216 + (400 + 5 * (12 + m * (36 * m + 200) + 100)) + 36) (Nat.size (VU m nv)) := by
  have h := run_lvalidP (pa := arr (m + 1) f m) (arr_le_VT fun s hs => by have := hf s hs; omega) how hz1 hz3 hz5 hz7 hx
  rwa [rd_arr hf hz3, rd_arr hf hz5] at h

end LArrForms

/-- `[`six values are distinct`]`. -/
def nd6V (x0 x1 x2 x3 x4 x5 : ℕ) : ℕ := (decide (x0 ≠ x1)).toNat * (decide (x0 ≠ x2)).toNat * (decide (x0 ≠ x3)).toNat * (decide (x0 ≠ x4)).toNat * (decide (x0 ≠ x5)).toNat * (decide (x1 ≠ x2)).toNat * (decide (x1 ≠ x3)).toNat * (decide (x1 ≠ x4)).toNat * (decide (x1 ≠ x5)).toNat * (decide (x2 ≠ x3)).toNat * (decide (x2 ≠ x4)).toNat * (decide (x2 ≠ x5)).toNat * (decide (x3 ≠ x4)).toNat * (decide (x3 ≠ x5)).toNat * (decide (x4 ≠ x5)).toNat

theorem nd6V_le (x0 x1 x2 x3 x4 x5 : ℕ) : nd6V x0 x1 x2 x3 x4 x5 ≤ 1 := by
  unfold nd6V
  repeat (first | apply mul_toNat_le_one | exact Bool.toNat_le _)

/-- The accumulated tests of the inverse l-check: FB′'s stratum `(L, J)` of the re-paired pairing. -/
def stratMulP (k m : ℕ) (g : ℕ → ℕ) (ow nv L J : ℕ) : ℕ :=
  k * (decide (LCo m (arr (m + 1) g m) ow nv / 2 = L)).toNat * (decide (BADo m (arr (m + 1) g m) ow nv = 0)).toNat *
    (decide (DBLo m (arr (m + 1) g m) ow nv = J)).toNat

def lslotMul (k m : ℕ) (g : ℕ → ℕ) (ow nv a : ℕ) : ℕ :=
  k * lslotV m (arr (m + 1) g m) ow nv (rd ow (nv + 1) a) (rd ow (nv + 1) (g a))

def lvalidMul (k m : ℕ) (f g : ℕ → ℕ) (ow nv a b : ℕ) : ℕ :=
  k * lvalidV m (arr (m + 1) g m) ow nv (rd ow (nv + 1) a) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (g (f a)))
    (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (g (f b)))

def eqMulL (k m : ℕ) (f g : ℕ → ℕ) (a b : ℕ) : ℕ :=
  k * (decide (arr (m + 1) (repL g a (f a) (f b)) m = arr (m + 1) f m)).toNat

theorem stratMulP_le {k : ℕ} (h : k ≤ 1) (m : ℕ) (g : ℕ → ℕ) (ow nv L J : ℕ) : stratMulP k m g ow nv L J ≤ 1 := by
  unfold stratMulP; repeat (first | apply mul_toNat_le_one | exact h)

theorem lslotMul_le {k : ℕ} (h : k ≤ 1) (m : ℕ) (g : ℕ → ℕ) (ow nv a : ℕ) : lslotMul k m g ow nv a ≤ 1 := by
  unfold lslotMul; exact nat_mul_le_one h (lslotV_le _ _ _ _ _ _)

theorem lvalidMul_le {k : ℕ} (h : k ≤ 1) (m : ℕ) (f g : ℕ → ℕ) (ow nv a b : ℕ) : lvalidMul k m f g ow nv a b ≤ 1 := by
  unfold lvalidMul; exact nat_mul_le_one h (lvalidV_le _ _ _ _ _ _ _ _ _)

theorem eqMulL_le {k : ℕ} (h : k ≤ 1) (m : ℕ) (f g : ℕ → ℕ) (a b : ℕ) : eqMulL k m f g a b ≤ 1 := by
  unfold eqMulL; exact mul_toNat_le_one _ h

/-- **The inverse l-test** of points `a b c` at `f`, with `g` the re-paired pairing. -/
def linvW (m : ℕ) (f g : ℕ → ℕ) (ow nv L J a b c : ℕ) : ℕ :=
  eqMulL (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv L J) m g ow nv a) m f g ow nv a b)
    m f g a b

theorem linvW_le (m : ℕ) (f g : ℕ → ℕ) (ow nv L J a b c : ℕ) : linvW m f g ow nv L J a b c ≤ 1 :=
  eqMulL_le (lvalidMul_le (lslotMul_le (stratMulP_le (nd6V_le _ _ _ _ _ _) m g ow nv L J) m g ow nv a) m f g ow nv a b) m f g a b

/-- The inverse l-test on the points in `z₁ z₃ z₅`. -/
def linvCore : LS NU :=
  .seq (ptGets) (.seq (.assign (X 43) (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (ene (ev (X 5)) (ev (X 6))) (ene (ev (X 5)) (ev (X 9)))) (ene (ev (X 5)) (ev (X 7)))) (ene (ev (X 5)) (ev (X 10)))) (ene (ev (X 5)) (ev (X 11)))) (ene (ev (X 6)) (ev (X 9)))) (ene (ev (X 6)) (ev (X 7)))) (ene (ev (X 6)) (ev (X 10)))) (ene (ev (X 6)) (ev (X 11)))) (ene (ev (X 9)) (ev (X 7)))) (ene (ev (X 9)) (ev (X 10)))) (ene (ev (X 9)) (ev (X 11)))) (ene (ev (X 7)) (ev (X 10)))) (ene (ev (X 7)) (ev (X 11)))) (ene (ev (X 10)) (ev (X 11))))) (.seq (lRepCore) (.seq (.assign (X 6) (ev (X 9))) (.seq (.assign (X 7) (ev (X 10))) (.seq (ptClr) (.seq (.assign (X 23) (ev (L 2))) (.seq (.assign (L 2) (ev (X 22))) (.seq (.assign (X 22) (ec 0)) (.seq (stratL.rename L) (.seq (.assign (X 43) (emul (emul (emul (ev (X 43)) (eeq (ediv (ev (L 6)) (ec 2)) (ev (X 24)))) (eeq (ev (L 7)) (ec 0))) (eeq (ev (L 8)) (ev (X 0))))) (.seq (.assign (L 6) (ec 0)) (.seq (.assign (L 7) (ec 0)) (.seq (.assign (L 8) (ec 0)) (.seq (lslotP) (.seq (.assign (X 43) (emul (ev (X 43)) (ev (X 21)))) (.seq (.assign (X 21) (ec 0)) (.seq (lvalidP) (.seq (.assign (X 43) (emul (ev (X 43)) (ev (X 21)))) (.seq (.assign (X 21) (ec 0)) (.seq (ptGets) (.seq (lRepCore) (.seq (ptClr) (.seq (.assign (X 43) (emul (ev (X 43)) (eeq (ev (X 22)) (ev (X 23))))) (.seq (.assign (X 22) (ec 0)) (.seq (.assign (L 2) (ev (X 23))) (.seq (.assign (X 23) (ec 0)) (.seq (.assign (X 5) (ec 0)) (.seq (.assign (X 6) (ec 0)) (.seq (.assign (X 7) (ec 0)) (.seq (.assign (X 30) (ev (X 43))) (.assign (X 43) (ec 0))))))))))))))))))))))))))))))))

/-- `b₃ := [`code `i₃` is an inverse l-switching at the current pairing landing in stratum `(bl, jj)`]`. -/
def linvP : LS NU := .seq decL linvCore

section LInv
variable {m ow nv a b c jj m4 cc rr zz bl bc i3 c3 r3 s3 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 : ℕ} (f g : ℕ → ℕ)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_linvCore (hf : ∀ s < m, f s < m) (hg : g = repL f a b c) (how : ow ≤ VT m nv) (pa' : a < m)
    (pb' : b < m) (pc' : c < m) (hx : ∀ v ∈ [jj, m4, cc, rr, zz, bl, bc, i3, c3, r3, s3, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7], v ≤ VU m nv) :
    LS.Run linvCore (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b c 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 0))
      (uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 (linvW m f g ow nv bl jj a b c) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 0))
      (50000 * (m + nv + 1) ^ 4) (Nat.size (VU m nv)) := by
  have hx0 := hx
  simp only [List.forall_mem_cons, and_true] at hx0
  obtain ⟨x_jj, x_m4, x_cc, x_rr, x_zz, x_bl, x_bc, x_i3, x_c3, x_r3, x_s3, x_m2, x_dl, x_sq, x_k0, x_k1, x_k2, x_k3, x_k4, x_k5, x_k6, x_k7⟩ := hx0
  have hm : m + nv + 8 ≤ VU m nv := le_VU le_rfl
  have hW1 := one_le_size_VU m nv
  have hVV := VT_le_VU m nv
  have how' := hVV.trans' how
  have hnn : nv * nv ≤ VU m nv := (sq_le_VT m nv).trans hVV
  have p0 : 0 < m := by omega
  have pfa := hf _ pa'
  have pfb := hf _ pb'
  have pfc := hf _ pc'
  have pf0 := hf _ p0
  have hG : ∀ s < m, g s < m := hg ▸ repL_lt hf pa' pb' pc'
  have pga := hG _ pa'
  have pgfa := hG _ pfa
  have pgfb := hG _ pfb
  have pg0 := hG _ p0
  have hG2 := repL_lt hG pa' pfa pfb
  have hf1 : ∀ s < m, f s < m + 1 := fun s hs => by have := hf s hs; omega
  have hG1 : ∀ s < m, g s < m + 1 := fun s hs => by have := hG s hs; omega
  have hG21 : ∀ s < m, (repL g a (f a) (f b)) s < m + 1 := fun s hs => by have := hG2 s hs; omega
  have qF := arr_le_VU (nv := nv) hf1
  have qG := arr_le_VU (nv := nv) hG1
  have qG2 := arr_le_VU (nv := nv) hG21
  have qFT := arr_le_VT (nv := nv) hf1
  have qGT := arr_le_VT (nv := nv) hG1
  have ow1 : ∀ s, rd ow (nv + 1) s < nv + 1 := fun s => rd_lt _ _ _ (by omega)
  have oa := ow1 a; have ob := ow1 b; have oc := ow1 c; have o0 := ow1 0
  have ofa := ow1 (f a); have ofb := ow1 (f b); have ofc := ow1 (f c); have of0 := ow1 (f 0)
  have oga := ow1 (g a); have ogfa := ow1 (g (f a)); have ogfb := ow1 (g (f b)); have og0 := ow1 (g 0)
  have lcb : LCo m (arr (m + 1) g m) ow nv ≤ m := Nat.count_le _
  have badb : BADo m (arr (m + 1) g m) ow nv ≤ nv * nv := Nat.count_le _
  have dblb : DBLo m (arr (m + 1) g m) ow nv ≤ nv * nv := Nat.count_le _
  have e0 := nd6V_le a b (f a) c (f b) (f c)
  have e1 := stratMulP_le e0 m g ow nv bl jj
  have e2 := lslotMul_le e1 m g ow nv a
  have e3 := lvalidMul_le e2 m f g ow nv a b
  have e4 := eqMulL_le e3 m f g a b
  have e5 := linvW_le m f g ow nv bl jj a b c
  have es := lslotV_le m (arr (m + 1) g m) ow nv (rd ow (nv + 1) a) (rd ow (nv + 1) (g a))
  have ev' := lvalidV_le m (arr (m + 1) g m) ow nv (rd ow (nv + 1) a) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (g (f a))) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (g (f b)))
  have st1 := run_ptGetsA (m := m) (ow := ow) (nv := nv) (z1 := a) (z3 := b) (z5 := c) (z7 := 0) (fl := 0) (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (px := 0) (ps := 0) (bl := bl) (bc := bc) (i3 := i3) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := 0) (tq := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := 0) f hf how pa' pb' pc' p0 (by omega)
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have st2 := (LS.Run.assign (a := NU) (X 43) (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (emul (ene (ev (X 5)) (ev (X 6))) (ene (ev (X 5)) (ev (X 9)))) (ene (ev (X 5)) (ev (X 7)))) (ene (ev (X 5)) (ev (X 10)))) (ene (ev (X 5)) (ev (X 11)))) (ene (ev (X 6)) (ev (X 9)))) (ene (ev (X 6)) (ev (X 7)))) (ene (ev (X 6)) (ev (X 10)))) (ene (ev (X 6)) (ev (X 11)))) (ene (ev (X 9)) (ev (X 7)))) (ene (ev (X 9)) (ev (X 10)))) (ene (ev (X 9)) (ev (X 11)))) (ene (ev (X 7)) (ev (X 10)))) (ene (ev (X 7)) (ev (X 11)))) (ene (ev (X 10)) (ev (X 11)))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b c 0 (f a) (f b) (f c) (f 0) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) c) (rd ow (nv + 1) 0) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (f c)) (rd ow (nv + 1) (f 0)) 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 0)) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b c 0 (f a) (f b) (f c) (f 0) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) c) (rd ow (nv + 1) 0) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (f c)) (rd ow (nv + 1) (f 0)) 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd6V a b (f a) c (f b) (f c)))) (by usimp <;> rfl)
  replace st2 := st2.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st3 := (run_lRepCore (ow := ow) (nv := nv) f hf (xS jj m4 cc rr zz a b c 0 (f a) (f b) (f c) (f 0) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) c) (rd ow (nv + 1) 0) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (f c)) (rd ow (nv + 1) (f 0)) 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd6V a b (f a) c (f b) (f c))) qFT how (by xtac)
    (by usimp; omega) (by usimp; omega) (by usimp; omega) (by usimp) (by usimp) (by usimp)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b c 0 (f a) (f b) (f c) (f 0) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) c) (rd ow (nv + 1) 0) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (f c)) (rd ow (nv + 1) (f 0)) 0 (arr (m + 1) g m) 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd6V a b (f a) c (f b) (f c)))) (by usimp; rw [hg])
  have st4 := (LS.Run.assign (a := NU) (X 6) (ev (X 9)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a b c 0 (f a) (f b) (f c) (f 0) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) c) (rd ow (nv + 1) 0) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (f c)) (rd ow (nv + 1) (f 0)) 0 (arr (m + 1) g m) 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd6V a b (f a) c (f b) (f c)))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) c 0 (f a) (f b) (f c) (f 0) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) c) (rd ow (nv + 1) 0) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (f c)) (rd ow (nv + 1) (f 0)) 0 (arr (m + 1) g m) 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd6V a b (f a) c (f b) (f c)))) (by usimp <;> rfl)
  replace st4 := st4.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st5 := (LS.Run.assign (a := NU) (X 7) (ev (X 10)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) c 0 (f a) (f b) (f c) (f 0) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) c) (rd ow (nv + 1) 0) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (f c)) (rd ow (nv + 1) (f 0)) 0 (arr (m + 1) g m) 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd6V a b (f a) c (f b) (f c)))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 (f a) (f b) (f c) (f 0) (rd ow (nv + 1) a) (rd ow (nv + 1) b) (rd ow (nv + 1) c) (rd ow (nv + 1) 0) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (f c)) (rd ow (nv + 1) (f 0)) 0 (arr (m + 1) g m) 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd6V a b (f a) c (f b) (f c)))) (by usimp <;> rfl)
  replace st5 := st5.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st6 := run_ptClr (m := m) (pa := arr (m + 1) f m) (ow := ow) (nv := nv) (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (z1 := a) (z3 := (f a)) (z5 := (f b)) (z7 := 0) (y1 := (f a)) (y3 := (f b)) (y5 := (f c)) (y7 := (f 0)) (g1 := (rd ow (nv + 1) a)) (g3 := (rd ow (nv + 1) b)) (g5 := (rd ow (nv + 1) c)) (g7 := (rd ow (nv + 1) 0)) (h1 := (rd ow (nv + 1) (f a))) (h3 := (rd ow (nv + 1) (f b))) (h5 := (rd ow (nv + 1) (f c))) (h7 := (rd ow (nv + 1) (f 0))) (fl := 0) (px := (arr (m + 1) g m)) (ps := 0) (bl := bl) (bc := bc) (i3 := i3) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := 0) (tq := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := (nd6V a b (f a) c (f b) (f c))) qFT how
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have st7 := (LS.Run.assign (a := NU) (X 23) (ev (L 2)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) g m) 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd6V a b (f a) c (f b) (f c)))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) g m) (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd6V a b (f a) c (f b) (f c)))) (by usimp <;> rfl)
  replace st7 := st7.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st8 := (LS.Run.assign (a := NU) (L 2) (ev (X 22)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) g m) (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd6V a b (f a) c (f b) (f c)))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) g m) (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd6V a b (f a) c (f b) (f c)))) (by usimp <;> rfl)
  replace st8 := st8.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st9 := (LS.Run.assign (a := NU) (X 22) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) g m) (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd6V a b (f a) c (f b) (f c)))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd6V a b (f a) c (f b) (f c)))) (by usimp <;> rfl)
  replace st9 := st9.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st10 := ((run_stratL (m := m) (pa := arr (m + 1) g m) (ow := ow) (nv := nv) qGT how).mono le_rfl (Nat.size_le_size hVV)).liftL
    (x := xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd6V a b (f a) c (f b) (f c))) (by xtac)
  have st11 := (LS.Run.assign (a := NU) (X 43) (emul (emul (emul (ev (X 43)) (eeq (ediv (ev (L 6)) (ec 2)) (ev (X 24)))) (eeq (ev (L 7)) (ec 0))) (eeq (ev (L 8)) (ev (X 0)))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv (LCo m (arr (m + 1) g m) ow nv) (BADo m (arr (m + 1) g m) ow nv) (DBLo m (arr (m + 1) g m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (nd6V a b (f a) c (f b) (f c)))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv (LCo m (arr (m + 1) g m) ow nv) (BADo m (arr (m + 1) g m) ow nv) (DBLo m (arr (m + 1) g m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj))) (by usimp <;> rfl)
  replace st11 := st11.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st12 := (LS.Run.assign (a := NU) (L 6) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv (LCo m (arr (m + 1) g m) ow nv) (BADo m (arr (m + 1) g m) ow nv) (DBLo m (arr (m + 1) g m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 (BADo m (arr (m + 1) g m) ow nv) (DBLo m (arr (m + 1) g m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj))) (by usimp <;> rfl)
  replace st12 := st12.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st13 := (LS.Run.assign (a := NU) (L 7) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 (BADo m (arr (m + 1) g m) ow nv) (DBLo m (arr (m + 1) g m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 (DBLo m (arr (m + 1) g m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj))) (by usimp <;> rfl)
  replace st13 := st13.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st14 := (LS.Run.assign (a := NU) (L 8) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 (DBLo m (arr (m + 1) g m) ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj))) (by usimp <;> rfl)
  replace st14 := st14.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st15 := run_lslotPA (m := m) (ow := ow) (nv := nv) (z1 := a) (z3 := f a) (z5 := f b) (z7 := 0) (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (px := 0) (ps := (arr (m + 1) f m)) (bl := bl) (bc := bc) (i3 := i3) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := 0) (tq := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj)) g hG how pa' pfa pfb p0
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have st16 := (LS.Run.assign (a := NU) (X 43) (emul (ev (X 43)) (ev (X 21))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 (lslotV m (arr (m + 1) g m) ow nv (rd ow (nv + 1) a) (rd ow (nv + 1) (g a))) 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 (lslotV m (arr (m + 1) g m) ow nv (rd ow (nv + 1) a) (rd ow (nv + 1) (g a))) 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a))) (by usimp <;> rfl)
  replace st16 := st16.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st17 := (LS.Run.assign (a := NU) (X 21) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 (lslotV m (arr (m + 1) g m) ow nv (rd ow (nv + 1) a) (rd ow (nv + 1) (g a))) 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a))) (by usimp <;> rfl)
  replace st17 := st17.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st18 := run_lvalidPA (m := m) (ow := ow) (nv := nv) (z1 := a) (z3 := f a) (z5 := f b) (z7 := 0) (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (px := 0) (ps := (arr (m + 1) f m)) (bl := bl) (bc := bc) (i3 := i3) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := 0) (tq := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a)) g hG how pa' pfa pfb p0
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have st19 := (LS.Run.assign (a := NU) (X 43) (emul (ev (X 43)) (ev (X 21))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 (lvalidV m (arr (m + 1) g m) ow nv (rd ow (nv + 1) a) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (g (f a))) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (g (f b)))) 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 (lvalidV m (arr (m + 1) g m) ow nv (rd ow (nv + 1) a) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (g (f a))) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (g (f b)))) 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b))) (by usimp <;> rfl)
  replace st19 := st19.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st20 := (LS.Run.assign (a := NU) (X 21) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 (lvalidV m (arr (m + 1) g m) ow nv (rd ow (nv + 1) a) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (g (f a))) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) (g (f b)))) 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b))) (by usimp <;> rfl)
  replace st20 := st20.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st21 := run_ptGetsA (m := m) (ow := ow) (nv := nv) (z1 := a) (z3 := f a) (z5 := f b) (z7 := 0) (fl := 0) (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (px := 0) (ps := (arr (m + 1) f m)) (bl := bl) (bc := bc) (i3 := i3) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := 0) (tq := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b)) g hG how pa' pfa pfb p0 (by omega)
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have st22 := (run_lRepCore (ow := ow) (nv := nv) g hG (xS jj m4 cc rr zz a (f a) (f b) 0 (g a) (g (f a)) (g (f b)) (g 0) (rd ow (nv + 1) a) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) 0) (rd ow (nv + 1) (g a)) (rd ow (nv + 1) (g (f a))) (rd ow (nv + 1) (g (f b))) (rd ow (nv + 1) (g 0)) 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b)) qGT how (by xtac)
    (by usimp; omega) (by usimp; omega) (by usimp; omega) (by usimp) (by usimp) (by usimp)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 (g a) (g (f a)) (g (f b)) (g 0) (rd ow (nv + 1) a) (rd ow (nv + 1) (f a)) (rd ow (nv + 1) (f b)) (rd ow (nv + 1) 0) (rd ow (nv + 1) (g a)) (rd ow (nv + 1) (g (f a))) (rd ow (nv + 1) (g (f b))) (rd ow (nv + 1) (g 0)) 0 (arr (m + 1) (repL g a (f a) (f b)) m) (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b))) (by usimp)
  have st23 := run_ptClr (m := m) (pa := arr (m + 1) g m) (ow := ow) (nv := nv) (jj := jj) (m4 := m4) (cc := cc) (rr := rr) (zz := zz) (z1 := a) (z3 := (f a)) (z5 := (f b)) (z7 := 0) (y1 := (g a)) (y3 := (g (f a))) (y5 := (g (f b))) (y7 := (g 0)) (g1 := (rd ow (nv + 1) a)) (g3 := (rd ow (nv + 1) (f a))) (g5 := (rd ow (nv + 1) (f b))) (g7 := (rd ow (nv + 1) 0)) (h1 := (rd ow (nv + 1) (g a))) (h3 := (rd ow (nv + 1) (g (f a)))) (h5 := (rd ow (nv + 1) (g (f b)))) (h7 := (rd ow (nv + 1) (g 0))) (fl := 0) (px := (arr (m + 1) (repL g a (f a) (f b)) m)) (ps := (arr (m + 1) f m)) (bl := bl) (bc := bc) (i3 := i3) (c3 := c3) (r3 := r3) (s3 := s3) (b3 := 0) (tq := 0) (m2 := m2) (dl := dl) (sq := sq) (k0 := k0) (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (k7 := k7) (k8 := (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b)) qGT how
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; omega)
  have st24 := (LS.Run.assign (a := NU) (X 43) (emul (ev (X 43)) (eeq (ev (X 22)) (ev (X 23)))) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) (repL g a (f a) (f b)) m) (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) (repL g a (f a) (f b)) m) (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMulL (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b) m f g a b))) (by usimp <;> rfl)
  replace st24 := st24.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st25 := (LS.Run.assign (a := NU) (X 22) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) (repL g a (f a) (f b)) m) (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMulL (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b) m f g a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMulL (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b) m f g a b))) (by usimp <;> rfl)
  replace st25 := st25.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st26 := (LS.Run.assign (a := NU) (L 2) (ev (X 23)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) g m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMulL (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b) m f g a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMulL (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b) m f g a b))) (by usimp <;> rfl)
  replace st26 := st26.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st27 := (LS.Run.assign (a := NU) (X 23) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (arr (m + 1) f m) bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMulL (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b) m f g a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMulL (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b) m f g a b))) (by usimp <;> rfl)
  replace st27 := st27.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st28 := (LS.Run.assign (a := NU) (X 5) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz a (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMulL (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b) m f g a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMulL (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b) m f g a b))) (by usimp <;> rfl)
  replace st28 := st28.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st29 := (LS.Run.assign (a := NU) (X 6) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 (f a) (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMulL (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b) m f g a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMulL (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b) m f g a b))) (by usimp <;> rfl)
  replace st29 := st29.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st30 := (LS.Run.assign (a := NU) (X 7) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 (f b) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMulL (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b) m f g a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMulL (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b) m f g a b))) (by usimp <;> rfl)
  replace st30 := st30.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st31 := (LS.Run.assign (a := NU) (X 30) (ev (X 43)) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 0 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMulL (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b) m f g a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 (linvW m f g ow nv bl jj a b c) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMulL (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b) m f g a b))) (by usimp <;> rfl)
  replace st31 := st31.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have st32 := (LS.Run.assign (a := NU) (X 43) (ec 0) (W := Nat.size (VU m nv))
    (σ := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 (linvW m f g ow nv bl jj a b c) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 (eqMulL (lvalidMul (lslotMul (stratMulP (nd6V a b (f a) c (f b) (f c)) m g ow nv bl jj) m g ow nv a) m f g ow nv a b) m f g a b))) (by utac)).congr_out
    (σ'' := uS (tS m (m + 1) (arr (m + 1) f m) ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS jj m4 cc rr zz 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 bl bc i3 c3 r3 s3 (linvW m f g ow nv bl jj a b c) 0 m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 0)) (by usimp <;> rfl)
  replace st32 := st32.mono (S' := 1000) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  refine (st1.seq (st2.seq (st3.seq (st4.seq (st5.seq (st6.seq (st7.seq (st8.seq (st9.seq (st10.seq (st11.seq (st12.seq (st13.seq (st14.seq (st15.seq (st16.seq (st17.seq (st18.seq (st19.seq (st20.seq (st21.seq (st22.seq (st23.seq (st24.seq (st25.seq (st26.seq (st27.seq (st28.seq (st29.seq (st30.seq (st31.seq (st32)))))))))))))))))))))))))))))))).mono ?_ le_rfl
  have hQ := quad_le_Q m nv
  clear * - hQ
  omega
end LInv


end

end FullParams

end RegularSampling
