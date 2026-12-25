/-
  M5, switching samplers: the register file of FB's switching step.

  The step runs on `uS a x = Fin.append a x`: the 26 registers `a` of the stratum computation (`tS`), then 44 more
  (`xS`). Programs on the stratum registers lift by renaming through `L = Fin.castAdd 44` (`LS.Run.liftL`); the extra
  registers are `X j = Fin.natAdd 26 j`.
-/
import RegularSampling.Full.FBStratum
import RegularSampling.Full.ClsLeaf

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp

noncomputable section

/-- The step's register count. -/
abbrev NU : ℕ := 26 + 44

/-- The step's registers: the stratum registers, then the extra ones. -/
def uS (a : Fin 26 → ℕ) (x : Fin 44 → ℕ) : Fin NU → ℕ := Fin.append a x

/-- A stratum register. -/
abbrev L (i : Fin 26) : Fin NU := Fin.castAdd 44 i

/-- An extra register. -/
abbrev X (j : Fin 44) : Fin NU := Fin.natAdd 26 j

section uSLemmas
variable (a : Fin 26 → ℕ) (x : Fin 44 → ℕ) (v : ℕ)

@[simp] theorem uS_L (i : Fin 26) : uS a x (L i) = a i := Fin.append_left a x i
@[simp] theorem uS_X (j : Fin 44) : uS a x (X j) = x j := Fin.append_right a x j

@[simp] theorem uS_uL (i : Fin 26) : Function.update (uS a x) (L i) v = uS (Function.update a i v) x := by
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · rw [uS_L]
    by_cases h : k = i
    · subst h; simp
    · rw [Function.update_of_ne (fun e => h (Fin.castAdd_injective _ _ e)), Function.update_of_ne h, uS_L]
  · rw [Function.update_of_ne (fun e => by simp [Fin.ext_iff] at e; omega), uS_X, uS_X]

@[simp] theorem uS_uX (j : Fin 44) : Function.update (uS a x) (X j) v = uS a (Function.update x j v) := by
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · rw [Function.update_of_ne (fun e => by simp [Fin.ext_iff] at e; omega), uS_L, uS_L]
  · rw [uS_X]
    by_cases h : k = j
    · subst h; simp
    · rw [Function.update_of_ne (fun e => h (Fin.natAdd_injective _ _ e)), Function.update_of_ne h, uS_X]

theorem uS_comp_L : uS a x ∘ L = a := funext fun i => uS_L a x i

theorem L_inj : Function.Injective L := Fin.castAdd_injective _ _

theorem merge_L (a' : Fin 26 → ℕ) : merge L (uS a x) a' = uS a' x := by
  refine merge_eq_of L_inj _ _ _ (fun i => uS_L _ _ i) (fun j hj => ?_)
  revert hj
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · intro hk; exact absurd rfl (hk k)
  · intro _; rw [uS_X, uS_X]

theorem mszOut_L_le : mszOut L (uS a x) ≤ msz x := by
  unfold mszOut
  refine Finset.sup_le fun j _ => ?_
  split_ifs with h
  · exact Nat.zero_le _
  · revert h
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · intro hk; exact absurd ⟨k, rfl⟩ hk
    · intro _; rw [uS_X]; exact size_le_msz x k

theorem msz_uS_le : msz (uS a x) ≤ max (msz a) (msz x) := by
  refine RM.msz_le_of _ _ fun j => ?_
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [uS_L]; exact le_max_of_le_left (size_le_msz a k)
  · rw [uS_X]; exact le_max_of_le_right (size_le_msz x k)

end uSLemmas

/-- **Lifting a run on the stratum registers.** -/
theorem LS.Run.liftL {s : LS 26} {a a' : Fin 26 → ℕ} {x : Fin 44 → ℕ} {S W : ℕ} (h : LS.Run s a a' S W)
    (hx : msz x ≤ W) : LS.Run (s.rename L) (uS a x) (uS a' x) S W := by
  have h' := LS.Run.rename L_inj (τ := uS a x) (by rw [uS_comp_L]; exact h) ((mszOut_L_le a x).trans hx)
  rwa [merge_L] at h'

/-- The step's extra registers: the current doubles, M⁴; the slot count, index and code; the slot points, their partners and the owners of both; a flag; two array registers; b̲ and b; a scan's registers; a temporary; M₂, Δ, Σ[y]₂²; the coin area. -/
def xS (jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 : ℕ) : Fin 44 → ℕ := ![jj, m4, cc, rr, zz, z1, z3, z5, z7, y1, y3, y5, y7, g1, g3, g5, g7, h1, h3, h5, h7, fl, px, ps, bl, bc, i3, c3, r3, s3, b3, tq, m2, dl, sq, k0, k1, k2, k3, k4, k5, k6, k7, k8]

set_option maxRecDepth 20000

section xSLemmas
variable (jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 v : ℕ)
@[simp] theorem xS_0 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 0 = jj := rfl
@[simp] theorem xS_1 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 1 = m4 := rfl
@[simp] theorem xS_2 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 2 = cc := rfl
@[simp] theorem xS_3 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 3 = rr := rfl
@[simp] theorem xS_4 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 4 = zz := rfl
@[simp] theorem xS_5 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 5 = z1 := rfl
@[simp] theorem xS_6 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 6 = z3 := rfl
@[simp] theorem xS_7 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 7 = z5 := rfl
@[simp] theorem xS_8 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 8 = z7 := rfl
@[simp] theorem xS_9 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 9 = y1 := rfl
@[simp] theorem xS_10 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 10 = y3 := rfl
@[simp] theorem xS_11 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 11 = y5 := rfl
@[simp] theorem xS_12 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 12 = y7 := rfl
@[simp] theorem xS_13 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 13 = g1 := rfl
@[simp] theorem xS_14 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 14 = g3 := rfl
@[simp] theorem xS_15 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 15 = g5 := rfl
@[simp] theorem xS_16 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 16 = g7 := rfl
@[simp] theorem xS_17 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 17 = h1 := rfl
@[simp] theorem xS_18 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 18 = h3 := rfl
@[simp] theorem xS_19 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 19 = h5 := rfl
@[simp] theorem xS_20 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 20 = h7 := rfl
@[simp] theorem xS_21 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 21 = fl := rfl
@[simp] theorem xS_22 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 22 = px := rfl
@[simp] theorem xS_23 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 23 = ps := rfl
@[simp] theorem xS_24 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 24 = bl := rfl
@[simp] theorem xS_25 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 25 = bc := rfl
@[simp] theorem xS_26 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 26 = i3 := rfl
@[simp] theorem xS_27 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 27 = c3 := rfl
@[simp] theorem xS_28 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 28 = r3 := rfl
@[simp] theorem xS_29 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 29 = s3 := rfl
@[simp] theorem xS_30 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 30 = b3 := rfl
@[simp] theorem xS_31 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 31 = tq := rfl
@[simp] theorem xS_32 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 32 = m2 := rfl
@[simp] theorem xS_33 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 33 = dl := rfl
@[simp] theorem xS_34 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 34 = sq := rfl
@[simp] theorem xS_35 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 35 = k0 := rfl
@[simp] theorem xS_36 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 36 = k1 := rfl
@[simp] theorem xS_37 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 37 = k2 := rfl
@[simp] theorem xS_38 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 38 = k3 := rfl
@[simp] theorem xS_39 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 39 = k4 := rfl
@[simp] theorem xS_40 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 40 = k5 := rfl
@[simp] theorem xS_41 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 41 = k6 := rfl
@[simp] theorem xS_42 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 42 = k7 := rfl
@[simp] theorem xS_43 : xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 43 = k8 := rfl
@[simp] theorem xS_u0 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 0 v = xS v m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u1 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 1 v = xS jj v cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u2 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 2 v = xS jj m4 v rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u3 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 3 v = xS jj m4 cc v zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u4 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 4 v = xS jj m4 cc rr v z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u5 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 5 v = xS jj m4 cc rr zz v z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u6 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 6 v = xS jj m4 cc rr zz z1 v z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u7 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 7 v = xS jj m4 cc rr zz z1 z3 v z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u8 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 8 v = xS jj m4 cc rr zz z1 z3 z5 v y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u9 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 9 v = xS jj m4 cc rr zz z1 z3 z5 z7 v y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u10 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 10 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 v y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u11 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 11 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 v y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u12 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 12 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 v g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u13 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 13 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 v g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u14 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 14 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 v g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u15 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 15 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 v g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u16 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 16 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 v h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u17 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 17 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 v h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u18 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 18 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 v h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u19 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 19 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 v h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u20 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 20 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 v fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u21 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 21 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 v px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u22 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 22 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl v ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u23 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 23 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px v bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u24 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 24 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps v bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u25 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 25 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl v i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u26 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 26 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc v c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u27 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 27 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 v r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u28 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 28 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 v s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u29 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 29 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 v b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u30 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 30 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 v tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u31 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 31 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 v m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u32 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 32 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq v dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u33 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 33 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 v sq k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u34 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 34 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl v k0 k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u35 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 35 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq v k1 k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u36 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 36 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 v k2 k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u37 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 37 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 v k3 k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u38 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 38 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 v k4 k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u39 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 39 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 v k5 k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u40 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 40 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 v k6 k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u41 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 41 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 v k7 k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u42 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 42 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 v k8 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem xS_u43 : Function.update (xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 k8) 43 v = xS jj m4 cc rr zz z1 z3 z5 z7 y1 y3 y5 y7 g1 g3 g5 g7 h1 h3 h5 h7 fl px ps bl bc i3 c3 r3 s3 b3 tq m2 dl sq k0 k1 k2 k3 k4 k5 k6 k7 v := by
  funext j; fin_cases j <;> rfl
end xSLemmas


end

end FullParams

end RegularSampling
