/-
  M5, switching samplers: the stratum of a pairing on the machine.

  From the pairing array `PA = arr (M + 1) π M` and the owner array `OW = arr (n + 1) own M`, three counts: the loop
  points (`own p = own (π p)`), the vertex pairs `q < n²` of multiplicity above 2, and the doubles (`u < w`,
  multiplicity 2); the multiplicity of `(u, w)` is itself a scan over the points. With `StratumCount` these give
  FB's stratum.
-/
import RegularSampling.Full.FBKit
import RegularSampling.Graph.StratumCount

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp

noncomputable section

/-- The stratum computation's registers: the number of points, the pairing's base and array, the owner array and its base, n; the three results (loop points, bad pairs, doubles); the outer and inner scans' registers; the pair (u, w); three temporaries, the power, n². -/
def tS (m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn : ℕ) : Fin 26 → ℕ := ![m, b, pa, ow, bo, nv, lc, bad, dbl, i2, c2, r2, s2, b2, i1, c1, r1, s1, b1, u, w, o1, t, o2, pw, nn]

section tSLemmas
variable (m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn v : ℕ)
@[simp] theorem tS_0 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 0 = m := rfl
@[simp] theorem tS_1 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 1 = b := rfl
@[simp] theorem tS_2 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 2 = pa := rfl
@[simp] theorem tS_3 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 3 = ow := rfl
@[simp] theorem tS_4 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 4 = bo := rfl
@[simp] theorem tS_5 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 5 = nv := rfl
@[simp] theorem tS_6 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 6 = lc := rfl
@[simp] theorem tS_7 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 7 = bad := rfl
@[simp] theorem tS_8 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 8 = dbl := rfl
@[simp] theorem tS_9 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 9 = i2 := rfl
@[simp] theorem tS_10 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 10 = c2 := rfl
@[simp] theorem tS_11 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 11 = r2 := rfl
@[simp] theorem tS_12 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 12 = s2 := rfl
@[simp] theorem tS_13 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 13 = b2 := rfl
@[simp] theorem tS_14 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 14 = i1 := rfl
@[simp] theorem tS_15 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 15 = c1 := rfl
@[simp] theorem tS_16 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 16 = r1 := rfl
@[simp] theorem tS_17 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 17 = s1 := rfl
@[simp] theorem tS_18 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 18 = b1 := rfl
@[simp] theorem tS_19 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 19 = u := rfl
@[simp] theorem tS_20 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 20 = w := rfl
@[simp] theorem tS_21 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 21 = o1 := rfl
@[simp] theorem tS_22 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 22 = t := rfl
@[simp] theorem tS_23 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 23 = o2 := rfl
@[simp] theorem tS_24 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 24 = pw := rfl
@[simp] theorem tS_25 : tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn 25 = nn := rfl
@[simp] theorem tS_u0 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 0 v = tS v b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u1 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 1 v = tS m v pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u2 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 2 v = tS m b v ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u3 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 3 v = tS m b pa v bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u4 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 4 v = tS m b pa ow v nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u5 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 5 v = tS m b pa ow bo v lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u6 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 6 v = tS m b pa ow bo nv v bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u7 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 7 v = tS m b pa ow bo nv lc v dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u8 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 8 v = tS m b pa ow bo nv lc bad v i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u9 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 9 v = tS m b pa ow bo nv lc bad dbl v c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u10 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 10 v = tS m b pa ow bo nv lc bad dbl i2 v r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u11 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 11 v = tS m b pa ow bo nv lc bad dbl i2 c2 v s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u12 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 12 v = tS m b pa ow bo nv lc bad dbl i2 c2 r2 v b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u13 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 13 v = tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 v i1 c1 r1 s1 b1 u w o1 t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u14 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 14 v = tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 v c1 r1 s1 b1 u w o1 t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u15 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 15 v = tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 v r1 s1 b1 u w o1 t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u16 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 16 v = tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 v s1 b1 u w o1 t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u17 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 17 v = tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 v b1 u w o1 t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u18 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 18 v = tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 v u w o1 t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u19 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 19 v = tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 v w o1 t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u20 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 20 v = tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u v o1 t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u21 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 21 v = tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w v t o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u22 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 22 v = tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 v o2 pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u23 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 23 v = tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t v pw nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u24 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 24 v = tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 v nn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem tS_u25 : Function.update (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 25 v = tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw v := by
  funext j; fin_cases j <;> rfl
end tSLemmas


/-! ### The programs -/

/-- `o1 := OW[i1]; t := PA[i1]; o2 := OW[t]`. -/
def stGets : LS 26 := .seq (getL 21 3 4 14 24) (.seq (getL 22 2 1 14 24) (getL 23 3 4 22 24))

def stClr : LS 26 := .seq (.assign 21 (ec 0)) (.seq (.assign 22 (ec 0)) (.assign 23 (ec 0)))

/-- `b1 := [own i1 = own (π i1)]`. -/
def predL : LS 26 := .seq stGets (.seq (.assign 18 (eeq (ev 21) (ev 23))) stClr)

/-- `b1 := [own i1 = u ∧ own (π i1) = w]`. -/
def predM : LS 26 := .seq stGets (.seq (.assign 18 (emul (eeq (ev 21) (ev 19)) (eeq (ev 23) (ev 20)))) stClr)

/-- `c1 :=` the multiplicity of `(u, w)`. -/
def multL : LS 26 := scanL predM 14 15 16 17 18 0

def stClr1 : LS 26 := .seq (.assign 19 (ec 0)) (.seq (.assign 20 (ec 0)) (.seq (.assign 15 (ec 0))
  (.seq (.assign 17 (ec 0)) (.assign 14 (ec 0)))))

/-- `b2 := [2 < mult (q / n) (q mod n)]` at `q = i2`. -/
def predBad : LS 26 := .seq (.assign 19 (ediv (ev 9) (ev 5))) (.seq (.assign 20 (emod (ev 9) (ev 5))) (.seq multL
  (.seq (.assign 13 (elt (ec 2) (ev 15))) stClr1)))

/-- `b2 := [q / n < q mod n ∧ mult (q / n) (q mod n) = 2]` at `q = i2`. -/
def predDbl : LS 26 := .seq (.assign 19 (ediv (ev 9) (ev 5))) (.seq (.assign 20 (emod (ev 9) (ev 5))) (.seq multL
  (.seq (.assign 13 (emul (elt (ev 19) (ev 20)) (eeq (ev 15) (ec 2)))) stClr1)))

/-- **The stratum counts.** -/
def stratL : LS 26 :=
  .seq (.assign 25 (emul (ev 5) (ev 5))) (.seq (scanL predL 14 6 16 17 18 0) (.seq (.assign 17 (ec 0))
    (.seq (.assign 14 (ec 0)) (.seq (scanL predBad 9 7 11 12 13 25) (.seq (.assign 12 (ec 0))
    (.seq (.assign 9 (ec 0)) (.seq (scanL predDbl 9 8 11 12 13 25) (.seq (.assign 12 (ec 0))
    (.seq (.assign 9 (ec 0)) (.assign 25 (ec 0)))))))))))

/-! ### The predicates' values -/

/-- Entry `t` of the array `X` in base `B`. -/
def rd (X B t : ℕ) : ℕ := X / B ^ t % B

def prL (pa b ow bo : ℕ) (t : ℕ) : Bool := decide (rd ow bo t = rd ow bo (rd pa b t))
def prM (pa b ow bo u w : ℕ) (t : ℕ) : Bool := decide (rd ow bo t = u ∧ rd ow bo (rd pa b t) = w)
def mcnt (m pa b ow bo u w : ℕ) : ℕ := Nat.count (fun t => prM pa b ow bo u w t = true) m
def prBad (m pa b ow bo nv : ℕ) (q : ℕ) : Bool := decide (2 < mcnt m pa b ow bo (q / nv) (q % nv))
def prDbl (m pa b ow bo nv : ℕ) (q : ℕ) : Bool :=
  decide (q / nv < q % nv ∧ mcnt m pa b ow bo (q / nv) (q % nv) = 2)

/-! ### Value bounds -/

/-- The stratum computation's value bound. -/
def VT (m nv : ℕ) : ℕ := (m + nv + 2) ^ (m + nv + 2)

theorem le_VT {m nv x : ℕ} (h : x ≤ m + nv + 2) : x ≤ VT m nv :=
  h.trans (Nat.le_self_pow (by omega) _)

theorem pow_le_VT {m nv B t : ℕ} (hB : B ≤ m + nv + 2) (ht : t ≤ m + nv + 2) : B ^ t ≤ VT m nv :=
  (Nat.pow_le_pow_left hB t).trans (Nat.pow_le_pow_right (by omega) ht)

theorem sq_le_VT (m nv : ℕ) : nv * nv ≤ VT m nv := by
  unfold VT
  calc nv * nv ≤ (m + nv + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem rd_lt (X B t : ℕ) (hB : 0 < B) : rd X B t < B := Nat.mod_lt _ hB

/-- Register bounds of stratum states. -/
theorem msz_tS_le {V : ℕ} {m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn : ℕ}
    (h : ∀ v ∈ [m, b, pa, ow, bo, nv, lc, bad, dbl, i2, c2, r2, s2, b2, i1, c1, r1, s1, b1, u, w, o1, t, o2, pw, nn],
      v ≤ V) :
    msz (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) ≤ Nat.size V := by
  apply msz_le_size_of_le
  intro k'
  fin_cases k' <;> simp only [tS] <;> exact h _ (by simp)

/-- Closing register bounds of stratum states. -/
macro "ttac" : tactic => `(tactic| (apply msz_tS_le; intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> (subst hh; first | omega | assumption)))

/-! ### Runs of the point predicates -/

section PointPreds
variable {m pa ow nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 b1 u w nn : ℕ}

theorem run_stGets (hv : ∀ v ∈ [pa, ow, lc, bad, dbl, i2, c2, r2, s2, b2, c1, r1, s1, b1, u, w, nn], v ≤ VT m nv)
    (hp : p ≤ m) :
    LS.Run stGets (tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 b1 u w 0 0 0 0 nn)
      (tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 b1 u w (rd ow (nv + 1) p) (rd pa (m + 1) p)
        (rd ow (nv + 1) (rd pa (m + 1) p)) 0 nn) (36 * m + 60) (Nat.size (VT m nv)) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hv
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hv
  have hm : m + nv + 2 ≤ VT m nv := le_VT le_rfl
  have hW1 : 1 ≤ Nat.size (VT m nv) := Nat.size_pos.2 (by omega)
  have hr1 : rd ow (nv + 1) p < nv + 1 := rd_lt _ _ _ (by omega)
  have hr2 : rd pa (m + 1) p < m + 1 := rd_lt _ _ _ (by omega)
  have hr3 : rd ow (nv + 1) (rd pa (m + 1) p) < nv + 1 := rd_lt _ _ _ (by omega)
  have a1 := LS.Run.getL 21 3 4 14 24 (by decide) (by decide) (by decide) (by decide)
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 b1 u w 0 0 0 0 nn) (by simp) (by ttac) hW1
    (by simp only [tS_4, tS_14]; exact Nat.size_le_size (pow_le_VT (by omega) (by omega)))
  simp only [tS_3, tS_4, tS_14, tS_u21] at a1
  have a2 := LS.Run.getL 22 2 1 14 24 (by decide) (by decide) (by decide) (by decide)
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 b1 u w (rd ow (nv + 1) p) 0 0 0 nn)
    (by simp) (by ttac) hW1
    (by simp only [tS_1, tS_14]; exact Nat.size_le_size (pow_le_VT (by omega) (by omega)))
  simp only [tS_2, tS_1, tS_14, tS_u22] at a2
  have a3 := LS.Run.getL 23 3 4 22 24 (by decide) (by decide) (by decide) (by decide)
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 b1 u w (rd ow (nv + 1) p)
      (rd pa (m + 1) p) 0 0 nn) (by simp) (by ttac) hW1
    (by simp only [tS_4, tS_22]; exact Nat.size_le_size (pow_le_VT (by omega) (by omega)))
  simp only [tS_3, tS_4, tS_22, tS_u23] at a3
  refine (a1.seq (a2.seq a3)).mono ?_ le_rfl
  have : rd pa (m + 1) p ≤ m := by omega
  omega

theorem run_stClr (hv : ∀ v ∈ [pa, ow, lc, bad, dbl, i2, c2, r2, s2, b2, p, c1, r1, s1, b1, u, w, nn], v ≤ VT m nv)
    {o1 t o2 : ℕ} (ho : o1 ≤ nv ∧ t ≤ m ∧ o2 ≤ nv) :
    LS.Run stClr (tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 b1 u w o1 t o2 0 nn)
      (tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 b1 u w 0 0 0 0 nn) 9 (Nat.size (VT m nv)) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hv
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := hv
  obtain ⟨ho1, ho2, ho3⟩ := ho
  have hm : m + nv + 2 ≤ VT m nv := le_VT le_rfl
  have a1 := LS.Run.assign 21 (ec 0) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 b1 u w o1 t o2 0 nn) (by ttac)
  simp only [ec_eval, tS_u21] at a1
  have a2 := LS.Run.assign 22 (ec 0) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 b1 u w 0 t o2 0 nn) (by ttac)
  simp only [ec_eval, tS_u22] at a2
  have a3 := LS.Run.assign 23 (ec 0) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 b1 u w 0 0 o2 0 nn) (by ttac)
  simp only [ec_eval, tS_u23] at a3
  exact (a1.seq (a2.seq a3)).mono (by simp [ec, RM.LE.steps]) le_rfl

theorem run_predL (hv : ∀ v ∈ [pa, ow, lc, bad, dbl, i2, c2, r2, s2, b2, c1, r1, s1, u, w, nn], v ≤ VT m nv)
    (hp : p ≤ m) :
    LS.Run predL (tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 0 u w 0 0 0 0 nn)
      (tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 (prL pa (m + 1) ow (nv + 1) p).toNat u w
        0 0 0 0 nn) (36 * m + 100) (Nat.size (VT m nv)) := by
  have hv' := hv
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hv'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hv'
  have hm : m + nv + 2 ≤ VT m nv := le_VT le_rfl
  have hr1 : rd ow (nv + 1) p < nv + 1 := rd_lt _ _ _ (by omega)
  have hr2 : rd pa (m + 1) p < m + 1 := rd_lt _ _ _ (by omega)
  have hr3 : rd ow (nv + 1) (rd pa (m + 1) p) < nv + 1 := rd_lt _ _ _ (by omega)
  have a1 := run_stGets (m := m) (nv := nv) (pa := pa) (ow := ow) (lc := lc) (bad := bad) (dbl := dbl) (i2 := i2)
    (c2 := c2) (r2 := r2) (s2 := s2) (b2 := b2) (p := p) (c1 := c1) (r1 := r1) (s1 := s1) (b1 := 0) (u := u) (w := w)
    (nn := nn) (by
    intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (subst h; omega)) hp
  have a2 := LS.Run.assign 18 (eeq (ev 21) (ev 23)) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 0 u w (rd ow (nv + 1) p) (rd pa (m + 1) p)
      (rd ow (nv + 1) (rd pa (m + 1) p)) 0 nn) (by ttac)
  simp only [eeq_eval, ev_eval, tS_21, tS_23, tS_u18] at a2
  have a3 := run_stClr (m := m) (nv := nv) (pa := pa) (ow := ow) (lc := lc) (bad := bad) (dbl := dbl) (i2 := i2)
    (c2 := c2) (r2 := r2) (s2 := s2) (b2 := b2) (p := p) (c1 := c1) (r1 := r1) (s1 := s1)
    (b1 := (decide (rd ow (nv + 1) p = rd ow (nv + 1) (rd pa (m + 1) p))).toNat) (u := u) (w := w) (nn := nn)
    (o1 := rd ow (nv + 1) p) (t := rd pa (m + 1) p) (o2 := rd ow (nv + 1) (rd pa (m + 1) p))
    (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        have := Bool.toNat_le (decide (rd ow (nv + 1) p = rd ow (nv + 1) (rd pa (m + 1) p)))
        rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (subst h; omega))
    ⟨by omega, by omega, by omega⟩
  refine ((a1.seq (a2.seq a3)).congr_out (by simp [prL])).mono ?_ le_rfl
  simp [eeq, eeqz, epos, elt, eadd, esub, ev, ec, RM.LE.steps]

theorem exec_stGets (m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 b1 u w nn : ℕ) :
    stGets.exec (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 b1 u w 0 0 0 0 nn) =
      tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 b1 u w (rd ow bo p) (rd pa b p) (rd ow bo (rd pa b p)) 0
        nn := by
  simp only [stGets, LS.exec]
  rw [exec_getL 21 3 4 14 24 (by decide) (by decide) (by decide) (by decide) _ (by simp)]
  simp only [tS_3, tS_4, tS_14, tS_u21]
  rw [exec_getL 22 2 1 14 24 (by decide) (by decide) (by decide) (by decide) _ (by simp)]
  simp only [tS_2, tS_1, tS_14, tS_u22]
  rw [exec_getL 23 3 4 22 24 (by decide) (by decide) (by decide) (by decide) _ (by simp)]
  simp only [tS_3, tS_4, tS_22, tS_u23]
  rfl

theorem exec_predM (m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 u w nn : ℕ) :
    predM.exec (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 0 u w 0 0 0 0 nn) =
      tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 (prM pa b ow bo u w p).toNat u w 0 0 0 0 nn := by
  simp only [predM, LS.exec]
  rw [exec_stGets]
  simp only [emul_eval, eeq_eval, ev_eval, tS_21, tS_19, tS_23, tS_20, tS_u18, stClr, LS.exec, ec_eval, tS_u21,
    tS_u22, tS_u23]
  congr 1
  unfold prM rd
  by_cases h1 : ow / bo ^ p % bo = u <;> by_cases h2 : ow / bo ^ (pa / b ^ p % b) % bo = w <;> simp [h1, h2]

theorem run_predM (hv : ∀ v ∈ [pa, ow, lc, bad, dbl, i2, c2, r2, s2, b2, c1, r1, s1, u, w, nn], v ≤ VT m nv)
    (hp : p ≤ m) :
    LS.Run predM (tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 0 u w 0 0 0 0 nn)
      (tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 (prM pa (m + 1) ow (nv + 1) u w p).toNat u w
        0 0 0 0 nn) (36 * m + 120) (Nat.size (VT m nv)) := by
  have hv' := hv
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hv'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hv'
  have hm : m + nv + 2 ≤ VT m nv := le_VT le_rfl
  have hr1 : rd ow (nv + 1) p < nv + 1 := rd_lt _ _ _ (by omega)
  have hr2 : rd pa (m + 1) p < m + 1 := rd_lt _ _ _ (by omega)
  have hr3 : rd ow (nv + 1) (rd pa (m + 1) p) < nv + 1 := rd_lt _ _ _ (by omega)
  have a1 := run_stGets (m := m) (nv := nv) (pa := pa) (ow := ow) (lc := lc) (bad := bad) (dbl := dbl) (i2 := i2)
    (c2 := c2) (r2 := r2) (s2 := s2) (b2 := b2) (p := p) (c1 := c1) (r1 := r1) (s1 := s1) (b1 := 0) (u := u) (w := w)
    (nn := nn) (by
    intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (subst h; omega)) hp
  have a2 := LS.Run.assign 18 (emul (eeq (ev 21) (ev 19)) (eeq (ev 23) (ev 20))) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 p c1 r1 s1 0 u w (rd ow (nv + 1) p) (rd pa (m + 1) p)
      (rd ow (nv + 1) (rd pa (m + 1) p)) 0 nn) (by ttac)
  simp only [emul_eval, eeq_eval, ev_eval, tS_21, tS_19, tS_23, tS_20, tS_u18] at a2
  have hb : (decide (rd ow (nv + 1) p = u)).toNat * (decide (rd ow (nv + 1) (rd pa (m + 1) p) = w)).toNat ≤ 1 := by
    by_cases h1 : rd ow (nv + 1) p = u <;> by_cases h2 : rd ow (nv + 1) (rd pa (m + 1) p) = w <;> simp [h1, h2]
  have a3 := run_stClr (m := m) (nv := nv) (pa := pa) (ow := ow) (lc := lc) (bad := bad) (dbl := dbl) (i2 := i2)
    (c2 := c2) (r2 := r2) (s2 := s2) (b2 := b2) (p := p) (c1 := c1) (r1 := r1) (s1 := s1)
    (b1 := (decide (rd ow (nv + 1) p = u)).toNat * (decide (rd ow (nv + 1) (rd pa (m + 1) p) = w)).toNat)
    (u := u) (w := w) (nn := nn)
    (o1 := rd ow (nv + 1) p) (t := rd pa (m + 1) p) (o2 := rd ow (nv + 1) (rd pa (m + 1) p))
    (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (subst h; omega))
    ⟨by omega, by omega, by omega⟩
  refine ((a1.seq (a2.seq a3)).congr_out ?_).mono ?_ le_rfl
  · congr 1
    unfold prM
    by_cases h1 : rd ow (nv + 1) p = u <;> by_cases h2 : rd ow (nv + 1) (rd pa (m + 1) p) = w <;> simp [h1, h2]
  · simp [emul, eeq, eeqz, epos, elt, eadd, esub, ev, ec, RM.LE.steps]

theorem scSt_tS_in (m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn cv sv tv : ℕ) :
    scSt (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 14 15 17 cv sv tv =
      tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 tv cv r1 sv b1 u w o1 t o2 pw nn := by simp [scSt]

theorem scSt_tS_lc (m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn cv sv tv : ℕ) :
    scSt (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 14 6 17 cv sv tv =
      tS m b pa ow bo nv cv bad dbl i2 c2 r2 s2 b2 tv c1 r1 sv b1 u w o1 t o2 pw nn := by simp [scSt]

/-- **The multiplicity scan.** -/
theorem run_multL (hv : ∀ v ∈ [pa, ow, lc, bad, dbl, i2, c2, r2, s2, b2, i1, c1, s1, u, w, nn], v ≤ VT m nv) :
    LS.Run multL (tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 0 s1 0 u w 0 0 0 0 nn)
      (tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 m (mcnt m pa (m + 1) ow (nv + 1) u w) 0
        (scSel (prM pa (m + 1) ow (nv + 1) u w) 0 m) 0 u w 0 0 0 0 nn) (12 + m * (36 * m + 200)) (Nat.size (VT m nv)) := by
  have hv' := hv
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hv'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hv'
  have hm : m + nv + 2 ≤ VT m nv := le_VT le_rfl
  have hW1 : 1 ≤ Nat.size (VT m nv) := Nat.size_pos.2 (by omega)
  have h := LS.Run.scanL (P := predM) (i := 14) (c := 15) (r := 16) (s := 17) (b := 18) (N := 0)
    (prM pa (m + 1) ow (nv + 1) u w)
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 0 s1 0 u w 0 0 0 0 nn) (SP := 36 * m + 120)
    (W := Nat.size (VT m nv)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp)
    (fun cv sv t _ _ _ => by rw [scSt_tS_in, exec_predM, tS_u18])
    (fun cv sv t hc hs ht => by
      rw [scSt_tS_in, tS_u18]; simp only [tS_0] at ht
      exact run_predM (by
        intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (subst h; omega)) ht.le)
    (by ttac) hW1
  rw [scSt_tS_in] at h
  simp only [tS_0, tS_16] at h
  exact h.mono (by nlinarith) le_rfl

theorem run_stClr1 {m pa ow nv lc bad dbl i2 c2 r2 s2 b2 nn i1 c1 s1 u w : ℕ}
    (hv : ∀ v ∈ [pa, ow, lc, bad, dbl, i2, c2, r2, s2, b2, nn, i1, c1, s1, u, w], v ≤ VT m nv) :
    LS.Run stClr1 (tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 0 s1 0 u w 0 0 0 0 nn)
      (tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 0 0 0 0 0 0 0 0 0 0 0 nn) 15 (Nat.size (VT m nv)) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hv
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hv
  have hm : m + nv + 2 ≤ VT m nv := le_VT le_rfl
  have a1 := LS.Run.assign 19 (ec 0) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 0 s1 0 u w 0 0 0 0 nn) (by ttac)
  simp only [ec_eval, tS_u19] at a1
  have a2 := LS.Run.assign 20 (ec 0) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 0 s1 0 0 w 0 0 0 0 nn) (by ttac)
  simp only [ec_eval, tS_u20] at a2
  have a3 := LS.Run.assign 15 (ec 0) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 0 s1 0 0 0 0 0 0 0 nn) (by ttac)
  simp only [ec_eval, tS_u15] at a3
  have a4 := LS.Run.assign 17 (ec 0) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 i1 0 0 s1 0 0 0 0 0 0 0 nn) (by ttac)
  simp only [ec_eval, tS_u17] at a4
  have a5 := LS.Run.assign 14 (ec 0) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc bad dbl i2 c2 r2 s2 b2 i1 0 0 0 0 0 0 0 0 0 0 nn) (by ttac)
  simp only [ec_eval, tS_u14] at a5
  exact (a1.seq (a2.seq (a3.seq (a4.seq a5)))).mono (by simp [ec, RM.LE.steps]) le_rfl

theorem mcnt_le (m pa b ow bo u w : ℕ) : mcnt m pa b ow bo u w ≤ m := Nat.count_le _

/-- The bad-pair predicate at `q`, as a run. -/
theorem run_predBad {q c2 s2 : ℕ} (hv : ∀ v ∈ [pa, ow, lc, bad, dbl, q, c2, r2, s2, nn], v ≤ VT m nv) :
    LS.Run predBad (tS m (m + 1) pa ow (nv + 1) nv lc bad dbl q c2 r2 s2 0 0 0 0 0 0 0 0 0 0 0 0 nn)
      (tS m (m + 1) pa ow (nv + 1) nv lc bad dbl q c2 r2 s2 (prBad m pa (m + 1) ow (nv + 1) nv q).toNat 0 0 0 0 0 0 0
        0 0 0 0 nn) (50 + m * (36 * m + 200)) (Nat.size (VT m nv)) := by
  have hv' := hv
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hv'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hv'
  have hm : m + nv + 2 ≤ VT m nv := le_VT le_rfl
  have hu : q / nv ≤ VT m nv := (Nat.div_le_self _ _).trans h6
  have hw : q % nv ≤ VT m nv := (Nat.mod_le _ _).trans h6
  have a1 := LS.Run.assign 19 (ediv (ev 9) (ev 5)) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc bad dbl q c2 r2 s2 0 0 0 0 0 0 0 0 0 0 0 0 nn) (by ttac)
  simp only [ediv_eval, ev_eval, tS_9, tS_5, tS_u19] at a1
  have a2 := LS.Run.assign 20 (emod (ev 9) (ev 5)) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc bad dbl q c2 r2 s2 0 0 0 0 0 0 (q / nv) 0 0 0 0 0 nn) (by ttac)
  simp only [emod_eval, ev_eval, tS_9, tS_5, tS_u20] at a2
  have a3 := run_multL (m := m) (nv := nv) (pa := pa) (ow := ow) (lc := lc) (bad := bad) (dbl := dbl) (i2 := q)
    (c2 := c2) (r2 := r2) (s2 := s2) (b2 := 0) (i1 := 0) (c1 := 0) (s1 := 0) (u := q / nv) (w := q % nv) (nn := nn)
    (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (subst h; omega))
  have hc := mcnt_le m pa (m + 1) ow (nv + 1) (q / nv) (q % nv)
  have hs := scSel_le (prM pa (m + 1) ow (nv + 1) (q / nv) (q % nv)) 0 m
  have a4 := LS.Run.assign 13 (elt (ec 2) (ev 15)) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc bad dbl q c2 r2 s2 0 m (mcnt m pa (m + 1) ow (nv + 1) (q / nv) (q % nv)) 0
      (scSel (prM pa (m + 1) ow (nv + 1) (q / nv) (q % nv)) 0 m) 0 (q / nv) (q % nv) 0 0 0 0 nn) (by ttac)
  simp only [elt_eval, ec_eval, ev_eval, tS_15, tS_u13] at a4
  have hb := Bool.toNat_le (decide (2 < mcnt m pa (m + 1) ow (nv + 1) (q / nv) (q % nv)))
  have a5 := run_stClr1 (m := m) (nv := nv) (pa := pa) (ow := ow) (lc := lc) (bad := bad) (dbl := dbl) (i2 := q)
    (c2 := c2) (r2 := r2) (s2 := s2) (b2 := (decide (2 < mcnt m pa (m + 1) ow (nv + 1) (q / nv) (q % nv))).toNat)
    (nn := nn) (i1 := m) (c1 := mcnt m pa (m + 1) ow (nv + 1) (q / nv) (q % nv))
    (s1 := scSel (prM pa (m + 1) ow (nv + 1) (q / nv) (q % nv)) 0 m) (u := q / nv) (w := q % nv)
    (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (subst h; omega))
  refine ((a1.seq (a2.seq (a3.seq (a4.seq a5)))).congr_out (by simp [prBad])).mono ?_ le_rfl
  simp only [elt, ediv, emod, ev, ec, RM.LE.steps]
  omega

/-- The double-pair predicate at `q`, as a run. -/
theorem run_predDbl {q c2 s2 : ℕ} (hv : ∀ v ∈ [pa, ow, lc, bad, dbl, q, c2, r2, s2, nn], v ≤ VT m nv) :
    LS.Run predDbl (tS m (m + 1) pa ow (nv + 1) nv lc bad dbl q c2 r2 s2 0 0 0 0 0 0 0 0 0 0 0 0 nn)
      (tS m (m + 1) pa ow (nv + 1) nv lc bad dbl q c2 r2 s2 (prDbl m pa (m + 1) ow (nv + 1) nv q).toNat 0 0 0 0 0 0 0
        0 0 0 0 nn) (80 + m * (36 * m + 200)) (Nat.size (VT m nv)) := by
  have hv' := hv
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hv'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hv'
  have hm : m + nv + 2 ≤ VT m nv := le_VT le_rfl
  have hu : q / nv ≤ VT m nv := (Nat.div_le_self _ _).trans h6
  have hw : q % nv ≤ VT m nv := (Nat.mod_le _ _).trans h6
  have a1 := LS.Run.assign 19 (ediv (ev 9) (ev 5)) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc bad dbl q c2 r2 s2 0 0 0 0 0 0 0 0 0 0 0 0 nn) (by ttac)
  simp only [ediv_eval, ev_eval, tS_9, tS_5, tS_u19] at a1
  have a2 := LS.Run.assign 20 (emod (ev 9) (ev 5)) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc bad dbl q c2 r2 s2 0 0 0 0 0 0 (q / nv) 0 0 0 0 0 nn) (by ttac)
  simp only [emod_eval, ev_eval, tS_9, tS_5, tS_u20] at a2
  have a3 := run_multL (m := m) (nv := nv) (pa := pa) (ow := ow) (lc := lc) (bad := bad) (dbl := dbl) (i2 := q)
    (c2 := c2) (r2 := r2) (s2 := s2) (b2 := 0) (i1 := 0) (c1 := 0) (s1 := 0) (u := q / nv) (w := q % nv) (nn := nn)
    (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (subst h; omega))
  have hc := mcnt_le m pa (m + 1) ow (nv + 1) (q / nv) (q % nv)
  have hs := scSel_le (prM pa (m + 1) ow (nv + 1) (q / nv) (q % nv)) 0 m
  have a4 := LS.Run.assign 13 (emul (elt (ev 19) (ev 20)) (eeq (ev 15) (ec 2))) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc bad dbl q c2 r2 s2 0 m (mcnt m pa (m + 1) ow (nv + 1) (q / nv) (q % nv)) 0
      (scSel (prM pa (m + 1) ow (nv + 1) (q / nv) (q % nv)) 0 m) 0 (q / nv) (q % nv) 0 0 0 0 nn) (by ttac)
  simp only [emul_eval, elt_eval, eeq_eval, ec_eval, ev_eval, tS_15, tS_19, tS_20, tS_u13] at a4
  have hb : (decide (q / nv < q % nv)).toNat * (decide (mcnt m pa (m + 1) ow (nv + 1) (q / nv) (q % nv) = 2)).toNat
      = (prDbl m pa (m + 1) ow (nv + 1) nv q).toNat := by
    unfold prDbl
    by_cases h1 : q / nv < q % nv <;> by_cases h2 : mcnt m pa (m + 1) ow (nv + 1) (q / nv) (q % nv) = 2 <;>
      simp [h1, h2]
  have hb1 := Bool.toNat_le (prDbl m pa (m + 1) ow (nv + 1) nv q)
  have a5 := run_stClr1 (m := m) (nv := nv) (pa := pa) (ow := ow) (lc := lc) (bad := bad) (dbl := dbl) (i2 := q)
    (c2 := c2) (r2 := r2) (s2 := s2) (b2 := (prDbl m pa (m + 1) ow (nv + 1) nv q).toNat)
    (nn := nn) (i1 := m) (c1 := mcnt m pa (m + 1) ow (nv + 1) (q / nv) (q % nv))
    (s1 := scSel (prM pa (m + 1) ow (nv + 1) (q / nv) (q % nv)) 0 m) (u := q / nv) (w := q % nv)
    (by intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (subst h; omega))
  have a4' := a4.congr_out (σ'' := tS m (m + 1) pa ow (nv + 1) nv lc bad dbl q c2 r2 s2
    (prDbl m pa (m + 1) ow (nv + 1) nv q).toNat m (mcnt m pa (m + 1) ow (nv + 1) (q / nv) (q % nv)) 0
    (scSel (prM pa (m + 1) ow (nv + 1) (q / nv) (q % nv)) 0 m) 0 (q / nv) (q % nv) 0 0 0 0 nn) (by congr 1)
  refine (a1.seq (a2.seq (a3.seq (a4'.seq a5)))).mono ?_ le_rfl
  simp only [emul, elt, eeq, eeqz, epos, eadd, esub, ediv, emod, ev, ec, RM.LE.steps]
  omega

theorem scSt_tS_bad (m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn cv sv tv : ℕ) :
    scSt (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 9 7 12 cv sv tv =
      tS m b pa ow bo nv lc cv dbl tv c2 r2 sv b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn := by simp [scSt]

theorem scSt_tS_dbl (m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn cv sv tv : ℕ) :
    scSt (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn) 9 8 12 cv sv tv =
      tS m b pa ow bo nv lc bad cv tv c2 r2 sv b2 i1 c1 r1 s1 b1 u w o1 t o2 pw nn := by simp [scSt]

/-- The three counts. -/
def LCo (m pa ow nv : ℕ) : ℕ := Nat.count (fun t => prL pa (m + 1) ow (nv + 1) t = true) m
def BADo (m pa ow nv : ℕ) : ℕ := Nat.count (fun q => prBad m pa (m + 1) ow (nv + 1) nv q = true) (nv * nv)
def DBLo (m pa ow nv : ℕ) : ℕ := Nat.count (fun q => prDbl m pa (m + 1) ow (nv + 1) nv q = true) (nv * nv)

theorem step_poly (m nv : ℕ) :
    4 + (12 + m * (36 * m + 100 + 80)) + 6 + (12 + nv * nv * (50 + m * (36 * m + 200) + 80)) + 6 +
      (12 + nv * nv * (80 + m * (36 * m + 200) + 80)) + 40 ≤ 1000 * (m + nv + 1) ^ 4 := by
  have h1 : m * (36 * m + 180) ≤ 216 * (m + nv + 1) ^ 2 := by
    have : m ≤ m + nv + 1 := by omega
    calc m * (36 * m + 180) ≤ (m + nv + 1) * (216 * (m + nv + 1)) := Nat.mul_le_mul this (by omega)
      _ = 216 * (m + nv + 1) ^ 2 := by ring
  have h2 : nv * nv ≤ (m + nv + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have h3 : 160 + m * (36 * m + 200) ≤ 400 * (m + nv + 1) ^ 2 := by
    have : m ≤ m + nv + 1 := by omega
    have h' : m * (36 * m + 200) ≤ (m + nv + 1) * (236 * (m + nv + 1)) := Nat.mul_le_mul this (by omega)
    have h'' : (m + nv + 1) * (236 * (m + nv + 1)) = 236 * (m + nv + 1) ^ 2 := by ring
    have h4 : 1 ≤ (m + nv + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have h4 : 1 ≤ (m + nv + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h5 : nv * nv * (160 + m * (36 * m + 200)) ≤ (m + nv + 1) ^ 2 * (400 * (m + nv + 1) ^ 2) :=
    Nat.mul_le_mul h2 h3
  have h6 : (m + nv + 1) ^ 4 = (m + nv + 1) ^ 2 * (m + nv + 1) ^ 2 := by ring
  nlinarith

theorem exec_multL (m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 s1 u w nn : ℕ) :
    multL.exec (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 0 s1 0 u w 0 0 0 0 nn) =
      tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 m (mcnt m pa b ow bo u w) 0 (scSel (prM pa b ow bo u w) 0 m) 0 u w
        0 0 0 0 nn := by
  have h := exec_scanL (P := predM) (i := 14) (c := 15) (r := 16) (s := 17) (b := 18) (N := 0) (prM pa b ow bo u w)
    (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 0 s1 0 u w 0 0 0 0 nn) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp) (fun cv sv t _ _ _ => by rw [scSt_tS_in, exec_predM, tS_u18])
  rw [scSt_tS_in] at h
  simp only [tS_0, tS_16] at h
  exact h

theorem exec_stClr1 (m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 s1 u w nn : ℕ) :
    stClr1.exec (tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 i1 c1 0 s1 0 u w 0 0 0 0 nn) =
      tS m b pa ow bo nv lc bad dbl i2 c2 r2 s2 b2 0 0 0 0 0 0 0 0 0 0 0 nn := by
  simp [stClr1, LS.exec]

theorem exec_predBad (m b pa ow bo nv lc bad dbl q c2 r2 s2 nn : ℕ) :
    predBad.exec (tS m b pa ow bo nv lc bad dbl q c2 r2 s2 0 0 0 0 0 0 0 0 0 0 0 0 nn) =
      tS m b pa ow bo nv lc bad dbl q c2 r2 s2 (prBad m pa b ow bo nv q).toNat 0 0 0 0 0 0 0 0 0 0 0 nn := by
  simp only [predBad, LS.exec, ediv_eval, emod_eval, ev_eval, tS_9, tS_5, tS_u19, tS_u20]
  rw [exec_multL]
  simp only [elt_eval, ec_eval, ev_eval, tS_15, tS_u13]
  rw [exec_stClr1]
  rfl

theorem exec_predDbl (m b pa ow bo nv lc bad dbl q c2 r2 s2 nn : ℕ) :
    predDbl.exec (tS m b pa ow bo nv lc bad dbl q c2 r2 s2 0 0 0 0 0 0 0 0 0 0 0 0 nn) =
      tS m b pa ow bo nv lc bad dbl q c2 r2 s2 (prDbl m pa b ow bo nv q).toNat 0 0 0 0 0 0 0 0 0 0 0 nn := by
  simp only [predDbl, LS.exec, ediv_eval, emod_eval, ev_eval, tS_9, tS_5, tS_u19, tS_u20]
  rw [exec_multL]
  simp only [emul_eval, elt_eval, eeq_eval, ec_eval, ev_eval, tS_15, tS_19, tS_20, tS_u13]
  rw [exec_stClr1]
  congr 1
  unfold prDbl
  by_cases h1 : q / nv < q % nv <;> by_cases h2 : mcnt m pa b ow bo (q / nv) (q % nv) = 2 <;> simp [h1, h2]

theorem run_scanLC (hpa : pa ≤ VT m nv) (how : ow ≤ VT m nv) :
    LS.Run (scanL predL 14 6 16 17 18 0) (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (nv * nv))
      (tS m (m + 1) pa ow (nv + 1) nv (LCo m pa ow nv) 0 0 0 0 0 0 0 m 0 0 (scSel (prL pa (m + 1) ow (nv + 1)) 0 m)
        0 0 0 0 0 0 0 (nv * nv)) (12 + m * (36 * m + 180)) (Nat.size (VT m nv)) := by
  have hm : m + nv + 2 ≤ VT m nv := le_VT le_rfl
  have hW1 : 1 ≤ Nat.size (VT m nv) := Nat.size_pos.2 (by omega)
  have hnn := sq_le_VT m nv
  have a2 := LS.Run.scanL (P := predL) (i := 14) (c := 6) (r := 16) (s := 17) (b := 18) (N := 0)
    (prL pa (m + 1) ow (nv + 1))
    (σ := tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (nv * nv)) (SP := 36 * m + 100)
    (W := Nat.size (VT m nv)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp)
    (fun cv sv t _ _ _ => by
      rw [scSt_tS_lc, tS_u18]
      simp only [predL, LS.exec, exec_stGets, eeq_eval, ev_eval, tS_21, tS_23, tS_u18, stClr, ec_eval, tS_u21, tS_u22,
        tS_u23]
      congr 1)
    (fun cv sv t hc hs ht => by
      rw [scSt_tS_lc, tS_u18]; simp only [tS_0] at ht
      exact run_predL (by
        intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (subst h; omega)) ht.le)
    (by ttac) hW1
  rw [scSt_tS_lc] at a2
  simp only [tS_0, tS_16] at a2
  exact a2

theorem run_scanBad (hpa : pa ≤ VT m nv) (how : ow ≤ VT m nv) (hlc : lc ≤ m) :
    LS.Run (scanL predBad 9 7 11 12 13 25)
      (tS m (m + 1) pa ow (nv + 1) nv lc 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (nv * nv))
      (tS m (m + 1) pa ow (nv + 1) nv lc (BADo m pa ow nv) 0 (nv * nv) 0 0
        (scSel (prBad m pa (m + 1) ow (nv + 1) nv) 0 (nv * nv)) 0 0 0 0 0 0 0 0 0 0 0 0 (nv * nv))
      (12 + nv * nv * (50 + m * (36 * m + 200) + 80)) (Nat.size (VT m nv)) := by
  have hm : m + nv + 2 ≤ VT m nv := le_VT le_rfl
  have hW1 : 1 ≤ Nat.size (VT m nv) := Nat.size_pos.2 (by omega)
  have hnn := sq_le_VT m nv
  have a := LS.Run.scanL (P := predBad) (i := 9) (c := 7) (r := 11) (s := 12) (b := 13) (N := 25)
    (prBad m pa (m + 1) ow (nv + 1) nv)
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (nv * nv))
    (SP := 50 + m * (36 * m + 200)) (W := Nat.size (VT m nv)) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp)
    (fun cv sv t _ _ _ => by rw [scSt_tS_bad, tS_u13, exec_predBad])
    (fun cv sv t hc hs ht => by
      rw [scSt_tS_bad, tS_u13]; simp only [tS_25] at ht
      exact run_predBad (by
        intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with h | h | h | h | h | h | h | h | h | h <;> (subst h; omega)))
    (by ttac) hW1
  rw [scSt_tS_bad] at a
  simp only [tS_25, tS_11] at a
  exact a

theorem run_scanDbl (hpa : pa ≤ VT m nv) (how : ow ≤ VT m nv) (hlc : lc ≤ m) (hbad : bad ≤ nv * nv) :
    LS.Run (scanL predDbl 9 8 11 12 13 25)
      (tS m (m + 1) pa ow (nv + 1) nv lc bad 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (nv * nv))
      (tS m (m + 1) pa ow (nv + 1) nv lc bad (DBLo m pa ow nv) (nv * nv) 0 0
        (scSel (prDbl m pa (m + 1) ow (nv + 1) nv) 0 (nv * nv)) 0 0 0 0 0 0 0 0 0 0 0 0 (nv * nv))
      (12 + nv * nv * (80 + m * (36 * m + 200) + 80)) (Nat.size (VT m nv)) := by
  have hm : m + nv + 2 ≤ VT m nv := le_VT le_rfl
  have hW1 : 1 ≤ Nat.size (VT m nv) := Nat.size_pos.2 (by omega)
  have hnn := sq_le_VT m nv
  have a := LS.Run.scanL (P := predDbl) (i := 9) (c := 8) (r := 11) (s := 12) (b := 13) (N := 25)
    (prDbl m pa (m + 1) ow (nv + 1) nv)
    (σ := tS m (m + 1) pa ow (nv + 1) nv lc bad 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (nv * nv))
    (SP := 80 + m * (36 * m + 200)) (W := Nat.size (VT m nv)) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp)
    (fun cv sv t _ _ _ => by rw [scSt_tS_dbl, tS_u13, exec_predDbl])
    (fun cv sv t hc hs ht => by
      rw [scSt_tS_dbl, tS_u13]; simp only [tS_25] at ht
      exact run_predDbl (by
        intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
        rcases hv with h | h | h | h | h | h | h | h | h | h <;> (subst h; omega)))
    (by ttac) hW1
  rw [scSt_tS_dbl] at a
  simp only [tS_25, tS_11] at a
  exact a

set_option maxHeartbeats 1000000 in
/-- **The stratum counts, as a run.** -/
theorem run_stratL (hpa : pa ≤ VT m nv) (how : ow ≤ VT m nv) :
    LS.Run stratL (tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
      (tS m (m + 1) pa ow (nv + 1) nv (LCo m pa ow nv) (BADo m pa ow nv) (DBLo m pa ow nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0
        0 0 0) (1000 * (m + nv + 1) ^ 4) (Nat.size (VT m nv)) := by
  have hm : m + nv + 2 ≤ VT m nv := le_VT le_rfl
  have hnn := sq_le_VT m nv
  have hLC : LCo m pa ow nv ≤ m := Nat.count_le _
  have hBAD : BADo m pa ow nv ≤ nv * nv := Nat.count_le _
  have hDBL : DBLo m pa ow nv ≤ nv * nv := Nat.count_le _
  have hs1 := scSel_le (prL pa (m + 1) ow (nv + 1)) 0 m
  have hs2 := scSel_le (prBad m pa (m + 1) ow (nv + 1) nv) 0 (nv * nv)
  have hs3 := scSel_le (prDbl m pa (m + 1) ow (nv + 1) nv) 0 (nv * nv)
  have a1 := LS.Run.assign 25 (emul (ev 5) (ev 5)) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (by ttac)
  simp only [emul_eval, ev_eval, tS_5, tS_u25] at a1
  have a2 := run_scanLC (m := m) (nv := nv) hpa how
  have a3 := LS.Run.assign 17 (ec 0) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv (LCo m pa ow nv) 0 0 0 0 0 0 0 m 0 0 (scSel (prL pa (m + 1) ow (nv + 1)) 0 m)
      0 0 0 0 0 0 0 (nv * nv)) (by ttac)
  simp only [ec_eval, tS_u17] at a3
  have a4 := LS.Run.assign 14 (ec 0) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv (LCo m pa ow nv) 0 0 0 0 0 0 0 m 0 0 0 0 0 0 0 0 0 0 (nv * nv)) (by ttac)
  simp only [ec_eval, tS_u14] at a4
  have a5 := run_scanBad (m := m) (nv := nv) (lc := LCo m pa ow nv) hpa how hLC
  have a6 := LS.Run.assign 12 (ec 0) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv (LCo m pa ow nv) (BADo m pa ow nv) 0 (nv * nv) 0 0
      (scSel (prBad m pa (m + 1) ow (nv + 1) nv) 0 (nv * nv)) 0 0 0 0 0 0 0 0 0 0 0 0 (nv * nv)) (by ttac)
  simp only [ec_eval, tS_u12] at a6
  have a7 := LS.Run.assign 9 (ec 0) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv (LCo m pa ow nv) (BADo m pa ow nv) 0 (nv * nv) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
      (nv * nv)) (by ttac)
  simp only [ec_eval, tS_u9] at a7
  have a8 := run_scanDbl (m := m) (nv := nv) (lc := LCo m pa ow nv) (bad := BADo m pa ow nv) hpa how hLC hBAD
  have a9 := LS.Run.assign 12 (ec 0) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv (LCo m pa ow nv) (BADo m pa ow nv) (DBLo m pa ow nv) (nv * nv) 0 0
      (scSel (prDbl m pa (m + 1) ow (nv + 1) nv) 0 (nv * nv)) 0 0 0 0 0 0 0 0 0 0 0 0 (nv * nv)) (by ttac)
  simp only [ec_eval, tS_u12] at a9
  have a10 := LS.Run.assign 9 (ec 0) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv (LCo m pa ow nv) (BADo m pa ow nv) (DBLo m pa ow nv) (nv * nv) 0 0 0 0 0 0 0
      0 0 0 0 0 0 0 0 (nv * nv)) (by ttac)
  simp only [ec_eval, tS_u9] at a10
  have a11 := LS.Run.assign 25 (ec 0) (W := Nat.size (VT m nv))
    (σ := tS m (m + 1) pa ow (nv + 1) nv (LCo m pa ow nv) (BADo m pa ow nv) (DBLo m pa ow nv) 0 0 0 0 0 0 0 0 0 0 0
      0 0 0 0 0 (nv * nv)) (by ttac)
  simp only [ec_eval, tS_u25] at a11
  refine (a1.seq (a2.seq (a3.seq (a4.seq (a5.seq (a6.seq (a7.seq (a8.seq (a9.seq (a10.seq a11)))))))))).mono ?_ le_rfl
  have := step_poly m nv
  have e1 : m * (36 * m + 100 + 80) = m * (36 * m + 180) := by ring
  simp only [emul, ev, ec, RM.LE.steps]
  omega

end PointPreds

/-! ### The counts are FB's -/

section Counts

variable {n : ℕ} (D : DegSeq n) (π : D.Pairing)

theorem pext_lt_M {t : ℕ} (ht : t < D.M) : D.pext π t < D.M := by
  rw [show D.pext π t = (π ⟨t, ht⟩ : ℕ) from D.pext_lt π ⟨t, ht⟩]; exact (π ⟨t, ht⟩).2

theorem ownN_lt {p : ℕ} (hp : p < D.M) : D.ownN p < n + 1 := by
  have hp' : p < (ownL D.inRN D.yN n).length := D.M_eq_length ▸ hp
  simp only [DegSeq.ownN, List.getD_eq_getElem _ _ hp']
  suffices h : ∀ x ∈ ownL D.inRN D.yN n, x < n from by have := h _ (List.getElem_mem hp'); omega
  intro x hm
  simp only [ownL, List.mem_flatMap, List.mem_range] at hm
  obtain ⟨j, hj, hx⟩ := hm
  split_ifs at hx
  · rw [List.eq_of_mem_replicate hx]; exact hj
  · simp at hx

theorem rd_pa {t : ℕ} (ht : t < D.M) : rd (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) t = D.pext π t :=
  arr_get (fun _ hx => by have := pext_lt_M D π hx; omega) ht

theorem rd_ow {p : ℕ} (hp : p < D.M) : rd (arr (n + 1) D.ownN D.M) (n + 1) p = D.ownN p :=
  arr_get (fun x hx => ownN_lt D hx) hp

theorem mcnt_eq (u w : ℕ) :
    mcnt D.M (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (arr (n + 1) D.ownN D.M) (n + 1) u w = D.multN π u w := by
  classical
  rw [mcnt, DegSeq.multN]
  refine Nat.count_congr_below fun t ht => ?_
  simp only [prM, decide_eq_true_eq, rd_pa D π ht, rd_ow D ht, rd_ow D (pext_lt_M D π ht)]

theorem LCo_eq : LCo D.M (arr (D.M + 1) (D.pext π) D.M) (arr (n + 1) D.ownN D.M) n = D.loopC π := by
  classical
  rw [LCo, DegSeq.loopC]
  refine Nat.count_congr_below fun t ht => ?_
  simp only [prL, decide_eq_true_eq, rd_pa D π ht, rd_ow D ht, rd_ow D (pext_lt_M D π ht)]

theorem BADo_eq : BADo D.M (arr (D.M + 1) (D.pext π) D.M) (arr (n + 1) D.ownN D.M) n = D.badC π := by
  classical
  rw [BADo, DegSeq.badC]
  refine Nat.count_congr_below fun q _ => ?_
  simp only [prBad, decide_eq_true_eq, mcnt_eq]

theorem DBLo_eq : DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (arr (n + 1) D.ownN D.M) n = D.dblC π := by
  classical
  rw [DBLo, DegSeq.dblC]
  refine Nat.count_congr_below fun q _ => ?_
  simp only [prDbl, decide_eq_true_eq, mcnt_eq]

end Counts

end

end FullParams

end RegularSampling
