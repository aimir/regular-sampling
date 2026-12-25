/-
  M5, random LOOP components: one phase of Huber's factory (`Rand.phaseBody`).

  On the layout of `RSHuberLayout`, a phase runs the walk (`walkRS`, renamed); if the walk returns `none` it exits
  with `true`; otherwise it copies the exit position into the coin's region and flips `R ~ Bernoulli(q^{i'})`
  (`powRS`, renamed) with `q = 1/(1 + ε/2) = 2ε_d/(2ε_d + εₙ)`; on tails it exits with `false`, on heads it updates
  `C ← C(1 + ε/2)`, `ε ← ε/2`, `k ← 2k`, each reduced by Euclid's algorithm (`gcdRS`, renamed), and continues.
-/
import RegularSampling.Machine.RM.RSHuberLayout

namespace RegularSampling
namespace RM
open scoped ENNReal
open RegularSampling.Rand
noncomputable section
namespace Comp

/-! ### Field records -/

/-- The walk's 22 variables with independent geometric parameters `a0, a1`. -/
def hw (a0 a1 Cn Cd kn kd g i hB hG fl res tmp : ℕ) : Fin 22 → ℕ :=
  ![a0, a1, 0, 0, 0, 0, 0, 0, 0, g, 0, i, Cn, Cd, kn, kd, hB, hG, fl, res, tmp, 0]

/-- Four fields. -/
def p4 (a b c d : ℕ) : Fin 4 → ℕ := ![a, b, c, d]

/-- The coin's region: parameters `N, D`, counter `r`, result `b`. -/
def q11 (N D r b : ℕ) : Fin 11 → ℕ := ![N, D, 0, 0, 0, 0, 0, 0, 0, r, b]

/-- Euclid's region. -/
def g3 (x y : ℕ) : Fin 3 → ℕ := ![x, y, 0]

section Records
variable (a0 a1 Cn Cd kn kd g i hB hG fl res tmp a b c d N D r x y v : ℕ)

theorem hs_eq_hw : hs Cn Cd kn kd g i hB hG fl res tmp = hw (Cn - Cd) Cn Cn Cd kn kd g i hB hG fl res tmp := rfl
theorem powIn_eq : powIn N D r = q11 N D r 0 := rfl
theorem powOut_eq (B : Bool) : powOut N D B = q11 N D 0 B.toNat := rfl
theorem gcdSt_eq : gcdSt (x, y) = g3 x y := rfl

@[simp] theorem hw_0 : hw a0 a1 Cn Cd kn kd g i hB hG fl res tmp 0 = a0 := rfl
@[simp] theorem hw_1 : hw a0 a1 Cn Cd kn kd g i hB hG fl res tmp 1 = a1 := rfl
@[simp] theorem hw_11 : hw a0 a1 Cn Cd kn kd g i hB hG fl res tmp 11 = i := rfl
@[simp] theorem hw_12 : hw a0 a1 Cn Cd kn kd g i hB hG fl res tmp 12 = Cn := rfl
@[simp] theorem hw_13 : hw a0 a1 Cn Cd kn kd g i hB hG fl res tmp 13 = Cd := rfl
@[simp] theorem hw_14 : hw a0 a1 Cn Cd kn kd g i hB hG fl res tmp 14 = kn := rfl
@[simp] theorem hw_15 : hw a0 a1 Cn Cd kn kd g i hB hG fl res tmp 15 = kd := rfl
@[simp] theorem hw_18 : hw a0 a1 Cn Cd kn kd g i hB hG fl res tmp 18 = fl := rfl
@[simp] theorem hw_19 : hw a0 a1 Cn Cd kn kd g i hB hG fl res tmp 19 = res := rfl

@[simp] theorem hw_u0 : Function.update (hw a0 a1 Cn Cd kn kd g i hB hG fl res tmp) 0 v =
    hw v a1 Cn Cd kn kd g i hB hG fl res tmp := by funext j; fin_cases j <;> rfl
@[simp] theorem hw_u1 : Function.update (hw a0 a1 Cn Cd kn kd g i hB hG fl res tmp) 1 v =
    hw a0 v Cn Cd kn kd g i hB hG fl res tmp := by funext j; fin_cases j <;> rfl
@[simp] theorem hw_u11 : Function.update (hw a0 a1 Cn Cd kn kd g i hB hG fl res tmp) 11 v =
    hw a0 a1 Cn Cd kn kd g v hB hG fl res tmp := by funext j; fin_cases j <;> rfl
@[simp] theorem hw_u12 : Function.update (hw a0 a1 Cn Cd kn kd g i hB hG fl res tmp) 12 v =
    hw a0 a1 v Cd kn kd g i hB hG fl res tmp := by funext j; fin_cases j <;> rfl
@[simp] theorem hw_u13 : Function.update (hw a0 a1 Cn Cd kn kd g i hB hG fl res tmp) 13 v =
    hw a0 a1 Cn v kn kd g i hB hG fl res tmp := by funext j; fin_cases j <;> rfl
@[simp] theorem hw_u14 : Function.update (hw a0 a1 Cn Cd kn kd g i hB hG fl res tmp) 14 v =
    hw a0 a1 Cn Cd v kd g i hB hG fl res tmp := by funext j; fin_cases j <;> rfl
@[simp] theorem hw_u15 : Function.update (hw a0 a1 Cn Cd kn kd g i hB hG fl res tmp) 15 v =
    hw a0 a1 Cn Cd kn v g i hB hG fl res tmp := by funext j; fin_cases j <;> rfl
@[simp] theorem hw_u18 : Function.update (hw a0 a1 Cn Cd kn kd g i hB hG fl res tmp) 18 v =
    hw a0 a1 Cn Cd kn kd g i hB hG v res tmp := by funext j; fin_cases j <;> rfl
@[simp] theorem hw_u19 : Function.update (hw a0 a1 Cn Cd kn kd g i hB hG fl res tmp) 19 v =
    hw a0 a1 Cn Cd kn kd g i hB hG fl v tmp := by funext j; fin_cases j <;> rfl

@[simp] theorem p4_0 : p4 a b c d 0 = a := rfl
@[simp] theorem p4_1 : p4 a b c d 1 = b := rfl
@[simp] theorem p4_2 : p4 a b c d 2 = c := rfl
@[simp] theorem p4_3 : p4 a b c d 3 = d := rfl
@[simp] theorem p4_u0 : Function.update (p4 a b c d) 0 v = p4 v b c d := by funext j; fin_cases j <;> rfl
@[simp] theorem p4_u1 : Function.update (p4 a b c d) 1 v = p4 a v c d := by funext j; fin_cases j <;> rfl
@[simp] theorem p4_u2 : Function.update (p4 a b c d) 2 v = p4 a b v d := by funext j; fin_cases j <;> rfl
@[simp] theorem p4_u3 : Function.update (p4 a b c d) 3 v = p4 a b c v := by funext j; fin_cases j <;> rfl

@[simp] theorem q11_0 : q11 N D r b 0 = N := rfl
@[simp] theorem q11_1 : q11 N D r b 1 = D := rfl
@[simp] theorem q11_9 : q11 N D r b 9 = r := rfl
@[simp] theorem q11_10 : q11 N D r b 10 = b := rfl
@[simp] theorem q11_u0 : Function.update (q11 N D r b) 0 v = q11 v D r b := by funext j; fin_cases j <;> rfl
@[simp] theorem q11_u1 : Function.update (q11 N D r b) 1 v = q11 N v r b := by funext j; fin_cases j <;> rfl
@[simp] theorem q11_u9 : Function.update (q11 N D r b) 9 v = q11 N D v b := by funext j; fin_cases j <;> rfl
@[simp] theorem q11_u10 : Function.update (q11 N D r b) 10 v = q11 N D r v := by funext j; fin_cases j <;> rfl

@[simp] theorem g3_0 : g3 x y 0 = x := rfl
@[simp] theorem g3_1 : g3 x y 1 = y := rfl
@[simp] theorem g3_u0 : Function.update (g3 x y) 0 v = g3 v y := by funext j; fin_cases j <;> rfl
@[simp] theorem g3_u1 : Function.update (g3 x y) 1 v = g3 x v := by funext j; fin_cases j <;> rfl

end Records

/-! ### The phase's deterministic programs -/

/-- A list of programs in sequence. -/
def lseq {n : ℕ} : List (LS n) → LS n
  | [] => .skip
  | [s] => s
  | s :: t => .seq s (lseq t)

/-- `x := c`. -/
def setC (i : Fin (22 + PR)) (c : ℕ) : LS (22 + PR) := .assign i (.const c)

/-- Exit with `true`: the walk reached `0`. -/
def phNone : LS (22 + PR) :=
  lseq [setC (vP 3) 1, setC (vP 2) 0, setC (vP 0) 0, setC (vP 1) 0, setC (vW 0) 0, setC (vW 1) 0, setC (vW 12) 0,
    setC (vW 13) 0, setC (vW 14) 0, setC (vW 15) 0]

/-- Exit with `false`: the coin `R` came up tails. -/
def phRej : LS (22 + PR) :=
  lseq [setC (vP 3) 0, setC (vP 2) 0, setC (vP 0) 0, setC (vP 1) 0, setC (vW 0) 0, setC (vW 1) 0, setC (vW 11) 0,
    setC (vW 12) 0, setC (vW 13) 0, setC (vW 14) 0, setC (vW 15) 0, setC (vQ 0) 0, setC (vQ 1) 0]

/-- `2 ε_d` and `2 ε_d + εₙ`. -/
def eTwoD : LE (22 + PR) := .bin .mul (.const 2) (.var (vP 1))
def eTwoDN : LE (22 + PR) := .bin .add eTwoD (.var (vP 0))

/-- The coin's input: `N = 2 ε_d`, `D = 2 ε_d + εₙ`, `r = i'`; clear the walk's result. -/
def phSetPow : LS (22 + PR) :=
  lseq [.assign (vQ 0) eTwoD, .assign (vQ 1) eTwoDN, .assign (vQ 9) (.var (vW 11)), setC (vW 19) 0]

/-- Heads: Euclid's input `(Cₙ (2ε_d + εₙ), 2 C_d ε_d)`; clear the coin. -/
def phAcc1 : LS (22 + PR) :=
  lseq [.assign (vG 0) (.bin .mul (.var (vW 12)) eTwoDN),
    .assign (vG 1) (.bin .mul (.bin .mul (.const 2) (.var (vW 13))) (.var (vP 1))),
    setC (vQ 0) 0, setC (vQ 1) 0, setC (vQ 10) 0]

/-- The reduced `C'` into the temporaries; Euclid's input `(εₙ, 2 ε_d)`. -/
def phAcc2 : LS (22 + PR) :=
  lseq [.assign (vT 0) (.bin .div (.bin .mul (.var (vW 12)) eTwoDN) (.var (vG 0))),
    .assign (vT 1) (.bin .div (.bin .mul (.bin .mul (.const 2) (.var (vW 13))) (.var (vP 1))) (.var (vG 0))),
    .assign (vG 0) (.var (vP 0)), .assign (vG 1) eTwoD]

/-- The reduced `ε'` into the temporaries; Euclid's input `(2 kₙ, k_d)`. -/
def phAcc3 : LS (22 + PR) :=
  lseq [.assign (vT 2) (.bin .div (.var (vP 0)) (.var (vG 0))), .assign (vT 3) (.bin .div eTwoD (.var (vG 0))),
    .assign (vG 0) (.bin .mul (.const 2) (.var (vW 14))), .assign (vG 1) (.var (vW 15))]

/-- Write the next phase's constants; set the walk's flag; clear the scratch. -/
def phAcc4 : LS (22 + PR) :=
  lseq [.assign (vW 14) (.bin .div (.bin .mul (.const 2) (.var (vW 14))) (.var (vG 0))),
    .assign (vW 15) (.bin .div (.var (vW 15)) (.var (vG 0))),
    .assign (vW 12) (.var (vT 0)), .assign (vW 1) (.var (vT 0)), .assign (vW 0) (.bin .sub (.var (vT 0)) (.var (vT 1))),
    .assign (vW 13) (.var (vT 1)), .assign (vP 0) (.var (vT 2)), .assign (vP 1) (.var (vT 3)), setC (vW 18) 1,
    setC (vG 0) 0, setC (vT 0) 0, setC (vT 1) 0, setC (vT 2) 0, setC (vT 3) 0]

/-! ### Their effect -/

section Exec
variable (Cn Cd kn kd en ed i N D g c1 c2 c3 c4 : ℕ)

theorem exec_phNone :
    phNone.exec (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 0 0 0 0 0 0) (p4 en ed 1 0) (q11 0 0 0 0) (g3 0 0) (p4 0 0 0 0)) =
      reg (hw 0 0 0 0 0 0 0 0 0 0 0 0 0) (p4 0 0 0 1) (q11 0 0 0 0) (g3 0 0) (p4 0 0 0 0) := by
  simp only [phNone, lseq, setC, LS.exec, LE.eval, reg_uW, reg_uP, hw_u0, hw_u1, hw_u12, hw_u13, hw_u14, hw_u15,
    p4_u0, p4_u1, p4_u2, p4_u3]

theorem exec_phRej :
    phRej.exec (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 i 0 0 0 0 0) (p4 en ed 1 0) (q11 N D 0 0) (g3 0 0) (p4 0 0 0 0)) =
      reg (hw 0 0 0 0 0 0 0 0 0 0 0 0 0) (p4 0 0 0 0) (q11 0 0 0 0) (g3 0 0) (p4 0 0 0 0) := by
  simp only [phRej, lseq, setC, LS.exec, LE.eval, reg_uW, reg_uP, reg_uQ, hw_u0, hw_u1, hw_u11, hw_u12, hw_u13,
    hw_u14, hw_u15, p4_u0, p4_u1, p4_u2, p4_u3, q11_u0, q11_u1]

theorem exec_phSetPow :
    phSetPow.exec (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 i 0 0 0 1 0) (p4 en ed 1 0) (q11 0 0 0 0) (g3 0 0)
      (p4 0 0 0 0)) =
      reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 i 0 0 0 0 0) (p4 en ed 1 0) (q11 (2 * ed) (2 * ed + en) i 0) (g3 0 0)
        (p4 0 0 0 0) := by
  simp only [phSetPow, lseq, setC, eTwoD, eTwoDN, LS.exec, LE.eval, BOp.f, reg_vW, reg_vP, reg_uW, reg_uQ, hw_11,
    hw_u19, p4_0, p4_1, q11_u0, q11_u1, q11_u9]

theorem exec_phAcc1 :
    phAcc1.exec (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 i 0 0 0 0 0) (p4 en ed 1 0) (q11 N D 0 1) (g3 0 0)
      (p4 0 0 0 0)) =
      reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 i 0 0 0 0 0) (p4 en ed 1 0) (q11 0 0 0 0)
        (g3 (Cn * (2 * ed + en)) (2 * Cd * ed)) (p4 0 0 0 0) := by
  simp only [phAcc1, lseq, setC, eTwoD, eTwoDN, LS.exec, LE.eval, BOp.f, reg_vW, reg_vP, reg_uG, reg_uQ, hw_12,
    hw_13, p4_0, p4_1, g3_u0, g3_u1, q11_u0, q11_u1, q11_u10]

theorem exec_phAcc2 :
    phAcc2.exec (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 i 0 0 0 0 0) (p4 en ed 1 0) (q11 0 0 0 0) (g3 g 0)
      (p4 0 0 0 0)) =
      reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 i 0 0 0 0 0) (p4 en ed 1 0) (q11 0 0 0 0) (g3 en (2 * ed))
        (p4 (Cn * (2 * ed + en) / g) (2 * Cd * ed / g) 0 0) := by
  simp only [phAcc2, lseq, setC, eTwoD, eTwoDN, LS.exec, LE.eval, BOp.f, reg_vW, reg_vP, reg_vG, reg_uG, reg_uT,
    hw_12, hw_13, p4_0, p4_1, g3_0, g3_u0, g3_u1, p4_u0, p4_u1]

theorem exec_phAcc3 :
    phAcc3.exec (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 i 0 0 0 0 0) (p4 en ed 1 0) (q11 0 0 0 0) (g3 g 0)
      (p4 c1 c2 0 0)) =
      reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 i 0 0 0 0 0) (p4 en ed 1 0) (q11 0 0 0 0) (g3 (2 * kn) kd)
        (p4 c1 c2 (en / g) (2 * ed / g)) := by
  simp only [phAcc3, lseq, setC, eTwoD, LS.exec, LE.eval, BOp.f, reg_vW, reg_vP, reg_vG, reg_uG, reg_uT,
    hw_14, hw_15, p4_0, p4_1, g3_0, g3_u0, g3_u1, p4_u2, p4_u3]

theorem exec_phAcc4 :
    phAcc4.exec (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 i 0 0 0 0 0) (p4 en ed 1 0) (q11 0 0 0 0) (g3 g 0)
      (p4 c1 c2 c3 c4)) =
      reg (hw (c1 - c2) c1 c1 c2 (2 * kn / g) (kd / g) 0 i 0 0 1 0 0) (p4 c3 c4 1 0) (q11 0 0 0 0) (g3 0 0)
        (p4 0 0 0 0) := by
  simp only [phAcc4, lseq, setC, LS.exec, LE.eval, BOp.f, reg_vW, reg_vP, reg_vG, reg_vT, reg_uW, reg_uP, reg_uG,
    reg_uT, hw_14, hw_15, hw_u0, hw_u1, hw_u12, hw_u13, hw_u14, hw_u15, hw_u18, g3_0, g3_u0, p4_0, p4_1, p4_2, p4_3,
    p4_u0, p4_u1, p4_u2, p4_u3]

end Exec

end Comp
end
end RM
end RegularSampling
