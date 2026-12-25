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


/-! ### Reduced fractions -/

theorem rat_div_num_den (a b : ℕ) (hb : 0 < b) :
    ((a : ℚ) / b).num = ((a / Nat.gcd a b : ℕ) : ℤ) ∧ ((a : ℚ) / b).den = b / Nat.gcd a b := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_right a hb
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have hb' : 0 < b / Nat.gcd a b := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg
  have hg0 : ((Nat.gcd a b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hg.ne'
  have e : ((a : ℚ) / b) = (((a / Nat.gcd a b : ℕ) : ℤ) : ℚ) / (((b / Nat.gcd a b : ℕ) : ℤ) : ℚ) := by
    rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_div (Nat.gcd_dvd_left a b) hg0,
      Nat.cast_div (Nat.gcd_dvd_right a b) hg0]
    field_simp
  have hb'' : (0 : ℤ) < ((b / Nat.gcd a b : ℕ) : ℤ) := Int.natCast_pos.2 hb'
  have hc : Nat.Coprime (((a / Nat.gcd a b : ℕ) : ℤ)).natAbs (((b / Nat.gcd a b : ℕ) : ℤ)).natAbs := by
    rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop
  refine ⟨by rw [e, Rat.num_div_eq_of_coprime hb'' hc], ?_⟩
  have := Rat.den_div_eq_of_coprime hb'' hc
  rw [e]; exact_mod_cast this

/-- A positive rational as a reduced fraction of naturals. -/
theorem rat_pos_num_den {x : ℚ} (hx : 0 < x) :
    ((x.num.toNat : ℕ) : ℚ) / x.den = x ∧ Nat.Coprime x.num.toNat x.den ∧ 0 < x.num.toNat := by
  have hn : 0 < x.num := Rat.num_pos.2 hx
  have h1 : ((x.num.toNat : ℕ) : ℤ) = x.num := Int.toNat_of_nonneg hn.le
  refine ⟨?_, ?_, by omega⟩
  · have : ((x.num.toNat : ℕ) : ℚ) = (x.num : ℚ) := by exact_mod_cast h1
    rw [this]; exact Rat.num_div_den x
  · have := x.reduced
    rwa [show x.num.natAbs = x.num.toNat by omega] at this

theorem rat_red_eq {x : ℚ} {a b : ℕ} (hb : 0 < b) (hx : x = (a : ℚ) / b) :
    x.num.toNat = a / Nat.gcd a b ∧ x.den = b / Nat.gcd a b := by
  obtain ⟨h1, h2⟩ := rat_div_num_den a b hb
  rw [hx, h1, h2]; exact ⟨Int.toNat_natCast _, rfl⟩

/-! ### The phase step -/

variable {ab : ℕ}

/-- A deterministic block of the region. -/
def detR (s : LS (22 + PR)) : RS (22 + PR + ab) := .det (s.rename (Fin.castAdd ab))
/-- Euclid's algorithm on its region. -/
def gcdR (ab : ℕ) : RS (22 + PR + ab) := gcdRS.rename (gMap ab)
/-- The coin `R` on its region. -/
def powR (ab : ℕ) : RS (22 + PR + ab) := powRS.rename (qMap ab)

def tW (ab : ℕ) (j : Fin 22) : LE (22 + PR + ab) := .var (Fin.castAdd ab (vW j))
def tQ (ab : ℕ) (j : Fin 11) : LE (22 + PR + ab) := .var (Fin.castAdd ab (vQ j))

/-- Heads: the next phase's constants, each reduced. -/
def phAccept (ab : ℕ) : RS (22 + PR + ab) :=
  .seq (detR phAcc1) (.seq (gcdR ab) (.seq (detR phAcc2) (.seq (gcdR ab) (.seq (detR phAcc3)
    (.seq (gcdR ab) (detR phAcc4))))))

/-- **One phase of Huber's factory.** -/
def phaseStep (baseRS : RS ab) (o : Fin ab) : RS (22 + PR + ab) :=
  .seq ((walkRS baseRS o).rename (wMap ab))
    (.ite (tW ab 19) (.seq (detR phSetPow) (.seq (powR ab) (.ite (tQ ab 10) (phAccept ab) (detR phRej))))
      (detR phNone))

/-- The phase state for `C = Cn/Cd`, `ε = en/ed`, `k = kn/kd`, position `i`. -/
def phSt (σin : Fin ab → ℕ) (Cn Cd en ed kn kd i : ℕ) : Fin (22 + PR + ab) → ℕ :=
  Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 i 0 0 1 0 0) (p4 en ed 1 0) (q11 0 0 0 0) (g3 0 0) (p4 0 0 0 0)) σin

/-- The state of a phase start. -/
def phEnc (σin : Fin ab → ℕ) (s : HuberState) : Fin (22 + PR + ab) → ℕ :=
  phSt σin s.C.num.toNat s.C.den s.ε.num.toNat s.ε.den s.k.num.toNat s.k.den s.i

/-- The state after Huber's factory returns `b`. -/
def phOut (σin : Fin ab → ℕ) (b : Bool) : Fin (22 + PR + ab) → ℕ :=
  Fin.append (reg (hw 0 0 0 0 0 0 0 0 0 0 0 0 0) (p4 0 0 0 b.toNat) (q11 0 0 0 0) (g3 0 0) (p4 0 0 0 0)) σin

/-! ### Laws of the blocks -/

section Blocks
variable (k b₀ : ℕ) (h : Fin 22 → ℕ) (ph : Fin 4 → ℕ) (pq : Fin 11 → ℕ) (gc : Fin 3 → ℕ) (tm : Fin 4 → ℕ)
  (σ : Fin ab → ℕ)

theorem law_detR (s : LS (22 + PR)) (r : Fin (22 + PR) → ℕ) (G : (Fin (22 + PR + ab) → ℕ) → ℝ≥0∞) :
    ∑' σ', ((detR s).den k b₀ (Fin.append r σ)).dist σ' * G σ' = G (Fin.append (s.exec r) σ) := by
  rw [detR, RS.den, tsum_work, tsum_rpure, LS.exec_rename (Fin.castAdd_injective _ _), append_comp_castAdd',
    merge_castAdd]

theorem law_gcdR (x y : ℕ) (G : (Fin (22 + PR + ab) → ℕ) → ℝ≥0∞) :
    ∑' σ', ((gcdR ab).den k b₀ (Fin.append (reg h ph pq (g3 x y) tm) σ)).dist σ' * G σ' =
      G (Fin.append (reg h ph pq (g3 (Nat.gcd x y) 0) tm) σ) := by
  rw [gcdR, (RS.den_rename gMap_inj k 0 gcdRS b₀ _).1, append_comp_gMap, ← gcdSt_eq, gcdRS_law]
  show G (merge (gMap ab) _ (g3 (Nat.gcd x y) 0)) = _
  rw [merge_gMap]

theorem law_ite (c : LE (22 + PR + ab)) (p q : RS (22 + PR + ab)) (τ : Fin (22 + PR + ab) → ℕ)
    (G : (Fin (22 + PR + ab) → ℕ) → ℝ≥0∞) :
    ∑' σ', ((RS.ite c p q).den k b₀ τ).dist σ' * G σ' =
      if c.eval τ ≠ 0 then ∑' σ', (p.den k b₀ τ).dist σ' * G σ' else ∑' σ', (q.den k b₀ τ).dist σ' * G σ' := by
  rw [RS.den, tsum_work]
  split_ifs <;> rfl

theorem law_seq (p q : RS (22 + PR + ab)) (τ : Fin (22 + PR + ab) → ℕ) (G : (Fin (22 + PR + ab) → ℕ) → ℝ≥0∞) :
    ∑' σ', ((RS.seq p q).den k b₀ τ).dist σ' * G σ' =
      ∑' τ', (p.den k b₀ τ).dist τ' * ∑' σ', (q.den k b₀ τ').dist σ' * G σ' := by
  rw [RS.den, tsum_bind]

end Blocks


/-- **The law of a phase**: the phase step at a phase start implements `phaseBody`. -/
theorem phaseStep_law (k b₀ : ℕ) (baseRS : RS ab) (o : Fin ab) (σin : Fin ab → ℕ) (ho : σin o = 0)
    (base : Rand Bool)
    (hbase : ∀ b, ∀ H : (Fin ab → ℕ) → ℝ≥0∞, ∑' τ, (baseRS.den k b σin).dist τ * H τ =
      ∑' B, base.dist B * H (Function.update σin o B.toNat))
    (s : HuberState) (hsC : 2 ≤ s.C) (hsε : 0 < s.ε) (hsk : 0 < s.k) (G : (Fin (22 + PR + ab) → ℕ) → ℝ≥0∞) :
    ∑' σ', ((phaseStep baseRS o).den k b₀ (phEnc σin s)).dist σ' * G σ' =
      ∑' x, (phaseBody base s).dist x * G (Sum.elim (phEnc σin) (phOut σin) x) := by
  classical
  obtain ⟨hC, hcopC, hCn⟩ := rat_pos_num_den (show (0 : ℚ) < s.C by linarith)
  obtain ⟨hε, -, hen⟩ := rat_pos_num_den hsε
  obtain ⟨hk, -, -⟩ := rat_pos_num_den hsk
  have hCd : 0 < s.C.den := s.C.den_pos
  have hed : 0 < s.ε.den := s.ε.den_pos
  have hkd : 0 < s.k.den := s.k.den_pos
  set Cn := s.C.num.toNat with hCn_def
  set Cd := s.C.den with hCd_def
  set en := s.ε.num.toNat with hen_def
  set ed := s.ε.den with hed_def
  set kn := s.k.num.toNat with hkn_def
  set kd := s.k.den with hkd_def
  have hCC : Cd ≤ Cn := by
    have : (1 : ℚ) ≤ (Cn : ℚ) / Cd := by rw [hC]; linarith
    rw [le_div_iff₀ (by exact_mod_cast hCd), one_mul] at this
    exact_mod_cast this
  have hw0 : hw (Cn - Cd) Cn Cn Cd kn kd 0 s.i 0 0 1 0 0 = walkH Cn Cd kn kd s.i 1 0 := rfl
  -- the walk
  rw [phEnc, phSt, hw0, phaseStep, law_seq, (RS.den_rename wMap_inj k 0 _ b₀ _).1, append_comp_wMap,
    walkRS_law k _ baseRS o σin ho base hbase Cn Cd kn kd hkd hCd hCC s.C hC hcopC s.size s.i, hk,
    phaseBody, tsum_bind]
  refine tsum_congr fun r => ?_
  by_cases hr : (huberWalk base s.C s.k s.size s.i).dist r = 0
  · rw [hr, zero_mul, zero_mul]
  refine congrArg (HMul.hMul _) ?_
  rw [merge_wMap]
  rcases r with _ | j
  · -- the walk reached `0`
    have e1 : walkEnc Cn Cd kn kd (.inr none) = hw (Cn - Cd) Cn Cn Cd kn kd 0 0 0 0 0 0 0 := rfl
    rw [e1, law_ite, if_neg (by simp [tW, LE.eval]), law_detR, exec_phNone]
    dsimp only
    rw [tsum_rpure]
    rfl
  · -- the walk exited at `j ≥ k`
    have hj : 1 ≤ j := by
      by_contra hj0
      have : j = 0 := by omega
      subst this
      exact hr (huberWalk_dist_some base s.C s.k s.size s.i 0 (by push_cast; linarith))
    have e1 : walkEnc Cn Cd kn kd (.inr (some j)) = hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 1 0 := rfl
    have hq : (((2 * ed : ℕ) : ℚ) / ((2 * ed + en : ℕ) : ℚ)) = 1 / (1 + s.ε / 2) := by
      rw [← hε]; push_cast
      have : (ed : ℚ) ≠ 0 := by exact_mod_cast hed.ne'
      field_simp
    rw [e1, law_ite, if_pos (by simp [tW, LE.eval]), law_seq, law_detR, exec_phSetPow, law_seq, powR,
      (RS.den_rename qMap_inj k 0 powRS b₀ _).1, append_comp_qMap, ← powIn_eq,
      (powRS_bernoulliPow k _ (2 * ed) (2 * ed + en) (1 / (1 + s.ε / 2)) (by omega) (by omega) hq
        (Nat.size (2 * ed + en) + 1) (Nat.le_mul_of_pos_right _ (by omega)) j hj (e := 107) le_rfl).1]
    dsimp only
    rw [tsum_bind]
    refine tsum_congr fun B => ?_
    rw [dist_inflate]
    refine congrArg (HMul.hMul _) ?_
    rw [powOut_eq, merge_qMap, law_ite]
    cases B
    · -- tails
      rw [if_neg (by simp [tQ, LE.eval]), Bool.toNat_false, law_detR, exec_phRej]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [tsum_rpure]
      rfl
    · -- heads
      rw [if_pos (by simp [tQ, LE.eval]), Bool.toNat_true, phAccept, law_seq, law_detR, exec_phAcc1, law_seq,
        law_gcdR, law_seq, law_detR, exec_phAcc2, law_seq, law_gcdR, law_seq, law_detR, exec_phAcc3, law_seq,
        law_gcdR, law_detR, exec_phAcc4]
      simp only [↓reduceIte]
      rw [tsum_rpure]
      simp only [Sum.elim_inl]
      -- the next phase's constants, reduced
      have h2ed : 0 < 2 * Cd * ed := by positivity
      obtain ⟨c1, c2⟩ := rat_red_eq (x := s.C * (1 + s.ε / 2)) (a := Cn * (2 * ed + en)) (b := 2 * Cd * ed) h2ed (by
        rw [← hC, ← hε]; push_cast
        have : (ed : ℚ) ≠ 0 := by exact_mod_cast hed.ne'
        have : (Cd : ℚ) ≠ 0 := by exact_mod_cast hCd.ne'
        field_simp)
      obtain ⟨c3, c4⟩ := rat_red_eq (x := s.ε / 2) (a := en) (b := 2 * ed) (by omega) (by
        rw [← hε]; push_cast
        have : (ed : ℚ) ≠ 0 := by exact_mod_cast hed.ne'
        field_simp)
      obtain ⟨c5, c6⟩ := rat_red_eq (x := s.k * 2) (a := 2 * kn) (b := kd) hkd (by
        rw [← hk]; push_cast; ring)
      simp only [phEnc, phSt, c1, c2, c3, c4, c5, c6]
      rfl

end Comp
end
end RM
end RegularSampling
