/-
  M5, certified numerics: HL, a structured language over signed integers with arrays, compiled to LOOP.

  HL programs have `a` integer variables and `b` integer arrays (functions `ℕ → ℤ`, zero from index `L` on).
  Instructions are three-address operations `x := y ∘ z` (`+ − × ÷ mod < =`, floor division by positive
  divisors), array reads and writes, sequencing, conditionals and counted loops `for x < n`.

  The compiled LOOP program (`compile`) runs on `a + b + 5` registers: variable `x` holds `x + O` (offset encoding),
  array `A` holds its zigzag-coded entries packed in base `4O`, and five registers hold `O`, `4O` and scratch values.
  On states whose values are below `O` in modulus (`Good`) and runs whose operands and results stay below `O`
  (`Safe`), the compiled program computes the encoded result (`compile_exec`).
-/
import RegularSampling.Full.FBKit

namespace RegularSampling

namespace RM

namespace HL

open FullParams

/-! ### Syntax and semantics -/

/-- Binary operations on integers (`div`, `mod`: floor division and remainder, for positive divisors). -/
inductive Op
  | add | sub | mul | div | mod | lt | eq
  deriving DecidableEq

namespace Op

/-- The function of an operation. -/
def f : Op → ℤ → ℤ → ℤ
  | add, x, y => x + y
  | sub, x, y => x - y
  | mul, x, y => x * y
  | div, x, y => x / y
  | mod, x, y => x % y
  | lt, x, y => if x < y then 1 else 0
  | eq, x, y => if x = y then 1 else 0

end Op

/-- Operands: a variable or a constant. -/
inductive Arg (a : ℕ)
  | v (x : Fin a)
  | c (z : ℤ)

/-- The value of an operand. -/
def Arg.eval {a : ℕ} (s : Fin a → ℤ) : Arg a → ℤ
  | .v x => s x
  | .c z => z

/-- States: integer variables and arrays. -/
structure St (a b : ℕ) where
  s : Fin a → ℤ
  A : Fin b → ℕ → ℤ

/-- HL programs. -/
inductive HS (a b : ℕ)
  | skip
  | op (x : Fin a) (o : Op) (y z : Arg a)
  | get (x : Fin a) (A : Fin b) (i : Arg a)
  | put (A : Fin b) (i : Arg a) (y : Arg a)
  | seq (s t : HS a b)
  | ite (c : Arg a) (s t : HS a b)
  | loop (x : Fin a) (n : Arg a) (s : HS a b)

variable {a b : ℕ}

/-- Setting a variable. -/
def setS (σ : St a b) (x : Fin a) (v : ℤ) : St a b := ⟨Function.update σ.s x v, σ.A⟩

/-- Setting an array entry. -/
def setA (σ : St a b) (A : Fin b) (i : ℕ) (v : ℤ) : St a b :=
  ⟨σ.s, Function.update σ.A A (Function.update (σ.A A) i v)⟩

namespace HS

/-- The semantics. `loop x n s` sets `x := 0`, evaluates `n`, and runs `s; x := x + 1` that many times. -/
def exec : HS a b → St a b → St a b
  | skip, σ => σ
  | op x o y z, σ => setS σ x (o.f (y.eval σ.s) (z.eval σ.s))
  | get x A i, σ => setS σ x (σ.A A (i.eval σ.s).toNat)
  | put A i y, σ => setA σ A (i.eval σ.s).toNat (y.eval σ.s)
  | seq s t, σ => t.exec (s.exec σ)
  | ite c s t, σ => if c.eval σ.s ≠ 0 then s.exec σ else t.exec σ
  | loop x n s, σ => (fun τ => setS (s.exec τ) x ((s.exec τ).s x + 1))^[(n.eval (setS σ x 0).s).toNat] (setS σ x 0)

/-- The loop body of `loop x n s`. -/
def body (x : Fin a) (s : HS a b) (τ : St a b) : St a b := setS (s.exec τ) x ((s.exec τ).s x + 1)

theorem exec_loop (x : Fin a) (n : Arg a) (s : HS a b) (σ : St a b) :
    (loop x n s).exec σ = (body x s)^[(n.eval (setS σ x 0).s).toNat] (setS σ x 0) := rfl

/-- Runs within bounds: operands, results, indices and loop counters below `O` in modulus, indices below `L`,
positive divisors. -/
def Safe (O L : ℕ) : HS a b → St a b → Prop
  | skip, _ => True
  | op _ o y z, σ => |y.eval σ.s| < O ∧ |z.eval σ.s| < O ∧ |o.f (y.eval σ.s) (z.eval σ.s)| < O ∧
      ((o = .div ∨ o = .mod) → 0 < z.eval σ.s)
  | get _ _ i, σ => 0 ≤ i.eval σ.s ∧ i.eval σ.s < L ∧ |i.eval σ.s| < O
  | put _ i y, σ => 0 ≤ i.eval σ.s ∧ i.eval σ.s < L ∧ |i.eval σ.s| < O ∧ |y.eval σ.s| < O
  | seq s t, σ => s.Safe O L σ ∧ t.Safe O L (s.exec σ)
  | ite c s t, σ => |c.eval σ.s| < O ∧ (if c.eval σ.s ≠ 0 then s.Safe O L σ else t.Safe O L σ)
  | loop x n s, σ => |n.eval (setS σ x 0).s| < O ∧ ∀ j < (n.eval (setS σ x 0).s).toNat,
      s.Safe O L ((body x s)^[j] (setS σ x 0)) ∧ |(s.exec ((body x s)^[j] (setS σ x 0))).s x + 1| < O

end HS

/-- States within bounds: values below `O` in modulus, arrays zero from `L` on. -/
def Good (O L : ℕ) (σ : St a b) : Prop :=
  (∀ x, |σ.s x| < O) ∧ (∀ A t, |σ.A A t| < O) ∧ ∀ A t, L ≤ t → σ.A A t = 0

/-! ### Encoding -/

/-- Zigzag code of an integer. -/
def zz (z : ℤ) : ℕ := if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

/-- Offset code of an integer. -/
def encZ (O : ℕ) (z : ℤ) : ℕ := (z + O).toNat

/-- Packed code of an array. -/
def encA (O L : ℕ) (f : ℕ → ℤ) : ℕ := arr (4 * O) (fun t => zz (f t)) L

/-- The register file of the compiled program. -/
def enc (O L : ℕ) (σ : St a b) : Fin (a + b + 5) → ℕ := fun i =>
  if h : i.val < a then encZ O (σ.s ⟨i, h⟩)
  else if h' : i.val < a + b then encA O L (σ.A ⟨i - a, by omega⟩)
  else if i.val = a + b then O else if i.val = a + b + 1 then 4 * O else 0

/-- Registers: variables, arrays, `O`, `4O`, power, scratch. -/
def rs (x : Fin a) : Fin (a + b + 5) := ⟨x, by omega⟩
def ra (A : Fin b) : Fin (a + b + 5) := ⟨a + A, by omega⟩
def rO : Fin (a + b + 5) := ⟨a + b, by omega⟩
def rB : Fin (a + b + 5) := ⟨a + b + 1, by omega⟩
def rp : Fin (a + b + 5) := ⟨a + b + 2, by omega⟩
def r1 : Fin (a + b + 5) := ⟨a + b + 3, by omega⟩
def r2 : Fin (a + b + 5) := ⟨a + b + 4, by omega⟩

section Enc

variable (O L : ℕ) (σ : St a b)

@[simp] theorem enc_rs (x : Fin a) : enc O L σ (rs (b := b) x) = encZ O (σ.s x) := by
  simp [enc, rs, x.isLt]

@[simp] theorem enc_ra (A : Fin b) : enc O L σ (ra A) = encA O L (σ.A A) := by
  simp [enc, ra]

@[simp] theorem enc_rO : enc O L σ (rO (a := a) (b := b)) = O := by
  simp [enc, rO, show ¬ (a + b < a + b) by omega]
@[simp] theorem enc_rB : enc O L σ (rB (a := a) (b := b)) = 4 * O := by
  simp [enc, rB, show ¬ (a + b + 1 < a) by omega, show ¬ (a + b + 1 < a + b) by omega]
@[simp] theorem enc_rp : enc O L σ (rp (a := a) (b := b)) = 0 := by
  simp [enc, rp, show ¬ (a + b + 2 < a) by omega, show ¬ (a + b + 2 < a + b) by omega]
@[simp] theorem enc_r1 : enc O L σ (r1 (a := a) (b := b)) = 0 := by
  simp [enc, r1, show ¬ (a + b + 3 < a) by omega, show ¬ (a + b + 3 < a + b) by omega]
@[simp] theorem enc_r2 : enc O L σ (r2 (a := a) (b := b)) = 0 := by
  simp [enc, r2, show ¬ (a + b + 4 < a) by omega, show ¬ (a + b + 4 < a + b) by omega]

end Enc

/-- Every register is a variable, an array, or one of the five extra registers. -/
theorem reg_cases (i : Fin (a + b + 5)) :
    (∃ x, i = rs (b := b) x) ∨ (∃ A, i = ra (a := a) A) ∨ i = rO ∨ i = rB ∨ i = rp ∨ i = r1 ∨ i = r2 := by
  by_cases h : i.val < a
  · exact Or.inl ⟨⟨i, h⟩, Fin.ext (by simp [rs])⟩
  · by_cases h' : i.val < a + b
    · exact Or.inr (Or.inl ⟨⟨i - a, by omega⟩, Fin.ext (by simp [ra]; omega)⟩)
    · have : i.val < a + b + 5 := i.isLt
      rcases (by omega : i.val = a + b ∨ i.val = a + b + 1 ∨ i.val = a + b + 2 ∨ i.val = a + b + 3 ∨
        i.val = a + b + 4) with h1 | h1 | h1 | h1 | h1
      · exact Or.inr (Or.inr (Or.inl (Fin.ext (by simp [rO, h1]))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simp [rB, h1])))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simp [rp, h1]))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simp [r1, h1])))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext (by simp [r2, h1])))))))

section Distinct

variable {x y : Fin a} {A B : Fin b}

theorem rs_inj : rs (b := b) x = rs y ↔ x = y := by simp [rs, Fin.ext_iff]
theorem ra_inj : ra (a := a) A = ra B ↔ A = B := by simp [ra, Fin.ext_iff]
theorem rs_ne_ra : rs (b := b) x ≠ ra A := by simp [rs, ra, Fin.ext_iff]; omega
theorem rs_ne_rO : rs (b := b) x ≠ rO := by simp [rs, rO, Fin.ext_iff]; omega
theorem rs_ne_rB : rs (b := b) x ≠ rB := by simp [rs, rB, Fin.ext_iff]; omega
theorem rs_ne_rp : rs (b := b) x ≠ rp := by simp [rs, rp, Fin.ext_iff]; omega
theorem rs_ne_r1 : rs (b := b) x ≠ r1 := by simp [rs, r1, Fin.ext_iff]; omega
theorem rs_ne_r2 : rs (b := b) x ≠ r2 := by simp [rs, r2, Fin.ext_iff]; omega
theorem ra_ne_rO : ra (a := a) A ≠ rO := by simp [ra, rO, Fin.ext_iff]; omega
theorem ra_ne_rB : ra (a := a) A ≠ rB := by simp [ra, rB, Fin.ext_iff]; omega
theorem ra_ne_rp : ra (a := a) A ≠ rp := by simp [ra, rp, Fin.ext_iff]; omega
theorem ra_ne_r1 : ra (a := a) A ≠ r1 := by simp [ra, r1, Fin.ext_iff]; omega
theorem ra_ne_r2 : ra (a := a) A ≠ r2 := by simp [ra, r2, Fin.ext_iff]; omega
theorem rO_ne_rB : (rO : Fin (a + b + 5)) ≠ rB := by simp [rO, rB, Fin.ext_iff]
theorem rO_ne_rp : (rO : Fin (a + b + 5)) ≠ rp := by simp [rO, rp, Fin.ext_iff]
theorem rO_ne_r1 : (rO : Fin (a + b + 5)) ≠ r1 := by simp [rO, r1, Fin.ext_iff]
theorem rO_ne_r2 : (rO : Fin (a + b + 5)) ≠ r2 := by simp [rO, r2, Fin.ext_iff]
theorem rB_ne_rp : (rB : Fin (a + b + 5)) ≠ rp := by simp [rB, rp, Fin.ext_iff]
theorem rB_ne_r1 : (rB : Fin (a + b + 5)) ≠ r1 := by simp [rB, r1, Fin.ext_iff]
theorem rB_ne_r2 : (rB : Fin (a + b + 5)) ≠ r2 := by simp [rB, r2, Fin.ext_iff]
theorem rp_ne_r1 : (rp : Fin (a + b + 5)) ≠ r1 := by simp [rp, r1, Fin.ext_iff]
theorem rp_ne_r2 : (rp : Fin (a + b + 5)) ≠ r2 := by simp [rp, r2, Fin.ext_iff]
theorem r1_ne_r2 : (r1 : Fin (a + b + 5)) ≠ r2 := by simp [r1, r2, Fin.ext_iff]

end Distinct

/-- Updating a variable. -/
theorem enc_setS (O L : ℕ) (σ : St a b) (x : Fin a) (v : ℤ) :
    enc O L (setS σ x v) = Function.update (enc O L σ) (rs x) (encZ O v) := by
  funext i
  rcases reg_cases (b := b) i with ⟨y, rfl⟩ | ⟨A, rfl⟩ | rfl | rfl | rfl | rfl | rfl
  · by_cases h : y = x
    · subst h; simp [setS]
    · rw [Function.update_of_ne (by rwa [Ne, rs_inj])]; simp [setS, Function.update_of_ne h]
  · rw [Function.update_of_ne (Ne.symm rs_ne_ra)]; simp [setS]
  · rw [Function.update_of_ne (Ne.symm rs_ne_rO)]; simp
  · rw [Function.update_of_ne (Ne.symm rs_ne_rB)]; simp
  · rw [Function.update_of_ne (Ne.symm rs_ne_rp)]; simp
  · rw [Function.update_of_ne (Ne.symm rs_ne_r1)]; simp
  · rw [Function.update_of_ne (Ne.symm rs_ne_r2)]; simp

/-- Updating an array entry. -/
theorem enc_setA (O L : ℕ) (σ : St a b) (A : Fin b) (t : ℕ) (v : ℤ) :
    enc O L (setA σ A t v) = Function.update (enc O L σ) (ra A) (encA O L (Function.update (σ.A A) t v)) := by
  funext i
  rcases reg_cases (b := b) i with ⟨y, rfl⟩ | ⟨B, rfl⟩ | rfl | rfl | rfl | rfl | rfl
  · rw [Function.update_of_ne rs_ne_ra]; simp [setA]
  · by_cases h : B = A
    · subst h; simp [setA]
    · rw [Function.update_of_ne (by rwa [Ne, ra_inj])]; simp [setA, Function.update_of_ne h]
  · rw [Function.update_of_ne (Ne.symm ra_ne_rO)]; simp
  · rw [Function.update_of_ne (Ne.symm ra_ne_rB)]; simp
  · rw [Function.update_of_ne (Ne.symm ra_ne_rp)]; simp
  · rw [Function.update_of_ne (Ne.symm ra_ne_r1)]; simp
  · rw [Function.update_of_ne (Ne.symm ra_ne_r2)]; simp

/-! ### Arithmetic of the codes -/

theorem encZ_cast {O : ℕ} {z : ℤ} (h : |z| < O) : (encZ O z : ℤ) = z + O := by
  unfold encZ
  rw [Int.toNat_of_nonneg (by have := neg_abs_le z; omega)]

theorem zz_lt {O : ℕ} {z : ℤ} (h : |z| < O) : zz z < 4 * O := by
  unfold zz
  have h1 := abs_lt.1 h
  split_ifs with hz <;> omega

/-- Decoding a zigzag code into an offset code. -/
theorem zz_dec {O : ℕ} {z : ℤ} (h : |z| < O) :
    O + (zz z + 1) / 2 - 2 * ((zz z + 1) / 2) * (zz z % 2) = encZ O z := by
  have h1 := abs_lt.1 h
  unfold zz encZ
  split_ifs with hz
  · have e1 : (2 * z.toNat + 1) / 2 = z.toNat := by omega
    have e2 : 2 * z.toNat % 2 = 0 := by omega
    rw [e1, e2, mul_zero, Nat.sub_zero]
    omega
  · have hk : 1 ≤ (-z).toNat := by omega
    have e1 : (2 * (-z).toNat - 1 + 1) / 2 = (-z).toNat := by omega
    have e2 : (2 * (-z).toNat - 1) % 2 = 1 := by omega
    rw [e1, e2, mul_one]
    omega

/-- Zigzag coding from an offset code. -/
theorem zz_enc {O : ℕ} {z : ℤ} (h : |z| < O) :
    2 * (encZ O z - O) + (decide (encZ O z < O)).toNat * (2 * (O - encZ O z) - 1) = zz z := by
  have h1 := abs_lt.1 h
  unfold zz encZ
  by_cases hz : 0 ≤ z
  · have : ¬ ((z + O).toNat < O) := by omega
    simp only [hz, if_true, this, decide_false, Bool.toNat_false, zero_mul, add_zero]
    omega
  · have : (z + O).toNat < O := by omega
    simp only [hz, if_false, this, decide_true, Bool.toNat_true, one_mul]
    omega

/-! ### Compilation -/

section Compile

variable {n : ℕ}

/-- Offset code to the operation's result (on offset codes `X`, `Y`; `O` the offset). -/
def cOpE (o : Op) (O X Y : RM.LE n) : RM.LE n :=
  match o with
  | .add => esub (eadd X Y) O
  | .sub => esub (eadd X O) Y
  | .mul => esub (eadd (eadd (emul X Y) (emul O O)) O) (emul O (eadd X Y))
  | .div => ediv (esub (eadd X (emul O (esub Y O))) O) (esub Y O)
  | .mod => eadd (emod (esub (eadd X (emul O (esub Y O))) O) (esub Y O)) O
  | .lt => eadd (elt X Y) O
  | .eq => eadd (esub (ec 1) (eadd (elt X Y) (elt Y X))) O

/-- Zigzag code to offset code. -/
def decE (O T : RM.LE n) : RM.LE n :=
  esub (eadd O (ediv (eadd T (ec 1)) (ec 2))) (emul (emul (ec 2) (ediv (eadd T (ec 1)) (ec 2))) (emod T (ec 2)))

/-- Offset code to zigzag code. -/
def zzE (O Y : RM.LE n) : RM.LE n :=
  eadd (emul (ec 2) (esub Y O)) (emul (elt Y O) (esub (emul (ec 2) (esub O Y)) (ec 1)))

theorem cOpE_eval (o : Op) (O X Y : RM.LE n) (τ : Fin n → ℕ) {N : ℕ} (hN : O.eval τ = N) {y z : ℤ}
    (hX : X.eval τ = encZ N y) (hY : Y.eval τ = encZ N z) (hy : |y| < N) (hz : |z| < N)
    (hr : |o.f y z| < N) (hd : (o = .div ∨ o = .mod) → 0 < z) :
    (cOpE o O X Y).eval τ = encZ N (o.f y z) := by
  have cX := encZ_cast hy
  have cY := encZ_cast hz
  have cR := encZ_cast hr
  have hy' := abs_lt.1 hy
  have hz' := abs_lt.1 hz
  have hr' := abs_lt.1 hr
  cases o with
  | add =>
    simp only [cOpE, esub_eval, eadd_eval, Op.f, hX, hY, hN] at cR hr' ⊢
    omega
  | sub =>
    simp only [cOpE, esub_eval, eadd_eval, Op.f, hX, hY, hN] at cR hr' ⊢
    omega
  | mul =>
    simp only [cOpE, esub_eval, eadd_eval, emul_eval, Op.f, hX, hY, hN] at cR hr' ⊢
    generalize encZ N y = XX at *
    generalize encZ N z = YY at *
    have key : ((XX * YY + N * N + N : ℕ) : ℤ) - ((N * (XX + YY) : ℕ) : ℤ) = y * z + N := by
      push_cast; rw [cX, cY]; ring
    have hle : N * (XX + YY) ≤ XX * YY + N * N + N := by
      have : (0 : ℤ) ≤ y * z + N := by linarith
      have h2 : ((N * (XX + YY) : ℕ) : ℤ) ≤ ((XX * YY + N * N + N : ℕ) : ℤ) := by linarith
      exact_mod_cast h2
    have : ((XX * YY + N * N + N - N * (XX + YY) : ℕ) : ℤ) = ((encZ N (y * z) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hle, key, cR]
    exact_mod_cast this
  | div =>
    have hz0 := hd (Or.inl rfl)
    simp only [cOpE, esub_eval, eadd_eval, emul_eval, ediv_eval, Op.f, hX, hY, hN] at cR hr' ⊢
    generalize encZ N y = XX at *
    generalize encZ N z = YY at *
    have hYO : ((YY - N : ℕ) : ℤ) = z := by omega
    have hnum : ((XX + N * (YY - N) - N : ℕ) : ℤ) = y + (N : ℤ) * z := by
      have h1 : N ≤ XX + N * (YY - N) := by
        have : 1 ≤ YY - N := by omega
        nlinarith
      rw [Nat.cast_sub h1]; push_cast; rw [hYO, cX]; ring
    have : (((XX + N * (YY - N) - N) / (YY - N) : ℕ) : ℤ) = ((encZ N (y / z) : ℕ) : ℤ) := by
      rw [Int.natCast_div, hnum, hYO, Int.add_mul_ediv_right _ _ (by omega), cR]
    exact_mod_cast this
  | mod =>
    have hz0 := hd (Or.inr rfl)
    simp only [cOpE, esub_eval, eadd_eval, emul_eval, emod_eval, Op.f, hX, hY, hN] at cR hr' ⊢
    generalize encZ N y = XX at *
    generalize encZ N z = YY at *
    have hYO : ((YY - N : ℕ) : ℤ) = z := by omega
    have hnum : ((XX + N * (YY - N) - N : ℕ) : ℤ) = y + (N : ℤ) * z := by
      have h1 : N ≤ XX + N * (YY - N) := by
        have : 1 ≤ YY - N := by omega
        nlinarith
      rw [Nat.cast_sub h1]; push_cast; rw [hYO, cX]; ring
    have : (((XX + N * (YY - N) - N) % (YY - N) + N : ℕ) : ℤ) = ((encZ N (y % z) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Int.natCast_emod, hnum, hYO, Int.add_mul_emod_self_right, cR]
    exact_mod_cast this
  | lt =>
    simp only [cOpE, eadd_eval, elt_eval, Op.f, hX, hY, hN] at cR hr' ⊢
    by_cases h : y < z
    · rw [if_pos h] at cR ⊢
      have h1 : encZ N y < encZ N z := by omega
      simp only [h1, decide_true, Bool.toNat_true]
      omega
    · rw [if_neg h] at cR ⊢
      have h1 : ¬ encZ N y < encZ N z := by omega
      simp only [h1, decide_false, Bool.toNat_false]
      omega
  | eq =>
    simp only [cOpE, eadd_eval, esub_eval, ec_eval, elt_eval, Op.f, hX, hY, hN] at cR hr' ⊢
    by_cases h : y = z
    · rw [if_pos h] at cR ⊢
      have h1 : ¬ encZ N y < encZ N z := by omega
      have h2 : ¬ encZ N z < encZ N y := by omega
      simp only [h1, h2, decide_false, Bool.toNat_false]
      omega
    · rw [if_neg h] at cR ⊢
      rcases lt_or_gt_of_ne h with h3 | h3
      · have h1 : encZ N y < encZ N z := by omega
        have h2 : ¬ encZ N z < encZ N y := by omega
        simp only [h1, h2, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false]
        omega
      · have h1 : ¬ encZ N y < encZ N z := by omega
        have h2 : encZ N z < encZ N y := by omega
        simp only [h1, h2, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false]
        omega

theorem decE_eval (O T : RM.LE n) (τ : Fin n → ℕ) {z : ℤ} (hT : T.eval τ = zz z) (hz : |z| < O.eval τ) :
    (decE O T).eval τ = encZ (O.eval τ) z := by
  simp only [decE, esub_eval, eadd_eval, ediv_eval, emul_eval, emod_eval, ec_eval, hT]
  exact zz_dec hz

theorem zzE_eval (O Y : RM.LE n) (τ : Fin n → ℕ) {z : ℤ} (hY : Y.eval τ = encZ (O.eval τ) z) (hz : |z| < O.eval τ) :
    (zzE O Y).eval τ = zz z := by
  simp only [zzE, esub_eval, eadd_eval, emul_eval, elt_eval, ec_eval, hY]
  exact zz_enc hz

end Compile

/-- Compiled operands. -/
def cArg : Arg a → RM.LE (a + b + 5)
  | .v x => ev (rs x)
  | .c z => if 0 ≤ z then eadd (ev rO) (ec z.toNat) else esub (ev rO) (ec (-z).toNat)

/-- `p := (4O)^i`. -/
def powC (I : RM.LE (a + b + 5)) : LS (a + b + 5) :=
  .seq (.assign rp (ec 1)) (.rep (esub I (ev rO)) (.assign rp (emul (ev rp) (ev rB))))

/-- **The compiler.** -/
def compile : HS a b → LS (a + b + 5)
  | .skip => .skip
  | .op x o y z => .assign (rs x) (cOpE o (ev rO) (cArg y) (cArg z))
  | .get x A i => .seq (powC (cArg i)) (.seq (.assign r1 (emod (ediv (ev (ra A)) (ev rp)) (ev rB)))
      (.seq (.assign (rs x) (decE (ev rO) (ev r1))) (.seq (.assign rp (ec 0)) (.assign r1 (ec 0)))))
  | .put A i y => .seq (powC (cArg i)) (.seq (.assign r1 (emod (ediv (ev (ra A)) (ev rp)) (ev rB)))
      (.seq (.assign r2 (zzE (ev rO) (cArg y)))
        (.seq (.assign (ra A) (esub (eadd (ev (ra A)) (emul (ev rp) (ev r2))) (emul (ev rp) (ev r1))))
          (.seq (.assign rp (ec 0)) (.seq (.assign r1 (ec 0)) (.assign r2 (ec 0)))))))
  | .seq s t => .seq (compile s) (compile t)
  | .ite c s t => .ite (eadd (elt (cArg c) (ev rO)) (elt (ev rO) (cArg c))) (compile s) (compile t)
  | .loop x n s => .seq (.assign (rs x) (ev rO))
      (.rep (esub (cArg n) (ev rO)) (.seq (compile s) (.assign (rs x) (eadd (ev (rs x)) (ec 1)))))

/-! ### Correctness of the compiled program -/

section Correct

variable {O L : ℕ}

theorem Good_setS {σ : St a b} (h : Good O L σ) (x : Fin a) {v : ℤ} (hv : |v| < O) : Good O L (setS σ x v) := by
  refine ⟨fun y => ?_, h.2.1, h.2.2⟩
  by_cases hy : y = x
  · subst hy; simpa [setS] using hv
  · simpa [setS, Function.update_of_ne hy] using h.1 y

theorem Good_setA {σ : St a b} (h : Good O L σ) (A : Fin b) {t : ℕ} (ht : t < L) {v : ℤ} (hv : |v| < O) :
    Good O L (setA σ A t v) := by
  refine ⟨h.1, fun B u => ?_, fun B u hu => ?_⟩
  · by_cases hB : B = A
    · subst hB
      by_cases hu : u = t
      · subst hu; simpa [setA] using hv
      · simpa [setA, Function.update_of_ne hu] using h.2.1 B u
    · simpa [setA, Function.update_of_ne hB] using h.2.1 B u
  · by_cases hB : B = A
    · subst hB
      have : u ≠ t := by omega
      simpa [setA, Function.update_of_ne this] using h.2.2 B u hu
    · simpa [setA, Function.update_of_ne hB] using h.2.2 B u hu

/-- States agreeing with the code on the variables and the offset. -/
theorem cArg_eval (σ : St a b) (τ : Fin (a + b + 5) → ℕ) (hτs : ∀ x, τ (rs x) = encZ O (σ.s x)) (hτO : τ rO = O)
    (y : Arg a) (hy : |y.eval σ.s| < O) : (cArg y).eval τ = encZ O (y.eval σ.s) := by
  cases y with
  | v x => simp [cArg, Arg.eval, hτs]
  | c z =>
    have h1 := abs_lt.1 hy
    simp only [Arg.eval, cArg, encZ] at h1 ⊢
    split_ifs with hz
    · simp only [eadd_eval, ev_eval, ec_eval, hτO]; omega
    · simp only [esub_eval, ev_eval, ec_eval, hτO]; omega

theorem enc_agree (σ : St a b) : ∀ x, enc O L σ (rs x) = encZ O (σ.s x) := fun x => enc_rs O L σ x

/-- Updates of the extra registers keep the agreement. -/
theorem agree_update {σ : St a b} {τ : Fin (a + b + 5) → ℕ} (hτs : ∀ x, τ (rs x) = encZ O (σ.s x)) (j : Fin (a + b + 5))
    (hj : ∀ x, j ≠ rs x) (v : ℕ) : ∀ x, Function.update τ j v (rs x) = encZ O (σ.s x) := fun x => by
  rw [Function.update_of_ne (Ne.symm (hj x))]; exact hτs x

theorem cells_lt {σ : St a b} (h : Good O L σ) (A : Fin b) : ∀ t < L, zz (σ.A A t) < 4 * O :=
  fun t _ => zz_lt (h.2.1 A t)

theorem powC_exec (σ : St a b) (i : Arg a) (hi0 : 0 ≤ i.eval σ.s) (hi : |i.eval σ.s| < O) :
    (powC (cArg i)).exec (enc O L σ) = Function.update (enc O L σ) rp ((4 * O) ^ (i.eval σ.s).toNat) := by
  have e1 : (powC (cArg i)).exec (enc O L σ) = ((LS.assign rp (emul (ev rp) (ev rB))).exec)^[
      (esub (cArg i) (ev rO)).eval (Function.update (enc O L σ) rp 1)] (Function.update (enc O L σ) rp 1) := rfl
  rw [e1]
  have hc : (esub (cArg i) (ev rO)).eval (Function.update (enc O L σ) rp 1) = (i.eval σ.s).toNat := by
    simp only [esub_eval, ev_eval]
    rw [cArg_eval σ _ (agree_update (enc_agree σ) rp (fun x => (rs_ne_rp).symm) 1)
      (by rw [Function.update_of_ne rO_ne_rp]; simp) i hi, Function.update_of_ne rO_ne_rp, enc_rO]
    unfold encZ; omega
  rw [hc, iter_powBody rp rB rB_ne_rp.symm, enc_rB]

/-- The final state of a read. -/
theorem get_final (τ : Fin (a + b + 5) → ℕ) (hp : τ rp = 0) (h1 : τ r1 = 0) (x : Fin a) (P Z V : ℕ) :
    Function.update (Function.update (Function.update (Function.update (Function.update τ rp P) r1 Z) (rs x) V)
      rp 0) r1 0 = Function.update τ (rs x) V := by
  funext j
  by_cases hj1 : j = r1
  · subst hj1; simp [Function.update_of_ne rs_ne_r1.symm, h1]
  · by_cases hjp : j = rp
    · subst hjp; simp [Function.update_of_ne rp_ne_r1, Function.update_of_ne rs_ne_rp.symm, hp]
    · simp [Function.update_apply, hj1, hjp]

/-- The final state of a write. -/
theorem put_final (τ : Fin (a + b + 5) → ℕ) (hp : τ rp = 0) (h1 : τ r1 = 0) (h2 : τ r2 = 0) (A : Fin b)
    (P Z1 Z2 V : ℕ) :
    Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update τ rp P) r1 Z1) r2 Z2) (ra A) V) rp 0) r1 0) r2 0 = Function.update τ (ra A) V := by
  funext j
  by_cases hj2 : j = r2
  · subst hj2; simp [Function.update_of_ne ra_ne_r2.symm, h2]
  · by_cases hj1 : j = r1
    · subst hj1; simp [Function.update_of_ne r1_ne_r2, Function.update_of_ne ra_ne_r1.symm, h1]
    · by_cases hjp : j = rp
      · subst hjp
        simp [Function.update_of_ne rp_ne_r2, Function.update_of_ne rp_ne_r1, Function.update_of_ne ra_ne_rp.symm, hp]
      · simp [Function.update_apply, hj1, hjp, hj2]

/-- **Correctness of the compiler.** -/
theorem compile_exec (hO : 1 ≤ O) : ∀ (s : HS a b) (σ : St a b), Good O L σ → s.Safe O L σ →
    (compile s).exec (enc O L σ) = enc O L (s.exec σ) ∧ Good O L (s.exec σ) := by
  intro s
  induction s with
  | skip => intro σ hg _; exact ⟨rfl, hg⟩
  | op x o y z =>
    intro σ hg hs
    obtain ⟨hy, hz, hr, hd⟩ := hs
    refine ⟨?_, Good_setS hg x hr⟩
    have hX := cArg_eval σ (enc O L σ) (enc_agree σ) (enc_rO O L σ) y hy
    have hY := cArg_eval σ (enc O L σ) (enc_agree σ) (enc_rO O L σ) z hz
    have hO' : (ev rO : RM.LE (a + b + 5)).eval (enc O L σ) = O := by simp
    have := cOpE_eval o (ev rO) (cArg y) (cArg z) (enc O L σ) hO' hX hY hy hz hr hd
    show Function.update (enc O L σ) (rs x) ((cOpE o (ev rO) (cArg y) (cArg z)).eval (enc O L σ)) = _
    rw [this, HS.exec, enc_setS]
  | get x A i =>
    intro σ hg hs
    obtain ⟨hi0, hiL, hi⟩ := hs
    have hk : (i.eval σ.s).toNat < L := by omega
    refine ⟨?_, Good_setS hg x (hg.2.1 A _)⟩
    simp only [compile, LS.exec]
    rw [powC_exec σ i hi0 hi]
    set k := (i.eval σ.s).toNat
    have hv1 : LE.eval (Function.update (enc O L σ) rp ((4 * O) ^ k)) (emod (ediv (ev (ra A)) (ev rp)) (ev rB)) =
        zz (σ.A A k) := by
      simp only [emod_eval, ediv_eval, ev_eval, Function.update_of_ne ra_ne_rp, Function.update_of_ne rB_ne_rp,
        Function.update_self, enc_ra, enc_rB, encA]
      exact arr_get (cells_lt hg A) hk
    rw [hv1]
    have hv2 : LE.eval (Function.update (Function.update (enc O L σ) rp ((4 * O) ^ k)) r1 (zz (σ.A A k)))
        (decE (ev rO) (ev r1)) = encZ O (σ.A A k) := by
      have := decE_eval (ev rO) (ev r1) (Function.update (Function.update (enc O L σ) rp ((4 * O) ^ k)) r1
        (zz (σ.A A k))) (z := σ.A A k) (by simp) (by
          simp only [ev_eval, Function.update_of_ne rO_ne_r1, Function.update_of_ne rO_ne_rp, enc_rO]
          exact hg.2.1 A k)
      rw [this]
      simp only [ev_eval, Function.update_of_ne rO_ne_r1, Function.update_of_ne rO_ne_rp, enc_rO]
    rw [hv2]
    simp only [ec_eval]
    rw [get_final _ (enc_rp O L σ) (enc_r1 O L σ), HS.exec, enc_setS]
  | put A i y =>
    intro σ hg hs
    obtain ⟨hi0, hiL, hi, hy⟩ := hs
    have hk : (i.eval σ.s).toNat < L := by omega
    refine ⟨?_, Good_setA hg A hk hy⟩
    simp only [compile, LS.exec]
    rw [powC_exec σ i hi0 hi]
    set k := (i.eval σ.s).toNat
    have hv1 : LE.eval (Function.update (enc O L σ) rp ((4 * O) ^ k)) (emod (ediv (ev (ra A)) (ev rp)) (ev rB)) =
        zz (σ.A A k) := by
      simp only [emod_eval, ediv_eval, ev_eval, Function.update_of_ne ra_ne_rp, Function.update_of_ne rB_ne_rp,
        Function.update_self, enc_ra, enc_rB, encA]
      exact arr_get (cells_lt hg A) hk
    rw [hv1]
    set τ2 := Function.update (Function.update (enc O L σ) rp ((4 * O) ^ k)) r1 (zz (σ.A A k))
    have hv2 : LE.eval τ2 (zzE (ev rO) (cArg y)) = zz (y.eval σ.s) := by
      have hτs : ∀ x, τ2 (rs x) = encZ O (σ.s x) := fun x => by
        simp only [τ2, Function.update_of_ne rs_ne_r1, Function.update_of_ne rs_ne_rp, enc_rs]
      have hτO : τ2 rO = O := by
        simp only [τ2, Function.update_of_ne rO_ne_r1, Function.update_of_ne rO_ne_rp, enc_rO]
      have hO' : (ev rO : RM.LE (a + b + 5)).eval τ2 = O := by simp only [ev_eval, hτO]
      have := zzE_eval (ev rO) (cArg y) τ2 (z := y.eval σ.s) (by rw [hO']; exact cArg_eval σ τ2 hτs hτO y hy)
        (by rw [hO']; exact hy)
      exact this
    rw [hv2]
    set τ3 := Function.update τ2 r2 (zz (y.eval σ.s))
    have hv3 : LE.eval τ3 (esub (eadd (ev (ra A)) (emul (ev rp) (ev r2))) (emul (ev rp) (ev r1))) =
        encA O L (Function.update (σ.A A) k (y.eval σ.s)) := by
      simp only [τ3, τ2, esub_eval, eadd_eval, emul_eval, ev_eval, Function.update_of_ne ra_ne_r2,
        Function.update_of_ne ra_ne_r1, Function.update_of_ne ra_ne_rp, Function.update_of_ne rp_ne_r2,
        Function.update_of_ne rp_ne_r1, Function.update_of_ne r1_ne_r2, Function.update_self, enc_ra]
      have hle : zz (σ.A A k) * (4 * O) ^ k ≤ arr (4 * O) (fun t => zz (σ.A A t)) L := by
        rw [arr_split _ _ hk]
        beta_reduce
        rw [Nat.mul_add, mul_comm (zz _)]
        omega
      have hset : arr (4 * O) (fun t => zz (σ.A A t)) L - zz (σ.A A k) * (4 * O) ^ k +
          zz (y.eval σ.s) * (4 * O) ^ k =
          arr (4 * O) (Function.update (fun t => zz (σ.A A t)) k (zz (y.eval σ.s))) L :=
        arr_set (cells_lt hg A) hk
      have e2 : encA O L (Function.update (σ.A A) k (y.eval σ.s)) =
          arr (4 * O) (Function.update (fun t => zz (σ.A A t)) k (zz (y.eval σ.s))) L := by
        unfold encA
        congr 1
        funext t
        by_cases ht : t = k
        · subst ht; simp
        · simp [Function.update_of_ne ht]
      rw [e2, ← hset]
      unfold encA
      rw [mul_comm ((4 * O) ^ k), mul_comm ((4 * O) ^ k)]
      omega
    rw [hv3]
    simp only [ec_eval]
    rw [put_final _ (enc_rp O L σ) (enc_r1 O L σ) (enc_r2 O L σ), HS.exec, enc_setA]
  | seq s t ihs iht =>
    intro σ hg hs
    obtain ⟨h1, h2⟩ := ihs σ hg hs.1
    obtain ⟨h3, h4⟩ := iht _ h2 hs.2
    exact ⟨by simp only [compile, LS.exec, h1, h3]; rfl, h4⟩
  | ite c s t ihs iht =>
    intro σ hg hs
    obtain ⟨hc, hst⟩ := hs
    have hC := cArg_eval σ (enc O L σ) (enc_agree σ) (enc_rO O L σ) c hc
    have cC := encZ_cast hc
    have hcond : (eadd (elt (cArg c) (ev rO)) (elt (ev rO) (cArg c))).eval (enc O L σ) ≠ 0 ↔ c.eval σ.s ≠ 0 := by
      simp only [eadd_eval, elt_eval, ev_eval, enc_rO, hC]
      constructor
      · intro h hc0
        rw [hc0] at cC
        have e : encZ O 0 = O := by omega
        rw [hc0, e] at h
        simp at h
      · intro h
        rcases lt_or_gt_of_ne h with h3 | h3
        · have : encZ O (c.eval σ.s) < O := by omega
          simp [this]
        · have : O < encZ O (c.eval σ.s) := by omega
          simp [this]
    by_cases h : c.eval σ.s ≠ 0
    · rw [if_pos h] at hst
      obtain ⟨h1, h2⟩ := ihs σ hg hst
      refine ⟨?_, by simp only [HS.exec, if_pos h]; exact h2⟩
      simp only [compile, LS.exec, if_pos (hcond.2 h), h1, HS.exec, if_pos h]
    · rw [if_neg h] at hst
      obtain ⟨h1, h2⟩ := iht σ hg hst
      have hc' : ¬ (eadd (elt (cArg c) (ev rO)) (elt (ev rO) (cArg c))).eval (enc O L σ) ≠ 0 := fun hh => h (hcond.1 hh)
      refine ⟨?_, by simp only [HS.exec, if_neg h]; exact h2⟩
      simp only [compile, LS.exec, if_neg hc', h1, HS.exec, if_neg h]
  | loop x n s ih =>
    intro σ hg hs
    obtain ⟨hn, hit⟩ := hs
    have hO0 : |(0 : ℤ)| < O := by simp; omega
    set σ0 := setS σ x 0
    have hg0 : Good O L σ0 := Good_setS hg x hO0
    have he0 : Function.update (enc O L σ) (rs x) O = enc O L σ0 := by
      rw [enc_setS]; congr 1; unfold encZ; simp
    set N := (n.eval σ0.s).toNat
    have hN : (esub (cArg n) (ev rO)).eval (enc O L σ0) = N := by
      simp only [esub_eval, ev_eval, enc_rO]
      rw [cArg_eval σ0 (enc O L σ0) (enc_agree σ0) (enc_rO O L σ0) n hn]
      unfold encZ; omega
    set bd : LS (a + b + 5) := .seq (compile s) (.assign (rs x) (eadd (ev (rs x)) (ec 1)))
    have key : ∀ j ≤ N, (bd.exec)^[j] (enc O L σ0) = enc O L ((HS.body x s)^[j] σ0) ∧
        Good O L ((HS.body x s)^[j] σ0) := by
      intro j
      induction j with
      | zero => intro _; exact ⟨rfl, hg0⟩
      | succ j ihj =>
        intro hj
        obtain ⟨e1, g1⟩ := ihj (by omega)
        obtain ⟨hsafe, hx1⟩ := hit j (by omega)
        obtain ⟨e2, g2⟩ := ih _ g1 hsafe
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e1]
        refine ⟨?_, ?_⟩
        · simp only [bd, LS.exec, e2, eadd_eval, ev_eval, ec_eval, enc_rs]
          rw [HS.body, enc_setS]
          congr 1
          have c1 := encZ_cast hx1
          have c2 := encZ_cast (g2.1 x)
          omega
        · exact Good_setS g2 x hx1
    have hexec : (compile (.loop x n s)).exec (enc O L σ) = (bd.exec)^[N] (enc O L σ0) := by
      show (LS.rep _ _).exec (Function.update (enc O L σ) (rs x) ((ev rO).eval (enc O L σ))) = _
      rw [ev_eval, enc_rO, he0]
      show (bd.exec)^[(esub (cArg n) (ev rO)).eval (enc O L σ0)] (enc O L σ0) = _
      rw [hN]
    rw [hexec, HS.exec_loop]
    exact key N le_rfl

end Correct

end HL

end RM

end RegularSampling
