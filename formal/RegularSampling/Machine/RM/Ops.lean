/-
  M5, layer F3: register micro-operations. Each is a column transducer (`ColOp`), with its effect on the register
  values `val cols i` and on the width `cols.length`:
  * Mealy machines with one bit of state: copy, zero, add (with carry), subtract (with borrow), shift left with an
    incoming bit;
  * one-column delays: shift right, trimming a zero top column;
  * tests (identity on the columns, with a final state): zero, less-than, oddness, top column zero.
-/
import RegularSampling.Machine.RM.Code

namespace RegularSampling

namespace RM

variable {r : ℕ}

theorem bitsVal_cons (a : Bool) (l : List Bool) : bitsVal (a :: l) = a.toNat + 2 * bitsVal l := by
  rw [bitsVal]; cases a <;> rfl

@[simp] theorem val_nil (i : Fin r) : val ([] : List (Col r)) i = 0 := rfl

theorem val_cons (c : Col r) (cs : List (Col r)) (i : Fin r) : val (c :: cs) i = (c i).toNat + 2 * val cs i := by
  simp only [val, List.map_cons, bitsVal_cons]

theorem val_lt (cs : List (Col r)) (i : Fin r) : val cs i < 2 ^ cs.length := by
  have := bitsVal_lt (cs.map (· i)); simpa [val] using this

/-- The zero column. -/
def zcol : Col r := fun _ => false

/-- A column with register `k` changed to `b`. -/
def Col.set (c : Col r) (k : Fin r) (b : Bool) : Col r := Function.update c k b

@[simp] theorem Col.set_same (c : Col r) (k : Fin r) (b : Bool) : c.set k b k = b := by simp [Col.set]

@[simp] theorem Col.set_ne (c : Col r) {k l : Fin r} (b : Bool) (h : l ≠ k) : c.set k b l = c l := by
  simp [Col.set, h]

@[simp] theorem zcol_apply (i : Fin r) : (zcol : Col r) i = false := rfl

theorem val_replicate_zero (n : ℕ) (i : Fin r) : val (List.replicate n (zcol : Col r)) i = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, val_cons, ih]; simp

/-! ### Mealy machines with one bit of state -/

/-- The transducer state encoding a bit. -/
def bst (b : Bool) : OpSt r := (zcol, if b then 1 else 0)

/-- The bit encoded by a transducer state. -/
def bof (q : OpSt r) : Bool := decide (q.2 = 1)

@[simp] theorem bof_bst (b : Bool) : bof (bst b : OpSt r) = b := by cases b <;> rfl

/-- A Mealy machine on columns with one bit of state and a final output. -/
def mealy (q0 : Bool) (f : Bool → Col r → Bool × Col r) (fin : Bool → List (Col r)) : ColOp r where
  start := bst q0
  tr q c := bst (f (bof q) c).1
  emit q c := [(f (bof q) c).2]
  fin q := fin (bof q)

/-- Its output, as a function. -/
def mealyRun (f : Bool → Col r → Bool × Col r) (fin : Bool → List (Col r)) : Bool → List (Col r) → List (Col r)
  | b, [] => fin b
  | b, c :: cs => (f b c).2 :: mealyRun f fin (f b c).1 cs

theorem mealy_out (q0 : Bool) (f : Bool → Col r → Bool × Col r) (fin : Bool → List (Col r)) :
    ∀ (cs : List (Col r)) (b : Bool), (mealy q0 f fin).out (bst b) cs = mealyRun f fin b cs
  | [], b => by simp [ColOp.out, mealy, mealyRun]
  | c :: cs, b => by
    simp only [ColOp.out, mealy, mealyRun, bof_bst, List.singleton_append]
    exact congrArg _ (mealy_out q0 f fin cs _)

theorem mealy_apply (q0 : Bool) (f : Bool → Col r → Bool × Col r) (fin : Bool → List (Col r))
    (cs : List (Col r)) : (mealy q0 f fin).apply cs = mealyRun f fin q0 cs :=
  mealy_out q0 f fin cs q0

/-- A stateless column map. -/
def colMap (g : Col r → Col r) : ColOp r := mealy false (fun b c => (b, g c)) fun _ => []

theorem colMap_apply (g : Col r → Col r) (cs : List (Col r)) : (colMap g).apply cs = cs.map g := by
  rw [colMap, mealy_apply]
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [mealyRun, List.map_cons]; exact congrArg _ ih

/-! ### Copy and zero -/

/-- `R_k := R_i`. -/
def copyOp (i k : Fin r) : ColOp r := colMap fun c => c.set k (c i)

/-- `R_k := 0`. -/
def zeroOp (k : Fin r) : ColOp r := colMap fun c => c.set k false

theorem val_map_set (g : Col r → Bool) (k : Fin r) (cs : List (Col r)) :
    val (cs.map fun c => c.set k (g c)) k = bitsVal (cs.map g) ∧
      ∀ l, l ≠ k → val (cs.map fun c => c.set k (g c)) l = val cs l := by
  induction cs with
  | nil => exact ⟨rfl, fun _ _ => rfl⟩
  | cons c cs ih =>
    refine ⟨?_, fun l hl => ?_⟩
    · rw [List.map_cons, val_cons, ih.1, Col.set_same, List.map_cons, bitsVal_cons]
    · rw [List.map_cons, val_cons, ih.2 l hl, Col.set_ne _ _ hl, val_cons]

theorem copyOp_spec (i k : Fin r) (cs : List (Col r)) :
    ((copyOp i k).apply cs).length = cs.length ∧ val ((copyOp i k).apply cs) k = val cs i ∧
      ∀ l, l ≠ k → val ((copyOp i k).apply cs) l = val cs l := by
  rw [copyOp, colMap_apply]
  exact ⟨List.length_map _, (val_map_set (fun c => c i) k cs).1, (val_map_set (fun c => c i) k cs).2⟩

theorem zeroOp_spec (k : Fin r) (cs : List (Col r)) :
    ((zeroOp k).apply cs).length = cs.length ∧ val ((zeroOp k).apply cs) k = 0 ∧
      ∀ l, l ≠ k → val ((zeroOp k).apply cs) l = val cs l := by
  rw [zeroOp, colMap_apply]
  refine ⟨List.length_map _, ?_, (val_map_set (fun _ => false) k cs).2⟩
  rw [(val_map_set (fun _ => false) k cs).1]
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons, bitsVal_cons, ih]; rfl

/-! ### Addition -/

/-- One column of ripple-carry addition `R_k := R_i + R_j`. -/
def addF (i j k : Fin r) (carry : Bool) (c : Col r) : Bool × Col r :=
  let s := (c i).toNat + (c j).toNat + carry.toNat
  (decide (2 ≤ s), c.set k (decide (s % 2 = 1)))

/-- `R_k := R_i + R_j`, with an extra column on overflow. -/
def addOp (i j k : Fin r) : ColOp r :=
  mealy false (addF i j k) fun carry => if carry then [zcol.set k true] else []

theorem addRun_spec (i j k : Fin r) : ∀ (cs : List (Col r)) (carry : Bool),
    val (mealyRun (addF i j k) (fun carry => if carry then [zcol.set k true] else []) carry cs) k =
        val cs i + val cs j + carry.toNat ∧
      (∀ l, l ≠ k → val (mealyRun (addF i j k) (fun carry => if carry then [zcol.set k true] else []) carry cs) l =
        val cs l) ∧
      (mealyRun (addF i j k) (fun carry => if carry then [zcol.set k true] else []) carry cs).length =
        cs.length + (if 2 ^ cs.length ≤ val cs i + val cs j + carry.toNat then 1 else 0)
  | [], carry => by
    cases carry
    · simp [mealyRun]
    · refine ⟨by simp [mealyRun, val_cons], fun l hl => by simp [mealyRun, val_cons, hl], by simp [mealyRun]⟩
  | c :: cs, carry => by
    obtain ⟨h1, h2, h3⟩ := addRun_spec i j k cs (addF i j k carry c).1
    have hlt := val_lt cs i
    have hlt' := val_lt cs j
    refine ⟨?_, fun l hl => ?_, ?_⟩
    · rw [mealyRun, val_cons, h1, val_cons, val_cons]
      simp only [addF, Col.set_same]
      cases c i <;> cases c j <;> cases carry <;> simp <;> ring
    · rw [mealyRun, val_cons, h2 l hl, val_cons]
      simp only [addF, Col.set_ne _ _ hl]
    · rw [mealyRun, List.length_cons, h3, List.length_cons, val_cons, val_cons, pow_succ]
      have key : ∀ (a b cy : Bool) (V W L Q : ℕ), V < Q → W < Q →
          (L + if Q ≤ V + W + (decide (2 ≤ a.toNat + b.toNat + cy.toNat)).toNat then 1 else 0) + 1 =
            L + 1 + if Q * 2 ≤ a.toNat + 2 * V + (b.toNat + 2 * W) + cy.toNat then 1 else 0 := by
        intro a b cy V W L Q hV hW
        cases a <;> cases b <;> cases cy <;> simp <;> split_ifs <;> omega
      exact key _ _ _ _ _ _ _ hlt hlt'

theorem addOp_spec (i j k : Fin r) (cs : List (Col r)) :
    val ((addOp i j k).apply cs) k = val cs i + val cs j ∧
      (∀ l, l ≠ k → val ((addOp i j k).apply cs) l = val cs l) ∧
      ((addOp i j k).apply cs).length = cs.length + (if 2 ^ cs.length ≤ val cs i + val cs j then 1 else 0) := by
  rw [addOp, mealy_apply]
  simpa using addRun_spec i j k cs false

/-! ### Final states of Mealy machines -/

/-- The final state of a one-bit Mealy machine. -/
def mealyFin (f : Bool → Col r → Bool × Col r) : Bool → List (Col r) → Bool
  | b, [] => b
  | b, c :: cs => mealyFin f (f b c).1 cs

theorem mealy_run (q0 : Bool) (f : Bool → Col r → Bool × Col r) (fin : Bool → List (Col r)) :
    ∀ (cs : List (Col r)) (b : Bool), (mealy q0 f fin).run (bst b) cs = bst (mealyFin f b cs)
  | [], b => rfl
  | c :: cs, b => by
    simp only [ColOp.run, mealy, bof_bst, mealyFin]
    exact mealy_run q0 f fin cs _

theorem bof_final (q0 : Bool) (f : Bool → Col r → Bool × Col r) (fin : Bool → List (Col r)) (cs : List (Col r)) :
    bof ((mealy q0 f fin).final cs) = mealyFin f q0 cs := by
  rw [ColOp.final]; change bof ((mealy q0 f fin).run (bst q0) cs) = _; rw [mealy_run, bof_bst]

/-! ### Subtraction -/

/-- One column of `R_k := R_i − R_j` with borrow. -/
def subF (i j k : Fin r) (borrow : Bool) (c : Col r) : Bool × Col r :=
  let s := (c i).toNat + 2 - (c j).toNat - borrow.toNat
  (decide (s < 2), c.set k (decide (s % 2 = 1)))

/-- `R_k := R_i − R_j` (correct when `R_j ≤ R_i`). -/
def subOp (i j k : Fin r) : ColOp r := mealy false (subF i j k) fun _ => []

theorem subRun_spec (i j k : Fin r) : ∀ (cs : List (Col r)) (borrow : Bool),
    val (mealyRun (subF i j k) (fun _ => []) borrow cs) k + val cs j + borrow.toNat =
        val cs i + 2 ^ cs.length * (mealyFin (subF i j k) borrow cs).toNat ∧
      (∀ l, l ≠ k → val (mealyRun (subF i j k) (fun _ => []) borrow cs) l = val cs l) ∧
      (mealyRun (subF i j k) (fun _ => []) borrow cs).length = cs.length
  | [], borrow => by simp [mealyRun, mealyFin]
  | c :: cs, borrow => by
    obtain ⟨h1, h2, h3⟩ := subRun_spec i j k cs (subF i j k borrow c).1
    refine ⟨?_, fun l hl => ?_, ?_⟩
    · rw [mealyRun, val_cons, val_cons, val_cons, mealyFin, List.length_cons, pow_succ]
      have key : ∀ (a b br : Bool) (V W X Y Q : ℕ),
          X + W + (decide ((a.toNat + 2 - b.toNat - br.toNat) < 2)).toNat = V + Q * Y →
          (decide ((a.toNat + 2 - b.toNat - br.toNat) % 2 = 1)).toNat + 2 * X + (b.toNat + 2 * W) + br.toNat =
            a.toNat + 2 * V + Q * 2 * Y := by
        intro a b br V W X Y Q h
        have e : Q * 2 * Y = 2 * (Q * Y) := by ring
        rw [e]
        generalize Q * Y = Z at h ⊢
        cases a <;> cases b <;> cases br <;> simp at h ⊢ <;> omega
      simp only [subF, Col.set_same] at h1 ⊢
      exact key _ _ _ _ _ _ _ _ h1
    · rw [mealyRun, val_cons, h2 l hl, val_cons]
      simp only [subF, Col.set_ne _ _ hl]
    · rw [mealyRun, List.length_cons, h3, List.length_cons]

theorem subOp_spec (i j k : Fin r) (cs : List (Col r)) (h : val cs j ≤ val cs i) :
    val ((subOp i j k).apply cs) k = val cs i - val cs j ∧
      (∀ l, l ≠ k → val ((subOp i j k).apply cs) l = val cs l) ∧
      ((subOp i j k).apply cs).length = cs.length := by
  rw [subOp, mealy_apply]
  obtain ⟨h1, h2, h3⟩ := subRun_spec i j k cs false
  refine ⟨?_, h2, h3⟩
  have hlt := val_lt (mealyRun (subF i j k) (fun _ => []) false cs) k
  rw [h3] at hlt
  have hlt2 := val_lt cs i
  simp only [Bool.toNat_false, add_zero] at h1
  cases hb : mealyFin (subF i j k) false cs
  · simp only [hb, Bool.toNat_false, mul_zero, add_zero] at h1; omega
  · simp only [hb, Bool.toNat_true, mul_one] at h1; omega

/-! ### Shift left with an incoming bit -/

/-- One column of `R_k := 2 R_k + b`. -/
def shlF (k : Fin r) (carry : Bool) (c : Col r) : Bool × Col r := (c k, c.set k carry)

/-- `R_k := 2 R_k + b`, with an extra column on overflow. -/
def shlOp (k : Fin r) (b : Bool) : ColOp r :=
  mealy b (shlF k) fun carry => if carry then [zcol.set k true] else []

theorem shlRun_spec (k : Fin r) : ∀ (cs : List (Col r)) (carry : Bool),
    val (mealyRun (shlF k) (fun carry => if carry then [zcol.set k true] else []) carry cs) k =
        2 * val cs k + carry.toNat ∧
      (∀ l, l ≠ k → val (mealyRun (shlF k) (fun carry => if carry then [zcol.set k true] else []) carry cs) l =
        val cs l) ∧
      (mealyRun (shlF k) (fun carry => if carry then [zcol.set k true] else []) carry cs).length =
        cs.length + (if 2 ^ cs.length ≤ 2 * val cs k + carry.toNat then 1 else 0)
  | [], carry => by
    cases carry
    · simp [mealyRun]
    · refine ⟨by simp [mealyRun, val_cons], fun l hl => by simp [mealyRun, val_cons, hl], by simp [mealyRun]⟩
  | c :: cs, carry => by
    obtain ⟨h1, h2, h3⟩ := shlRun_spec k cs (shlF k carry c).1
    have hlt := val_lt cs k
    refine ⟨?_, fun l hl => ?_, ?_⟩
    · rw [mealyRun, val_cons, h1, val_cons]
      simp only [shlF, Col.set_same]
      ring
    · rw [mealyRun, val_cons, h2 l hl, val_cons]
      simp only [shlF, Col.set_ne _ _ hl]
    · rw [mealyRun, List.length_cons, h3, List.length_cons, val_cons, pow_succ]
      simp only [shlF]
      have key : ∀ (a cy : Bool) (V L Q : ℕ), V < Q →
          (L + if Q ≤ 2 * V + a.toNat then 1 else 0) + 1 = L + 1 + if Q * 2 ≤ 2 * (a.toNat + 2 * V) + cy.toNat
            then 1 else 0 := by
        intro a cy V L Q hV
        cases a <;> cases cy <;> simp <;> split_ifs <;> omega
      exact key _ _ _ _ _ hlt

theorem shlOp_spec (k : Fin r) (b : Bool) (cs : List (Col r)) :
    val ((shlOp k b).apply cs) k = 2 * val cs k + b.toNat ∧
      (∀ l, l ≠ k → val ((shlOp k b).apply cs) l = val cs l) ∧
      ((shlOp k b).apply cs).length = cs.length + (if 2 ^ cs.length ≤ 2 * val cs k + b.toNat then 1 else 0) := by
  rw [shlOp, mealy_apply]
  exact shlRun_spec k cs b

/-! ### Tests -/

/-- A test: identity on the columns, with a one-bit state. -/
def testOp (q0 : Bool) (g : Bool → Col r → Bool) : ColOp r := mealy q0 (fun b c => (g b c, c)) fun _ => []

theorem testOp_apply (q0 : Bool) (g : Bool → Col r → Bool) (cs : List (Col r)) : (testOp q0 g).apply cs = cs := by
  rw [testOp, mealy_apply]
  generalize q0 = b
  induction cs generalizing b with
  | nil => rfl
  | cons c cs ih => simp only [mealyRun]; exact congrArg _ (ih _)

/-- `R_i = 0`. -/
def zeroTest (i : Fin r) : ColOp r := testOp true fun b c => b && !c i

/-- `R_i < R_j`. -/
def ltTest (i j : Fin r) : ColOp r := testOp false fun b c => if c i = c j then b else c j

theorem zeroTest_spec (i : Fin r) (cs : List (Col r)) :
    bof ((zeroTest i).final cs) = decide (val cs i = 0) := by
  rw [zeroTest, testOp, bof_final]
  suffices h : ∀ b, mealyFin (fun b (c : Col r) => (b && !c i, c)) b cs = (b && decide (val cs i = 0)) by
    rw [h]; simp
  induction cs with
  | nil => intro b; simp [mealyFin]
  | cons c cs ih =>
    intro b
    rw [mealyFin, ih, val_cons]
    cases b <;> cases hc : c i <;> simp

theorem ltTest_spec (i j : Fin r) (cs : List (Col r)) :
    bof ((ltTest i j).final cs) = decide (val cs i < val cs j) := by
  rw [ltTest, testOp, bof_final]
  suffices h : ∀ b, mealyFin (fun b (c : Col r) => (if c i = c j then b else c j, c)) b cs =
      if val cs i = val cs j then b else decide (val cs i < val cs j) by
    rw [h]; split_ifs with h' <;> simp [h']
  induction cs with
  | nil => intro b; simp [mealyFin]
  | cons c cs ih =>
    intro b
    rw [mealyFin, ih, val_cons, val_cons]
    by_cases he : val cs i = val cs j
    · rw [if_pos he, he]
      cases c i <;> cases c j <;> simp
    · rw [if_neg he]
      have : ¬ (c i).toNat + 2 * val cs i = (c j).toNat + 2 * val cs j := by
        cases c i <;> cases c j <;> simp <;> omega
      rw [if_neg this]
      cases c i <;> cases c j <;> simp <;> omega

/-! ### The top column -/

/-- Test whether the top column is zero (state: the last column read, and whether one was read). -/
def topTest : ColOp r where
  start := (zcol, 0)
  tr _ c := (c, 1)
  emit _ c := [c]
  fin _ := []

/-- Acceptance of `topTest`: some column was read and the last one is zero. -/
def topAcc (q : OpSt r) : Bool := decide (q.2 = 1 ∧ q.1 = zcol)

theorem topTest_out : ∀ (cs : List (Col r)) (q : OpSt r), topTest.out q cs = cs
  | [], q => rfl
  | c :: cs, q => by simp only [ColOp.out, topTest, List.singleton_append]; exact congrArg _ (topTest_out cs _)

theorem topTest_apply (cs : List (Col r)) : (topTest : ColOp r).apply cs = cs := topTest_out cs _

theorem topTest_run : ∀ (cs : List (Col r)) (q : OpSt r) (h : cs ≠ []), topTest.run q cs = (cs.getLast h, 1)
  | [c], q, _ => rfl
  | c :: c' :: cs, q, _ => by
    rw [ColOp.run, topTest_run (c' :: cs) _ (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _)]

theorem topAcc_final (cs : List (Col r)) :
    topAcc ((topTest : ColOp r).final cs) = decide (∃ h : cs ≠ [], cs.getLast h = zcol) := by
  by_cases h : cs = []
  · subst h; simp [ColOp.final, ColOp.run, topAcc, topTest]
  · rw [ColOp.final, topTest_run cs _ h, topAcc]
    simp [h]

/-- Remove the top column if it is zero (one-column delay). -/
def trimOp : ColOp r where
  start := (zcol, 0)
  tr _ c := (c, 1)
  emit q c := if q.2 = 1 then [q.1] else []
  fin q := if q.2 = 1 ∧ q.1 ≠ zcol then [q.1] else []

theorem trimOp_out : ∀ (cs : List (Col r)) (b : Col r),
    trimOp.out (b, 1) cs = if (b :: cs).getLast (List.cons_ne_nil _ _) = zcol then (b :: cs).dropLast else b :: cs
  | [], b => by
    rw [ColOp.out]
    show (if (1 : Fin 8) = 1 ∧ b ≠ zcol then [b] else []) = _
    simp only [List.getLast_singleton, List.dropLast_singleton]
    by_cases hb : b = zcol <;> simp [hb]
  | c :: cs, b => by
    rw [ColOp.out]
    show (if (1 : Fin 8) = 1 then [b] else []) ++ trimOp.out (c, 1) cs = _
    rw [if_pos rfl, trimOp_out cs c, List.getLast_cons (List.cons_ne_nil _ _)]
    split_ifs with h
    · rw [List.dropLast_cons₂]; rfl
    · rfl

theorem trimOp_apply (cs : List (Col r)) :
    (trimOp : ColOp r).apply cs = if ∃ h : cs ≠ [], cs.getLast h = zcol then cs.dropLast else cs := by
  rcases cs with _ | ⟨c, cs⟩
  · rfl
  · rw [ColOp.apply, ColOp.out]
    show (if ((0 : Fin 8) = 1) then [(zcol : Col r)] else []) ++ trimOp.out (c, 1) cs = _
    rw [if_neg (by decide), List.nil_append, trimOp_out cs c]
    simp

/-! ### Shift right and oddness -/

/-- `R_k := R_k / 2` (one-column delay). -/
def shrOp (k : Fin r) : ColOp r where
  start := (zcol, 0)
  tr _ c := (c, 1)
  emit q c := if q.2 = 1 then [q.1.set k (c k)] else []
  fin q := if q.2 = 1 then [q.1.set k false] else []

theorem shrOp_out (k : Fin r) : ∀ (cs : List (Col r)) (b : Col r),
    ((shrOp k).out (b, 1) cs).length = cs.length + 1 ∧
      val ((shrOp k).out (b, 1) cs) k = val (b :: cs) k / 2 ∧
      ∀ l, l ≠ k → val ((shrOp k).out (b, 1) cs) l = val (b :: cs) l
  | [], b => by
    have e : (shrOp k).out (b, 1) [] = [b.set k false] := rfl
    rw [e]
    refine ⟨rfl, ?_, fun l hl => ?_⟩
    · rw [val_cons, val_cons]; simp only [Col.set_same, val_nil]; cases b k <;> rfl
    · rw [val_cons, val_cons, Col.set_ne _ _ hl]
  | c :: cs, b => by
    have e : (shrOp k).out (b, 1) (c :: cs) = [b.set k (c k)] ++ (shrOp k).out (c, 1) cs := rfl
    rw [e]
    obtain ⟨h1, h2, h3⟩ := shrOp_out k cs c
    refine ⟨by simp [h1], ?_, fun l hl => ?_⟩
    · rw [List.singleton_append, val_cons, h2, Col.set_same, val_cons, val_cons, val_cons]
      have hb : (b k).toNat ≤ 1 := by cases b k <;> simp
      have hc : (c k).toNat ≤ 1 := by cases c k <;> simp
      omega
    · rw [List.singleton_append, val_cons, h3 l hl, Col.set_ne _ _ hl, val_cons, val_cons, val_cons]

theorem shrOp_spec (k : Fin r) (cs : List (Col r)) :
    ((shrOp k).apply cs).length = cs.length ∧ val ((shrOp k).apply cs) k = val cs k / 2 ∧
      ∀ l, l ≠ k → val ((shrOp k).apply cs) l = val cs l := by
  rcases cs with _ | ⟨c, cs⟩
  · have e : (shrOp k).apply ([] : List (Col r)) = [] := rfl
    rw [e]; exact ⟨rfl, by simp, fun _ _ => rfl⟩
  · have e : (shrOp k).apply (c :: cs) = (shrOp k).out (c, 1) cs := rfl
    rw [e]
    obtain ⟨h1, h2, h3⟩ := shrOp_out k cs c
    exact ⟨by simp [h1], h2, h3⟩

/-- Oddness of `R_i`: the state records the bit of the first column. -/
def oddTest (i : Fin r) : ColOp r where
  start := (zcol, 0)
  tr q c := if q.2 = 0 then (zcol, if c i then 2 else 1) else q
  emit _ c := [c]
  fin _ := []

/-- Acceptance of `oddTest`. -/
def oddAcc (q : OpSt r) : Bool := decide (q.2 = 2)

theorem oddTest_out (i : Fin r) : ∀ (cs : List (Col r)) (q : OpSt r), (oddTest i).out q cs = cs
  | [], q => rfl
  | c :: cs, q => by
    simp only [ColOp.out, oddTest, List.singleton_append]; exact congrArg _ (oddTest_out i cs _)

theorem oddTest_apply (i : Fin r) (cs : List (Col r)) : (oddTest i).apply cs = cs := oddTest_out i cs _

theorem oddTest_run_fixed (i : Fin r) : ∀ (cs : List (Col r)) (q : OpSt r), q.2 ≠ 0 → (oddTest i).run q cs = q
  | [], q, _ => rfl
  | c :: cs, q, h => by
    rw [ColOp.run]
    have : (oddTest i).tr q c = q := by simp [oddTest, h]
    rw [this, oddTest_run_fixed i cs q h]

theorem oddAcc_final (i : Fin r) (cs : List (Col r)) :
    oddAcc ((oddTest i).final cs) = decide (val cs i % 2 = 1) := by
  rcases cs with _ | ⟨c, cs⟩
  · simp [ColOp.final, ColOp.run, oddAcc, oddTest]
  · rw [ColOp.final, ColOp.run]
    have e : (oddTest i).tr (oddTest i).start c = (zcol, if c i then 2 else 1) := by simp [oddTest]
    rw [e, oddTest_run_fixed i cs _ (by cases c i <;> simp), val_cons]
    cases c i <;> simp [oddAcc] <;> omega

/-- The identity (a step that does nothing). -/
def nopOp : ColOp r := testOp false fun b _ => b

theorem nopOp_apply (cs : List (Col r)) : (nopOp : ColOp r).apply cs = cs := testOp_apply _ _ cs

end RM

end RegularSampling
