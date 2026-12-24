/-
  M5, layer LS: symbol stacks. Each register holds a stack over the alphabet `{0, 1, sep}`, written as base-4 digits
  `2, 3, 1` (top of the stack = lowest digit), so the empty stack is `0` and no digit is `0`. Push and pop are two
  shifts, the coin-push is a shift and a coin, and a test on the top symbol reads the two lowest bits. All of them are
  lifted (`Machine/RM/Lift.lean`) to operations over the abstraction `Fin r → List Sym`, each costing at most `lsK`.
-/
import RegularSampling.Machine.RM.Lift
import RegularSampling.Machine.RM.Arith0

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-- Stack symbols. -/
inductive Sym
  | b0 | b1 | sep
  deriving DecidableEq, Repr

namespace Sym

/-- The base-4 digit of a symbol. -/
def code : Sym → ℕ
  | b0 => 2
  | b1 => 3
  | sep => 1

/-- Bit 0 of the digit. -/
def lo : Sym → Bool
  | b0 => false
  | b1 => true
  | sep => true

/-- Bit 1 of the digit. -/
def hi : Sym → Bool
  | b0 => true
  | b1 => true
  | sep => false

/-- The symbol of a nonzero digit. -/
def ofDigit (d : ℕ) : Sym := if d = 1 then sep else if d = 2 then b0 else b1

theorem ofDigit_code (s : Sym) : ofDigit s.code = s := by cases s <;> rfl

theorem code_pos (s : Sym) : 0 < s.code := by cases s <;> decide

theorem code_lt (s : Sym) : s.code < 4 := by cases s <;> decide

theorem code_eq (s : Sym) : s.code = 2 * s.hi.toNat + s.lo.toNat := by cases s <;> rfl

/-- The top symbol from the two low bits of a register (`none` for the empty stack). -/
def ofBits : Bool → Bool → Option Sym
  | false, false => none
  | true, false => some sep
  | false, true => some b0
  | true, true => some b1

theorem ofBits_lo_hi (s : Sym) : ofBits s.lo s.hi = some s := by cases s <;> rfl

/-- The bit of a bit symbol. -/
def ofBool (b : Bool) : Sym := if b then b1 else b0

end Sym

/-- The number of a stack. -/
def symEnc : List Sym → ℕ
  | [] => 0
  | s :: l => s.code + 4 * symEnc l

/-- The stack of a number. -/
def symDec (x : ℕ) : List Sym :=
  if h : x = 0 then [] else Sym.ofDigit (x % 4) :: symDec (x / 4)
termination_by x
decreasing_by omega

theorem symEnc_cons (s : Sym) (l : List Sym) : symEnc (s :: l) = s.code + 4 * symEnc l := rfl

theorem symEnc_mod (s : Sym) (l : List Sym) : symEnc (s :: l) % 4 = s.code := by
  rw [symEnc_cons]; have := s.code_lt; omega

theorem symEnc_div (s : Sym) (l : List Sym) : symEnc (s :: l) / 4 = symEnc l := by
  rw [symEnc_cons]; have := s.code_lt; omega

theorem symEnc_ne (s : Sym) (l : List Sym) : symEnc (s :: l) ≠ 0 := by
  rw [symEnc_cons]; have := s.code_pos; omega

theorem symDec_zero : symDec 0 = [] := by rw [symDec]; simp

theorem symDec_pos {x : ℕ} (h : x ≠ 0) : symDec x = Sym.ofDigit (x % 4) :: symDec (x / 4) := by
  rw [symDec, dif_neg h]

theorem symDec_enc : ∀ l : List Sym, symDec (symEnc l) = l
  | [] => symDec_zero
  | s :: l => by rw [symDec_pos (symEnc_ne s l), symEnc_mod, symEnc_div, Sym.ofDigit_code, symDec_enc l]

/-- `symDec (x / 4)` is the tail. -/
theorem symDec_div4 (x : ℕ) : symDec (x / 4) = (symDec x).tail := by
  by_cases h : x = 0
  · subst h; simp [symDec_zero]
  · rw [symDec_pos h]; rfl

theorem symEnc_lt (l : List Sym) : symEnc l < 4 ^ l.length := by
  induction l with
  | nil => simp [symEnc]
  | cons s l ih =>
    rw [symEnc_cons, List.length_cons, pow_succ]
    have := s.code_lt
    omega

theorem size_symEnc (l : List Sym) : Nat.size (symEnc l) ≤ 2 * l.length :=
  size_lt_pow (by rw [pow_mul]; exact symEnc_lt l)

/-! ### The abstraction -/

/-- Symbol-stack states. -/
abbrev Stk (r : ℕ) := Fin r → List Sym

/-- Decoding the registers. -/
def sdec {r : ℕ} (v : Regs r) : Stk r := fun i => symDec (v i)

/-- Every register is the number of a stack. -/
def SVal {r : ℕ} (v : Regs r) : Prop := ∀ i, symEnc (symDec (v i)) = v i

/-- The longest stack. -/
def maxLen {r : ℕ} (s : Stk r) : ℕ := Finset.univ.sup fun i => (s i).length

theorem len_le_maxLen {r : ℕ} (s : Stk r) (i : Fin r) : (s i).length ≤ maxLen s :=
  Finset.le_sup (f := fun i => (s i).length) (Finset.mem_univ i)

/-- The cost bound of one stack primitive. -/
def lsK {r : ℕ} (s : Stk r) : ℕ := 4 * skW (2 * maxLen s + 4)

variable {r : ℕ}

theorem wd_le_maxLen {v : Regs r} (hv : SVal v) : wd v ≤ 2 * maxLen (sdec v) :=
  wd_le_of _ _ fun i => by
    rw [← hv i]
    exact (size_symEnc _).trans (Nat.mul_le_mul_left 2 (len_le_maxLen (sdec v) i))

theorem sdec_update (v : Regs r) (i : Fin r) (x : ℕ) :
    sdec (Function.update v i x) = Function.update (sdec v) i (symDec x) := by
  funext j
  by_cases h : j = i
  · subst h; simp [sdec]
  · simp [sdec, h]

theorem sval_update {v : Regs r} (hv : SVal v) (i : Fin r) (l : List Sym) : SVal (Function.update v i (symEnc l)) := by
  intro j
  by_cases h : j = i
  · subst h; simp [symDec_enc]
  · simp only [Function.update_of_ne h]; exact hv j

theorem size_le_succ (x : ℕ) (b : ℕ) (hb : b < 2) : Nat.size (2 * x + b) ≤ Nat.size x + 1 :=
  size_lt_pow (by have := lt_pow_size x; rw [pow_succ]; omega)

/-- The code of the stack-file. -/
abbrev SCode (r : ℕ) := ACode (fun cs => sdec (regs (r := r) cs)) (fun cs => NF cs ∧ SVal (regs (r := r) cs))

/-! ### Push -/

/-- Two left shifts appending bits `a` then `b`. -/
def shl2 (i : Fin r) (a b : Bool) : ACode regs (NF (r := r)) :=
  .seq (.op _ _ (shlI i a)) (.op _ _ (shlI i b))

theorem shl2_det (i : Fin r) (a b : Bool) :
    DetA (shl2 i a b) (fun v => Function.update v i (4 * v i + (2 * a.toNat + b.toNat)))
      fun v => (stepK v : ℝ≥0∞) + stepK (Function.update v i (2 * v i + a.toNat)) := by
  have h := (DetA.op _ _ (shlI i a)).seq (DetA.op _ _ (shlI i b))
  refine DetA.congr h (fun v => ?_) (fun v => le_rfl)
  simp only [Function.update_self, Function.update_idem]
  congr 1
  ring

theorem shl2_cost {v : Regs r} (hv : SVal v) (a : Bool) :
    (stepK v : ℝ≥0∞) + stepK (Function.update v i (2 * v i + a.toNat)) ≤ (lsK (sdec v) : ℝ≥0∞) := by
  have h1 := wd_le_maxLen hv
  have h2 : wd (Function.update v i (2 * v i + a.toNat)) ≤ 2 * maxLen (sdec v) + 4 := by
    refine (wd_update_le _ _ _).trans (max_le (by omega) ?_)
    refine (size_le_succ _ _ (by cases a <;> decide)).trans ?_
    have := size_le_wd v i
    omega
  have e1 := stepK_le (W := 2 * maxLen (sdec v) + 4) (h1.trans (by omega))
  have e2 := stepK_le h2
  have : stepK v + stepK (Function.update v i (2 * v i + a.toNat)) ≤ lsK (sdec v) := by
    unfold lsK; omega
  exact_mod_cast this

/-- **Push** a symbol. -/
def pushI (i : Fin r) (s : Sym) : OpImpl (fun cs => sdec (regs (r := r) cs)) (fun cs => NF cs ∧ SVal (regs cs))
    (fun t => Function.update t i (s :: t i)) lsK :=
  ACode.liftOp (shl2 i s.hi s.lo) sdec SVal _ _ lsK
    (fun v hv => ⟨(shl2_det i s.hi s.lo v).1, (shl2_det i s.hi s.lo v).2.trans (shl2_cost hv _)⟩)
    (fun v hv => by
      have e : 4 * v i + (2 * s.hi.toNat + s.lo.toNat) = symEnc (s :: symDec (v i)) := by
        rw [symEnc_cons, hv i, Sym.code_eq]; ring
      rw [e]; exact sval_update hv i _)
    (fun v hv => by
      have e : 4 * v i + (2 * s.hi.toNat + s.lo.toNat) = symEnc (s :: symDec (v i)) := by
        rw [symEnc_cons, hv i, Sym.code_eq]; ring
      rw [e, sdec_update, symDec_enc]; rfl)

/-! ### Pop -/

/-- Two right shifts. -/
def shr2 (i : Fin r) : ACode regs (NF (r := r)) := .seq (.op _ _ (shrI i)) (.op _ _ (shrI i))

theorem shr2_det (i : Fin r) :
    DetA (shr2 i) (fun v => Function.update v i (v i / 4))
      fun v => (stepK v : ℝ≥0∞) + stepK (Function.update v i (v i / 2)) := by
  have h := (DetA.op _ _ (shrI i)).seq (DetA.op _ _ (shrI i))
  refine DetA.congr h (fun v => ?_) (fun v => le_rfl)
  simp only [Function.update_self, Function.update_idem, Nat.div_div_eq_div_mul]

theorem shr2_cost {v : Regs r} (hv : SVal v) (i : Fin r) :
    (stepK v : ℝ≥0∞) + stepK (Function.update v i (v i / 2)) ≤ (lsK (sdec v) : ℝ≥0∞) := by
  have h1 := wd_le_maxLen hv
  have h2 : wd (Function.update v i (v i / 2)) ≤ 2 * maxLen (sdec v) + 4 := by
    refine (wd_update_le _ _ _).trans (max_le (by omega) ?_)
    have := size_le_wd v i
    have : Nat.size (v i / 2) ≤ Nat.size (v i) := Nat.size_le_size (Nat.div_le_self _ _)
    omega
  have e1 := stepK_le (W := 2 * maxLen (sdec v) + 4) (h1.trans (by omega))
  have e2 := stepK_le h2
  have : stepK v + stepK (Function.update v i (v i / 2)) ≤ lsK (sdec v) := by unfold lsK; omega
  exact_mod_cast this

/-- **Pop** (the tail; the empty stack stays empty). -/
def popI (i : Fin r) : OpImpl (fun cs => sdec (regs (r := r) cs)) (fun cs => NF cs ∧ SVal (regs cs))
    (fun t => Function.update t i (t i).tail) lsK :=
  ACode.liftOp (shr2 i) sdec SVal _ _ lsK
    (fun v hv => ⟨(shr2_det i v).1, (shr2_det i v).2.trans (shr2_cost hv i)⟩)
    (fun v hv => by
      have e : v i / 4 = symEnc (symDec (v i)).tail := by
        have h := hv i
        rcases hl : symDec (v i) with _ | ⟨s, l⟩
        · rw [hl] at h; simp only [symEnc] at h; rw [← h]; rfl
        · rw [hl] at h; rw [← h, symEnc_div]; rfl
      rw [e]; exact sval_update hv i _)
    (fun v hv => by rw [sdec_update, symDec_div4]; rfl)

/-! ### Coin push -/

/-- A left shift appending `1`, then a coin. -/
def coin2 (i : Fin r) : ACode regs (NF (r := r)) := .seq (.op _ _ (shlI i true)) (.rnd _ _ (coinI i))

/-- **Coin push**: push `1` or `0` with probability ½ each. -/
def coinPushI (i : Fin r) : RndImpl (fun cs => sdec (regs (r := r) cs)) (fun cs => NF cs ∧ SVal (regs cs))
    (fun b t => Function.update t i (Sym.ofBool b :: t i)) lsK :=
  ACode.liftRnd (coin2 i) sdec SVal (fun b v => Function.update v i (4 * v i + 2 + b.toNat)) _ lsK
    (fun v hv => by
      have hF : ∀ b : Bool, Function.update (Function.update v i (2 * v i + (true : Bool).toNat)) i
          (2 * (Function.update v i (2 * v i + (true : Bool).toNat)) i + b.toNat) =
            Function.update v i (4 * v i + 2 + b.toNat) := fun b => by
        simp only [Function.update_self, Function.update_idem, Bool.toNat_true]; congr 1; ring
      refine ⟨fun G => ?_, ?_⟩
      · simp only [coin2, ACode.aden]
        rw [tsum_bind, tsum_work, tsum_rpure, tsum_work, tsum_coin, tsum_rpure, tsum_rpure, hF, hF]
      · simp only [coin2, ACode.aden]
        rw [cost_bind, ACode.cost_bind_work0, cost_pure, add_zero, tsum_work, tsum_rpure,
          ACode.cost_bind_work0, cost_bind, cost_coin, tsum_fintype, Fintype.sum_bool]
        simp only [cost_pure, mul_zero, add_zero]
        have h1 := wd_le_maxLen hv
        have h2 : wd (Function.update v i (2 * v i + (true : Bool).toNat)) ≤ 2 * maxLen (sdec v) + 2 := by
          refine (wd_update_le _ _ _).trans (max_le (by omega) ?_)
          refine (size_le_succ _ _ (by decide)).trans ?_
          have := size_le_wd v i
          omega
        have e1 := stepK_le (W := 2 * maxLen (sdec v) + 4) (h1.trans (by omega))
        have e2 := coinK_le (W := 2 * maxLen (sdec v) + 4) (h2.trans (by omega))
        have : stepK v + coinK (Function.update v i (2 * v i + (true : Bool).toNat)) + 1 ≤ lsK (sdec v) := by
          unfold lsK; have := skW_mono (show 0 ≤ 2 * maxLen (sdec v) + 4 by omega); unfold skW at *; omega
        calc (stepK v : ℝ≥0∞) + (coinK (Function.update v i (2 * v i + (true : Bool).toNat)) + 1)
            = ((stepK v + coinK (Function.update v i (2 * v i + (true : Bool).toNat)) + 1 : ℕ) : ℝ≥0∞) := by
              push_cast; ring
          _ ≤ _ := by exact_mod_cast this)
    (fun v b hv => by
      have e : 4 * v i + 2 + b.toNat = symEnc (Sym.ofBool b :: symDec (v i)) := by
        rw [symEnc_cons, hv i]; cases b <;> simp [Sym.ofBool, Sym.code] <;> ring
      rw [e]; exact sval_update hv i _)
    (fun v b hv => by
      have e : 4 * v i + 2 + b.toNat = symEnc (Sym.ofBool b :: symDec (v i)) := by
        rw [symEnc_cons, hv i]; cases b <;> simp [Sym.ofBool, Sym.code] <;> ring
      rw [e, sdec_update, symDec_enc]; rfl)

/-! ### Tests on the top symbol -/

/-- Reads bits 0 and 1 of register `i` into the state: `0` before any column, `1 + b₀` after one column,
`3 + b₀ + 2 b₁` after two (then fixed). -/
def low2Test (i : Fin r) : ColOp r where
  start := (zcol, 0)
  tr q c := if q.2 = 0 then (zcol, if c i then 2 else 1)
    else if q.2 = 1 then (zcol, if c i then 5 else 3)
    else if q.2 = 2 then (zcol, if c i then 6 else 4) else q
  emit _ c := [c]
  fin _ := []

/-- The two low bits from the state of `low2Test`. -/
def low2Bits (q : OpSt r) : Bool × Bool :=
  if q.2 = 2 then (true, false) else if q.2 = 4 then (true, false) else if q.2 = 5 then (false, true)
  else if q.2 = 6 then (true, true) else (false, false)

theorem low2Test_out (i : Fin r) : ∀ (cs : List (Col r)) (q : OpSt r), (low2Test i).out q cs = cs
  | [], q => rfl
  | c :: cs, q => by
    simp only [ColOp.out, low2Test, List.singleton_append]; exact congrArg _ (low2Test_out i cs _)

theorem low2Test_run_fixed (i : Fin r) : ∀ (cs : List (Col r)) (q : OpSt r), 3 ≤ q.2.val → (low2Test i).run q cs = q
  | [], q, _ => rfl
  | c :: cs, q, h => by
    rw [ColOp.run]
    have : (low2Test i).tr q c = q := by
      have h0 : q.2 ≠ 0 := fun e => by rw [e] at h; simp at h
      have h1 : q.2 ≠ 1 := fun e => by rw [e] at h; simp at h
      have h2 : q.2 ≠ 2 := fun e => by rw [e] at h; simp at h
      simp [low2Test, h0, h1, h2]
    rw [this, low2Test_run_fixed i cs q h]

theorem low2Bits_final (i : Fin r) (cs : List (Col r)) :
    low2Bits ((low2Test i).final cs) = (decide (val cs i % 2 = 1), decide (val cs i / 2 % 2 = 1)) := by
  rcases cs with _ | ⟨c, _ | ⟨c', cs⟩⟩
  · simp [ColOp.final, ColOp.run, low2Bits, low2Test]
  · simp only [ColOp.final, ColOp.run, val_cons, val_nil]
    cases hc : c i <;> simp [low2Test, low2Bits, hc]
  · rw [ColOp.final, ColOp.run, ColOp.run]
    have e1 : (low2Test i).tr (low2Test i).start c = (zcol, if c i then 2 else 1) := by simp [low2Test]
    rw [e1]
    have e2 : ∀ b : Bool, (low2Test i).tr (zcol, if b then 2 else 1) c' =
        (zcol, if b then (if c' i then 6 else 4) else (if c' i then 5 else 3)) := by
      intro b; cases b <;> simp [low2Test]
    rw [e2, low2Test_run_fixed i cs _ (by cases c i <;> cases c' i <;> simp), val_cons, val_cons]
    cases c i <;> cases c' i <;> simp [low2Bits] <;> omega

/-- The top symbol of a valid register from its two low bits. -/
theorem head_sdec {v : Regs r} (hv : SVal v) (i : Fin r) :
    (sdec v i).head? = Sym.ofBits (decide (v i % 2 = 1)) (decide (v i / 2 % 2 = 1)) := by
  rw [← hv i]
  simp only [sdec, symDec_enc]
  rcases symDec (v i) with _ | ⟨s, l⟩
  · simp [symEnc, Sym.ofBits]
  · simp only [List.head?_cons]
    rw [symEnc_cons]
    have hm : (s.code + 4 * symEnc l) % 2 = s.lo.toNat := by rw [Sym.code_eq]; cases s.lo <;> cases s.hi <;> simp <;> omega
    have hd : (s.code + 4 * symEnc l) / 2 % 2 = s.hi.toNat := by
      rw [Sym.code_eq]; cases s.lo <;> cases s.hi <;> simp <;> omega
    rw [hm, hd]
    cases s <;> rfl

/-- **Test on the top symbol** of stack `i` (`none` if it is empty). -/
def topT (i : Fin r) (k : Option Sym → Bool) :
    TestImpl (fun cs => sdec (regs (r := r) cs)) (fun cs => NF cs ∧ SVal (regs cs)) (fun t => k (t i).head?) lsK :=
  (testImpl (low2Test i) (fun q => k (Sym.ofBits (low2Bits q).1 (low2Bits q).2))
      (fun v => k (Sym.ofBits (decide (v i % 2 = 1)) (decide (v i / 2 % 2 = 1))))
      (fun cs => low2Test_out i cs _) (fun cs => by rw [low2Bits_final]; rfl)).lift sdec SVal _ lsK
    (fun v hv => by rw [head_sdec hv]) (fun v hv => by
      have h1 := wd_le_maxLen hv
      have := testK_le (W := 2 * maxLen (sdec v) + 4) (h1.trans (by omega))
      unfold lsK; omega)

end

end RM

end RegularSampling
