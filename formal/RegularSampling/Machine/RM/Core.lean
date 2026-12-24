/-
  M5, layer F1: a register machine whose every step is a finite-state transduction.

  A configuration is a program counter `pc : Fin (2^P)` and a list of *columns* `cols : List (Col r)`; column `t`
  holds bit `t` of each of the `r` registers (least significant first), so register `i` has the value
  `val cols i = Σ_t [cols[t] i] 2^t` and all registers share the width `cols.length`. An instruction is either a
  *step* (a finite-state transducer `ColOp` on columns, possibly depending on the coin, and the next `pc` as a
  function of the coin and of the transducer's final state) or *halt* with an output register.

  The coin-machine encoding of a configuration is `false :: false :: false :: pcBits pc ++ flatten cols`. The raw
  initial state `false :: x` (an input `x` that does not start with `false, false`) is read as the configuration
  `pc = 0` with register `0` holding the bits of `x`.
-/
import RegularSampling.Machine.Bridge

namespace RegularSampling

namespace RM

/-- A column: one bit of each of the `r` registers. -/
abbrev Col (r : ℕ) := Fin r → Bool

/-- The bits of a column, register `0` first. -/
def colBits {r : ℕ} (c : Col r) : List Bool := List.ofFn c

/-- The bit string of a list of columns. -/
def flatten {r : ℕ} (cols : List (Col r)) : List Bool := cols.flatMap colBits

/-- The value of a little-endian bit string. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | a :: l => (if a then 1 else 0) + 2 * bitsVal l

/-- The value of register `i`. -/
def val {r : ℕ} (cols : List (Col r)) (i : Fin r) : ℕ := bitsVal (cols.map (· i))

/-- The finite state of a column transducer: a buffered column and a small counter. -/
abbrev OpSt (r : ℕ) := Col r × Fin 8

/-- A column transducer: a Mealy machine on columns with a final output. -/
structure ColOp (r : ℕ) where
  start : OpSt r
  tr : OpSt r → Col r → OpSt r
  emit : OpSt r → Col r → List (Col r)
  fin : OpSt r → List (Col r)

namespace ColOp

variable {r : ℕ}

/-- The state after reading a list of columns. -/
def run (o : ColOp r) : OpSt r → List (Col r) → OpSt r
  | q, [] => q
  | q, c :: cs => run o (o.tr q c) cs

/-- The output on a list of columns, including the final output. -/
def out (o : ColOp r) : OpSt r → List (Col r) → List (Col r)
  | q, [] => o.fin q
  | q, c :: cs => o.emit q c ++ out o (o.tr q c) cs

end ColOp

/-- A step instruction: a coin-dependent column transducer and the next program counter. -/
structure Step (r P : ℕ) where
  op : Bool → ColOp r
  next : Bool → OpSt r → Fin (2 ^ P)

/-- Instructions. -/
inductive Instr (r P : ℕ)
  | step (s : Step r P)
  | halt (o : Fin r)

/-- A program: `2^P` instructions on `r ≥ 1` registers. -/
structure Prog (r P : ℕ) where
  code : Fin (2 ^ P) → Instr r P
  pos : 0 < r

/-- A configuration. -/
structure Cfg (r P : ℕ) where
  pc : Fin (2 ^ P)
  cols : List (Col r)

/-- The bits of a program counter, least significant first. -/
def pcBits (P : ℕ) (pc : Fin (2 ^ P)) : List Bool := List.ofFn fun i : Fin P => pc.val.testBit i

/-- The program counter encoded by a bit string. -/
def pcOf (P : ℕ) (l : List Bool) : Fin (2 ^ P) := ⟨bitsVal l % 2 ^ P, Nat.mod_lt _ (by positivity)⟩

/-- The header of a running configuration. -/
def header (P : ℕ) (pc : Fin (2 ^ P)) : List Bool := false :: false :: false :: pcBits P pc

/-- The coin-machine encoding of a configuration. -/
def Cfg.enc {r P : ℕ} (c : Cfg r P) : List Bool := header P c.pc ++ flatten c.cols

/-- The column of a raw input bit: register `0` gets the bit. -/
def rawCol {r : ℕ} (a : Bool) : Col r := fun i => decide (i.val = 0) && a

/-- One register-machine step with coin `b`: the next configuration, or the output bits on halting. -/
def Prog.stepRM {r P : ℕ} (p : Prog r P) (c : Cfg r P) (b : Bool) : Cfg r P ⊕ List Bool :=
  match p.code c.pc with
  | .step s => .inl ⟨s.next b ((s.op b).run (s.op b).start c.cols), (s.op b).out (s.op b).start c.cols⟩
  | .halt o => .inr (c.cols.map (· o))

/-- The initial configuration on a raw input. -/
def initCfg {r P : ℕ} (x : List Bool) : Cfg r P := ⟨0, x.map rawCol⟩

theorem bitsVal_lt (l : List Bool) : bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsVal]
  | cons a l ih => simp only [bitsVal, List.length_cons, pow_succ]; split_ifs <;> omega

theorem bitsVal_ofFn_testBit (n : ℕ) : ∀ P : ℕ, bitsVal (List.ofFn fun i : Fin P => n.testBit i) = n % 2 ^ P
  | 0 => by simp [bitsVal, Nat.mod_one]
  | P + 1 => by
    rw [List.ofFn_succ, bitsVal]
    simp only [Fin.val_zero, Fin.val_succ]
    have h := bitsVal_ofFn_testBit (n / 2) P
    simp only [Nat.testBit_div_two] at h
    rw [h, pow_succ', Nat.mod_mul]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2 <;> simp [Nat.testBit_zero, h2]

theorem pcOf_pcBits (P : ℕ) (pc : Fin (2 ^ P)) : pcOf P (pcBits P pc) = pc := by
  ext
  simp only [pcOf, pcBits, bitsVal_ofFn_testBit, Nat.mod_mod]
  exact Nat.mod_eq_of_lt pc.isLt

end RM

end RegularSampling
