/-
  M5, layer F1: the step of a register machine (`RM/Core.lean`) as the concatenation of two subsequential
  transducers on bits. Pass 1 emits the new header (it needs the whole input to know the next program counter),
  pass 2 the new columns. Both first read a fixed-length prefix (coin, flag, marker, program counter), then either
  group the remaining bits into columns and run the instruction's column transducer, or, on a raw input, emit one
  column per input bit.
-/
import RegularSampling.Machine.RM.Core
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.TransduceOutput
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.Concatenate
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.Id

namespace RegularSampling

namespace RM

open Cslib.Automata

variable {r P : ℕ}

/-- Reading the prefix: the bits read so far. -/
abbrev PreSt (P : ℕ) := {l : List Bool // l.length < P + 4}

instance (P : ℕ) : Finite (PreSt P) := (List.finite_length_lt Bool (P + 4)).to_subtype

/-- Running an instruction: program counter, coin, position in the current column, the column buffer and the
state of the column transducer. -/
abbrev RunSt (r P : ℕ) := Fin (2 ^ P) × Bool × Fin r × Col r × OpSt r

/-- The states of a pass: prefix, run, or raw. -/
abbrev PSt (r P : ℕ) := PreSt P ⊕ RunSt r P ⊕ Unit

/-- The marker `false, false` at positions 2 and 3 (after the coin and the flag) of an encoded configuration. -/
def marker (l : List Bool) : Bool := l[2]? == some false && l[3]? == some false

/-- The start of the run phase of the instruction at `pc` with coin `b`. -/
def runStart (p : Prog r P) (pc : Fin (2 ^ P)) (b : Bool) : RunSt r P :=
  (pc, b, ⟨0, p.pos⟩, fun _ => false,
    match p.code pc with
    | .step s => (s.op b).start
    | .halt _ => (fun _ => false, 0))

/-- The state after the full prefix `l`. -/
def dispatch (p : Prog r P) (l : List Bool) : PSt r P :=
  if marker l then .inr (.inl (runStart p (pcOf P (l.drop 4)) (l.headD false))) else .inr (.inr ())

/-- The output on the full prefix `l`: on a raw input, pass 2 emits the columns of the input bits read so far. -/
def dispatchEmit (which : Bool) (l : List Bool) : List Bool :=
  if marker l then [] else if which then flatten ((l.drop 2).map (rawCol (r := r))) else []

/-- The state after a completed column `c` in the run phase. -/
def colNext (p : Prog r P) (pc : Fin (2 ^ P)) (b : Bool) (q : OpSt r) (c : Col r) : OpSt r :=
  match p.code pc with
  | .step s => (s.op b).tr q c
  | .halt _ => q

/-- The output on a completed column `c` in the run phase. -/
def colEmit (p : Prog r P) (which : Bool) (pc : Fin (2 ^ P)) (b : Bool) (q : OpSt r) (c : Col r) : List Bool :=
  match p.code pc with
  | .step s => if which then flatten ((s.op b).emit q c) else []
  | .halt o => if which then [c o] else []

/-- One transition of a pass, with its output. -/
def stepP (p : Prog r P) (which : Bool) : PSt r P → Bool → PSt r P × List Bool
  | .inl acc, a =>
    if h : acc.1.length + 1 = P + 4 then (dispatch p (acc.1 ++ [a]), dispatchEmit (r := r) which (acc.1 ++ [a]))
    else (.inl ⟨acc.1 ++ [a], by have := acc.2; simp only [List.length_append, List.length_singleton]; omega⟩, [])
  | .inr (.inl (pc, b, j, buf, q)), a =>
    if h : j.val + 1 < r then (.inr (.inl (pc, b, ⟨j.val + 1, h⟩, Function.update buf j a, q)), [])
    else (.inr (.inl (pc, b, ⟨0, p.pos⟩, Function.update buf j a, colNext p pc b q (Function.update buf j a))),
      colEmit p which pc b q (Function.update buf j a))
  | .inr (.inr ()), a => (.inr (.inr ()), if which then colBits (rawCol (r := r) a) else [])

/-- The final output of a pass. -/
def finP (p : Prog r P) (which : Bool) : PSt r P → List Bool
  | .inl acc => if which then flatten ((acc.1.drop 2).map (rawCol (r := r))) else header P 0
  | .inr (.inl (pc, b, _, _, q)) =>
    match p.code pc with
    | .step s => if which then flatten ((s.op b).fin q) else header P (s.next b q)
    | .halt _ => if which then [] else [true]
  | .inr (.inr ()) => if which then [] else header P 0

/-- Pass 1 (`which = false`, the header) or pass 2 (`which = true`, the columns). -/
def passT (p : Prog r P) (which : Bool) : SubsequentialTransducer (PSt r P) Bool Bool where
  tr q a := (stepP p which q a).1
  start := .inl ⟨[], by simp⟩
  emit q a := (stepP p which q a).2
  finalOut q := finP p which q

theorem evalFrom_cons (p : Prog r P) (which : Bool) (q : PSt r P) (a : Bool) (w : List Bool) :
    (passT p which).evalFrom q (a :: w) =
      (stepP p which q a).2 ++ (passT p which).evalFrom (stepP p which q a).1 w := rfl

theorem evalFrom_nil (p : Prog r P) (which : Bool) (q : PSt r P) :
    (passT p which).evalFrom q [] = finP p which q := rfl

/-- Reading part of the prefix. -/
theorem evalFrom_pre (p : Prog r P) (which : Bool) : ∀ (l : List Bool) (acc : PreSt P)
    (h : acc.1.length + l.length < P + 4) (rest : List Bool),
    (passT p which).evalFrom (.inl acc) (l ++ rest) =
      (passT p which).evalFrom (.inl ⟨acc.1 ++ l, by simp only [List.length_append]; omega⟩) rest
  | [], acc, h, rest => by simp
  | a :: l, acc, h, rest => by
    rw [List.cons_append, evalFrom_cons]
    have h1 : ¬ acc.1.length + 1 = P + 4 := by simp only [List.length_cons] at h; omega
    simp only [stepP, dif_neg h1, List.nil_append]
    have h2 : (acc.1 ++ [a]).length + l.length < P + 4 := by
      simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢; omega
    have h3 : (acc.1 ++ [a]).length < P + 4 := by
      simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢; omega
    rw [evalFrom_pre p which l ⟨acc.1 ++ [a], h3⟩ h2 rest]
    congr 3
    simp

/-- Reading the full prefix. -/
theorem evalFrom_prefix (p : Prog r P) (which : Bool) (l rest : List Bool) (hl : l.length = P + 4) :
    (passT p which).eval (l ++ rest) = dispatchEmit (r := r) which l ++ (passT p which).evalFrom (dispatch p l) rest := by
  obtain ⟨l', a, rfl⟩ : ∃ l' a, l = l' ++ [a] := by
    rcases List.eq_nil_or_concat l with h | ⟨l', a, h⟩
    · subst h; simp at hl
    · exact ⟨l', a, by rw [h, List.concat_eq_append]⟩
  simp only [List.length_append, List.length_singleton] at hl
  rw [SubsequentialTransducer.eval, List.append_assoc]
  change (passT p which).evalFrom (.inl ⟨[], by simp⟩) (l' ++ ([a] ++ rest)) = _
  rw [evalFrom_pre p which l' _ (by simp; omega)]
  simp only [List.nil_append, List.singleton_append, evalFrom_cons, stepP]
  rw [dif_pos (by simpa using hl)]

/-- Reading the rest of a column from position `j`. -/
theorem evalFrom_col (p : Prog r P) (which : Bool) (pc : Fin (2 ^ P)) (b : Bool) (q : OpSt r) (c : Col r)
    (rest : List Bool) : ∀ (k j : ℕ) (hjk : j + k + 1 = r) (buf : Col r),
    (passT p which).evalFrom (.inr (.inl (pc, b, ⟨j, by omega⟩, buf, q))) ((List.ofFn c).drop j ++ rest) =
      colEmit p which pc b q (fun i => if i.val < j then buf i else c i) ++
        (passT p which).evalFrom (.inr (.inl (pc, b, ⟨0, p.pos⟩, fun i => if i.val < j then buf i else c i,
          colNext p pc b q (fun i => if i.val < j then buf i else c i)))) rest
  | 0, j, hjk, buf => by
    have hj : j < (List.ofFn c).length := by simp; omega
    rw [List.drop_eq_getElem_cons hj, List.cons_append, evalFrom_cons]
    have hdrop : (List.ofFn c).drop (j + 1) = [] := List.drop_eq_nil_of_le (by simp; omega)
    have hbuf : Function.update buf ⟨j, by omega⟩ (List.ofFn c)[j] = fun i => if i.val < j then buf i else c i := by
      funext i
      by_cases hi : i = ⟨j, by omega⟩
      · subst hi; simp
      · rw [Function.update_of_ne hi, if_pos]
        have : i.val ≠ j := fun h => hi (Fin.ext h)
        omega
    simp only [stepP, dif_neg (show ¬ j + 1 < r by omega), hdrop, List.nil_append, hbuf]
  | k + 1, j, hjk, buf => by
    have hj : j < (List.ofFn c).length := by simp; omega
    rw [List.drop_eq_getElem_cons hj, List.cons_append, evalFrom_cons]
    simp only [stepP, dif_pos (show j + 1 < r by omega), List.nil_append]
    rw [evalFrom_col p which pc b q c rest k (j + 1) (by omega)]
    have hbuf : (fun i : Fin r => if i.val < j + 1 then Function.update buf ⟨j, by omega⟩ (List.ofFn c)[j] i else c i) =
        fun i => if i.val < j then buf i else c i := by
      funext i
      by_cases hi : i = ⟨j, by omega⟩
      · subst hi; simp
      · rw [Function.update_of_ne hi]
        have : i.val ≠ j := fun h => hi (Fin.ext h)
        by_cases h1 : i.val < j
        · rw [if_pos (by omega), if_pos h1]
        · rw [if_neg (by omega), if_neg h1]
    rw [hbuf]

/-- The output of the run phase on the columns `cols`. -/
def runOut (p : Prog r P) (which : Bool) (pc : Fin (2 ^ P)) (b : Bool) (q : OpSt r) (cols : List (Col r)) :
    List Bool :=
  match p.code pc with
  | .step s => if which then flatten ((s.op b).out q cols) else header P (s.next b ((s.op b).run q cols))
  | .halt o => if which then cols.map (· o) else [true]

theorem evalFrom_cols (p : Prog r P) (which : Bool) (pc : Fin (2 ^ P)) (b : Bool) :
    ∀ (cols : List (Col r)) (q : OpSt r) (buf : Col r),
    (passT p which).evalFrom (.inr (.inl (pc, b, ⟨0, p.pos⟩, buf, q))) (flatten cols) = runOut p which pc b q cols
  | [], q, buf => by
    rw [flatten, List.flatMap_nil, evalFrom_nil]
    unfold finP runOut
    cases hcode : p.code pc <;> simp [hcode, ColOp.out, ColOp.run]
  | c :: cs, q, buf => by
    have e : flatten (c :: cs) = (List.ofFn c).drop 0 ++ flatten cs := by simp [flatten, colBits]
    rw [e, evalFrom_col p which pc b q c _ (r - 1) 0 (by have := p.pos; omega)]
    have hc : (fun i : Fin r => if i.val < 0 then buf i else c i) = c := by funext i; simp
    rw [hc, evalFrom_cols p which pc b cs]
    unfold runOut colEmit colNext
    cases hcode : p.code pc with
    | step s =>
      simp only [ColOp.out, ColOp.run]
      cases which <;> simp [flatten]
    | halt o => cases which <;> simp

theorem marker_header (b : Bool) (P : ℕ) (pc : Fin (2 ^ P)) (rest : List Bool) :
    marker (b :: header P pc ++ rest) = true := by simp [marker, header]

/-- **A pass on an encoded configuration.** -/
theorem pass_enc (p : Prog r P) (which : Bool) (b : Bool) (c : Cfg r P) :
    (passT p which).eval (b :: c.enc) =
      runOut p which c.pc b (match p.code c.pc with
        | .step s => (s.op b).start
        | .halt _ => (fun _ => false, 0)) c.cols := by
  have e : b :: c.enc = (b :: header P c.pc) ++ flatten c.cols := by simp [Cfg.enc]
  rw [e, evalFrom_prefix p which _ _ (by simp [header, pcBits])]
  have hm : marker (b :: header P c.pc) = true := by simpa using marker_header b P c.pc []
  have hd : dispatch p (b :: header P c.pc) = .inr (.inl (runStart p c.pc b)) := by
    simp only [dispatch, hm, if_true]
    congr
    simp [header, pcOf_pcBits]
  rw [hd, dispatchEmit, if_pos hm, List.nil_append, runStart, evalFrom_cols]

/-- Raw mode copies every bit into a column. -/
theorem evalFrom_raw (p : Prog r P) (which : Bool) : ∀ rest : List Bool,
    (passT p which).evalFrom (.inr (.inr ())) rest =
      if which then flatten (rest.map (rawCol (r := r))) else header P 0
  | [] => by cases which <;> rfl
  | a :: rest => by
    rw [evalFrom_cons]
    simp only [stepP]
    rw [evalFrom_raw p which rest]
    cases which <;> simp [flatten]

/-- **A pass on a raw input.** -/
theorem pass_raw (p : Prog r P) (which : Bool) (b : Bool) (x : List Bool) (hx : marker (b :: false :: x) = false) :
    (passT p which).eval (b :: false :: x) = if which then flatten (x.map (rawCol (r := r))) else header P 0 := by
  by_cases hlen : (b :: false :: x).length < P + 4
  · have := evalFrom_pre p which (b :: false :: x) ⟨[], by simp⟩ (by simpa using hlen) []
    rw [List.append_nil] at this
    rw [SubsequentialTransducer.eval, show (passT p which).start = .inl ⟨[], by simp⟩ from rfl, this,
      evalFrom_nil]
    simp [finP]
  · have e : b :: false :: x = (b :: false :: x).take (P + 4) ++ (b :: false :: x).drop (P + 4) :=
      (List.take_append_drop _ _).symm
    rw [e, evalFrom_prefix p which _ _ (by simp only [List.length_take]; omega)]
    have hm : marker ((b :: false :: x).take (P + 4)) = marker (b :: false :: x) := by
      simp only [marker]
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
    rw [hx] at hm
    simp only [dispatch, dispatchEmit, hm, Bool.false_eq_true, if_false]
    rw [evalFrom_raw]
    cases which
    · simp
    · simp only [if_true]
      have hx' : List.drop 2 (List.take (P + 4) (b :: false :: x)) ++ List.drop (P + 4) (b :: false :: x) = x := by
        simp
      rw [flatten, flatten, flatten, ← List.flatMap_append, ← List.map_append, hx']

end RM

end RegularSampling
