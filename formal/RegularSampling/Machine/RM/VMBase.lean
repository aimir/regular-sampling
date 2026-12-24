/-
  M5, layer LV: the value-stack machine. Eight symbol stacks; stack 0 holds a stack of bit-string items (each item's
  bits, top first, then `sep`), the other stacks are empty between operations. `VS = List (List Bool)` is the
  abstract state. Deterministic symbol-stack programs that act on canonical states as a function `f : VS → VS` become
  single VM operations (`vmOp`); tests read the first symbol of stack 0 (`vmTest`).
-/
import RegularSampling.Machine.RM.StackProg

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-- Value stacks: items are bit strings, the head is the top. -/
abbrev VS := List (List Bool)

/-- Bit symbols. -/
def isBit : Sym → Bool
  | .sep => false
  | _ => true

/-- The symbols of an item's bits. -/
def itemSyms (x : List Bool) : List Sym := x.map Sym.ofBool

/-- The symbols of a value stack. -/
def encVS : VS → List Sym
  | [] => []
  | x :: vs => itemSyms x ++ Sym.sep :: encVS vs

@[simp] theorem isBit_ofBool (b : Bool) : isBit (Sym.ofBool b) = true := by cases b <;> rfl

@[simp] theorem isBit_sep : isBit .sep = false := rfl

@[simp] theorem encVS_nil : encVS [] = [] := rfl

theorem encVS_cons (x : List Bool) (vs : VS) : encVS (x :: vs) = itemSyms x ++ Sym.sep :: encVS vs := rfl

@[simp] theorem length_itemSyms (x : List Bool) : (itemSyms x).length = x.length := by simp [itemSyms]

theorem encVS_append (us vs : VS) : encVS (us ++ vs) = encVS us ++ encVS vs := by
  induction us with
  | nil => rfl
  | cons x us ih => simp [encVS_cons, ih]

theorem takeWhile_item (x : List Bool) (l : List Sym) : (itemSyms x ++ Sym.sep :: l).takeWhile isBit = itemSyms x := by
  induction x with
  | nil => simp [itemSyms]
  | cons b x ih => simp only [itemSyms, List.map_cons, List.cons_append] at *; rw [List.takeWhile_cons_of_pos (by simp), ih]

theorem dropWhile_item (x : List Bool) (l : List Sym) :
    (itemSyms x ++ Sym.sep :: l).dropWhile isBit = Sym.sep :: l := by
  induction x with
  | nil => simp [itemSyms]
  | cons b x ih => simp only [itemSyms, List.map_cons, List.cons_append] at *; rw [List.dropWhile_cons_of_pos (by simp), ih]

theorem takeWhile_true (l : List Sym) : l.takeWhile (fun _ => true) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.takeWhile_cons_of_pos rfl, ih]

theorem dropWhile_true (l : List Sym) : l.dropWhile (fun _ => true) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.dropWhile_cons_of_pos rfl, ih]

/-- The first item of a value stack, as symbols with its separator, from the stack's symbols. -/
theorem takeWhile_encVS (vs : VS) : (encVS vs).takeWhile isBit = itemSyms (vs.headD []) := by
  cases vs with
  | nil => rfl
  | cons x vs => rw [encVS_cons, takeWhile_item]; rfl

theorem dropWhile_encVS (vs : VS) :
    (encVS vs).dropWhile isBit = if vs = [] then [] else Sym.sep :: encVS vs.tail := by
  cases vs with
  | nil => rfl
  | cons x vs => rw [encVS_cons, dropWhile_item]; simp

/-! ### Decoding -/

/-- Decoding with the bits of the current item (reversed). -/
def decAux : List Bool → List Sym → VS
  | _, [] => []
  | cur, .sep :: l => cur.reverse :: decAux [] l
  | cur, .b0 :: l => decAux (false :: cur) l
  | cur, .b1 :: l => decAux (true :: cur) l

/-- Decoding a value stack. -/
def decodeVS (l : List Sym) : VS := decAux [] l

theorem decAux_item (x : List Bool) : ∀ (cur : List Bool) (l : List Sym),
    decAux cur (itemSyms x ++ Sym.sep :: l) = (cur.reverse ++ x) :: decAux [] l := by
  induction x with
  | nil => intro cur l; simp [itemSyms, decAux]
  | cons b x ih =>
    intro cur l
    cases b
    · simp only [itemSyms, List.map_cons, List.cons_append, Sym.ofBool] at *
      simp only [Bool.false_eq_true, if_false, decAux]
      rw [ih]; simp
    · simp only [itemSyms, List.map_cons, List.cons_append, Sym.ofBool] at *
      simp only [if_true, decAux]
      rw [ih]; simp

theorem decode_enc (vs : VS) : decodeVS (encVS vs) = vs := by
  induction vs with
  | nil => rfl
  | cons x vs ih => rw [decodeVS, encVS_cons, decAux_item]; simp only [List.reverse_nil, List.nil_append]; rw [← decodeVS, ih]

/-! ### Canonical states -/

/-- The canonical state of a value stack. -/
def stOf (vs : VS) : Stk 8 := fun i => if i = 0 then encVS vs else []

/-- The abstraction. -/
def absV (s : Stk 8) : VS := decodeVS (s 0)

/-- The invariant: the state is canonical. -/
def VInv (s : Stk 8) : Prop := s = stOf (absV s)

/-- The size of a value stack (its number of symbols). -/
def vsize (vs : VS) : ℕ := (encVS vs).length

@[simp] theorem stOf_zero (vs : VS) : stOf vs 0 = encVS vs := rfl

theorem stOf_ne (vs : VS) (i : Fin 8) (h : i ≠ 0) : stOf vs i = [] := by simp [stOf, h]

theorem absV_stOf (vs : VS) : absV (stOf vs) = vs := by simp [absV, decode_enc]

theorem vinv_stOf (vs : VS) : VInv (stOf vs) := by rw [VInv, absV_stOf]

theorem tot_stOf (vs : VS) : tot (stOf vs) = vsize vs := by
  unfold tot vsize
  rw [Fin.sum_univ_eight]
  simp [stOf]

theorem vsize_cons (x : List Bool) (vs : VS) : vsize (x :: vs) = x.length + 1 + vsize vs := by
  simp [vsize, encVS_cons]; ring

/-! ### The VM layer -/

/-- The VM abstraction of the columns. -/
def VAbs (cs : List (Col 8)) : VS := absV (sdec (regs cs))

/-- The VM invariant of the columns. -/
def VInvC (cs : List (Col 8)) : Prop := (NF cs ∧ SVal (regs cs)) ∧ VInv (sdec (regs cs))

/-- VM programs. -/
abbrev VCode := ACode VAbs VInvC

/-- **A VM operation** from a deterministic symbol-stack program acting on canonical states as `f`. -/
def vmOp (A : SCode 8) (F : Stk 8 → Stk 8) (N : Stk 8 → ℕ) (h : DetN A F N) (f : VS → VS)
    (hf : ∀ vs, F (stOf vs) = stOf (f vs)) (κ : VS → ℕ)
    (hκ : ∀ vs, N (stOf vs) * U (vsize vs + N (stOf vs)) ≤ κ vs) : OpImpl VAbs VInvC f κ :=
  ACode.liftOp A absV VInv F f κ
    (fun s hs => by
      rw [hs]
      refine ⟨(h.1 _).1, (h.1 _).2.trans ?_⟩
      beta_reduce
      rw [absV_stOf, tot_stOf]; exact_mod_cast hκ _)
    (fun s hs => by rw [hs, hf]; exact vinv_stOf _)
    (fun s hs => by rw [hs, hf, absV_stOf, absV_stOf])

/-- The head of a value stack: `none` if empty, `some none` if the top item is empty, else its first bit. -/
def vhead : VS → Option (Option Bool)
  | [] => none
  | [] :: _ => some none
  | (b :: _) :: _ => some (some b)

/-- The head from the top symbol. -/
def symHead : Option Sym → Option (Option Bool)
  | none => none
  | some .sep => some none
  | some .b0 => some (some false)
  | some .b1 => some (some true)

theorem symHead_encVS (vs : VS) : symHead (encVS vs).head? = vhead vs := by
  rcases vs with _ | ⟨_ | ⟨b, x⟩, vs⟩
  · rfl
  · rfl
  · cases b <;> rfl

/-- **A VM test** on the head of the value stack. -/
def vmTest (k : Option (Option Bool) → Bool) : TestImpl VAbs VInvC (fun vs => k (vhead vs)) fun vs => U (vsize vs) :=
  (topT 0 fun o => k (symHead o)).lift absV VInv _ _
    (fun s hs => by rw [hs, absV_stOf, stOf_zero, symHead_encVS])
    (fun s hs => by rw [hs, absV_stOf]; have := lsK_le (stOf (absV s)); rwa [tot_stOf] at this)

/-! ### A no-op -/

/-- Push and pop on stack `k`: the identity. -/
def nopS (k : Fin 8) : SCode 8 := .seq (.op _ _ (pushI k .sep)) (.op _ _ (popI k))

theorem nopS_det (k : Fin 8) : DetN (nopS k) id fun _ => 2 := by
  have h := (DetN.push k .sep).seq (DetN.pop k)
  refine (DetN.congr h (fun s => ?_)).mono (fun _ => le_refl 2)
  simp

end

end RM

end RegularSampling
