/-
  M5, layer LV: straight-line VM code. `Ins` names the primitives; a list of them runs as a sequence, with semantics
  the left fold of their actions (`runL`), one step each, in space `spL` (the largest space along the run). Closed
  forms for `roll`/`bury` on explicit stacks make such fragments evaluate by `simp`.
-/
import RegularSampling.Machine.RM.VMLib

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-! ### Closed forms of the stack shuffles -/

theorem padTake_cons (k : ℕ) (x : List Bool) (vs : VS) : padTake (k + 1) (x :: vs) = x :: padTake k vs := by
  simp [padTake, List.range_succ_eq_map, Function.comp_def]

theorem padTake_append (l t : VS) : padTake l.length (l ++ t) = l := by
  induction l with
  | nil => simp [padTake]
  | cons x l ih => rw [List.length_cons, List.cons_append, padTake_cons, ih]

theorem rollV_split (l : VS) (x : List Bool) (t : VS) : rollV l.length (l ++ x :: t) = x :: (l ++ t) := by
  unfold rollV
  rw [padTake_append]
  congr 1
  · induction l with
    | nil => rfl
    | cons y l ih => simpa using ih
  · congr 1
    induction l with
    | nil => rfl
    | cons y l ih => simpa using ih

theorem buryV_split (l : VS) (x : List Bool) (t : VS) : buryV l.length (x :: (l ++ t)) = l ++ x :: t := by
  unfold buryV
  simp only [List.tail_cons, List.headD_cons, padTake_append]
  congr 2
  induction l with
  | nil => rfl
  | cons y l ih => simpa using ih

@[simp] theorem rollV_one (a b : List Bool) (t : VS) : rollV 1 (a :: b :: t) = b :: a :: t := rollV_split [a] b t

@[simp] theorem rollV_two (a b c : List Bool) (t : VS) : rollV 2 (a :: b :: c :: t) = c :: a :: b :: t :=
  rollV_split [a, b] c t

@[simp] theorem rollV_three (a b c d : List Bool) (t : VS) : rollV 3 (a :: b :: c :: d :: t) = d :: a :: b :: c :: t :=
  rollV_split [a, b, c] d t

@[simp] theorem rollV_four (a b c d e : List Bool) (t : VS) :
    rollV 4 (a :: b :: c :: d :: e :: t) = e :: a :: b :: c :: d :: t := rollV_split [a, b, c, d] e t

@[simp] theorem buryV_one (a b : List Bool) (t : VS) : buryV 1 (a :: b :: t) = b :: a :: t := buryV_split [b] a t

@[simp] theorem buryV_two (a b c : List Bool) (t : VS) : buryV 2 (a :: b :: c :: t) = b :: c :: a :: t :=
  buryV_split [b, c] a t

@[simp] theorem buryV_three (a b c d : List Bool) (t : VS) : buryV 3 (a :: b :: c :: d :: t) = b :: c :: d :: a :: t :=
  buryV_split [b, c, d] a t

@[simp] theorem buryV_four (a b c d e : List Bool) (t : VS) :
    buryV 4 (a :: b :: c :: d :: e :: t) = b :: c :: d :: e :: a :: t := buryV_split [b, c, d, e] a t

@[simp] theorem rollV_five (a b c d e f : List Bool) (t : VS) :
    rollV 5 (a :: b :: c :: d :: e :: f :: t) = f :: a :: b :: c :: d :: e :: t := rollV_split [a, b, c, d, e] f t

@[simp] theorem buryV_five (a b c d e f : List Bool) (t : VS) :
    buryV 5 (a :: b :: c :: d :: e :: f :: t) = b :: c :: d :: e :: f :: a :: t := buryV_split [b, c, d, e, f] a t

@[simp] theorem rollV_six (a b c d e f g : List Bool) (t : VS) :
    rollV 6 (a :: b :: c :: d :: e :: f :: g :: t) = g :: a :: b :: c :: d :: e :: f :: t :=
  rollV_split [a, b, c, d, e, f] g t

@[simp] theorem buryV_six (a b c d e f g : List Bool) (t : VS) :
    buryV 6 (a :: b :: c :: d :: e :: f :: g :: t) = b :: c :: d :: e :: f :: g :: a :: t :=
  buryV_split [b, c, d, e, f, g] a t

@[simp] theorem dupV_cons (x : List Bool) (t : VS) : dupV (x :: t) = x :: x :: t := rfl

@[simp] theorem swapV_cons (x y : List Bool) (t : VS) : swapV (x :: y :: t) = y :: x :: t := rfl

@[simp] theorem appendV_cons (x y : List Bool) (t : VS) : appendV (x :: y :: t) = (x ++ y) :: t := rfl

@[simp] theorem consBV_cons (b : Bool) (x : List Bool) (t : VS) : consBV b (x :: t) = (b :: x) :: t := rfl

@[simp] theorem tailBV_cons (b : Bool) (x : List Bool) (t : VS) : tailBV ((b :: x) :: t) = x :: t := rfl

@[simp] theorem tailBV_nil (t : VS) : tailBV ([] :: t) = [] :: t := rfl

@[simp] theorem revV_cons (x : List Bool) (t : VS) : revV (x :: t) = x.reverse :: t := rfl

/-! ### Instructions -/

/-- The primitive instructions. -/
inductive Ins
  | push (c : List Bool)
  | drop
  | dup
  | swap
  | append
  | consB (b : Bool)
  | tailB
  | rev
  | roll (k : ℕ)
  | bury (k : ℕ)

namespace Ins

/-- The code of an instruction. -/
def code : Ins → VCode
  | push c => .op _ _ (pushItemI c)
  | drop => .op _ _ dropI
  | dup => .op _ _ dupI
  | swap => .op _ _ swapI
  | append => .op _ _ appendI
  | consB b => .op _ _ (consBI b)
  | tailB => .op _ _ tailBI
  | rev => .op _ _ revI
  | roll k => .op _ _ (rollI k)
  | bury k => .op _ _ (buryI k)

/-- The action of an instruction. -/
def sem : Ins → VS → VS
  | push c => fun vs => c :: vs
  | drop => List.tail
  | dup => dupV
  | swap => swapV
  | append => appendV
  | consB b => consBV b
  | tailB => tailBV
  | rev => revV
  | roll k => rollV k
  | bury k => buryV k

/-- The space of an instruction. -/
def sp : Ins → VS → ℕ
  | push c => fun vs => (c.length + 1) * (vsize vs + 1)
  | roll k => fun vs => 30 * (k + 1) * (vsize vs + 1)
  | bury k => fun vs => 30 * (k + 1) * (vsize vs + 1)
  | _ => vsize

theorem det : ∀ i : Ins, VDet i.code i.sem (fun _ => 1) i.sp
  | push c => VDet.push c
  | drop => VDet.drop
  | dup => VDet.dup
  | swap => VDet.swap
  | append => VDet.append
  | consB b => VDet.consB b
  | tailB => VDet.tailB
  | rev => VDet.rev
  | roll k => VDet.roll k
  | bury k => VDet.bury k

end Ins

/-- A no-op: push and drop an empty item. -/
def nopV : VCode := .seq (Ins.push []).code Ins.drop.code

theorem nopV_det : VDet nopV id (fun _ => 2) (fun vs => vsize vs + 1) := by
  refine ((Ins.det (.push [])).seq (Ins.det .drop)).congr (fun vs => rfl) |>.mono (fun _ => le_rfl) (fun vs => ?_)
  simp [Ins.sp, Ins.sem, vsize_cons]; omega

/-- A list of instructions as code. -/
def progL : List Ins → VCode
  | [] => nopV
  | [i] => i.code
  | i :: j :: is => .seq i.code (progL (j :: is))

/-- The action of a list of instructions. -/
def runL (is : List Ins) (vs : VS) : VS := is.foldl (fun vs i => i.sem vs) vs

/-- The largest space along the run. -/
def spL : List Ins → VS → ℕ
  | [], vs => vsize vs + 1
  | i :: is, vs => max (i.sp vs) (spL is (i.sem vs))

@[simp] theorem runL_nil (vs : VS) : runL [] vs = vs := rfl

@[simp] theorem runL_cons (i : Ins) (is : List Ins) (vs : VS) : runL (i :: is) vs = runL is (i.sem vs) := rfl

theorem progL_det : ∀ is : List Ins, VDet (progL is) (runL is) (fun _ => is.length + 2) (spL is)
  | [] => nopV_det.mono (fun _ => le_rfl) (fun _ => le_rfl)
  | [i] => ((Ins.det i).congr (fun _ => rfl)).mono (fun _ => by simp) (fun vs => by simp [spL])
  | i :: j :: is => by
    refine ((Ins.det i).seq (progL_det (j :: is))).mono (fun _ => by simp; omega) (fun vs => le_rfl)

end

end RM

end RegularSampling
