/-
  M5, layer LV: the primitive VM operations, each a symbol-stack program with its action on value stacks and an
  operation count linear in the size.
-/
import RegularSampling.Machine.RM.VMBase

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-- The cost of a VM operation with `c` primitive operations per symbol. -/
def vk (c : ℕ) (vs : VS) : ℕ := c * (vsize vs + 1) * U ((c + 1) * (vsize vs + 1))

theorem vk_of {N c : ℕ} {vs : VS} (h : N ≤ c * (vsize vs + 1)) : N * U (vsize vs + N) ≤ vk c vs := by
  unfold vk
  refine Nat.mul_le_mul h (U_mono ?_)
  nlinarith

theorem update_stOf (vs ws : VS) : Function.update (stOf vs) 0 (encVS ws) = stOf ws := by
  funext i
  by_cases h : i = 0
  · subst h; simp
  · simp [Function.update_of_ne h, stOf, h]

theorem tail_dropWhile_encVS (vs : VS) : ((encVS vs).dropWhile isBit).tail = encVS vs.tail := by
  rw [dropWhile_encVS]; split_ifs with h
  · subst h; rfl
  · rfl

/-! ### drop -/

/-- Drop the top item. -/
def dropS : SCode 8 := .seq (popWhile 0 isBit) (.op _ _ (popI 0))

theorem dropS_det : DetN dropS (fun s => Function.update (Function.update s 0 ((s 0).dropWhile isBit)) 0
    ((Function.update s 0 ((s 0).dropWhile isBit)) 0).tail) fun s => 2 * (s 0).length + 1 + 1 :=
  (popWhile_det 0 isBit).seq (DetN.pop 0)

/-- **drop**. -/
def dropI : OpImpl VAbs VInvC List.tail (vk 3) :=
  vmOp dropS _ _ dropS_det List.tail
    (fun vs => by simp only [Function.update_self, Function.update_idem, stOf_zero]; rw [tail_dropWhile_encVS,
      update_stOf])
    (vk 3) (fun vs => vk_of (by simp [vsize]; omega))


/-- Move everything. -/
def allP : Sym → Bool := fun _ => true

@[simp] theorem takeWhile_allP (l : List Sym) : l.takeWhile allP = l := takeWhile_true l

@[simp] theorem dropWhile_allP (l : List Sym) : l.dropWhile allP = [] := dropWhile_true l

@[simp] theorem itemSyms_nil : itemSyms [] = [] := rfl

@[simp] theorem itemSyms_cons (b : Bool) (x : List Bool) : itemSyms (b :: x) = Sym.ofBool b :: itemSyms x := rfl

@[simp] theorem itemSyms_append (x y : List Bool) : itemSyms (x ++ y) = itemSyms x ++ itemSyms y := by
  simp [itemSyms]

theorem itemSyms_reverse (x : List Bool) : itemSyms x.reverse = (itemSyms x).reverse := by
  simp [itemSyms, List.map_reverse]

theorem isNone_head_append_cons (l : List Sym) (a : Sym) (m : List Sym) : ((l ++ a :: m).head?).isNone = false := by
  cases l <;> rfl

/-! ### push a constant item -/

/-- Push the item `c`. -/
def pushItemS : List Bool → SCode 8
  | [] => pushSyms 0 .sep []
  | b :: c => pushSyms 0 (Sym.ofBool b) (itemSyms c ++ [Sym.sep])

theorem pushItemS_det (c : List Bool) :
    DetN (pushItemS c) (fun s => Function.update s 0 ((itemSyms c ++ [Sym.sep]) ++ s 0)) fun _ => c.length + 1 := by
  cases c with
  | nil => exact pushSyms_det 0 .sep []
  | cons b c => exact (pushSyms_det 0 (Sym.ofBool b) (itemSyms c ++ [Sym.sep])).mono (fun _ => by simp)

/-- **push** a constant item. -/
def pushItemI (c : List Bool) : OpImpl VAbs VInvC (fun vs => c :: vs) (vk (c.length + 1)) :=
  vmOp (pushItemS c) _ _ (pushItemS_det c) (fun vs => c :: vs)
    (fun vs => by rw [stOf_zero, ← update_stOf vs (c :: vs), encVS_cons]; simp)
    _ (fun vs => vk_of (by nlinarith))

/-! ### dup -/

/-- Duplicate the top item. -/
def dupS : SCode 8 :=
  .seq (movWhile 0 1 isBit) (.seq (copy2 1 0 2) (.seq (.op _ _ (pushI 0 .sep))
    (.seq (movWhile 2 3 allP) (movWhile 3 0 allP))))

/-- Its action (an empty stack gets one empty item). -/
def dupV : VS → VS
  | [] => [[]]
  | x :: vs => x :: x :: vs

/-- **dup**. -/
def dupI : OpImpl VAbs VInvC dupV (vk 40) :=
  vmOp dupS _ _ ((movWhile_det 0 1 (by decide) isBit).seq ((copy2_det 1 0 2 (by decide) (by decide) (by decide)).seq
    ((DetN.push 0 .sep).seq ((movWhile_det 2 3 (by decide) allP).seq (movWhile_det 3 0 (by decide) allP))))) dupV
    (fun vs => by
      funext i
      rcases vs with _ | ⟨x, vs⟩
      · fin_cases i <;> simp [movWhileF, copy2F, stOf, dupV, encVS_cons]
      · fin_cases i <;> simp [movWhileF, copy2F, stOf, dupV, encVS_cons, takeWhile_item, dropWhile_item])
    (vk 40) (fun vs => vk_of (by
      rcases vs with _ | ⟨x, vs⟩
      · simp [movWhileF, copy2F, stOf, vsize]
      · simp [movWhileF, copy2F, stOf, encVS_cons, takeWhile_item, dropWhile_item, vsize]; omega))

/-! ### swap -/

/-- Swap the top two items. -/
def swapS : SCode 8 :=
  .seq (movWhile 0 1 isBit) (.seq (.op _ _ (popI 0)) (.seq (movWhile 0 2 isBit) (.seq (.op _ _ (popI 0))
    (.seq (.op _ _ (pushI 0 .sep)) (.seq (movWhile 1 0 allP) (.seq (.op _ _ (pushI 0 .sep)) (movWhile 2 0 allP)))))))

/-- Its action (missing items are empty). -/
def swapV : VS → VS
  | x :: y :: vs => y :: x :: vs
  | [x] => [[], x]
  | [] => [[], []]

/-- **swap**. -/
def swapI : OpImpl VAbs VInvC swapV (vk 40) :=
  vmOp swapS _ _ ((movWhile_det 0 1 (by decide) isBit).seq ((DetN.pop 0).seq ((movWhile_det 0 2 (by decide) isBit).seq
    ((DetN.pop 0).seq ((DetN.push 0 .sep).seq ((movWhile_det 1 0 (by decide) allP).seq
    ((DetN.push 0 .sep).seq (movWhile_det 2 0 (by decide) allP)))))))) swapV
    (fun vs => by
      funext i
      rcases vs with _ | ⟨x, _ | ⟨y, vs⟩⟩
      · fin_cases i <;> simp [movWhileF, stOf, swapV, encVS_cons]
      · fin_cases i <;> simp [movWhileF, stOf, swapV, encVS_cons, takeWhile_item, dropWhile_item]
      · fin_cases i <;> simp [movWhileF, stOf, swapV, encVS_cons, takeWhile_item, dropWhile_item])
    (vk 40) (fun vs => vk_of (by
      rcases vs with _ | ⟨x, _ | ⟨y, vs⟩⟩
      · simp [movWhileF, stOf, vsize]
      · simp [movWhileF, stOf, encVS_cons, takeWhile_item, dropWhile_item, vsize]; omega
      · simp [movWhileF, stOf, encVS_cons, takeWhile_item, dropWhile_item, vsize]; omega))

/-! ### append -/

/-- Concatenate the top two items (top first). -/
def appendS : SCode 8 :=
  .seq (movWhile 0 1 isBit) (.seq (.op _ _ (popI 0))
    (.seq (.ite _ _ (topT 0 fun o => o.isNone) (.op _ _ (pushI 0 .sep)) (nopS 7)) (movWhile 1 0 allP)))

/-- Its action. -/
def appendV : VS → VS
  | x :: y :: vs => (x ++ y) :: vs
  | [x] => [x]
  | [] => [[]]

/-- **append**. -/
def appendI : OpImpl VAbs VInvC appendV (vk 20) :=
  vmOp appendS _ _ ((movWhile_det 0 1 (by decide) isBit).seq ((DetN.pop 0).seq
    ((DetN.ite _ (topT 0 fun o => o.isNone) (DetN.push 0 .sep) (nopS_det 7)).seq (movWhile_det 1 0 (by decide) allP))))
    appendV
    (fun vs => by
      funext i
      rcases vs with _ | ⟨x, _ | ⟨y, vs⟩⟩
      · fin_cases i <;> simp [movWhileF, stOf, appendV, encVS_cons]
      · fin_cases i <;> simp [movWhileF, stOf, appendV, encVS_cons, takeWhile_item, dropWhile_item]
      · fin_cases i <;> simp [movWhileF, stOf, appendV, encVS_cons, takeWhile_item, dropWhile_item,
          isNone_head_append_cons, itemSyms_reverse])
    (vk 20) (fun vs => vk_of (by
      rcases vs with _ | ⟨x, _ | ⟨y, vs⟩⟩
      · simp [movWhileF, stOf, vsize]
      · simp [movWhileF, stOf, encVS_cons, takeWhile_item, dropWhile_item, vsize]; omega
      · simp [movWhileF, stOf, encVS_cons, takeWhile_item, dropWhile_item, vsize, isNone_head_append_cons]; omega))

/-! ### Bit operations on the top item -/

/-- Prepend a bit to the top item. -/
def consBS (b : Bool) : SCode 8 :=
  .seq (.ite _ _ (topT 0 fun o => o.isNone) (.op _ _ (pushI 0 .sep)) (nopS 7)) (.op _ _ (pushI 0 (Sym.ofBool b)))

/-- Its action. -/
def consBV (b : Bool) : VS → VS
  | [] => [[b]]
  | x :: vs => (b :: x) :: vs

/-- **consB**. -/
def consBI (b : Bool) : OpImpl VAbs VInvC (consBV b) (vk 5) :=
  vmOp (consBS b) _ _ ((DetN.ite _ (topT 0 fun o => o.isNone) (DetN.push 0 .sep) (nopS_det 7)).seq
    (DetN.push 0 (Sym.ofBool b))) (consBV b)
    (fun vs => by
      funext i
      rcases vs with _ | ⟨x, vs⟩
      · fin_cases i <;> simp [stOf, consBV, encVS_cons]
      · fin_cases i <;> simp [stOf, consBV, encVS_cons, isNone_head_append_cons, itemSyms_reverse])
    (vk 5) (fun vs => vk_of (by
      rcases vs with _ | ⟨x, vs⟩
      · simp [stOf, vsize]
      · simp [stOf, encVS_cons, vsize, isNone_head_append_cons]; omega))

/-- Remove the first bit of the top item (if any). -/
def tailBS : SCode 8 := .ite _ _ (topT 0 fun o => o.any isBit) (.op _ _ (popI 0)) (nopS 7)

/-- Its action. -/
def tailBV : VS → VS
  | (_ :: x) :: vs => x :: vs
  | vs => vs

/-- **tailB**. -/
def tailBI : OpImpl VAbs VInvC tailBV (vk 3) :=
  vmOp tailBS _ _ (DetN.ite _ (topT 0 fun o => o.any isBit) (DetN.pop 0) (nopS_det 7)) tailBV
    (fun vs => by
      funext i
      rcases vs with _ | ⟨_ | ⟨b, x⟩, vs⟩
      · fin_cases i <;> simp [stOf, tailBV]
      · fin_cases i <;> simp [stOf, tailBV, encVS_cons]
      · fin_cases i <;> simp [stOf, tailBV, encVS_cons, itemSyms_reverse])
    (vk 3) (fun vs => vk_of (by split_ifs <;> omega))

/-! ### reverse -/

/-- Reverse the top item. -/
def revS : SCode 8 := .seq (movWhile 0 1 isBit) (.seq (movWhile 1 2 allP) (movWhile 2 0 allP))

/-- Its action. -/
def revV : VS → VS
  | [] => []
  | x :: vs => x.reverse :: vs

/-- **rev**. -/
def revI : OpImpl VAbs VInvC revV (vk 20) :=
  vmOp revS _ _ ((movWhile_det 0 1 (by decide) isBit).seq ((movWhile_det 1 2 (by decide) allP).seq
    (movWhile_det 2 0 (by decide) allP))) revV
    (fun vs => by
      funext i
      rcases vs with _ | ⟨x, vs⟩
      · fin_cases i <;> simp [movWhileF, stOf, revV]
      · fin_cases i <;> simp [movWhileF, stOf, revV, encVS_cons, takeWhile_item, dropWhile_item, itemSyms_reverse])
    (vk 20) (fun vs => vk_of (by
      rcases vs with _ | ⟨x, vs⟩
      · simp [movWhileF, stOf, vsize]
      · simp [movWhileF, stOf, encVS_cons, takeWhile_item, dropWhile_item, vsize]; omega))

end

end RM

end RegularSampling
