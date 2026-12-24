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

/-! ### Moving one item off stack 0 -/

/-- Move the top item of stack 0 (with its separator) onto stack `j`, reversed. -/
def itemTo (j : Fin 8) : SCode 8 := .seq (movWhile 0 j isBit) (mov1 0 j)

/-- Its action. -/
def itemToF (j : Fin 8) (s : Stk 8) : Stk 8 := mov1F 0 j (movWhileF 0 j isBit s)

theorem itemTo_det (j : Fin 8) (hj : (0 : Fin 8) ≠ j) :
    DetN (itemTo j) (itemToF j) fun s => 5 * (s 0).length + 1 + 4 := by
  have h := (movWhile_det 0 j hj isBit).seq (mov1_det 0 j hj)
  exact h

theorem itemToF_enc (j : Fin 8) (hj : (0 : Fin 8) ≠ j) (s : Stk 8) (vs : VS) (h : s 0 = encVS vs) :
    itemToF j s = Function.update (Function.update s 0 (encVS vs.tail)) j
      ((itemSyms (vs.headD []) ++ [Sym.sep]).reverse ++ s j) := by
  funext i
  rcases vs with _ | ⟨x, vs⟩
  · by_cases hi0 : i = 0
    · subst hi0; simp [itemToF, mov1F, movWhileF, h, Function.update_of_ne hj.symm, hj]
    · by_cases hij : i = j
      · subst hij; simp [itemToF, mov1F, movWhileF, h, topS, Function.update_of_ne hj.symm, hj]
      · simp [itemToF, mov1F, movWhileF, Function.update_of_ne hi0, Function.update_of_ne hij]
  · by_cases hi0 : i = 0
    · subst hi0; simp [itemToF, mov1F, movWhileF, h, encVS_cons, takeWhile_item, dropWhile_item,
        Function.update_of_ne hj.symm, hj]
    · by_cases hij : i = j
      · subst hij; simp [itemToF, mov1F, movWhileF, h, encVS_cons, takeWhile_item, dropWhile_item, topS,
          Function.update_of_ne hj.symm, hj]
      · simp [itemToF, mov1F, movWhileF, Function.update_of_ne hi0, Function.update_of_ne hij]

theorem itemToF_len (j : Fin 8) (hj : (0 : Fin 8) ≠ j) (s : Stk 8) : (itemToF j s 0).length ≤ (s 0).length := by
  simp only [itemToF, mov1F, movWhileF, Function.update_self, Function.update_of_ne hj, List.length_tail]
  have := (List.dropWhile_suffix isBit (l := s 0)).length_le
  omega

/-! ### Stashing `k` items on stack 7 -/

/-- Move the top `k` items of stack 0 onto stack 7 (missing items count as empty). -/
def stashN : ℕ → SCode 8
  | 0 => nopS 6
  | k + 1 => .seq (stashN k) (itemTo 7)

/-- Its action. -/
def stashF : ℕ → Stk 8 → Stk 8
  | 0 => id
  | k + 1 => fun s => itemToF 7 (stashF k s)

theorem stashF_len : ∀ (k : ℕ) (s : Stk 8), (stashF k s 0).length ≤ (s 0).length
  | 0, _ => le_rfl
  | k + 1, s => (itemToF_len 7 (by decide) _).trans (stashF_len k s)

theorem stashN_det : ∀ k : ℕ, DetN (stashN k) (stashF k) fun s => k * (5 * (s 0).length + 5) + 2
  | 0 => (nopS_det 6).mono (fun _ => by simp)
  | k + 1 => by
    refine ((stashN_det k).seq (itemTo_det 7 (by decide))).mono (fun s => ?_)
    have := stashF_len k s
    nlinarith

theorem vsize_nil : vsize [] = 0 := rfl

theorem vsize_append (us vs : VS) : vsize (us ++ vs) = vsize us + vsize vs := by
  simp [vsize, encVS_append]

theorem vsize_drop_le : ∀ (k : ℕ) (vs : VS), vsize (vs.drop k) ≤ vsize vs
  | 0, _ => le_rfl
  | k + 1, [] => le_rfl
  | k + 1, x :: vs => by rw [List.drop_succ_cons, vsize_cons]; have := vsize_drop_le k vs; omega

theorem len_getElem?_le : ∀ (k : ℕ) (vs : VS), (vs[k]?.getD []).length + 1 ≤ vsize vs + 1
  | _, [] => by simp
  | 0, x :: vs => by simp [vsize_cons]; try omega
  | k + 1, x :: vs => by
    simp only [List.getElem?_cons_succ]; rw [vsize_cons]; have := len_getElem?_le k vs; omega

theorem len_headD_le (vs : VS) : (vs.head?.getD []).length + 1 + vsize vs.tail ≤ vsize vs + 1 := by
  rcases vs with _ | ⟨x, vs⟩
  · simp [vsize_nil]
  · simp [vsize_cons]; try omega

/-- The `k` padded items. -/
def padTake (k : ℕ) (vs : VS) : VS := (List.range k).map fun j => vs.getD j []

theorem padTake_succ (k : ℕ) (vs : VS) : padTake (k + 1) vs = padTake k vs ++ [vs.getD k []] := by
  simp [padTake, List.range_succ]

theorem headD_drop : ∀ (k : ℕ) (vs : VS), (vs.drop k).headD [] = vs.getD k []
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | k + 1, [] => rfl
  | k + 1, _ :: vs => headD_drop k vs

theorem vsize_padTake : ∀ (k : ℕ) (vs : VS), vsize (padTake k vs) ≤ vsize vs + k
  | 0, _ => by simp [padTake, vsize]
  | k + 1, [] => by
    have := vsize_padTake k []
    rw [padTake_succ, vsize_append, vsize_cons, vsize_nil] at *
    simp
    omega
  | k + 1, x :: vs => by
    have e : padTake (k + 1) (x :: vs) = x :: padTake k vs := by
      simp [padTake, List.range_succ_eq_map, Function.comp_def]
    rw [e, vsize_cons, vsize_cons]
    have := vsize_padTake k vs
    omega

theorem stashF_enc : ∀ (k : ℕ) (s : Stk 8) (vs : VS), s 0 = encVS vs →
    stashF k s = Function.update (Function.update s 0 (encVS (vs.drop k))) 7 ((encVS (padTake k vs)).reverse ++ s 7)
  | 0, s, vs, h => by
    funext i; by_cases hi : i = 0
    · subst hi; simp [stashF, h]
    · by_cases hi7 : i = 7
      · subst hi7; simp [stashF, padTake]
      · simp [stashF, Function.update_of_ne hi, Function.update_of_ne hi7]
  | k + 1, s, vs, h => by
    have ih := stashF_enc k s vs h
    have h0 : stashF k s 0 = encVS (vs.drop k) := by rw [ih]; simp
    have h7 : stashF k s 7 = (encVS (padTake k vs)).reverse ++ s 7 := by rw [ih]; simp
    show itemToF 7 (stashF k s) = _
    rw [itemToF_enc 7 (by decide) _ _ h0, h7, List.tail_drop, headD_drop, padTake_succ, encVS_append, encVS_cons]
    funext i; by_cases hi : i = 0
    · subst hi; simp [ih]
    · by_cases hi7 : i = 7
      · subst hi7; simp
      · simp [ih, Function.update_of_ne hi, Function.update_of_ne hi7]

/-! ### roll and bury -/

/-- Move the `k`-th item (from the top, from 0) to the top. -/
def rollS (k : ℕ) : SCode 8 :=
  .seq (stashN k) (.seq (itemTo 4) (.seq (movWhile 7 0 allP) (movWhile 4 0 allP)))

/-- Its action (missing items are empty). -/
def rollV (k : ℕ) (vs : VS) : VS := vs.getD k [] :: (padTake k vs ++ vs.drop (k + 1))

/-- **roll k**. -/
def rollI (k : ℕ) : OpImpl VAbs VInvC (rollV k) (vk (30 * (k + 1))) :=
  vmOp (rollS k) _ _ ((stashN_det k).seq ((itemTo_det 4 (by decide)).seq ((movWhile_det 7 0 (by decide) allP).seq
    (movWhile_det 4 0 (by decide) allP)))) (rollV k)
    (fun vs => by
      have h1 := stashF_enc k (stOf vs) vs rfl
      have h2 := itemToF_enc 4 (by decide) (stashF k (stOf vs)) (vs.drop k) (by rw [h1]; simp)
      rw [h2, h1]
      funext i
      fin_cases i <;> simp [movWhileF, stOf, rollV, encVS_cons, encVS_append, List.tail_drop, headD_drop])
    _ (fun vs => vk_of (by
      have h1 := stashF_enc k (stOf vs) vs rfl
      have h2 := itemToF_enc 4 (by decide) (stashF k (stOf vs)) (vs.drop k) (by rw [h1]; simp)
      rw [h2, h1]
      simp only [movWhileF, stOf, Function.update_self, Function.update_apply]
      simp [encVS_cons]
      have hp := vsize_padTake k vs
      have hd := vsize_drop_le k vs
      have hg := len_getElem?_le k vs
      simp only [vsize] at hp hd hg ⊢
      generalize (encVS vs).length = E at *
      nlinarith))

/-- Move the top item to position `k` (from the top, from 0). -/
def buryS (k : ℕ) : SCode 8 :=
  .seq (itemTo 4) (.seq (stashN k) (.seq (movWhile 4 0 allP) (movWhile 7 0 allP)))

/-- Its action (missing items are empty). -/
def buryV (k : ℕ) (vs : VS) : VS := padTake k vs.tail ++ vs.headD [] :: vs.tail.drop k

/-- **bury k**. -/
def buryI (k : ℕ) : OpImpl VAbs VInvC (buryV k) (vk (30 * (k + 1))) :=
  vmOp (buryS k) _ _ ((itemTo_det 4 (by decide)).seq ((stashN_det k).seq ((movWhile_det 4 0 (by decide) allP).seq
    (movWhile_det 7 0 (by decide) allP)))) (buryV k)
    (fun vs => by
      have h1 := itemToF_enc 4 (by decide) (stOf vs) vs rfl
      have h2 := stashF_enc k (itemToF 4 (stOf vs)) vs.tail (by rw [h1]; simp)
      rw [h2, h1]
      funext i
      fin_cases i <;> simp [movWhileF, stOf, buryV, encVS_cons, encVS_append])
    _ (fun vs => vk_of (by
      have h1 := itemToF_enc 4 (by decide) (stOf vs) vs rfl
      have h2 := stashF_enc k (itemToF 4 (stOf vs)) vs.tail (by rw [h1]; simp)
      rw [h2, h1]
      simp only [movWhileF, stOf, Function.update_self, Function.update_apply]
      simp [encVS_cons]
      have hp := vsize_padTake k vs.tail
      have hd := vsize_drop_le k vs.tail
      have ht := len_headD_le vs
      simp only [vsize] at hp hd ht ⊢
      generalize (encVS vs).length = E at *
      nlinarith))

/-! ### The coin -/

/-- Push a separator, then a random bit. -/
def coinS : SCode 8 := .seq (.op _ _ (pushI 0 .sep)) (.rnd _ _ (coinPushI 0))

/-- **coin**: push a one-bit item with a fair random bit. -/
def vcoinI : RndImpl VAbs VInvC (fun b vs => [b] :: vs) fun vs => 2 * U (vsize vs + 1) + 1 :=
  ACode.liftRnd coinS absV VInv
    (fun b s => Function.update (Function.update s 0 (Sym.sep :: s 0)) 0
      (Sym.ofBool b :: (Function.update s 0 (Sym.sep :: s 0)) 0)) (fun b vs => [b] :: vs) _
    (fun s hs => by
      refine ⟨fun G => ?_, ?_⟩
      · simp only [coinS, ACode.aden]
        rw [tsum_bind, tsum_work, tsum_rpure, tsum_work, tsum_coin, tsum_rpure, tsum_rpure]
      · simp only [coinS, ACode.aden]
        rw [cost_bind, ACode.cost_bind_work0, cost_pure, add_zero, tsum_work, tsum_rpure,
          ACode.cost_bind_work0, cost_bind, cost_coin, tsum_fintype, Fintype.sum_bool]
        simp only [cost_pure, mul_zero, add_zero]
        rw [hs, absV_stOf]
        have h1 := lsK_le (stOf (absV s))
        have h2 := lsK_le (Function.update (stOf (absV s)) 0 (Sym.sep :: stOf (absV s) 0))
        have e : tot (Function.update (stOf (absV s)) 0 (Sym.sep :: stOf (absV s) 0)) = vsize (absV s) + 1 := by
          have := tot_update (stOf (absV s)) 0 (Sym.sep :: stOf (absV s) 0)
          simp only [tot_stOf, stOf_zero, List.length_cons] at this ⊢; unfold vsize at *; omega
        rw [tot_stOf] at h1
        rw [e] at h2
        have h3 := U_mono (show vsize (absV s) ≤ vsize (absV s) + 1 by omega)
        have : lsK (stOf (absV s)) + (lsK (Function.update (stOf (absV s)) 0 (Sym.sep :: stOf (absV s) 0)) + 1) ≤
            2 * U (vsize (absV s) + 1) + 1 := by omega
        exact_mod_cast this)
    (fun s b hs => by
      rw [hs]
      have : Function.update (Function.update (stOf (absV s)) 0 (Sym.sep :: stOf (absV s) 0)) 0
          (Sym.ofBool b :: (Function.update (stOf (absV s)) 0 (Sym.sep :: stOf (absV s) 0)) 0) =
            stOf ([b] :: absV s) := by
        rw [← update_stOf (absV s) ([b] :: absV s)]; simp [encVS_cons]
      rw [this]; exact vinv_stOf _)
    (fun s b hs => by
      rw [hs]
      have : Function.update (Function.update (stOf (absV s)) 0 (Sym.sep :: stOf (absV s) 0)) 0
          (Sym.ofBool b :: (Function.update (stOf (absV s)) 0 (Sym.sep :: stOf (absV s) 0)) 0) =
            stOf ([b] :: absV s) := by
        rw [← update_stOf (absV s) ([b] :: absV s)]; simp [encVS_cons]
      rw [this, absV_stOf, absV_stOf])

end

end RM

end RegularSampling
