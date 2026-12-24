/-
  M5, layer LS: deterministic programs on symbol stacks, with costs counted in primitive operations. Every primitive
  costs at most `U (tot)` and changes the total size `tot` by at most one, so a program of `N` primitives from a state
  of total size `T` costs at most `N · U (T + N)` (`DetN`).
  * `pushTop i j`: push a copy of the top symbol of `i` onto `j`;
  * `movWhile i j p`: move symbols from `i` to `j` while the top of `i` satisfies `p` (reversing them);
  * `copy2 i j k`: empty `i` onto both `j` and `k`;
  * `popWhile i p`: pop while the top of `i` satisfies `p`;
  * `pushSyms i a l`: push the symbols `a :: l` (so that `a` ends on top).
-/
import RegularSampling.Machine.RM.Stack

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

variable {r : ℕ}

/-! ### Sizes and the cost unit -/

/-- Total size of the stack file. -/
def tot (s : Stk r) : ℕ := ∑ i, (s i).length

/-- The cost unit at total size `T`. -/
def U (T : ℕ) : ℕ := 4 * skW (2 * T + 4)

theorem U_mono {T T' : ℕ} (h : T ≤ T') : U T ≤ U T' := by
  unfold U; have := skW_mono (show 2 * T + 4 ≤ 2 * T' + 4 by omega); omega

theorem maxLen_le_tot (s : Stk r) : maxLen s ≤ tot s :=
  Finset.sup_le fun i _ => Finset.single_le_sum (f := fun i => (s i).length) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

theorem lsK_le (s : Stk r) : lsK s ≤ U (tot s) := by
  unfold lsK U; have := skW_mono (show 2 * maxLen s + 4 ≤ 2 * tot s + 4 by have := maxLen_le_tot s; omega)
  omega

theorem tot_update (s : Stk r) (i : Fin r) (l : List Sym) :
    tot (Function.update s i l) + (s i).length = tot s + l.length := by
  unfold tot
  have e : (fun j => (Function.update s i l j).length) = Function.update (fun j => (s j).length) i l.length := by
    funext j; by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [e, Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ (fun j => (s j).length) (Finset.mem_univ i)]
  ring

theorem len_le_tot (s : Stk r) (i : Fin r) : (s i).length ≤ tot s :=
  Finset.single_le_sum (f := fun i => (s i).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-! ### Deterministic programs with operation counts -/

/-- `A` computes `F` with at most `N` primitive operations: cost `N · U (tot + N)`, and the total size grows by at
most `N`. -/
def DetN (A : SCode r) (F : Stk r → Stk r) (N : Stk r → ℕ) : Prop :=
  DetA A F (fun s => ((N s * U (tot s + N s) : ℕ) : ℝ≥0∞)) ∧ ∀ s, tot (F s) ≤ tot s + N s

namespace DetN

theorem push (i : Fin r) (a : Sym) :
    DetN (.op _ _ (pushI i a)) (fun s => Function.update s i (a :: s i)) fun _ => 1 := by
  refine ⟨DetA.congr (DetA.op _ _ (pushI i a)) (fun _ => rfl) (fun s => ?_), fun s => ?_⟩
  · have := (lsK_le s).trans (U_mono (show tot s ≤ tot s + 1 by omega))
    rw [one_mul]; exact_mod_cast this
  · beta_reduce; have := tot_update s i (a :: s i); simp at this; omega

theorem pop (i : Fin r) : DetN (.op _ _ (popI i)) (fun s => Function.update s i (s i).tail) fun _ => 1 := by
  refine ⟨DetA.congr (DetA.op _ _ (popI i)) (fun _ => rfl) (fun s => ?_), fun s => ?_⟩
  · have := (lsK_le s).trans (U_mono (show tot s ≤ tot s + 1 by omega))
    rw [one_mul]; exact_mod_cast this
  · beta_reduce
    have := tot_update s i (s i).tail
    have : (s i).tail.length ≤ (s i).length := by simp
    omega

theorem seq {A₁ A₂ : SCode r} {F₁ F₂ : Stk r → Stk r} {N₁ N₂ : Stk r → ℕ} (h₁ : DetN A₁ F₁ N₁)
    (h₂ : DetN A₂ F₂ N₂) : DetN (.seq A₁ A₂) (fun s => F₂ (F₁ s)) fun s => N₁ s + N₂ (F₁ s) := by
  refine ⟨DetA.congr (h₁.1.seq h₂.1) (fun _ => rfl) (fun s => ?_), fun s => ?_⟩
  · have ht := h₁.2 s
    have e1 := U_mono (show tot s + N₁ s ≤ tot s + (N₁ s + N₂ (F₁ s)) by omega)
    have e2 := U_mono (show tot (F₁ s) + N₂ (F₁ s) ≤ tot s + (N₁ s + N₂ (F₁ s)) by omega)
    have : N₁ s * U (tot s + N₁ s) + N₂ (F₁ s) * U (tot (F₁ s) + N₂ (F₁ s)) ≤
        (N₁ s + N₂ (F₁ s)) * U (tot s + (N₁ s + N₂ (F₁ s))) := by
      rw [add_mul]; exact add_le_add (Nat.mul_le_mul_left _ e1) (Nat.mul_le_mul_left _ e2)
    exact_mod_cast this
  · beta_reduce; have := h₁.2 s; have := h₂.2 (F₁ s); omega

theorem mono {A : SCode r} {F : Stk r → Stk r} {N N' : Stk r → ℕ} (h : DetN A F N) (hN : ∀ s, N s ≤ N' s) :
    DetN A F N' := by
  refine ⟨DetA.congr h.1 (fun _ => rfl) (fun s => ?_), fun s => (h.2 s).trans (by have := hN s; omega)⟩
  have := Nat.mul_le_mul (hN s) (U_mono (show tot s + N s ≤ tot s + N' s by have := hN s; omega))
  exact_mod_cast this

theorem congr {A : SCode r} {F F' : Stk r → Stk r} {N : Stk r → ℕ} (h : DetN A F N) (hF : ∀ s, F s = F' s) :
    DetN A F' N := ⟨DetA.congr h.1 hF (fun _ => le_rfl), fun s => hF s ▸ h.2 s⟩

theorem ite (tst : Stk r → Bool) (impl : TestImpl (fun cs => sdec (regs (r := r) cs))
    (fun cs => NF cs ∧ SVal (regs cs)) tst lsK) {A₁ A₂ : SCode r} {F₁ F₂ : Stk r → Stk r} {N₁ N₂ : Stk r → ℕ}
    (h₁ : DetN A₁ F₁ N₁) (h₂ : DetN A₂ F₂ N₂) :
    DetN (.ite tst lsK impl A₁ A₂) (fun s => if tst s then F₁ s else F₂ s)
      fun s => 1 + if tst s then N₁ s else N₂ s := by
  refine ⟨DetA.congr (DetA.ite tst lsK impl h₁.1 h₂.1) (fun _ => rfl) (fun s => ?_), fun s => ?_⟩
  · have hk := lsK_le s
    by_cases ht : tst s = true
    · simp only [ht, if_true]
      have e1 := U_mono (show tot s ≤ tot s + (1 + N₁ s) by omega)
      have e2 := U_mono (show tot s + N₁ s ≤ tot s + (1 + N₁ s) by omega)
      have : lsK s + N₁ s * U (tot s + N₁ s) ≤ (1 + N₁ s) * U (tot s + (1 + N₁ s)) := by
        rw [add_mul, one_mul]; exact add_le_add (hk.trans e1) (Nat.mul_le_mul_left _ e2)
      exact_mod_cast this
    · simp only [ht, Bool.false_eq_true, if_false]
      have e1 := U_mono (show tot s ≤ tot s + (1 + N₂ s) by omega)
      have e2 := U_mono (show tot s + N₂ s ≤ tot s + (1 + N₂ s) by omega)
      have : lsK s + N₂ s * U (tot s + N₂ s) ≤ (1 + N₂ s) * U (tot s + (1 + N₂ s)) := by
        rw [add_mul, one_mul]; exact add_le_add (hk.trans e1) (Nat.mul_le_mul_left _ e2)
      exact_mod_cast this
  · by_cases ht : tst s = true
    · simp only [ht, if_true]; have := h₁.2 s; omega
    · simp only [ht, Bool.false_eq_true, if_false]; have := h₂.2 s; omega

/-- **Loops**, with an explicit final state `fin` and operation count `Nl`. -/
theorem loop (tst : Stk r → Bool) (impl : TestImpl (fun cs => sdec (regs (r := r) cs))
    (fun cs => NF cs ∧ SVal (regs cs)) tst lsK) {A : SCode r} {F : Stk r → Stk r} {N : Stk r → ℕ}
    (h : DetN A F N) (rank : Stk r → ℕ) (hrank : ∀ s, tst s = true → rank (F s) < rank s)
    (fin : Stk r → Stk r) (hfin : ∀ s, fin s = if tst s then fin (F s) else s) (Nl : Stk r → ℕ)
    (hN : ∀ s, tst s = true → 1 + N s + Nl (F s) ≤ Nl s) (hN1 : ∀ s, 1 ≤ Nl s) :
    DetN (.loop tst lsK impl A) fin Nl := by
  have htot : ∀ s, tot (fin s) ≤ tot s + Nl s := by
    intro s
    induction hk : rank s using Nat.strong_induction_on generalizing s with
    | _ k ih =>
      rw [hfin s]
      by_cases ht : tst s = true
      · rw [if_pos ht]
        have := ih _ (hk ▸ hrank s ht) _ rfl
        have := h.2 s
        have := hN s ht
        omega
      · rw [if_neg ht]; omega
  refine ⟨DetA.loop tst lsK impl h.1 rank hrank fin hfin _ (fun s => ?_), htot⟩
  by_cases ht : tst s = true
  · rw [if_pos ht]
    have hN' := hN s ht
    have ht2 := h.2 s
    have e0 := (lsK_le s).trans (U_mono (show tot s ≤ tot s + Nl s by omega))
    have e1 := U_mono (show tot s + N s ≤ tot s + Nl s by omega)
    have e2 := U_mono (show tot (F s) + Nl (F s) ≤ tot s + Nl s by omega)
    have : lsK s + (N s * U (tot s + N s) + Nl (F s) * U (tot (F s) + Nl (F s))) ≤ Nl s * U (tot s + Nl s) := by
      calc _ ≤ U (tot s + Nl s) + (N s * U (tot s + Nl s) + Nl (F s) * U (tot s + Nl s)) :=
            add_le_add e0 (add_le_add (Nat.mul_le_mul_left _ e1) (Nat.mul_le_mul_left _ e2))
        _ = (1 + N s + Nl (F s)) * U (tot s + Nl s) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hN'
    exact_mod_cast this
  · rw [if_neg ht, add_zero]
    have e0 := (lsK_le s).trans (U_mono (show tot s ≤ tot s + Nl s by omega))
    have : lsK s ≤ Nl s * U (tot s + Nl s) := e0.trans (Nat.le_mul_of_pos_left _ (hN1 s))
    exact_mod_cast this

end DetN

/-! ### Single steps -/

/-- The top symbol (`sep` if the stack is empty). -/
def topS (l : List Sym) : Sym := l.head?.getD .sep

/-- Push a copy of the top symbol of `i` onto `j`. -/
def pushTop (i j : Fin r) : SCode r :=
  .ite _ _ (topT i fun o => o == some .b0) (.op _ _ (pushI j .b0))
    (.ite _ _ (topT i fun o => o == some .b1) (.op _ _ (pushI j .b1)) (.op _ _ (pushI j .sep)))

theorem pushTop_det (i j : Fin r) :
    DetN (pushTop i j) (fun s => Function.update s j (topS (s i) :: s j)) fun _ => 3 := by
  have h := DetN.ite _ (topT i fun o => o == some .b0) (DetN.push j .b0)
    (DetN.ite _ (topT i fun o => o == some .b1) (DetN.push j .b1) (DetN.push j .sep))
  refine (DetN.congr h (fun s => ?_)).mono (fun s => ?_)
  · rcases hs : (s i).head? with _ | ⟨_ | _ | _⟩ <;> simp [topS, hs]
  · split_ifs <;> omega

/-- Move the top symbol of `i` onto `j`. -/
def mov1 (i j : Fin r) : SCode r := .seq (pushTop i j) (.op _ _ (popI i))

/-- The result of `mov1`. -/
def mov1F (i j : Fin r) (s : Stk r) : Stk r :=
  Function.update (Function.update s j (topS (s i) :: s j)) i (s i).tail

theorem mov1_det (i j : Fin r) (hij : i ≠ j) : DetN (mov1 i j) (mov1F i j) fun _ => 4 := by
  have h := (pushTop_det i j).seq (DetN.pop i)
  refine (DetN.congr h (fun s => ?_)).mono (fun s => le_refl 4)
  simp only [mov1F, Function.update_of_ne hij]

/-! ### Moving while a predicate holds -/

/-- Move symbols from `i` to `j` while the top of `i` satisfies `p`. -/
def movWhile (i j : Fin r) (p : Sym → Bool) : SCode r :=
  .loop _ _ (topT i fun o => o.any p) (mov1 i j)

/-- The result of `movWhile`. -/
def movWhileF (i j : Fin r) (p : Sym → Bool) (s : Stk r) : Stk r :=
  Function.update (Function.update s j (((s i).takeWhile p).reverse ++ s j)) i ((s i).dropWhile p)

theorem movWhile_det (i j : Fin r) (hij : i ≠ j) (p : Sym → Bool) :
    DetN (movWhile i j p) (movWhileF i j p) fun s => 5 * (s i).length + 1 := by
  refine DetN.loop _ (topT i fun o => o.any p) (mov1_det i j hij) (fun s => (s i).length) ?_ _ ?_ _ ?_
    (fun _ => by omega)
  · intro s hs
    have hne : s i ≠ [] := by intro e; rw [e] at hs; simp at hs
    rw [mov1F, Function.update_self]
    rcases h : s i with _ | ⟨c, l⟩
    · exact absurd h hne
    · simp
  · intro s
    by_cases ht : (s i).head?.any p = true
    · rw [if_pos ht]
      rcases hs : s i with _ | ⟨c, l⟩
      · rw [hs] at ht; simp at ht
      · have hc : p c = true := by rw [hs] at ht; simpa using ht
        have e1 : (mov1F i j s) i = l := by simp [mov1F, hs]
        have e2 : (mov1F i j s) j = c :: s j := by
          simp [mov1F, Function.update_of_ne hij.symm, topS, hs]
        unfold movWhileF
        rw [e1, e2, hs, List.takeWhile_cons_of_pos hc, List.dropWhile_cons_of_pos hc]
        funext k
        by_cases hki : k = i
        · subst hki; simp
        · by_cases hkj : k = j
          · subst hkj; simp [Function.update_of_ne hki]
          · simp [Function.update_of_ne hki, Function.update_of_ne hkj, mov1F]
    · rw [if_neg ht]
      rcases hs : s i with _ | ⟨c, l⟩
      · unfold movWhileF
        rw [hs]
        funext k
        by_cases hki : k = i
        · subst hki; simp [hs]
        · by_cases hkj : k = j
          · subst hkj; simp [Function.update_of_ne hki]
          · simp [Function.update_of_ne hki, Function.update_of_ne hkj]
      · have hc : ¬ p c = true := by rw [hs] at ht; simpa using ht
        unfold movWhileF
        rw [hs, List.takeWhile_cons_of_neg hc, List.dropWhile_cons_of_neg hc]
        funext k
        by_cases hki : k = i
        · subst hki; simp [hs]
        · by_cases hkj : k = j
          · subst hkj; simp [Function.update_of_ne hki]
          · simp [Function.update_of_ne hki, Function.update_of_ne hkj]
  · intro s hs
    have hne : s i ≠ [] := by intro e; rw [e] at hs; simp at hs
    have : (mov1F i j s i).length + 1 = (s i).length := by
      rw [mov1F, Function.update_self]
      rcases h : s i with _ | ⟨c, l⟩
      · exact absurd h hne
      · simp
    omega

/-! ### Copying onto two stacks -/

/-- One step of `copy2`. -/
def copy1 (i j k : Fin r) : SCode r := .seq (pushTop i j) (.seq (pushTop i k) (.op _ _ (popI i)))

/-- The result of `copy1`. -/
def copy1F (i j k : Fin r) (s : Stk r) : Stk r :=
  Function.update (Function.update (Function.update s j (topS (s i) :: s j)) k (topS (s i) :: s k)) i (s i).tail

theorem copy1_det (i j k : Fin r) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    DetN (copy1 i j k) (copy1F i j k) fun _ => 7 := by
  have h := (pushTop_det i j).seq ((pushTop_det i k).seq (DetN.pop i))
  refine (DetN.congr h (fun s => ?_)).mono (fun s => le_refl 7)
  simp only [copy1F, Function.update_of_ne hij, Function.update_of_ne hik, Function.update_of_ne hjk.symm]

/-- Empty `i` onto both `j` and `k`. -/
def copy2 (i j k : Fin r) : SCode r := .loop _ _ (topT i fun o => o.isSome) (copy1 i j k)

/-- The result of `copy2`. -/
def copy2F (i j k : Fin r) (s : Stk r) : Stk r :=
  Function.update (Function.update (Function.update s j ((s i).reverse ++ s j)) k ((s i).reverse ++ s k)) i []

theorem copy2_det (i j k : Fin r) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    DetN (copy2 i j k) (copy2F i j k) fun s => 8 * (s i).length + 1 := by
  refine DetN.loop _ (topT i fun o => o.isSome) (copy1_det i j k hij hik hjk) (fun s => (s i).length) ?_ _ ?_ _ ?_
    (fun _ => by omega)
  · intro s hs
    have hne : s i ≠ [] := by intro e; rw [e] at hs; simp at hs
    rw [copy1F, Function.update_self]
    rcases h : s i with _ | ⟨c, l⟩
    · exact absurd h hne
    · simp
  · intro s
    rcases hs : s i with _ | ⟨c, l⟩
    · simp only [List.head?_nil, Option.isSome_none, Bool.false_eq_true, if_false]
      unfold copy2F
      rw [hs]
      funext x
      by_cases hxi : x = i
      · subst hxi; simp [hs]
      · by_cases hxj : x = j
        · subst hxj; simp [Function.update_of_ne hxi, Function.update_of_ne hjk]
        · by_cases hxk : x = k
          · subst hxk; simp [Function.update_of_ne hxi]
          · simp [Function.update_of_ne hxi, Function.update_of_ne hxj, Function.update_of_ne hxk]
    · simp only [List.head?_cons, Option.isSome_some, if_true]
      have e1 : (copy1F i j k s) i = l := by simp [copy1F, hs]
      have e2 : (copy1F i j k s) j = c :: s j := by
        simp [copy1F, Function.update_of_ne hij.symm, Function.update_of_ne hjk, topS, hs]
      have e3 : (copy1F i j k s) k = c :: s k := by
        simp [copy1F, Function.update_of_ne hik.symm, topS, hs]
      unfold copy2F
      rw [e1, e2, e3, hs]
      funext x
      by_cases hxi : x = i
      · subst hxi; simp
      · by_cases hxj : x = j
        · subst hxj; simp [Function.update_of_ne hxi, Function.update_of_ne hjk]
        · by_cases hxk : x = k
          · subst hxk; simp [Function.update_of_ne hxi]
          · simp [Function.update_of_ne hxi, Function.update_of_ne hxj, Function.update_of_ne hxk, copy1F]
  · intro s hs
    have hne : s i ≠ [] := by intro e; rw [e] at hs; simp at hs
    have : (copy1F i j k s i).length + 1 = (s i).length := by
      rw [copy1F, Function.update_self]
      rcases h : s i with _ | ⟨c, l⟩
      · exact absurd h hne
      · simp
    omega

/-! ### Popping while a predicate holds -/

/-- Pop while the top of `i` satisfies `p`. -/
def popWhile (i : Fin r) (p : Sym → Bool) : SCode r := .loop _ _ (topT i fun o => o.any p) (.op _ _ (popI i))

theorem popWhile_det (i : Fin r) (p : Sym → Bool) :
    DetN (popWhile i p) (fun s => Function.update s i ((s i).dropWhile p)) fun s => 2 * (s i).length + 1 := by
  refine DetN.loop _ (topT i fun o => o.any p) (DetN.pop i) (fun s => (s i).length) ?_ _ ?_ _ ?_
    (fun _ => by omega)
  · intro s hs
    have hne : s i ≠ [] := by intro e; rw [e] at hs; simp at hs
    rcases h : s i with _ | ⟨c, l⟩
    · exact absurd h hne
    · simp [h]
  · intro s
    by_cases ht : (s i).head?.any p = true
    · rw [if_pos ht]
      rcases hs : s i with _ | ⟨c, l⟩
      · rw [hs] at ht; simp at ht
      · have hc : p c = true := by rw [hs] at ht; simpa using ht
        rw [List.dropWhile_cons_of_pos hc]; simp [hs]
    · rw [if_neg ht]
      rcases hs : s i with _ | ⟨c, l⟩
      · rw [List.dropWhile_nil]; exact Function.update_eq_self_iff.mpr hs.symm
      · have hc : ¬ p c = true := by rw [hs] at ht; simpa using ht
        rw [List.dropWhile_cons_of_neg hc, ← hs]; simp
  · intro s hs
    have hne : s i ≠ [] := by intro e; rw [e] at hs; simp at hs
    rcases h : s i with _ | ⟨c, l⟩
    · exact absurd h hne
    · simp [h]; omega

/-! ### Pushing a fixed list of symbols -/

/-- Push `a :: l`, so that `a` ends on top. -/
def pushSyms (i : Fin r) : Sym → List Sym → SCode r
  | a, [] => .op _ _ (pushI i a)
  | a, b :: l => .seq (pushSyms i b l) (.op _ _ (pushI i a))

theorem pushSyms_det (i : Fin r) : ∀ (a : Sym) (l : List Sym),
    DetN (pushSyms i a l) (fun s => Function.update s i ((a :: l) ++ s i)) fun _ => l.length + 1
  | a, [] => DetN.push i a
  | a, b :: l => by
    refine (DetN.congr ((pushSyms_det i b l).seq (DetN.push i a)) (fun s => ?_)).mono (fun s => by simp)
    simp

end

end RM

end RegularSampling
