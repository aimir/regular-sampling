/-
  M5, layer LV: natural-number arithmetic on items (bits, least significant first). Reference functions in Lean with
  their value lemmas, and VM programs with specifications.
-/
import RegularSampling.Machine.RM.VMLin

namespace RegularSampling

namespace RM

noncomputable section

/-! ### Generic fold bounds -/

theorem foldN_const (G : Bool → VS → VS) (k : ℕ) : ∀ (x : List Bool) (t : VS), foldN G (fun _ _ _ => k) x t ≤ k
  | [], _ => Nat.zero_le _
  | b :: x, t => max_le le_rfl (foldN_const G k x (G b t))

theorem foldS_le_lin (G : Bool → VS → VS) (σ : Bool → ℕ → VS → ℕ) (pre : VS → Prop) (A g : ℕ) (hA : 1 ≤ A)
    (hpre : ∀ b t, pre t → pre (G b t)) (hσ : ∀ b ℓ t, pre t → σ b ℓ t ≤ A * (ℓ + vsize t + 2))
    (hg : ∀ b t, pre t → vsize (G b t) ≤ vsize t + g) :
    ∀ (x : List Bool) (t : VS), pre t → foldS G σ x t ≤ A * ((g + 2) * x.length + vsize t + 2)
  | [], t, _ => by simp [foldS]; nlinarith
  | b :: x, t, ht => by
    rw [foldS]
    have ih := foldS_le_lin G σ pre A g hA hpre hσ hg x (G b t) (hpre b t ht)
    have h1 := hσ b x.length t ht
    have h2 := hg b t ht
    simp only [List.length_cons]
    have key : ∀ X Y, X ≤ Y → X ≤ A * Y := fun X Y h => h.trans (Nat.le_mul_of_pos_left Y hA)
    rw [mul_add (g + 2) x.length 1, mul_one]
    have hl : x.length ≤ (g + 2) * x.length := Nat.le_mul_of_pos_left _ (by omega)
    refine max_le (key _ _ (by omega)) (max_le (h1.trans (Nat.mul_le_mul_left _ (by omega))) (ih.trans ?_))
    exact Nat.mul_le_mul_left _ (by omega)

/-! ### Values -/

@[simp] theorem bitsVal_nil : bitsVal [] = 0 := rfl

theorem bitsVal_cons' (a : Bool) (l : List Bool) : bitsVal (a :: l) = a.toNat + 2 * bitsVal l := by
  cases a <;> simp [bitsVal]

theorem bitsVal_append (l m : List Bool) : bitsVal (l ++ m) = bitsVal l + 2 ^ l.length * bitsVal m := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.cons_append, bitsVal_cons', bitsVal_cons', ih, List.length_cons, pow_succ]; ring

theorem bitsVal_replicate_false (k : ℕ) : bitsVal (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, bitsVal_cons', ih]; rfl

theorem bitsVal_pad (l : List Bool) (k : ℕ) : bitsVal (l ++ List.replicate k false) = bitsVal l := by
  rw [bitsVal_append, bitsVal_replicate_false]; simp

/-! ### Addition: reference -/

/-- One full-adder step: (sum bit, carry). -/
def addStep (a b c : Bool) : Bool × Bool := (xor (xor a b) c, (a && b) || (c && xor a b))

/-- The carry item. -/
def citem (c : Bool) : List Bool := if c then [true] else []

/-- The carry bit of an item. -/
def cbit (l : List Bool) : Bool := l.headD false

@[simp] theorem cbit_citem (c : Bool) : cbit (citem c) = c := by cases c <;> rfl

/-- A one-bit-state transducer over the bits of `x` and `y` (zero past its end): outputs in order, final state. -/
def zipLoop (st : Bool → Bool → Bool → Bool × Bool) : List Bool → List Bool → Bool → List Bool × Bool
  | [], _, c => ([], c)
  | a :: x, y, c =>
    let p := st a (y.headD false) c
    let q := zipLoop st x y.tail p.2
    (p.1 :: q.1, q.2)

/-- Ripple-carry addition. -/
abbrev addLoop := zipLoop addStep

theorem addLoop_val : ∀ (x y : List Bool) (c : Bool), y.length ≤ x.length →
    bitsVal (addLoop x y c).1 + 2 ^ x.length * (addLoop x y c).2.toNat = bitsVal x + bitsVal y + c.toNat
  | [], y, c, h => by
    have : y = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this; simp [addLoop, zipLoop]
  | a :: x, y, c, h => by
    simp only [addLoop, zipLoop]
    rcases y with _ | ⟨b, y⟩
    · have ih := addLoop_val x [] (addStep a false c).2 (by simp)
      simp only [List.headD_nil, List.tail_nil, bitsVal_cons', List.length_cons, pow_succ] at ih ⊢
      cases a <;> cases c <;> simp [addStep] at ih ⊢ <;> nlinarith
    · have ih := addLoop_val x y (addStep a b c).2 (by simpa using h)
      simp only [List.headD_cons, List.tail_cons, bitsVal_cons', List.length_cons, pow_succ] at ih ⊢
      cases a <;> cases b <;> cases c <;> simp [addStep] at ih ⊢ <;> nlinarith

theorem zipLoop_length (st : Bool → Bool → Bool → Bool × Bool) :
    ∀ (x y : List Bool) (c : Bool), (zipLoop st x y c).1.length = x.length
  | [], _, _ => rfl
  | a :: x, y, c => by simp [zipLoop, zipLoop_length st x]

theorem addLoop_length (x y : List Bool) (c : Bool) : (addLoop x y c).1.length = x.length := zipLoop_length _ x y c

/-- Addition of bit lists. -/
def natAdd (x y : List Bool) : List Bool :=
  (addLoop (x ++ List.replicate y.length false) y false).1 ++ citem (addLoop (x ++ List.replicate y.length false) y false).2

theorem bitsVal_natAdd (x y : List Bool) : bitsVal (natAdd x y) = bitsVal x + bitsVal y := by
  have h := addLoop_val (x ++ List.replicate y.length false) y false (by simp)
  rw [bitsVal_pad] at h
  unfold natAdd
  rw [bitsVal_append, addLoop_length]
  cases hc : (addLoop (x ++ List.replicate y.length false) y false).2 <;>
    simp [hc, citem, bitsVal] at h ⊢ <;> omega

theorem length_natAdd (x y : List Bool) : (natAdd x y).length ≤ x.length + y.length + 1 := by
  unfold natAdd
  rw [List.length_append, addLoop_length]
  cases (addLoop (x ++ List.replicate y.length false) y false).2 <;> simp [citem]

/-! ### Addition: zero-padding -/

/-- The zero-padding body: push `false` onto the item two below the top. -/
def padBody : Bool → VCode := fun _ => progL [.roll 2, .consB false, .bury 2]

/-- Its action below the top item. -/
def padG : Bool → VS → VS := fun _ t => match t with | y :: xr :: R => y :: (false :: xr) :: R | t => t

theorem padBody_spec (b : Bool) : Spec (padBody b) (fun vs => vs ≠ [] ∧ 2 ≤ vs.tail.length)
    (fun vs => vs.headD [] :: padG b vs.tail) (fun _ => 5)
    (fun vs => 1080 * ((vs.headD []).length + vsize vs.tail + 2)) := by
  refine (Spec.progLin _ _).mono (fun _ _ => trivial) (fun vs hv => ?_) (fun _ _ => le_rfl) (fun vs hv => ?_)
  · obtain ⟨hne, hl⟩ := hv
    rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨z, R⟩⟩⟩
    · exact absurd rfl hne
    · simp at hl
    · simp at hl
    · simp [Ins.sem, padG]
  · rcases vs with _ | ⟨x, t⟩
    · exact absurd rfl hv.1
    · simp only [spB, Ins.spc, Ins.grow, List.headD_cons, List.tail_cons, vsize_cons]
      norm_num
      omega

theorem padG_fold (R : VS) : ∀ (y y' xr : List Bool),
    y.foldl (fun t b => padG b t) (y' :: xr :: R) = y' :: (List.replicate y.length false ++ xr) :: R
  | [], y', xr => by simp
  | b :: y, y', xr => by
    rw [List.foldl_cons, show padG b (y' :: xr :: R) = y' :: (false :: xr) :: R from rfl,
      padG_fold R y y' (false :: xr)]
    simp [List.replicate_succ']

theorem padFold_spec : Spec (foldTop padBody) (fun vs => vs ≠ [] ∧ 2 ≤ vs.tail.length) (foldTopV padG)
    (fun vs => ((vs.headD []).length + 1) * (foldN padG (fun _ _ _ => 5) (vs.headD []) vs.tail + 4) + 1)
    (fun vs => foldS padG (fun _ ℓ t => 1080 * (ℓ + vsize t + 2)) (vs.headD []) vs.tail) :=
  Spec.foldTop padBody (fun t => 2 ≤ t.length) padG (fun _ _ _ => 5) (fun _ ℓ t => 1080 * (ℓ + vsize t + 2))
    padBody_spec (fun b t ht => by rcases t with _ | ⟨y, _ | ⟨xr, R⟩⟩ <;> simp_all [padG])

/-- Zero-extend the top item to at least the length of the second. -/
def padP : VCode := .seq (progL [.rev, .roll 1, .dup]) (.seq (foldTop padBody) (progL [.roll 1, .rev]))

theorem padP_spec : Spec padP (fun vs => 2 ≤ vs.length)
    (fun vs => (vs.headD [] ++ List.replicate (vs.tail.headD []).length false) :: vs.tail)
    (fun vs => 20 * (vsize vs + 1)) (fun vs => 10000 * (vsize vs + 1)) := by
  have h := (Spec.progLin [.rev, .roll 1, .dup] (fun vs => 2 ≤ vs.length)).seq
    (padFold_spec.seq (Spec.progLin [.roll 1, .rev] (fun _ => True)) (fun _ _ => trivial)) (fun vs hv => by
      rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
      · simp at hv
      · simp at hv
      · simp [Ins.sem])
  refine h.mono (fun _ h => h) (fun vs hv => ?_) (fun vs hv => ?_) (fun vs hv => ?_)
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    · simp at hv
    · simp at hv
    · simp [Ins.sem, foldTopV, padG_fold]
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    · simp at hv
    · simp at hv
    · simp only [runL_cons, runL_nil, Ins.sem, revV_cons, rollV_one, dupV_cons, List.headD_cons, List.tail_cons]
      have := Nat.mul_le_mul_left (y.length + 1) (Nat.add_le_add_right (foldN_const padG 5 y (y :: x.reverse :: R)) 4)
      rw [vsize_cons, vsize_cons]
      simp only [List.length_cons, List.length_nil]
      omega
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    · simp at hv
    · simp at hv
    · simp only [runL_cons, runL_nil, Ins.sem, revV_cons, rollV_one, dupV_cons, List.headD_cons, List.tail_cons]
      have hf := foldS_le_lin padG (fun _ ℓ t => 1080 * (ℓ + vsize t + 2)) (fun t => 2 ≤ t.length) 1080 1
        (by norm_num) (fun b t ht => by rcases t with _ | ⟨y, _ | ⟨xr, R⟩⟩ <;> simp_all [padG])
        (fun b ℓ t _ => le_rfl)
        (fun b t ht => by
          rcases t with _ | ⟨y, _ | ⟨xr, R⟩⟩
          · simp at ht
          · simp at ht
          · simp only [padG, vsize_cons, List.length_cons]; omega)
        y (y :: x.reverse :: R) (by simp)
      simp only [foldTopV, padG_fold, spB, Ins.spc, Ins.grow, runL_cons, runL_nil, Ins.sem, rollV_one, revV_cons,
        List.headD_cons, List.tail_cons] at hf ⊢
      simp only [vsize_cons, List.length_append, List.length_replicate, List.length_reverse] at hf ⊢
      norm_num
      omega

/-! ### Addition: the ripple-carry loop -/

variable (st : Bool → Bool → Bool → Bool × Bool)

/-- Replace the state and emit the output bit, on `ci :: x :: y :: zr :: R`. -/
def addL (a b c : Bool) : List Ins :=
  [.drop, .push (citem (st a b c).2), .bury 2, .roll 3, .consB (st a b c).1, .bury 3]

/-- With `y`'s bit `b` known: branch on the state. -/
def addH (a b : Bool) : VCode :=
  .seq (progL [.roll 2]) (.ite _ _ (vmTest kOne) (progL (addL st a b true)) (progL (addL st a b false)))

/-- The loop body for bit `a` of `x`, on `x :: y :: ci :: zr :: R`. -/
def addBody (a : Bool) : VCode :=
  .seq (progL [.roll 1]) (.ite _ _ (vmTest kOne) (.seq (progL [.tailB, .bury 1]) (addH st a true))
    (.seq (progL [.tailB, .bury 1]) (addH st a false)))

/-- Its action below the top item. -/
def addG (a : Bool) : VS → VS
  | y :: ci :: zr :: R =>
    y.tail :: citem (st a (y.headD false) (cbit ci)).2 :: ((st a (y.headD false) (cbit ci)).1 :: zr) :: R
  | t => t

theorem kOne_vhead (x : List Bool) (t : VS) : kOne (vhead (x :: t)) = cbit x := by
  rcases x with _ | ⟨b, x⟩
  · rfl
  · cases b <;> rfl

theorem spB_addL (a b c : Bool) : spB (addL st a b c) ≤ 21600 := by
  have h : (citem (st a b c).2).length ≤ 1 := by cases (st a b c).2 <;> simp [citem]
  simp only [spB, addL, Ins.spc, Ins.grow]
  simp only [Nat.max_def]
  split_ifs <;> omega

theorem addH_spec (a b : Bool) : Spec (addH st a b) (fun vs => 4 ≤ vs.length)
    (fun vs => match vs with
      | x :: y :: ci :: zr :: R => x :: y :: citem (st a b (cbit ci)).2 :: ((st a b (cbit ci)).1 :: zr) :: R
      | vs => vs)
    (fun _ => 12) (fun vs => 30000 * (vsize vs + 2)) := by
  have h := (Spec.progLin [.roll 2] (fun vs => 4 ≤ vs.length)).seq
    (Spec.ite (pre := fun vs => 4 ≤ vs.length) kOne (Spec.progLin (addL st a b true) _)
      (Spec.progLin (addL st a b false) _)
      (fun _ _ _ => trivial) (fun _ _ _ => trivial)) (fun vs hv => by rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨c, _ | ⟨z, R⟩⟩⟩⟩ <;> simp_all [Ins.sem])
  refine h.mono (fun _ h => h) (fun vs hv => ?_) (fun vs hv => ?_) (fun vs hv => ?_)
  · rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨ci, _ | ⟨zr, R⟩⟩⟩⟩
    all_goals try (simp at hv)
    simp only [runL_cons, runL_nil, Ins.sem, rollV_two, kOne_vhead]
    cases hc : cbit ci <;> simp [addL, Ins.sem]
  · split_ifs <;> simp [addL]
  · rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨ci, _ | ⟨zr, R⟩⟩⟩⟩
    all_goals try (simp at hv)
    simp only [runL_cons, runL_nil, Ins.sem, rollV_two]
    have e1 := spB_addL st a b true
    have e2 := spB_addL st a b false
    have e3 : spB [Ins.roll 2] = 90 := by simp [spB, Ins.spc, Ins.grow]
    rw [e3]
    have hv : vsize (ci :: x :: y :: zr :: R) = vsize (x :: y :: ci :: zr :: R) := by simp only [vsize_cons]; omega
    rw [hv]
    split_ifs
    · refine max_le (by omega) (max_le (by omega) ((Nat.mul_le_mul_right _ e1).trans (by omega)))
    · refine max_le (by omega) (max_le (by omega) ((Nat.mul_le_mul_right _ e2).trans (by omega)))

theorem addBody_spec (a : Bool) : Spec (addBody st a) (fun vs => vs ≠ [] ∧ 3 ≤ vs.tail.length)
    (fun vs => vs.headD [] :: addG st a vs.tail) (fun _ => 25) (fun vs => 30000 * (vsize vs + 2)) := by
  have hT := (Spec.progLin [.tailB, .bury 1] (fun vs => 4 ≤ vs.length ∧ kOne (vhead vs) = true)).seq
    (addH_spec st a true)
    (fun vs hv => by obtain ⟨h1, -⟩ := hv; rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨c, _ | ⟨z, R⟩⟩⟩⟩ <;>
      simp_all [Ins.sem] <;> (rcases x with _ | ⟨b, x⟩ <;> simp [Ins.sem]))
  have hF := (Spec.progLin [.tailB, .bury 1] (fun vs => 4 ≤ vs.length ∧ kOne (vhead vs) = false)).seq
    (addH_spec st a false)
    (fun vs hv => by obtain ⟨h1, -⟩ := hv; rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨c, _ | ⟨z, R⟩⟩⟩⟩ <;>
      simp_all [Ins.sem] <;> (rcases x with _ | ⟨b, x⟩ <;> simp [Ins.sem]))
  have h := (Spec.progLin [.roll 1] (fun vs => vs ≠ [] ∧ 3 ≤ vs.tail.length)).seq
    (Spec.ite (pre := fun vs => 4 ≤ vs.length) kOne hT hF (fun vs hv hk => ⟨hv, hk⟩) (fun vs hv hk => ⟨hv, hk⟩))
    (fun vs hv => by obtain ⟨h1, h2⟩ := hv; rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨c, _ | ⟨z, R⟩⟩⟩⟩ <;> simp_all [Ins.sem])
  refine h.mono (fun _ h => h) (fun vs hv => ?_) (fun vs hv => ?_) (fun vs hv => ?_)
  · obtain ⟨h1, h2⟩ := hv
    rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨ci, _ | ⟨zr, R⟩⟩⟩⟩
    all_goals try (simp at h1 h2)
    simp only [runL_cons, runL_nil, Ins.sem, rollV_one, kOne_vhead]
    rcases y with _ | ⟨b, y⟩
    · simp [cbit, tailBV, addG]
    · cases b <;> simp [cbit, addG]
  · split_ifs <;> simp
  · obtain ⟨h1, h2⟩ := hv
    rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨ci, _ | ⟨zr, R⟩⟩⟩⟩
    all_goals try (simp at h1 h2)
    simp only [runL_cons, runL_nil, Ins.sem, rollV_one, kOne_vhead]
    have e1 : spB [Ins.roll 1] = 60 := by simp [spB, Ins.spc, Ins.grow]
    have e2 : spB [Ins.tailB, Ins.bury 1] = 60 := by simp [spB, Ins.spc, Ins.grow]
    rw [e1, e2]
    rcases y with _ | ⟨b, y⟩
    · simp only [cbit, List.headD_nil, Bool.false_eq_true, if_false, tailBV_nil, buryV_one, vsize_cons]
      refine max_le (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
    · simp only [vsize_cons, List.length_cons]
      split_ifs <;> simp only [tailBV_cons, buryV_one, vsize_cons] <;>
        exact max_le (by omega) (max_le (by omega) (max_le (by omega) (by omega)))

theorem addG_fold (R : VS) : ∀ (x y zr : List Bool) (c : Bool),
    x.foldl (fun t a => addG st a t) (y :: citem c :: zr :: R) =
      y.drop x.length :: citem (zipLoop st x y c).2 :: ((zipLoop st x y c).1.reverse ++ zr) :: R
  | [], y, zr, c => by simp [zipLoop]
  | a :: x, y, zr, c => by
    rw [List.foldl_cons]
    have e : addG st a (y :: citem c :: zr :: R) =
        y.tail :: citem (st a (y.headD false) c).2 :: ((st a (y.headD false) c).1 :: zr) :: R := by
      simp [addG]
    rw [e, addG_fold R x y.tail _ _]
    simp [zipLoop, List.drop_drop, List.tail_drop, Nat.add_comm]

theorem vsize_addG (a : Bool) (t : VS) : vsize (addG st a t) ≤ vsize t + 2 := by
  rcases t with _ | ⟨y, _ | ⟨ci, _ | ⟨zr, R⟩⟩⟩
  all_goals try (simp [addG])
  simp only [vsize_cons, List.length_cons]
  have h1 : ∀ c : Bool, (citem c).length ≤ 1 := fun c => by cases c <;> simp [citem]
  have h2 : y.tail.length ≤ y.length := by simp
  have := h1 (st a (y.head?.getD false) (cbit ci)).2
  have := h1 (st a (y.headD false) (cbit ci)).2
  omega

theorem addFold_spec : Spec (foldTop (addBody st)) (fun vs => vs ≠ [] ∧ 3 ≤ vs.tail.length) (foldTopV (addG st))
    (fun vs => ((vs.headD []).length + 1) * (foldN (addG st) (fun _ _ _ => 25) (vs.headD []) vs.tail + 4) + 1)
    (fun vs => foldS (addG st) (fun _ ℓ t => 30000 * (ℓ + vsize t + 3)) (vs.headD []) vs.tail) :=
  Spec.foldTop (addBody st) (fun t => 3 ≤ t.length) (addG st) (fun _ _ _ => 25) (fun _ ℓ t => 30000 * (ℓ + vsize t + 3))
    (fun b => (addBody_spec st b).mono (fun _ h => h) (fun _ _ => rfl) (fun _ _ => le_rfl) (fun vs hv => by
      rcases vs with _ | ⟨x, t⟩
      · exact absurd rfl hv.1
      · simp [vsize_cons]; omega))
    (fun b t ht => by rcases t with _ | ⟨y, _ | ⟨ci, _ | ⟨zr, R⟩⟩⟩ <;> simp_all [addG])

/-! ### Addition: the program -/

theorem foldl_pres {α β : Type} (P : β → Prop) (f : β → α → β) (h : ∀ b a, P b → P (f b a)) :
    ∀ (l : List α) (b : β), P b → P (l.foldl f b)
  | [], _, hb => hb
  | a :: l, b, hb => foldl_pres P f h l (f b a) (h b a hb)

/-- **The transducer core**: `x :: y :: R ↦ citem c :: outs.reverse :: R`, for `x` zero-padded to `y`'s length. -/
def zipCoreP : VCode :=
  .seq padP (.seq (progL [.push [], .push [], .roll 2, .roll 3, .roll 1]) (.seq (foldTop (addBody st)) (progL [.drop])))

/-- The transducer's run on `x` (zero-padded) and `y`. -/
def zipRun (x y : List Bool) : List Bool × Bool := zipLoop st (x ++ List.replicate y.length false) y false

theorem zipRun_length (x y : List Bool) : (zipRun st x y).1.length = x.length + y.length := by
  simp [zipRun, zipLoop_length]

theorem zipCore_spec : Spec (zipCoreP st) (fun vs => 2 ≤ vs.length)
    (fun vs => citem (zipRun st (vs.headD []) (vs.tail.headD [])).2 ::
      (zipRun st (vs.headD []) (vs.tail.headD [])).1.reverse :: vs.tail.tail)
    (fun vs => 90 * (vsize vs + 1)) (fun vs => 400000 * (vsize vs + 1)) := by
  have h3 := (addFold_spec st).seq (Spec.progLin [.drop] (fun _ => True)) (fun _ _ => trivial)
  have h2 := (Spec.progLin [.push [], .push [], .roll 2, .roll 3, .roll 1] (fun vs => 2 ≤ vs.length)).seq h3
    (fun vs hv => by rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩ <;> simp_all [Ins.sem])
  have h := padP_spec.seq h2 (fun vs hv => by rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩ <;> simp_all)
  refine h.mono (fun _ h => h) (fun vs hv => ?_) (fun vs hv => ?_) (fun vs hv => ?_)
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    all_goals try (simp at hv)
    have hf := addG_fold st R (x ++ List.replicate y.length false) y [] false
    simp only [citem, Bool.false_eq_true, if_false] at hf
    simp only [List.headD_cons, List.tail_cons, runL_cons, runL_nil, Ins.sem, rollV_two, rollV_three, rollV_one,
      foldTopV, hf, List.tail_cons, zipRun, List.append_nil]
    rfl
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    all_goals try (simp at hv)
    have hn := Nat.mul_le_mul_left ((x ++ List.replicate y.length false).length + 1)
      (Nat.add_le_add_right (foldN_const (addG st) 25 (x ++ List.replicate y.length false) (y :: [] :: [] :: R)) 4)
    simp only [List.headD_cons, List.tail_cons, runL_cons, runL_nil, Ins.sem, rollV_two, rollV_three, rollV_one,
      List.length_cons, List.length_nil] at hn ⊢
    simp only [List.length_append, List.length_replicate] at hn ⊢
    simp only [vsize_cons]
    omega
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    all_goals try (simp at hv)
    have hfS := foldS_le_lin (addG st) (fun _ ℓ t => 30000 * (ℓ + vsize t + 3)) (fun t => 3 ≤ t.length) 60000 2
      (by norm_num) (fun b t ht => by rcases t with _ | ⟨y', _ | ⟨c', _ | ⟨z', R'⟩⟩⟩ <;> simp_all [addG])
      (fun b ℓ t _ => by omega) (fun b t _ => vsize_addG st b t)
      (x ++ List.replicate y.length false) (y :: [] :: [] :: R) (by simp)
    have hf := addG_fold st R (x ++ List.replicate y.length false) y [] false
    simp only [citem, Bool.false_eq_true, if_false] at hf
    have hlen := zipLoop_length st (x ++ List.replicate y.length false) y false
    have hc : ∀ c : Bool, (if c = true then [true] else ([] : List Bool)).length ≤ 1 := fun c => by cases c <;> simp
    have hd : (y.drop (x ++ List.replicate y.length false).length).length ≤ y.length := by simp
    have e1 : spB [Ins.push [], Ins.push [], Ins.roll 2, Ins.roll 3, Ins.roll 1] = 4800 := by
      simp [spB, Ins.spc, Ins.grow]
    have e2 : spB [Ins.drop] = 1 := by simp [spB, Ins.spc, Ins.grow]
    simp only [List.headD_cons, List.tail_cons, runL_cons, runL_nil, Ins.sem, rollV_two, rollV_three, rollV_one,
      foldTopV, hf, e1, e2] at hfS ⊢
    simp only [vsize_cons, List.length_append, List.length_replicate, List.length_reverse, List.append_nil,
      List.length_nil] at hfS hlen hd ⊢
    have := hc (zipLoop st (x ++ List.replicate y.length false) y false).2
    exact max_le (by omega) (max_le (by omega) (max_le (hfS.trans (by omega)) (by omega)))

/-- **Addition**: `x :: y :: R ↦ (x + y) :: R`. -/
def addP : VCode :=
  .seq (zipCoreP addStep) (.ite _ _ (vmTest kOne) (progL [.drop, .consB true, .rev]) (progL [.drop, .rev]))

theorem addP_spec : Spec addP (fun vs => 2 ≤ vs.length)
    (fun vs => natAdd (vs.headD []) (vs.tail.headD []) :: vs.tail.tail)
    (fun vs => 100 * (vsize vs + 1)) (fun vs => 400000 * (vsize vs + 1)) := by
  have hfin := Spec.ite (pre := fun vs => 1 ≤ vs.length) kOne (Spec.progLin [.drop, .consB true, .rev] (fun _ => True))
    (Spec.progLin [.drop, .rev] (fun _ => True)) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  have h := (zipCore_spec addStep).seq hfin (fun vs hv => by simp)
  refine h.mono (fun _ h => h) (fun vs hv => ?_) (fun vs hv => ?_) (fun vs hv => ?_)
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    all_goals try (simp at hv)
    simp only [List.headD_cons, List.tail_cons, kOne_vhead, cbit_citem]
    unfold natAdd
    cases hc : (zipRun addStep x y).2 <;> simp [Ins.sem, citem, zipRun] at hc ⊢ <;> simp [hc]
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    all_goals try (simp at hv)
    split_ifs <;> simp only [List.length_cons, List.length_nil, vsize_cons] <;> omega
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    all_goals try (simp at hv)
    have hl := zipRun_length addStep x y
    have hc : ∀ c : Bool, (citem c).length ≤ 1 := fun c => by cases c <;> simp [citem]
    have := hc (zipRun addStep x y).2
    have e3 : spB [Ins.drop, Ins.consB true, Ins.rev] = 3 := by simp [spB, Ins.spc, Ins.grow]
    have e4 : spB [Ins.drop, Ins.rev] = 1 := by simp [spB, Ins.spc, Ins.grow]
    simp only [List.headD_cons, List.tail_cons, e3, e4, vsize_cons, List.length_reverse] at hl ⊢
    split_ifs <;> exact max_le (by omega) (max_le (by omega) (by omega))

/-! ### Subtraction and comparison -/

/-- One full-subtractor step: (difference bit, borrow). -/
def subStep (a b c : Bool) : Bool × Bool := (xor (xor a b) c, (!a && b) || (c && !(xor a b)))

theorem subLoop_val : ∀ (x y : List Bool) (c : Bool), y.length ≤ x.length →
    bitsVal (zipLoop subStep x y c).1 + bitsVal y + c.toNat =
      bitsVal x + 2 ^ x.length * (zipLoop subStep x y c).2.toNat
  | [], y, c, h => by
    have : y = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this; simp [zipLoop]
  | a :: x, y, c, h => by
    simp only [zipLoop]
    rcases y with _ | ⟨b, y⟩
    · have ih := subLoop_val x [] (subStep a false c).2 (by simp)
      simp only [List.headD_nil, List.tail_nil, bitsVal_cons', List.length_cons, pow_succ] at ih ⊢
      cases a <;> cases c <;> simp [subStep] at ih ⊢ <;> nlinarith
    · have ih := subLoop_val x y (subStep a b c).2 (by simpa using h)
      simp only [List.headD_cons, List.tail_cons, bitsVal_cons', List.length_cons, pow_succ] at ih ⊢
      cases a <;> cases b <;> cases c <;> simp [subStep] at ih ⊢ <;> nlinarith

theorem bitsVal_lt_pow (l : List Bool) : bitsVal l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [bitsVal_cons', List.length_cons, pow_succ]; cases a <;> simp <;> omega

/-- The borrow of `x − y` is `x < y`. -/
theorem zipRun_sub (x y : List Bool) :
    (zipRun subStep x y).2 = decide (bitsVal x < bitsVal y) ∧
      ((zipRun subStep x y).2 = false → bitsVal (zipRun subStep x y).1 = bitsVal x - bitsVal y) := by
  have h := subLoop_val (x ++ List.replicate y.length false) y false (by simp)
  have hb := bitsVal_lt_pow (zipLoop subStep (x ++ List.replicate y.length false) y false).1
  rw [zipLoop_length] at hb
  rw [bitsVal_pad] at h
  unfold zipRun
  cases hc : (zipLoop subStep (x ++ List.replicate y.length false) y false).2
  · simp only [hc, Bool.toNat_false, mul_zero, add_zero, Bool.toNat_false] at h
    constructor
    · simp; omega
    · intro _; omega
  · simp only [hc, Bool.toNat_true, mul_one, Bool.toNat_false, add_zero] at h
    have hx : bitsVal x < 2 ^ (x ++ List.replicate y.length false).length := by
      have := bitsVal_lt_pow (x ++ List.replicate y.length false); rwa [bitsVal_pad] at this
    refine ⟨by simp; omega, fun h => by simp at h⟩

/-- **Comparison**: `x :: y :: R ↦ citem (x < y) :: R`. -/
def ltP : VCode := .seq (zipCoreP subStep) (progL [.roll 1, .drop])

theorem ltP_spec : Spec ltP (fun vs => 2 ≤ vs.length)
    (fun vs => citem (decide (bitsVal (vs.headD []) < bitsVal (vs.tail.headD []))) :: vs.tail.tail)
    (fun vs => 100 * (vsize vs + 1)) (fun vs => 400000 * (vsize vs + 1)) := by
  have h := (zipCore_spec subStep).seq (Spec.progLin [.roll 1, .drop] (fun _ => True)) (fun _ _ => trivial)
  refine h.mono (fun _ h => h) (fun vs hv => ?_) (fun vs hv => ?_) (fun vs hv => ?_)
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    all_goals try (simp at hv)
    simp [Ins.sem, (zipRun_sub x y).1]
  · simp only [List.length_cons, List.length_nil]; omega
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    all_goals try (simp at hv)
    have hl := zipRun_length subStep x y
    have hc : ∀ c : Bool, (citem c).length ≤ 1 := fun c => by cases c <;> simp [citem]
    have := hc (zipRun subStep x y).2
    have e : spB [Ins.roll 1, Ins.drop] = 60 := by simp [spB, Ins.spc, Ins.grow]
    simp only [List.headD_cons, List.tail_cons, e, vsize_cons, List.length_reverse] at hl ⊢
    exact max_le (by omega) (by omega)

/-- Truncated subtraction of bit lists. -/
def natSub (x y : List Bool) : List Bool := if (zipRun subStep x y).2 then [] else (zipRun subStep x y).1

theorem bitsVal_natSub (x y : List Bool) : bitsVal (natSub x y) = bitsVal x - bitsVal y := by
  obtain ⟨h1, h2⟩ := zipRun_sub x y
  unfold natSub
  cases hc : (zipRun subStep x y).2
  · simp [h2 hc]
  · rw [hc] at h1; simp at h1; simp; omega

theorem length_natSub (x y : List Bool) : (natSub x y).length ≤ x.length + y.length := by
  unfold natSub; split_ifs <;> simp [zipRun_length]

/-- **Truncated subtraction**: `x :: y :: R ↦ (x ∸ y) :: R`. -/
def subP : VCode :=
  .seq (zipCoreP subStep) (.ite _ _ (vmTest kOne) (progL [.drop, .drop, .push []]) (progL [.drop, .rev]))

theorem subP_spec : Spec subP (fun vs => 2 ≤ vs.length)
    (fun vs => natSub (vs.headD []) (vs.tail.headD []) :: vs.tail.tail)
    (fun vs => 100 * (vsize vs + 1)) (fun vs => 400000 * (vsize vs + 1)) := by
  have hfin := Spec.ite (pre := fun vs => 1 ≤ vs.length) kOne (Spec.progLin [.drop, .drop, .push []] (fun _ => True))
    (Spec.progLin [.drop, .rev] (fun _ => True)) (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  have h := (zipCore_spec subStep).seq hfin (fun vs hv => by simp)
  refine h.mono (fun _ h => h) (fun vs hv => ?_) (fun vs hv => ?_) (fun vs hv => ?_)
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    all_goals try (simp at hv)
    simp only [List.headD_cons, List.tail_cons, kOne_vhead, cbit_citem]
    unfold natSub
    cases hc : (zipRun subStep x y).2 <;> simp [Ins.sem]
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    all_goals try (simp at hv)
    split_ifs <;> simp only [List.length_cons, List.length_nil, vsize_cons] <;> omega
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    all_goals try (simp at hv)
    have hl := zipRun_length subStep x y
    have hc : ∀ c : Bool, (citem c).length ≤ 1 := fun c => by cases c <;> simp [citem]
    have := hc (zipRun subStep x y).2
    have e3 : spB [Ins.drop, Ins.drop, Ins.push []] = 2 := by simp [spB, Ins.spc, Ins.grow]
    have e4 : spB [Ins.drop, Ins.rev] = 1 := by simp [spB, Ins.spc, Ins.grow]
    simp only [List.headD_cons, List.tail_cons, e3, e4, vsize_cons, List.length_reverse] at hl ⊢
    split_ifs <;> exact max_le (by omega) (max_le (by omega) (by omega))

end

end RM

end RegularSampling
