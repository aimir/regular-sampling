/-
  M5, layer LV: canonical natural numbers (`Nat.bits`, no trailing zero bits), normalization, multiplication and
  division with remainder.
-/
import RegularSampling.Machine.RM.VMNat

namespace RegularSampling

namespace RM

noncomputable section

/-! ### Canonical bit lists -/

theorem bitsVal_bits (n : ℕ) : bitsVal (Nat.bits n) = n := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [Nat.bits_append_bit n b (fun hn => by by_contra hb; exact h ⟨hn, by simpa using hb⟩), bitsVal_cons', ih,
        Nat.bit_val]; ring

theorem bits_eq_nil_iff (n : ℕ) : n.bits = [] ↔ n = 0 := by
  constructor
  · intro h
    have := Nat.size_eq_bits_len n
    rw [h] at this
    exact Nat.size_eq_zero.mp this.symm
  · rintro rfl; exact Nat.zero_bits

/-- Drop the trailing zero bits. -/
def trimF (x : List Bool) : List Bool := (x.reverse.dropWhile (fun b => !b)).reverse

theorem trimF_cons (b : Bool) (x : List Bool) :
    trimF (b :: x) = if trimF x = [] then (if b then [true] else []) else b :: trimF x := by
  unfold trimF
  rw [List.reverse_cons]
  by_cases h : (x.reverse.dropWhile fun b => !b) = []
  · have e : (x.reverse ++ [b]).dropWhile (fun b => !b) = [b].dropWhile (fun b => !b) := by
      rw [List.dropWhile_append]; simp [h]
    rw [e, h]; cases b <;> simp
  · have e : (x.reverse ++ [b]).dropWhile (fun b => !b) = (x.reverse.dropWhile fun b => !b) ++ [b] := by
      rw [List.dropWhile_append]; simp [h]
    rw [e, if_neg (by simpa using h)]; simp

theorem trimF_eq_bits (x : List Bool) : trimF x = Nat.bits (bitsVal x) := by
  induction x with
  | nil => simp [trimF]
  | cons b x ih =>
    rw [trimF_cons, ih, bitsVal_cons']
    have e : b.toNat + 2 * bitsVal x = Nat.bit b (bitsVal x) := by rw [Nat.bit_val]; ring
    rw [e]
    by_cases h : bitsVal x = 0
    · rw [h]; cases b <;> simp
    · rw [if_neg (by rwa [bits_eq_nil_iff]), Nat.bits_append_bit _ _ (fun h' => absurd h' h)]

theorem length_trimF (x : List Bool) : (trimF x).length ≤ x.length := by
  unfold trimF; simp only [List.length_reverse]
  exact (List.dropWhile_suffix _).length_le.trans (by simp)

theorem length_bits_le (x : List Bool) : (Nat.bits (bitsVal x)).length ≤ x.length := by
  rw [← trimF_eq_bits]; exact length_trimF x

/-! ### Normalization on the VM -/

/-- The test "the top item starts with `0`". -/
def kZero : Option (Option Bool) → Bool := fun o => o == some (some false)

/-- Drop the leading zero bits of the top item. -/
def dropZerosP : VCode := .loop _ _ (vmTest kZero) (progL [.tailB])

/-- Its action. -/
def dropZerosV : VS → VS
  | [] => []
  | x :: t => x.dropWhile (fun b => !b) :: t

theorem dropZerosP_spec : Spec dropZerosP (fun _ => True) dropZerosV
    (fun vs => 4 * ((vs.headD []).length + 1)) (fun vs => vsize vs + 1) := by
  refine Spec.loop kZero (fun _ => True) ((Spec.progLin [.tailB] _).mono (fun _ _ => trivial) (fun _ _ => rfl)
    (fun _ _ => le_rfl) (fun vs _ => le_rfl)) (fun _ _ _ => trivial) (fun vs => (vs.headD []).length) ?_ _ ?_ _ _
    ?_ ?_ ?_ ?_
  · intro vs _ hk
    rcases vs with _ | ⟨_ | ⟨b, x⟩, t⟩
    · simp [kZero, vhead] at hk
    · simp [kZero, vhead] at hk
    · simp [Ins.sem]
  · intro vs _
    rcases vs with _ | ⟨_ | ⟨b, x⟩, t⟩
    · simp [kZero, vhead, dropZerosV]
    · simp [kZero, vhead, dropZerosV]
    · cases b <;> simp [kZero, vhead, dropZerosV, Ins.sem]
  · intro vs _ hk
    rcases vs with _ | ⟨_ | ⟨b, x⟩, t⟩
    · simp [kZero, vhead] at hk
    · simp [kZero, vhead] at hk
    · simp [Ins.sem]; omega
  · intro vs _; omega
  · intro vs _; omega
  · intro vs _ hk
    rcases vs with _ | ⟨_ | ⟨b, x⟩, t⟩
    · simp [kZero, vhead] at hk
    · simp [kZero, vhead] at hk
    · simp only [runL_cons, runL_nil, Ins.sem, tailBV_cons, vsize_cons, List.length_cons]
      have e : spB [Ins.tailB] = 1 := by simp [spB, Ins.spc, Ins.grow]
      rw [e]
      constructor <;> omega

/-- **Normalization**: `x :: R ↦ trimF x :: R`. -/
def trimP : VCode := .seq (progL [.rev]) (.seq dropZerosP (progL [.rev]))

theorem trimP_spec : Spec trimP (fun vs => 1 ≤ vs.length) (fun vs => trimF (vs.headD []) :: vs.tail)
    (fun vs => 4 * (vsize vs + 1) + 6) (fun vs => vsize vs + 2) := by
  have h := (Spec.progLin [.rev] (fun vs => 1 ≤ vs.length)).seq
    (dropZerosP_spec.seq (Spec.progLin [.rev] (fun _ => True)) (fun _ _ => trivial)) (fun _ _ => trivial)
  refine h.mono (fun _ h => h) (fun vs hv => ?_) (fun vs hv => ?_) (fun vs hv => ?_)
  · rcases vs with _ | ⟨x, t⟩
    · simp at hv
    · simp [Ins.sem, dropZerosV, trimF]
  · rcases vs with _ | ⟨x, t⟩
    · simp at hv
    · simp [Ins.sem, vsize_cons]; omega
  · rcases vs with _ | ⟨x, t⟩
    · simp at hv
    · have e : spB [Ins.rev] = 1 := by simp [spB, Ins.spc, Ins.grow]
      have hl := (List.dropWhile_suffix (fun b => !b) (l := x.reverse)).length_le
      simp only [runL_cons, runL_nil, Ins.sem, revV_cons, dropZerosV, e, vsize_cons, List.length_reverse] at hl ⊢
      refine max_le (by omega) (max_le (by omega) (by omega))

/-! ### Fold bounds under an invariant -/

theorem foldS_le_inv (G : Bool → VS → VS) (σ : Bool → ℕ → VS → ℕ) (J : ℕ → VS → Prop) (B : ℕ)
    (hJ : ∀ b ℓ t, J (ℓ + 1) t → J ℓ (G b t)) (hσ : ∀ b ℓ t, J (ℓ + 1) t → σ b ℓ t ≤ B)
    (hv : ∀ ℓ t, J ℓ t → vsize t + ℓ + 2 ≤ B) : ∀ (x : List Bool) (t : VS), J x.length t → foldS G σ x t ≤ B
  | [], t, ht => by have := hv 0 t ht; simp [foldS]; omega
  | b :: x, t, ht => by
    rw [foldS]
    have h1 := hv (x.length + 1) t ht
    exact max_le (by omega) (max_le (hσ b x.length t ht) (foldS_le_inv G σ J B hJ hσ hv x (G b t) (hJ b _ t ht)))

theorem foldN_le_inv (G : Bool → VS → VS) (β : Bool → ℕ → VS → ℕ) (J : ℕ → VS → Prop) (B : ℕ)
    (hJ : ∀ b ℓ t, J (ℓ + 1) t → J ℓ (G b t)) (hβ : ∀ b ℓ t, J (ℓ + 1) t → β b ℓ t ≤ B) :
    ∀ (x : List Bool) (t : VS), J x.length t → foldN G β x t ≤ B
  | [], _, _ => Nat.zero_le _
  | b :: x, t, ht => max_le (hβ b x.length t ht) (foldN_le_inv G β J B hJ hβ x (G b t) (hJ b _ t ht))

theorem foldl_pres_idx {α β : Type} (J : ℕ → β → Prop) (f : β → α → β) (h : ∀ b a ℓ, J (ℓ + 1) b → J ℓ (f b a)) :
    ∀ (l : List α) (b : β), J l.length b → J 0 (l.foldl f b)
  | [], _, hb => hb
  | a :: l, b, hb => foldl_pres_idx J f h l (f b a) (h b a l.length hb)

/-! ### Canonical addition and subtraction -/

/-- **Canonical addition**. -/
def addN : VCode := .seq addP trimP

theorem addN_spec : Spec addN (fun vs => 2 ≤ vs.length)
    (fun vs => Nat.bits (bitsVal (vs.headD []) + bitsVal (vs.tail.headD [])) :: vs.tail.tail)
    (fun vs => 120 * (vsize vs + 1)) (fun vs => 400000 * (vsize vs + 1)) := by
  have h := addP_spec.seq trimP_spec (fun vs hv => by simp)
  refine h.mono (fun _ h => h) (fun vs hv => ?_) (fun vs hv => ?_) (fun vs hv => ?_)
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    all_goals try (simp at hv)
    simp [trimF_eq_bits, bitsVal_natAdd]
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    all_goals try (simp at hv)
    have := length_natAdd x y
    simp only [List.headD_cons, List.tail_cons, vsize_cons] at this ⊢
    omega
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    all_goals try (simp at hv)
    have := length_natAdd x y
    simp only [List.headD_cons, List.tail_cons, vsize_cons] at this ⊢
    exact max_le le_rfl (by omega)

/-- **Canonical truncated subtraction**. -/
def subN : VCode := .seq subP trimP

theorem subN_spec : Spec subN (fun vs => 2 ≤ vs.length)
    (fun vs => Nat.bits (bitsVal (vs.headD []) - bitsVal (vs.tail.headD [])) :: vs.tail.tail)
    (fun vs => 120 * (vsize vs + 1)) (fun vs => 400000 * (vsize vs + 1)) := by
  have h := subP_spec.seq trimP_spec (fun vs hv => by simp)
  refine h.mono (fun _ h => h) (fun vs hv => ?_) (fun vs hv => ?_) (fun vs hv => ?_)
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    all_goals try (simp at hv)
    simp [trimF_eq_bits, bitsVal_natSub]
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    all_goals try (simp at hv)
    have := length_natSub x y
    simp only [List.headD_cons, List.tail_cons, vsize_cons] at this ⊢
    omega
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    all_goals try (simp at hv)
    have := length_natSub x y
    simp only [List.headD_cons, List.tail_cons, vsize_cons] at this ⊢
    exact max_le le_rfl (by omega)

theorem size_add_le (a b : ℕ) : Nat.size (a + b) ≤ max (Nat.size a) (Nat.size b) + 1 := by
  refine Nat.size_le.mpr ?_
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ Nat.size a ≤ 2 ^ max (Nat.size a) (Nat.size b) := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h2 : 2 ^ Nat.size b ≤ 2 ^ max (Nat.size a) (Nat.size b) := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  rw [pow_succ]; omega

theorem size_bitsVal_le (x : List Bool) : Nat.size (bitsVal x) ≤ x.length := Nat.size_le.mpr (bitsVal_lt_pow x)

theorem length_bits_add (x y : List Bool) :
    (Nat.bits (bitsVal x + bitsVal y)).length ≤ max x.length y.length + 1 := by
  rw [Nat.size_eq_bits_len]
  refine (size_add_le _ _).trans ?_
  have := size_bitsVal_le x
  have := size_bitsVal_le y
  omega

/-! ### Multiplication -/

/-- The multiplication body for a `1` bit, on `x :: y :: acc :: R`: `acc += y`, then `y := 2y`. -/
def nmulT : VCode := .seq (progL [.roll 1, .dup, .roll 3]) (.seq addN (progL [.bury 2, .consB false, .bury 1]))

/-- The multiplication body for a `0` bit: `y := 2y`. -/
def nmulF : VCode := progL [.roll 1, .consB false, .bury 1]

/-- The multiplication body. -/
def nmulBody (b : Bool) : VCode := if b then nmulT else nmulF

/-- Its action below the top item. -/
def nmulG (b : Bool) : VS → VS
  | y :: acc :: R => (false :: y) :: (if b then Nat.bits (bitsVal acc + bitsVal y) else acc) :: R
  | t => t

theorem nmulBody_spec (b : Bool) : Spec (nmulBody b) (fun vs => vs ≠ [] ∧ 2 ≤ vs.tail.length)
    (fun vs => vs.headD [] :: nmulG b vs.tail) (fun vs => 250 * ((vs.headD []).length + vsize vs.tail + 2))
    (fun vs => 2000000 * ((vs.headD []).length + vsize vs.tail + 2)) := by
  cases b
  · refine (Spec.progLin [.roll 1, .consB false, .bury 1] _).mono (fun _ _ => trivial) (fun vs hv => ?_)
      (fun vs hv => by simp only [List.length_cons, List.length_nil]; omega) (fun vs hv => ?_)
    · obtain ⟨h1, h2⟩ := hv
      rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨a, R⟩⟩⟩
      all_goals try (simp at h1 h2)
      simp [Ins.sem, nmulG]
    · rcases vs with _ | ⟨x, t⟩
      · exact absurd rfl hv.1
      · have e : spB [Ins.roll 1, Ins.consB false, Ins.bury 1] = 540 := by simp [spB, Ins.spc, Ins.grow]
        simp only [e, List.headD_cons, List.tail_cons, vsize_cons]; omega
  · have h := (Spec.progLin [.roll 1, .dup, .roll 3] (fun vs => vs ≠ [] ∧ 2 ≤ vs.tail.length)).seq
      (addN_spec.seq (Spec.progLin [.bury 2, .consB false, .bury 1] (fun _ => True)) (fun _ _ => trivial))
      (fun vs hv => by
        obtain ⟨h1, h2⟩ := hv
        rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨a, R⟩⟩⟩
        all_goals try (simp at h1 h2)
        simp [Ins.sem])
    refine h.mono (fun _ h => h) (fun vs hv => ?_) (fun vs hv => ?_) (fun vs hv => ?_)
    · obtain ⟨h1, h2⟩ := hv
      rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨a, R⟩⟩⟩
      all_goals try (simp at h1 h2)
      simp [Ins.sem, nmulG]
    · obtain ⟨h1, h2⟩ := hv
      rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨a, R⟩⟩⟩
      all_goals try (simp at h1 h2)
      simp only [runL_cons, runL_nil, Ins.sem, rollV_one, dupV_cons, rollV_three, List.headD_cons, List.tail_cons,
        vsize_cons, List.length_cons, List.length_nil]
      omega
    · obtain ⟨h1, h2⟩ := hv
      rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨a, R⟩⟩⟩
      all_goals try (simp at h1 h2)
      have e1 : spB [Ins.roll 1, Ins.dup, Ins.roll 3] = 720 := by simp [spB, Ins.spc, Ins.grow]
      have e2 : spB [Ins.bury 2, Ins.consB false, Ins.bury 1] = 720 := by simp [spB, Ins.spc, Ins.grow]
      have hl := length_bits_add a y
      simp only [runL_cons, runL_nil, Ins.sem, rollV_one, dupV_cons, rollV_three, List.headD_cons, List.tail_cons,
        e1, e2, vsize_cons] at hl ⊢
      refine max_le (by omega) (max_le (by omega) (by omega))

theorem nmulG_fold (R : VS) : ∀ (x y acc : List Bool),
    ∃ acc', x.foldl (fun t b => nmulG b t) (y :: acc :: R) = (List.replicate x.length false ++ y) :: acc' :: R ∧
      bitsVal acc' = bitsVal acc + bitsVal x * bitsVal y
  | [], y, acc => ⟨acc, by simp⟩
  | b :: x, y, acc => by
    rw [List.foldl_cons]
    have e : nmulG b (y :: acc :: R) = (false :: y) :: (if b then Nat.bits (bitsVal acc + bitsVal y) else acc) :: R :=
      rfl
    rw [e]
    obtain ⟨acc', h1, h2⟩ := nmulG_fold R x (false :: y) (if b then Nat.bits (bitsVal acc + bitsVal y) else acc)
    refine ⟨acc', ?_, ?_⟩
    · rw [h1]; simp [List.replicate_succ']
    · rw [h2, bitsVal_cons', bitsVal_cons']
      cases b <;> simp [bitsVal_bits] <;> ring

/-- **Multiplication**: `x :: y :: R ↦ bits (x · y) :: R`. -/
def mulP : VCode := .seq (progL [.push [], .bury 2]) (.seq (foldTop nmulBody) (.seq (progL [.drop]) trimP))

theorem mulP_spec : Spec mulP (fun vs => 2 ≤ vs.length)
    (fun vs => Nat.bits (bitsVal (vs.headD []) * bitsVal (vs.tail.headD [])) :: vs.tail.tail)
    (fun vs => 5000 * (vsize vs + 1) ^ 2) (fun vs => 20000000 * (vsize vs + 1)) := by
  have hfold := Spec.foldTop nmulBody (fun t => 2 ≤ t.length) nmulG
    (fun _ ℓ t => 250 * (ℓ + vsize t + 2)) (fun _ ℓ t => 2000000 * (ℓ + vsize t + 2)) nmulBody_spec
    (fun b t ht => by rcases t with _ | ⟨y, _ | ⟨a, R⟩⟩ <;> simp_all [nmulG])
  have h := (Spec.progLin [.push [], .bury 2] (fun vs => 2 ≤ vs.length)).seq
    (hfold.seq ((Spec.progLin [.drop] (fun vs => 2 ≤ vs.length)).seq trimP_spec (fun vs hv => by
      rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩ <;> simp_all [Ins.sem])) (fun vs hv => by
        obtain ⟨h1, h2⟩ := hv
        rcases vs with _ | ⟨x, t⟩
        · exact absurd rfl h1
        · simp only [foldTopV, List.tail_cons] at h2 ⊢
          have := foldl_pres (fun t : VS => 2 ≤ t.length) (fun t b => nmulG b t)
            (fun t b ht => by rcases t with _ | ⟨y, _ | ⟨a, R⟩⟩ <;> simp_all [nmulG]) x t h2
          omega))
    (fun vs hv => by rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩ <;> simp_all [Ins.sem])
  refine h.mono (fun _ h => h) (fun vs hv => ?_) (fun vs hv => ?_) (fun vs hv => ?_)
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    all_goals try (simp at hv)
    obtain ⟨acc', h1, h2⟩ := nmulG_fold R x y []
    simp only [runL_cons, runL_nil, Ins.sem, buryV_two, foldTopV, h1, List.headD_cons, List.tail_cons,
      trimF_eq_bits, h2, bitsVal_nil, zero_add]
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    all_goals try (simp at hv)
    set J : ℕ → VS → Prop := fun ℓ t => ∃ y' acc, t = y' :: acc :: R ∧ acc.length ≤ y'.length ∧
      y'.length + ℓ = y.length + x.length with hJ
    have hJs : ∀ b ℓ t, J (ℓ + 1) t → J ℓ (nmulG b t) := by
      rintro b ℓ t ⟨y', acc, rfl, h1, h2⟩
      refine ⟨false :: y', if b then Nat.bits (bitsVal acc + bitsVal y') else acc, rfl, ?_, by simp; omega⟩
      cases b
      · simp; omega
      · have := length_bits_add acc y'; simp; omega
    have hN := foldN_le_inv nmulG (fun _ ℓ t => 250 * (ℓ + vsize t + 2)) J
      (250 * (3 * x.length + 2 * y.length + vsize R + 4)) hJs
      (fun b ℓ t ht => by
        obtain ⟨y', acc, rfl, h1, h2⟩ := ht
        simp only [vsize_cons]; omega) x (y :: [] :: R) ⟨y, [], rfl, by simp, by simp⟩
    obtain ⟨acc', h1, h2⟩ := nmulG_fold R x y []
    have hfin := foldl_pres_idx J (fun t b => nmulG b t) (fun t b ℓ ht => hJs b ℓ t ht) x (y :: [] :: R)
      ⟨y, [], rfl, by simp, by simp⟩
    rw [h1] at hfin
    obtain ⟨y'', acc'', he, hl1, hl2⟩ := hfin
    simp only [List.cons.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    simp only [runL_cons, runL_nil, Ins.sem, buryV_two, foldTopV, h1, List.headD_cons, List.tail_cons,
      List.length_cons, List.length_nil] at hN hl1 hl2 ⊢
    have hb := Nat.mul_le_mul_left (x.length + 1) (Nat.add_le_add_right hN 4)
    simp only [List.length_append, List.length_replicate, vsize_cons] at hl1 hl2 ⊢
    nlinarith
  · rcases vs with _ | ⟨x, _ | ⟨y, R⟩⟩
    all_goals try (simp at hv)
    set J : ℕ → VS → Prop := fun ℓ t => ∃ y' acc, t = y' :: acc :: R ∧ acc.length ≤ y'.length ∧
      y'.length + ℓ = y.length + x.length with hJ
    have hJs : ∀ b ℓ t, J (ℓ + 1) t → J ℓ (nmulG b t) := by
      rintro b ℓ t ⟨y', acc, rfl, h1, h2⟩
      refine ⟨false :: y', if b then Nat.bits (bitsVal acc + bitsVal y') else acc, rfl, ?_, by simp; omega⟩
      cases b
      · simp; omega
      · have := length_bits_add acc y'; simp; omega
    have hS := foldS_le_inv nmulG (fun _ ℓ t => 2000000 * (ℓ + vsize t + 2)) J
      (2000000 * (3 * x.length + 2 * y.length + vsize R + 4)) hJs
      (fun b ℓ t ht => by
        obtain ⟨y', acc, rfl, h1, h2⟩ := ht
        simp only [vsize_cons]; omega)
      (fun ℓ t ht => by
        obtain ⟨y', acc, rfl, h1, h2⟩ := ht
        simp only [vsize_cons]; omega) x (y :: [] :: R) ⟨y, [], rfl, by simp, by simp⟩
    obtain ⟨acc', h1, h2⟩ := nmulG_fold R x y []
    have hfin := foldl_pres_idx J (fun t b => nmulG b t) (fun t b ℓ ht => hJs b ℓ t ht) x (y :: [] :: R)
      ⟨y, [], rfl, by simp, by simp⟩
    rw [h1] at hfin
    obtain ⟨y'', acc'', he, hl1, hl2⟩ := hfin
    simp only [List.cons.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    have e1 : spB [Ins.push [], Ins.bury 2] = 180 := by simp [spB, Ins.spc, Ins.grow]
    have e2 : spB [Ins.drop] = 1 := by simp [spB, Ins.spc, Ins.grow]
    simp only [runL_cons, runL_nil, Ins.sem, buryV_two, foldTopV, h1, List.headD_cons, List.tail_cons,
      e1, e2] at hS ⊢
    simp only [List.length_append, List.length_replicate, vsize_cons, List.length_cons] at hl1 hl2 hS ⊢
    refine max_le (by omega) (max_le (hS.trans (by omega)) (max_le (by omega) (by omega)))

theorem length_bits_le' (n : ℕ) (x : List Bool) (h : n ≤ bitsVal x) : (Nat.bits n).length ≤ x.length := by
  rw [Nat.size_eq_bits_len]
  exact (Nat.size_le_size h).trans (size_bitsVal_le x)

/-! ### Division with remainder -/

theorem Spec.weaken {P : VCode} {pre pre' : VS → Prop} {f : VS → VS} {n s : VS → ℕ} (h : Spec P pre f n s)
    (h' : ∀ vs, pre' vs → pre vs) : Spec P pre' f n s :=
  h.mono h' (fun _ _ => rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)

/-- Long-division body, after `r := 2r + c` and the comparison: branch `r < b` (append quotient bit `0`). -/
def divLt : List Ins := [.drop, .roll 2, .consB false, .bury 2, .bury 1]

/-- Branch `r ≥ b`: subtract and append quotient bit `1`. -/
def divGe : VCode :=
  .seq (progL [.drop, .roll 3, .dup, .bury 4, .swap]) (.seq subN (progL [.roll 2, .consB true, .bury 2, .bury 1]))

/-- The long-division body for bit `c` (most significant first), on `x :: r :: q :: b :: R`. -/
def divBody (c : Bool) : VCode :=
  .seq (progL [.roll 1, .consB c]) (.seq trimP (.seq (progL [.dup, .roll 4, .dup, .bury 5, .swap])
    (.seq ltP (.ite _ _ (vmTest kOne) (progL divLt) divGe))))

/-- Its action below the top item. -/
def divG (c : Bool) : VS → VS
  | r :: q :: b :: R =>
    let r1 := Nat.bits (bitsVal (c :: r))
    if bitsVal r1 < bitsVal b then r1 :: (false :: q) :: b :: R
    else Nat.bits (bitsVal r1 - bitsVal b) :: (true :: q) :: b :: R
  | t => t

theorem divBody_spec (c : Bool) : Spec (divBody c) (fun vs => vs ≠ [] ∧ 3 ≤ vs.tail.length)
    (fun vs => vs.headD [] :: divG c vs.tail) (fun vs => 2000 * ((vs.headD []).length + vsize vs.tail + 2))
    (fun vs => 10000000 * ((vs.headD []).length + vsize vs.tail + 2)) := by
  have hge := (Spec.progLin [.drop, .roll 3, .dup, .bury 4, .swap] (fun vs => 5 ≤ vs.length)).seq
    (subN_spec.seq (Spec.progLin [.roll 2, .consB true, .bury 2, .bury 1] (fun _ => True)) (fun _ _ => trivial))
    (fun vs hv => by
      rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, R⟩⟩⟩⟩⟩
      all_goals try (simp at hv)
      simp [Ins.sem])
  have hite := Spec.ite (pre := fun vs => 5 ≤ vs.length) kOne (Spec.progLin divLt (fun _ => True)) hge
    (fun _ _ _ => trivial) (fun vs hv _ => hv)
  have hlt := (ltP_spec.weaken (pre' := fun vs => 6 ≤ vs.length) (fun vs hv => by omega)).seq hite
    (fun vs hv => by rcases vs with _ | ⟨a, _ | ⟨b, R⟩⟩ <;> simp_all)
  have hmid := (Spec.progLin [.dup, .roll 4, .dup, .bury 5, .swap] (fun vs => 4 ≤ vs.length)).seq hlt
    (fun vs hv => by
      rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, R⟩⟩⟩⟩
      all_goals try (simp at hv)
      simp [Ins.sem])
  have h := (Spec.progLin [.roll 1, .consB c] (fun vs => vs ≠ [] ∧ 3 ≤ vs.tail.length)).seq
    ((trimP_spec.weaken (pre' := fun vs => 4 ≤ vs.length) (fun vs hv => by omega)).seq hmid
      (fun vs hv => by rcases vs with _ | ⟨a, R⟩ <;> simp_all))
    (fun vs hv => by
      obtain ⟨h1, h2⟩ := hv
      rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, R⟩⟩⟩⟩
      all_goals try (simp at h1 h2)
      simp [Ins.sem])
  refine h.mono (fun _ h => h) (fun vs hv => ?_) (fun vs hv => ?_) (fun vs hv => ?_)
  · obtain ⟨h1, h2⟩ := hv
    rcases vs with _ | ⟨x, _ | ⟨r, _ | ⟨q, _ | ⟨b, R⟩⟩⟩⟩
    all_goals try (simp at h1 h2)
    simp only [runL_cons, runL_nil, Ins.sem, rollV_one, consBV_cons, List.headD_cons, List.tail_cons, dupV_cons,
      rollV_four, buryV_five, swapV_cons, kOne_vhead, cbit_citem, trimF_eq_bits]
    by_cases hlt : bitsVal (Nat.bits (bitsVal (c :: r))) < bitsVal b
    · simp [hlt, divLt, Ins.sem, divG]
    · simp [hlt, Ins.sem, divG]
  · obtain ⟨h1, h2⟩ := hv
    rcases vs with _ | ⟨x, _ | ⟨r, _ | ⟨q, _ | ⟨b, R⟩⟩⟩⟩
    all_goals try (simp at h1 h2)
    have hr := length_bits_le (c :: r)
    simp only [runL_cons, runL_nil, Ins.sem, rollV_one, consBV_cons, List.headD_cons, List.tail_cons, dupV_cons,
      rollV_four, buryV_five, swapV_cons, kOne_vhead, cbit_citem, trimF_eq_bits, List.length_cons, List.length_nil,
      divLt, rollV_three, buryV_four, rollV_two, buryV_two, buryV_one, consBV_cons] at hr ⊢
    split_ifs <;> simp only [vsize_cons, List.length_cons] at hr ⊢ <;> omega
  · obtain ⟨h1, h2⟩ := hv
    rcases vs with _ | ⟨x, _ | ⟨r, _ | ⟨q, _ | ⟨b, R⟩⟩⟩⟩
    all_goals try (simp at h1 h2)
    have hr := length_bits_le (c :: r)
    have hs := length_bits_le' (bitsVal (Nat.bits (bitsVal (c :: r))) - bitsVal b) (Nat.bits (bitsVal (c :: r)))
      (Nat.sub_le _ _)
    have e1 : spB [Ins.roll 1, Ins.consB c] = 60 := by simp [spB, Ins.spc, Ins.grow]
    have e2 : spB [Ins.dup, Ins.roll 4, Ins.dup, Ins.bury 5, Ins.swap] = 4320 := by
      simp [spB, Ins.spc, Ins.grow]
    have e3 : spB [Ins.drop, Ins.roll 2, Ins.consB false, Ins.bury 2, Ins.bury 1] = 2880 := by
      simp [spB, Ins.spc, Ins.grow]
    have e4 : spB [Ins.drop, Ins.roll 3, Ins.dup, Ins.bury 4, Ins.swap] = 1500 := by
      simp [spB, Ins.spc, Ins.grow]
    have e5 : spB [Ins.roll 2, Ins.consB true, Ins.bury 2, Ins.bury 1] = 2880 := by
      simp [spB, Ins.spc, Ins.grow]
    simp only [runL_cons, runL_nil, Ins.sem, rollV_one, consBV_cons, List.headD_cons, List.tail_cons, dupV_cons,
      rollV_four, buryV_five, swapV_cons, kOne_vhead, cbit_citem, trimF_eq_bits, e1, e2, e3, e4, e5,
      rollV_three, buryV_four, divLt, rollV_two, buryV_two, buryV_one, consBV_cons] at hr hs ⊢
    have hc : ∀ d : Bool, (citem d).length ≤ 1 := fun d => by cases d <;> simp [citem]
    have := hc (decide (bitsVal (Nat.bits (bitsVal (c :: r))) < bitsVal b))
    split_ifs <;> simp only [vsize_cons, List.length_cons, max_le_iff] at hr hs this ⊢ <;> omega

theorem bitsVal_reverse_cons (c : Bool) (l : List Bool) :
    bitsVal (c :: l).reverse = bitsVal l.reverse + c.toNat * 2 ^ l.length := by
  rw [List.reverse_cons, bitsVal_append, List.length_reverse, bitsVal_cons']; simp; ring

theorem bits_canon (x : List Bool) : Nat.bits (bitsVal (Nat.bits (bitsVal x))) = Nat.bits (bitsVal x) := by
  rw [bitsVal_bits]

/-- **The long-division invariant**: processing bits `l` (most significant first) from `r`, `q` with `r < b`. -/
theorem divG_fold (b : List Bool) (R : VS) (hb : 0 < bitsVal b) : ∀ (l r q : List Bool),
    bitsVal r < bitsVal b → r = Nat.bits (bitsVal r) →
    ∃ r' q', l.foldl (fun t c => divG c t) (r :: q :: b :: R) = r' :: q' :: b :: R ∧
      r' = Nat.bits ((bitsVal r * 2 ^ l.length + bitsVal l.reverse) % bitsVal b) ∧
      bitsVal q' = bitsVal q * 2 ^ l.length + (bitsVal r * 2 ^ l.length + bitsVal l.reverse) / bitsVal b ∧
      q'.length = q.length + l.length
  | [], r, q, h1, h2 => ⟨r, q, rfl, by simp [Nat.mod_eq_of_lt h1, ← h2], by simp [Nat.div_eq_of_lt h1], by simp⟩
  | c :: l, r, q, h1, h2 => by
    rw [List.foldl_cons]
    set r1 := Nat.bits (bitsVal (c :: r)) with hr1
    have hv1 : bitsVal r1 = c.toNat + 2 * bitsVal r := by rw [hr1, bitsVal_bits, bitsVal_cons']
    by_cases hlt : bitsVal r1 < bitsVal b
    · have e : divG c (r :: q :: b :: R) = r1 :: (false :: q) :: b :: R := by simp [divG, ← hr1, hlt]
      rw [e]
      obtain ⟨r', q', h3, h4, h5, h6⟩ := divG_fold b R hb l r1 (false :: q) hlt (by rw [hr1, bitsVal_bits])
      refine ⟨r', q', h3, ?_, ?_, by rw [h6]; simp; omega⟩
      · rw [h4, hv1, bitsVal_reverse_cons, List.length_cons, pow_succ]; congr 2; cases c <;> simp <;> ring
      · rw [h5, hv1, bitsVal_cons', bitsVal_reverse_cons, List.length_cons, pow_succ]
        simp only [Bool.toNat_false, zero_add]
        congr 1
        · ring
        · congr 1; cases c <;> simp <;> ring
    · have e : divG c (r :: q :: b :: R) = Nat.bits (bitsVal r1 - bitsVal b) :: (true :: q) :: b :: R := by
        simp [divG, ← hr1, hlt]
      rw [e]
      have hlt2 : bitsVal (Nat.bits (bitsVal r1 - bitsVal b)) < bitsVal b := by
        rw [bitsVal_bits, hv1]; have : c.toNat ≤ 1 := by cases c <;> simp
        omega
      obtain ⟨r', q', h3, h4, h5, h6⟩ := divG_fold b R hb l (Nat.bits (bitsVal r1 - bitsVal b)) (true :: q) hlt2
        (by simp only [bitsVal_bits])
      have hge : bitsVal b ≤ bitsVal r1 := by omega
      refine ⟨r', q', h3, ?_, ?_, by rw [h6]; simp; omega⟩
      · rw [h4, bitsVal_bits, bitsVal_reverse_cons, List.length_cons, pow_succ]
        congr 1
        have : (bitsVal r1 - bitsVal b) * 2 ^ l.length + bitsVal l.reverse + bitsVal b * 2 ^ l.length =
            bitsVal r * (2 ^ l.length * 2) + (bitsVal l.reverse + c.toNat * 2 ^ l.length) := by
          rw [Nat.sub_mul, hv1]
          have h7 : bitsVal b * 2 ^ l.length ≤ (c.toNat + 2 * bitsVal r) * 2 ^ l.length :=
            Nat.mul_le_mul_right _ (hv1 ▸ hge)
          have h8 : (c.toNat + 2 * bitsVal r) * 2 ^ l.length = bitsVal r * (2 ^ l.length * 2) + c.toNat * 2 ^ l.length := by
            ring
          omega
        rw [← this, Nat.add_mul_mod_self_left]
      · rw [h5, bitsVal_bits, bitsVal_cons', bitsVal_reverse_cons, List.length_cons, pow_succ]
        have key : (bitsVal r1 - bitsVal b) * 2 ^ l.length + bitsVal l.reverse + bitsVal b * 2 ^ l.length =
            bitsVal r * (2 ^ l.length * 2) + (bitsVal l.reverse + c.toNat * 2 ^ l.length) := by
          rw [Nat.sub_mul, hv1]
          have h7 : bitsVal b * 2 ^ l.length ≤ (c.toNat + 2 * bitsVal r) * 2 ^ l.length :=
            Nat.mul_le_mul_right _ (hv1 ▸ hge)
          have h8 : (c.toNat + 2 * bitsVal r) * 2 ^ l.length = bitsVal r * (2 ^ l.length * 2) + c.toNat * 2 ^ l.length := by
            ring
          omega
        rw [← key, Nat.add_mul_div_left _ _ hb]
        simp only [Bool.toNat_true]
        ring

/-- **Division with remainder**: `a :: b :: R ↦ bits (a / b) :: bits (a % b) :: R` (for `b > 0`). -/
def divmodP : VCode :=
  .seq (progL [.push [], .push [], .roll 2, .rev]) (.seq (foldTop divBody) (.seq (progL [.roll 2, .drop, .swap]) trimP))

theorem divmodP_spec : Spec divmodP (fun vs => 2 ≤ vs.length ∧ 0 < bitsVal (vs.tail.headD []))
    (fun vs => Nat.bits (bitsVal (vs.headD []) / bitsVal (vs.tail.headD [])) ::
      Nat.bits (bitsVal (vs.headD []) % bitsVal (vs.tail.headD [])) :: vs.tail.tail)
    (fun vs => 100000 * (vsize vs + 1) ^ 2) (fun vs => 100000000 * (vsize vs + 1)) := by
  have hpres : ∀ c (t : VS), 3 ≤ t.length → 3 ≤ (divG c t).length := by
    intro c t ht
    rcases t with _ | ⟨r, _ | ⟨q, _ | ⟨b, R⟩⟩⟩
    all_goals try (simp at ht)
    simp only [divG]; split_ifs <;> simp
  have hfold := Spec.foldTop divBody (fun t => 3 ≤ t.length) divG
    (fun _ ℓ t => 2000 * (ℓ + vsize t + 2)) (fun _ ℓ t => 10000000 * (ℓ + vsize t + 2)) divBody_spec hpres
  have h := (Spec.progLin [.push [], .push [], .roll 2, .rev]
    (fun vs => 2 ≤ vs.length ∧ 0 < bitsVal (vs.tail.headD []))).seq
    (hfold.seq ((Spec.progLin [.roll 2, .drop, .swap] (fun vs => 3 ≤ vs.length)).seq
      (trimP_spec.weaken (pre' := fun vs => 2 ≤ vs.length) (fun vs hv => by omega))
      (fun vs hv => by rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, R⟩⟩⟩ <;> simp_all [Ins.sem]))
      (fun vs hv => by
        obtain ⟨h1, h2⟩ := hv
        rcases vs with _ | ⟨x, t⟩
        · exact absurd rfl h1
        · simp only [foldTopV, List.tail_cons] at h2 ⊢
          exact foldl_pres (fun t : VS => 3 ≤ t.length) (fun t c => divG c t) (fun t c ht => hpres c t ht) x t h2))
    (fun vs hv => by
      obtain ⟨h1, -⟩ := hv
      rcases vs with _ | ⟨a, _ | ⟨b, R⟩⟩
      all_goals try (simp at h1)
      simp [Ins.sem])
  -- the invariant along the fold
  have hJ : ∀ (a b : List Bool) (R : VS), 0 < bitsVal b → ∀ c ℓ (t : VS),
      (∃ r q, t = r :: q :: b :: R ∧ bitsVal r < bitsVal b ∧ r = Nat.bits (bitsVal r) ∧ q.length + (ℓ + 1) = a.length) →
      ∃ r q, divG c t = r :: q :: b :: R ∧ bitsVal r < bitsVal b ∧ r = Nat.bits (bitsVal r) ∧ q.length + ℓ = a.length := by
    rintro a b R hb c ℓ t ⟨r, q, rfl, h1, h2, h3⟩
    obtain ⟨r', q', e, h4, h5, h6⟩ := divG_fold b R hb [c] r q h1 h2
    simp only [List.foldl_cons, List.foldl_nil] at e
    refine ⟨r', q', e, ?_, ?_, by simp at h6; omega⟩
    · rw [h4, bitsVal_bits]; exact Nat.mod_lt _ hb
    · rw [h4, bitsVal_bits]
  have hlen : ∀ (r b : List Bool), bitsVal r < bitsVal b → r = Nat.bits (bitsVal r) → r.length ≤ b.length := by
    intro r b h1 h2
    rw [h2, Nat.size_eq_bits_len]
    exact (Nat.size_le_size h1.le).trans (size_bitsVal_le b)
  refine h.mono (fun _ h => h) (fun vs hv => ?_) (fun vs hv => ?_) (fun vs hv => ?_)
  · obtain ⟨h1, hb⟩ := hv
    rcases vs with _ | ⟨a, _ | ⟨b, R⟩⟩
    all_goals try (simp at h1)
    simp only [List.tail_cons, List.headD_cons] at hb
    obtain ⟨r', q', e, h4, h5, -⟩ := divG_fold b R hb a.reverse [] [] (by simpa using hb) (by simp)
    simp only [runL_cons, runL_nil, Ins.sem, rollV_two, revV_cons, foldTopV, e, List.headD_cons, List.tail_cons,
      rollV_two, swapV_cons, trimF_eq_bits, h5, h4, bitsVal_nil, zero_mul, zero_add, List.reverse_reverse]
  · obtain ⟨h1, hb⟩ := hv
    rcases vs with _ | ⟨a, _ | ⟨b, R⟩⟩
    all_goals try (simp at h1)
    simp only [List.tail_cons, List.headD_cons] at hb
    set J : ℕ → VS → Prop := fun ℓ t => ∃ r q, t = r :: q :: b :: R ∧ bitsVal r < bitsVal b ∧
      r = Nat.bits (bitsVal r) ∧ q.length + ℓ = a.length
    have hN := foldN_le_inv divG (fun _ ℓ t => 2000 * (ℓ + vsize t + 2)) J
      (2000 * (3 * a.length + 2 * b.length + vsize R + 5)) (fun c ℓ t ht => hJ a b R hb c ℓ t ht)
      (fun c ℓ t ht => by
        obtain ⟨r, q, rfl, h1, h2, h3⟩ := ht
        have := hlen r b h1 h2
        simp only [vsize_cons]; omega) a.reverse ([] :: [] :: b :: R)
      ⟨[], [], rfl, by simpa using hb, by simp, by simp⟩
    obtain ⟨r', q', e, h4, h5, h6⟩ := divG_fold b R hb a.reverse [] [] (by simpa using hb) (by simp)
    have hr' : r'.length ≤ b.length := hlen r' b (by rw [h4, bitsVal_bits]; exact Nat.mod_lt _ hb)
      (by rw [h4, bitsVal_bits])
    simp only [runL_cons, runL_nil, Ins.sem, rollV_two, revV_cons, foldTopV, e, List.headD_cons, List.tail_cons,
      swapV_cons, List.length_cons, List.length_nil, List.length_reverse] at hN h6 ⊢
    have hb2 := Nat.mul_le_mul_left (a.length + 1) (Nat.add_le_add_right hN 4)
    simp only [vsize_cons] at hb2 ⊢
    nlinarith
  · obtain ⟨h1, hb⟩ := hv
    rcases vs with _ | ⟨a, _ | ⟨b, R⟩⟩
    all_goals try (simp at h1)
    simp only [List.tail_cons, List.headD_cons] at hb
    set J : ℕ → VS → Prop := fun ℓ t => ∃ r q, t = r :: q :: b :: R ∧ bitsVal r < bitsVal b ∧
      r = Nat.bits (bitsVal r) ∧ q.length + ℓ = a.length
    have hS := foldS_le_inv divG (fun _ ℓ t => 10000000 * (ℓ + vsize t + 2)) J
      (10000000 * (3 * a.length + 2 * b.length + vsize R + 5)) (fun c ℓ t ht => hJ a b R hb c ℓ t ht)
      (fun c ℓ t ht => by
        obtain ⟨r, q, rfl, h1, h2, h3⟩ := ht
        have := hlen r b h1 h2
        simp only [vsize_cons]; omega)
      (fun ℓ t ht => by
        obtain ⟨r, q, rfl, h1, h2, h3⟩ := ht
        have := hlen r b h1 h2
        simp only [vsize_cons]; omega) a.reverse ([] :: [] :: b :: R)
      ⟨[], [], rfl, by simpa using hb, by simp, by simp⟩
    obtain ⟨r', q', e, h4, h5, h6⟩ := divG_fold b R hb a.reverse [] [] (by simpa using hb) (by simp)
    have hr' : r'.length ≤ b.length := hlen r' b (by rw [h4, bitsVal_bits]; exact Nat.mod_lt _ hb)
      (by rw [h4, bitsVal_bits])
    have e1 : spB [Ins.push [], Ins.push [], Ins.roll 2, Ins.rev] = 360 := by simp [spB, Ins.spc, Ins.grow]
    have e2 : spB [Ins.roll 2, Ins.drop, Ins.swap] = 90 := by simp [spB, Ins.spc, Ins.grow]
    simp only [runL_cons, runL_nil, Ins.sem, rollV_two, revV_cons, foldTopV, e, List.headD_cons, List.tail_cons,
      swapV_cons, List.length_cons, List.length_nil, List.length_reverse, e1, e2] at hS h6 ⊢
    simp only [vsize_cons, List.length_cons, List.length_nil, List.length_reverse, max_le_iff] at hS h6 ⊢
    omega

end

end RM

end RegularSampling
