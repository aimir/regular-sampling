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

end

end RM

end RegularSampling
