/-
  M5, layer LV: linear space bounds for straight-line code. Each instruction uses space at most `spc i · (vsize + 1)`
  and multiplies `vsize + 1` by at most `grow i`, so a list of instructions runs in space `spB is · (vsize + 1)`.
-/
import RegularSampling.Machine.RM.VMSpec

namespace RegularSampling

namespace RM

noncomputable section

theorem rollV_succ (k : ℕ) (x : List Bool) (vs : VS) :
    rollV (k + 1) (x :: vs) = (rollV k vs).headD [] :: x :: (rollV k vs).tail := by
  simp [rollV, padTake_cons]

theorem vsize_rollV : ∀ (k : ℕ) (vs : VS), vsize (rollV k vs) ≤ vsize vs + k + 1
  | 0, [] => by simp [rollV, padTake, vsize, encVS_cons]
  | 0, x :: vs => by simp [rollV, padTake, vsize_cons]
  | k + 1, [] => by
    have := vsize_padTake (k + 1) []
    simp only [rollV, List.getD_nil, List.drop_nil, List.append_nil]
    rw [vsize_cons]; simp only [List.length_nil, vsize_nil] at *; omega
  | k + 1, x :: vs => by
    have ih := vsize_rollV k vs
    rw [rollV_succ]
    have e : vsize (rollV k vs) = ((rollV k vs).headD []).length + 1 + vsize (rollV k vs).tail := by
      rcases h : rollV k vs with _ | ⟨y, t⟩
      · simp [rollV] at h
      · simp [vsize_cons]
    rw [vsize_cons, vsize_cons, vsize_cons]
    omega

theorem buryV_succ (k : ℕ) (x y : List Bool) (vs : VS) : buryV (k + 1) (x :: y :: vs) = y :: buryV k (x :: vs) := by
  simp [buryV, padTake_cons]

theorem vsize_buryV : ∀ (k : ℕ) (vs : VS), vsize (buryV k vs) ≤ vsize vs + k + 1
  | 0, [] => by simp [buryV, padTake, vsize, encVS_cons]
  | 0, x :: vs => by simp [buryV, padTake, vsize_cons]
  | k + 1, [] => by
    have := vsize_padTake (k + 1) []
    simp only [buryV, List.tail_nil, List.headD_nil, List.drop_nil]
    rw [vsize_append, vsize_cons]; simp only [List.length_nil, vsize_nil] at *; omega
  | k + 1, [x] => by
    have := vsize_padTake (k + 1) []
    simp only [buryV, List.tail_cons, List.headD_cons, List.drop_nil]
    rw [vsize_append, vsize_cons]; simp only [vsize_nil, vsize_cons, List.length_nil] at *; omega
  | k + 1, x :: y :: vs => by
    have ih := vsize_buryV k (x :: vs)
    rw [buryV_succ, vsize_cons, vsize_cons, vsize_cons] at *
    omega

namespace Ins

/-- Space factor. -/
def spc : Ins → ℕ
  | push c => c.length + 1
  | roll k => 30 * (k + 1)
  | bury k => 30 * (k + 1)
  | _ => 1

/-- Growth factor of `vsize + 1`. -/
def grow : Ins → ℕ
  | push c => c.length + 2
  | dup => 2
  | swap => 3
  | append => 2
  | consB _ => 3
  | roll k => k + 2
  | bury k => k + 2
  | _ => 1

theorem sp_le (i : Ins) (vs : VS) : i.sp vs ≤ i.spc * (vsize vs + 1) := by
  cases i <;> simp [sp, spc] <;> omega

theorem grow_le (i : Ins) (vs : VS) : vsize (i.sem vs) + 1 ≤ i.grow * (vsize vs + 1) := by
  cases i with
  | push c => simp [sem, grow, vsize_cons]; nlinarith
  | drop => rcases vs with _ | ⟨x, t⟩ <;> simp [sem, grow, vsize_cons]
  | dup => rcases vs with _ | ⟨x, t⟩ <;> simp [sem, grow, dupV, vsize_cons, vsize_nil] <;> omega
  | swap => rcases vs with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> simp [sem, grow, swapV, vsize_cons, vsize_nil] <;> omega
  | append => rcases vs with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> simp [sem, grow, appendV, vsize_cons, vsize_nil] <;> omega
  | consB b => rcases vs with _ | ⟨x, t⟩ <;> simp [sem, grow, consBV, vsize_cons, vsize_nil] <;> omega
  | tailB => rcases vs with _ | ⟨_ | ⟨b, x⟩, t⟩ <;> simp [sem, grow, tailBV, vsize_cons]
  | rev => rcases vs with _ | ⟨x, t⟩ <;> simp [sem, grow, revV, vsize_cons]
  | roll k => have := vsize_rollV k vs; simp only [sem, grow]; nlinarith
  | bury k => have := vsize_buryV k vs; simp only [sem, grow]; nlinarith

end Ins

/-- The space factor of a list of instructions. -/
def spB : List Ins → ℕ
  | [] => 1
  | i :: is => max i.spc (i.grow * spB is)

/-- The growth factor of a list of instructions. -/
def growL : List Ins → ℕ
  | [] => 1
  | i :: is => i.grow * growL is

theorem spL_le : ∀ (is : List Ins) (vs : VS), spL is vs ≤ spB is * (vsize vs + 1)
  | [], vs => by simp [spL, spB]
  | i :: is, vs => by
    rw [spL, spB]
    refine max_le ((i.sp_le vs).trans (Nat.mul_le_mul_right _ (le_max_left _ _))) ?_
    refine (spL_le is _).trans ?_
    calc spB is * (vsize (i.sem vs) + 1) ≤ spB is * (i.grow * (vsize vs + 1)) := Nat.mul_le_mul_left _ (i.grow_le vs)
      _ = (i.grow * spB is) * (vsize vs + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right _ _)

theorem runL_grow : ∀ (is : List Ins) (vs : VS), vsize (runL is vs) + 1 ≤ growL is * (vsize vs + 1)
  | [], vs => by simp [growL]
  | i :: is, vs => by
    rw [runL_cons, growL]
    calc vsize (runL is (i.sem vs)) + 1 ≤ growL is * (vsize (i.sem vs) + 1) := runL_grow is _
      _ ≤ growL is * (i.grow * (vsize vs + 1)) := Nat.mul_le_mul_left _ (i.grow_le vs)
      _ = i.grow * growL is * (vsize vs + 1) := by ring

/-- Straight-line code with a linear space bound. -/
theorem Spec.progLin (is : List Ins) (pre : VS → Prop) :
    Spec (RM.progL is) pre (runL is) (fun _ => is.length + 2) (fun vs => spB is * (vsize vs + 1)) :=
  (Spec.progL is pre).mono (fun _ h => h) (fun _ _ => rfl) (fun _ _ => le_rfl) (fun vs _ => spL_le is vs)

end

end RM

end RegularSampling
