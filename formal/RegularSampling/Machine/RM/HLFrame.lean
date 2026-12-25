/-
  M5, certified numerics: frame lemmas for HL programs.

  `wS s x` (`wA s A`) holds when `s` may write the variable `x` (the array `A`); other variables and arrays keep their
  values (`exec_s_frame`, `exec_A_frame`). Both are decidable, so the side conditions of concrete programs close by
  `decide`.
-/
import RegularSampling.Machine.RM.HLLib

namespace RegularSampling

namespace RM

namespace HL

variable {a b : ℕ}

/-- `s` may write the variable `x`. -/
def HS.wS : HS a b → Fin a → Bool
  | .skip, _ => false
  | .op x' _ _ _, x => decide (x' = x)
  | .get x' _ _, x => decide (x' = x)
  | .put _ _ _, _ => false
  | .seq s t, x => s.wS x || t.wS x
  | .ite _ s t, x => s.wS x || t.wS x
  | .loop x' _ s, x => decide (x' = x) || s.wS x

/-- `s` may write the array `A`. -/
def HS.wA : HS a b → Fin b → Bool
  | .skip, _ => false
  | .op _ _ _ _, _ => false
  | .get _ _ _, _ => false
  | .put A' _ _, A => decide (A' = A)
  | .seq s t, A => s.wA A || t.wA A
  | .ite _ s t, A => s.wA A || t.wA A
  | .loop _ _ s, A => s.wA A

/-- **Frame: unwritten variables.** -/
theorem exec_s_frame (x : Fin a) : ∀ (s : HS a b) (σ : St a b), s.wS x = false → (s.exec σ).s x = σ.s x
  | .skip, _, _ => rfl
  | .op x' _ _ _, σ, h => by
    simp only [HS.wS, decide_eq_false_iff_not] at h
    simp [setS, Function.update_of_ne (Ne.symm h)]
  | .get x' _ _, σ, h => by
    simp only [HS.wS, decide_eq_false_iff_not] at h
    simp [setS, Function.update_of_ne (Ne.symm h)]
  | .put _ _ _, σ, _ => rfl
  | .seq s t, σ, h => by
    simp only [HS.wS, Bool.or_eq_false_iff] at h
    simp only [exec_seq]
    rw [exec_s_frame x t _ h.2, exec_s_frame x s _ h.1]
  | .ite _ s t, σ, h => by
    simp only [HS.wS, Bool.or_eq_false_iff] at h
    simp only [exec_ite]
    split_ifs
    · exact exec_s_frame x s _ h.1
    · exact exec_s_frame x t _ h.2
  | .loop x' n s, σ, h => by
    simp only [HS.wS, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    rw [HS.exec_loop]
    have key : ∀ j (τ : St a b), ((HS.body x' s)^[j] τ).s x = τ.s x := by
      intro j
      induction j with
      | zero => intro τ; rfl
      | succ j ih =>
        intro τ
        rw [Function.iterate_succ_apply', HS.body]
        simp only [setS]
        rw [Function.update_of_ne (Ne.symm h.1), exec_s_frame x s _ h.2, ih]
    rw [key]
    simp [setS, Function.update_of_ne (Ne.symm h.1)]

/-- **Frame: unwritten arrays.** -/
theorem exec_A_frame (A : Fin b) : ∀ (s : HS a b) (σ : St a b), s.wA A = false → (s.exec σ).A A = σ.A A
  | .skip, _, _ => rfl
  | .op _ _ _ _, _, _ => rfl
  | .get _ _ _, _, _ => rfl
  | .put A' _ _, σ, h => by
    simp only [HS.wA, decide_eq_false_iff_not] at h
    simp [setA, Function.update_of_ne (Ne.symm h)]
  | .seq s t, σ, h => by
    simp only [HS.wA, Bool.or_eq_false_iff] at h
    simp only [exec_seq]
    rw [exec_A_frame A t _ h.2, exec_A_frame A s _ h.1]
  | .ite _ s t, σ, h => by
    simp only [HS.wA, Bool.or_eq_false_iff] at h
    simp only [exec_ite]
    split_ifs
    · exact exec_A_frame A s _ h.1
    · exact exec_A_frame A t _ h.2
  | .loop x' n s, σ, h => by
    simp only [HS.wA] at h
    rw [HS.exec_loop]
    have key : ∀ j (τ : St a b), ((HS.body x' s)^[j] τ).A A = τ.A A := by
      intro j
      induction j with
      | zero => intro τ; rfl
      | succ j ih =>
        intro τ
        rw [Function.iterate_succ_apply', HS.body]
        simp only [setS_A]
        rw [exec_A_frame A s _ h, ih]
    rw [key]
    rfl

end HL

end RM

end RegularSampling
