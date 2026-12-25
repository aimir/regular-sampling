/-
  M5, certified numerics: renaming HL programs.

  A program over `a` variables and `b` arrays runs inside a larger program through injections `f : Fin a → Fin a'`,
  `g : Fin b → Fin b'`. The renamed program reads the pulled-back state and writes back through `Function.extend`
  (`exec_rename`); safety and operation counts are those of the original program at the pulled-back state
  (`safe_rename`, `steps_rename`).
-/
import RegularSampling.Machine.RM.HLLib

namespace RegularSampling

namespace RM

namespace HL

variable {a b a' b' : ℕ}

/-- Renaming operands. -/
def Arg.rename (f : Fin a → Fin a') : Arg a → Arg a'
  | .v x => .v (f x)
  | .c z => .c z

/-- Renaming programs. -/
def HS.rename (f : Fin a → Fin a') (g : Fin b → Fin b') : HS a b → HS a' b'
  | .skip => .skip
  | .op x o y z => .op (f x) o (y.rename f) (z.rename f)
  | .get x A i => .get (f x) (g A) (i.rename f)
  | .put A i y => .put (g A) (i.rename f) (y.rename f)
  | .seq s t => .seq (s.rename f g) (t.rename f g)
  | .ite c s t => .ite (c.rename f) (s.rename f g) (t.rename f g)
  | .loop x n s => .loop (f x) (n.rename f) (s.rename f g)

/-- The state seen by the renamed program. -/
def pull (f : Fin a → Fin a') (g : Fin b → Fin b') (τ : St a' b') : St a b := ⟨τ.s ∘ f, τ.A ∘ g⟩

/-- Writing a small state back into a large one. -/
noncomputable def push (f : Fin a → Fin a') (g : Fin b → Fin b') (τ : St a' b') (σ : St a b) : St a' b' :=
  ⟨Function.extend f σ.s τ.s, Function.extend g σ.A τ.A⟩

section
variable {f : Fin a → Fin a'} {g : Fin b → Fin b'} (hf : Function.Injective f) (hg : Function.Injective g)
include hf hg

theorem pull_push (τ : St a' b') (σ : St a b) : pull f g (push f g τ σ) = σ := by
  unfold pull push
  congr 1
  · funext x; exact hf.extend_apply _ _ x
  · funext x; exact hg.extend_apply _ _ x

theorem push_pull (τ : St a' b') : push f g τ (pull f g τ) = τ := by
  unfold pull push
  rcases τ with ⟨s, A⟩
  congr 1
  · funext x'
    by_cases h : ∃ x, f x = x'
    · obtain ⟨x, rfl⟩ := h; exact hf.extend_apply _ _ x
    · exact Function.extend_apply' _ _ _ h
  · funext x'
    by_cases h : ∃ x, g x = x'
    · obtain ⟨x, rfl⟩ := h; exact hg.extend_apply _ _ x
    · exact Function.extend_apply' _ _ _ h

theorem push_push (τ : St a' b') (σ σ' : St a b) : push f g (push f g τ σ) σ' = push f g τ σ' := by
  unfold push
  dsimp only
  congr 1
  · funext x'
    by_cases h : ∃ x, f x = x'
    · obtain ⟨x, rfl⟩ := h; rw [hf.extend_apply, hf.extend_apply]
    · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]
  · funext x'
    by_cases h : ∃ x, g x = x'
    · obtain ⟨x, rfl⟩ := h; rw [hg.extend_apply, hg.extend_apply]
    · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h]

end

theorem Arg.eval_rename (f : Fin a → Fin a') (s : Fin a' → ℤ) (y : Arg a) :
    (y.rename f).eval s = y.eval (s ∘ f) := by
  cases y <;> rfl

section
variable {f : Fin a → Fin a'} {g : Fin b → Fin b'} (hf : Function.Injective f) (hg : Function.Injective g)
include hf hg

theorem setS_push (τ : St a' b') (σ : St a b) (x : Fin a) (v : ℤ) :
    setS (push f g τ σ) (f x) v = push f g τ (setS σ x v) := by
  unfold setS push
  dsimp only
  congr 1
  funext x'
  by_cases h : ∃ z, f z = x'
  · obtain ⟨z, rfl⟩ := h
    rw [hf.extend_apply]
    by_cases hz : z = x
    · subst hz; simp
    · rw [Function.update_of_ne (fun e => hz (hf e)), Function.update_of_ne hz, hf.extend_apply]
  · rw [Function.extend_apply' _ _ _ h, Function.update_of_ne (fun e => h ⟨x, e.symm⟩),
      Function.extend_apply' _ _ _ h]

theorem setA_push (τ : St a' b') (σ : St a b) (A : Fin b) (t : ℕ) (v : ℤ) :
    setA (push f g τ σ) (g A) t v = push f g τ (setA σ A t v) := by
  unfold setA push
  dsimp only
  congr 1
  funext B'
  by_cases h : ∃ B, g B = B'
  · obtain ⟨B, rfl⟩ := h
    by_cases hB : B = A
    · subst hB; simp [hg.extend_apply]
    · rw [Function.update_of_ne (fun e => hB (hg e)), hg.extend_apply, hg.extend_apply, Function.update_of_ne hB]
  · rw [Function.extend_apply' _ _ _ h, Function.update_of_ne (fun e => h ⟨A, e.symm⟩),
      Function.extend_apply' _ _ _ h]

/-- **Execution of a renamed program.** -/
theorem exec_rename (s : HS a b) : ∀ τ : St a' b', (s.rename f g).exec τ = push f g τ (s.exec (pull f g τ)) := by
  induction s with
  | skip => intro τ; exact (push_pull hf hg τ).symm
  | op x o y z =>
    intro τ
    simp only [HS.rename, exec_op, Arg.eval_rename]
    rw [← setS_push hf hg, push_pull hf hg]; rfl
  | get x A i =>
    intro τ
    simp only [HS.rename, exec_get, Arg.eval_rename]
    rw [← setS_push hf hg, push_pull hf hg]; rfl
  | put A i y =>
    intro τ
    simp only [HS.rename, exec_put, Arg.eval_rename]
    rw [← setA_push hf hg, push_pull hf hg]; rfl
  | seq s t ihs iht =>
    intro τ
    simp only [HS.rename, exec_seq]
    rw [ihs, iht, pull_push hf hg, push_push hf hg]
  | ite c s t ihs iht =>
    intro τ
    simp only [HS.rename, exec_ite, Arg.eval_rename]
    by_cases h : c.eval (τ.s ∘ f) ≠ 0
    · rw [if_pos h, if_pos (show c.eval (pull f g τ).s ≠ 0 from h)]; exact ihs τ
    · rw [if_neg h, if_neg (show ¬ c.eval (pull f g τ).s ≠ 0 from h)]; exact iht τ
  | loop x n s ih =>
    intro τ
    show (HS.loop (f x) (n.rename f) (s.rename f g)).exec τ = _
    rw [HS.exec_loop, HS.exec_loop]
    have h0 : setS τ (f x) 0 = push f g τ (setS (pull f g τ) x 0) := by
      rw [← setS_push hf hg, push_pull hf hg]
    have hN : (n.rename f).eval (setS τ (f x) 0).s = n.eval (setS (pull f g τ) x 0).s := by
      rw [h0, Arg.eval_rename]
      congr 1
      exact congrArg St.s (pull_push hf hg τ _)
    rw [hN, h0]
    have key : ∀ j (σ : St a b), (HS.body (f x) (s.rename f g))^[j] (push f g τ σ) =
        push f g τ ((HS.body x s)^[j] σ) := by
      intro j
      induction j with
      | zero => intro σ; rfl
      | succ j ihj =>
        intro σ
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihj]
        generalize (HS.body x s)^[j] σ = ρ
        unfold HS.body
        rw [ih, pull_push hf hg, push_push hf hg]
        have e1 : (push f g τ (s.exec ρ)).s (f x) = (s.exec ρ).s x := hf.extend_apply _ _ x
        rw [e1, setS_push hf hg]
    exact key _ _

theorem body_rename (x : Fin a) (s : HS a b) (τ : St a' b') (σ : St a b) :
    HS.body (f x) (s.rename f g) (push f g τ σ) = push f g τ (HS.body x s σ) := by
  unfold HS.body
  rw [exec_rename hf hg, pull_push hf hg, push_push hf hg]
  have e1 : (push f g τ (s.exec σ)).s (f x) = (s.exec σ).s x := hf.extend_apply _ _ x
  rw [e1, setS_push hf hg]

theorem iter_body_rename (x : Fin a) (s : HS a b) (τ : St a' b') :
    ∀ j (σ : St a b), (HS.body (f x) (s.rename f g))^[j] (push f g τ σ) = push f g τ ((HS.body x s)^[j] σ)
  | 0, _ => rfl
  | j + 1, σ => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iter_body_rename x s τ j σ,
      body_rename hf hg]

/-- **Safety of a renamed program.** -/
theorem safe_rename {O L : ℕ} (s : HS a b) : ∀ τ : St a' b', (s.rename f g).Safe O L τ ↔ s.Safe O L (pull f g τ) := by
  induction s with
  | skip => intro τ; exact Iff.rfl
  | op x o y z => intro τ; simp only [HS.rename, HS.Safe, Arg.eval_rename]; rfl
  | get x A i => intro τ; simp only [HS.rename, HS.Safe, Arg.eval_rename]; rfl
  | put A i y => intro τ; simp only [HS.rename, HS.Safe, Arg.eval_rename]; rfl
  | seq s t ihs iht =>
    intro τ
    simp only [HS.rename, HS.Safe]
    rw [ihs, iht, exec_rename hf hg, pull_push hf hg]
  | ite c s t ihs iht =>
    intro τ
    simp only [HS.rename, HS.Safe, Arg.eval_rename]
    by_cases h : c.eval (τ.s ∘ f) ≠ 0
    · rw [if_pos h, if_pos (show c.eval (pull f g τ).s ≠ 0 from h), ihs]; rfl
    · rw [if_neg h, if_neg (show ¬ c.eval (pull f g τ).s ≠ 0 from h), iht]; rfl
  | loop x n s ih =>
    intro τ
    have h0 : setS τ (f x) 0 = push f g τ (setS (pull f g τ) x 0) := by
      rw [← setS_push hf hg, push_pull hf hg]
    have hN : (n.rename f).eval (setS τ (f x) 0).s = n.eval (setS (pull f g τ) x 0).s := by
      rw [h0, Arg.eval_rename]
      congr 1
      exact congrArg St.s (pull_push hf hg τ _)
    have key := iter_body_rename hf hg x s τ
    simp only [HS.rename, HS.Safe]
    rw [hN, h0]
    refine and_congr Iff.rfl (forall_congr' fun j => imp_congr Iff.rfl ?_)
    rw [key, ih, pull_push hf hg, exec_rename hf hg, pull_push hf hg, push_push hf hg]
    have e1 : (push f g τ (s.exec ((HS.body x s)^[j] (setS (pull f g τ) x 0)))).s (f x) =
        (s.exec ((HS.body x s)^[j] (setS (pull f g τ) x 0))).s x := hf.extend_apply _ _ x
    rw [e1]

/-- **Operation count of a renamed program.** -/
theorem steps_rename (L : ℕ) (s : HS a b) : ∀ τ : St a' b', (s.rename f g).steps L τ = s.steps L (pull f g τ) := by
  induction s with
  | skip => intro τ; rfl
  | op x o y z => intro τ; rfl
  | get x A i => intro τ; rfl
  | put A i y => intro τ; rfl
  | seq s t ihs iht =>
    intro τ
    simp only [HS.rename, HS.steps]
    rw [ihs, iht, exec_rename hf hg, pull_push hf hg]
  | ite c s t ihs iht =>
    intro τ
    simp only [HS.rename, HS.steps, Arg.eval_rename]
    by_cases h : c.eval (τ.s ∘ f) ≠ 0
    · rw [if_pos h, if_pos (show c.eval (pull f g τ).s ≠ 0 from h), ihs]
    · rw [if_neg h, if_neg (show ¬ c.eval (pull f g τ).s ≠ 0 from h), iht]
  | loop x n s ih =>
    intro τ
    have h0 : setS τ (f x) 0 = push f g τ (setS (pull f g τ) x 0) := by
      rw [← setS_push hf hg, push_pull hf hg]
    have hN : (n.rename f).eval (setS τ (f x) 0).s = n.eval (setS (pull f g τ) x 0).s := by
      rw [h0, Arg.eval_rename]
      congr 1
      exact congrArg St.s (pull_push hf hg τ _)
    have key := iter_body_rename hf hg x s τ
    simp only [HS.rename, HS.steps]
    rw [hN, h0]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [key, ih, pull_push hf hg]

end

end HL

end RM

end RegularSampling
