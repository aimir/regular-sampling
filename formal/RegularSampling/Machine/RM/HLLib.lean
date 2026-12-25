/-
  M5, certified numerics: reasoning about HL programs.

  * access lemmas for `setS`, `setA`;
  * loop invariants (`loop_inv`) and safety of loops from invariants (`safe_loop`);
  * operation counts of loops with a uniform bound per iteration (`steps_loop_le`).
-/
import RegularSampling.Machine.RM.HL

namespace RegularSampling

namespace RM

namespace HL

variable {a b : ℕ}

/-! ### Access -/

@[simp] theorem setS_s_self (σ : St a b) (x : Fin a) (v : ℤ) : (setS σ x v).s x = v := by simp [setS]

theorem setS_s_ne (σ : St a b) {x y : Fin a} (h : y ≠ x) (v : ℤ) : (setS σ x v).s y = σ.s y := by
  simp [setS, Function.update_of_ne h]

@[simp] theorem setS_A (σ : St a b) (x : Fin a) (v : ℤ) : (setS σ x v).A = σ.A := rfl

@[simp] theorem setA_s (σ : St a b) (A : Fin b) (t : ℕ) (v : ℤ) : (setA σ A t v).s = σ.s := rfl

theorem setA_A (σ : St a b) (A B : Fin b) (t u : ℕ) (v : ℤ) :
    (setA σ A t v).A B u = if B = A ∧ u = t then v else σ.A B u := by
  unfold setA
  by_cases hB : B = A
  · subst hB
    by_cases hu : u = t
    · subst hu; simp
    · simp [Function.update_of_ne hu, hu]
  · simp [Function.update_of_ne hB, hB]

@[simp] theorem exec_skip (σ : St a b) : (HS.skip : HS a b).exec σ = σ := rfl

@[simp] theorem exec_op (x : Fin a) (o : Op) (y z : Arg a) (σ : St a b) :
    (HS.op x o y z).exec σ = setS σ x (o.f (y.eval σ.s) (z.eval σ.s)) := rfl

@[simp] theorem exec_get (x : Fin a) (A : Fin b) (i : Arg a) (σ : St a b) :
    (HS.get x A i).exec σ = setS σ x (σ.A A (i.eval σ.s).toNat) := rfl

@[simp] theorem exec_put (A : Fin b) (i y : Arg a) (σ : St a b) :
    (HS.put A i y).exec σ = setA σ A (i.eval σ.s).toNat (y.eval σ.s) := rfl

@[simp] theorem exec_seq (s t : HS a b) (σ : St a b) : (HS.seq s t).exec σ = t.exec (s.exec σ) := rfl

@[simp] theorem exec_ite (c : Arg a) (s t : HS a b) (σ : St a b) :
    (HS.ite c s t).exec σ = if c.eval σ.s ≠ 0 then s.exec σ else t.exec σ := rfl

@[simp] theorem Arg.eval_v (s : Fin a → ℤ) (x : Fin a) : (Arg.v x).eval s = s x := rfl
@[simp] theorem Arg.eval_c (s : Fin a → ℤ) (z : ℤ) : (Arg.c z : Arg a).eval s = z := rfl

/-! ### Loops -/

/-- **Loop invariants.** -/
theorem loop_inv (x : Fin a) (n : Arg a) (s : HS a b) (σ : St a b) (P : ℕ → St a b → Prop)
    (h0 : P 0 (setS σ x 0))
    (hstep : ∀ j τ, j < (n.eval (setS σ x 0).s).toNat → P j τ → P (j + 1) (HS.body x s τ)) :
    ∀ j ≤ (n.eval (setS σ x 0).s).toNat, P j ((HS.body x s)^[j] (setS σ x 0)) := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply']
    exact hstep j _ (by omega) (ih (by omega))

theorem loop_result (x : Fin a) (n : Arg a) (s : HS a b) (σ : St a b) (P : ℕ → St a b → Prop)
    (h0 : P 0 (setS σ x 0))
    (hstep : ∀ j τ, j < (n.eval (setS σ x 0).s).toNat → P j τ → P (j + 1) (HS.body x s τ)) :
    P (n.eval (setS σ x 0).s).toNat ((HS.loop x n s).exec σ) := by
  rw [HS.exec_loop]
  exact loop_inv x n s σ P h0 hstep _ le_rfl

/-- **Safety of a loop from an invariant.** -/
theorem safe_loop {O L : ℕ} (x : Fin a) (n : Arg a) (s : HS a b) (σ : St a b) (P : ℕ → St a b → Prop)
    (h0 : P 0 (setS σ x 0))
    (hstep : ∀ j τ, j < (n.eval (setS σ x 0).s).toNat → P j τ → P (j + 1) (HS.body x s τ))
    (hn : |n.eval (setS σ x 0).s| < O)
    (hs : ∀ j τ, j < (n.eval (setS σ x 0).s).toNat → P j τ → s.Safe O L τ ∧ |(s.exec τ).s x + 1| < O) :
    (HS.loop x n s).Safe O L σ :=
  ⟨hn, fun j hj => hs j _ hj (loop_inv x n s σ P h0 hstep j hj.le)⟩

/-- **Operation count of a loop** with a uniform bound per iteration. -/
theorem steps_loop_le (L : ℕ) (x : Fin a) (n : Arg a) (s : HS a b) (σ : St a b) (P : ℕ → St a b → Prop)
    (h0 : P 0 (setS σ x 0))
    (hstep : ∀ j τ, j < (n.eval (setS σ x 0).s).toNat → P j τ → P (j + 1) (HS.body x s τ)) (S : ℕ)
    (hS : ∀ j τ, j < (n.eval (setS σ x 0).s).toNat → P j τ → s.steps L τ ≤ S) :
    (HS.loop x n s).steps L σ ≤ 20 + (n.eval (setS σ x 0).s).toNat * (S + 12) := by
  show 20 + _ ≤ _
  have : ∑ j ∈ Finset.range (n.eval (setS σ x 0).s).toNat,
      (s.steps L ((HS.body x s)^[j] (setS σ x 0)) + 12) ≤
      ∑ _j ∈ Finset.range (n.eval (setS σ x 0).s).toNat, (S + 12) :=
    Finset.sum_le_sum fun j hj => by
      have hj' := Finset.mem_range.1 hj
      have := hS j _ hj' (loop_inv x n s σ P h0 hstep j hj'.le)
      omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  omega

theorem steps_seq (L : ℕ) (s t : HS a b) (σ : St a b) :
    (HS.seq s t).steps L σ = s.steps L σ + t.steps L (s.exec σ) := rfl

@[simp] theorem steps_op (L : ℕ) (x : Fin a) (o : Op) (y z : Arg a) (σ : St a b) :
    (HS.op x o y z).steps L σ = 80 := rfl

theorem safe_seq {O L : ℕ} (s t : HS a b) (σ : St a b) :
    (HS.seq s t).Safe O L σ ↔ s.Safe O L σ ∧ t.Safe O L (s.exec σ) := Iff.rfl

theorem safe_op {O L : ℕ} (x : Fin a) (o : Op) (y z : Arg a) (σ : St a b) :
    (HS.op x o y z).Safe O L σ ↔ |y.eval σ.s| < O ∧ |z.eval σ.s| < O ∧ |o.f (y.eval σ.s) (z.eval σ.s)| < O ∧
      ((o = .div ∨ o = .mod) → 0 < z.eval σ.s) := Iff.rfl

end HL

end RM

end RegularSampling
