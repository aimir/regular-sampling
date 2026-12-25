/-
  M5, certified numerics: triples for HL programs.

  `HT O L P s Q S`: from every state that is `Good` (values below `O`, arrays zero from `L` on) and satisfies `P`,
  the program `s` runs safely (`Safe O L`), ends in a state satisfying `Q`, and takes at most `S` operations of the
  compiled program. Triples compose (`seq`, `ite`, `loop` with an invariant), so semantics, safety and operation counts
  of a program are proved in one pass; `HT.run` turns a triple into a run of the compiled LOOP program.
-/
import RegularSampling.Machine.RM.HLLib

namespace RegularSampling

namespace RM

namespace HL

open FullParams

variable {a b : ℕ} {O L : ℕ}

/-- Operands that are safe in every `Good` state: variables, and constants below `O`. -/
def Arg.ok (O : ℕ) : Arg a → Prop
  | .v _ => True
  | .c z => |z| < O

theorem Arg.lt_of_ok {σ : St a b} (hg : Good O L σ) : ∀ {y : Arg a}, y.ok O → |y.eval σ.s| < O
  | .v x, _ => hg.1 x
  | .c _, h => h

@[simp] theorem Arg.ok_v (x : Fin a) : (Arg.v x).ok O := trivial

theorem Arg.ok_c {z : ℤ} (h : |z| < O) : (Arg.c z : Arg a).ok O := h

/-- **Triples.** -/
def HT (O L : ℕ) (P : St a b → Prop) (s : HS a b) (Q : St a b → Prop) (S : ℕ) : Prop :=
  ∀ σ, Good O L σ → P σ → s.Safe O L σ ∧ Q (s.exec σ) ∧ s.steps L σ ≤ S

theorem good_exec (hO : 1 ≤ O) {s : HS a b} {σ : St a b} (hg : Good O L σ) (hs : s.Safe O L σ) :
    Good O L (s.exec σ) :=
  (compile_exec hO s σ hg hs).2

namespace HT

variable {P Q R : St a b → Prop} {s t : HS a b} {S S₁ S₂ : ℕ}

theorem conseq {P' Q' : St a b → Prop} {S' : ℕ} (h : HT O L P s Q S) (hP : ∀ σ, P' σ → P σ)
    (hQ : ∀ σ, Q σ → Q' σ) (hS : S ≤ S') : HT O L P' s Q' S' := fun σ hg hp => by
  obtain ⟨h1, h2, h3⟩ := h σ hg (hP σ hp)
  exact ⟨h1, hQ _ h2, h3.trans hS⟩

theorem pre {P' : St a b → Prop} (h : HT O L P s Q S) (hP : ∀ σ, P' σ → P σ) : HT O L P' s Q S :=
  h.conseq hP (fun _ h => h) le_rfl

theorem post {Q' : St a b → Prop} (h : HT O L P s Q S) (hQ : ∀ σ, Q σ → Q' σ) : HT O L P s Q' S :=
  h.conseq (fun _ h => h) hQ le_rfl

theorem weaken {S' : ℕ} (h : HT O L P s Q S) (hS : S ≤ S') : HT O L P s Q S' :=
  h.conseq (fun _ h => h) (fun _ h => h) hS

/-- Preconditions may be used in the postcondition (for parameters fixed by the precondition). -/
theorem and_pre {C : Prop} (h : C → HT O L P s Q S) : HT O L (fun σ => C ∧ P σ) s Q S := fun σ hg hp =>
  h hp.1 σ hg hp.2

theorem skip : HT O L P (.skip : HS a b) P 1 := fun _ _ hp => ⟨trivial, hp, le_rfl⟩

theorem seq (hO : 1 ≤ O) (h1 : HT O L P s R S₁) (h2 : HT O L R t Q S₂) : HT O L P (.seq s t) Q (S₁ + S₂) := by
  intro σ hg hp
  obtain ⟨a1, b1, c1⟩ := h1 σ hg hp
  obtain ⟨a2, b2, c2⟩ := h2 _ (good_exec hO hg a1) b1
  exact ⟨⟨a1, a2⟩, b2, by rw [steps_seq]; omega⟩

theorem op (x : Fin a) (o : Op) {y z : Arg a} (hy : y.ok O) (hz : z.ok O)
    (h : ∀ σ, Good O L σ → P σ → |o.f (y.eval σ.s) (z.eval σ.s)| < O ∧
      ((o = .div ∨ o = .mod) → 0 < z.eval σ.s) ∧ Q (setS σ x (o.f (y.eval σ.s) (z.eval σ.s)))) :
    HT O L P (.op x o y z) Q 80 := fun σ hg hp => by
  obtain ⟨h1, h2, h3⟩ := h σ hg hp
  exact ⟨⟨Arg.lt_of_ok hg hy, Arg.lt_of_ok hg hz, h1, h2⟩, h3, le_rfl⟩

theorem get (x : Fin a) (A : Fin b) {i : Arg a} (hi : i.ok O)
    (h : ∀ σ, Good O L σ → P σ → 0 ≤ i.eval σ.s ∧ i.eval σ.s < L ∧ Q (setS σ x (σ.A A (i.eval σ.s).toNat))) :
    HT O L P (.get x A i) Q (100 + 12 * L) := fun σ hg hp => by
  obtain ⟨h1, h2, h3⟩ := h σ hg hp
  exact ⟨⟨h1, h2, Arg.lt_of_ok hg hi⟩, h3, le_rfl⟩

theorem put (A : Fin b) {i y : Arg a} (hi : i.ok O) (hy : y.ok O)
    (h : ∀ σ, Good O L σ → P σ → 0 ≤ i.eval σ.s ∧ i.eval σ.s < L ∧ Q (setA σ A (i.eval σ.s).toNat (y.eval σ.s))) :
    HT O L P (.put A i y) Q (160 + 12 * L) := fun σ hg hp => by
  obtain ⟨h1, h2, h3⟩ := h σ hg hp
  exact ⟨⟨h1, h2, Arg.lt_of_ok hg hi, Arg.lt_of_ok hg hy⟩, h3, le_rfl⟩

theorem ite {c : Arg a} (hc : c.ok O) (h1 : HT O L (fun σ => P σ ∧ c.eval σ.s ≠ 0) s Q S₁)
    (h2 : HT O L (fun σ => P σ ∧ c.eval σ.s = 0) t Q S₂) : HT O L P (.ite c s t) Q (30 + max S₁ S₂) := by
  intro σ hg hp
  by_cases hcv : c.eval σ.s ≠ 0
  · obtain ⟨a1, b1, c1⟩ := h1 σ hg ⟨hp, hcv⟩
    refine ⟨⟨Arg.lt_of_ok hg hc, by rw [if_pos hcv]; exact a1⟩, by rw [exec_ite, if_pos hcv]; exact b1, ?_⟩
    show 30 + (if c.eval σ.s ≠ 0 then _ else _) ≤ _
    rw [if_pos hcv]; omega
  · have hcv' : c.eval σ.s = 0 := not_not.1 hcv
    obtain ⟨a1, b1, c1⟩ := h2 σ hg ⟨hp, hcv'⟩
    refine ⟨⟨Arg.lt_of_ok hg hc, by rw [if_neg hcv]; exact a1⟩,
      by rw [exec_ite, if_neg hcv]; exact b1, ?_⟩
    show 30 + (if c.eval σ.s ≠ 0 then _ else _) ≤ _
    rw [if_neg hcv]; omega

/-- **Loops**, from an invariant `I j` at the start of round `j`. -/
theorem loop (hO : 1 ≤ O) (x : Fin a) (n : Arg a) (s : HS a b) (N S : ℕ) (I : ℕ → St a b → Prop)
    (h0 : ∀ σ, Good O L σ → P σ →
      |n.eval (setS σ x 0).s| < O ∧ (n.eval (setS σ x 0).s).toNat = N ∧ I 0 (setS σ x 0))
    (hb : ∀ j < N, HT O L (I j) s (fun τ => |τ.s x + 1| < O ∧ I (j + 1) (setS τ x (τ.s x + 1))) S)
    (hQ : ∀ τ, I N τ → Q τ) : HT O L P (.loop x n s) Q (20 + N * (S + 12)) := by
  intro σ hg hp
  obtain ⟨hn, hN, hI0⟩ := h0 σ hg hp
  set σ0 := setS σ x 0
  have hg0 : Good O L σ0 := Good_setS hg x (by simp; omega)
  have hit : ∀ j ≤ N, Good O L ((HS.body x s)^[j] σ0) ∧ I j ((HS.body x s)^[j] σ0) := by
    intro j hj
    induction j with
    | zero => exact ⟨hg0, hI0⟩
    | succ j ih =>
      obtain ⟨g, i⟩ := ih (by omega)
      obtain ⟨a1, ⟨b1, b2⟩, -⟩ := hb j (by omega) _ g i
      rw [Function.iterate_succ_apply']
      exact ⟨Good_setS (good_exec hO g a1) x b1, b2⟩
  refine ⟨⟨hn, fun j hj => ?_⟩, ?_, ?_⟩
  · rw [hN] at hj
    obtain ⟨g, i⟩ := hit j hj.le
    obtain ⟨a1, ⟨b1, -⟩, -⟩ := hb j hj _ g i
    exact ⟨a1, b1⟩
  · rw [HS.exec_loop, hN]
    exact hQ _ (hit N le_rfl).2
  · show 20 + ∑ j ∈ Finset.range (n.eval σ0.s).toNat, (s.steps L ((HS.body x s)^[j] σ0) + 12) ≤ _
    rw [hN]
    have : ∑ j ∈ Finset.range N, (s.steps L ((HS.body x s)^[j] σ0) + 12) ≤ ∑ _j ∈ Finset.range N, (S + 12) :=
      Finset.sum_le_sum fun j hj => by
        have hj' := Finset.mem_range.1 hj
        obtain ⟨g, i⟩ := hit j hj'.le
        have := (hb j hj' _ g i).2.2
        omega
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    omega

/-- A triple gives a run of the compiled program. -/
theorem run (hO : 1 ≤ O) (h : HT O L P s Q S) {σ : St a b} (hg : Good O L σ) (hp : P σ) :
    LS.Run (compile s) (enc O L σ) (enc O L (s.exec σ)) S (Nat.size (VB O L)) ∧ Good O L (s.exec σ) ∧
      Q (s.exec σ) := by
  obtain ⟨h1, h2, h3⟩ := h σ hg hp
  exact ⟨(compile_run hO s σ hg h1).mono h3 le_rfl, good_exec hO hg h1, h2⟩

end HT

/-! ### Safety step by step, threading `Good` -/

section SafeG

variable {s t : HS a b} {σ : St a b}

theorem safe_seqG (hO : 1 ≤ O) (hg : Good O L σ) (hs : s.Safe O L σ)
    (ht : Good O L (s.exec σ) → t.Safe O L (s.exec σ)) : (HS.seq s t).Safe O L σ :=
  ⟨hs, ht (good_exec hO hg hs)⟩

theorem safe_opG (hg : Good O L σ) (x : Fin a) (o : Op) {y z : Arg a} (hy : y.ok O) (hz : z.ok O)
    (hf : |o.f (y.eval σ.s) (z.eval σ.s)| < O) (hd : (o = .div ∨ o = .mod) → 0 < z.eval σ.s) :
    (HS.op x o y z : HS a b).Safe O L σ :=
  ⟨Arg.lt_of_ok hg hy, Arg.lt_of_ok hg hz, hf, hd⟩

theorem safe_getG (hg : Good O L σ) (x : Fin a) (A : Fin b) {i : Arg a} (hi : i.ok O) (h0 : 0 ≤ i.eval σ.s)
    (hL : i.eval σ.s < L) : (HS.get x A i : HS a b).Safe O L σ :=
  ⟨h0, hL, Arg.lt_of_ok hg hi⟩

theorem safe_putG (hg : Good O L σ) (A : Fin b) {i y : Arg a} (hi : i.ok O) (hy : y.ok O) (h0 : 0 ≤ i.eval σ.s)
    (hL : i.eval σ.s < L) : (HS.put A i y : HS a b).Safe O L σ :=
  ⟨h0, hL, Arg.lt_of_ok hg hi, Arg.lt_of_ok hg hy⟩

theorem safe_iteG (hg : Good O L σ) {c : Arg a} (hc : c.ok O)
    (h : if c.eval σ.s ≠ 0 then s.Safe O L σ else t.Safe O L σ) : (HS.ite c s t).Safe O L σ :=
  ⟨Arg.lt_of_ok hg hc, h⟩

theorem not_divmod_add : ¬ (Op.add = .div ∨ Op.add = .mod) := by decide
theorem not_divmod_sub : ¬ (Op.sub = .div ∨ Op.sub = .mod) := by decide
theorem not_divmod_mul : ¬ (Op.mul = .div ∨ Op.mul = .mod) := by decide
theorem not_divmod_lt : ¬ (Op.lt = .div ∨ Op.lt = .mod) := by decide
theorem not_divmod_eq : ¬ (Op.eq = .div ∨ Op.eq = .mod) := by decide

/-- **Safe loops**, threading `Good` through an invariant. -/
theorem safe_loopG (hO : 1 ≤ O) (x : Fin a) (n : Arg a) (s : HS a b) (σ : St a b) (hg : Good O L σ)
    (P : ℕ → St a b → Prop) (h0 : P 0 (setS σ x 0))
    (hstep : ∀ j τ, j < (n.eval (setS σ x 0).s).toNat → P j τ → P (j + 1) (HS.body x s τ))
    (hn : |n.eval (setS σ x 0).s| < O)
    (hs : ∀ j τ, j < (n.eval (setS σ x 0).s).toNat → P j τ → Good O L τ → s.Safe O L τ ∧ |(s.exec τ).s x + 1| < O) :
    (HS.loop x n s).Safe O L σ := by
  have hit : ∀ j ≤ (n.eval (setS σ x 0).s).toNat, Good O L ((HS.body x s)^[j] (setS σ x 0)) := by
    intro j hj
    induction j with
    | zero => exact Good_setS hg x (by simp; omega)
    | succ j ih =>
      have g := ih (by omega)
      obtain ⟨a1, b1⟩ := hs j _ (by omega) (loop_inv x n s σ P h0 hstep j (by omega)) g
      rw [Function.iterate_succ_apply']
      exact Good_setS (good_exec hO g a1) x b1
  exact ⟨hn, fun j hj => hs j _ hj (loop_inv x n s σ P h0 hstep j hj.le) (hit j hj.le)⟩

end SafeG

namespace HT

/-- A triple from separate semantics, safety and operation count. -/
theorem of {P Q : St a b → Prop} {s : HS a b} {S : ℕ} (hs : ∀ σ, Good O L σ → P σ → s.Safe O L σ)
    (hq : ∀ σ, P σ → Q (s.exec σ)) (hst : ∀ σ, P σ → s.steps L σ ≤ S) : HT O L P s Q S :=
  fun σ hg hp => ⟨hs σ hg hp, hq σ hp, hst σ hp⟩

end HT

end HL

end RM

end RegularSampling
