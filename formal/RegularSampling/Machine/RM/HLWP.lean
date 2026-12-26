/-
  M5, certified numerics: a weakest-precondition calculus for loop-free HL code.

  `wp O L s Q σ` is defined by recursion on `s`: an operation contributes the bound on its result (operands are
  bounded in `Good` states), divisors' positivity and index bounds, and passes the updated state on. For loop-free
  code `simp only [wp, …]` turns `wp` into arithmetic conditions on the initial state (`hl_wp`). A loop contributes
  its safety and result semantically; loops are composed through triples (`HT.loop`). `wp_sound` and `HT.of_wp` give
  safety and the postcondition, `HT.of_wp` also the operation count.
-/
import RegularSampling.Machine.RM.HLTriple

namespace RegularSampling

namespace RM

namespace HL

variable {a b : ℕ} {O L : ℕ}

/-- **Weakest preconditions** (safety and postcondition from a `Good` state). -/
def wp (O L : ℕ) : HS a b → (St a b → Prop) → St a b → Prop
  | .skip, Q, σ => Q σ
  | .op x o y z, Q, σ => y.ok O ∧ z.ok O ∧ |o.f (y.eval σ.s) (z.eval σ.s)| < O ∧
      ((o = .div ∨ o = .mod) → 0 < z.eval σ.s) ∧ Q (setS σ x (o.f (y.eval σ.s) (z.eval σ.s)))
  | .get x A i, Q, σ => i.ok O ∧ 0 ≤ i.eval σ.s ∧ i.eval σ.s < L ∧ Q (setS σ x (σ.A A (i.eval σ.s).toNat))
  | .put A i y, Q, σ => i.ok O ∧ y.ok O ∧ 0 ≤ i.eval σ.s ∧ i.eval σ.s < L ∧
      Q (setA σ A (i.eval σ.s).toNat (y.eval σ.s))
  | .seq s t, Q, σ => wp O L s (wp O L t Q) σ
  | .ite c s t, Q, σ => c.ok O ∧ (c.eval σ.s ≠ 0 → wp O L s Q σ) ∧ (c.eval σ.s = 0 → wp O L t Q σ)
  | .loop x n s, Q, σ => (HS.loop x n s).Safe O L σ ∧ Q ((HS.loop x n s).exec σ)

/-- **Soundness of `wp`.** -/
theorem wp_sound (hO : 1 ≤ O) : ∀ (s : HS a b) (Q : St a b → Prop) (σ : St a b), Good O L σ → wp O L s Q σ →
    s.Safe O L σ ∧ Q (s.exec σ)
  | .skip, _, _, _, h => ⟨trivial, h⟩
  | .op _ _ _ _, _, _, hg, ⟨hy, hz, hf, hd, hq⟩ => ⟨⟨Arg.lt_of_ok hg hy, Arg.lt_of_ok hg hz, hf, hd⟩, hq⟩
  | .get _ _ _, _, _, hg, ⟨hi, h0, hL, hq⟩ => ⟨⟨h0, hL, Arg.lt_of_ok hg hi⟩, hq⟩
  | .put _ _ _, _, _, hg, ⟨hi, hy, h0, hL, hq⟩ => ⟨⟨h0, hL, Arg.lt_of_ok hg hi, Arg.lt_of_ok hg hy⟩, hq⟩
  | .seq s t, Q, σ, hg, h => by
    obtain ⟨h1, h2⟩ := wp_sound hO s _ σ hg h
    obtain ⟨h3, h4⟩ := wp_sound hO t Q _ (good_exec hO hg h1) h2
    exact ⟨⟨h1, h3⟩, h4⟩
  | .ite c s t, Q, σ, hg, ⟨hc, h1, h2⟩ => by
    by_cases hcv : c.eval σ.s ≠ 0
    · obtain ⟨a1, b1⟩ := wp_sound hO s Q σ hg (h1 hcv)
      exact ⟨⟨Arg.lt_of_ok hg hc, by rw [if_pos hcv]; exact a1⟩, by rw [exec_ite, if_pos hcv]; exact b1⟩
    · have hcv' : c.eval σ.s = 0 := not_not.1 hcv
      obtain ⟨a1, b1⟩ := wp_sound hO t Q σ hg (h2 hcv')
      exact ⟨⟨Arg.lt_of_ok hg hc, by rw [if_neg hcv]; exact a1⟩, by rw [exec_ite, if_neg hcv]; exact b1⟩
  | .loop _ _ _, _, _, _, h => h

theorem wp_mono {s : HS a b} {Q Q' : St a b → Prop} (hQ : ∀ τ, Q τ → Q' τ) :
    ∀ {σ : St a b}, wp O L s Q σ → wp O L s Q' σ := by
  induction s generalizing Q Q' with
  | skip => exact fun h => hQ _ h
  | op x o y z => exact fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, hQ _ h5⟩
  | get x A i => exact fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, hQ _ h4⟩
  | put A i y => exact fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, hQ _ h5⟩
  | seq s t ihs iht => exact fun h => ihs (fun τ h' => iht hQ h') h
  | ite c s t ihs iht => exact fun ⟨h1, h2, h3⟩ => ⟨h1, fun h => ihs hQ (h2 h), fun h => iht hQ (h3 h)⟩
  | loop x n s _ => exact fun ⟨h1, h2⟩ => ⟨h1, hQ _ h2⟩

/-- A safe run satisfying `Q` meets the weakest precondition (no `Good` state needed). -/
theorem wp_of_safe : ∀ {s : HS a b} {Q : St a b → Prop} {σ : St a b}, s.Safe O L σ → Q (s.exec σ) → wp O L s Q σ
  | .skip, _, _, _, h => h
  | .op _ _ y z, _, _, ⟨hy, hz, hf, hd⟩, hq => ⟨by cases y <;> simp_all [Arg.ok, Arg.eval],
      by cases z <;> simp_all [Arg.ok, Arg.eval], hf, hd, hq⟩
  | .get _ _ i, _, _, ⟨h0, hL, hi⟩, hq => ⟨by cases i <;> simp_all [Arg.ok, Arg.eval], h0, hL, hq⟩
  | .put _ i y, _, _, ⟨h0, hL, hi, hy⟩, hq => ⟨by cases i <;> simp_all [Arg.ok, Arg.eval],
      by cases y <;> simp_all [Arg.ok, Arg.eval], h0, hL, hq⟩
  | .seq s₁ t₁, Q, _, ⟨h1, h2⟩, hq => wp_of_safe (s := s₁) (Q := wp O L t₁ Q) h1 (wp_of_safe (s := t₁) h2 hq)
  | .ite c s t, Q, σ, ⟨hc, hst⟩, hq => by
    refine ⟨by cases c <;> simp_all [Arg.ok, Arg.eval], fun hcv => ?_, fun hcv => ?_⟩
    · rw [if_pos hcv] at hst; rw [exec_ite, if_pos hcv] at hq; exact wp_of_safe hst hq
    · have hcv' : ¬ c.eval σ.s ≠ 0 := not_not.2 hcv
      rw [if_neg hcv'] at hst; rw [exec_ite, if_neg hcv'] at hq; exact wp_of_safe hst hq
  | .loop _ _ _, _, _, h, hq => ⟨h, hq⟩

/-- **Triples from weakest preconditions.** -/
theorem HT.of_wp (hO : 1 ≤ O) {P Q : St a b → Prop} {s : HS a b} {S : ℕ}
    (h : ∀ σ, Good O L σ → P σ → wp O L s Q σ ∧ s.steps L σ ≤ S) : HT O L P s Q S := fun σ hg hp => by
  obtain ⟨h1, h2⟩ := h σ hg hp
  obtain ⟨a1, b1⟩ := wp_sound hO s Q σ hg h1
  exact ⟨a1, b1, h2⟩

/-- A triple inside a weakest precondition (for a sub-program between loop-free parts). -/
theorem wp_of_HT (hO : 1 ≤ O) {P Q R : St a b → Prop} {s : HS a b} {S : ℕ} (h : HT O L P s R S)
    {σ : St a b} (hg : Good O L σ) (hp : P σ) (hR : ∀ τ, Good O L τ → R τ → Q τ) :
    s.Safe O L σ ∧ Q (s.exec σ) := by
  obtain ⟨a1, b1, -⟩ := h σ hg hp
  exact ⟨a1, hR _ (good_exec hO hg a1) b1⟩

/-! ### Simp lemmas for the state after updates -/

theorem setS_s_apply (σ : St a b) (x y : Fin a) (v : ℤ) : (setS σ x v).s y = if y = x then v else σ.s y := by
  simp [setS, Function.update_apply]

@[simp] theorem steps_skip' (L : ℕ) (σ : St a b) : (HS.skip : HS a b).steps L σ = 1 := rfl
@[simp] theorem steps_get' (L : ℕ) (x : Fin a) (A : Fin b) (i : Arg a) (σ : St a b) :
    (HS.get x A i).steps L σ = 100 + 12 * L := rfl
@[simp] theorem steps_put' (L : ℕ) (A : Fin b) (i y : Arg a) (σ : St a b) :
    (HS.put A i y).steps L σ = 160 + 12 * L := rfl
@[simp] theorem steps_seq' (L : ℕ) (s t : HS a b) (σ : St a b) :
    (HS.seq s t).steps L σ = s.steps L σ + t.steps L (s.exec σ) := rfl

@[simp] theorem Arg.ok_c_iff (z : ℤ) : (Arg.c z : Arg a).ok O ↔ |z| < O := Iff.rfl

/-- Unfold `wp` of loop-free code into conditions on the initial state. -/
macro "hl_wp" : tactic =>
  `(tactic| simp only [wp, Arg.eval_v, Arg.eval_c, Arg.ok_v, Arg.ok_c_iff, Op.f, setS_s_apply, setS_A, setA_s,
    setA_A, true_and, and_true, Fin.isValue, reduceIte, ite_true, ite_false, Fin.reduceEq, reduceCtorEq, or_self,
    false_or, or_false, true_or, or_true, false_implies, true_implies, abs_one, abs_zero, ne_eq, not_false_eq_true,
    add_zero, zero_add, mul_one, one_mul, pow_zero, eq_self_iff_true, false_and, and_false])

/-- Close `|e| < O` for a natural-valued expression `e` (casts of naturals) by `omega`. -/
macro "hl_abs" : tactic =>
  `(tactic| first
    | (norm_cast; done)
    | (norm_cast; omega)
    | (norm_cast; simp only [Nat.abs_cast, Nat.cast_lt]; omega)
    | (rw [abs_lt]; constructor <;> push_cast <;> omega)
    | (norm_num; omega)
    | omega)

/-- Close the side conditions left by `hl_wp`. -/
macro "hl_close" : tactic =>
  `(tactic| (and_intros <;> first | assumption | rfl | hl_abs | (push_cast; ring) | simp))

end HL

end RM

end RegularSampling
