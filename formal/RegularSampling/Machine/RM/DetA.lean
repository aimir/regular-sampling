/-
  M5, layer F3: deterministic abstract programs. `DetA A F K`: the abstract law of `A` at `a` is the point mass at
  `F a`, with cost at most `K a`. Closed under sequencing, branching and ranked loops; with `ACode.toOpImpl` a
  deterministic abstract program becomes a single operation of its level.
-/
import RegularSampling.Machine.RM.Det

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

variable {r : ℕ} {σ : Type} {abs : List (Col r) → σ} {Inv : List (Col r) → Prop}

/-- A deterministic abstract program. -/
def DetA (A : ACode abs Inv) (F : σ → σ) (K : σ → ℝ≥0∞) : Prop :=
  ∀ a, IsPt (A.aden a) (F a) ∧ (A.aden a).cost 0 ≤ K a

namespace DetA

theorem op (f : σ → σ) (κ : σ → ℕ) (impl : OpImpl abs Inv f κ) :
    DetA (.op f κ impl) f fun a => (κ a : ℝ≥0∞) := by
  intro a
  refine ⟨fun G => ?_, ?_⟩
  · rw [ACode.aden, tsum_work, tsum_rpure]
  · rw [ACode.aden, ACode.cost_bind_work0, cost_pure, add_zero]

theorem seq {A₁ A₂ : ACode abs Inv} {F₁ F₂ : σ → σ} {K₁ K₂ : σ → ℝ≥0∞} (h₁ : DetA A₁ F₁ K₁)
    (h₂ : DetA A₂ F₂ K₂) : DetA (.seq A₁ A₂) (fun a => F₂ (F₁ a)) fun a => K₁ a + K₂ (F₁ a) := by
  intro a
  refine ⟨fun G => ?_, ?_⟩
  · rw [ACode.aden, tsum_bind, (h₁ a).1 (fun x => ∑' y, (A₂.aden x).dist y * G y), (h₂ _).1]
  · rw [ACode.aden, cost_bind, (h₁ a).1 (fun x => (A₂.aden x).cost 0)]
    exact add_le_add (h₁ a).2 (h₂ _).2

theorem mono {A : ACode abs Inv} {F : σ → σ} {K K' : σ → ℝ≥0∞} (h : DetA A F K) (hK : ∀ a, K a ≤ K' a) :
    DetA A F K' := fun a => ⟨(h a).1, (h a).2.trans (hK a)⟩

theorem ite (tst : σ → Bool) (κ : σ → ℕ) (impl : TestImpl abs Inv tst κ) {A₁ A₂ : ACode abs Inv}
    {F₁ F₂ : σ → σ} {K₁ K₂ : σ → ℝ≥0∞} (h₁ : DetA A₁ F₁ K₁) (h₂ : DetA A₂ F₂ K₂) :
    DetA (.ite tst κ impl A₁ A₂) (fun a => if tst a then F₁ a else F₂ a)
      fun a => (κ a : ℝ≥0∞) + if tst a then K₁ a else K₂ a := by
  intro a
  refine ⟨fun G => ?_, ?_⟩
  · rw [ACode.aden, tsum_work]
    dsimp only
    split_ifs
    · exact (h₁ a).1 G
    · exact (h₂ a).1 G
  · rw [ACode.aden, ACode.cost_bind_work0]
    dsimp only
    refine add_le_add le_rfl ?_
    split_ifs
    · exact (h₁ a).2
    · exact (h₂ a).2

/-- **Ranked deterministic loops.** -/
theorem loop (tst : σ → Bool) (κ : σ → ℕ) (impl : TestImpl abs Inv tst κ) {A : ACode abs Inv} {F : σ → σ}
    {K : σ → ℝ≥0∞} (h : DetA A F K) (rank : σ → ℕ) (hrank : ∀ a, tst a = true → rank (F a) < rank a)
    (fin : σ → σ) (hfin : ∀ a, fin a = if tst a then fin (F a) else a) (Φ : σ → ℝ≥0∞)
    (hΦ : ∀ a, (κ a : ℝ≥0∞) + (if tst a then K a + Φ (F a) else 0) ≤ Φ a) :
    DetA (.loop tst κ impl A) fin Φ := by
  set step : σ → σ ⊕ σ := fun a => if tst a then .inl (F a) else .inr a with hstep
  set body : σ → Rand (σ ⊕ σ) := fun a => .bind (.work (κ a) 0) fun _ =>
    if tst a then Rand.map .inl (A.aden a) else .pure (.inr a) with hbody
  have hpt : ∀ a, IsPt (body a) (step a) := by
    intro a G
    rw [hbody, tsum_work, hstep]
    simp only
    split_ifs
    · rw [tsum_rmap]; exact (h a).1 fun y => G (.inl y)
    · rw [tsum_rpure]
  have hrank' : ∀ s s', step s = .inl s' → rank s' < rank s := by
    intro s s' hs
    simp only [hstep] at hs
    split_ifs at hs with ha
    · simp only [Sum.inl.injEq] at hs; rw [← hs]; exact hrank s ha
  have hfin' : ∀ s, fin s = Sum.elim fin id (step s) := by
    intro s; rw [hfin s, hstep]; simp only; split_ifs <;> rfl
  intro a
  refine ⟨iter_isPt body step hpt rank hrank' fin hfin' a, ?_⟩
  change (Rand.iter a body).cost 0 ≤ Φ a
  rw [cost_iter]
  refine iterCost_le_of_super _ _ Φ (fun s => ?_) a
  rw [costOp, (hpt s) (Sum.elim Φ fun _ => 0)]
  refine le_trans ?_ (hΦ s)
  rw [hbody]
  simp only [hstep]
  rw [ACode.cost_bind_work0]
  split_ifs
  · rw [cost_map]
    simp only [Sum.elim_inl]
    rw [add_assoc]
    exact add_le_add le_rfl (add_le_add (h s).2 le_rfl)
  · rw [cost_pure]
    simp

end DetA

end RM

end RegularSampling
