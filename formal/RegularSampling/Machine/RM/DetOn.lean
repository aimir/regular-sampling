/-
  M5: deterministic abstract programs on an invariant set. `DetOn A I F K`: on states satisfying `I`, the abstract law
  of `A` is the point mass at `F a`, with cost at most `K a`. The loop rule only needs the body on invariant states
  where the test passes.
-/
import RegularSampling.Machine.RM.Loop

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

variable {r : ℕ} {σ : Type} {abs : List (Col r) → σ} {Inv : List (Col r) → Prop}

/-- Deterministic on the states satisfying `I`. -/
def DetOn (A : ACode abs Inv) (I : σ → Prop) (F : σ → σ) (K : σ → ℝ≥0∞) : Prop :=
  ∀ a, I a → IsPt (A.aden a) (F a) ∧ (A.aden a).cost 0 ≤ K a

namespace DetOn

theorem of_detA {A : ACode abs Inv} {F : σ → σ} {K : σ → ℝ≥0∞} (h : DetA A F K) (I : σ → Prop) : DetOn A I F K :=
  fun a _ => h a

theorem seq {A₁ A₂ : ACode abs Inv} {I₁ I₂ : σ → Prop} {F₁ F₂ : σ → σ} {K₁ K₂ : σ → ℝ≥0∞} (h₁ : DetOn A₁ I₁ F₁ K₁)
    (h₂ : DetOn A₂ I₂ F₂ K₂) (hI : ∀ a, I₁ a → I₂ (F₁ a)) :
    DetOn (.seq A₁ A₂) I₁ (fun a => F₂ (F₁ a)) fun a => K₁ a + K₂ (F₁ a) := by
  intro a ha
  obtain ⟨p₁, c₁⟩ := h₁ a ha
  obtain ⟨p₂, c₂⟩ := h₂ _ (hI a ha)
  refine ⟨fun G => ?_, ?_⟩
  · rw [ACode.aden, tsum_bind, p₁ (fun x => ∑' y, (A₂.aden x).dist y * G y), p₂]
  · rw [ACode.aden, cost_bind, p₁ (fun x => (A₂.aden x).cost 0)]
    exact add_le_add c₁ c₂

theorem ite (tst : σ → Bool) (κ : σ → ℕ) (impl : TestImpl abs Inv tst κ) {A₁ A₂ : ACode abs Inv} {I I₁ I₂ : σ → Prop}
    {F₁ F₂ : σ → σ} {K₁ K₂ : σ → ℝ≥0∞} (h₁ : DetOn A₁ I₁ F₁ K₁) (h₂ : DetOn A₂ I₂ F₂ K₂)
    (hI₁ : ∀ a, I a → tst a = true → I₁ a) (hI₂ : ∀ a, I a → tst a = false → I₂ a) :
    DetOn (.ite tst κ impl A₁ A₂) I (fun a => if tst a then F₁ a else F₂ a)
      fun a => (κ a : ℝ≥0∞) + if tst a then K₁ a else K₂ a := by
  intro a ha
  refine ⟨fun G => ?_, ?_⟩
  · rw [ACode.aden, tsum_work]
    dsimp only
    by_cases ht : tst a = true
    · simp only [ht, if_true]; exact (h₁ a (hI₁ a ha ht)).1 G
    · have ht' : tst a = false := by simpa using ht
      simp only [ht', Bool.false_eq_true, if_false]; exact (h₂ a (hI₂ a ha ht')).1 G
  · rw [ACode.aden, ACode.cost_bind_work0]
    dsimp only
    refine add_le_add le_rfl ?_
    by_cases ht : tst a = true
    · simp only [ht, if_true]; exact (h₁ a (hI₁ a ha ht)).2
    · have ht' : tst a = false := by simpa using ht
      simp only [ht', Bool.false_eq_true, if_false]; exact (h₂ a (hI₂ a ha ht')).2

theorem mono {A : ACode abs Inv} {I I' : σ → Prop} {F F' : σ → σ} {K K' : σ → ℝ≥0∞} (h : DetOn A I F K)
    (hI : ∀ a, I' a → I a) (hF : ∀ a, I' a → F a = F' a) (hK : ∀ a, I' a → K a ≤ K' a) : DetOn A I' F' K' :=
  fun a ha => ⟨by rw [← hF a ha]; exact (h a (hI a ha)).1, (h a (hI a ha)).2.trans (hK a ha)⟩

/-- **Loops on an invariant.** -/
theorem loop (tst : σ → Bool) (κ : σ → ℕ) (impl : TestImpl abs Inv tst κ) {A : ACode abs Inv} (I : σ → Prop)
    {F : σ → σ} {K : σ → ℝ≥0∞} (h : DetOn A (fun a => I a ∧ tst a = true) F K)
    (hI : ∀ a, I a → tst a = true → I (F a)) (rank : σ → ℕ) (hrank : ∀ a, I a → tst a = true → rank (F a) < rank a)
    (fin : σ → σ) (hfin : ∀ a, I a → fin a = if tst a then fin (F a) else a) (Φ : σ → ℝ≥0∞)
    (hΦ : ∀ a, I a → (κ a : ℝ≥0∞) + (if tst a then K a + Φ (F a) else 0) ≤ Φ a) :
    DetOn (.loop tst κ impl A) I fin Φ := by
  classical
  set step : σ → σ ⊕ σ := fun a => if tst a then .inl (F a) else .inr a with hstep
  set body : σ → Rand (σ ⊕ σ) := fun a => .bind (.work (κ a) 0) fun _ =>
    if tst a then Rand.map .inl (A.aden a) else .pure (.inr a) with hbody
  have hpt : ∀ a, I a → IsPt (body a) (step a) := by
    intro a ha G
    rw [hbody, tsum_work, hstep]
    simp only
    by_cases ht : tst a = true
    · simp only [ht, if_true]; rw [tsum_rmap]; exact (h a ⟨ha, ht⟩).1 fun y => G (.inl y)
    · simp only [ht, Bool.false_eq_true, if_false]; rw [tsum_rpure]
  set D : σ → σ ⊕ σ → ℝ≥0∞ := fun s x => (body s).dist x with hD
  have hgood : ∀ s s', I s → D s (.inl s') ≠ 0 → I s' ∧ rank s' < rank s := by
    intro s s' hs hne
    have e := (hpt s hs).dist_ne hne
    simp only [hstep] at e
    by_cases ht : tst s = true
    · simp only [ht, if_true, Sum.inl.injEq] at e
      rw [e]; exact ⟨hI s hs ht, hrank s hs ht⟩
    · simp [ht] at e
  intro a ha
  have hlaw : ∀ y, (Rand.iter a body).dist y = dl y (fin a) := by
    intro y
    rw [dist_iter]
    refine iterLim_eq_of_ranked_on D I rank y hgood (fun s b => dl b (fin s)) (fun s hs => ?_) a ha
    rw [stepOp_eq, hpt s hs, hfin s hs, hstep]
    simp only
    by_cases ht : tst s = true
    · simp only [ht, if_true, Sum.elim_inl]
    · simp only [ht, Bool.false_eq_true, if_false, Sum.elim_inr]
  refine ⟨fun G => ?_, ?_⟩
  · change ∑' y, (Rand.iter a body).dist y * G y = G (fin a)
    simp_rw [hlaw]
    exact tsum_dl (fin a) G
  · change (Rand.iter a body).cost 0 ≤ Φ a
    rw [cost_iter]
    set Ψ : σ → ℝ≥0∞ := fun s => if I s then Φ s else ⊤ with hΨ
    have hsuper : ∀ s, costOp D (fun s => (body s).cost 0) Ψ s ≤ Ψ s := by
      intro s
      by_cases hs : I s
      · rw [costOp, (hpt s hs) (Sum.elim Ψ fun _ => 0)]
        simp only [hΨ, if_pos hs]
        refine le_trans ?_ (hΦ s hs)
        rw [hbody, hstep]
        simp only
        rw [ACode.cost_bind_work0]
        by_cases ht : tst s = true
        · simp only [ht, if_true, Sum.elim_inl, if_pos (hI s hs ht)]
          rw [cost_map, add_assoc]
          exact add_le_add le_rfl (add_le_add (h s ⟨hs, ht⟩).2 le_rfl)
        · simp only [ht, Bool.false_eq_true, if_false, Sum.elim_inr, cost_pure, add_zero]
          exact le_rfl
      · simp only [hΨ, if_neg hs]; exact le_top
    have := iterCost_le_of_super D (fun s => (body s).cost 0) Ψ hsuper a
    simpa [hΨ, ha] using this

end DetOn

end RM

end RegularSampling
