/-
  M5, layer F5: law equality with cost domination between `Rand` programs. `Sim p f q K e`: the law of `p` pushed
  through `f` is the law of `q`, and the cost of `p` (size exponent 0, the abstract cost of `ACode.aden`) is at most
  `K` times the cost of `q` (size exponent `e`) plus one. It composes along binds (adding the constants) and along
  iterations whose continuing steps cost at least their continuation probability (doubling the constant).
-/
import RegularSampling.Machine.RM.Abs
import RegularSampling.Machine.RM.Sim

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

/-- Law through `f`, with cost domination. -/
def Sim {α β : Type} (p : Rand α) (f : α → β) (q : Rand β) (K : ℝ≥0∞) (e : ℕ) : Prop :=
  (∀ G : β → ℝ≥0∞, ∑' a, p.dist a * G (f a) = ∑' b, q.dist b * G b) ∧ p.cost 0 ≤ K * (q.cost e + 1)

namespace Sim

variable {α β γ δ : Type} {e : ℕ}

theorem mono {p : Rand α} {f : α → β} {q : Rand β} {K K' : ℝ≥0∞} (h : Sim p f q K e) (hK : K ≤ K') :
    Sim p f q K' e := ⟨h.1, h.2.trans (by gcongr)⟩

theorem pure (a : α) (f : α → β) : Sim (Rand.pure a) f (Rand.pure (f a)) 0 e :=
  ⟨fun G => by rw [tsum_rpure, tsum_rpure], by rw [cost_pure]; exact zero_le⟩

theorem mass_le (q : Rand β) : ∑' b, q.dist b * 1 ≤ 1 := by
  have := mass_le_one q; rw [mass] at this; simpa using this

/-- **Sequencing.** -/
theorem bind {p : Rand α} {f : α → β} {q : Rand β} {K : ℝ≥0∞} (h : Sim p f q K e) {k₁ : α → Rand γ}
    {g : γ → δ} {k₂ : β → Rand δ} {K' : ℝ≥0∞}
    (hk : ∀ a, p.dist a ≠ 0 → Sim (k₁ a) g (k₂ (f a)) K' e) :
    Sim (Rand.bind p k₁) g (Rand.bind q k₂) (K + K') e := by
  refine ⟨fun G => ?_, ?_⟩
  · rw [tsum_bind, tsum_bind]
    rw [tsum_congr_supp _ _ (fun a => ∑' y, (k₂ (f a)).dist y * G y) (fun a ha => (hk a ha).1 G)]
    exact h.1 fun b => ∑' y, (k₂ b).dist y * G y
  · rw [cost_bind, cost_bind]
    have hL : ∑' a, p.dist a * (K' * ((k₂ (f a)).cost e + 1)) =
        K' * (∑' b, q.dist b * (k₂ b).cost e + ∑' b, q.dist b * 1) := by
      rw [h.1 fun b => K' * ((k₂ b).cost e + 1), ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun b => ?_
      ring
    set c₁ := q.cost e
    set c₂ := ∑' b, q.dist b * (k₂ b).cost e
    calc p.cost 0 + ∑' a, p.dist a * (k₁ a).cost 0
        ≤ K * (c₁ + 1) + ∑' a, p.dist a * (K' * ((k₂ (f a)).cost e + 1)) :=
          add_le_add h.2 (tsum_le_supp _ _ _ fun a ha => (hk a ha).2)
      _ ≤ K * (c₁ + 1) + K' * (c₂ + 1) := by
          rw [hL]; exact add_le_add le_rfl (mul_le_mul_right (add_le_add le_rfl (mass_le q)) _)
      _ ≤ K * (c₁ + c₂ + 1) + K' * (c₁ + c₂ + 1) := by
          refine add_le_add (mul_le_mul_right ?_ _) (mul_le_mul_right ?_ _)
          · exact add_le_add le_self_add le_rfl
          · rw [add_assoc c₁]; exact le_add_self
      _ = (K + K') * (c₁ + c₂ + 1) := (add_mul _ _ _).symm

/-- Expected number of iterations is at most one plus the expected sum of continuation probabilities. -/
theorem iterCost_one_le {σ : Type} (D : σ → σ ⊕ α → ℝ≥0∞) (s : σ) :
    iterCostLim D (fun _ => 1) s ≤ 1 + iterCostLim D (fun s => ∑' s', D s (.inl s')) s := by
  refine iterCost_le_of_super D _ (fun s => 1 + iterCostLim D (fun s => ∑' s', D s (.inl s')) s) (fun s => ?_) s
  rw [costOp, iterCostLim_fix D _ s, costOp, tsum_sum_type, tsum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, tsum_zero, add_zero]
  refine le_of_eq (congrArg _ ?_)
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun s' => ?_
  ring

theorem iterCostLim_add {σ : Type} (D : σ → σ ⊕ α → ℝ≥0∞) (K₁ K₂ : σ → ℝ≥0∞) (s : σ) :
    iterCostLim D (fun s => K₁ s + K₂ s) s ≤ iterCostLim D K₁ s + iterCostLim D K₂ s := by
  refine iterCost_le_of_super D _ (fun s => iterCostLim D K₁ s + iterCostLim D K₂ s) (fun s => ?_) s
  rw [costOp, iterCostLim_fix D K₁ s, iterCostLim_fix D K₂ s, costOp, costOp]
  rw [add_add_add_comm, ← ENNReal.tsum_add]
  gcongr with x
  cases x with
  | inl s' => simp [mul_add]
  | inr _ => simp

theorem iterCostLim_mono {σ : Type} (D : σ → σ ⊕ α → ℝ≥0∞) {K₁ K₂ : σ → ℝ≥0∞} (h : ∀ s, K₁ s ≤ K₂ s) (s : σ) :
    iterCostLim D K₁ s ≤ iterCostLim D K₂ s := iSup_mono fun N => iterCostAux_mono_K D h N s

theorem iterCostLim_mul {σ : Type} (D : σ → σ ⊕ α → ℝ≥0∞) (K : σ → ℝ≥0∞) (κ : ℝ≥0∞) (s : σ) :
    iterCostLim D (fun s => κ * K s) s = κ * iterCostLim D K s := by
  unfold iterCostLim
  rw [ENNReal.mul_iSup]
  exact iSup_congr fun N => iterCostAux_mul D K κ N s

/-- Cost domination of iterations through a state map. -/
theorem iterCost_dom {σ τ : Type} (Dc : σ → σ ⊕ α → ℝ≥0∞) (Da : τ → τ ⊕ β → ℝ≥0∞) (Kc : σ → ℝ≥0∞)
    (Ka : τ → ℝ≥0∞) (h : σ → τ) (f : α → β) (Inv : σ → Prop) (K : ℝ≥0∞)
    (hK : ∀ x, Inv x → Kc x ≤ K * (Ka (h x) + 1))
    (hsim : ∀ x, Inv x → ∀ H : τ ⊕ β → ℝ≥0∞, ∑' z, Dc x z * H (Sum.map h f z) = ∑' w, Da (h x) w * H w)
    (hinv : ∀ x, Inv x → ∀ x', Dc x (.inl x') ≠ 0 → Inv x') (hcont : ∀ t, ∑' t', Da t (.inl t') ≤ Ka t) :
    ∀ s, Inv s → iterCostLim Dc Kc s ≤ 2 * K * (iterCostLim Da Ka (h s) + 1) := by
  intro s hs
  have h1 := iterCostLim_sim Dc Da h f Inv Kc (fun t => K * (Ka t + 1)) hK hsim hinv s hs
  refine h1.trans ?_
  rw [iterCostLim_mul Da (fun t => Ka t + 1) K]
  have h2 := iterCostLim_add Da Ka (fun _ => 1) (h s)
  have h3 := iterCost_one_le Da (h s)
  have h4 := iterCostLim_mono Da (K₂ := Ka) hcont (h s)
  set X := iterCostLim Da Ka (h s)
  calc K * iterCostLim Da (fun t => Ka t + 1) (h s) ≤ K * (X + (1 + X)) :=
        mul_le_mul_right (h2.trans (add_le_add le_rfl (h3.trans (add_le_add le_rfl h4)))) _
    _ ≤ K * (2 * (X + 1)) := by
        refine mul_le_mul_right ?_ _
        rw [two_mul]
        calc X + (1 + X) = (X + 1) + X := by ring
          _ ≤ (X + 1) + (X + 1) := add_le_add le_rfl le_self_add
    _ = 2 * K * (X + 1) := by ring

/-- **Iterations**, through a state map `h` on an invariant set. Every step of `q` must cost at least its
probability of continuing. -/
theorem iter {σ τ : Type} (b₁ : σ → Rand (σ ⊕ α)) (b₂ : τ → Rand (τ ⊕ β)) (h : σ → τ) (f : α → β)
    (Inv : σ → Prop) (K : ℝ≥0∞)
    (hstep : ∀ s, Inv s → Sim (b₁ s) (Sum.map h f) (b₂ (h s)) K e)
    (hinv : ∀ s, Inv s → ∀ s', (b₁ s).dist (.inl s') ≠ 0 → Inv s')
    (hcont : ∀ t, ∑' t', (b₂ t).dist (.inl t') ≤ (b₂ t).cost e) :
    ∀ s, Inv s → Sim (Rand.iter s b₁) f (Rand.iter (h s) b₂) (2 * K) e := by
  intro s hs
  have hsim : ∀ x, Inv x → ∀ H : τ ⊕ β → ℝ≥0∞,
      ∑' z, (fun s z => (b₁ s).dist z) x z * H (Sum.map h f z) = ∑' w, (fun t z => (b₂ t).dist z) (h x) w * H w :=
    fun x hx H => (hstep x hx).1 H
  refine ⟨fun G => ?_, ?_⟩
  · have key := iterLim_sim (fun s z => (b₁ s).dist z) (fun t z => (b₂ t).dist z) h f Inv hsim hinv s hs G
    have e1 : ∀ a, (Rand.iter s b₁).dist a = iterLim (fun s z => (b₁ s).dist z) s a := fun a => dist_iter s b₁ a
    have e2 : ∀ b, (Rand.iter (h s) b₂).dist b = iterLim (fun t z => (b₂ t).dist z) (h s) b :=
      fun b => dist_iter (h s) b₂ b
    calc ∑' a, (Rand.iter s b₁).dist a * G (f a)
        = ∑' a, iterLim (fun s z => (b₁ s).dist z) s a * G (f a) := tsum_congr fun a => by rw [e1 a]
      _ = ∑' b, iterLim (fun t z => (b₂ t).dist z) (h s) b * G b := key
      _ = ∑' b, (Rand.iter (h s) b₂).dist b * G b := tsum_congr fun b => by rw [e2 b]
  · have e1 : (Rand.iter s b₁).cost 0 = iterCostLim (fun s z => (b₁ s).dist z) (fun s => (b₁ s).cost 0) s := by
      unfold iterCostLim; exact cost_iter 0 s b₁
    have e2 : (Rand.iter (h s) b₂).cost e =
        iterCostLim (fun t z => (b₂ t).dist z) (fun t => (b₂ t).cost e) (h s) := by
      unfold iterCostLim; exact cost_iter e (h s) b₂
    rw [e1, e2]
    exact iterCost_dom (fun s z => (b₁ s).dist z) (fun t z => (b₂ t).dist z) (fun s => (b₁ s).cost 0)
      (fun t => (b₂ t).cost e) h f Inv K (fun x hx => (hstep x hx).2) hsim hinv hcont s hs

end Sim

end RM

end RegularSampling
