/-
  Certified numerics on the machine: the conditional-Bernoulli loop.

  * `look`: an iteration whose steps into final states (states whose step is a point mass on a result) exit at once.
    For ranked iterations it has the same law and cost as the original (`iter_look`). The machine loop implements the
    lookahead form, as a loop needs every executed step to declare work.
-/
import RegularSampling.Machine.RM.HLApx

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-! ### Loops with an invariant on the results -/

/-- `RS.impl_loop_inv` with an invariant `Oinv` on the results, so the exit overhead need only be bounded there. -/
theorem RS.impl_loop_inv' {a e : ℕ} {S β : Type} (k b₀ : ℕ) (c : LE a) (p : RS a) (body : S → Rand (S ⊕ β))
    (Inv : S → Prop) (hpres : ∀ s s', Inv s → (body s).dist (.inl s') ≠ 0 → Inv s') (Oinv : β → Prop)
    (hpresO : ∀ s b, Inv s → (body s).dist (.inr b) ≠ 0 → Oinv b)
    (E : S → Fin a → ℕ) (Eout : β → Fin a → ℕ) (dE : (Fin a → ℕ) → S) (hdE : ∀ s, Inv s → dE (E s) = s)
    (dOut : (Fin a → ℕ) → β) (hdOut : ∀ b, dOut (Eout b) = b)
    (hcE : ∀ s, c.eval (E s) ≠ 0) (hcOut : ∀ b, c.eval (Eout b) = 0) (K K₀ K₁ : ℝ≥0∞)
    (hstep : ∀ s, Inv s → Impl (Rand.bind (p.den k b₀ (E s)) fun σ' =>
      Rand.bind (Rand.work (condC k b₀ c σ') 0) fun _ => Rand.pure σ') (body s) (Sum.elim E Eout) K e)
    (hov : ∀ s, Inv s → (2 * opc k (bitsE b₀ c (E s)) : ℝ≥0∞) ≤ K₀ * ((body s).cost e + 1))
    (hovOut : ∀ b, Oinv b → (2 * opc k (bitsE b₀ c (Eout b)) : ℝ≥0∞) ≤ K₁)
    (hcost : ∀ s, Inv s → 1 ≤ (body s).cost e) (s₀ : S) (hs₀ : Inv s₀) :
    Impl (Rand.iter (E s₀) (loopBodyD k b₀ c (p.den k b₀))) (Rand.iter s₀ body) Eout
      (2 * (K + K₀ + K₁)) e := by
  classical
  let F : S ⊕ β → Fin a → ℕ := Sum.elim E Eout
  let fi : (Fin a → ℕ) → S ⊕ β := fun σ => if c.eval σ ≠ 0 then .inl (dE σ) else .inr (dOut σ)
  let RP : S ⊕ β → Prop := Sum.elim Inv Oinv
  have hfi : ∀ x, RP x → fi (F x) = x := by
    intro x hx
    rcases x with s | b
    · simp [fi, F, hcE s, hdE s hx]
    · simp [fi, F, hcOut b, hdOut]
  have hin : ∀ s, Inv s → Impl (loopBodyD k b₀ c (p.den k b₀) (E s)) (delayBody body (.inl s)) (Sum.map F Eout)
      (K + K₀ + K₁) e := by
    intro s hs
    unfold loopBodyD
    rw [if_pos (hcE s)]
    refine ⟨fun G => ?_, ?_⟩
    · rw [tsum_work, delayBody, tsum_rmap, tsum_rmap]
      rw [(hstep s hs).1 (fun z => G (.inl z))]
      refine tsum_congr fun w => ?_
      rcases w with w | w <;> rfl
    · rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul, delayBody, cost_map, cost_map]
      simp only [zero_add, one_pow, mul_one]
      calc ((2 * opc k (bitsE b₀ c (E s)) : ℕ) : ℝ≥0∞) + (Rand.bind (p.den k b₀ (E s)) fun σ' =>
            Rand.bind (Rand.work (condC k b₀ c σ') 0) fun _ => Rand.pure σ').cost 0
          ≤ K₀ * ((body s).cost e + 1) + K * ((body s).cost e + 1) := by
            gcongr
            · exact_mod_cast hov s hs
            · exact (hstep s hs).2
        _ ≤ (K + K₀ + K₁) * ((body s).cost e + 1) := by
            rw [add_mul, add_mul, add_comm (K * _)]
            exact le_self_add
  have hout : ∀ b, Oinv b → Impl (loopBodyD k b₀ c (p.den k b₀) (Eout b)) (delayBody body (.inr b))
      (Sum.map F Eout) (K + K₀ + K₁) e := by
    intro b hb
    unfold loopBodyD
    rw [if_neg (by simp [hcOut b])]
    refine ⟨fun G => by rw [tsum_work, delayBody, tsum_rpure, tsum_rpure]; rfl, ?_⟩
    rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul, delayBody, cost_pure, cost_pure]
    simp only [zero_add, one_pow, mul_one, add_zero]
    calc ((2 * opc k (bitsE b₀ c (Eout b)) : ℕ) : ℝ≥0∞) ≤ K₁ := by exact_mod_cast hovOut b hb
      _ ≤ K + K₀ + K₁ := le_add_self
  have hstep' : ∀ x : S ⊕ β, RP x → Impl (loopBodyD k b₀ c (p.den k b₀) (F x)) (delayBody body x)
      (Sum.map F Eout) (K + K₀ + K₁) e := fun x hx => match x, hx with
    | .inl s, hs => hin s hs
    | .inr b, hb => hout b hb
  have hpres' : ∀ x x', RP x → (delayBody body x).dist (.inl x') ≠ 0 → RP x' := by
    intro x x' hx hd
    rcases x with s | b
    · rcases x' with s' | b'
      · refine hpres s s' hx ?_
        have := Rand.map_dist_injective (Sum.inl : S ⊕ β → (S ⊕ β) ⊕ β) Sum.inl_injective (body s) (.inl s')
        simp only [delayBody] at hd
        rwa [this] at hd
      · refine hpresO s b' hx ?_
        have := Rand.map_dist_injective (Sum.inl : S ⊕ β → (S ⊕ β) ⊕ β) Sum.inl_injective (body s) (.inr b')
        simp only [delayBody] at hd
        rwa [this] at hd
    · exfalso; apply hd; simp only [delayBody]; exact dist_pure_ne Sum.inr_ne_inl
  have h := Impl.iter_inv (loopBodyD k b₀ c (p.den k b₀)) (delayBody body) F Eout fi dOut hdOut _ RP hfi hstep'
    hpres' (fun x hx => dist_delay_inl_le_at body e x (fun s hxs => by subst hxs; exact hcost s hx)) (.inl s₀) hs₀
  change Impl (Rand.iter (E s₀) _) _ _ _ _ at h
  refine ⟨fun G => ?_, ?_⟩
  · rw [h.1 G]
    exact tsum_congr fun b => by rw [dist_iter_delay]
  · rw [← cost_iter_delay body e s₀]; exact h.2


/-! ### Lookahead iterations -/

section Look

variable {S β : Type}

/-- Exit at once into final states. -/
def lookF (fin : S → Option β) : S ⊕ β → S ⊕ β
  | .inl s => match fin s with
    | some b => .inr b
    | none => .inl s
  | .inr b => .inr b

/-- The lookahead body. -/
def look (body : S → Rand (S ⊕ β)) (fin : S → Option β) (s : S) : Rand (S ⊕ β) := Rand.map (lookF fin) (body s)

theorem lookF_inl_eq {fin : S → Option β} {x : S ⊕ β} {s : S} (h : lookF fin x = .inl s) : x = .inl s ∧ fin s = none := by
  rcases x with s' | b
  · simp only [lookF] at h
    cases hf : fin s' with
    | none => rw [hf] at h; simp only [Sum.inl.injEq] at h; subst h; exact ⟨rfl, hf⟩
    | some b => rw [hf] at h; simp at h
  · simp [lookF] at h

variable (body : S → Rand (S ⊕ β)) (fin : S → Option β)
  (hfin : ∀ s b, fin s = some b → body s = Rand.pure (.inr b))
  (rank : S → ℕ) (hrank : ∀ s s', (body s).dist (.inl s') ≠ 0 → rank s' < rank s)

include hrank in
theorem look_rank (s s' : S) (h : (look body fin s).dist (.inl s') ≠ 0) : rank s' < rank s := by
  classical
  refine hrank s s' fun h0 => h ?_
  rw [look, dist_map_eq]
  refine ENNReal.tsum_eq_zero.2 fun x => ?_
  split_ifs with hx
  · obtain ⟨rfl, -⟩ := lookF_inl_eq hx; exact h0
  · rfl

open Classical in
include hfin in
theorem iterLim_fin (s : S) (b b' : β) (hs : fin s = some b') :
    iterLim (fun s x => (body s).dist x) s b = if b' = b then 1 else 0 := by
  rw [iterLim_fix, stepOp, hfin s b' hs, tsum_rpure]
  rfl

include hfin in
theorem iterCostLim_fin (e : ℕ) (s : S) (b' : β) (hs : fin s = some b') :
    iterCostLim (fun s x => (body s).dist x) (fun s => (body s).cost e) s = 0 := by
  rw [iterCostLim_fix, costOp, hfin s b' hs, tsum_rpure, cost_pure]
  simp

include hfin hrank in
/-- **Lookahead preserves the law and the cost of a ranked iteration.** -/
theorem iter_look (s : S) :
    (∀ y, (Rand.iter s (look body fin)).dist y = (Rand.iter s body).dist y) ∧
      ∀ e, (Rand.iter s (look body fin)).cost e = (Rand.iter s body).cost e := by
  refine ⟨fun y => ?_, fun e => ?_⟩
  · rw [dist_iter, dist_iter]
    show iterLim (fun s x => (look body fin s).dist x) s y = iterLim (fun s x => (body s).dist x) s y
    refine iterLim_eq_of_ranked _ rank (fun s s' h => look_rank body fin rank hrank s s' h) _ (fun s b => ?_) s y
    rw [iterLim_fix, stepOp, stepOp]
    show _ = ∑' x, (Rand.map (lookF fin) (body s)).dist x * _
    rw [tsum_rmap]
    refine tsum_congr fun x => ?_
    rcases x with s' | b''
    · cases hf : fin s' with
      | none => simp only [lookF, hf]
      | some b' => simp only [lookF, hf, Sum.elim_inl, Sum.elim_inr]; rw [iterLim_fin body fin hfin s' b b' hf]
    · rfl
  · rw [cost_iter, cost_iter]
    show iterCostLim (fun s x => (look body fin s).dist x) (fun s => (look body fin s).cost e) s =
      iterCostLim (fun s x => (body s).dist x) (fun s => (body s).cost e) s
    refine iterCostLim_eq_of_ranked _ _ rank (fun s s' h => look_rank body fin rank hrank s s' h) _ (fun s => ?_) s
    rw [iterCostLim_fix, costOp, costOp]
    show _ = (Rand.map (lookF fin) (body s)).cost e + ∑' x, (Rand.map (lookF fin) (body s)).dist x * _
    rw [tsum_rmap, cost_map]
    congr 1
    refine tsum_congr fun x => ?_
    rcases x with s' | b''
    · cases hf : fin s' with
      | none => simp only [lookF, hf]
      | some b' => simp only [lookF, hf, Sum.elim_inl, Sum.elim_inr]; rw [iterCostLim_fin body fin hfin e s' b' hf]
    · rfl

end Look

end

end RM

end RegularSampling
