/-
  First-passage decomposition of iterations (strong Markov property at the first visit to a set of *anchor*
  states), for laws and for costs:
  * `chain`: from any state, the law of the iteration is the first-passage law (to an anchor, or to termination),
    followed by the iteration from that anchor;
  * `embedded`: the iteration equals the iteration of the first-passage kernel (the embedded chain on anchors);
  * `chain_cost`, `embedded_cost`: the same for expected costs.
  These are what compile structured loops into a flat state machine (`Machine/RM/Code.lean`).
-/
import RegularSampling.Prob.Calculus

namespace RegularSampling

open scoped ENNReal

namespace Rand

section Chain

variable {σ α : Type} (D : σ → σ ⊕ α → ℝ≥0∞) (A : σ → Prop)

/-- The point mass at `b`, with the classical decidability instance used by `stepOp`. -/
noncomputable def dl {β : Type} (b : β) (a : β) : ℝ≥0∞ := @ite _ (a = b) (Classical.propDecidable _) 1 0

theorem stepOp_eq {τ : Type} (E : τ → τ ⊕ α → ℝ≥0∞) (V : τ → α → ℝ≥0∞) (s : τ) (b : α) :
    stepOp E V s b = ∑' x, E s x * Sum.elim (fun s' => V s' b) (dl b) x := rfl

theorem iterDistAux_succ' {τ : Type} (E : τ → τ ⊕ α → ℝ≥0∞) (N : ℕ) (s : τ) (b : α) :
    iterDistAux E (N + 1) s b = ∑' x, E s x * Sum.elim (fun s' => iterDistAux E N s' b) (dl b) x := rfl

theorem tsum_dl {β : Type} (a : β) (h : β → ℝ≥0∞) : ∑' z, dl z a * h z = h a := by
  classical
  rw [tsum_eq_single a]
  · simp [dl]
  · intro z hz; simp [dl, Ne.symm hz]

open Classical in
/-- The kernel stopped at anchors: reaching an anchor is a result. -/
noncomputable def stopK (s : σ) : σ ⊕ (σ ⊕ α) → ℝ≥0∞
  | .inl s' => if A s' then 0 else D s (.inl s')
  | .inr (.inl s') => if A s' then D s (.inl s') else 0
  | .inr (.inr b) => D s (.inr b)

/-- The first-passage law: the first anchor reached (after at least one step), or the result. -/
noncomputable def passage (s : σ) (z : σ ⊕ α) : ℝ≥0∞ := iterLim (stopK D A) s z

/-- A first-passage expectation. -/
noncomputable def passSum (h : σ ⊕ α → ℝ≥0∞) (s : σ) : ℝ≥0∞ := ∑' z, passage D A s z * h z

/-- The cost until the first passage. -/
noncomputable def costPass (K : σ → ℝ≥0∞) (s : σ) : ℝ≥0∞ := iterCostLim (stopK D A) K s

open Classical in
/-- The continuation after one step of `D`, before the first passage. -/
noncomputable def afterStep (F : σ ⊕ (σ ⊕ α) → ℝ≥0∞) : σ ⊕ α → ℝ≥0∞
  | .inl s' => if A s' then F (.inr (.inl s')) else F (.inl s')
  | .inr b => F (.inr (.inr b))

theorem tsum_stopK (s : σ) (F : σ ⊕ (σ ⊕ α) → ℝ≥0∞) :
    ∑' x, stopK D A s x * F x = ∑' w, D s w * afterStep A F w := by
  classical
  rw [tsum_sum_type, tsum_sum_type, tsum_sum_type, ← add_assoc, ← ENNReal.tsum_add]
  congr 1
  · refine tsum_congr fun s' => ?_
    simp only [stopK, afterStep]
    split_ifs <;> simp

theorem passage_unfold (s : σ) (z : σ ⊕ α) :
    passage D A s z = ∑' w, D s w * afterStep A (Sum.elim (fun s' => passage D A s' z) (dl z)) w := by
  rw [passage, iterLim_fix, stepOp_eq, tsum_stopK]
  rfl

theorem passSum_unfold (h : σ ⊕ α → ℝ≥0∞) (s : σ) :
    passSum D A h s = ∑' w, D s w * afterStep A (Sum.elim (fun s' => passSum D A h s') (fun a => h a)) w := by
  classical
  unfold passSum
  have e : ∀ z, passage D A s z * h z =
      ∑' w, D s w * (afterStep A (Sum.elim (fun s' => passage D A s' z) (dl z)) w * h z) := by
    intro z
    rw [passage_unfold, ← ENNReal.tsum_mul_right]
    simp only [mul_assoc]
  rw [tsum_congr e, ENNReal.tsum_comm]
  refine tsum_congr fun w => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  rcases w with s' | b
  · by_cases hA : A s'
    · simp only [afterStep, if_pos hA, Sum.elim_inr]
      exact tsum_dl _ h
    · simp only [afterStep, if_neg hA, Sum.elim_inl]
  · simp only [afterStep, Sum.elim_inr]
    exact tsum_dl _ h

/-- The continuation of `iterLim D` for the result `b`. -/
noncomputable def gV (b : α) : σ ⊕ α → ℝ≥0∞ := Sum.elim (fun s' => iterLim D s' b) (dl b)

theorem chain_le (b : α) (s : σ) : passSum D A (gV D b) s ≤ iterLim D s b := by
  classical
  have key : ∀ M s, ∑' z, iterDistAux (stopK D A) M s z * gV D b z ≤ iterLim D s b := by
    intro M
    induction M with
    | zero => intro s; simp [iterDistAux]
    | succ M ih =>
      intro s
      have e : ∀ z, iterDistAux (stopK D A) (M + 1) s z * gV D b z = ∑' x, stopK D A s x *
          (Sum.elim (fun s' => iterDistAux (stopK D A) M s' z) (dl z) x * gV D b z) := by
        intro z
        rw [iterDistAux_succ', ← ENNReal.tsum_mul_right]
        simp only [mul_assoc]
      rw [tsum_congr e, ENNReal.tsum_comm]
      simp_rw [ENNReal.tsum_mul_left]
      calc ∑' x, stopK D A s x * ∑' z, Sum.elim (fun s' => iterDistAux (stopK D A) M s' z) (dl z) x * gV D b z
          ≤ ∑' x, stopK D A s x * Sum.elim (fun s'' => iterLim D s'' b) (gV D b) x := by
            refine ENNReal.tsum_le_tsum fun x => ?_
            gcongr
            rcases x with s'' | a
            · exact ih s''
            · simp only [Sum.elim_inr]; rw [tsum_dl]
        _ = iterLim D s b := by
            rw [tsum_stopK, iterLim_fix, stepOp_eq]
            refine tsum_congr fun w => ?_
            congr 1
            rcases w with s' | b'
            · simp only [afterStep]; split_ifs <;> rfl
            · rfl
  unfold passSum passage iterLim
  have e : ∀ z, (⨆ N, iterDistAux (stopK D A) N s z) * gV D b z =
      ⨆ N, iterDistAux (stopK D A) N s z * gV D b z := fun z => ENNReal.iSup_mul _ _
  simp_rw [e]
  rw [tsum_iSup_of_monotone]
  · exact iSup_le fun M => key M s
  · intro z N M hNM
    exact mul_le_mul_left (iterDistAux_monotone _ s z hNM) _

/-- **First-passage decomposition** of the law. -/
theorem chain (b : α) (s : σ) : iterLim D s b = passSum D A (gV D b) s := by
  classical
  refine le_antisymm ?_ (chain_le D A b s)
  refine iterLim_le_of_super D (fun s b => passSum D A (gV D b) s) (fun s b => ?_) s b
  rw [stepOp_eq, passSum_unfold]
  refine ENNReal.tsum_le_tsum fun w => ?_
  gcongr
  rcases w with s' | b'
  · simp only [afterStep, Sum.elim_inl]
    split_ifs with hA
    · exact chain_le D A b s'
    · exact le_rfl
  · simp [afterStep, gV]

/-- **Embedded chain**: the iteration equals the iteration of its first-passage kernel. -/
theorem embedded (b : α) (s : σ) : iterLim D s b = iterLim (passage D A) s b := by
  classical
  apply le_antisymm
  · refine iterLim_le_of_super D (iterLim (passage D A)) (fun s b => ?_) s b
    have h := iterLim_fix (passage D A) s b
    rw [stepOp_eq] at h
    change iterLim (passage D A) s b = passSum D A (Sum.elim (fun s' => iterLim (passage D A) s' b) (dl b)) s at h
    rw [h, passSum_unfold, stepOp_eq]
    refine le_of_eq (tsum_congr fun w => ?_)
    congr 1
    rcases w with s' | b'
    · simp only [afterStep, Sum.elim_inl]
      split_ifs
      · rfl
      · have h' := iterLim_fix (passage D A) s' b
        rw [stepOp_eq] at h'
        exact h'
    · rfl
  · refine iterLim_le_of_super (passage D A) (iterLim D) (fun s b => ?_) s b
    rw [stepOp_eq, chain D A b s]
    exact le_rfl

/-! ### Costs -/

/-- The continuation of `iterCostLim D K`. -/
noncomputable def gC (K : σ → ℝ≥0∞) : σ ⊕ α → ℝ≥0∞ := Sum.elim (iterCostLim D K) (fun _ => 0)

theorem costPass_unfold (K : σ → ℝ≥0∞) (s : σ) :
    costPass D A K s = K s + ∑' w, D s w * afterStep A (Sum.elim (costPass D A K) (fun _ => 0)) w := by
  rw [costPass, iterCostLim_fix, costOp, tsum_stopK]
  rfl

theorem cost_unfold (K : σ → ℝ≥0∞) (h : σ ⊕ α → ℝ≥0∞) (s : σ) :
    costPass D A K s + passSum D A h s =
      K s + ∑' w, D s w * afterStep A (Sum.elim (fun s' => costPass D A K s' + passSum D A h s') h) w := by
  classical
  rw [costPass_unfold, passSum_unfold, add_assoc, ← ENNReal.tsum_add]
  congr 1
  refine tsum_congr fun w => ?_
  rw [← mul_add]
  congr 1
  rcases w with s' | b
  · simp only [afterStep]
    split_ifs <;> simp
  · simp [afterStep]

theorem chain_cost_le (K : σ → ℝ≥0∞) (s : σ) :
    costPass D A K s + passSum D A (gC D K) s ≤ iterCostLim D K s := by
  classical
  have key : ∀ M s, iterCostAux (stopK D A) K M s + ∑' z, iterDistAux (stopK D A) M s z * gC D K z ≤
      iterCostLim D K s := by
    intro M
    induction M with
    | zero => intro s; simp [iterDistAux, iterCostAux]
    | succ M ih =>
      intro s
      have e : ∀ z, iterDistAux (stopK D A) (M + 1) s z * gC D K z = ∑' x, stopK D A s x *
          (Sum.elim (fun s' => iterDistAux (stopK D A) M s' z) (dl z) x * gC D K z) := by
        intro z
        rw [iterDistAux_succ', ← ENNReal.tsum_mul_right]
        simp only [mul_assoc]
      rw [tsum_congr e, ENNReal.tsum_comm]
      simp_rw [ENNReal.tsum_mul_left]
      rw [iterCostAux_succ, costOp, add_assoc, ← ENNReal.tsum_add]
      simp_rw [← mul_add]
      calc K s + ∑' x, stopK D A s x * (Sum.elim (iterCostAux (stopK D A) K M) (fun _ => 0) x +
              ∑' z, Sum.elim (fun s' => iterDistAux (stopK D A) M s' z) (dl z) x * gC D K z)
          ≤ K s + ∑' x, stopK D A s x * Sum.elim (fun s'' => iterCostLim D K s'') (gC D K) x := by
            gcongr with x
            rcases x with s'' | a
            · exact ih s''
            · simp only [Sum.elim_inr, zero_add]; rw [tsum_dl]
        _ = iterCostLim D K s := by
            rw [tsum_stopK, iterCostLim_fix D K s, costOp]
            congr 1
            refine tsum_congr fun w => ?_
            congr 1
            rcases w with s' | b'
            · simp only [afterStep]; split_ifs <;> rfl
            · rfl
  unfold passSum passage iterLim costPass iterCostLim
  have e : ∀ z, (⨆ N, iterDistAux (stopK D A) N s z) * gC D K z =
      ⨆ N, iterDistAux (stopK D A) N s z * gC D K z := fun z => ENNReal.iSup_mul _ _
  simp_rw [e]
  rw [tsum_iSup_of_monotone, ENNReal.iSup_add_iSup_of_monotone]
  · exact iSup_le fun M => key M s
  · exact iterCostAux_monotone _ K s
  · intro N M hNM
    exact ENNReal.tsum_le_tsum fun z => mul_le_mul_left (iterDistAux_monotone _ s z hNM) _
  · intro z N M hNM
    exact mul_le_mul_left (iterDistAux_monotone _ s z hNM) _

/-- **First-passage decomposition** of the cost. -/
theorem chain_cost (K : σ → ℝ≥0∞) (s : σ) :
    iterCostLim D K s = costPass D A K s + passSum D A (gC D K) s := by
  classical
  refine le_antisymm ?_ (chain_cost_le D A K s)
  refine iterCost_le_of_super D K (fun s => costPass D A K s + passSum D A (gC D K) s) (fun s => ?_) s
  rw [costOp, cost_unfold]
  gcongr with w
  rcases w with s' | b'
  · simp only [afterStep, Sum.elim_inl]
    split_ifs with hA
    · exact chain_cost_le D A K s'
    · exact le_rfl
  · simp [afterStep, gC]

/-- **Embedded chain** for costs: the cost of an iteration is the cost of its first-passage chain, each passage
costing what it costs in the original iteration. -/
theorem embedded_cost (K : σ → ℝ≥0∞) (s : σ) :
    iterCostLim D K s = iterCostLim (passage D A) (costPass D A K) s := by
  classical
  apply le_antisymm
  · refine iterCost_le_of_super D K (iterCostLim (passage D A) (costPass D A K)) (fun s => ?_) s
    have h := iterCostLim_fix (passage D A) (costPass D A K) s
    rw [costOp] at h
    change iterCostLim (passage D A) (costPass D A K) s = costPass D A K s +
      passSum D A (Sum.elim (iterCostLim (passage D A) (costPass D A K)) (fun _ => 0)) s at h
    rw [h, cost_unfold, costOp]
    refine le_of_eq (congrArg _ (tsum_congr fun w => ?_))
    congr 1
    rcases w with s' | b'
    · simp only [afterStep, Sum.elim_inl]
      split_ifs
      · rfl
      · have h' := iterCostLim_fix (passage D A) (costPass D A K) s'
        rw [costOp] at h'
        exact h'
    · rfl
  · refine iterCost_le_of_super (passage D A) (costPass D A K) (iterCostLim D K) (fun s => ?_) s
    rw [costOp, chain_cost D A K s]
    exact le_rfl

end Chain

end Rand

end RegularSampling
