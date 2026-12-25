/-
  M5, top level: facts about SAR-FULL's attempts used by the machine's loops.

  At the nodes the machine visits (visitable, with `U > 0`), one attempt step costs at least `1` (so the loops'
  per-round overhead is charged to the round), and the nodes it moves to are again visitable with `U > 0`.
-/
import RegularSampling.Full.Leaves
import RegularSampling.Machine.RM.RSUnif

namespace RegularSampling

open scoped ENNReal
open RegularSampling.Rand

namespace SwitchSystem

variable {X ζ τ : Type} (S : SwitchSystem X ζ τ)

/-- With no states, every visit probability vanishes. -/
theorem sigma_eq_zero_of_states (h : S.states = ∅) : ∀ t : τ, S.sigma t = 0 := by
  suffices H : ∀ k, ∀ t : τ, S.rankBound - S.rank t = k → S.sigma t = 0 from fun t => H _ t rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro t hk
    rw [sigma, h, Finset.card_empty]
    simp only [Nat.cast_zero, div_zero, ite_self, zero_add]
    refine Finset.sum_eq_zero fun t' _ => ?_
    have ht' := t'.2
    simp only [Finset.mem_filter] at ht'
    have hle : S.rank t'.1 ≤ S.rankBound := Finset.le_sup ht'.1
    rw [ih (S.rankBound - S.rank t'.1) (by omega) t'.1 rfl]
    simp

/-- A run over a nonempty state set costs at least `1` (its uniform initial draw). -/
theorem run_cost_ge (hs : S.states.Nonempty) (e : ℕ) : 1 ≤ S.run.cost e := by
  classical
  rw [run, if_neg (Finset.nonempty_iff_ne_empty.1 hs), cost_bind]
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (RM.Comp.uniform_cost_ge S.states e)
  exact_mod_cast Nat.one_le_pow _ _ (by omega)

end SwitchSystem

namespace FullParams

variable (Θ : FullParams) {n : ℕ} (d : ℕ)

theorem one_le_work_cost (e c : ℕ) (hc : 1 ≤ c) {β : Type} (k : Unit → Rand β) :
    1 ≤ (Rand.bind (Rand.work c c) k).cost e := by
  rw [cost_bind_work]
  refine le_trans ?_ le_self_add
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by positivity))

/-- **An attempt step at a visitable node with `U > 0` costs at least `1`.** -/
theorem attemptBody_cost_ge {v : RegNode n}
    (hv : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v) (hU : 0 < Θ.U n d v) (e : ℕ) :
    1 ≤ (attemptBody (Θ.programs n d) v).cost e := by
  classical
  have hcons := Θ.visitable_consistent d hv
  have hU' : 0 < Θ.Ureal d v := by
    have := hU; unfold U at this; exact ENNReal.ofReal_pos.1 this
  unfold attemptBody
  by_cases hT : (Θ.programs n d).isTerminal v = true
  · rw [if_pos hT, cost_bind]
    have hf : (Θ.nodeType d v).isFormula = false := by simpa [programs] using hT
    refine le_trans ?_ le_self_add
    show 1 ≤ (Θ.termProg d v).cost e
    unfold termProg
    split
    · exact one_le_work_cost e _ (Nat.one_le_iff_ne_zero.2 (by unfold baseWork; positivity)) _
    · exact one_le_work_cost e _ (Nat.one_le_iff_ne_zero.2 (by unfold baseWork; positivity)) _
    · rename_i ht
      rw [cost_loop]
      refine le_trans ?_ (le_mul_of_one_le_right' (ENNReal.one_le_inv.2 tsub_le_self))
      rw [cost_map, DegSeq.fbGraph, cost_map]
      have hN : 0 < (v.completions d).card := by
        have := hU'; simp only [Ureal, ht] at this; exact_mod_cast this
      rw [ExactDesign.card_completions_graphs hcons] at hN
      exact SwitchSystem.run_cost_ge _ (Finset.card_pos.1 ((resDS d v).pairings_pos (Finset.card_pos.1 hN))) e
    · rename_i ht
      rw [cost_map, DegSeq.fbpGraph, cost_map]
      have hc : (resDS d v).cFBp ≠ 0 := by
        intro h0; simp only [Ureal, ht, h0, if_true] at hU'; exact lt_irrefl _ hU'
      refine SwitchSystem.run_cost_ge _ (Finset.nonempty_iff_ne_empty.2 fun h => hc ?_) e
      rw [DegSeq.cFBp, SwitchSystem.sigma_eq_zero_of_states _ h, zero_mul]
    · rename_i ht; rw [ht] at hf; simp [NodeType.isFormula] at hf
    · rename_i ht; rw [ht] at hf; simp [NodeType.isFormula] at hf
  · rw [if_neg hT, cost_bind]
    have hf : (Θ.nodeType d v).isFormula = true := by simpa [programs] using hT
    refine le_trans ?_ le_self_add
    show 1 ≤ (Θ.stepProg d v).cost e
    have hm : ¬ v.m ≤ Θ.m0 n := fun h => by simp [nodeType, h, NodeType.isFormula] at hf
    have hne : v.residual.Nonempty := Finset.card_pos.1 (by unfold RegNode.m at hm; omega)
    simp only [stepProg, dif_pos hne]
    exact one_le_work_cost e _ (Nat.one_le_iff_ne_zero.2 (by unfold formulaWork; positivity)) _

/-- **The nodes an attempt step moves to** (with positive probability) are visitable with `U > 0`. -/
theorem attemptBody_pres (hS : SARHyp (Θ.tree n d) (Θ.programs n d) (Θ.U n d) (RegNode.root n)) {v c : RegNode n}
    (hv : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v) (hU : 0 < Θ.U n d v)
    (h : (attemptBody (Θ.programs n d) v).dist (.inl c) ≠ 0) :
    Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) c ∧ 0 < Θ.U n d c := by
  classical
  have h' : attemptD (Θ.programs n d) v (.inl c) ≠ 0 := h
  rw [attemptD_inl] at h'
  cases hT : (Θ.programs n d).isTerminal v
  · rw [hT] at h'
    simp only [Bool.false_eq_true, if_false] at h'
    rw [hS.step_law v hv hU hT c] at h'
    split_ifs at h' with hc
    · refine ⟨Visitable.child hv hT hc, ?_⟩
      rcases eq_or_ne (Θ.U n d c) 0 with h0 | h0
      · rw [h0, ENNReal.zero_div] at h'; exact absurd rfl h'
      · exact pos_iff_ne_zero.2 h0
    · exact absurd rfl h'
  · rw [hT] at h'; simp at h'

end FullParams

end RegularSampling
