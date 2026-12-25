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
