/-
  [IM] layer L4: the tree bound behind `maxcumcor`. If the vertices `0, …, r` are ordered so that every vertex
  `k ≠ 0` has a parent `par k < k`, then summing out the vertices from the last one gives
  `Σ_f w₀(f 0) Π_{k ≠ 0} W_k(f k, f(par k)) ≤ B₀ Π_{k ≠ 0} B_k` whenever `Σ_x w₀(x) ≤ B₀` and
  `Σ_x W_k(x, y) ≤ B_k` for every `y`.
-/
import Mathlib

namespace RegularSampling.IM

namespace CumAux

open Finset

theorem tree_sum {X : Type*} [Fintype X] [Nonempty X] (r : ℕ) (par : Fin (r + 1) → Fin (r + 1))
    (hpar : ∀ k : Fin (r + 1), k ≠ 0 → par k < k) (w₀ : X → ℝ) (W : Fin (r + 1) → X → X → ℝ)
    (hw₀ : ∀ x, 0 ≤ w₀ x) (hW : ∀ k x y, 0 ≤ W k x y) (B₀ : ℝ) (B : Fin (r + 1) → ℝ)
    (hB₀ : ∑ x, w₀ x ≤ B₀) (hB : ∀ k, k ≠ 0 → ∀ y, ∑ x, W k x y ≤ B k) :
    ∑ f : Fin (r + 1) → X, w₀ (f 0) * ∏ k, (if k = 0 then 1 else W k (f k) (f (par k))) ≤
      B₀ * ∏ k, (if k = 0 then 1 else B k) := by
  induction r with
  | zero =>
    have h1 : ∀ f : Fin 1 → X, ∏ k, (if k = 0 then (1 : ℝ) else W k (f k) (f (par k))) = 1 := fun f => by
      rw [Fin.prod_univ_one, if_pos rfl]
    have h2 : ∏ k : Fin 1, (if k = 0 then (1 : ℝ) else B k) = 1 := by rw [Fin.prod_univ_one, if_pos rfl]
    simp only [h1, h2, mul_one]
    rw [← (Equiv.funUnique (Fin 1) X).symm.sum_comp]
    exact hB₀
  | succ r ih =>
    have hlast : Fin.last (r + 1) ≠ 0 := Fin.last_pos.ne'
    have hpl := hpar _ hlast
    set p₀ : Fin (r + 1) := (par (Fin.last (r + 1))).castPred (ne_of_lt hpl) with hp₀
    have hp₀' : par (Fin.last (r + 1)) = p₀.castSucc := by rw [hp₀, Fin.castSucc_castPred]
    -- the parents of the first `r + 1` vertices
    let par' : Fin (r + 1) → Fin (r + 1) := fun j =>
      if h : par j.castSucc = Fin.last (r + 1) then 0 else (par j.castSucc).castPred h
    have hpar' : ∀ j : Fin (r + 1), j ≠ 0 → par j.castSucc = (par' j).castSucc := fun j hj => by
      have hj' : j.castSucc ≠ 0 := by
        intro h; apply hj; rw [← Fin.castSucc_zero] at h; exact Fin.castSucc_injective _ h
      have hlt := hpar _ hj'
      have hne : par j.castSucc ≠ Fin.last (r + 1) := ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last _))
      simp only [par', dif_neg hne, Fin.castSucc_castPred]
    have hpar'lt : ∀ j : Fin (r + 1), j ≠ 0 → par' j < j := fun j hj => by
      have hj' : j.castSucc ≠ 0 := by
        intro h; apply hj; rw [← Fin.castSucc_zero] at h; exact Fin.castSucc_injective _ h
      have hlt := hpar _ hj'
      rw [hpar' j hj] at hlt
      exact Fin.castSucc_lt_castSucc_iff.1 hlt
    have IH := ih par' hpar'lt (fun j => W j.castSucc) (fun j x y => hW _ x y) (fun j => B j.castSucc)
      (fun j hj y => hB _ (by
        intro h; apply hj; rw [← Fin.castSucc_zero] at h; exact Fin.castSucc_injective _ h) y)
    -- split off the last vertex
    have hsplit : ∀ (p : Fin (r + 1) → X) (x : X),
        w₀ ((Fin.snoc p x : Fin (r + 2) → X) 0) *
          ∏ k : Fin (r + 2), (if k = 0 then 1 else W k ((Fin.snoc p x : Fin (r + 2) → X) k)
            ((Fin.snoc p x : Fin (r + 2) → X) (par k))) =
        (w₀ (p 0) * ∏ j : Fin (r + 1), (if j = 0 then 1 else W j.castSucc (p j) (p (par' j)))) *
          W (Fin.last (r + 1)) x (p p₀) := fun p x => by
      rw [Fin.prod_univ_castSucc, if_neg hlast, ← mul_assoc]
      have h0 : (Fin.snoc p x : Fin (r + 2) → X) 0 = p 0 := by
        rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      rw [h0, Fin.snoc_last, hp₀', Fin.snoc_castSucc]
      congr 2
      refine prod_congr rfl fun j _ => ?_
      by_cases hj : j = 0
      · subst hj; simp
      · have hj' : j.castSucc ≠ 0 := by
          intro h; apply hj; rw [← Fin.castSucc_zero] at h; exact Fin.castSucc_injective _ h
        rw [if_neg hj', if_neg hj, Fin.snoc_castSucc, hpar' j hj, Fin.snoc_castSucc]
    have hBl := hB _ hlast
    calc ∑ f : Fin (r + 2) → X, w₀ (f 0) * ∏ k, (if k = 0 then 1 else W k (f k) (f (par k)))
        = ∑ p : Fin (r + 1) → X, ∑ x : X, w₀ ((Fin.snoc p x : Fin (r + 2) → X) 0) *
            ∏ k : Fin (r + 2), (if k = 0 then 1 else W k ((Fin.snoc p x : Fin (r + 2) → X) k)
              ((Fin.snoc p x : Fin (r + 2) → X) (par k))) := by
          rw [← (Fin.snocEquiv (fun _ => X)).sum_comp, Fintype.sum_prod_type, sum_comm]
          rfl
      _ = ∑ p : Fin (r + 1) → X, (w₀ (p 0) * ∏ j : Fin (r + 1), (if j = 0 then 1 else W j.castSucc (p j) (p (par' j)))) *
            ∑ x : X, W (Fin.last (r + 1)) x (p p₀) := by
          refine sum_congr rfl fun p _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun x _ => hsplit p x
      _ ≤ ∑ p : Fin (r + 1) → X, (w₀ (p 0) * ∏ j : Fin (r + 1), (if j = 0 then 1 else W j.castSucc (p j) (p (par' j)))) *
            B (Fin.last (r + 1)) := by
          refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hBl _) ?_
          refine mul_nonneg (hw₀ _) (prod_nonneg fun j _ => ?_)
          split_ifs
          · exact zero_le_one
          · exact hW _ _ _
      _ = (∑ p : Fin (r + 1) → X, w₀ (p 0) * ∏ j : Fin (r + 1), (if j = 0 then 1 else W j.castSucc (p j) (p (par' j)))) *
            B (Fin.last (r + 1)) := by rw [sum_mul]
      _ ≤ (B₀ * ∏ j : Fin (r + 1), (if j = 0 then 1 else B j.castSucc)) * B (Fin.last (r + 1)) := by
          refine mul_le_mul_of_nonneg_right IH ?_
          exact le_trans (sum_nonneg fun x _ => hW _ _ _) (hB _ hlast (Classical.arbitrary X) |>.trans' le_rfl)
      _ = B₀ * ∏ k : Fin (r + 2), (if k = 0 then 1 else B k) := by
          conv_rhs => rw [Fin.prod_univ_castSucc]
          rw [if_neg hlast, mul_assoc]
          congr 2
          refine prod_congr rfl fun j _ => ?_
          by_cases hj : j = 0
          · subst hj; simp
          · have hj' : j.castSucc ≠ 0 := by
              intro h; apply hj; rw [← Fin.castSucc_zero] at h; exact Fin.castSucc_injective _ h
            rw [if_neg hj', if_neg hj]

end CumAux

end RegularSampling.IM
