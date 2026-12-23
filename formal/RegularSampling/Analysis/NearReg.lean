/-
  Near-regular degree sequences on `K_m` (full_proof.md IV.2 (i)): if every `y_j` is within `a` of `λ(m − 1)`, then
  `β*(y)` is within `ρ = a Ξ(e⁻⁸) / ((m − 1) e⁻⁴ λ(1 − λ))` of the regular point `logit(λ)/2` (MV from the regular
  sequence, then uniqueness), so the edge probabilities `λ(β*_j + β*_k)` are `λ e^{±2ρ}`.
-/
import RegularSampling.Analysis.Tame

namespace RegularSampling.IM

open Finset

variable {m : ℕ}

/-! ### The β-model on `K_m` -/

theorem delta_complete (y : Fin m → ℕ) (β : Fin m → ℝ) (j : Fin m) :
    delta (completeHost m) y β j = degMap β j - y j := by
  unfold delta degMap lam
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [completeHost, mem_filter, mem_univ, true_and, mem_erase, decide_eq_true_eq, and_true]
  exact ne_comm

theorem degMap_const (c : ℝ) (j : Fin m) : degMap (fun _ => c) j = ((m : ℝ) - 1) * logistic (2 * c) := by
  unfold degMap
  rw [sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul, two_mul]
  have h : 1 ≤ m := by have := j.2; omega
  rw [Nat.cast_sub h, Nat.cast_one]

/-- The radius of MV around the regular point. -/
noncomputable def nrRadius (m : ℕ) (l a : ℝ) : ℝ :=
  a * xi (Real.exp (-8)) / (((m : ℝ) - 1) * (Real.exp (-4) * (l * (1 - l))))

/-- **Near-regular sequences.** If `|y_j − λ(m − 1)| ≤ a` for all `j` and the MV radius `ρ` is `< 1`, then the degree
equations have the solution `β* = logit(λ)/2 + η` with `|η_j| ≤ ρ`. -/
theorem nearReg_beta (hm : 6 ≤ m) (y : Fin m → ℕ) (l a : ℝ) (hl0 : 0 < l) (hl : l < 1)
    (hy : ∀ j, |(y j : ℝ) - l * ((m : ℝ) - 1)| ≤ a) (hρ : nrRadius m l a < 1) :
    (∀ j, |betaStar y j - Real.log (l / (1 - l)) / 2| ≤ nrRadius m l a) ∧
      ∀ j, delta (completeHost m) y (betaStar y) j = 0 := by
  set c₀ := Real.log (l / (1 - l)) / 2 with hc₀
  have hlc : logistic (c₀ + c₀) = l := by rw [hc₀, ← two_mul, mul_div_cancel₀ _ two_ne_zero, logistic_logit hl0 hl]
  have hw0 : 0 < l * (1 - l) := mul_pos hl0 (by linarith)
  have hwlo : 0 < Real.exp (-4) * (l * (1 - l)) := by positivity
  have hratio : Real.exp (-4) * (l * (1 - l)) / (Real.exp 4 * (l * (1 - l))) = Real.exp (-8) := by
    rw [mul_div_mul_right _ _ hw0.ne', ← Real.exp_sub]; norm_num
  obtain ⟨η, hη1, hη2, -⟩ := mv hm (fun _ => c₀) (fun j => (y j : ℝ) - l * ((m : ℝ) - 1)) a 1
    (Real.exp (-4) * (l * (1 - l))) (Real.exp 4 * (l * (1 - l))) one_pos hwlo
    (fun j k _ x hx => by
      have := logisticDeriv_near (c₀ + c₀) x (by simpa using hx)
      rw [hlc] at this; exact this)
    hy (by rw [hratio]; exact hρ)
  rw [hratio] at hη2
  have hdeg : ∀ j, degMap ((fun _ => c₀) + η) j = y j := by
    intro j
    rw [hη1 j, degMap_const, two_mul, hlc]; ring
  have hm3 : 3 ≤ m := by omega
  have hβ := sol_unique hm3 y _ hdeg
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rw [hβ]; simpa [nrRadius] using hη2 j
  · rw [delta_complete, hβ, hdeg]; ring

end RegularSampling.IM
