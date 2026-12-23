/-
  Near-regular degree sequences on `K_m` (full_proof.md IV.2 (i)): if every `y_j` is within `a` of `λ(m − 1)`, then
  `β*(y)` is within `ρ = a Ξ(e⁻⁸) / ((m − 1) e⁻⁴ λ(1 − λ))` of the regular point `logit(λ)/2` (MV from the regular
  sequence, then uniqueness), so the edge probabilities `λ(β*_j + β*_k)` are `λ e^{±2ρ}`.
-/
import RegularSampling.Analysis.Tame

namespace RegularSampling.IM

open Finset

variable {m : ℕ}

/-! ### The logistic function -/

theorem logistic_pos' (x : ℝ) : 0 < logistic x := by unfold logistic; positivity

theorem one_sub_logistic (x : ℝ) : 1 - logistic x = logistic (-x) := by
  unfold logistic
  rw [Real.exp_neg]
  field_simp
  ring

theorem logistic_logit {l : ℝ} (h0 : 0 < l) (h1 : l < 1) : logistic (Real.log (l / (1 - l))) = l := by
  unfold logistic
  rw [Real.exp_log (div_pos h0 (by linarith))]
  have : (1 - l) ≠ 0 := by linarith
  field_simp
  ring

/-- `λ(x + t) ≤ e^{|t|} λ(x)`. -/
theorem logistic_add_le (x t : ℝ) : logistic (x + t) ≤ Real.exp |t| * logistic x := by
  unfold logistic
  have h1 : 0 < 1 + Real.exp (x + t) := by positivity
  have h2 : 0 < 1 + Real.exp x := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ h1 h2, Real.exp_add]
  have hx := Real.exp_pos x
  have ht' := Real.exp_pos t
  have e1 : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.2 (le_abs_self t)
  have e3 : 1 ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg t)
  have ha : Real.exp x * Real.exp t ≤ Real.exp x * Real.exp |t| := mul_le_mul_of_nonneg_left e1 hx.le
  have hb : Real.exp x * Real.exp x * Real.exp t * 1 ≤ Real.exp x * Real.exp x * Real.exp t * Real.exp |t| :=
    mul_le_mul_of_nonneg_left e3 (by positivity)
  nlinarith

/-- `λ(x + t) ≥ e^{−|t|} λ(x)`. -/
theorem le_logistic_add (x t : ℝ) : Real.exp (-|t|) * logistic x ≤ logistic (x + t) := by
  have h := logistic_add_le (x + t) (-t)
  rw [show x + t + -t = x by ring, abs_neg] at h
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact h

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

/-- `logisticDeriv` within `2` of `x₀` is within `e^{±4}` of `λ(x₀)(1 − λ(x₀))`. -/
theorem logisticDeriv_near (x₀ x : ℝ) (hx : |x - x₀| ≤ 2) :
    Real.exp (-4) * (logistic x₀ * (1 - logistic x₀)) ≤ logisticDeriv x ∧
      logisticDeriv x ≤ Real.exp 4 * (logistic x₀ * (1 - logistic x₀)) := by
  unfold logisticDeriv
  have hx' : x = x₀ + (x - x₀) := by ring
  set t := x - x₀ with ht
  have a1 := logistic_add_le x₀ t
  have a2 := le_logistic_add x₀ t
  have b1 := logistic_add_le (-x₀) (-t)
  have b2 := le_logistic_add (-x₀) (-t)
  rw [abs_neg] at b1 b2
  rw [← one_sub_logistic, show -x₀ + -t = -(x₀ + t) by ring, ← one_sub_logistic] at b1 b2
  rw [hx']
  have p0 := logistic_pos' x₀
  have q0 : 0 < 1 - logistic x₀ := by rw [one_sub_logistic]; exact logistic_pos' _
  have p1 := logistic_pos' (x₀ + t)
  have q1 : 0 < 1 - logistic (x₀ + t) := by rw [one_sub_logistic]; exact logistic_pos' _
  have e1 : Real.exp |t| ≤ Real.exp 2 := Real.exp_le_exp.2 hx
  have e2 : Real.exp (-2) ≤ Real.exp (-|t|) := Real.exp_le_exp.2 (by linarith)
  have e4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have e4' : Real.exp (-4) = Real.exp (-2) * Real.exp (-2) := by rw [← Real.exp_add]; norm_num
  constructor
  · calc Real.exp (-4) * (logistic x₀ * (1 - logistic x₀))
        = (Real.exp (-2) * logistic x₀) * (Real.exp (-2) * (1 - logistic x₀)) := by rw [e4']; ring
      _ ≤ (Real.exp (-|t|) * logistic x₀) * (Real.exp (-|t|) * (1 - logistic x₀)) := by gcongr
      _ ≤ logistic (x₀ + t) * (1 - logistic (x₀ + t)) := by
          apply mul_le_mul a2 b2 (by positivity) p1.le
  · calc logistic (x₀ + t) * (1 - logistic (x₀ + t))
        ≤ (Real.exp |t| * logistic x₀) * (Real.exp |t| * (1 - logistic x₀)) :=
          mul_le_mul a1 b1 q1.le (by positivity)
      _ ≤ (Real.exp 2 * logistic x₀) * (Real.exp 2 * (1 - logistic x₀)) := by gcongr
      _ = Real.exp 4 * (logistic x₀ * (1 - logistic x₀)) := by rw [e4]; ring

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
