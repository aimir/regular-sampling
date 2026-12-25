/-
  Certified numerics, stage A: the covariance `S = Q_w(β*)⁻¹` from approximate logistic values.

  For a `C`-tame sequence, `|β*_j| ≤ (log(m − 1) + C)/2`, so every weight `w*_jk = λ′(β*_j + β*_k)` is at least
  `w̲ = 1/(4e^C(m − 1))` (and at most `1/4`). If the approximate logistic values `λ̃` are within `ε ≤ w̲/2` of
  `λ* = λ(β*_j + β*_k)`, the weights `λ̃(1 − λ̃)` are within `ε` and at least `w̲/2`, so QINV applies to both
  weighted signless Laplacians: they are invertible with inverse row sums at most `r` resp. `r̃`, and the inverses
  differ entrywise by at most `r̃ (m − 1) ε r` (`stageA`).
-/
import RegularSampling.Analysis.FpInputs
import RegularSampling.Analysis.MatPert
import RegularSampling.Analysis.Tame

namespace RegularSampling.Num

open Finset Matrix IM IM.MVAux IM.BetaIter

variable {m : ℕ}

/-- The weight lower bound `w̲ = 1/(4 e^C (m − 1))`. -/
noncomputable def wLo (C : ℝ) (m : ℕ) : ℝ := 1 / (4 * Real.exp C * ((m : ℝ) - 1))

theorem wLo_pos (C : ℝ) {m : ℕ} (hm : 2 ≤ m) : 0 < wLo C m := by
  unfold wLo
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have : 0 < (m : ℝ) - 1 := by linarith
  positivity

/-- **The exact weights are at least `w̲`.** -/
theorem wstar_ge (hm : 3 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) (j k : Fin m) :
    wLo C m ≤ logisticDeriv (betaStar y j + betaStar y k) := by
  have hj := betaStar_abs_le hm ht j
  have hk := betaStar_abs_le hm ht k
  have hm1 : (2 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hx : |betaStar y j + betaStar y k| ≤ Real.log ((m : ℝ) - 1) + C := by
    have := abs_add_le (betaStar y j) (betaStar y k); linarith
  refine le_trans ?_ (exp_neg_abs_le_logisticDeriv _)
  unfold wLo
  rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
  have h1 : Real.exp (-(Real.log ((m : ℝ) - 1) + C)) ≤ Real.exp (-|betaStar y j + betaStar y k|) :=
    Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-(Real.log ((m : ℝ) - 1) + C)) = 1 / (((m : ℝ) - 1) * Real.exp C) := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by linarith), Real.exp_neg]; field_simp
  rw [h2] at h1
  have h3 : 4 = 4 * (((m : ℝ) - 1) * Real.exp C) * (1 / (((m : ℝ) - 1) * Real.exp C)) := by
    field_simp
  calc (4 : ℝ) = 4 * (((m : ℝ) - 1) * Real.exp C) * (1 / (((m : ℝ) - 1) * Real.exp C)) := h3
    _ ≤ 4 * (((m : ℝ) - 1) * Real.exp C) * Real.exp (-|betaStar y j + betaStar y k|) := by gcongr
    _ = Real.exp (-|betaStar y j + betaStar y k|) * (4 * Real.exp C * ((m : ℝ) - 1)) := by ring

theorem slap_symm (w : Fin m → Fin m → ℝ) (hw : ∀ j k, w j k = w k j) : (slap w)ᵀ = slap w := by
  ext j k
  simp only [transpose_apply, slap]
  by_cases h : j = k
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h, hw]

theorem inv_col_sum (w : Fin m → Fin m → ℝ) (hw : ∀ j k, w j k = w k j) (k : Fin m) :
    ∑ b, |(slap w)⁻¹ b k| = ∑ b, |(slap w)⁻¹ k b| := by
  have : ((slap w)⁻¹)ᵀ = (slap w)⁻¹ := by rw [transpose_nonsing_inv, slap_symm w hw]
  refine sum_congr rfl fun b _ => ?_
  have h := congrFun (congrFun this k) b
  rw [transpose_apply] at h
  rw [h]

/-- **Stage A.** -/
theorem stageA (hm : 6 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) (lt : Fin m → Fin m → ℝ) (ε : ℝ)
    (hsym : ∀ j k, lt j k = lt k j) (h01 : ∀ j k, 0 ≤ lt j k ∧ lt j k ≤ 1)
    (hlt : ∀ j k, |lt j k - logistic (betaStar y j + betaStar y k)| ≤ ε) (hε : ε ≤ wLo C m / 2) :
    let ws : Fin m → Fin m → ℝ := fun j k => logisticDeriv (betaStar y j + betaStar y k)
    let wt : Fin m → Fin m → ℝ := fun j k => lt j k * (1 - lt j k)
    IsUnit (slap ws).det ∧ IsUnit (slap wt).det ∧
      (∀ j, ∑ k, |(slap ws)⁻¹ j k| ≤ xi (4 * wLo C m) / (((m : ℝ) - 1) * wLo C m)) ∧
      (∀ j, ∑ k, |(slap wt)⁻¹ j k| ≤ xi (2 * wLo C m) / (((m : ℝ) - 1) * (wLo C m / 2))) ∧
      ∀ j k, |(slap wt)⁻¹ j k - (slap ws)⁻¹ j k| ≤
        xi (2 * wLo C m) / (((m : ℝ) - 1) * (wLo C m / 2)) * (((m : ℝ) - 1) * ε) *
          (xi (4 * wLo C m) / (((m : ℝ) - 1) * wLo C m)) := by
  intro ws wt
  have hm3 : 3 ≤ m := by omega
  have hw0 := wLo_pos C (show 2 ≤ m by omega)
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hlt ⟨0, by omega⟩ ⟨0, by omega⟩)
  have hws : ∀ j k, j ≠ k → wLo C m ≤ ws j k ∧ ws j k ≤ 1 / 4 :=
    fun j k _ => ⟨wstar_ge hm3 ht j k, logisticDeriv_le_quarter _⟩
  have hdiff : ∀ j k, |wt j k - ws j k| ≤ ε := fun j k => by
    have := wdiff_le (h01 j k).1 (h01 j k).2 (logistic_pos' (betaStar y j + betaStar y k)).le
      (logistic_lt_one _).le
    exact this.trans (hlt j k)
  have hwt : ∀ j k, j ≠ k → wLo C m / 2 ≤ wt j k ∧ wt j k ≤ 1 / 4 := by
    intro j k hjk
    have h1 := hdiff j k
    rw [abs_le] at h1
    refine ⟨by linarith [(hws j k hjk).1], ?_⟩
    show lt j k * (1 - lt j k) ≤ 1 / 4
    nlinarith [sq_nonneg (lt j k - 1 / 2)]
  have hsymS : ∀ j k, ws j k = ws k j := fun j k => by simp only [ws, add_comm]
  have hsymT : ∀ j k, wt j k = wt k j := fun j k => by simp only [wt, hsym j k]
  have hq := qinv hm ws (wLo C m) (1 / 4) hw0 hsymS hws
  have hq' := qinv hm wt (wLo C m / 2) (1 / 4) (by positivity) hsymT hwt
  have e1 : wLo C m / (1 / 4) = 4 * wLo C m := by ring
  have e2 : wLo C m / 2 / (1 / 4) = 2 * wLo C m := by ring
  rw [e1] at hq
  rw [e2] at hq'
  refine ⟨hq.1, hq'.1, hq.2, hq'.2, fun j k => ?_⟩
  refine inv_sub_le (slap ws) (slap wt) hq.1 hq'.1 (((m : ℝ) - 1) * ε) _ _ (fun a b => ?_) hq'.2
    (fun k => by rw [inv_col_sum ws hsymS k]; exact hq.2 k) j k
  -- entries of the difference
  have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (6 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  unfold slap
  by_cases hab : a = b
  · subst hab
    simp only [if_true]
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ l ∈ univ.erase a, |wt a l - ws a l| ≤ ∑ _l ∈ univ.erase a, ε := sum_le_sum fun l _ => hdiff a l
      _ = ((m : ℝ) - 1) * ε := by rw [sum_const, nsmul_eq_mul, card_erase_real a]
  · simp only [if_neg hab]
    exact (hdiff a b).trans (le_mul_of_one_le_left hε0 hm1)

end RegularSampling.Num
