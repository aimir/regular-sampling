/-
  Certified numerics: approximating `F_p` with a log-error bound.

  At a solution, `F_p = 2 M e^{expo} / √(det Q_w · (2π)^m)` (`Fp_real`). An approximation
  `F̃ = 2 M̃ Ẽ / S̃` built from approximations of `M`, of `e^{expo}` and of the square root is within the sum of their
  log-errors (`Fp_lerr`).
-/
import RegularSampling.Analysis.FpExact
import RegularSampling.Analysis.ElemApx
import RegularSampling.Analysis.FpForm

namespace RegularSampling.Num

open Finset Matrix IM IM.MVAux IM.BetaIter IM.CumAux IM.ElemAux

variable {m : ℕ}

/-- **`F_p` at a solution as a real quotient.** -/
theorem Fp_real (hm : 7 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) (ℓ₀ r₀ : ℕ) :
    (formulaF (completeHost m) y (betaStar y) ℓ₀ r₀).re =
      2 * bigM (completeHost m) y (betaStar y) * Real.exp (expoR y (betaStar y) ℓ₀ r₀) /
        Real.sqrt ((Qw (completeHost m) (betaStar y)).det * (2 * Real.pi) ^ m) := by
  rw [formulaF_eq_real hm y (betaStar y) ℓ₀ r₀ ht.1, Complex.ofReal_re]
  have hdet : 0 < (Qw (completeHost m) (betaStar y)).det :=
    (MainAux.Qw_posDef _ _ hm (completeHost_nearComplete 2)).det_pos
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 : (2 * Real.pi) ^ (-(m : ℝ) / 2) = (Real.sqrt ((2 * Real.pi) ^ m))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpi.le, ← Real.rpow_neg hpi.le]
    congr 1; ring
  have h2 : (Qw (completeHost m) (betaStar y)).det ^ (-(1 : ℝ) / 2) =
      (Real.sqrt (Qw (completeHost m) (betaStar y)).det)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdet.le]; congr 1; ring
  rw [h1, h2, Real.sqrt_mul hdet.le]
  field_simp

/-- **Assembly of the log-errors.** -/
theorem Fp_lerr (hm : 7 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) (ℓ₀ r₀ : ℕ) {M E S e₁ e₂ e₃ : ℝ}
    (hM : 0 < M) (hE : 0 < E) (hS : 0 < S)
    (h1 : lerr M (bigM (completeHost m) y (betaStar y)) ≤ e₁)
    (h2 : lerr E (Real.exp (expoR y (betaStar y) ℓ₀ r₀)) ≤ e₂)
    (h3 : lerr S (Real.sqrt ((Qw (completeHost m) (betaStar y)).det * (2 * Real.pi) ^ m)) ≤ e₃) :
    lerr (2 * M * E / S) (formulaF (completeHost m) y (betaStar y) ℓ₀ r₀).re ≤ e₁ + e₂ + e₃ := by
  rw [Fp_real hm ht]
  have hdet : 0 < (Qw (completeHost m) (betaStar y)).det :=
    (MainAux.Qw_posDef _ _ hm (completeHost_nearComplete 2)).det_pos
  have hM0 : 0 < bigM (completeHost m) y (betaStar y) := by
    unfold bigM; exact mul_pos (prod_pos fun p _ => by positivity) (Real.exp_pos _)
  have hS0 : 0 < Real.sqrt ((Qw (completeHost m) (betaStar y)).det * (2 * Real.pi) ^ m) :=
    Real.sqrt_pos.2 (by positivity)
  have e1 := lerr_mul (by positivity : (0 : ℝ) < 2 * M) (by positivity : (0 : ℝ) < 2 * bigM (completeHost m) y (betaStar y))
    hE (Real.exp_pos (expoR y (betaStar y) ℓ₀ r₀))
  have e0 : lerr (2 * M) (2 * bigM (completeHost m) y (betaStar y)) = lerr M (bigM (completeHost m) y (betaStar y)) := by
    unfold lerr; rw [Real.log_mul (by norm_num) hM.ne', Real.log_mul (by norm_num) hM0.ne']; ring_nf
  rw [e0] at e1
  have e2 := lerr_div (by positivity : (0 : ℝ) < 2 * M * E)
    (by positivity : (0 : ℝ) < 2 * bigM (completeHost m) y (betaStar y) * Real.exp (expoR y (betaStar y) ℓ₀ r₀)) hS hS0
  linarith


/-! ### `M` from weights -/

theorem lerr_one_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : lerr (1 + a) (1 + b) ≤ lerr a b := by
  refine lerr_of_le_exp_mul (by positivity) (by positivity) ?_ ?_
  · have h1 := le_exp_mul_of_lerr ha hb le_rfl
    have h2 := Real.one_le_exp (lerr_nonneg a b)
    nlinarith
  · have h1 := le_exp_mul_of_lerr hb ha (by rw [lerr_comm])
    have h2 := Real.one_le_exp (lerr_nonneg a b)
    nlinarith

theorem lerr_exp_eq (w x : ℝ) (hw : 0 < w) : lerr w (Real.exp x) = |Real.log w - x| := by
  unfold lerr; rw [Real.log_exp]

/-- `M` from approximate weights `w_j ≈ e^{β_j}`. -/
noncomputable def Mtil (y : Fin m → ℕ) (w : Fin m → ℝ) : ℝ :=
  (∏ p ∈ univ.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ (completeHost m).adj p.1 p.2 = true),
    (1 + w p.1 * w p.2)) * ∏ j, (w j)⁻¹ ^ (y j)

theorem exp_neg_sum (y : Fin m → ℕ) (β : Fin m → ℝ) :
    Real.exp (-(∑ j, (y j : ℝ) * β j)) = ∏ j, (Real.exp (β j))⁻¹ ^ (y j) := by
  rw [Real.exp_neg, Real.exp_sum, ← Finset.prod_inv_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [Real.exp_nat_mul, inv_pow]

/-- **`M` from weights**: log-error at most `(2m² + Σ y) η`. -/
theorem Mtil_lerr (y : Fin m → ℕ) (β w : Fin m → ℝ) (hw0 : ∀ j, 0 < w j) {η : ℝ} (hη : 0 ≤ η)
    (hw : ∀ j, lerr (w j) (Real.exp (β j)) ≤ η) :
    lerr (Mtil y w) (bigM (completeHost m) y β) ≤ (2 * m * m + ∑ j, (y j : ℝ)) * η := by
  unfold Mtil bigM
  rw [exp_neg_sum]
  set P := univ.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ (completeHost m).adj p.1 p.2 = true)
  have h1 : lerr (∏ p ∈ P, (1 + w p.1 * w p.2)) (∏ p ∈ P, (1 + Real.exp (β p.1 + β p.2))) ≤ P.card * (2 * η) := by
    refine (lerr_prod P _ _ (fun p _ => by have := hw0 p.1; have := hw0 p.2; positivity)
      (fun p _ => by positivity)).trans ?_
    calc ∑ p ∈ P, lerr (1 + w p.1 * w p.2) (1 + Real.exp (β p.1 + β p.2)) ≤ ∑ _p ∈ P, 2 * η := by
          refine sum_le_sum fun p _ => ?_
          refine (lerr_one_add (mul_pos (hw0 _) (hw0 _)) (Real.exp_pos _)).trans ?_
          rw [Real.exp_add]
          refine (lerr_mul (hw0 _) (Real.exp_pos _) (hw0 _) (Real.exp_pos _)).trans ?_
          linarith [hw p.1, hw p.2]
      _ = P.card * (2 * η) := by rw [sum_const, nsmul_eq_mul]
  have hPc : (P.card : ℝ) ≤ m * m := by
    have : P.card ≤ m * m := (card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  have h2 : lerr (∏ j, (w j)⁻¹ ^ (y j)) (∏ j, (Real.exp (β j))⁻¹ ^ (y j)) ≤ (∑ j, (y j : ℝ)) * η := by
    refine (lerr_prod univ _ _ (fun j _ => by have := hw0 j; positivity) (fun j _ => by positivity)).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [lerr_pow (inv_pos.2 (hw0 j)) (inv_pos.2 (Real.exp_pos _)), lerr_inv]
    exact mul_le_mul_of_nonneg_left (hw j) (Nat.cast_nonneg _)
  refine (lerr_mul (prod_pos fun p _ => by have := hw0 p.1; have := hw0 p.2; positivity)
    (prod_pos fun p _ => by positivity) (prod_pos fun j _ => by have := hw0 j; positivity)
    (prod_pos fun j _ => by positivity)).trans ?_
  nlinarith

/-! ### Logistic values from weights -/

/-- The integer logistic values: `⌊2^Q t/(1 + t)⌋` with `t = aW_j aW_k / bW²`. -/
def aL (Q : ℕ) (aW : Fin m → ℕ) (bW : ℕ) (j k : Fin m) : ℕ := 2 ^ Q * (aW j * aW k) / (bW ^ 2 + aW j * aW k)

theorem aL_err (Q : ℕ) (aW : Fin m → ℕ) (bW : ℕ) (hbW : 0 < bW) (haW : ∀ j, 0 < aW j) (β : Fin m → ℝ) {η : ℝ}
    (hw : ∀ j, lerr ((aW j : ℝ) / bW) (Real.exp (β j)) ≤ η) (j k : Fin m) :
    |(aL Q aW bW j k : ℝ) / 2 ^ Q - logistic (β j + β k)| ≤ η / 2 + 1 / 2 ^ Q := by
  set t : ℝ := ((aW j : ℝ) / bW) * ((aW k : ℝ) / bW) with ht
  have hj : (0 : ℝ) < (aW j : ℝ) / bW := by have := haW j; positivity
  have hk : (0 : ℝ) < (aW k : ℝ) / bW := by have := haW k; positivity
  have ht0 : 0 < t := mul_pos hj hk
  have hr : logistic (Real.log t) = ((aW j * aW k : ℕ) : ℝ) / ((bW ^ 2 + aW j * aW k : ℕ) : ℝ) := by
    unfold logistic
    rw [Real.exp_log ht0, ht]
    push_cast
    have : (bW : ℝ) ≠ 0 := by exact_mod_cast hbW.ne'
    field_simp
  -- the floor
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hD : 0 < bW ^ 2 + aW j * aW k := by positivity
  have hfl1 := cast_div_ge (2 ^ Q * (aW j * aW k)) (bW ^ 2 + aW j * aW k) hD
  have hfl2 := cast_div_le' (2 ^ Q * (aW j * aW k)) (bW ^ 2 + aW j * aW k)
  have hD' : (0 : ℝ) < ((bW ^ 2 + aW j * aW k : ℕ) : ℝ) := by exact_mod_cast hD
  have hlo : logistic (Real.log t) - 1 / 2 ^ Q ≤ (aL Q aW bW j k : ℝ) / 2 ^ Q := by
    rw [hr]; unfold aL
    rw [le_div_iff₀ hQ]
    have e : (((aW j * aW k : ℕ) : ℝ) / ((bW ^ 2 + aW j * aW k : ℕ) : ℝ) - 1 / 2 ^ Q) * 2 ^ Q =
        ((2 ^ Q * (aW j * aW k) : ℕ) : ℝ) / ((bW ^ 2 + aW j * aW k : ℕ) : ℝ) - 1 := by
      push_cast; field_simp
    rw [e]; exact hfl1
  have hhi : (aL Q aW bW j k : ℝ) / 2 ^ Q ≤ logistic (Real.log t) := by
    rw [hr]; unfold aL
    rw [div_le_iff₀ hQ]
    calc (((2 ^ Q * (aW j * aW k)) / (bW ^ 2 + aW j * aW k) : ℕ) : ℝ) ≤
          ((2 ^ Q * (aW j * aW k) : ℕ) : ℝ) / ((bW ^ 2 + aW j * aW k : ℕ) : ℝ) := hfl2
      _ = ((aW j * aW k : ℕ) : ℝ) / ((bW ^ 2 + aW j * aW k : ℕ) : ℝ) * 2 ^ Q := by push_cast; ring
  -- the logistic function is `1/4`-Lipschitz
  have hlog : |logistic (Real.log t) - logistic (β j + β k)| ≤ η / 2 := by
    refine (logistic_abs_sub _ _).trans ?_
    have e1 := hw j
    have e2 := hw k
    rw [lerr_exp_eq _ _ hj] at e1
    rw [lerr_exp_eq _ _ hk] at e2
    rw [ht, Real.log_mul hj.ne' hk.ne']
    have : |Real.log ((aW j : ℝ) / bW) + Real.log ((aW k : ℝ) / bW) - (β j + β k)| ≤ 2 * η := by
      calc _ = |(Real.log ((aW j : ℝ) / bW) - β j) + (Real.log ((aW k : ℝ) / bW) - β k)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ 2 * η := by linarith
    linarith
  rw [abs_le] at hlog ⊢
  constructor <;> linarith [hlog.1, hlog.2]


/-! ### The determinant -/

theorem quad_lip {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |x * (1 - x) - y * (1 - y)| ≤ |x - y| := by
  have e : x * (1 - x) - y * (1 - y) = (x - y) * (1 - x - y) := by ring
  rw [e, abs_mul]
  have : |1 - x - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  nlinarith [abs_nonneg (x - y)]

/-- **The determinant from approximate logistic values**: the ratio to `det Q_w(β*)` is within
`m (r m ε')(1 + r m ε')^{m−1}` of `1`, `ε' = (m − 1) ε`. -/
theorem det_ratio (hm : 6 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) (lt : Fin m → Fin m → ℝ) (ε : ℝ)
    (hsym : ∀ j k, lt j k = lt k j) (h01 : ∀ j k, 0 ≤ lt j k ∧ lt j k ≤ 1)
    (hlt : ∀ j k, |lt j k - logistic (betaStar y j + betaStar y k)| ≤ ε) (hε : ε ≤ wLo C m / 2) :
    |(slap (fun j k => lt j k * (1 - lt j k))).det / (Qw (completeHost m) (betaStar y)).det - 1| ≤
      m * (xi (4 * wLo C m) / (((m : ℝ) - 1) * wLo C m) * m * (((m : ℝ) - 1) * ε)) *
        (1 + xi (4 * wLo C m) / (((m : ℝ) - 1) * wLo C m) * m * (((m : ℝ) - 1) * ε)) ^ (m - 1) := by
  obtain ⟨hU, -, hrs, -, -⟩ := stageA hm ht lt ε hsym h01 hlt hε
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hlt ⟨0, by omega⟩ ⟨0, by omega⟩)
  have hm6 : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  rw [Qw_complete]
  refine det_ratio_le _ _ hU (((m : ℝ) - 1) * ε) _ (by positivity)
    ((sum_nonneg fun k _ => abs_nonneg _).trans (hrs ⟨0, by omega⟩)) (fun a b => ?_) hrs
  have hl01 : ∀ j k, 0 ≤ logistic (betaStar y j + betaStar y k) ∧ logistic (betaStar y j + betaStar y k) ≤ 1 :=
    fun j k => ⟨(logistic_pos' _).le, by
      unfold logistic; rw [div_le_one (by positivity)]; linarith [Real.exp_pos (betaStar y j + betaStar y k)]⟩
  have hentry : ∀ j k, |lt j k * (1 - lt j k) - logisticDeriv (betaStar y j + betaStar y k)| ≤ ε := fun j k =>
    (quad_lip (h01 j k).1 (h01 j k).2 (hl01 j k).1 (hl01 j k).2).trans (hlt j k)
  unfold slap
  by_cases hab : a = b
  · subst hab
    simp only [if_true]
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ l ∈ univ.erase a, |lt a l * (1 - lt a l) - logisticDeriv (betaStar y a + betaStar y l)|
        ≤ ∑ _l ∈ univ.erase a, ε := sum_le_sum fun l _ => hentry a l
      _ = ((m : ℝ) - 1) * ε := by
          rw [sum_const, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast [show 1 ≤ m by omega]; ring
  · rw [if_neg hab, if_neg hab]
    exact (hentry a b).trans (by nlinarith)

end RegularSampling.Num
