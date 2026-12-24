/-
  Derivative bounds for a real-variable function given by a power series `h(s) = Σ_n a_n s^n` (`|s| < 1`) with
  `a_n = 0` for `n < 3` and `|a_n| ≤ c_L`: `|∂^n h(x)| ≤ c_L Fser n w` for `|x| ≤ w < 1` (the argument of
  `F3Deriv.lean`, for an arbitrary coefficient sequence; used for `f₃(μ, ·)` with complex `μ`, [IM] §4.3).
-/
import RegularSampling.Analysis.IMProof.F3Deriv

namespace RegularSampling.IM

namespace MainAux

open Finset
open scoped NNReal ENNReal

/-- The real power series `Σ_n a_n s^n` (from `ℝ` to `ℂ`). -/
noncomputable def serG (a : ℕ → ℂ) : FormalMultilinearSeries ℝ ℝ ℂ :=
  fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (a n)

theorem serG_apply (a : ℕ → ℂ) (n : ℕ) (y : ℝ) : serG a n (fun _ => y) = a n * (y : ℂ) ^ n := by
  simp [serG, ContinuousMultilinearMap.mkPiRing_apply, Complex.real_smul, mul_comm]

theorem norm_serG (a : ℕ → ℂ) (n : ℕ) : ‖serG a n‖ = ‖a n‖ := ContinuousMultilinearMap.norm_mkPiRing _

/-- The coefficient hypothesis: `|a_n| ≤ c_L 1[n ≥ 3]`. -/
def CoefLe (a : ℕ → ℂ) (cL : ℝ) : Prop := ∀ n, ‖a n‖ ≤ cL * (if 3 ≤ n then 1 else 0)

theorem serG_radius {a : ℕ → ℂ} {cL : ℝ} (ha : CoefLe a cL) (hcL : 0 ≤ cL) : 1 ≤ (serG a).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  refine (serG a).le_radius_of_bound cL fun n => ?_
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
  have h1 : ‖a n‖ ≤ cL := (ha n).trans (by split_ifs <;> simp [hcL])
  rw [norm_serG]
  calc ‖a n‖ * (r : ℝ) ^ n ≤ cL * 1 := mul_le_mul h1 (pow_le_one₀ r.2 hr1.le) (by positivity) hcL
    _ = cL := mul_one _

theorem serG_hasFPowerSeriesOnBall {a : ℕ → ℂ} {cL : ℝ} (ha : CoefLe a cL) (hcL : 0 ≤ cL) {h : ℝ → ℂ}
    (hh : ∀ y : ℝ, |y| < 1 → HasSum (fun n => a n * (y : ℂ) ^ n) (h y)) :
    HasFPowerSeriesOnBall h (serG a) 0 1 where
  r_le := serG_radius ha hcL
  r_pos := one_pos
  hasSum := fun {y} hy => by
    simp only [serG_apply, zero_add]
    refine hh y ?_
    have h1 : ‖y‖ₑ < 1 := by simpa [Metric.mem_eball, edist_zero_right] using hy
    have : ‖y‖₊ < 1 := by rwa [eNorm_eq_nnNorm, ENNReal.coe_lt_one_iff] at h1
    have : ‖y‖ < 1 := by exact_mod_cast this
    rwa [Real.norm_eq_abs] at this

theorem serG_analyticAt {a : ℕ → ℂ} {cL : ℝ} (ha : CoefLe a cL) (hcL : 0 ≤ cL) {h : ℝ → ℂ}
    (hh : ∀ y : ℝ, |y| < 1 → HasSum (fun n => a n * (y : ℂ) ^ n) (h y)) {x : ℝ} (hx : |x| < 1) :
    AnalyticAt ℝ h x := by
  refine (serG_hasFPowerSeriesOnBall ha hcL hh).analyticAt_of_mem ?_
  have : ‖x‖₊ < 1 := by rw [← NNReal.coe_lt_coe]; simpa using hx
  have h1 : ‖x‖ₑ < 1 := by rw [eNorm_eq_nnNorm]; exact_mod_cast this
  simpa [Metric.mem_eball, edist_zero_right] using h1

/-- `‖(p.changeOrigin x) n‖ ≤ c_L Fser n w / n!` for `|x| ≤ w < 1`. -/
theorem norm_serG_changeOrigin_le {a : ℕ → ℂ} {cL : ℝ} (ha : CoefLe a cL) (hcL : 0 ≤ cL) {w x : ℝ} (hw1 : w < 1)
    (hx : |x| ≤ w) (n : ℕ) (hn : 1 ≤ n) :
    ‖(serG a).changeOrigin x n‖ ≤ cL * (Fser n w / n.factorial) := by
  have hw0 : 0 ≤ w := (abs_nonneg x).trans hx
  have hxn : ‖x‖₊ < 1 := by rw [← NNReal.coe_lt_coe]; simp only [coe_nnNorm, Real.norm_eq_abs]; push_cast; linarith
  have hxr : (‖x‖₊ : ℝ≥0∞) < (serG a).radius :=
    lt_of_lt_of_le (by exact_mod_cast hxn) (serG_radius ha hcL)
  have hsum := (serG a).changeOriginSeries_summable_aux₂ hxr n
  have h1 := (serG a).nnNorm_changeOrigin_le n hxr
  have hF := (fser_hasSum hn hw0 hw1).mul_left cL
  have hG0 : ∀ l : ℕ, 0 ≤ cL * (((n + l).choose l : ℝ) * (if 3 ≤ n + l then 1 else 0) * w ^ l) := fun l => by
    have : (0 : ℝ) ≤ (if 3 ≤ n + l then 1 else 0) := by split_ifs <;> norm_num
    positivity
  have key : (‖(serG a).changeOrigin x n‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (cL * (Fser n w / n.factorial)) := by
    calc (‖(serG a).changeOrigin x n‖₊ : ℝ≥0∞)
        ≤ ((∑' σ : Σ l : ℕ, { s : Finset (Fin (n + l)) // s.card = l },
            ‖serG a (n + σ.1)‖₊ * ‖x‖₊ ^ σ.1 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr h1
      _ = ∑' σ : Σ l : ℕ, { s : Finset (Fin (n + l)) // s.card = l },
            ((‖serG a (n + σ.1)‖₊ * ‖x‖₊ ^ σ.1 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_tsum hsum
      _ ≤ ∑' σ : Σ l : ℕ, { s : Finset (Fin (n + l)) // s.card = l },
            ENNReal.ofReal (cL * ((if 3 ≤ n + σ.1 then 1 else 0) * w ^ σ.1)) := by
          refine ENNReal.tsum_le_tsum fun σ => ?_
          rw [← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          push_cast
          rw [norm_serG, Real.norm_eq_abs]
          have ha' := ha (n + σ.1)
          have hxl : |x| ^ σ.1 ≤ w ^ σ.1 := pow_le_pow_left₀ (abs_nonneg x) hx _
          have hi : (0 : ℝ) ≤ (if 3 ≤ n + σ.1 then 1 else 0) := by split_ifs <;> norm_num
          calc ‖a (n + σ.1)‖ * |x| ^ σ.1 ≤ (cL * (if 3 ≤ n + σ.1 then 1 else 0)) * w ^ σ.1 :=
                mul_le_mul ha' hxl (by positivity) (by positivity)
            _ = cL * ((if 3 ≤ n + σ.1 then 1 else 0) * w ^ σ.1) := by ring
      _ = ∑' l : ℕ, ∑' _s : { s : Finset (Fin (n + l)) // s.card = l },
            ENNReal.ofReal (cL * ((if 3 ≤ n + l then 1 else 0) * w ^ l)) := ENNReal.tsum_sigma' _
      _ = ∑' l : ℕ, ENNReal.ofReal (cL * (((n + l).choose l : ℝ) * (if 3 ≤ n + l then 1 else 0) * w ^ l)) := by
          congr 1; funext l
          rw [tsum_fintype, sum_const, card_univ, Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul,
            show cL * (((n + l).choose l : ℝ) * (if 3 ≤ n + l then 1 else 0) * w ^ l) =
              ((n + l).choose l : ℝ) * (cL * ((if 3 ≤ n + l then 1 else 0) * w ^ l)) by ring,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (∑' l : ℕ, cL * (((n + l).choose l : ℝ) * (if 3 ≤ n + l then 1 else 0) * w ^ l)) :=
          (ENNReal.ofReal_tsum_of_nonneg hG0 hF.summable).symm
      _ = ENNReal.ofReal (cL * (Fser n w / n.factorial)) := by rw [hF.tsum_eq]
  have hR : 0 ≤ cL * (Fser n w / n.factorial) := hF.nonneg hG0
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_le_ofReal_iff hR] at key
  exact key

/-- **Derivative bound**: `|∂^n h(x)| ≤ c_L Fser n w` for `|x| ≤ w < 1`, `n ≥ 1`. -/
theorem serG_iteratedDeriv_le {a : ℕ → ℂ} {cL : ℝ} (ha : CoefLe a cL) (hcL : 0 ≤ cL) {h : ℝ → ℂ}
    (hh : ∀ y : ℝ, |y| < 1 → HasSum (fun n => a n * (y : ℂ) ^ n) (h y)) {w x : ℝ} (hw1 : w < 1) (hx : |x| ≤ w)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n h x‖ ≤ cL * Fser n w := by
  have hp := serG_hasFPowerSeriesOnBall ha hcL hh
  have hxn : ‖x‖₊ < 1 := by rw [← NNReal.coe_lt_coe]; simp only [coe_nnNorm, Real.norm_eq_abs]; push_cast; linarith
  have hq := hp.changeOrigin (y := x) (by exact_mod_cast hxn)
  rw [zero_add] at hq
  have hfs := hq.factorial_smul 1 n
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hfs]
  have hop : ‖(serG a).changeOrigin x n (fun _ => (1 : ℝ))‖ ≤ ‖(serG a).changeOrigin x n‖ := by
    have := ((serG a).changeOrigin x n).le_opNorm (fun _ => (1 : ℝ))
    simp only [norm_one, prod_const_one, mul_one] at this
    exact this
  have hco := norm_serG_changeOrigin_le ha hcL hw1 hx n hn
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  calc ‖n.factorial • (serG a).changeOrigin x n (fun _ => (1 : ℝ))‖
      ≤ n.factorial * ‖(serG a).changeOrigin x n (fun _ => (1 : ℝ))‖ := norm_nsmul_le
    _ ≤ n.factorial * (cL * (Fser n w / n.factorial)) :=
        mul_le_mul_of_nonneg_left (hop.trans hco) hfac.le
    _ = cL * Fser n w := by field_simp

end MainAux

end RegularSampling.IM
