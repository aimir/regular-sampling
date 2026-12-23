/-
  Derivatives of `s ↦ f₃(λ, s)` for real `|s| < 1` ([IM] (diff1), (diff2) with `ckbound`). The real power series
  `f₃(λ, s) = Σ_{ℓ≥3} c_ℓ(λ) s^ℓ` (`f3Series`), re-expanded at `x` (Mathlib's `changeOrigin`, whose `t`-th coefficient
  has norm `≤ Σ_l C(t+l, l) |c_{t+l}| |x|^l`), gives `|∂^t f₃(λ, x)| ≤ c_L Σ_{ℓ≥3} (ℓ)_t w^{ℓ−t} = c_L Fser t w` for
  `|x| ≤ w < 1` and `|c_ℓ| ≤ c_L` (`f3_iteratedDeriv_le`).
-/
import RegularSampling.Analysis.IMProof.InboxDefs
import RegularSampling.Analysis.IMProof.Taylor
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace RegularSampling.IM

namespace MainAux

open Finset

open scoped NNReal ENNReal

/-- `Σ_{ℓ≥3} (ℓ)_t w^{ℓ−t}` in closed form, for `0 ≤ w < 1` and `t ≥ 1`. -/
noncomputable def Fser (t : ℕ) (w : ℝ) : ℝ :=
  if t = 1 then 1 / (1 - w) ^ 2 - 1 - 2 * w
  else if t = 2 then 2 / (1 - w) ^ 3 - 2
  else t.factorial / (1 - w) ^ (t + 1)

/-- `Σ_l C(t+l, l) 1[t+l ≥ 3] w^l = Fser t w / t!`. -/
theorem fser_hasSum {t : ℕ} (ht : 1 ≤ t) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    HasSum (fun l : ℕ => ((t + l).choose l : ℝ) * (if 3 ≤ t + l then 1 else 0) * w ^ l)
      (Fser t w / t.factorial) := by
  have hb := hasSum_choose_mul_geometric_of_norm_lt_one' (R := ℝ) t (r := w)
    (by rw [Real.norm_eq_abs, abs_of_nonneg hw0]; exact hw1)
  have hb' : HasSum (fun l : ℕ => ((t + l).choose l : ℝ) * w ^ l) ((1 - w)⁻¹ ^ (t + 1)) := by
    rw [Ring.inverse_eq_inv'] at hb
    convert hb using 2 with l
    rw [add_comm t l, Nat.choose_symm_add]
  have hF : HasSum (fun l : ℕ => ((t + l).choose l : ℝ) * (if 3 ≤ t + l then 1 else 0) * w ^ l)
      ((1 - w)⁻¹ ^ (t + 1) - ∑ i ∈ range (3 - t), ((t + i).choose i : ℝ) * w ^ i) := by
    rw [← hasSum_nat_add_iff' (3 - t)]
    have hz : ∑ i ∈ range (3 - t), ((t + i).choose i : ℝ) * (if 3 ≤ t + i then 1 else 0) * w ^ i = 0 :=
      sum_eq_zero fun i hi => by
        have : ¬ 3 ≤ t + i := by simp only [mem_range] at hi; omega
        simp [this]
    rw [hz, sub_zero]
    have := (hasSum_nat_add_iff' (3 - t)).mpr hb'
    convert this using 2 with l
    have : 3 ≤ t + (l + (3 - t)) := by omega
    simp [this]
  convert hF using 1
  have hw' : (1 - w) ≠ 0 := by linarith
  rcases (show t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with rfl | rfl | h3
  · simp [Fser, sum_range_succ]
    field_simp
    ring
  · simp [Fser]
    field_simp
  · have h1 : t ≠ 1 := by omega
    have h2 : t ≠ 2 := by omega
    have h0 : 3 - t = 0 := by omega
    simp only [Fser, h1, h2, ↓reduceIte, h0, range_zero, sum_empty, sub_zero]
    rw [inv_pow]
    field_simp

/-- The coefficients of `f₃(λ, ·)`: `c_ℓ(λ)` for `ℓ ≥ 3`, `0` below. -/
noncomputable def a3 (lam : ℝ) (n : ℕ) : ℂ := if 3 ≤ n then taylorCoeff n lam else 0

/-- `f₃(λ, z) − Σ_{k=3}^{ℓ} c_k z^k = Σ_{k>ℓ} c_k z^k` for `|z| < 1`, `ℓ ≥ 2`. -/
theorem f3_sub_hasSum {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {z : ℂ} (hz : ‖z‖ < 1) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    HasSum (fun k : ℕ => taylorCoeff (k + (ℓ + 1)) lam * z ^ (k + (ℓ + 1)))
      (f3 lam z - ∑ k ∈ Icc 3 ℓ, taylorCoeff k lam * z ^ k) := by
  have h2 := (hasSum_nat_add_iff' (ℓ + 1)).mpr (ElemAux.fl_hasSum hl0 hl1 hz)
  convert h2 using 1
  have hsplit : ∑ k ∈ range (ℓ + 1), taylorCoeff k lam * z ^ k =
      taylorCoeff 0 lam * z ^ 0 + taylorCoeff 1 lam * z ^ 1 + taylorCoeff 2 lam * z ^ 2 +
        ∑ k ∈ Icc 3 ℓ, taylorCoeff k lam * z ^ k := by
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (by omega : 0 ≤ 3) (by omega : 3 ≤ ℓ + 1),
      Finset.Ico_add_one_right_eq_Icc]
    simp [Finset.sum_range_succ]
  rw [hsplit, ElemAux.taylorCoeff_zero, ElemAux.taylorCoeff_one hl0 hl1, ElemAux.taylorCoeff_two hl0 hl1]
  unfold f3
  ring

theorem f3_hasSum {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => a3 lam n * z ^ n) (f3 lam z) := by
  have h := f3_sub_hasSum hl0 hl1 hz 2 le_rfl
  simp only [show Icc 3 2 = (∅ : Finset ℕ) by rfl, sum_empty, sub_zero] at h
  rw [← hasSum_nat_add_iff' 3]
  have hz3 : ∑ i ∈ range 3, a3 lam i * z ^ i = 0 := by simp [a3, sum_range_succ]
  rw [hz3, sub_zero]
  convert h using 2 with n
  simp [a3]

/-- The real power series `Σ_n a3 λ n s^n` (from `ℝ` to `ℂ`). -/
noncomputable def f3Series (lam : ℝ) : FormalMultilinearSeries ℝ ℝ ℂ :=
  fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (a3 lam n)

theorem f3Series_apply (lam : ℝ) (n : ℕ) (y : ℝ) :
    f3Series lam n (fun _ => y) = a3 lam n * (y : ℂ) ^ n := by
  simp [f3Series, ContinuousMultilinearMap.mkPiRing_apply, Complex.real_smul, mul_comm]

theorem norm_f3Series (lam : ℝ) (n : ℕ) : ‖f3Series lam n‖ = ‖a3 lam n‖ :=
  ContinuousMultilinearMap.norm_mkPiRing _

theorem norm_a3_le {lam cL : ℝ} (hc : ∀ k, 3 ≤ k → ‖taylorCoeff k lam‖ ≤ cL) (n : ℕ) :
    ‖a3 lam n‖ ≤ cL * (if 3 ≤ n then 1 else 0) := by
  unfold a3
  split_ifs with h
  · simpa using hc n h
  · simp

theorem f3Series_radius {lam cL : ℝ} (hc : ∀ k, 3 ≤ k → ‖taylorCoeff k lam‖ ≤ cL) (hcL : 0 ≤ cL) :
    1 ≤ (f3Series lam).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  refine (f3Series lam).le_radius_of_bound cL fun n => ?_
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
  have hnorm : ‖f3Series lam n‖ = ‖a3 lam n‖ := ContinuousMultilinearMap.norm_mkPiRing _
  have ha : ‖a3 lam n‖ ≤ cL := (norm_a3_le hc n).trans (by split_ifs <;> simp [hcL])
  rw [hnorm]
  calc ‖a3 lam n‖ * (r : ℝ) ^ n ≤ cL * 1 :=
        mul_le_mul ha (pow_le_one₀ r.2 hr1.le) (by positivity) hcL
    _ = cL := mul_one _

theorem f3Series_hasFPowerSeriesOnBall {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {cL : ℝ}
    (hc : ∀ k, 3 ≤ k → ‖taylorCoeff k lam‖ ≤ cL) (hcL : 0 ≤ cL) :
    HasFPowerSeriesOnBall (fun s : ℝ => f3 lam s) (f3Series lam) 0 1 where
  r_le := f3Series_radius hc hcL
  r_pos := one_pos
  hasSum := fun {y} hy => by
    simp only [f3Series_apply, zero_add]
    refine f3_hasSum hl0 hl1 ?_
    rw [Complex.norm_real]
    have h1 : ‖y‖ₑ < 1 := by simpa [Metric.mem_eball, edist_zero_right] using hy
    have : ‖y‖₊ < 1 := by rwa [eNorm_eq_nnNorm, ENNReal.coe_lt_one_iff] at h1
    exact_mod_cast this

theorem f3_analyticAt {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {cL : ℝ}
    (hc : ∀ k, 3 ≤ k → ‖taylorCoeff k lam‖ ≤ cL) (hcL : 0 ≤ cL) {x : ℝ} (hx : |x| < 1) :
    AnalyticAt ℝ (fun s : ℝ => f3 lam s) x := by
  refine (f3Series_hasFPowerSeriesOnBall hl0 hl1 hc hcL).analyticAt_of_mem ?_
  have : ‖x‖₊ < 1 := by rw [← NNReal.coe_lt_coe]; simpa using hx
  have h1 : ‖x‖ₑ < 1 := by rw [eNorm_eq_nnNorm]; exact_mod_cast this
  simpa [Metric.mem_eball, edist_zero_right] using h1

/-- `‖(p.changeOrigin x) n‖ ≤ c_L Fser n w / n!` for `|x| ≤ w < 1`. -/
theorem norm_f3Series_changeOrigin_le {lam cL : ℝ} (hc : ∀ k, 3 ≤ k → ‖taylorCoeff k lam‖ ≤ cL)
    (hcL : 0 ≤ cL) {w x : ℝ} (hw1 : w < 1) (hx : |x| ≤ w) (n : ℕ) (hn : 1 ≤ n) :
    ‖(f3Series lam).changeOrigin x n‖ ≤ cL * (Fser n w / n.factorial) := by
  have hw0 : 0 ≤ w := (abs_nonneg x).trans hx
  have hxn : ‖x‖₊ < 1 := by rw [← NNReal.coe_lt_coe]; simp only [coe_nnNorm, Real.norm_eq_abs]; push_cast; linarith
  have hxr : (‖x‖₊ : ℝ≥0∞) < (f3Series lam).radius :=
    lt_of_lt_of_le (by exact_mod_cast hxn) (f3Series_radius hc hcL)
  have hsum := (f3Series lam).changeOriginSeries_summable_aux₂ hxr n
  have h1 := (f3Series lam).nnNorm_changeOrigin_le n hxr
  have hF := (fser_hasSum hn hw0 hw1).mul_left cL
  have hG0 : ∀ l : ℕ, 0 ≤ cL * (((n + l).choose l : ℝ) * (if 3 ≤ n + l then 1 else 0) * w ^ l) := fun l => by
    have : (0 : ℝ) ≤ (if 3 ≤ n + l then 1 else 0) := by split_ifs <;> norm_num
    positivity
  have key : (‖(f3Series lam).changeOrigin x n‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (cL * (Fser n w / n.factorial)) := by
    calc (‖(f3Series lam).changeOrigin x n‖₊ : ℝ≥0∞)
        ≤ ((∑' σ : Σ l : ℕ, { s : Finset (Fin (n + l)) // s.card = l },
            ‖f3Series lam (n + σ.1)‖₊ * ‖x‖₊ ^ σ.1 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr h1
      _ = ∑' σ : Σ l : ℕ, { s : Finset (Fin (n + l)) // s.card = l },
            ((‖f3Series lam (n + σ.1)‖₊ * ‖x‖₊ ^ σ.1 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_tsum hsum
      _ ≤ ∑' σ : Σ l : ℕ, { s : Finset (Fin (n + l)) // s.card = l },
            ENNReal.ofReal (cL * ((if 3 ≤ n + σ.1 then 1 else 0) * w ^ σ.1)) := by
          refine tsum_le_tsum fun σ => ?_
          rw [← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          push_cast
          rw [norm_f3Series, Real.norm_eq_abs]
          have ha := norm_a3_le hc (n + σ.1)
          have hxl : |x| ^ σ.1 ≤ w ^ σ.1 := pow_le_pow_left₀ (abs_nonneg x) hx _
          have hi : (0 : ℝ) ≤ (if 3 ≤ n + σ.1 then 1 else 0) := by split_ifs <;> norm_num
          calc ‖a3 lam (n + σ.1)‖ * |x| ^ σ.1 ≤ (cL * (if 3 ≤ n + σ.1 then 1 else 0)) * w ^ σ.1 :=
                mul_le_mul ha hxl (by positivity) (by positivity)
            _ = cL * ((if 3 ≤ n + σ.1 then 1 else 0) * w ^ σ.1) := by ring
      _ = ∑' l : ℕ, ∑' _s : { s : Finset (Fin (n + l)) // s.card = l },
            ENNReal.ofReal (cL * ((if 3 ≤ n + l then 1 else 0) * w ^ l)) := tsum_sigma' _
      _ = ∑' l : ℕ, ENNReal.ofReal (cL * (((n + l).choose l : ℝ) * (if 3 ≤ n + l then 1 else 0) * w ^ l)) := by
          congr 1; funext l
          rw [tsum_fintype, sum_const, card_univ, Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul,
            show cL * (((n + l).choose l : ℝ) * (if 3 ≤ n + l then 1 else 0) * w ^ l) =
              ((n + l).choose l : ℝ) * (cL * ((if 3 ≤ n + l then 1 else 0) * w ^ l)) by ring,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (∑' l : ℕ, cL * (((n + l).choose l : ℝ) * (if 3 ≤ n + l then 1 else 0) * w ^ l)) :=
          (ENNReal.ofReal_tsum_of_nonneg hG0 hF.summable).symm
      _ = ENNReal.ofReal (cL * (Fser n w / n.factorial)) := by rw [hF.tsum_eq]
  have hR : 0 ≤ cL * (Fser n w / n.factorial) := by
    have := hF.nonneg hG0
    exact this
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_le_ofReal_iff hR] at key
  exact key

/-- **[IM] (diff1), (diff2) for one edge**: `|∂^n f₃(λ, x)| ≤ c_L Fser n w` for `|x| ≤ w < 1`, `n ≥ 1`. -/
theorem f3_iteratedDeriv_le {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {cL : ℝ}
    (hc : ∀ k, 3 ≤ k → ‖taylorCoeff k lam‖ ≤ cL) (hcL : 0 ≤ cL) {w x : ℝ} (hw1 : w < 1) (hx : |x| ≤ w)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖iteratedDeriv n (fun s : ℝ => f3 lam s) x‖ ≤ cL * Fser n w := by
  have hp := f3Series_hasFPowerSeriesOnBall hl0 hl1 hc hcL
  have hxn : ‖x‖₊ < 1 := by rw [← NNReal.coe_lt_coe]; simp only [coe_nnNorm, Real.norm_eq_abs]; push_cast; linarith
  have hq := hp.changeOrigin (y := x) (by exact_mod_cast hxn)
  rw [zero_add] at hq
  have hfs := hq.factorial_smul 1 n
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hfs]
  have hop : ‖(f3Series lam).changeOrigin x n (fun _ => (1 : ℝ))‖ ≤ ‖(f3Series lam).changeOrigin x n‖ := by
    have := ((f3Series lam).changeOrigin x n).le_opNorm (fun _ => (1 : ℝ))
    simp only [norm_one, prod_const_one, mul_one] at this
    exact this
  have hco := norm_f3Series_changeOrigin_le hc hcL hw1 hx n hn
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  calc ‖n.factorial • (f3Series lam).changeOrigin x n (fun _ => (1 : ℝ))‖
      ≤ n.factorial * ‖(f3Series lam).changeOrigin x n (fun _ => (1 : ℝ))‖ := norm_nsmul_le
    _ ≤ n.factorial * (cL * (Fser n w / n.factorial)) :=
        mul_le_mul_of_nonneg_left (hop.trans hco) hfac.le
    _ = cL * Fser n w := by field_simp

end MainAux

end RegularSampling.IM
