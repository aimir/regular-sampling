/-
  [IM] Lemma `applydaughter` (§3), from the daughter theorem and Lemma `Deltabound` (layer L5). With `τ = Λm`,
  `X̂` the Gaussian with density `∝ e^{−τ|φ|²/2}` truncated to `U_m(ρ)` (a product measure, `truncGauss_facts`), and
  `g(φ) = R(Tφ)`:
  * `deltabound` (`DeltaBound.lean`) bounds `Δ̂_t(g)` by `‖T‖_∞^{t−1} ‖T‖₁ (2ρ)^t/(t−1)! · max_{u₁} Σ_{u₂,…} sup |∂^t R|`;
  * `rfull_derivs` ([IM] (diff1), (diff2) with `ckbound`) bounds the derivative sums by `MR t (Kρ)`;
  * `alpha_check` (arithmetic; notes/im_explicit.md, Lemma AD) verifies (alphaneed) with `α = m^{−σ/2+4ε}`,
    `s = r₁`, and `(1 + K)^m = 1 + O(m^{−p})`;
  * `daughterthm` then gives `E e^{g(X̂)} = (1 + K)^m exp(Σ_{r≤r₁} κ_r(g(X̂))/r!)`.
-/
import RegularSampling.Analysis.IMProof.InboxDefs
import RegularSampling.Analysis.IMProof.DeltaBound
import RegularSampling.Analysis.IMProof.Asymp
import RegularSampling.Analysis.IMProof.F3Deriv

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MeasureTheory DaughterAux

variable {m : ℕ}

/-- The truncated Gaussian on `[−ρ, ρ]` with density `∝ e^{−τx²/2}`: the law of each component of `X̂`. -/
noncomputable def truncGauss (τ ρ : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc (-ρ) ρ)).withDensity fun x =>
    ENNReal.ofReal (Real.exp (-(τ * x ^ 2) / 2) / ∫ t in Set.Icc (-ρ) ρ, Real.exp (-(τ * t ^ 2) / 2))

/-- [IM] (diff1), (diff2) with `ckbound` (`|c_ℓ(λ_jk)| ≤ 25 e^{6C} Λ`): the bound on
`max_{u₁} Σ_{u₂,…,u_t} sup_{|θ_j| ≤ X} |∂^t R/∂θ_{u₁} ⋯ ∂θ_{u_t}|` (the term `a` bounds the linear part `i δ_{u₁}`). -/
noncomputable def MR (m : ℕ) (a C Λ X : ℝ) (t : ℕ) : ℝ :=
  (if t = 1 then a else 0) + m * 2 ^ (t - 1) * (25 * Real.exp (6 * C) * Λ) * Fser t (2 * X)

/-- `U₀ = {θ : |θ_j| < 1/4}`, on which `R` is smooth. -/
def U0 (m : ℕ) : Set (Fin m → ℝ) := {θ | ∀ j, |θ j| < 1 / 4}

/-- `∫_{U(ρ)} e^{−τ|x|²/2} = (∫_{−ρ}^{ρ} e^{−τt²/2})^m > 0`. -/
theorem integral_cube_gwt_pos (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : 0 < ∫ x in cube m ρ, gwt τ x := by
  have hec : Continuous fun x : ℝ => Real.exp (-(τ * x ^ 2) / 2) := by fun_prop
  have hZ : 0 < ∫ t in Set.Icc (-ρ) ρ, Real.exp (-(τ * t ^ 2) / 2) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hec.intervalIntegrable _ _) (fun x _ => Real.exp_pos _)
      (by linarith)
  have hgwt : ∀ x : Fin m → ℝ, gwt τ x = ∏ j, Real.exp (-(τ * x j ^ 2) / 2) := fun x => by
    unfold gwt
    rw [← Real.exp_sum]
    congr 1
    rw [← sum_div, sum_neg_distrib, mul_sum]
  have hcube : volume.restrict (cube m ρ) = Measure.pi fun _ => volume.restrict (Set.Icc (-ρ) ρ) := by
    rw [volume_pi]; exact Measure.restrict_pi_pi _ _
  rw [hcube]
  simp only [hgwt]
  rw [integral_fintype_prod_eq_prod (f := fun _ x => Real.exp (-(τ * x ^ 2) / 2)), prod_const]
  exact pow_pos hZ _

/-! ### Arithmetic for `alpha_check` -/

theorem fser_one_le {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 4) : Fser 1 w ≤ 6 * w ^ 2 := by
  unfold Fser
  simp only [↓reduceIte]
  have hw : 0 < 1 - w := by linarith
  have e : 1 / (1 - w) ^ 2 - 1 - 2 * w = (3 * w ^ 2 - 2 * w ^ 3) / (1 - w) ^ 2 := by field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg w, mul_nonneg h0 (sq_nonneg w)]

theorem fser_one_nonneg {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 4) : 0 ≤ Fser 1 w := by
  unfold Fser
  simp only [↓reduceIte]
  have hw : 0 < 1 - w := by linarith
  have e : 1 / (1 - w) ^ 2 - 1 - 2 * w = (3 * w ^ 2 - 2 * w ^ 3) / (1 - w) ^ 2 := by field_simp; ring
  rw [e]
  exact div_nonneg (by nlinarith [mul_nonneg h0 (sq_nonneg w)]) (by positivity)

theorem fser_two_le {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 4) : Fser 2 w ≤ 15 * w := by
  unfold Fser
  simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
  have hw : 0 < 1 - w := by linarith
  have e : 2 / (1 - w) ^ 3 - 2 = 2 * (3 * w - 3 * w ^ 2 + w ^ 3) / (1 - w) ^ 3 := by field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  have h3 : (27 : ℝ) / 64 ≤ (1 - w) ^ 3 := by
    have : (3 : ℝ) / 4 ≤ 1 - w := by linarith
    calc (27 : ℝ) / 64 = (3 / 4) ^ 3 := by norm_num
      _ ≤ (1 - w) ^ 3 := pow_le_pow_left₀ (by norm_num) this 3
  nlinarith [mul_le_mul_of_nonneg_left h3 h0, sq_nonneg w, mul_nonneg h0 (sq_nonneg w)]

theorem fser_two_nonneg {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 4) : 0 ≤ Fser 2 w := by
  unfold Fser
  simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
  have hw : 0 < 1 - w := by linarith
  have : (1 - w) ^ 3 ≤ 1 := pow_le_one₀ hw.le (by linarith)
  rw [sub_nonneg, le_div_iff₀ (by positivity)]
  linarith

theorem fser_ge3 {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 4) {t : ℕ} (ht : 3 ≤ t) :
    0 ≤ Fser t w ∧ Fser t w ≤ t.factorial * 2 ^ (t + 1) := by
  unfold Fser
  simp only [show t ≠ 1 by omega, show t ≠ 2 by omega, ↓reduceIte]
  have hw : 1 / 2 ≤ 1 - w := by linarith
  have hp : (1 / 2 : ℝ) ^ (t + 1) ≤ (1 - w) ^ (t + 1) := pow_le_pow_left₀ (by norm_num) hw _
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have : (t.factorial : ℝ) = t.factorial * 2 ^ (t + 1) * (1 / 2) ^ (t + 1) := by
    rw [mul_assoc, ← mul_pow]; norm_num
  calc (t.factorial : ℝ) = t.factorial * 2 ^ (t + 1) * (1 / 2) ^ (t + 1) := this
    _ ≤ t.factorial * 2 ^ (t + 1) * (1 - w) ^ (t + 1) := by gcongr

/-- `‖(1 + z)^n − 1‖ ≤ (1 + ‖z‖)^n − 1`. -/
theorem norm_one_add_pow_sub_one_le (z : ℂ) (n : ℕ) : ‖(1 + z) ^ n - 1‖ ≤ (1 + ‖z‖) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (1 + z) ^ (n + 1) - 1 = ((1 + z) ^ n - 1) * (1 + z) + z := by ring
    rw [e]
    calc ‖((1 + z) ^ n - 1) * (1 + z) + z‖ ≤ ‖(1 + z) ^ n - 1‖ * (1 + ‖z‖) + ‖z‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
          gcongr
          exact (norm_add_le _ _).trans (by rw [norm_one])
      _ ≤ ((1 + ‖z‖) ^ n - 1) * (1 + ‖z‖) + ‖z‖ := by gcongr
      _ = (1 + ‖z‖) ^ (n + 1) - 1 := by ring

/-- The (alphaneed) sum, for `0 ≤ w ≤ 1/192`, `0 ≤ α ≤ 1/100` and `Δ̂_t = w^t/(t−1)! · MR_t`:
`Σ_{t=u}^{n} C(t−1,u−1) e^{3αt/2} 2^u Δ̂_t ≤ 12aw + 2·10⁶ L w³` (crudely, the weight is `≤ 12^t`). -/
theorem alpha_sum_le {n u : ℕ} (hu : 1 ≤ u) {a L w α : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1 / 192) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 100) (Dh : ℕ → ℝ)
    (hDh : ∀ t, 1 ≤ t → Dh t = w ^ t / (t - 1).factorial * ((if t = 1 then a else 0) + L * 2 ^ (t - 1) * Fser t w)) :
    ∑ t ∈ Icc u n, ((t - 1).choose (u - 1) : ℝ) * Real.exp (3 * α * t / 2) * 2 ^ u * Dh t ≤
      12 * a * w + 2000000 * L * w ^ 3 := by
  have hw4 : w ≤ 1 / 4 := by linarith
  -- bounds on `Δ̂_t`
  have hD1 : Dh 1 ≤ a * w + 6 * L * w ^ 3 := by
    rw [hDh 1 le_rfl]
    simp only [↓reduceIte, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, pow_zero, mul_one]
    have := fser_one_le hw0 hw4
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hL hw0)]
  have hD2 : Dh 2 ≤ 30 * L * w ^ 3 := by
    rw [hDh 2 (by norm_num)]
    simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, zero_add, show 2 - 1 = 1 from rfl, Nat.factorial_one,
      Nat.cast_one, div_one, pow_one]
    have := fser_two_le hw0 hw4
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg (mul_nonneg hL (sq_nonneg w)) (by norm_num : (0 : ℝ) ≤ 2))]
  have hD3 : ∀ t, 3 ≤ t → Dh t ≤ L * t * (4 * w) ^ t := fun t ht => by
    rw [hDh t (by omega)]
    simp only [show t ≠ 1 by omega, ↓reduceIte, zero_add]
    obtain ⟨_, hF⟩ := fser_ge3 hw0 hw4 ht
    have hfac : (t.factorial : ℝ) = t * (t - 1).factorial := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : t ≠ 0)).symm
    have hpos : (0 : ℝ) < (t - 1).factorial := by positivity
    calc w ^ t / (t - 1).factorial * (L * 2 ^ (t - 1) * Fser t w)
        ≤ w ^ t / (t - 1).factorial * (L * 2 ^ (t - 1) * (t.factorial * 2 ^ (t + 1))) := by gcongr
      _ = L * t * (4 * w) ^ t := by
          have h4 : (4 : ℝ) ^ t = 2 ^ (t - 1) * 2 ^ (t + 1) := by
            rw [← pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; omega
          rw [hfac, mul_pow, h4]
          field_simp
  have hD0 : ∀ t, 1 ≤ t → 0 ≤ Dh t := fun t ht => by
    rw [hDh t ht]
    refine mul_nonneg (by positivity) (add_nonneg (by split_ifs <;> linarith) (mul_nonneg (by positivity) ?_))
    rcases Nat.lt_or_ge t 3 with h | h
    · interval_cases t
      · exact fser_one_nonneg hw0 hw4
      · exact fser_two_nonneg hw0 hw4
    · exact (fser_ge3 hw0 hw4 h).1
  -- the weights
  have hweight : ∀ t ∈ Icc u n, ((t - 1).choose (u - 1) : ℝ) * Real.exp (3 * α * t / 2) * 2 ^ u ≤ 12 ^ t := fun t ht => by
    have hut : u ≤ t := (mem_Icc.mp ht).1
    have h1 : ((t - 1).choose (u - 1) : ℝ) ≤ 2 ^ t := by
      have := Nat.choose_le_two_pow (t - 1) (u - 1)
      calc ((t - 1).choose (u - 1) : ℝ) ≤ 2 ^ (t - 1) := by exact_mod_cast this
        _ ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : Real.exp (3 * α * t / 2) ≤ 3 ^ t := by
      calc Real.exp (3 * α * t / 2) ≤ Real.exp (t * 1) :=
            Real.exp_le_exp.mpr (by nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
        _ = Real.exp 1 ^ t := by rw [Real.exp_one_pow, mul_one]
        _ ≤ 3 ^ t := pow_le_pow_left₀ (Real.exp_pos 1).le
            (by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith) t
    have h3 : (2 : ℝ) ^ u ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) hut
    calc ((t - 1).choose (u - 1) : ℝ) * Real.exp (3 * α * t / 2) * 2 ^ u ≤ 2 ^ t * 3 ^ t * 2 ^ t := by
          gcongr
      _ = 12 ^ t := by rw [← mul_pow, ← mul_pow]; norm_num
  have hstep1 : ∑ t ∈ Icc u n, ((t - 1).choose (u - 1) : ℝ) * Real.exp (3 * α * t / 2) * 2 ^ u * Dh t ≤
      ∑ t ∈ Icc u n, 12 ^ t * Dh t :=
    sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hweight t ht) (hD0 t (hu.trans (mem_Icc.mp ht).1))
  have hsub : Icc u n ⊆ insert 1 (insert 2 (Icc 3 n)) := fun t ht => by
    simp only [mem_insert, mem_Icc] at ht ⊢; omega
  have hnn : ∀ t ∈ insert 1 (insert 2 (Icc 3 n)), t ∉ Icc u n → 0 ≤ (12 : ℝ) ^ t * Dh t := fun t ht _ => by
    have : 1 ≤ t := by simp only [mem_insert, mem_Icc] at ht; omega
    exact mul_nonneg (by positivity) (hD0 t this)
  have hstep2 := sum_le_sum_of_subset_of_nonneg hsub hnn
  rw [sum_insert (by simp), sum_insert (by simp)] at hstep2
  -- the tail `t ≥ 3`
  have hq : 96 * w ≤ 1 / 2 := by linarith
  have htail : ∑ t ∈ Icc 3 n, (12 : ℝ) ^ t * Dh t ≤ 2 * L * (96 * w) ^ 3 := by
    have h1 : ∀ t ∈ Icc 3 n, (12 : ℝ) ^ t * Dh t ≤ L * (96 * w) ^ t := fun t ht => by
      have ht3 : 3 ≤ t := (mem_Icc.mp ht).1
      have htp : (t : ℝ) ≤ 2 ^ t := by exact_mod_cast Nat.lt_two_pow_self.le
      calc (12 : ℝ) ^ t * Dh t ≤ 12 ^ t * (L * t * (4 * w) ^ t) := mul_le_mul_of_nonneg_left (hD3 t ht3) (by positivity)
        _ ≤ 12 ^ t * (L * 2 ^ t * (4 * w) ^ t) := by gcongr
        _ = L * (96 * w) ^ t := by
            rw [show (96 : ℝ) * w = 24 * (4 * w) by ring, mul_pow (24 : ℝ) (4 * w),
              show (24 : ℝ) ^ t = 12 ^ t * 2 ^ t by rw [← mul_pow]; norm_num]
            ring
    calc ∑ t ∈ Icc 3 n, (12 : ℝ) ^ t * Dh t ≤ ∑ t ∈ Icc 3 n, L * (96 * w) ^ t := sum_le_sum h1
      _ = L * ∑ t ∈ Ico 3 (n + 1), (96 * w) ^ t := by rw [← mul_sum, Finset.Ico_add_one_right_eq_Icc]
      _ ≤ L * ((96 * w) ^ 3 / (1 - 96 * w)) :=
          mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by positivity) (by linarith)) hL
      _ ≤ L * (2 * (96 * w) ^ 3) := by
          gcongr
          rw [div_le_iff₀ (by linarith)]
          nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 96 * w) 3]
      _ = 2 * L * (96 * w) ^ 3 := by ring
  calc _ ≤ ∑ t ∈ Icc u n, (12 : ℝ) ^ t * Dh t := hstep1
    _ ≤ 12 ^ 1 * Dh 1 + (12 ^ 2 * Dh 2 + ∑ t ∈ Icc 3 n, (12 : ℝ) ^ t * Dh t) := hstep2
    _ ≤ 12 * (a * w + 6 * L * w ^ 3) + (144 * (30 * L * w ^ 3) + 2 * L * (96 * w) ^ 3) := by
        norm_num; gcongr
    _ ≤ 12 * a * w + 2000000 * L * w ^ 3 := by nlinarith [mul_nonneg hL (pow_nonneg hw0 3)]

/-! ### Leaves -/

/-- `X̂` has independent components: `truncGauss` is a probability measure carried by `[−ρ, ρ]`, and `Ehat` is the
integral against the product measure. -/
theorem truncGauss_facts {τ ρ : ℝ} (_hτ : 0 < τ) (hρ : 0 < ρ) :
    IsProbabilityMeasure (truncGauss τ ρ) ∧ truncGauss τ ρ (Set.Icc (-ρ) ρ)ᶜ = 0 ∧
      ∀ h : (Fin m → ℝ) → ℂ, Ehat τ ρ h = ∫ x, h x ∂(Measure.pi fun _ => truncGauss τ ρ) := by
  have hec : Continuous fun x : ℝ => Real.exp (-(τ * x ^ 2) / 2) := by fun_prop
  set Z := ∫ t in Set.Icc (-ρ) ρ, Real.exp (-(τ * t ^ 2) / 2) with hZdef
  have hZ : 0 < Z := by
    rw [hZdef, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hec.intervalIntegrable _ _) (fun x _ => Real.exp_pos _)
      (by linarith)
  set ν : Measure ℝ := volume.restrict (Set.Icc (-ρ) ρ) with hν
  have hdens : truncGauss τ ρ = ν.withDensity fun x => ENNReal.ofReal (Real.exp (-(τ * x ^ 2) / 2) / Z) := rfl
  have hint : Integrable (fun x => Real.exp (-(τ * x ^ 2) / 2) / Z) ν :=
    (hec.div_const Z).integrableOn_Icc
  have hmass : ∀ s, MeasurableSet s → truncGauss τ ρ s =
      ENNReal.ofReal (∫ x in s, Real.exp (-(τ * x ^ 2) / 2) / Z ∂ν) := fun s hs => by
    rw [hdens, withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal hint.restrict
      (Filter.Eventually.of_forall fun x => by positivity)]
  have hprob : IsProbabilityMeasure (truncGauss τ ρ) := by
    constructor
    rw [hmass _ MeasurableSet.univ, Measure.restrict_univ, hν, integral_div, ← hZdef, div_self hZ.ne',
      ENNReal.ofReal_one]
  refine ⟨hprob, ?_, fun h => ?_⟩
  · rw [hmass _ measurableSet_Icc.compl, hν, Measure.restrict_restrict measurableSet_Icc.compl,
      Set.compl_inter_self, Measure.restrict_empty, integral_zero_measure, ENNReal.ofReal_zero]
  have hgwt : ∀ x : Fin m → ℝ, gwt τ x = ∏ j, Real.exp (-(τ * x j ^ 2) / 2) := fun x => by
    unfold gwt
    rw [← Real.exp_sum]
    congr 1
    rw [← sum_div, sum_neg_distrib, mul_sum]
  have hcube : volume.restrict (cube m ρ) = Measure.pi fun _ => ν := by
    rw [volume_pi]; exact Measure.restrict_pi_pi _ _
  -- the product of the one-dimensional laws
  have hpi : (Measure.pi fun _ : Fin m => truncGauss τ ρ) =
      (volume.restrict (cube m ρ)).withDensity fun x => ENNReal.ofReal (gwt τ x / Z ^ m) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), hcube, Measure.restrict_pi_pi]
    have hint' : Integrable (fun x : Fin m → ℝ => gwt τ x / Z ^ m) (Measure.pi fun i => ν.restrict (s i)) := by
      have : (fun x : Fin m → ℝ => gwt τ x / Z ^ m) = fun x => ∏ j, Real.exp (-(τ * x j ^ 2) / 2) / Z := by
        funext x; rw [hgwt, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
      rw [this]
      exact Integrable.fintype_prod (f := fun _ x => Real.exp (-(τ * x ^ 2) / 2) / Z) fun _ => hint.restrict
    rw [← ofReal_integral_eq_lintegral_ofReal hint'
      (Filter.Eventually.of_forall fun x => div_nonneg (Real.exp_pos _).le (pow_pos hZ m).le)]
    have : (fun x : Fin m → ℝ => gwt τ x / Z ^ m) = fun x => ∏ j, Real.exp (-(τ * x j ^ 2) / 2) / Z := by
      funext x; rw [hgwt, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [this, integral_fintype_prod_eq_prod (f := fun _ x => Real.exp (-(τ * x ^ 2) / 2) / Z),
      ENNReal.ofReal_prod_of_nonneg (fun j _ => integral_nonneg fun x => by positivity)]
    exact prod_congr rfl fun j _ => (hmass (s j) (hs j)).symm
  -- `Ehat` as an integral against the product measure
  have hZm : ∫ x in cube m ρ, gwt τ x = Z ^ m := by
    rw [hcube]
    simp only [hgwt]
    rw [integral_fintype_prod_eq_prod (f := fun _ x => Real.exp (-(τ * x ^ 2) / 2)), prod_const, card_univ,
      Fintype.card_fin]
  rw [hpi]
  have hnn : ∀ x : Fin m → ℝ, 0 ≤ gwt τ x / Z ^ m := fun x => by unfold gwt; positivity
  change Ehat τ ρ h = ∫ x, h x ∂(volume.restrict (cube m ρ)).withDensity fun x =>
    ((Real.toNNReal (gwt τ x / Z ^ m) : NNReal) : ENNReal)
  have hmeas : Measurable fun x : Fin m → ℝ => gwt τ x / Z ^ m := by unfold gwt; fun_prop
  rw [integral_withDensity_eq_integral_smul hmeas.real_toNNReal]
  unfold Ehat
  rw [hZm]
  have hZm' : ((Z ^ m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hZ m).ne'
  rw [div_eq_iff hZm', ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (hnn x), Complex.real_smul]
  push_cast
  field_simp

/-! ### Derivatives of `R` -/

/-- `∂^n (H ∘ E)(θ)(v) = (Π_i E v_i) H^{(n)}(E θ)` for a linear form `E` and `H` smooth on an open set around
`E θ`. -/
theorem iteratedFDeriv_comp_form_apply {H : ℝ → ℂ} {S : Set ℝ} (hS : IsOpen S)
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) H S) (E : (Fin m → ℝ) →L[ℝ] ℝ) {θ : Fin m → ℝ} (hθ : E θ ∈ S) (n : ℕ)
    (v : Fin n → (Fin m → ℝ)) :
    iteratedFDeriv ℝ n (fun φ => H (E φ)) θ v = (∏ i, E (v i)) • iteratedDeriv n H (E θ) := by
  have hS' : IsOpen (E ⁻¹' S) := hS.preimage E.continuous
  have h1 := E.iteratedFDerivWithin_comp_right hH hS.uniqueDiffOn hS'.uniqueDiffOn hθ (i := n)
    (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen n hS' (show θ ∈ E ⁻¹' S from hθ),
    iteratedFDerivWithin_of_isOpen n hS hθ] at h1
  change iteratedFDeriv ℝ n (H ∘ E) θ v = _
  rw [h1, ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]

theorem iteratedDeriv_I_mul (n : ℕ) (x : ℝ) :
    iteratedDeriv (n + 1) (fun s : ℝ => Complex.I * s) x = if n = 0 then Complex.I else 0 := by
  have hd : deriv (fun s : ℝ => Complex.I * s) = fun _ => Complex.I := by
    funext s
    have := ((hasDerivAt_id s).ofReal_comp).const_mul Complex.I
    simpa using this.deriv
  rw [iteratedDeriv_succ', hd, iteratedDeriv_const]

/-- Summing over `u` with `u 0 = u₁` is summing over the tail. -/
theorem sum_filter_head {M : Type*} [AddCommMonoid M] {t : ℕ} (u₁ : Fin m) (F : (Fin (t + 1) → Fin m) → M) :
    ∑ u ∈ univ.filter (fun u : Fin (t + 1) → Fin m => u 0 = u₁), F u =
      ∑ w : Fin t → Fin m, F (Fin.cons u₁ w : Fin (t + 1) → Fin m) := by
  refine Finset.sum_bij' (fun u _ => Fin.tail u) (fun w _ => (Fin.cons u₁ w : Fin (t + 1) → Fin m))
    (fun u _ => mem_univ _) (fun w _ => by simp) (fun u hu => ?_) (fun w _ => Fin.tail_cons _ _) (fun u hu => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hu
    rw [← hu]; exact Fin.cons_self_tail u
  · simp only [mem_filter, mem_univ, true_and] at hu
    rw [← hu, Fin.cons_self_tail]

/-- The number of edges at a vertex is at most `m` (edges are pairs `j < k`). -/
theorem edges_deg_le (G : Host m) (v : Fin m) :
    ∑ q ∈ FourierAux.edges G, ((if q.1 = v then (1 : ℝ) else 0) + (if q.2 = v then 1 else 0)) ≤ m := by
  have hpt : ∀ q ∈ FourierAux.edges G, ((if q.1 = v then (1 : ℝ) else 0) + (if q.2 = v then 1 else 0)) =
      if q.1 = v ∨ q.2 = v then 1 else 0 := fun q hq => by
    have hlt := (FourierAux.mem_edges.mp hq).1
    by_cases h1 : q.1 = v <;> by_cases h2 : q.2 = v
    · exact absurd (h1.trans h2.symm) hlt.ne
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [sum_congr rfl hpt, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hinj : Set.InjOn (fun q : Fin m × Fin m => if q.1 = v then q.2 else q.1)
      ↑((FourierAux.edges G).filter fun q => q.1 = v ∨ q.2 = v) := by
    intro q hq q' hq' heq
    rw [Finset.mem_coe, Finset.mem_filter] at hq hq'
    have hlt := (FourierAux.mem_edges.mp hq.1).1
    have hlt' := (FourierAux.mem_edges.mp hq'.1).1
    simp only at heq
    by_cases h1 : q.1 = v <;> by_cases h1' : q'.1 = v <;> simp only [h1, h1', ↓reduceIte] at heq
    · exact Prod.ext (h1.trans h1'.symm) heq
    · have h2' : q'.2 = v := hq'.2.resolve_left h1'
      have : q'.1 < q'.1 := calc
        q'.1 < q'.2 := hlt'
        _ = q.1 := h2'.trans h1.symm
        _ < q.2 := hlt
        _ = q'.1 := heq
      exact absurd this (lt_irrefl _)
    · have h2 : q.2 = v := hq.2.resolve_left h1
      have : q.1 < q.1 := calc
        q.1 < q.2 := hlt
        _ = q'.1 := h2.trans h1'.symm
        _ < q'.2 := hlt'
        _ = q.1 := heq.symm
      exact absurd this (lt_irrefl _)
    · have h2 : q.2 = v := hq.2.resolve_left h1
      have h2' : q'.2 = v := hq'.2.resolve_left h1'
      exact Prod.ext heq (h2.trans h2'.symm)
  have hcard : ((FourierAux.edges G).filter fun q => q.1 = v ∨ q.2 = v).card ≤ (univ : Finset (Fin m)).card :=
    card_le_card_of_injOn _ (fun q _ => mem_coe.mpr (mem_univ _)) hinj
  rw [card_univ, Fintype.card_fin] at hcard
  exact_mod_cast hcard

/-- **[IM] (diff1), (diff2)** with `ckbound`: for `m ≥ m₀`, `R` is smooth on `U₀`, and on `|θ_j| ≤ X ≤ 1/8` its
partial derivatives obey `max_{u₁} Σ_{u₂,…,u_t} |∂^t R| ≤ MR t X`. -/
theorem rfull_derivs (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      ContDiffOn ℝ (⊤ : ℕ∞) (Rfull G y β) (U0 m) ∧
        ∀ X : ℝ, 0 ≤ X → X ≤ 1 / 8 → ∀ t : ℕ, ∃ dB : (Fin (t + 1) → Fin m) → ℝ,
          (∀ u θ, (∀ j, |θ j| ≤ X) → ‖pderiv (Rfull G y β) θ u‖ ≤ dB u) ∧
            (∀ u (π : Equiv.Perm (Fin (t + 1))), dB (u ∘ π) = dB u) ∧
            ∀ u₁, ∑ u ∈ univ.filter (fun u : Fin (t + 1) → Fin m => u 0 = u₁), dB u ≤
              MR m a C (bigLambda G y) X (t + 1) := by
  obtain ⟨m₂, hpb⟩ := param_bounds a b σ B C hσ0 hB hC
  refine ⟨max m₂ 1, fun m hm G y β hcore => ?_⟩
  have hmpos : 0 < m := by omega
  obtain ⟨-, -, hc⟩ := hpb m (le_of_max_le_left hm) G y β hcore
  have hΛ := bigLambda_pos_of_core hcore hB hmpos
  set cL := 25 * Real.exp (6 * C) * bigLambda G y with hcL
  have hcL0 : 0 ≤ cL := by positivity
  have hc3 : ∀ q : Fin m × Fin m, ∀ k, 3 ≤ k → ‖taylorCoeff k (lam β q.1 q.2)‖ ≤ cL := fun q k hk =>
    hc k (by omega) q.1 q.2
  -- `R = I·D + Σ_q H_q ∘ E_q`
  set D : (Fin m → ℝ) →L[ℝ] ℝ := ∑ j, delta G y β j • (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ)
    with hD
  set E : Fin m × Fin m → (Fin m → ℝ) →L[ℝ] ℝ := fun q =>
    (ContinuousLinearMap.proj q.1 : (Fin m → ℝ) →L[ℝ] ℝ) + ContinuousLinearMap.proj q.2 with hE
  have hDapp : ∀ θ, D θ = ∑ j, delta G y β j * θ j := fun θ => by simp [hD]
  have hEapp : ∀ q θ, E q θ = θ q.1 + θ q.2 := fun q θ => by simp [hE]
  set H : Fin m × Fin m → ℝ → ℂ := fun q s => f3 (lam β q.1 q.2) s with hH
  have hRdec : Rfull G y β = fun θ => (fun s : ℝ => Complex.I * s) (D θ) +
      ∑ q ∈ FourierAux.edges G, H q (E q θ) := by
    funext θ
    simp only [Rfull, hDapp, hEapp, hH]
    push_cast
    rfl
  have hHan : ∀ q x, |x| < 1 → AnalyticAt ℝ (H q) x := fun q x hx =>
    f3_analyticAt (lam_mem β q.1 q.2).1 (lam_mem β q.1 q.2).2 (hc3 q) hcL0 hx
  have hHon : ∀ q, ContDiffOn ℝ (⊤ : ℕ∞) (H q) (Metric.ball 0 1) := fun q x hx =>
    (hHan q x (by simpa [Real.dist_eq] using hx)).contDiffAt.contDiffWithinAt
  have hIc : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Complex.I * s) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have hEball : ∀ q θ, (∀ j, |θ j| < 1 / 2) → E q θ ∈ Metric.ball (0 : ℝ) 1 := fun q θ hθ => by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, hEapp]
    exact (abs_add_le _ _).trans_lt (by linarith [hθ q.1, hθ q.2])
  have hlin : ∀ (n : ℕ∞) θ, ContDiffAt ℝ n (fun θ => (fun s : ℝ => Complex.I * s) (D θ)) θ := fun n θ =>
    ((hIc.of_le (by exact_mod_cast le_top)).comp (D.contDiff.of_le le_top)).contDiffAt
  have hedge : ∀ (n : ℕ∞) θ, (∀ j, |θ j| < 1 / 2) → ∀ q, ContDiffAt ℝ n (fun θ => H q (E q θ)) θ :=
    fun n θ hθ q => by
      have h1 : |E q θ| < 1 := by simpa [Real.dist_eq] using hEball q θ hθ
      exact (hHan q _ h1).contDiffAt.comp θ ((E q).contDiff.of_le le_top).contDiffAt
  have hiter : ∀ (n : ℕ) θ, (∀ j, |θ j| < 1 / 2) → ∀ v : Fin n → (Fin m → ℝ),
      iteratedFDeriv ℝ n (Rfull G y β) θ v =
        (∏ i, D (v i)) • iteratedDeriv n (fun s : ℝ => Complex.I * s) (D θ) +
          ∑ q ∈ FourierAux.edges G, (∏ i, E q (v i)) • iteratedDeriv n (H q) (E q θ) := fun n θ hθ v => by
    rw [hRdec, fun_iteratedFDeriv_add_apply (hlin n θ) (ContDiffAt.sum fun q _ => hedge n θ hθ q),
      iteratedFDeriv_fun_sum_apply (fun q _ => hedge n θ hθ q), ContinuousMultilinearMap.add_apply, sum_apply]
    congr 1
    · exact iteratedFDeriv_comp_form_apply isOpen_univ hIc.contDiffOn D (Set.mem_univ _) n v
    · exact sum_congr rfl fun q _ =>
        iteratedFDeriv_comp_form_apply Metric.isOpen_ball (hHon q) (E q) (hEball q θ hθ) n v
  refine ⟨fun θ hθ => ?_, fun X hX0 hX1 t => ?_⟩
  · have hθ' : ∀ j, |θ j| < 1 / 2 := fun j => (hθ j).trans (by norm_num)
    rw [hRdec]
    exact ((hlin _ θ).add (ContDiffAt.sum fun q _ => hedge _ θ hθ' q)).contDiffWithinAt
  set F := Fser (t + 1) (2 * X) with hF
  have hF0 : 0 ≤ F := by
    have hs := fser_hasSum (t := t + 1) (by omega) (by linarith) (by linarith : 2 * X < 1)
    have h0 := hs.nonneg fun l => by
      have : (0 : ℝ) ≤ (if 3 ≤ t + 1 + l then 1 else 0) := by split_ifs <;> norm_num
      positivity
    have h1 := mul_nonneg h0 (Nat.cast_nonneg (t + 1).factorial)
    rwa [div_mul_cancel₀ _ (by positivity)] at h1
  set ind : Fin m × Fin m → Fin m → ℝ := fun q v => (if q.1 = v then 1 else 0) + (if q.2 = v then 1 else 0)
    with hind
  have hind0 : ∀ q v, 0 ≤ ind q v := fun q v => by simp only [hind]; split_ifs <;> norm_num
  refine ⟨fun u => (if t = 0 then a else 0) + ∑ q ∈ FourierAux.edges G, (∏ i, ind q (u i)) * (cL * F),
    fun u θ hθ => ?_, fun u π => ?_, fun u₁ => ?_⟩
  · have hθ' : ∀ j, |θ j| < 1 / 2 := fun j => (hθ j).trans_lt (by linarith)
    unfold pderiv
    rw [hiter (t + 1) θ hθ' _]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)))
    · rw [iteratedDeriv_I_mul t (D θ), norm_smul]
      split_ifs with ht
      · subst ht
        rw [Fin.prod_univ_one, hDapp, Complex.norm_I, mul_one]
        have : ∑ j, delta G y β j * (Pi.single (u 0) (1 : ℝ) : Fin m → ℝ) j = delta G y β (u 0) := by
          simp [Pi.single_apply]
        rw [this, Real.norm_eq_abs]
        exact hcore.delta_inf (u 0)
      · simp
    · rw [norm_smul]
      have hED : ∀ i, E q (Pi.single (u i) 1) = ind q (u i) := fun i => by
        simp [hEapp, hind, Pi.single_apply]
      simp only [hED]
      rw [Real.norm_eq_abs, abs_of_nonneg (prod_nonneg fun i _ => hind0 q (u i))]
      refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hind0 q (u i))
      have hx : |E q θ| ≤ 2 * X := by
        rw [hEapp]; exact (abs_add_le _ _).trans (by linarith [hθ q.1, hθ q.2])
      exact f3_iteratedDeriv_le (lam_mem β q.1 q.2).1 (lam_mem β q.1 q.2).2 (hc3 q) hcL0 (by linarith) hx
        (t + 1) (by omega)
  · simp only [Function.comp_apply]
    congr 1
    exact sum_congr rfl fun q _ => by rw [Equiv.prod_comp π (fun i => ind q (u i))]
  · rw [sum_filter_head u₁, sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, sum_comm]
    have hprod : ∀ q, ∑ w : Fin t → Fin m, (∏ i, ind q ((Fin.cons u₁ w : Fin (t + 1) → Fin m) i)) * (cL * F) =
        ind q u₁ * 2 ^ t * (cL * F) := fun q => by
      rw [← sum_mul]
      congr 1
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [← mul_sum, ← Fintype.prod_sum (fun (_ : Fin t) v => ind q v)]
      have h2 : ∑ v, ind q v = 2 := by
        simp only [hind, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]; norm_num
      rw [h2, prod_const, card_univ, Fintype.card_fin]
    simp only [hprod]
    rw [← sum_mul, ← sum_mul]
    have hdeg := edges_deg_le G u₁
    have hfirst : ((m ^ t : ℕ) : ℝ) * (if t = 0 then a else 0) = if t + 1 = 1 then a else 0 := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp
      · simp [show t ≠ 0 by omega]
    unfold MR
    rw [hfirst, show t + 1 - 1 = t by omega, ← hcL, ← hF]
    have : (∑ q ∈ FourierAux.edges G, ind q u₁) * 2 ^ t * (cL * F) ≤ (m : ℝ) * 2 ^ t * (cL * F) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdeg (by positivity)) (by positivity)
    linarith

/-- **The check in [IM] Lemma `applydaughter`** (notes/im_explicit.md, Lemma AD): with `X = Kρ`, `z = 2ρ`,
`Δ̂_t ≤ K^t z^t/(t−1)! · MR t X` and `α = m^{−σ/2+4ε}`: for small `ε` and large `m`, `Kρ ≤ 1/8`, `r₁ ≤ m`,
`0 ≤ α ≤ 1/100`, (alphaneed) holds with `s = r₁`, and `|(1 + κ)^m − 1| ≤ c m^{−p}` whenever
`|κ| ≤ e^{(100α)^{r₁+1}} − 1`. -/
theorem alpha_check (p : ℕ) (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) (K : ℝ)
    (hK : 0 ≤ K) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ),
      IMCore 2 a b σ B C G y β →
        K * rho G y ε ≤ 1 / 8 ∧ r1 p σ ≤ m ∧ 0 ≤ (m : ℝ) ^ (-σ / 2 + 4 * ε) ∧
          (m : ℝ) ^ (-σ / 2 + 4 * ε) ≤ 1 / 100 ∧
          AlphaNeed m (r1 p σ) ((m : ℝ) ^ (-σ / 2 + 4 * ε)) (fun t => K ^ (t - 1) * K * (2 * rho G y ε) ^ t /
            (t - 1).factorial * MR m a C (bigLambda G y) (K * rho G y ε) t) ∧
          ∀ κ : ℂ, ‖κ‖ ≤ Real.exp ((100 * (m : ℝ) ^ (-σ / 2 + 4 * ε)) ^ (r1 p σ + 1)) - 1 →
            ‖(1 + κ) ^ m - 1‖ ≤ c * (m : ℝ) ^ (-(p : ℝ)) := by
  obtain ⟨ε₁, hε₁, hrs⟩ := rho_eventually_le (a := a) (b := b) (C := C) hσ0 hB (1 / (384 * K + 1)) (by positivity)
  refine ⟨min (σ / 32) ε₁, lt_min (by positivity) hε₁, fun ε hε hεle => ?_⟩
  have hε32 : ε ≤ σ / 32 := hεle.trans (min_le_left _ _)
  obtain ⟨m₁, hm₁⟩ := hrs ε hε (hεle.trans (min_le_right _ _))
  set B' := B ^ (-(1 : ℝ) / 2) with hB'def
  have hB' : 0 < B' := Real.rpow_pos_of_pos hB _
  set C4 := 24 * |a| * K + 400000000 * Real.exp (6 * C) * K ^ 3 with hC4
  have hC40 : 0 ≤ C4 := by positivity
  obtain ⟨m₂, hm₂⟩ := eventually_rpow_le (a := -σ / 2 + 4 * ε) (by linarith) (by norm_num : (0 : ℝ) < 1 / 100)
  obtain ⟨m₃, hm₃⟩ := exists_rpow_ge hε (C4 * B')
  set r₁ := r1 p σ with hr₁def
  set D := (100 : ℝ) ^ (r₁ + 1) with hD
  have hDpos : 0 < D := by positivity
  obtain ⟨m₄, hm₄⟩ := eventually_rpow_le (a := 1 - 3 / 2 * ((p : ℝ) + 1)) (by nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)])
    (by positivity : (0 : ℝ) < 1 / (4 * D))
  refine ⟨max (max m₁ m₂) (max (max m₃ m₄) (max r₁ 1)), 4 * D, fun m hm G y β hcore => ?_⟩
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
  obtain ⟨hρ, hρle⟩ := hm₁ m (by omega) G y β hcore
  have hΛ := bigLambda_pos_of_core hcore hB hmpos
  have hρB : rho G y ε ≤ B' * (m : ℝ) ^ (-σ / 2 + ε) := rho_le_of_core hcore hB hmpos ε
  have hΛρ : (m : ℝ) * (bigLambda G y * rho G y ε ^ 2) = (m : ℝ) ^ (2 * ε) := by
    rw [rho_sq hΛ hmpos ε]
    have e : (m : ℝ) * (m : ℝ) ^ (-1 + 2 * ε) = (m : ℝ) ^ (2 * ε) := by
      rw [mul_comm, ← Real.rpow_add_one hmr.ne']; congr 1; ring
    rw [← e]; field_simp
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (hcore.delta_inf ⟨0, hmpos⟩)
  set ρ := rho G y ε with hρdef
  set Λ := bigLambda G y with hΛdef
  set α := (m : ℝ) ^ (-σ / 2 + 4 * ε) with hαdef
  have hw192 : 2 * (K * ρ) ≤ 1 / 192 := by
    calc 2 * (K * ρ) ≤ 2 * (K * (1 / (384 * K + 1))) := by gcongr
      _ ≤ 1 / 192 := by rw [mul_one_div, mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  have hX : K * ρ ≤ 1 / 8 := by nlinarith [mul_nonneg hK hρ.le]
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 / 100 := hm₂ m (by omega)
  refine ⟨hX, by omega, hα0, hα1, ?_, ?_⟩
  · -- (alphaneed)
    intro u hu
    have hu1 : 1 ≤ u := (mem_Icc.mp hu).1
    set L := (m : ℝ) * (25 * Real.exp (6 * C) * Λ) with hL
    have hL0 : 0 ≤ L := by positivity
    refine (alpha_sum_le hu1 ha0 hL0 (by positivity) hw192 hα0 hα1 _ fun t ht => ?_).trans ?_
    · unfold MR
      have : K ^ (t - 1) * K * (2 * ρ) ^ t = (2 * (K * ρ)) ^ t := by
        rw [← pow_succ, show t - 1 + 1 = t by omega, ← mul_pow]; ring
      rw [this, hL]; ring
    · -- `12aw + 2·10⁶ L w³ ≤ α`
      have hLw : L * (2 * (K * ρ)) ^ 3 = 200 * Real.exp (6 * C) * K ^ 3 * (m : ℝ) ^ (2 * ε) * ρ := by
        rw [hL, ← hΛρ]; ring
      have hm2ε : (1 : ℝ) ≤ (m : ℝ) ^ (2 * ε) := Real.one_le_rpow hm1 (by positivity)
      have h1 : 12 * a * (2 * (K * ρ)) + 2000000 * L * (2 * (K * ρ)) ^ 3 ≤ C4 * ((m : ℝ) ^ (2 * ε) * ρ) := by
        rw [mul_assoc 2000000 L, hLw, hC4]
        have : a * K * ρ ≤ |a| * K * ρ * (m : ℝ) ^ (2 * ε) := by
          calc a * K * ρ ≤ |a| * K * ρ := by gcongr; exact le_abs_self a
            _ ≤ |a| * K * ρ * (m : ℝ) ^ (2 * ε) := le_mul_of_one_le_right (by positivity) hm2ε
        nlinarith [mul_nonneg (mul_nonneg (pow_nonneg hK 3) (Real.exp_pos (6 * C)).le)
          (mul_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (2 * ε)) hρ.le)]
      have h2 : (m : ℝ) ^ (2 * ε) * ρ ≤ B' * (m : ℝ) ^ (-σ / 2 + 3 * ε) := by
        calc (m : ℝ) ^ (2 * ε) * ρ ≤ (m : ℝ) ^ (2 * ε) * (B' * (m : ℝ) ^ (-σ / 2 + ε)) :=
              mul_le_mul_of_nonneg_left hρB (by positivity)
          _ = B' * (m : ℝ) ^ (-σ / 2 + 3 * ε) := by
              rw [mul_left_comm, ← Real.rpow_add hmr]; congr 2; ring
      have h3 : C4 * (B' * (m : ℝ) ^ (-σ / 2 + 3 * ε)) ≤ α := by
        have := hm₃ m (by omega)
        rw [hαdef, show -σ / 2 + 4 * ε = ε + (-σ / 2 + 3 * ε) by ring, Real.rpow_add hmr ε (-σ / 2 + 3 * ε), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right this (by positivity)
      calc _ ≤ C4 * ((m : ℝ) ^ (2 * ε) * ρ) := h1
        _ ≤ C4 * (B' * (m : ℝ) ^ (-σ / 2 + 3 * ε)) := mul_le_mul_of_nonneg_left h2 hC40
        _ ≤ α := h3
  · -- `(1 + κ)^m = 1 + O(m^{−p})`
    intro κ hκ
    have hr₁ : (4 * ((p : ℝ) + 1) / σ) - 1 < (r₁ : ℝ) := by
      have := Nat.lt_floor_add_one (4 * ((p : ℝ) + 1) / σ); rw [hr₁def]; unfold r1; linarith
    have hαle : α ≤ (m : ℝ) ^ (-(3 * σ / 8)) := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    set x := (100 * α) ^ (r₁ + 1) with hx
    have hx0 : 0 ≤ x := by positivity
    have hxle : x ≤ D * (m : ℝ) ^ (-(3 / 2 * ((p : ℝ) + 1))) := by
      have h1 : x ≤ (100 * (m : ℝ) ^ (-(3 * σ / 8))) ^ (r₁ + 1) := by
        rw [hx]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
      have h2 : (100 * (m : ℝ) ^ (-(3 * σ / 8))) ^ (r₁ + 1) = D * (m : ℝ) ^ (-(3 * σ / 8) * ((r₁ : ℝ) + 1)) := by
        rw [mul_pow, hD, ← Real.rpow_natCast ((m : ℝ) ^ (-(3 * σ / 8))), ← Real.rpow_mul hmr.le]; push_cast; rfl
      have h3 : -(3 * σ / 8) * ((r₁ : ℝ) + 1) ≤ -(3 / 2 * ((p : ℝ) + 1)) := by
        have : 4 * ((p : ℝ) + 1) / σ ≤ (r₁ : ℝ) + 1 := by linarith
        have h4 : 3 * σ / 8 * (4 * ((p : ℝ) + 1) / σ) = 3 / 2 * ((p : ℝ) + 1) := by field_simp; ring
        nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 3 * σ / 8)]
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 h3) hDpos.le)
    have h4 := hm₄ m (by omega)
    have hmx : (m : ℝ) * x ≤ 1 / 4 := by
      have e : (m : ℝ) * (m : ℝ) ^ (-(3 / 2 * ((p : ℝ) + 1))) = (m : ℝ) ^ (1 - 3 / 2 * ((p : ℝ) + 1)) := by
        rw [mul_comm, ← Real.rpow_add_one hmr.ne']; congr 1; ring
      calc (m : ℝ) * x ≤ m * (D * (m : ℝ) ^ (-(3 / 2 * ((p : ℝ) + 1)))) := mul_le_mul_of_nonneg_left hxle hmr.le
        _ = D * (m : ℝ) ^ (1 - 3 / 2 * ((p : ℝ) + 1)) := by rw [← e]; ring
        _ ≤ D * (1 / (4 * D)) := mul_le_mul_of_nonneg_left h4 hDpos.le
        _ = 1 / 4 := by field_simp
    have hx1 : x ≤ 1 := by
      have : x ≤ (m : ℝ) * x := le_mul_of_one_le_left hx0 hm1
      linarith
    have hκx : ‖κ‖ ≤ 2 * x := by
      have h := Real.abs_exp_sub_one_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
      rw [abs_of_nonneg hx0] at h
      exact hκ.trans ((le_abs_self _).trans h)
    have hmκ : (m : ℝ) * ‖κ‖ ≤ 1 / 2 := by nlinarith [norm_nonneg κ]
    have hpow : (1 + ‖κ‖) ^ m ≤ Real.exp (m * ‖κ‖) := by
      calc (1 + ‖κ‖) ^ m ≤ Real.exp ‖κ‖ ^ m := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ‖κ‖]) _
        _ = Real.exp (m * ‖κ‖) := (Real.exp_natCast_mul m ‖κ‖).symm
    have hexp := Real.abs_exp_sub_one_le (x := m * ‖κ‖) (by rw [abs_of_nonneg (by positivity)]; linarith)
    have hy0 : 0 ≤ (m : ℝ) * ‖κ‖ := mul_nonneg hmr.le (norm_nonneg κ)
    rw [abs_of_nonneg (by linarith [Real.add_one_le_exp ((m : ℝ) * ‖κ‖)]), abs_of_nonneg hy0] at hexp
    have hfin : (m : ℝ) * x ≤ D * (m : ℝ) ^ (-(p : ℝ)) := by
      have e : (m : ℝ) * (m : ℝ) ^ (-(3 / 2 * ((p : ℝ) + 1))) = (m : ℝ) ^ (1 - 3 / 2 * ((p : ℝ) + 1)) := by
        rw [mul_comm, ← Real.rpow_add_one hmr.ne']; congr 1; ring
      calc (m : ℝ) * x ≤ m * (D * (m : ℝ) ^ (-(3 / 2 * ((p : ℝ) + 1)))) := mul_le_mul_of_nonneg_left hxle hmr.le
        _ = D * (m : ℝ) ^ (1 - 3 / 2 * ((p : ℝ) + 1)) := by rw [← e]; ring
        _ ≤ D * (m : ℝ) ^ (-(p : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1
              (by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)])) hDpos.le
    calc ‖(1 + κ) ^ m - 1‖ ≤ (1 + ‖κ‖) ^ m - 1 := norm_one_add_pow_sub_one_le κ m
      _ ≤ Real.exp (m * ‖κ‖) - 1 := by linarith
      _ ≤ 2 * (m * ‖κ‖) := hexp
      _ ≤ 2 * (m * (2 * x)) := by gcongr
      _ = 4 * ((m : ℝ) * x) := by ring
      _ ≤ 4 * (D * (m : ℝ) ^ (-(p : ℝ))) := by gcongr
      _ = 4 * D * (m : ℝ) ^ (-(p : ℝ)) := by ring

/-! ### [IM] Lemma `applydaughter` -/

theorem isOpen_U0 (m : ℕ) : IsOpen (U0 m) := by
  have : U0 m = ⋂ j, {θ : Fin m → ℝ | |θ j| < 1 / 4} := by ext θ; simp [U0]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_abs.comp (continuous_apply j)) continuous_const

theorem mulVec_abs_le {T : Matrix (Fin m) (Fin m) ℝ} {K ρ : ℝ} (hρ : 0 ≤ ρ) (hrow : ∀ j, ∑ k, |T j k| ≤ K)
    {φ : Fin m → ℝ} (hφ : φ ∈ cube m ρ) (j : Fin m) : |(T *ᵥ φ) j| ≤ K * ρ := by
  have hφ' : ∀ k, |φ k| ≤ ρ := fun k => abs_le.2 ⟨(hφ k (Set.mem_univ _)).1, (hφ k (Set.mem_univ _)).2⟩
  calc |(T *ᵥ φ) j| = |∑ k, T j k * φ k| := rfl
    _ ≤ ∑ k, |T j k * φ k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |T j k| * ρ := sum_le_sum fun k _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hφ' k) (abs_nonneg _)
    _ = (∑ k, |T j k|) * ρ := by rw [sum_mul]
    _ ≤ K * ρ := mul_le_mul_of_nonneg_right (hrow j) hρ

/-- **[IM] Lemma `applydaughter`** (proof of the leaf of the same name in `Inbox.lean`). -/
theorem applydaughter_proof (p : ℕ) (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    BoxEv p a b σ B C fun {m} G y β T ε e =>
      ∃ η : ℂ, ‖η‖ ≤ e ∧ Ehat (bigLambda G y * m) (rho G y ε) (fun φ => Complex.exp (Rfull G y β (T *ᵥ φ))) =
        Complex.exp (∑ r ∈ Icc 1 (r1 p σ),
          cumHat (bigLambda G y * m) (rho G y ε) (fun φ => Rfull G y β (T *ᵥ φ)) r / r.factorial) * (1 + η) := by
  intro K
  obtain ⟨m₁, hRd⟩ := rfull_derivs a b σ B C hσ0 hσ1 hB hC
  by_cases hK : 0 ≤ K
  swap
  · -- no good `T` exists for `K < 0` (row sums are nonnegative)
    refine ⟨1, one_pos, fun ε _ _ => ⟨1, 0, fun m hm G y β _ T hT => ?_⟩⟩
    exact absurd ((sum_nonneg fun k _ => abs_nonneg _).trans (hT.row ⟨0, by omega⟩)) hK
  obtain ⟨ε₀, hε₀, hα⟩ := alpha_check p a b σ B C hσ0 hσ1 hB hC K hK
  refine ⟨ε₀, hε₀, fun ε hε hεle => ?_⟩
  obtain ⟨m₂, c, hα'⟩ := hα ε hε hεle
  refine ⟨max (max m₁ m₂) 1, c, fun m hm G y β hcore T hT => ?_⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨hKρ, hsm, hα0, hα1, hneed, hpow⟩ := hα' m (by omega) G y β hcore
  obtain ⟨hsmooth, hder⟩ := hRd m (by omega) G y β hcore
  set τ := bigLambda G y * m with hτdef
  set ρ := rho G y ε with hρdef
  have hΛ : 0 < bigLambda G y := lt_of_lt_of_le (by positivity) hcore.lam
  have hτ : 0 < τ := mul_pos hΛ hmpos
  have hρ : 0 < ρ := mul_pos (Real.rpow_pos_of_pos hΛ _) (Real.rpow_pos_of_pos hmpos _)
  set g : (Fin m → ℝ) → ℂ := fun φ => Rfull G y β (T *ᵥ φ) with hgdef
  have hTX : ∀ φ ∈ cube m ρ, ∀ j, |(T *ᵥ φ) j| ≤ K * ρ := fun φ hφ j => mulVec_abs_le hρ.le hT.row hφ j
  have hTU : ∀ φ ∈ box (fun _ : Fin m => -ρ) (fun _ => ρ), T *ᵥ φ ∈ U0 m :=
    fun φ hφ j => lt_of_le_of_lt (hTX φ hφ j) (by linarith)
  -- `Δ̂_t(g)`, by Lemma `Deltabound` and (diff1), (diff2)
  obtain ⟨D, hD, hDh⟩ := deltabound (fun _ : Fin m => -ρ) (fun _ => ρ) (2 * ρ) (fun _ => by linarith)
    (fun _ => by linarith) T K K hT.row hT.col (Rfull G y β) (U0 m) (isOpen_U0 m) hTU hsmooth
    (MR m a C (bigLambda G y) (K * ρ)) (fun t => by
      obtain ⟨dB, h1, h2, h3⟩ := hder (K * ρ) (mul_nonneg hK hρ.le) hKρ t
      exact ⟨dB, fun u φ hφ => h1 u _ (hTX φ hφ), h2, h3⟩)
  -- `X̂` is a product of truncated Gaussians
  obtain ⟨hprob, hsupp, hE⟩ := truncGauss_facts (m := m) hτ hρ
  have := hprob
  -- `g` is measurable and bounded on the cube
  have hg : Measurable g := by
    simp only [hgdef]; unfold Rfull f3 ElemAux.fl; fun_prop
  have hcube : IsCompact (cube m ρ) := isCompact_univ_pi fun _ => isCompact_Icc
  have hcont : ContinuousOn g (cube m ρ) := by
    refine hsmooth.continuousOn.comp (Continuous.matrix_mulVec continuous_const continuous_id).continuousOn ?_
    intro φ hφ; exact hTU φ hφ
  obtain ⟨M, hM⟩ := hcube.exists_bound_of_continuousOn hcont
  -- the daughter theorem
  obtain ⟨κ, hκ, heq⟩ := daughterthm (fun _ : Fin m => truncGauss τ ρ) (fun _ => Set.Icc (-ρ) ρ)
    (fun _ => measurableSet_Icc) (fun _ => hsupp) g hg M hM D hD _ hDh (r1 p σ)
    (by unfold r1; exact Nat.one_le_iff_ne_zero.2 (by
      rw [Ne, Nat.floor_eq_zero, not_lt, le_div_iff₀ hσ0]
      nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)])) hsm _ hα0 hα1 hneed
  have hcum : cumMeasure (Measure.pi fun _ : Fin m => truncGauss τ ρ) g = cumHat τ ρ g := by
    unfold cumMeasure cumHat
    congr 1; funext s; exact (hE _).symm
  refine ⟨(1 + κ) ^ m - 1, hpow κ hκ, ?_⟩
  rw [hE, heq, hcum]
  ring

end MainAux

end RegularSampling.IM
