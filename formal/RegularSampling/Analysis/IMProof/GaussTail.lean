/-
  Gaussian integrals and tails for `e^{−τ|x|²/2}` on `ℝ^m` (used by [IM] Lemmas `inbox` and `truncatedsum`):
  one-dimensional Chernoff bounds, also with an exponential weight `e^{ct}`, and the product formula.
-/
import RegularSampling.Analysis.IMProof.InboxDefs
import RegularSampling.Analysis.IMProof.Asymp

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MeasureTheory

variable {m : ℕ}

/-! ### Gaussian tails -/

/-- **One-dimensional Gaussian tail** (Chernoff): `∫_{|t|>ρ} e^{−τt²/2} ≤ 2 e^{−τρ²/2} ∫ e^{−τt²/2}`, from
`1_{|t|>ρ} ≤ e^{τρ(t−ρ)} + e^{τρ(−t−ρ)}` and `∫ e^{−τt²/2 + τct} = e^{τc²/2} ∫ e^{−τt²/2}`. -/
theorem gauss_tail_1d {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 ≤ ρ) :
    ∫ t : ℝ, {t : ℝ | ρ < |t|}.indicator (fun t => Real.exp (-(τ * t ^ 2) / 2)) t ≤
      2 * Real.exp (-(τ * ρ ^ 2) / 2) * ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) := by
  have hgi : Integrable (fun t : ℝ => Real.exp (-(τ * t ^ 2) / 2)) := by
    have := integrable_exp_neg_mul_sq (b := τ / 2) (by positivity)
    exact this.congr (Filter.Eventually.of_forall fun t => by ring_nf)
  have hshift : ∀ c t : ℝ, Real.exp (-(τ * t ^ 2) / 2) * Real.exp (τ * c * t) =
      Real.exp (τ * c ^ 2 / 2) * Real.exp (-(τ * (t - c) ^ 2) / 2) := fun c t => by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hint : ∀ c : ℝ, ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) * Real.exp (τ * c * t) =
      Real.exp (τ * c ^ 2 / 2) * ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) := fun c => by
    simp_rw [hshift c]
    rw [integral_const_mul, integral_sub_right_eq_self (fun t => Real.exp (-(τ * t ^ 2) / 2)) c]
  have hinti : ∀ c : ℝ, Integrable fun t : ℝ => Real.exp (-(τ * t ^ 2) / 2) * Real.exp (τ * c * t) := fun c => by
    simp_rw [hshift c]
    exact (hgi.comp_sub_right c).const_mul _
  have hmeas : MeasurableSet {t : ℝ | ρ < |t|} := measurableSet_lt measurable_const continuous_abs.measurable
  have hpt : ∀ t, {t : ℝ | ρ < |t|}.indicator (fun t => Real.exp (-(τ * t ^ 2) / 2)) t ≤
      Real.exp (-(τ * ρ ^ 2)) * (Real.exp (-(τ * t ^ 2) / 2) * Real.exp (τ * ρ * t) +
        Real.exp (-(τ * t ^ 2) / 2) * Real.exp (τ * (-ρ) * t)) := fun t => by
    have hg := Real.exp_pos (-(τ * t ^ 2) / 2)
    have hA := Real.exp_pos (-(τ * ρ ^ 2))
    have hE1 := Real.exp_pos (τ * ρ * t)
    have hE2 := Real.exp_pos (τ * (-ρ) * t)
    by_cases h : ρ < |t|
    · rw [Set.indicator_of_mem h]
      have hR : Real.exp (-(τ * ρ ^ 2)) * (Real.exp (-(τ * t ^ 2) / 2) * Real.exp (τ * ρ * t) +
          Real.exp (-(τ * t ^ 2) / 2) * Real.exp (τ * (-ρ) * t)) =
          Real.exp (-(τ * t ^ 2) / 2) * Real.exp (-(τ * ρ ^ 2) + τ * ρ * t) +
            Real.exp (-(τ * t ^ 2) / 2) * Real.exp (-(τ * ρ ^ 2) + τ * (-ρ) * t) := by
        rw [Real.exp_add, Real.exp_add]; ring
      rw [hR]
      rcases lt_abs.mp h with h1 | h1
      · have e1 : 1 ≤ Real.exp (-(τ * ρ ^ 2) + τ * ρ * t) :=
          Real.one_le_exp (by nlinarith [mul_nonneg (mul_nonneg hτ.le hρ) (sub_nonneg.mpr h1.le)])
        nlinarith [mul_le_mul_of_nonneg_left e1 hg.le, mul_pos hg (Real.exp_pos (-(τ * ρ ^ 2) + τ * (-ρ) * t))]
      · have e1 : 1 ≤ Real.exp (-(τ * ρ ^ 2) + τ * (-ρ) * t) :=
          Real.one_le_exp (by nlinarith [mul_nonneg (mul_nonneg hτ.le hρ) (by linarith : (0 : ℝ) ≤ -t - ρ)])
        nlinarith [mul_le_mul_of_nonneg_left e1 hg.le, mul_pos hg (Real.exp_pos (-(τ * ρ ^ 2) + τ * ρ * t))]
    · rw [Set.indicator_of_notMem h]; positivity
  calc ∫ t : ℝ, {t : ℝ | ρ < |t|}.indicator (fun t => Real.exp (-(τ * t ^ 2) / 2)) t
      ≤ ∫ t : ℝ, Real.exp (-(τ * ρ ^ 2)) * (Real.exp (-(τ * t ^ 2) / 2) * Real.exp (τ * ρ * t) +
          Real.exp (-(τ * t ^ 2) / 2) * Real.exp (τ * (-ρ) * t)) :=
        integral_mono (hgi.indicator hmeas) (((hinti ρ).add (hinti (-ρ))).const_mul _) hpt
    _ = Real.exp (-(τ * ρ ^ 2)) * (Real.exp (τ * ρ ^ 2 / 2) * (∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2)) +
          Real.exp (τ * (-ρ) ^ 2 / 2) * ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2)) := by
        rw [integral_const_mul, integral_add (hinti ρ) (hinti (-ρ)), hint, hint]
    _ = 2 * Real.exp (-(τ * ρ ^ 2) / 2) * ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) := by
        have e : Real.exp (-(τ * ρ ^ 2)) * Real.exp (τ * ρ ^ 2 / 2) = Real.exp (-(τ * ρ ^ 2) / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [neg_sq]
        linear_combination (2 * ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2)) * e

theorem gwt_eq_prod (τ : ℝ) (x : Fin m → ℝ) : gwt τ x = ∏ j, Real.exp (-(τ * x j ^ 2) / 2) := by
  unfold gwt
  rw [← Real.exp_sum]
  congr 1
  rw [← sum_div, sum_neg_distrib, mul_sum]

/-- **The Gaussian tail outside the cube**: `∫_{U(ρ)ᶜ} e^{−τ|x|²/2} ≤ 2m e^{−τρ²/2} ∫ e^{−τ|x|²/2}` (union bound over the
coordinates, and `gauss_tail_1d`). -/
theorem gauss_tail_cube {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 ≤ ρ) :
    ∫ x in (cube m ρ)ᶜ, gwt τ x ≤ m * (2 * Real.exp (-(τ * ρ ^ 2) / 2)) *
      (∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2)) ^ m := by
  set g : ℝ → ℝ := fun t => Real.exp (-(τ * t ^ 2) / 2) with hg
  set G1 := ∫ t : ℝ, g t with hG1def
  have hgi : Integrable g := by
    have := integrable_exp_neg_mul_sq (b := τ / 2) (by positivity)
    exact this.congr (Filter.Eventually.of_forall fun t => by simp only [hg]; ring_nf)
  have hG1 : 0 ≤ G1 := integral_nonneg fun t => (Real.exp_pos _).le
  have hmeas1 : MeasurableSet {t : ℝ | ρ < |t|} := measurableSet_lt measurable_const continuous_abs.measurable
  set T1 := ∫ t : ℝ, {t : ℝ | ρ < |t|}.indicator g t with hT1
  have hT1b : T1 ≤ 2 * Real.exp (-(τ * ρ ^ 2) / 2) * G1 := gauss_tail_1d hτ hρ
  have hgwti : Integrable (gwt (m := m) τ) := by
    have := Integrable.fintype_prod (f := fun (_ : Fin m) => g) fun _ => hgi
    exact this.congr (Filter.Eventually.of_forall fun x => (gwt_eq_prod τ x).symm)
  -- one coordinate
  set S : Fin m → Set (Fin m → ℝ) := fun j => {x | ρ < |x j|} with hS
  have hSmeas : ∀ j, MeasurableSet (S j) := fun j =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply j))
  have hone : ∀ j, ∫ x, (S j).indicator (gwt τ) x = T1 * G1 ^ (m - 1) := fun j => by
    have hfac : ∀ x : Fin m → ℝ, (S j).indicator (gwt τ) x =
        ∏ i, (if i = j then {t : ℝ | ρ < |t|}.indicator g else g) (x i) := fun x => by
      rw [← mul_prod_erase univ _ (mem_univ j)]
      simp only [↓reduceIte]
      have herase : ∏ i ∈ univ.erase j, (if i = j then {t : ℝ | ρ < |t|}.indicator g else g) (x i) =
          ∏ i ∈ univ.erase j, g (x i) := prod_congr rfl fun i hi => by simp [ne_of_mem_erase hi]
      rw [herase]
      by_cases h : ρ < |x j|
      · rw [Set.indicator_of_mem (show x ∈ S j from h), Set.indicator_of_mem (show x j ∈ {t : ℝ | ρ < |t|} from h),
          gwt_eq_prod, ← mul_prod_erase univ (fun i => g (x i)) (mem_univ j)]
      · rw [Set.indicator_of_notMem (show x ∉ S j from h),
          Set.indicator_of_notMem (show x j ∉ {t : ℝ | ρ < |t|} from h), zero_mul]
    simp only [hfac]
    rw [integral_fintype_prod_volume_eq_prod, ← mul_prod_erase univ _ (mem_univ j)]
    simp only [↓reduceIte]
    have hp : ∀ i ∈ univ.erase j, ∫ x, (if i = j then {t : ℝ | ρ < |t|}.indicator g else g) x = G1 :=
      fun i hi => by simp [ne_of_mem_erase hi, hG1def]
    rw [prod_congr rfl hp, prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  -- union bound
  have hcube_meas : MeasurableSet (cube m ρ) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hpt : ∀ x, (cube m ρ)ᶜ.indicator (gwt τ) x ≤ ∑ j, (S j).indicator (gwt τ) x := fun x => by
    by_cases hx : x ∈ cube m ρ
    · rw [Set.indicator_of_notMem (by simpa using hx)]
      exact sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
    · rw [Set.indicator_of_mem hx]
      have : ∃ j, ρ < |x j| := by
        by_contra h
        push Not at h
        exact hx fun j _ => abs_le.mp (h j)
      obtain ⟨j, hj⟩ := this
      calc gwt τ x = (S j).indicator (gwt τ) x := (Set.indicator_of_mem (show x ∈ S j from hj) _).symm
        _ ≤ ∑ j, (S j).indicator (gwt τ) x :=
          single_le_sum (f := fun j => (S j).indicator (gwt τ) x)
            (fun i _ => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _) (mem_univ j)
  calc ∫ x in (cube m ρ)ᶜ, gwt τ x = ∫ x, (cube m ρ)ᶜ.indicator (gwt τ) x := (integral_indicator hcube_meas.compl).symm
    _ ≤ ∫ x, ∑ j, (S j).indicator (gwt τ) x :=
        integral_mono (hgwti.indicator hcube_meas.compl)
          (integrable_finsetSum _ fun j _ => hgwti.indicator (hSmeas j)) hpt
    _ = ∑ j : Fin m, T1 * G1 ^ (m - 1) := by
        rw [integral_finsetSum _ fun j _ => hgwti.indicator (hSmeas j)]
        exact sum_congr rfl fun j _ => hone j
    _ = m * (T1 * G1 ^ (m - 1)) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ m * (2 * Real.exp (-(τ * ρ ^ 2) / 2)) * G1 ^ m := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · subst h0; simp
        · have : G1 ^ m = G1 * G1 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
          rw [this]
          have hT1' : T1 * G1 ^ (m - 1) ≤ 2 * Real.exp (-(τ * ρ ^ 2) / 2) * G1 * G1 ^ (m - 1) :=
            mul_le_mul_of_nonneg_right hT1b (pow_nonneg hG1 _)
          nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-! ### Exponential weights -/

theorem gauss_shift {τ : ℝ} (hτ : 0 < τ) (c t : ℝ) :
    Real.exp (-(τ * t ^ 2) / 2) * Real.exp (c * t) =
      Real.exp (c ^ 2 / (2 * τ)) * Real.exp (-(τ * (t - c / τ) ^ 2) / 2) := by
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring

theorem integrable_gauss1 {τ : ℝ} (hτ : 0 < τ) : Integrable fun t : ℝ => Real.exp (-(τ * t ^ 2) / 2) :=
  (integrable_exp_neg_mul_sq (b := τ / 2) (by positivity)).congr (Filter.Eventually.of_forall fun t => by ring_nf)

theorem integrable_gauss_exp {τ : ℝ} (hτ : 0 < τ) (c : ℝ) :
    Integrable fun t : ℝ => Real.exp (-(τ * t ^ 2) / 2) * Real.exp (c * t) := by
  simp_rw [gauss_shift hτ c]
  exact ((integrable_gauss1 hτ).comp_sub_right (c / τ)).const_mul _

/-- `∫ e^{−τt²/2} e^{ct} = e^{c²/(2τ)} ∫ e^{−τt²/2}`. -/
theorem gauss_exp_1d {τ : ℝ} (hτ : 0 < τ) (c : ℝ) :
    ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) * Real.exp (c * t) =
      Real.exp (c ^ 2 / (2 * τ)) * ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) := by
  simp_rw [gauss_shift hτ c]
  rw [integral_const_mul, integral_sub_right_eq_self (fun t => Real.exp (-(τ * t ^ 2) / 2)) (c / τ)]

/-- **Weighted one-dimensional tail**:
`∫_{|t|>ρ} e^{−τt²/2} e^{ct} ≤ 2 e^{−τρ²/2 + |c|ρ + c²/(2τ)} ∫ e^{−τt²/2}`. -/
theorem gauss_exp_tail_1d {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 ≤ ρ) (c : ℝ) :
    ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) * Real.exp (c * t) * (if ρ < |t| then 1 else 0) ≤
      2 * Real.exp (-(τ * ρ ^ 2) / 2 + |c| * ρ + c ^ 2 / (2 * τ)) * ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) := by
  set G1 := ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2)
  have hG1 : 0 ≤ G1 := integral_nonneg fun t => (Real.exp_pos _).le
  have hpt : ∀ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) * Real.exp (c * t) * (if ρ < |t| then 1 else 0) ≤
      Real.exp (-(τ * ρ ^ 2)) * (Real.exp (-(τ * t ^ 2) / 2) * Real.exp ((c + τ * ρ) * t) +
        Real.exp (-(τ * t ^ 2) / 2) * Real.exp ((c - τ * ρ) * t)) := fun t => by
    have hg := Real.exp_pos (-(τ * t ^ 2) / 2)
    have hR : Real.exp (-(τ * ρ ^ 2)) * (Real.exp (-(τ * t ^ 2) / 2) * Real.exp ((c + τ * ρ) * t) +
        Real.exp (-(τ * t ^ 2) / 2) * Real.exp ((c - τ * ρ) * t)) =
        Real.exp (-(τ * t ^ 2) / 2) * Real.exp (c * t) * (Real.exp (-(τ * ρ ^ 2) + τ * ρ * t) +
          Real.exp (-(τ * ρ ^ 2) - τ * ρ * t)) := by
      have h1 : Real.exp ((c + τ * ρ) * t) = Real.exp (c * t) * Real.exp (τ * ρ * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp ((c - τ * ρ) * t) = Real.exp (c * t) * Real.exp (-(τ * ρ * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-(τ * ρ ^ 2) + τ * ρ * t) = Real.exp (-(τ * ρ ^ 2)) * Real.exp (τ * ρ * t) :=
        Real.exp_add _ _
      have h4 : Real.exp (-(τ * ρ ^ 2) - τ * ρ * t) = Real.exp (-(τ * ρ ^ 2)) * Real.exp (-(τ * ρ * t)) := by
        rw [sub_eq_add_neg, Real.exp_add]
      rw [h1, h2, h3, h4]; ring
    rw [hR]
    have hgc : 0 < Real.exp (-(τ * t ^ 2) / 2) * Real.exp (c * t) := mul_pos hg (Real.exp_pos _)
    split_ifs with h
    · rw [mul_one]
      refine le_mul_of_one_le_right hgc.le ?_
      rcases lt_abs.mp h with h1 | h1
      · have : 1 ≤ Real.exp (-(τ * ρ ^ 2) + τ * ρ * t) :=
          Real.one_le_exp (by nlinarith [mul_nonneg (mul_nonneg hτ.le hρ) (sub_nonneg.mpr h1.le)])
        linarith [Real.exp_pos (-(τ * ρ ^ 2) - τ * ρ * t)]
      · have : 1 ≤ Real.exp (-(τ * ρ ^ 2) - τ * ρ * t) :=
          Real.one_le_exp (by nlinarith [mul_nonneg (mul_nonneg hτ.le hρ) (by linarith : (0 : ℝ) ≤ -t - ρ)])
        linarith [Real.exp_pos (-(τ * ρ ^ 2) + τ * ρ * t)]
    · rw [mul_zero]; positivity
  have hmeas : Measurable fun t : ℝ => (if ρ < |t| then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable) measurable_const measurable_const
  have hint : Integrable fun t : ℝ => Real.exp (-(τ * t ^ 2) / 2) * Real.exp (c * t) * (if ρ < |t| then 1 else 0) := by
    refine (integrable_gauss_exp hτ c).mono' (((integrable_gauss_exp hτ c).aestronglyMeasurable.mul
      hmeas.aestronglyMeasurable)) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
    split_ifs <;> simp <;> positivity
  calc ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) * Real.exp (c * t) * (if ρ < |t| then 1 else 0)
      ≤ ∫ t : ℝ, Real.exp (-(τ * ρ ^ 2)) * (Real.exp (-(τ * t ^ 2) / 2) * Real.exp ((c + τ * ρ) * t) +
          Real.exp (-(τ * t ^ 2) / 2) * Real.exp ((c - τ * ρ) * t)) :=
        integral_mono hint (((integrable_gauss_exp hτ _).add (integrable_gauss_exp hτ _)).const_mul _) hpt
    _ = Real.exp (-(τ * ρ ^ 2)) * (Real.exp ((c + τ * ρ) ^ 2 / (2 * τ)) * G1 +
          Real.exp ((c - τ * ρ) ^ 2 / (2 * τ)) * G1) := by
        rw [integral_const_mul, integral_add (integrable_gauss_exp hτ _) (integrable_gauss_exp hτ _),
          gauss_exp_1d hτ, gauss_exp_1d hτ]
    _ ≤ 2 * Real.exp (-(τ * ρ ^ 2) / 2 + |c| * ρ + c ^ 2 / (2 * τ)) * G1 := by
        have e1 : Real.exp (-(τ * ρ ^ 2)) * Real.exp ((c + τ * ρ) ^ 2 / (2 * τ)) =
            Real.exp (-(τ * ρ ^ 2) / 2 + c * ρ + c ^ 2 / (2 * τ)) := by
          rw [← Real.exp_add]; congr 1; field_simp; ring
        have e2 : Real.exp (-(τ * ρ ^ 2)) * Real.exp ((c - τ * ρ) ^ 2 / (2 * τ)) =
            Real.exp (-(τ * ρ ^ 2) / 2 - c * ρ + c ^ 2 / (2 * τ)) := by
          rw [← Real.exp_add]; congr 1; field_simp; ring
        have b1 : Real.exp (-(τ * ρ ^ 2) / 2 + c * ρ + c ^ 2 / (2 * τ)) ≤
            Real.exp (-(τ * ρ ^ 2) / 2 + |c| * ρ + c ^ 2 / (2 * τ)) :=
          Real.exp_le_exp.mpr (by nlinarith [le_abs_self c])
        have b2 : Real.exp (-(τ * ρ ^ 2) / 2 - c * ρ + c ^ 2 / (2 * τ)) ≤
            Real.exp (-(τ * ρ ^ 2) / 2 + |c| * ρ + c ^ 2 / (2 * τ)) :=
          Real.exp_le_exp.mpr (by nlinarith [neg_abs_le c])
        have : Real.exp (-(τ * ρ ^ 2)) * (Real.exp ((c + τ * ρ) ^ 2 / (2 * τ)) * G1 +
            Real.exp ((c - τ * ρ) ^ 2 / (2 * τ)) * G1) =
            (Real.exp (-(τ * ρ ^ 2)) * Real.exp ((c + τ * ρ) ^ 2 / (2 * τ))) * G1 +
              (Real.exp (-(τ * ρ ^ 2)) * Real.exp ((c - τ * ρ) ^ 2 / (2 * τ))) * G1 := by ring
        rw [this, e1, e2]
        nlinarith [mul_le_mul_of_nonneg_right b1 hG1, mul_le_mul_of_nonneg_right b2 hG1]

/-- The product formula: `∫ e^{−τ|x|²/2} Π_i w_i(x_i) = Π_i ∫ e^{−τt²/2} w_i(t)`. -/
theorem integral_gwt_mul_prod (τ : ℝ) (w : Fin m → ℝ → ℝ) :
    ∫ x, gwt τ x * ∏ i, w i (x i) = ∏ i, ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) * w i t := by
  simp only [gwt_eq_prod, ← prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod (fun i t => Real.exp (-(τ * t ^ 2) / 2) * w i t)

/-- `∫ e^{−τ|x|²/2} e^{c x_j} 1_{|x_k|>ρ} ≤ 2 e^{−τρ²/2 + |c|ρ + c²/(2τ)} (∫ e^{−τt²/2})^m`. -/
theorem integral_gwt_exp_tail {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 ≤ ρ) (c : ℝ) (j k : Fin m) :
    ∫ x, gwt τ x * (Real.exp (c * x j) * (if ρ < |x k| then 1 else 0)) ≤
      2 * Real.exp (-(τ * ρ ^ 2) / 2 + |c| * ρ + c ^ 2 / (2 * τ)) * (∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2)) ^ m := by
  set G1 := ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) with hG1def
  have hG1 : 0 ≤ G1 := integral_nonneg fun t => (Real.exp_pos _).le
  set w : Fin m → ℝ → ℝ := fun i t => (if i = j then Real.exp (c * t) else 1) * (if i = k then (if ρ < |t| then 1 else 0) else 1)
    with hw
  have hprod : ∀ x : Fin m → ℝ, ∏ i, w i (x i) = Real.exp (c * x j) * (if ρ < |x k| then 1 else 0) := fun x => by
    simp only [hw, prod_mul_distrib, prod_ite_eq', mem_univ, ↓reduceIte]
  have htail0 : ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) * (if ρ < |t| then 1 else 0) ≤
      2 * Real.exp (-(τ * ρ ^ 2) / 2) * G1 := by
    have h := gauss_exp_tail_1d hτ hρ 0
    simp only [zero_mul, Real.exp_zero, mul_one, abs_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div] at h
    exact h
  have hb : ∀ i, ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) * w i t ≤
      G1 * (if i = j then Real.exp (c ^ 2 / (2 * τ)) else 1) *
        (if i = k then 2 * Real.exp (-(τ * ρ ^ 2) / 2 + |c| * ρ) else 1) := fun i => by
    by_cases hij : i = j <;> by_cases hik : i = k
    · have hwi : w i = fun t => Real.exp (c * t) * (if ρ < |t| then 1 else 0) := by
        funext t; simp only [hw]; rw [if_pos hij, if_pos hik]
      rw [hwi, if_pos hij, if_pos hik]
      calc ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) * (Real.exp (c * t) * (if ρ < |t| then 1 else 0))
          = ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) * Real.exp (c * t) * (if ρ < |t| then 1 else 0) := by
            simp_rw [mul_assoc]
        _ ≤ 2 * Real.exp (-(τ * ρ ^ 2) / 2 + |c| * ρ + c ^ 2 / (2 * τ)) * G1 := gauss_exp_tail_1d hτ hρ c
        _ = _ := by
            rw [show -(τ * ρ ^ 2) / 2 + |c| * ρ + c ^ 2 / (2 * τ) = c ^ 2 / (2 * τ) +
              (-(τ * ρ ^ 2) / 2 + |c| * ρ) by ring, Real.exp_add]; ring
    · have hwi : w i = fun t => Real.exp (c * t) := by
        funext t; simp only [hw]; rw [if_pos hij, if_neg hik, mul_one]
      rw [hwi, if_pos hij, if_neg hik, gauss_exp_1d hτ, ← hG1def]; exact le_of_eq (by ring)
    · have hwi : w i = fun t => (if ρ < |t| then 1 else 0) := by
        funext t; simp only [hw]; rw [if_neg hij, if_pos hik, one_mul]
      rw [hwi, if_neg hij, if_pos hik]
      have : Real.exp (-(τ * ρ ^ 2) / 2) ≤ Real.exp (-(τ * ρ ^ 2) / 2 + |c| * ρ) :=
        Real.exp_le_exp.mpr (by nlinarith [abs_nonneg c])
      calc ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) * (if ρ < |t| then 1 else 0)
          ≤ 2 * Real.exp (-(τ * ρ ^ 2) / 2) * G1 := htail0
        _ ≤ G1 * 1 * (2 * Real.exp (-(τ * ρ ^ 2) / 2 + |c| * ρ)) := by nlinarith
    · have hwi : w i = fun _ => 1 := by
        funext t; simp only [hw]; rw [if_neg hij, if_neg hik, one_mul]
      rw [hwi, if_neg hij, if_neg hik]
      simp only [mul_one, le_refl, hG1def]
  calc ∫ x, gwt τ x * (Real.exp (c * x j) * (if ρ < |x k| then 1 else 0))
      = ∫ x, gwt τ x * ∏ i, w i (x i) := by simp only [hprod]
    _ = ∏ i, ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) * w i t := integral_gwt_mul_prod τ w
    _ ≤ ∏ i, (G1 * (if i = j then Real.exp (c ^ 2 / (2 * τ)) else 1) *
          (if i = k then 2 * Real.exp (-(τ * ρ ^ 2) / 2 + |c| * ρ) else 1)) := by
        refine prod_le_prod₀ (fun i _ => ?_) fun i _ => hb i
        refine integral_nonneg fun t => mul_nonneg (Real.exp_pos _).le ?_
        simp only [hw]; split_ifs <;> positivity
    _ = G1 ^ m * Real.exp (c ^ 2 / (2 * τ)) * (2 * Real.exp (-(τ * ρ ^ 2) / 2 + |c| * ρ)) := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_ite_eq', prod_ite_eq']
        simp
    _ = 2 * Real.exp (-(τ * ρ ^ 2) / 2 + |c| * ρ + c ^ 2 / (2 * τ)) * G1 ^ m := by
        rw [Real.exp_add (-(τ * ρ ^ 2) / 2 + |c| * ρ)]; ring

/-- `∫ e^{−τ|x|²/2} e^{c x_j} = e^{c²/(2τ)} (∫ e^{−τt²/2})^m`. -/
theorem integral_gwt_exp {τ : ℝ} (hτ : 0 < τ) (c : ℝ) (j : Fin m) :
    ∫ x, gwt τ x * Real.exp (c * x j) = Real.exp (c ^ 2 / (2 * τ)) * (∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2)) ^ m := by
  set w : Fin m → ℝ → ℝ := fun i t => if i = j then Real.exp (c * t) else 1 with hw
  have hprod : ∀ x : Fin m → ℝ, ∏ i, w i (x i) = Real.exp (c * x j) := fun x => by
    simp [hw, prod_ite_eq']
  calc ∫ x, gwt τ x * Real.exp (c * x j) = ∫ x, gwt τ x * ∏ i, w i (x i) := by simp only [hprod]
    _ = ∏ i, ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) * w i t := integral_gwt_mul_prod τ w
    _ = ∏ i, (if i = j then Real.exp (c ^ 2 / (2 * τ)) else 1) * ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) := by
        refine prod_congr rfl fun i _ => ?_
        by_cases h : i = j
        · simp [hw, h, gauss_exp_1d hτ]
        · simp [hw, h]
    _ = _ := by rw [prod_mul_distrib, prod_ite_eq', prod_const, card_univ, Fintype.card_fin]; simp

theorem integrable_gwt_exp {τ : ℝ} (hτ : 0 < τ) (c : ℝ) (j : Fin m) :
    Integrable fun x : Fin m → ℝ => gwt τ x * Real.exp (c * x j) := by
  have h := Integrable.fintype_prod (μ := fun _ => (volume : Measure ℝ)) (f := fun (i : Fin m) t => Real.exp (-(τ * t ^ 2) / 2) *
    (if i = j then Real.exp (c * t) else 1)) fun i => by
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]; exact integrable_gauss_exp hτ c
      · simp only [hij, ↓reduceIte, mul_one]; exact integrable_gauss1 hτ
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [gwt_eq_prod, ← prod_mul_distrib.symm, prod_mul_distrib, prod_ite_eq', mem_univ, ↓reduceIte]

end MainAux

end RegularSampling.IM
