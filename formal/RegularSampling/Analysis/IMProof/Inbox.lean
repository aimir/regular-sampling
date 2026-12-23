/-
  [IM] Theorem `inbox` (§5.1), through the proof of Theorem `genbox` (§3) with `𝒞 = U_m(ρ)` and `γ ≡ 0`.
  With `τ = Λm`, `θ = Tφ` and `X̂` the Gaussian with density `∝ e^{−τ|φ|²/2}` truncated to `U_m(ρ)`:
  1. `box_change`: `∫_{𝓑₀} F_β = |T| ∫_{U(ρ)} e^{−τ|φ|²/2} dφ · E e^{R(TX̂)}` (`F_β = e^{−θᵀQ_wθ/2 + R(θ)}` on `𝓑₀`);
  2. `gauss_box`: `|T| ∫_{U(ρ)} e^{−τ|φ|²/2} = (1 + O(m^{−p})) ∫ e^{−θᵀQ_wθ/2}`;
  3. `applydaughter`: `E e^{R(TX̂)} = (1 + O(m^{−p})) exp(Σ_{r≤r₁} κ_r(R(TX̂))/r!)` ([IM] Lemma `applydaughter`);
  4. `truncatedsum`: the cumulant sum equals that of `R_{ℓ₁}(Y)`, `Y ~ N(0, Q_w⁻¹)`, up to `O(m^{−p})`
     ([IM] Lemma `truncatedsum`);
  5. `cum_trunc`: `ℓ₁ → ℓ₀` ([IM] Theorem `genbox`, by `cumdiff`);
  6. `cum_drop`: the cumulants `r₀ < r ≤ r₁` are `O(m^{−p})` ([IM] Theorem `inbox`, by Lemma `better`).
  `inbox` is proved from these six leaves.
-/
import RegularSampling.Analysis.IMProof.InboxDefs
import RegularSampling.Analysis.IMProof.ApplyDaughter
import RegularSampling.Analysis.IMProof.TruncSum

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MeasureTheory CumAux

variable {m : ℕ}

/-! ### `F_β = exp(−θᵀQ_wθ/2 + R)` near `0` -/

theorem sum_adj_swap (G : Host m) (g : Fin m → Fin m → ℝ) :
    ∑ j, ∑ k ∈ univ.filter (fun k => G.adj j k = true), g j k =
      ∑ j, ∑ k ∈ univ.filter (fun k => G.adj j k = true), g k j := by
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [G.symm]

/-- `Σ_{jk∈G} λ_jk (θ_j + θ_k) = Σ_j (Σ_{k∼j} λ_jk) θ_j`. -/
theorem sum_edges_lin (G : Host m) (β θ : Fin m → ℝ) :
    ∑ p ∈ FourierAux.edges G, lam β p.1 p.2 * (θ p.1 + θ p.2) =
      ∑ j, (∑ k ∈ univ.filter (fun k => G.adj j k = true), lam β j k) * θ j := by
  have h2 := ElemAux.sum_adj_eq_two_mul G (fun j k => lam β j k * (θ j + θ k))
    (fun j k => by rw [lam_symm, add_comm (θ j)])
  have hsw := sum_adj_swap G (fun j k => lam β j k * θ j)
  have hsw' : ∑ j, ∑ k ∈ univ.filter (fun k => G.adj j k = true), lam β j k * θ k =
      ∑ j, ∑ k ∈ univ.filter (fun k => G.adj j k = true), lam β j k * θ j := by
    rw [hsw]; exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [lam_symm]
  have h3 : ∑ j, ∑ k ∈ univ.filter (fun k => G.adj j k = true), lam β j k * (θ j + θ k) =
      2 * ∑ j, (∑ k ∈ univ.filter (fun k => G.adj j k = true), lam β j k) * θ j := by
    simp only [mul_add, sum_add_distrib, hsw', sum_mul]
    ring
  linarith

/-- `θᵀ Q_w θ = Σ_{jk∈G} λ_jk(1 − λ_jk)(θ_j + θ_k)²`. -/
theorem qf_Qw (G : Host m) (β θ : Fin m → ℝ) :
    GaussAux.qf (Qw G β) θ =
      ∑ p ∈ FourierAux.edges G, lam β p.1 p.2 * (1 - lam β p.1 p.2) * (θ p.1 + θ p.2) ^ 2 := by
  set w : Fin m → Fin m → ℝ := fun j k => if G.adj j k = true then lam β j k * (1 - lam β j k) else 0 with hw
  have hwsymm : ∀ j k, w j k = w k j := fun j k => by simp only [hw, G.symm j k, lam_symm β j k]
  have h1 : GaussAux.qf (Qw G β) θ = ∑ j, θ j * (slap w).mulVec θ j := by
    unfold GaussAux.qf; rw [Qw_eq_slap, ← hw]; simp [dotProduct]
  rw [h1, MVAux.quad_form w hwsymm θ]
  have h2 : ∀ j, ∑ k ∈ univ.erase j, w j k * (θ j + θ k) ^ 2 =
      ∑ k ∈ univ.filter (fun k => G.adj j k = true), lam β j k * (1 - lam β j k) * (θ j + θ k) ^ 2 := fun j => by
    rw [sum_erase univ (by simp [hw, G.loopless j]), sum_filter]
    exact sum_congr rfl fun k _ => by simp only [hw]; split_ifs <;> ring
  simp only [h2]
  rw [ElemAux.sum_adj_eq_two_mul G (fun j k => lam β j k * (1 - lam β j k) * (θ j + θ k) ^ 2)
    (fun j k => by rw [lam_symm, add_comm (θ j)])]
  ring

/-- **`F_β(θ) = exp(−θᵀQ_wθ/2 + R(θ))`** when `|θ_j + θ_k| ≤ 1` on the edges (each factor is `exp f_λ`). -/
theorem Fbeta_eq_exp (G : Host m) (y : Fin m → ℕ) (β θ : Fin m → ℝ)
    (hθ : ∀ p ∈ FourierAux.edges G, |θ p.1 + θ p.2| ≤ 1) :
    FourierAux.Fbeta G y β θ = Complex.exp (-((GaussAux.qf (Qw G β) θ / 2 : ℝ) : ℂ) + Rfull G y β θ) := by
  have hfac : ∀ p ∈ FourierAux.edges G,
      (1 + (lam β p.1 p.2 : ℂ) * (Complex.exp (Complex.I * ((θ p.1 : ℂ) + θ p.2)) - 1)) =
        Complex.exp (ElemAux.fl (lam β p.1 p.2) ((θ p.1 : ℂ) + θ p.2)) := fun p hp => by
    unfold ElemAux.fl
    rw [Complex.exp_log]
    intro h0
    have hn := ElemAux.normSq_factor (lam β p.1 p.2) (θ p.1 + θ p.2)
    push_cast at hn
    rw [h0, norm_zero] at hn
    have hl := lam_mem β p.1 p.2
    have hcos : 1 / 2 ≤ Real.cos (θ p.1 + θ p.2) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := θ p.1 + θ p.2)
      have h2 := hθ p hp
      have h3 : (θ p.1 + θ p.2) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h2
      linarith
    have hll : lam β p.1 p.2 * (1 - lam β p.1 p.2) ≤ 1 / 4 := by nlinarith [sq_nonneg (lam β p.1 p.2 - 1 / 2)]
    have hl0 : 0 ≤ lam β p.1 p.2 * (1 - lam β p.1 p.2) := mul_nonneg hl.1.le (by linarith [hl.2])
    nlinarith
  unfold FourierAux.Fbeta
  rw [prod_congr rfl hfac, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  have hfl : ∀ p ∈ FourierAux.edges G, ElemAux.fl (lam β p.1 p.2) ((θ p.1 : ℂ) + θ p.2) =
      f3 (lam β p.1 p.2) ((θ p.1 : ℂ) + θ p.2) + Complex.I * ((lam β p.1 p.2 * (θ p.1 + θ p.2) : ℝ) : ℂ) -
        ((lam β p.1 p.2 * (1 - lam β p.1 p.2) * (θ p.1 + θ p.2) ^ 2 : ℝ) : ℂ) / 2 := fun p _ => by
    unfold f3; push_cast; ring
  rw [sum_congr rfl hfl, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_div, ← Complex.ofReal_sum,
    ← Complex.ofReal_sum, sum_edges_lin, ← qf_Qw]
  unfold Rfull delta
  push_cast
  rw [show ∑ j, ((∑ k ∈ univ.filter (fun k => G.adj j k = true), (lam β j k : ℂ)) - (y j : ℂ)) * (θ j : ℂ) =
      ∑ j, (∑ k ∈ univ.filter (fun k => G.adj j k = true), (lam β j k : ℂ)) * θ j - ∑ j, (y j : ℂ) * θ j by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring]
  ring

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

/-! ### The six steps (leaves) -/

section Leaves

variable (p : ℕ) (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C)
include hσ0 hσ1 hB hC

set_option linter.unusedSectionVars false in
/-- **Step 1.** Change of variables `θ = Tφ` (`|T| = |det T|`), and `F_β(Tφ) = e^{−τ|φ|²/2 + R(Tφ)}` on `U(ρ)`, since
`TᵀQ_wT = τI` and `|θ_j + θ_k| = O(ρ)` is small. -/
theorem box_change : BoxEv p a b σ B C fun {m} G y β T ε _ =>
    ∫ t in B0 T (rho G y ε), FourierAux.Fbeta G y β t =
      ((|T.det| * ∫ x in cube m (rho G y ε), gwt (bigLambda G y * m) x : ℝ) : ℂ) *
        Ehat (bigLambda G y * m) (rho G y ε) (fun φ => Complex.exp (Rfull G y β (T *ᵥ φ))) := by
  intro K
  obtain ⟨ε₀, hε₀, hrs⟩ := rho_eventually_le (a := a) (b := b) (C := C) hσ0 hB (1 / (2 * |K| + 1)) (by positivity)
  refine ⟨ε₀, hε₀, fun ε hε hεle => ?_⟩
  obtain ⟨m₀, hm₀⟩ := hrs ε hε hεle
  refine ⟨max m₀ 1, 0, fun m hm G y β hcore T hT => ?_⟩
  beta_reduce
  have hmpos : 0 < m := by omega
  obtain ⟨hρpos, hρle⟩ := hm₀ m (by omega) G y β hcore
  have hΛ := bigLambda_pos_of_core hcore hB hmpos
  have hτ : 0 < bigLambda G y * m := mul_pos hΛ (by exact_mod_cast hmpos)
  have hdet : T.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hT.diag
    rw [det_mul, det_mul, det_one, h0, mul_zero] at h
    exact zero_ne_one h
  have hTQT : T.transpose * Qw G β * T = (bigLambda G y * m) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have h := congrArg (fun A => (bigLambda G y * m) • A) hT.diag
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul] at h
    exact h
  have hK0 : 0 ≤ K := (sum_nonneg fun k _ => abs_nonneg _).trans (hT.row ⟨0, hmpos⟩)
  have hpre : (fun φ => T *ᵥ φ) ⁻¹' B0 T (rho G y ε) = cube m (rho G y ε) := by
    ext φ
    simp only [B0, cube, Set.mem_preimage, Set.mem_ofPred_eq, mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc, abs_le]
  have hB0meas : MeasurableSet (B0 T (rho G y ε)) := by
    have : B0 T (rho G y ε) = ⋂ j, {θ | |(T⁻¹ *ᵥ θ) j| ≤ rho G y ε} := by ext θ; simp [B0]
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) measurable_const
  have hFc : Continuous (FourierAux.Fbeta G y β) := by unfold FourierAux.Fbeta; fun_prop
  have hcov := setIntegral_comp_mulVec hdet hB0meas hFc.aestronglyMeasurable
  rw [hpre] at hcov
  have hqf : ∀ φ : Fin m → ℝ, GaussAux.qf (Qw G β) (T *ᵥ φ) = bigLambda G y * m * ∑ j, φ j ^ 2 := fun φ => by
    unfold GaussAux.qf
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec,
      hTQT, smul_mulVec, one_mulVec, smul_dotProduct, smul_eq_mul]
    simp [dotProduct, sq]
  have hpt : ∀ φ ∈ cube m (rho G y ε), FourierAux.Fbeta G y β (T *ᵥ φ) =
      Complex.exp (Rfull G y β (T *ᵥ φ)) * (gwt (bigLambda G y * m) φ : ℂ) := fun φ hφ => by
    have hsmall : ∀ q ∈ FourierAux.edges G, |(T *ᵥ φ) q.1 + (T *ᵥ φ) q.2| ≤ 1 := fun q _ => by
      have h1 := mulVec_abs_le hρpos.le hT.row hφ q.1
      have h2 := mulVec_abs_le hρpos.le hT.row hφ q.2
      have h3 : K * rho G y ε ≤ |K| * (1 / (2 * |K| + 1)) := by
        rw [abs_of_nonneg hK0]; exact mul_le_mul_of_nonneg_left (by simpa [abs_of_nonneg hK0] using hρle) hK0
      have h4 : |K| * (1 / (2 * |K| + 1)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
      calc |(T *ᵥ φ) q.1 + (T *ᵥ φ) q.2| ≤ |(T *ᵥ φ) q.1| + |(T *ᵥ φ) q.2| := abs_add_le _ _
        _ ≤ 1 := by linarith
    rw [Fbeta_eq_exp G y β _ hsmall, hqf, Complex.exp_add, mul_comm, gwt, Complex.ofReal_exp]
    congr 2
    push_cast; ring
  have hI := integral_cube_gwt_pos (m := m) (bigLambda G y * m) hρpos
  have hint : ∫ φ in cube m (rho G y ε), FourierAux.Fbeta G y β (T *ᵥ φ) =
      ∫ φ in cube m (rho G y ε), Complex.exp (Rfull G y β (T *ᵥ φ)) * (gwt (bigLambda G y * m) φ : ℂ) :=
    setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc) hpt
  have hd : |T.det| ≠ 0 := abs_ne_zero.mpr hdet
  have hmain : ∫ t in B0 T (rho G y ε), FourierAux.Fbeta G y β t =
      ((|T.det| : ℝ) : ℂ) * ∫ φ in cube m (rho G y ε), Complex.exp (Rfull G y β (T *ᵥ φ)) * (gwt (bigLambda G y * m) φ : ℂ) := by
    rw [← hint, hcov, Complex.real_smul, ← mul_assoc]
    push_cast
    rw [mul_inv_cancel₀ (by exact_mod_cast hd), one_mul]
  rw [hmain]
  unfold Ehat
  have hI' : ((∫ x in cube m (rho G y ε), gwt (bigLambda G y * m) x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hI.ne'
  push_cast
  field_simp

set_option linter.unusedSectionVars false in
/-- **Step 2.** `|T| ∫_{U(ρ)} e^{−τ|φ|²/2} = (1 + η) ∫ e^{−θᵀQ_wθ/2}` with `|η| = O(m^{−p})`: the full integral is
`|T| (2π/τ)^{m/2} = (2π)^{m/2} |Q_w|^{−1/2}`, and the Gaussian tail outside `U(ρ)` is `≤ 2m e^{−τρ²/2} = 2m e^{−m^{2ε}/2}`. -/
theorem gauss_box : BoxEv p a b σ B C fun {m} G y β T ε e =>
    ∃ η : ℝ, |η| ≤ e ∧ |T.det| * ∫ x in cube m (rho G y ε), gwt (bigLambda G y * m) x =
      (∫ x, GaussAux.gw (Qw G β) x) * (1 + η) := by
  intro K
  refine ⟨1, one_pos, fun ε hε _ => ?_⟩
  obtain ⟨m₀, hm₀⟩ := eventually_rpow_mul_exp_le (1 + (p : ℝ)) (c := 1 / 2) (ε := 2 * ε) (δ := 1) (by norm_num)
    (by linarith) one_pos
  refine ⟨max m₀ 1, 2, fun m hm G y β hcore T hT => ?_⟩
  beta_reduce
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hΛ := bigLambda_pos_of_core hcore hB hmpos
  have hτ : 0 < bigLambda G y * m := mul_pos hΛ hmr
  have hρpos : 0 < rho G y ε := rho_pos_of_core hcore hB hmpos ε
  have hdet : T.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hT.diag
    rw [det_mul, det_mul, det_one, h0, mul_zero] at h
    exact zero_ne_one h
  have hTQT : T.transpose * Qw G β * T = (bigLambda G y * m) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have h := congrArg (fun A => (bigLambda G y * m) • A) hT.diag
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul] at h
    exact h
  set τ := bigLambda G y * m with hτdef
  set ρ := rho G y ε with hρdef
  set G1 := ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) with hG1def
  have hG1pos : 0 < G1 := by
    have h := integral_gaussian (τ / 2)
    have he : (fun t : ℝ => Real.exp (-(τ * t ^ 2) / 2)) = fun t => Real.exp (-(τ / 2) * t ^ 2) := by
      funext t; ring_nf
    rw [hG1def, he, h]
    exact Real.sqrt_pos.mpr (div_pos Real.pi_pos (by positivity))
  have hfull : ∫ x : Fin m → ℝ, gwt τ x = G1 ^ m := by
    simp only [gwt_eq_prod]
    rw [integral_fintype_prod_volume_eq_prod (f := fun _ t => Real.exp (-(τ * t ^ 2) / 2)), prod_const, card_univ,
      Fintype.card_fin]
  have hgwT : ∀ φ : Fin m → ℝ, GaussAux.gw (Qw G β) (T *ᵥ φ) = gwt τ φ := fun φ => by
    have hq : GaussAux.qf (Qw G β) (T *ᵥ φ) = τ * ∑ j, φ j ^ 2 := by
      unfold GaussAux.qf
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec,
        hTQT, smul_mulVec, one_mulVec, smul_dotProduct, smul_eq_mul]
      simp [dotProduct, sq]
    unfold GaussAux.gw gwt
    rw [hq]
  have hgw : ∫ x, GaussAux.gw (Qw G β) x = |T.det| * G1 ^ m := by
    have hc : Continuous (GaussAux.gw (Qw G β)) := by unfold GaussAux.gw GaussAux.qf; fun_prop
    have h := setIntegral_comp_mulVec hdet MeasurableSet.univ hc.aestronglyMeasurable
    simp only [Set.preimage_univ, Measure.restrict_univ, hgwT, smul_eq_mul, hfull] at h
    rw [h]; field_simp
  have hgwti : Integrable (gwt (m := m) τ) := by
    have hgi : Integrable (fun t : ℝ => Real.exp (-(τ * t ^ 2) / 2)) := by
      have := integrable_exp_neg_mul_sq (b := τ / 2) (by positivity)
      exact this.congr (Filter.Eventually.of_forall fun t => by ring_nf)
    have := Integrable.fintype_prod (f := fun (_ : Fin m) t => Real.exp (-(τ * t ^ 2) / 2)) fun _ => hgi
    exact this.congr (Filter.Eventually.of_forall fun x => (gwt_eq_prod τ x).symm)
  have hcube_meas : MeasurableSet (cube m ρ) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hsplit := integral_add_compl hcube_meas hgwti
  set Tl := ∫ x in (cube m ρ)ᶜ, gwt τ x with hTl
  have hTl0 : 0 ≤ Tl := setIntegral_nonneg hcube_meas.compl fun x _ => (Real.exp_pos _).le
  have hTlb : Tl ≤ m * (2 * Real.exp (-(τ * ρ ^ 2) / 2)) * G1 ^ m := gauss_tail_cube hτ hρpos.le
  have hG1m : 0 < G1 ^ m := pow_pos hG1pos m
  refine ⟨-Tl / G1 ^ m, ?_, ?_⟩
  · rw [abs_div, abs_neg, abs_of_nonneg hTl0, abs_of_pos hG1m, div_le_iff₀ hG1m]
    have hτρ : τ * ρ ^ 2 = (m : ℝ) ^ (2 * ε) := by
      rw [hρdef, rho_sq hΛ hmpos ε, hτdef]
      have e : (m : ℝ) * (m : ℝ) ^ (-1 + 2 * ε) = (m : ℝ) ^ (2 * ε) := by
        rw [mul_comm, ← Real.rpow_add_one hmr.ne']; congr 1; ring
      rw [← e]; field_simp
    have hA := hm₀ m (by omega)
    have hexp : (m : ℝ) * Real.exp (-(τ * ρ ^ 2) / 2) ≤ (m : ℝ) ^ (-(p : ℝ)) := by
      have e1 : Real.exp (-(τ * ρ ^ 2) / 2) = Real.exp (-(1 / 2 * (m : ℝ) ^ (2 * ε))) := by
        rw [hτρ]; congr 1; ring
      have e2 : (m : ℝ) = (m : ℝ) ^ (1 + (p : ℝ)) * (m : ℝ) ^ (-(p : ℝ)) := by
        rw [← Real.rpow_add hmr]; simp
      rw [e1]
      calc (m : ℝ) * Real.exp (-(1 / 2 * (m : ℝ) ^ (2 * ε)))
          = ((m : ℝ) ^ (1 + (p : ℝ)) * Real.exp (-(1 / 2 * (m : ℝ) ^ (2 * ε)))) * (m : ℝ) ^ (-(p : ℝ)) := by
            rw [mul_right_comm, ← e2]
        _ ≤ 1 * (m : ℝ) ^ (-(p : ℝ)) := mul_le_mul_of_nonneg_right hA (by positivity)
        _ = (m : ℝ) ^ (-(p : ℝ)) := one_mul _
    calc Tl ≤ m * (2 * Real.exp (-(τ * ρ ^ 2) / 2)) * G1 ^ m := hTlb
      _ = 2 * ((m : ℝ) * Real.exp (-(τ * ρ ^ 2) / 2)) * G1 ^ m := by ring
      _ ≤ 2 * (m : ℝ) ^ (-(p : ℝ)) * G1 ^ m := by gcongr
  · rw [hgw]
    have hc : ∫ x in cube m ρ, gwt τ x = G1 ^ m - Tl := by linarith [hsplit, hfull]
    rw [hc]
    field_simp
    ring

/-- **Step 3 ([IM] Lemma `applydaughter`).** From the daughter theorem ([Isaev, arXiv:2508.16952, Theorem 1.2]) with
`Δ̂_t` bounded by `Deltabound`; proved in `ApplyDaughter.lean`. -/
theorem applydaughter : BoxEv p a b σ B C fun {m} G y β T ε e =>
    ∃ η : ℂ, ‖η‖ ≤ e ∧ Ehat (bigLambda G y * m) (rho G y ε) (fun φ => Complex.exp (Rfull G y β (T *ᵥ φ))) =
      Complex.exp (∑ r ∈ Icc 1 (r1 p σ),
        cumHat (bigLambda G y * m) (rho G y ε) (fun φ => Rfull G y β (T *ᵥ φ)) r / r.factorial) * (1 + η) :=
  applydaughter_proof p a b σ B C hσ0 hσ1 hB hC

/-- **Step 4 ([IM] Lemma `truncatedsum`).** Truncate `R` to `R_{ℓ₁}` and replace `TX̂` by `TX ~ N(0, Q_w⁻¹)` (the
moments of the truncated and full Gaussians differ by `e^{−Ω(m^{2ε})}`, [mother, Lemma 4.1]); proved in
`TruncSum.lean`. -/
theorem truncatedsum : BoxEv p a b σ B C fun {m} G y β T ε e =>
    ∃ η : ℂ, ‖η‖ ≤ e ∧
      ∑ r ∈ Icc 1 (r1 p σ), cumHat (bigLambda G y * m) (rho G y ε) (fun φ => Rfull G y β (T *ᵥ φ)) r / r.factorial =
        ∑ r ∈ Icc 1 (r1 p σ), kappa G y β (ell1 p σ) r / r.factorial + η :=
  truncatedsum_proof p a b σ B C hσ0 hσ1 hB hC

end Leaves

/-- `r₀ = ℓ₀ − 2 ≤ r₁`. -/
theorem r0_le_r1 (p : ℕ) {σ : ℝ} (hσ0 : 0 < σ) : ell0 p σ - 2 ≤ r1 p σ := by
  unfold ell0 r1
  set x := ((1 + p : ℕ) : ℝ) / σ with hx
  have hx0 : 0 ≤ x := by positivity
  have hq := Nat.ceil_lt_add_one hx0
  apply Nat.le_floor
  have e : 4 * ((p : ℝ) + 1) / σ = 4 * x := by rw [hx]; push_cast; ring
  rw [e]
  rcases Nat.lt_or_ge (2 * ⌈x⌉₊) 2 with h | h
  · rw [Nat.sub_eq_zero_of_le h.le]; simp only [Nat.cast_zero]; positivity
  · rw [Nat.cast_sub h]; push_cast; linarith

/-- For `r > r₀ = ℓ₀ − 2`: `1 − σ⌈r/2⌉ ≤ −p`. -/
theorem exponent_drop (p : ℕ) {σ : ℝ} (hσ0 : 0 < σ) {r : ℕ} (hr : ell0 p σ - 2 < r) :
    1 - σ * ((r + 1) / 2 : ℕ) ≤ -(p : ℝ) := by
  unfold ell0 at hr
  set q := ⌈((1 + p : ℕ) : ℝ) / σ⌉₊ with hq
  have hq1 : ((1 + p : ℕ) : ℝ) / σ ≤ q := Nat.le_ceil _
  have hr2 : q ≤ (r + 1) / 2 := by omega
  have : ((1 + p : ℕ) : ℝ) ≤ σ * q := by rwa [div_le_iff₀ hσ0, mul_comm] at hq1
  have h2 : σ * (q : ℝ) ≤ σ * ((r + 1) / 2 : ℕ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hr2) hσ0.le
  push_cast at this
  linarith

/-- **Step 6 ([IM] Theorem `inbox`).** `κ_r(R_{ℓ₀}(Y)) = O(m^{1−⌈r/2⌉σ})` (Lemma `better`, `γ ≡ 0`), which is
`O(m^{−p})` for `r₀ < r ≤ r₁`. -/
theorem cum_drop (p : ℕ) (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    BoxEv p a b σ B C fun G y β _ _ e =>
      ∃ η : ℂ, ‖η‖ ≤ e ∧
        ∑ r ∈ Icc 1 (r1 p σ), kappa G y β (ell0 p σ) r / r.factorial =
          cumSum G y β (ell0 p σ) (ell0 p σ - 2) + η := by
  obtain ⟨m₀, K, hK⟩ := better a b σ B C hσ0 hσ1 hB hC (ell0 p σ) (r1 p σ)
  intro _
  refine ⟨1, one_pos, fun ε _ _ => ⟨max m₀ 1, max K 0 * (r1 p σ), fun m hm G y β hcore T _ => ?_⟩⟩
  have hx : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hx1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  set r₀ := ell0 p σ - 2
  have h01 := r0_le_r1 p hσ0
  refine ⟨∑ r ∈ Ioc r₀ (r1 p σ), kappa G y β (ell0 p σ) r / r.factorial, ?_, ?_⟩
  · calc ‖∑ r ∈ Ioc r₀ (r1 p σ), kappa G y β (ell0 p σ) r / r.factorial‖
        ≤ ∑ r ∈ Ioc r₀ (r1 p σ), ‖kappa G y β (ell0 p σ) r / r.factorial‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Ioc r₀ (r1 p σ), max K 0 * (m : ℝ) ^ (-(p : ℝ)) := by
          refine sum_le_sum fun r hr => ?_
          obtain ⟨hr1, hr2⟩ := mem_Ioc.1 hr
          have hk := hK m (by omega) G y β hcore (ell0 p σ) le_rfl r (mem_Icc.2 ⟨by omega, hr2⟩)
          have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero r)
          rw [norm_div, Complex.norm_natCast]
          calc ‖kappa G y β (ell0 p σ) r‖ / r.factorial ≤ ‖kappa G y β (ell0 p σ) r‖ :=
                div_le_self (norm_nonneg _) hfac
            _ ≤ K * (m : ℝ) ^ (1 - σ * ((r + 1) / 2 : ℕ)) := hk
            _ ≤ max K 0 * (m : ℝ) ^ (1 - σ * ((r + 1) / 2 : ℕ)) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hx _).le
            _ ≤ max K 0 * (m : ℝ) ^ (-(p : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (exponent_drop p hσ0 hr1))
                  (le_max_right _ _)
      _ = (Ioc r₀ (r1 p σ)).card * (max K 0 * (m : ℝ) ^ (-(p : ℝ))) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (r1 p σ) * (max K 0 * (m : ℝ) ^ (-(p : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (le_max_right _ _) (Real.rpow_pos_of_pos hx _).le)
          rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le _ _
      _ = max K 0 * (r1 p σ) * (m : ℝ) ^ (-(p : ℝ)) := by ring
  · rw [cumSum]
    have hI : Icc 1 (r1 p σ) = Icc 1 r₀ ∪ Ioc r₀ (r1 p σ) := by
      ext r; simp only [mem_union, mem_Icc, mem_Ioc]; omega
    rw [hI, sum_union]
    rw [disjoint_left]; intro r h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega


/-- Generic product bound for `ProdBound`. -/
theorem prodBound_gen {r ℓhat : ℕ} {x u D W G₀ : ℝ} (hx : 0 < x) (hu0 : 0 < u) (hu1 : u ≤ 1) (hD : 0 ≤ D)
    {Cb : ℕ → ℝ} (hCb : ∀ ℓ, 0 ≤ Cb ℓ) (hC2 : Cb 2 = 0) (g : ℕ → ℝ)
    (hfac : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ ℓhat → x * Cb ℓ ≤ D * u ^ g ℓ) (w : (Fin r → ℕ) → ℝ) (hw0 : ∀ ℓv, 0 ≤ w ℓv)
    (hwW : ∀ ℓv, w ℓv ≤ W)
    (hG : ∀ ℓv : Fin r → ℕ, (∀ i, 1 ≤ ℓv i ∧ ℓv i ≤ ℓhat) → Even (∑ i, ℓv i) → (∀ i, ℓv i ≠ 2) → w ℓv ≠ 0 →
      G₀ ≤ ∑ i, g (ℓv i)) :
    ProdBound r ℓhat Cb w (x ^ (-(r : ℝ)) * D ^ r * u ^ G₀ * W) := by
  intro ℓv hrange hev
  have hW : 0 ≤ W := (hw0 ℓv).trans (hwW ℓv)
  have hM : 0 ≤ x ^ (-(r : ℝ)) * D ^ r * u ^ G₀ * W := by
    have := Real.rpow_pos_of_pos hx (-(r : ℝ)); have := Real.rpow_pos_of_pos hu0 G₀; positivity
  by_cases h2 : ∃ i, ℓv i = 2
  · obtain ⟨i, hi⟩ := h2
    rw [prod_eq_zero (mem_univ i) (by rw [hi, hC2]), zero_mul]; exact hM
  push Not at h2
  by_cases hw : w ℓv = 0
  · rw [hw, mul_zero]; exact hM
  have hsum := hG ℓv hrange hev h2 hw
  have h1 : ∏ i, Cb (ℓv i) = x ^ (-(r : ℝ)) * ∏ i, (x * Cb (ℓv i)) := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← mul_assoc, Real.rpow_neg hx.le,
      Real.rpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hx.ne'), one_mul]
  have h2' : ∏ i, (x * Cb (ℓv i)) ≤ ∏ i, (D * u ^ g (ℓv i)) :=
    Finset.prod_le_prod₀ (fun i _ => mul_nonneg hx.le (hCb _)) fun i _ => hfac _ (hrange i).1 (hrange i).2
  have h3 : ∏ i, (D * u ^ g (ℓv i)) = D ^ r * u ^ (∑ i, g (ℓv i)) := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.rpow_sum_of_pos hu0]
  have h4 : u ^ (∑ i, g (ℓv i)) ≤ u ^ G₀ := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hsum
  rw [h1]
  calc x ^ (-(r : ℝ)) * (∏ i, (x * Cb (ℓv i))) * w ℓv ≤ x ^ (-(r : ℝ)) * (D ^ r * u ^ G₀) * W := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hx _).le) (hwW ℓv) (hw0 ℓv)
          (mul_nonneg (Real.rpow_pos_of_pos hx _).le (by have := Real.rpow_pos_of_pos hu0 G₀; positivity))
        rw [h3] at h2'
        exact h2'.trans (mul_le_mul_of_nonneg_left h4 (pow_nonneg hD _))
    _ = _ := by ring

/-- `h(1) = 1/2`, `h(2) = 0`, `h(ℓ) = (ℓ − 2)/2` for `ℓ ≥ 3`: `m C_ℓ = O(m^{−σ h(ℓ)})`. -/
noncomputable def hW (ℓ : ℕ) : ℝ := if ℓ = 1 then 1 / 2 else if ℓ = 2 then 0 else ((ℓ : ℝ) - 2) / 2

theorem hW_ge (ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≠ 2) : 1 / 2 ≤ hW ℓ := by
  unfold hW
  split_ifs with h
  · exact le_rfl
  · have : (3 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 3 ≤ ℓ)
    linarith

theorem CbR_factor_trunc {m : ℕ} {τ a B σ c₀ : ℝ} {ℓhat : ℕ} (hm : 1 ≤ m) (ha : 0 ≤ a) (hc₀ : 0 ≤ c₀) (hB : 0 < B)
    (hτ1 : 1 ≤ τ) (hτB : B * (m : ℝ) ^ σ ≤ τ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓh : ℓ ≤ ℓhat) :
    (m : ℝ) * CbR m a (c₀ * τ / m) τ ℓ ≤
      (a / 2 * B ^ (-(1 / 2 : ℝ)) + c₀ * (max 1 B⁻¹) ^ (ℓhat : ℝ)) * ((m : ℝ) ^ (-σ)) ^ hW ℓ := by
  have hx : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hτ : 0 < τ := by linarith
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  have hBh : 0 < B ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hB _
  have hmax : 1 ≤ max 1 B⁻¹ := le_max_left _ _
  have hD2 : 0 ≤ c₀ * (max 1 B⁻¹) ^ (ℓhat : ℝ) := mul_nonneg hc₀ (Real.rpow_nonneg (by linarith) _)
  have hu : ∀ z : ℝ, ((m : ℝ) ^ (-σ)) ^ z = (m : ℝ) ^ (σ * -z) := fun z => by
    rw [← Real.rpow_mul hx.le]; ring_nf
  rcases Nat.lt_or_ge ℓ 3 with h3 | h3
  · interval_cases ℓ
    · simp only [CbR, ite_true, hW]
      rw [hu]
      have k1 := tau_pow_le hx hB hτB (-(1 / 2 : ℝ)) (by norm_num)
      have e : (m : ℝ) * (a / (2 * m * Real.sqrt τ)) = a / 2 * τ ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hτ.le]; field_simp
      rw [e]
      calc a / 2 * τ ^ (-(1 / 2 : ℝ)) ≤ a / 2 * (B ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (σ * -(1 / 2))) :=
            mul_le_mul_of_nonneg_left k1 (by linarith)
        _ ≤ (a / 2 * B ^ (-(1 / 2 : ℝ)) + c₀ * (max 1 B⁻¹) ^ (ℓhat : ℝ)) * (m : ℝ) ^ (σ * -(1 / 2)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hx _).le
    · simp only [CbR]; norm_num
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (Real.rpow_pos_of_pos hx _).le _)
  · simp only [CbR, show ℓ ≠ 1 by omega, show ℓ ≠ 2 by omega, ite_false, hW]
    rw [hu]
    set z := ((ℓ : ℝ) - 2) / 2 with hz
    have hz0 : 0 ≤ z := by
      have : (3 : ℝ) ≤ ℓ := by exact_mod_cast h3
      rw [hz]; linarith
    have hzl : z ≤ ℓhat := by
      have : (ℓ : ℝ) ≤ ℓhat := by exact_mod_cast hℓh
      rw [hz]; linarith
    -- `m C_ℓ = c₀ τ^{−z}`
    have e : (m : ℝ) * (c₀ * τ / m / Real.sqrt τ ^ ℓ) = c₀ * τ ^ (-z) := by
      have h1 : Real.sqrt τ ^ ℓ = τ ^ ((ℓ : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; ring_nf
      have h2 : τ ^ (-z) = τ / τ ^ ((ℓ : ℝ) / 2) := by
        rw [hz, show -(((ℓ : ℝ) - 2) / 2) = 1 - (ℓ : ℝ) / 2 by ring, Real.rpow_sub hτ, Real.rpow_one]
      rw [h1, h2]; field_simp
    rw [e]
    have k := tau_pow_le hx hB hτB (-z) (by linarith)
    have hBz : B ^ (-z) ≤ (max 1 B⁻¹) ^ (ℓhat : ℝ) := by
      calc B ^ (-z) = B⁻¹ ^ z := by rw [Real.rpow_neg hB.le, Real.inv_rpow hB.le]
        _ ≤ (max 1 B⁻¹) ^ z := Real.rpow_le_rpow (inv_pos.2 hB).le (le_max_right _ _) hz0
        _ ≤ (max 1 B⁻¹) ^ (ℓhat : ℝ) := Real.rpow_le_rpow_of_exponent_le hmax hzl
    calc c₀ * τ ^ (-z) ≤ c₀ * (B ^ (-z) * (m : ℝ) ^ (σ * -z)) := mul_le_mul_of_nonneg_left k hc₀
      _ ≤ c₀ * ((max 1 B⁻¹) ^ (ℓhat : ℝ) * (m : ℝ) ^ (σ * -z)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBz (Real.rpow_pos_of_pos hx _).le) hc₀
      _ ≤ (a / 2 * B ^ (-(1 / 2 : ℝ)) + c₀ * (max 1 B⁻¹) ^ (ℓhat : ℝ)) * (m : ℝ) ^ (σ * -z) := by
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hx _).le
          have : 0 ≤ a / 2 * B ^ (-(1 / 2 : ℝ)) := mul_nonneg (by linarith) hBh.le
          linarith

theorem ell0_le_ell1 (p : ℕ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) : ell0 p σ ≤ ell1 p σ := by
  unfold ell0 ell1
  set x := ((1 + p : ℕ) : ℝ) / σ with hx
  have hx1 : 1 ≤ x := by
    rw [hx, le_div_iff₀ hσ0]; push_cast; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  have hq := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
  apply Nat.le_floor
  have e : 11 * ((p : ℝ) + 1) / σ ^ 2 = 11 * x / σ := by rw [hx]; push_cast; field_simp; ring
  rw [e]
  have h1 : 11 * x ≤ 11 * x / σ := le_div_self (by linarith) hσ0 hσ1.le
  push_cast
  linarith

/-- The `G₀` condition for the truncation `ℓ₁ → ℓ₀`: if `Σ ℓ_i` is even, no `ℓ_i = 2`, and some `ℓ_i > ℓ₀`
(`ℓ₀` even), then `Σ_i h(ℓ_i) ≥ ℓ₀/2`. -/
theorem trunc_weight {r : ℕ} (hr : 1 ≤ r) {ℓ₀ : ℕ} (hℓ₀ : Even ℓ₀) (h2 : 2 ≤ ℓ₀) (ℓv : Fin r → ℕ)
    (hrange : ∀ i, 1 ≤ ℓv i) (hev : Even (∑ i, ℓv i)) (hno2 : ∀ i, ℓv i ≠ 2) (k : Fin r) (hk : ℓ₀ < ℓv k) :
    (ℓ₀ : ℝ) / 2 ≤ ∑ i, hW (ℓv i) := by
  have hpos : ∀ i, 0 ≤ hW (ℓv i) := fun i => le_trans (by norm_num) (hW_ge _ (hrange i) (hno2 i))
  have hk3 : 3 ≤ ℓv k := by omega
  have hWk : hW (ℓv k) = ((ℓv k : ℝ) - 2) / 2 := by
    simp only [hW, show ℓv k ≠ 1 by omega, show ℓv k ≠ 2 by omega, ite_false]
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · -- `r = 1`: `ℓ_k` is even, so `ℓ_k ≥ ℓ₀ + 2`
    have hr1 : r = 1 := by omega
    subst hr1
    have hk0 : k = 0 := Subsingleton.elim _ _
    subst hk0
    rw [Fin.sum_univ_one] at hev ⊢
    have : ℓ₀ + 2 ≤ ℓv 0 := by
      obtain ⟨a, ha⟩ := hℓ₀; obtain ⟨b, hb⟩ := hev; omega
    rw [hWk]
    have : ((ℓ₀ + 2 : ℕ) : ℝ) ≤ ℓv 0 := by exact_mod_cast this
    push_cast at this; linarith
  · -- `r ≥ 2`: `h(ℓ_k) ≥ (ℓ₀ − 1)/2` and another term `≥ 1/2`
    obtain ⟨j, hj⟩ : ∃ j : Fin r, j ≠ k := by
      by_cases h : k = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, fun h' => h h'.symm⟩
    have hsub := sum_le_sum_of_subset_of_nonneg (f := fun i => hW (ℓv i))
      (show ({k, j} : Finset (Fin r)) ⊆ univ from subset_univ _) (fun i _ _ => hpos i)
    rw [sum_pair hj.symm] at hsub
    have hj2 := hW_ge _ (hrange j) (hno2 j)
    rw [hWk] at hsub
    have : ((ℓ₀ + 1 : ℕ) : ℝ) ≤ ℓv k := by exact_mod_cast hk
    push_cast at this
    linarith

/-- **Step 5 ([IM] Theorem `genbox`).** `ℓ₁ → ℓ₀`, by Theorem `cumdiff` . -/
theorem cum_trunc (p : ℕ) (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    BoxEv p a b σ B C fun G y β _ _ e =>
      ∃ η : ℂ, ‖η‖ ≤ e ∧
        ∑ r ∈ Icc 1 (r1 p σ), kappa G y β (ell1 p σ) r / r.factorial =
          ∑ r ∈ Icc 1 (r1 p σ), kappa G y β (ell0 p σ) r / r.factorial + η := by
  obtain ⟨m₁, A, hcov⟩ := covbounds_Qw a b σ B C hσ0 hσ1 hB hC
  obtain ⟨m₂, hpar⟩ := param_bounds a b σ B C hσ0 hB hC
  set ℓ₀ := ell0 p σ with hℓ₀
  set ℓ₁ := ell1 p σ with hℓ₁
  have h01 : ℓ₀ ≤ ℓ₁ := ell0_le_ell1 p hσ0 hσ1
  have hℓ₀e : Even ℓ₀ := ⟨⌈((1 + p : ℕ) : ℝ) / σ⌉₊, by rw [hℓ₀, ell0]; ring⟩
  have hℓ₀2 : 2 ≤ ℓ₀ := by
    rw [hℓ₀, ell0]
    have : 0 < ⌈((1 + p : ℕ) : ℝ) / σ⌉₊ := Nat.ceil_pos.2 (by positivity)
    omega
  have hK : ∀ r : ℕ, ∃ K : ℝ, 1 ≤ r → ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
      (c c' : ℕ → Fin n → Fin n → ℂ) (Cb μ : ℕ → ℝ) (M : ℝ), 1 ≤ n → S.IsSymm → 0 < τ → CovBounds S τ A →
        (∀ ℓ, 0 ≤ Cb ℓ) → (∀ ℓ, 0 ≤ μ ℓ) → CoefBounds ℓ₁ c Cb → CoefBounds ℓ₁ c' Cb →
        ∑ j, ‖c 1 j j - c' 1 j j‖ ≤ μ 1 * (n : ℝ) ^ 2 * Cb 1 →
        ∑ j, ‖c 2 j j - c' 2 j j‖ ≤ μ 2 * (n : ℝ) ^ 2 * Cb 2 →
        (∀ ℓ ∈ Icc 2 ℓ₁, ∑ j, ∑ k ∈ univ.filter (j < ·), ‖c ℓ j k - c' ℓ j k‖ ≤ μ ℓ * (n : ℝ) ^ 2 * Cb ℓ) →
        ProdBound r ℓ₁ Cb (fun ℓv => ∑ i, μ (ℓv i)) M →
          ‖kappaPoly S (pairPoly τ ℓ₁ c) r - kappaPoly S (pairPoly τ ℓ₁ c') r‖ ≤ K * (n : ℝ) ^ (r + 1) * M := by
    intro r
    by_cases hr : 1 ≤ r
    · obtain ⟨K, hK⟩ := cumdiff_coef r ℓ₁ hr A
      exact ⟨K, fun _ => hK⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose Kf hKf using hK
  set c₀ := 25 * Real.exp (6 * C) with hc₀
  set D := a / 2 * B ^ (-(1 / 2 : ℝ)) + c₀ * (max 1 B⁻¹) ^ (ℓ₁ : ℝ) with hD
  intro _
  refine ⟨1, one_pos, fun ε _ _ => ⟨max (max m₁ m₂) 1, ∑ r ∈ Icc 1 (r1 p σ), |Kf r| * D ^ r * r,
    fun m hm G y β hcore T _ => ?_⟩⟩
  have hm1 : 1 ≤ m := by omega
  have hx : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hx1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  obtain ⟨hτ1, hτB, hck⟩ := hpar m (by omega) G y β hcore
  set τ := bigLambda G y * m with hτdef
  have hτ : 0 < τ := by linarith
  have ha : 0 ≤ a := (abs_nonneg _).trans (hcore.delta_inf ⟨0, by omega⟩)
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hD0 : 0 ≤ D := by
    have : 0 ≤ B ^ (-(1 / 2 : ℝ)) := (Real.rpow_pos_of_pos hB _).le
    have : 0 ≤ (max 1 B⁻¹) ^ (ℓ₁ : ℝ) := Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
    positivity
  have hcL : ∀ ℓ', 2 ≤ ℓ' → ∀ j k, ‖taylorCoeff ℓ' (lam β j k)‖ ≤ c₀ * τ / m := by
    intro ℓ' hℓ' j k
    have := hck ℓ' hℓ' j k
    rw [hτdef, mul_div_assoc, mul_div_cancel_right₀ _ hx.ne']
    linarith
  set Cb := CbR m a (c₀ * τ / m) τ with hCbdef
  have hCb0 : ∀ ℓ', 0 ≤ Cb ℓ' := by
    intro ℓ'; simp only [hCbdef, CbR]; split_ifs <;> positivity
  have hC2 : Cb 2 = 0 := by simp [hCbdef, CbR]
  have hcb₁ := coefR_bounds G y β hτ hm1 hcore.delta_inf hcL ℓ₁ ℓ₁
  have hcb₀ := coefR_bounds G y β hτ hm1 hcore.delta_inf hcL ℓ₀ ℓ₁
  set μ : ℕ → ℝ := fun ℓ => if ℓ₀ < ℓ then 1 else 0 with hμ
  have hμ0 : ∀ ℓ, 0 ≤ μ ℓ := fun ℓ => by simp only [hμ]; split_ifs <;> norm_num
  have hμ1 : ∀ ℓ, μ ℓ ≤ 1 := fun ℓ => by simp only [hμ]; split_ifs <;> norm_num
  -- the coefficient differences
  have d1 : ∑ j, ‖coefR G y β τ ℓ₁ 1 j j - coefR G y β τ ℓ₀ 1 j j‖ ≤ μ 1 * (m : ℝ) ^ 2 * Cb 1 := by
    simp [coefR_one, hμ, show ¬ ℓ₀ < 1 by omega]
  have d2 : ∑ j, ‖coefR G y β τ ℓ₁ 2 j j - coefR G y β τ ℓ₀ 2 j j‖ ≤ μ 2 * (m : ℝ) ^ 2 * Cb 2 := by
    simp [coefR_two, hC2]
  have d3 : ∀ ℓ ∈ Icc 2 ℓ₁, ∑ j, ∑ k ∈ univ.filter (j < ·),
      ‖coefR G y β τ ℓ₁ ℓ j k - coefR G y β τ ℓ₀ ℓ j k‖ ≤ μ ℓ * (m : ℝ) ^ 2 * Cb ℓ := by
    intro ℓ hℓ
    obtain ⟨hℓ2, hℓ1⟩ := mem_Icc.1 hℓ
    rcases Nat.lt_or_ge ℓ 3 with h3 | h3
    · have : ℓ = 2 := by omega
      subst this; simp [coefR_two, hC2]
    by_cases hlo : ℓ ≤ ℓ₀
    · have : ∀ j k, coefR G y β τ ℓ₁ ℓ j k = coefR G y β τ ℓ₀ ℓ j k := by
        intro j k; rw [coefR_high _ _ _ _ _ h3, coefR_high _ _ _ _ _ h3]
        simp [hlo, hℓ1]
      simp [this, hμ, show ¬ ℓ₀ < ℓ by omega]
    · have hz : ∀ j k, coefR G y β τ ℓ₀ ℓ j k = 0 := by
        intro j k; rw [coefR_high _ _ _ _ _ h3]; simp [hlo]
      simp only [hz, sub_zero, hμ, show ℓ₀ < ℓ by omega, ite_true, one_mul]
      calc ∑ j, ∑ k ∈ univ.filter (j < ·), ‖coefR G y β τ ℓ₁ ℓ j k‖
          ≤ ∑ j : Fin m, ∑ k ∈ univ.filter (j < ·), Cb ℓ :=
            sum_le_sum fun j _ => sum_le_sum fun k hk =>
              hcb₁.2.2.2 ℓ (mem_Icc.2 ⟨h3, hℓ1⟩) j k (mem_filter.1 hk).2
        _ ≤ ∑ j : Fin m, ∑ k : Fin m, Cb ℓ :=
            sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => hCb0 ℓ
        _ = (m : ℝ) ^ 2 * Cb ℓ := by simp [sum_const, card_univ]; ring
  -- the product bound
  have hpb : ∀ r, 1 ≤ r → ProdBound r ℓ₁ Cb (fun ℓv => ∑ i, μ (ℓv i))
      ((m : ℝ) ^ (-(r : ℝ)) * D ^ r * ((m : ℝ) ^ (-σ)) ^ ((ℓ₀ : ℝ) / 2) * r) := by
    intro r hr
    refine prodBound_gen hx (Real.rpow_pos_of_pos hx _) (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)) hD0
      hCb0 hC2 hW (fun ℓ h1 h2 => CbR_factor_trunc hm1 ha hc₀0 hB hτ1 hτB ℓ h1 h2) _
      (fun ℓv => sum_nonneg fun i _ => hμ0 _) (fun ℓv => ?_) (fun ℓv hrange hev hno2 hw => ?_)
    · calc ∑ i, μ (ℓv i) ≤ ∑ _i : Fin r, (1 : ℝ) := sum_le_sum fun i _ => hμ1 _
        _ = r := by simp
    · obtain ⟨k, hk⟩ : ∃ k, ℓ₀ < ℓv k := by
        by_contra hc
        push Not at hc
        exact hw (sum_eq_zero fun i _ => by simp only [hμ, show ¬ ℓ₀ < ℓv i by have := hc i; omega, ite_false])
      exact trunc_weight hr hℓ₀e hℓ₀2 ℓv (fun i => (hrange i).1) hev hno2 k hk
  refine ⟨∑ r ∈ Icc 1 (r1 p σ), (kappa G y β ℓ₁ r - kappa G y β ℓ₀ r) / r.factorial, ?_, ?_⟩
  · have hxp : 0 < (m : ℝ) ^ (-(p : ℝ)) := Real.rpow_pos_of_pos hx _
    calc ‖∑ r ∈ Icc 1 (r1 p σ), (kappa G y β ℓ₁ r - kappa G y β ℓ₀ r) / r.factorial‖
        ≤ ∑ r ∈ Icc 1 (r1 p σ), ‖(kappa G y β ℓ₁ r - kappa G y β ℓ₀ r) / r.factorial‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Icc 1 (r1 p σ), |Kf r| * D ^ r * r * (m : ℝ) ^ (-(p : ℝ)) := by
          refine sum_le_sum fun r hr => ?_
          have hr1 := (mem_Icc.1 hr).1
          have hfac : (1 : ℝ) ≤ r.factorial := by
            exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero r)
          rw [norm_div, Complex.norm_natCast]
          refine (div_le_self (norm_nonneg _) hfac).trans ?_
          rw [kappa_eq G y β hτ le_rfl, kappa_eq G y β hτ h01]
          refine (hKf r hr1 m (Qw G β)⁻¹ τ _ _ Cb μ _ hm1 (Qw_inv_symm G β) hτ (hcov m (by omega) G y β hcore)
            hCb0 hμ0 hcb₁ hcb₀ d1 d2 d3 (hpb r hr1)).trans ?_
          -- `K m^{r+1} m^{−r} D^r m^{−σℓ₀/2} r ≤ |K| D^r r m^{−p}`
          have hexp : 1 - σ * ((ℓ₀ : ℝ) / 2) ≤ -(p : ℝ) := by
            have := exponent_drop p hσ0 (r := ℓ₀ - 1) (by omega)
            have e : ((ℓ₀ - 1 + 1) / 2 : ℕ) = ℓ₀ / 2 := by congr 1; omega
            rw [e] at this
            have e2 : ((ℓ₀ / 2 : ℕ) : ℝ) = (ℓ₀ : ℝ) / 2 := by
              obtain ⟨q, hq⟩ := hℓ₀e
              rw [hq, show q + q = 2 * q by ring, Nat.mul_div_cancel_left q (by norm_num)]; push_cast; ring
            rw [e2] at this; exact this
          have e3 : (m : ℝ) ^ (r + 1) * ((m : ℝ) ^ (-(r : ℝ)) * D ^ r * ((m : ℝ) ^ (-σ)) ^ ((ℓ₀ : ℝ) / 2) * r) =
              D ^ r * r * (m : ℝ) ^ (1 - σ * ((ℓ₀ : ℝ) / 2)) := by
            rw [← Real.rpow_mul hx.le, show (1 : ℝ) - σ * ((ℓ₀ : ℝ) / 2) =
              ((r + 1 : ℕ) : ℝ) + -(r : ℝ) + -σ * ((ℓ₀ : ℝ) / 2) by push_cast; ring,
              Real.rpow_add hx, Real.rpow_add hx, Real.rpow_natCast]
            ring
          rw [mul_assoc, e3]
          have hpow : (m : ℝ) ^ (1 - σ * ((ℓ₀ : ℝ) / 2)) ≤ (m : ℝ) ^ (-(p : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hx1 hexp
          have hDr : 0 ≤ D ^ r * r := by positivity
          calc Kf r * (D ^ r * r * (m : ℝ) ^ (1 - σ * ((ℓ₀ : ℝ) / 2)))
              ≤ |Kf r| * (D ^ r * r * (m : ℝ) ^ (1 - σ * ((ℓ₀ : ℝ) / 2))) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hDr (Real.rpow_pos_of_pos hx _).le)
            _ ≤ |Kf r| * (D ^ r * r * (m : ℝ) ^ (-(p : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hDr) (abs_nonneg _)
            _ = |Kf r| * D ^ r * r * (m : ℝ) ^ (-(p : ℝ)) := by ring
      _ = (∑ r ∈ Icc 1 (r1 p σ), |Kf r| * D ^ r * r) * (m : ℝ) ^ (-(p : ℝ)) := by rw [sum_mul]
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    ring

/-- **[IM] Theorem `inbox`**: `∫_{𝓑₀} F_β = ∫ e^{−θᵀQ_wθ/2} dθ · exp(Σ_{r≤r₀} κ_r/r!) · e^θ` with `|θ| ≤ c m^{−p}`,
for every good `T` and every small enough `ε`. -/
theorem inbox (p : ℕ) (hp : 1 ≤ p) (a b σ B C K : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ),
      IMCore 2 a b σ B C G y β → ∀ T, GoodT (Qw G β) (bigLambda G y * m) K T →
        ∃ θ : ℂ, ‖θ‖ ≤ c * (m : ℝ) ^ (-(p : ℝ)) ∧
          ∫ t in B0 T (rho G y ε), FourierAux.Fbeta G y β t =
            ((∫ x, GaussAux.gw (Qw G β) x : ℝ) : ℂ) * Complex.exp (cumSum G y β (ell0 p σ) (ell0 p σ - 2)) *
              Complex.exp θ := by
  obtain ⟨ε₁, hε₁, h1⟩ := box_change p a b σ B C hσ0 hσ1 hB hC K
  obtain ⟨ε₂, hε₂, h2⟩ := gauss_box p a b σ B C hσ0 hσ1 hB hC K
  obtain ⟨ε₃, hε₃, h3⟩ := applydaughter p a b σ B C hσ0 hσ1 hB hC K
  obtain ⟨ε₄, hε₄, h4⟩ := truncatedsum p a b σ B C hσ0 hσ1 hB hC K
  obtain ⟨ε₅, hε₅, h5⟩ := cum_trunc p a b σ B C hσ0 hσ1 hB hC K
  obtain ⟨ε₆, hε₆, h6⟩ := cum_drop p a b σ B C hσ0 hσ1 hB hC K
  refine ⟨min (min (min ε₁ ε₂) (min ε₃ ε₄)) (min ε₅ ε₆), by positivity, fun ε hε hεle => ?_⟩
  simp only [le_min_iff] at hεle
  obtain ⟨⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩, ⟨e5, e6⟩⟩ := hεle
  obtain ⟨m₁, c₁, k1⟩ := h1 ε hε e1
  obtain ⟨m₂, c₂, k2⟩ := h2 ε hε e2
  obtain ⟨m₃, c₃, k3⟩ := h3 ε hε e3
  obtain ⟨m₄, c₄, k4⟩ := h4 ε hε e4
  obtain ⟨m₅, c₅, k5⟩ := h5 ε hε e5
  obtain ⟨m₆, c₆, k6⟩ := h6 ε hε e6
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨m₇, hm₇⟩ := exists_rpow_ge hp' (2 * (max c₂ 0 + max c₃ 0))
  refine ⟨max (max (max m₁ m₂) (max m₃ m₄)) (max (max m₅ m₆) (max m₇ 1)),
    max c₄ 0 + max c₅ 0 + max c₆ 0 + 3 / 2 * (max c₂ 0 + max c₃ 0), fun m hm G y β hcore T hT => ?_⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set x := (m : ℝ) ^ (-(p : ℝ)) with hxdef
  have hx : 0 < x := Real.rpow_pos_of_pos hmpos _
  have hx2 : (max c₂ 0 + max c₃ 0) * x ≤ 1 / 2 := by
    have h := hm₇ m (by omega)
    rw [hxdef, Real.rpow_neg hmpos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hmpos _)]
    linarith
  have I1 := k1 m (by omega) G y β hcore T hT
  obtain ⟨η₂, hη₂, I2⟩ := k2 m (by omega) G y β hcore T hT
  obtain ⟨η₃, hη₃, I3⟩ := k3 m (by omega) G y β hcore T hT
  obtain ⟨η₄, hη₄, I4⟩ := k4 m (by omega) G y β hcore T hT
  obtain ⟨η₅, hη₅, I5⟩ := k5 m (by omega) G y β hcore T hT
  obtain ⟨η₆, hη₆, I6⟩ := k6 m (by omega) G y β hcore T hT
  have mx : ∀ c : ℝ, c * x ≤ max c 0 * x := fun c => mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le
  have h0 : ∀ c : ℝ, 0 ≤ max c 0 * x := fun c => mul_nonneg (le_max_right _ _) hx.le
  have hη₂' : ‖(η₂ : ℂ)‖ ≤ max c₂ 0 * x := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [mx c₂]
  have hη₃' : ‖η₃‖ ≤ max c₃ 0 * x := by linarith [mx c₃]
  have hη₂h : ‖(η₂ : ℂ)‖ ≤ 1 / 2 := by linarith [h0 c₃]
  have hη₃h : ‖η₃‖ ≤ 1 / 2 := by linarith [h0 c₂]
  have hne : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → 1 + z ≠ 0 := by
    intro z hz h
    have : z = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hz; norm_num at hz
  refine ⟨η₄ + η₅ + η₆ + Complex.log (1 + η₂) + Complex.log (1 + η₃), ?_, ?_⟩
  · have l2 := Complex.norm_log_one_add_half_le_self hη₂h
    have l3 := Complex.norm_log_one_add_half_le_self hη₃h
    calc ‖η₄ + η₅ + η₆ + Complex.log (1 + η₂) + Complex.log (1 + η₃)‖
        ≤ ‖η₄‖ + ‖η₅‖ + ‖η₆‖ + ‖Complex.log (1 + η₂)‖ + ‖Complex.log (1 + η₃)‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact (norm_add₃_le).trans le_rfl
      _ ≤ max c₄ 0 * x + max c₅ 0 * x + max c₆ 0 * x + 3 / 2 * (max c₂ 0 * x) + 3 / 2 * (max c₃ 0 * x) := by
          linarith [mx c₄, mx c₅, mx c₆]
      _ = (max c₄ 0 + max c₅ 0 + max c₆ 0 + 3 / 2 * (max c₂ 0 + max c₃ 0)) * x := by ring
  · rw [I1, I2, I3, I4, I5, I6]
    simp only [Complex.exp_add, Complex.exp_log (hne _ hη₂h), Complex.exp_log (hne _ hη₃h)]
    push_cast
    ring

end MainAux

end RegularSampling.IM
