/-
  The generic truncated-Gaussian layer for [IM] Theorem `genbox` (§3; Isaev–McKay, arXiv:2508.18731,
  https://arxiv.org/abs/2508.18731), on an arbitrary box `Π_j [lo_j, hi_j]` instead of the cube `U_m(ρ)`:
  * `Eset τ S h`: the expectation of `h` under the Gaussian `∝ e^{−τ|x|²/2}` truncated to `S`;
  * `eset_sub_efull_le`: untruncation for any measurable `S ⊇ U_m(ρ)`;
  * `truncGaussI`: the one-dimensional truncated laws, whose product is the truncated Gaussian on a box;
  * `eset_daughter`: the daughter theorem ([Isaev, arXiv:2508.16952, Theorem 1.2]) for the truncated Gaussian on a
    box.
-/
import RegularSampling.Analysis.IMProof.GenR

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MeasureTheory DaughterAux

variable {m : ℕ}

/-- `E h(X̂)`, where `X̂` has density `∝ e^{−τ|x|²/2}` on `S`. -/
noncomputable def Eset (τ : ℝ) (S : Set (Fin m → ℝ)) (h : (Fin m → ℝ) → ℂ) : ℂ :=
  (∫ x in S, h x * (gwt τ x : ℂ)) / ((∫ x in S, gwt τ x : ℝ) : ℂ)

theorem ehat_eq_eset (τ ρ : ℝ) (h : (Fin m → ℝ) → ℂ) : Ehat τ ρ h = Eset τ (cube m ρ) h := rfl

theorem cube_eq_box (ρ : ℝ) : cube m ρ = box (fun _ => -ρ) (fun _ => ρ) := rfl

theorem isCompact_dbox (lo hi : Fin m → ℝ) : IsCompact (box lo hi) := isCompact_univ_pi fun _ => isCompact_Icc

theorem measurableSet_dbox (lo hi : Fin m → ℝ) : MeasurableSet (box lo hi) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem integrableOn_compact {τ : ℝ} (hτ : 0 ≤ τ) {S : Set (Fin m → ℝ)} (hSc : IsCompact S)
    {h : (Fin m → ℝ) → ℂ} (hh : Measurable h) {R : ℝ} (hR : ∀ x ∈ S, ‖h x‖ ≤ R) :
    IntegrableOn (fun x => h x * (gwt τ x : ℂ)) S := by
  refine IntegrableOn.of_bound hSc.measure_lt_top
    ((hh.mul (Complex.measurable_ofReal.comp (continuous_gwt τ).measurable)).aestronglyMeasurable) R ?_
  refine (ae_restrict_iff' hSc.measurableSet).2 (Filter.Eventually.of_forall fun x hx => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gwt_nonneg τ x)]
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR x hx)
  calc ‖h x‖ * gwt τ x ≤ R * 1 := mul_le_mul (hR x hx) (gwt_le_one hτ x) (gwt_nonneg τ x) hR0
    _ = R := mul_one R

theorem eset_norm_le {τ : ℝ} {S : Set (Fin m → ℝ)} (hSc : IsCompact S) {h : (Fin m → ℝ) → ℂ} {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ x ∈ S, ‖h x‖ ≤ R) : ‖Eset τ S h‖ ≤ R := by
  unfold Eset
  set Z := ∫ x in S, gwt τ x
  have hZ0 : 0 ≤ Z := setIntegral_nonneg hSc.measurableSet fun x _ => gwt_nonneg τ x
  have hint : IntegrableOn (fun x => R * gwt τ x) S :=
    ((continuous_const.mul (continuous_gwt τ)).continuousOn).integrableOn_compact hSc
  have hle : ‖∫ x in S, h x * (gwt τ x : ℂ)‖ ≤ ∫ x in S, R * gwt τ x := by
    refine norm_integral_le_of_norm_le hint ((ae_restrict_iff' hSc.measurableSet).2
      (Filter.Eventually.of_forall fun x hx => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gwt_nonneg τ x)]
    exact mul_le_mul_of_nonneg_right (hR x hx) (gwt_nonneg τ x)
  rw [integral_const_mul] at hle
  rcases hZ0.lt_or_eq with hZ | hZ
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZ0, div_le_iff₀ hZ]; exact hle
  · rw [← hZ]; simp [hR0]

theorem eset_sub {τ : ℝ} (hτ : 0 ≤ τ) {S : Set (Fin m → ℝ)} (hSc : IsCompact S) {h h' : (Fin m → ℝ) → ℂ}
    (hh : Measurable h) (hh' : Measurable h') {R : ℝ} (hR : ∀ x ∈ S, ‖h x‖ ≤ R) (hR' : ∀ x ∈ S, ‖h' x‖ ≤ R) :
    Eset τ S h - Eset τ S h' = Eset τ S (fun x => h x - h' x) := by
  unfold Eset
  rw [← sub_div, ← integral_sub (integrableOn_compact hτ hSc hh hR) (integrableOn_compact hτ hSc hh' hR')]
  congr 1; congr 1; funext x; ring

/-- **Untruncation** for a measurable `S ⊇ U_m(ρ)`: if `‖h(φ)‖ ≤ W Σ_j (e^{φ_j} + e^{−φ_j})`, then
`|E_S h − E h| ≤ 60 W m² e^{−τρ²/2}` once `τ ≥ 1`, `ρ ≤ 1` and `4m e^{−τρ²/2} ≤ 1`. -/
theorem eset_sub_efull_le {τ ρ W : ℝ} {S : Set (Fin m → ℝ)} (hSm : MeasurableSet S)
    (hcS : cube m ρ ⊆ S) (hm : 0 < m) (hτ : 1 ≤ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hW : 0 ≤ W)
    (hsmall : 4 * m * Real.exp (-(τ * ρ ^ 2) / 2) ≤ 1) {h : (Fin m → ℝ) → ℂ} (hh : Measurable h)
    (hbd : ∀ φ, ‖h φ‖ ≤ W * ∑ j, (Real.exp (φ j) + Real.exp (-φ j))) :
    ‖Eset τ S h - Efull τ h‖ ≤ 60 * W * (m : ℝ) ^ 2 * Real.exp (-(τ * ρ ^ 2) / 2) := by
  have hτ0 : 0 < τ := by linarith
  set E := Real.exp (-(τ * ρ ^ 2) / 2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set G1 := ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) with hG1
  have hG1p : 0 < G1 := gauss1_pos hτ0
  have hZp : 0 < G1 ^ m := pow_pos hG1p m
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hexp3 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9).le.trans (by norm_num)
  have hgc : Continuous (gwt (m := m) τ) := by unfold gwt; fun_prop
  have hgwt0 : ∀ x : Fin m → ℝ, 0 ≤ gwt τ x := fun x => (Real.exp_pos _).le
  -- the Gaussian mass
  have hgi : Integrable (gwt (m := m) τ) := by
    have := integrable_gwt_exp hτ0 0 ⟨0, hm⟩
    simp only [zero_mul, Real.exp_zero, mul_one] at this
    exact this
  have hZ : ∫ x : Fin m → ℝ, gwt τ x = G1 ^ m := by
    have := integral_gwt_exp hτ0 0 ⟨0, hm⟩
    simp only [zero_mul, Real.exp_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, one_mul] at this
    rw [this]
  have hZo : ∫ x in Sᶜ, gwt τ x ≤ m * (2 * E) * G1 ^ m := by
    refine le_trans ?_ (gauss_tail_cube hτ0 hρ0)
    exact setIntegral_mono_set hgi.integrableOn (Filter.Eventually.of_forall fun x => hgwt0 x)
      (ae_of_all _ (Set.compl_subset_compl.mpr hcS))
  have hZo0 : 0 ≤ ∫ x in (S)ᶜ, gwt τ x := setIntegral_nonneg hSm.compl fun x _ => hgwt0 x
  have hZsplit := integral_add_compl hSm hgi
  rw [hZ] at hZsplit
  -- the dominating functions
  set gfull : (Fin m → ℝ) → ℝ := fun x =>
    W * ∑ j, (gwt τ x * Real.exp (1 * x j) + gwt τ x * Real.exp (-1 * x j)) with hgfull
  have hint1 : ∀ j : Fin m, Integrable fun x : Fin m → ℝ =>
      gwt τ x * Real.exp (1 * x j) + gwt τ x * Real.exp (-1 * x j) := fun j =>
    (integrable_gwt_exp hτ0 1 j).add (integrable_gwt_exp hτ0 (-1) j)
  have hgfi : Integrable gfull :=
    (integrable_finsetSum _ fun j _ => hint1 j).const_mul W
  have hgf0 : ∀ x, 0 ≤ gfull x := fun x => mul_nonneg hW (sum_nonneg fun j _ => by
    have := hgwt0 x; positivity)
  have hpt : ∀ x, ‖h x * (gwt τ x : ℂ)‖ ≤ gfull x := fun x => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hgwt0 x)]
    calc ‖h x‖ * gwt τ x ≤ (W * ∑ j, (Real.exp (x j) + Real.exp (-x j))) * gwt τ x :=
          mul_le_mul_of_nonneg_right (hbd x) (hgwt0 x)
      _ = gfull x := by
          simp only [hgfull, one_mul, neg_one_mul, mul_assoc, sum_mul]
          congr 1; refine sum_congr rfl fun j _ => by ring
  have hmeas : AEStronglyMeasurable (fun x => h x * (gwt τ x : ℂ)) :=
    (hh.mul (Complex.measurable_ofReal.comp hgc.measurable)).aestronglyMeasurable
  have hhi : Integrable fun x => h x * (gwt τ x : ℂ) :=
    Integrable.mono' hgfi hmeas (Filter.Eventually.of_forall hpt)
  have hc3 : ∀ c : ℝ, c ^ 2 = 1 → Real.exp (c ^ 2 / (2 * τ)) ≤ 3 := fun c hc => by
    rw [hc]
    refine (Real.exp_le_exp.mpr ?_).trans hexp3
    rw [div_le_one (by positivity)]; linarith
  have hgfint : ∫ x, gfull x ≤ 6 * W * m * G1 ^ m := by
    simp only [hgfull]
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hint1 j]
    have hb : ∀ j : Fin m, ∫ x, (gwt τ x * Real.exp (1 * x j) + gwt τ x * Real.exp (-1 * x j)) ≤
        6 * G1 ^ m := fun j => by
      rw [integral_add (integrable_gwt_exp hτ0 1 j) (integrable_gwt_exp hτ0 (-1) j),
        integral_gwt_exp hτ0 1 j, integral_gwt_exp hτ0 (-1) j, ← hG1]
      have h1 := mul_le_mul_of_nonneg_right (hc3 1 (by norm_num)) hZp.le
      have h2 := mul_le_mul_of_nonneg_right (hc3 (-1) (by norm_num)) hZp.le
      linarith
    calc W * ∑ j, ∫ x, (gwt τ x * Real.exp (1 * x j) + gwt τ x * Real.exp (-1 * x j))
        ≤ W * ∑ _j : Fin m, 6 * G1 ^ m := mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hb j) hW
      _ = 6 * W * m * G1 ^ m := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- the inner integral
  have hIc : ‖∫ x in S, h x * (gwt τ x : ℂ)‖ ≤ 6 * W * m * G1 ^ m :=
    (norm_integral_le_of_norm_le hgfi.integrableOn (Filter.Eventually.of_forall hpt)).trans
      ((setIntegral_le_integral hgfi (Filter.Eventually.of_forall hgf0)).trans hgfint)
  -- the outer integral
  set gtail : (Fin m → ℝ) → ℝ := fun x => W * ∑ j, ∑ k,
    (gwt τ x * (Real.exp (1 * x j) * (if ρ < |x k| then 1 else 0)) +
      gwt τ x * (Real.exp (-1 * x j) * (if ρ < |x k| then 1 else 0))) with hgtail
  have hint2 : ∀ j k : Fin m, Integrable fun x : Fin m → ℝ =>
      gwt τ x * (Real.exp (1 * x j) * (if ρ < |x k| then 1 else 0)) +
        gwt τ x * (Real.exp (-1 * x j) * (if ρ < |x k| then 1 else 0)) := fun j k =>
    (integrable_gwt_exp_ite hτ0 ρ 1 j k).add (integrable_gwt_exp_ite hτ0 ρ (-1) j k)
  have hgti : Integrable gtail :=
    (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint2 j k).const_mul W
  have hgt0 : ∀ x, 0 ≤ gtail x := fun x => mul_nonneg hW (sum_nonneg fun j _ => sum_nonneg fun k _ => by
    have := hgwt0 x; split_ifs <;> positivity)
  have hpt2 : ∀ x ∈ (S)ᶜ, ‖h x * (gwt τ x : ℂ)‖ ≤ gtail x := fun x hx => by
    obtain ⟨k₀, hk₀⟩ : ∃ k, ρ < |x k| := by
      by_contra hne
      push_neg at hne
      exact hx (hcS (Set.mem_univ_pi.mpr fun k => Set.mem_Icc.mpr (abs_le.mp (hne k))))
    have hsum1 : 1 ≤ ∑ k, (if ρ < |x k| then (1 : ℝ) else 0) := by
      have := single_le_sum (f := fun k => if ρ < |x k| then (1 : ℝ) else 0)
        (fun k _ => by split_ifs <;> norm_num) (mem_univ k₀)
      simp only [hk₀, ↓reduceIte] at this
      exact this
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hgwt0 x)]
    have hS0 : 0 ≤ (W * ∑ j, (Real.exp (x j) + Real.exp (-x j))) * gwt τ x :=
      mul_nonneg (mul_nonneg hW (sum_nonneg fun j _ => by positivity)) (hgwt0 x)
    calc ‖h x‖ * gwt τ x ≤ (W * ∑ j, (Real.exp (x j) + Real.exp (-x j))) * gwt τ x :=
          mul_le_mul_of_nonneg_right (hbd x) (hgwt0 x)
      _ ≤ (W * ∑ j, (Real.exp (x j) + Real.exp (-x j))) * gwt τ x *
            ∑ k, (if ρ < |x k| then (1 : ℝ) else 0) := le_mul_of_one_le_right hS0 hsum1
      _ = W * ((∑ j, (Real.exp (x j) + Real.exp (-x j)) * gwt τ x) *
            ∑ k, (if ρ < |x k| then (1 : ℝ) else 0)) := by rw [← sum_mul]; ring
      _ = gtail x := by
          rw [sum_mul_sum]
          simp only [hgtail]
          congr 1
          refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
          simp only [one_mul, neg_one_mul]; ring
  have hexp9 : ∀ c : ℝ, |c| = 1 → c ^ 2 = 1 →
      Real.exp (-(τ * ρ ^ 2) / 2 + |c| * ρ + c ^ 2 / (2 * τ)) ≤ 9 * E := fun c ha hc => by
    rw [ha, hc, one_mul, Real.exp_add, Real.exp_add, ← hE]
    have e1 : Real.exp ρ ≤ 3 := (Real.exp_le_exp.mpr hρ1).trans hexp3
    have e2 : Real.exp (1 / (2 * τ)) ≤ 3 := by
      refine (Real.exp_le_exp.mpr ?_).trans hexp3
      rw [div_le_one (by positivity)]; linarith
    have e3 : Real.exp ρ * Real.exp (1 / (2 * τ)) ≤ 9 :=
      (mul_le_mul e1 e2 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
    nlinarith [Real.exp_pos ρ, Real.exp_pos (1 / (2 * τ))]
  have hgtint : ∫ x, gtail x ≤ 36 * W * (m : ℝ) ^ 2 * E * G1 ^ m := by
    simp only [hgtail]
    rw [integral_const_mul, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint2 j k]
    have hb : ∀ j k : Fin m, ∫ x, (gwt τ x * (Real.exp (1 * x j) * (if ρ < |x k| then 1 else 0)) +
        gwt τ x * (Real.exp (-1 * x j) * (if ρ < |x k| then 1 else 0))) ≤ 36 * E * G1 ^ m := fun j k => by
      rw [integral_add (integrable_gwt_exp_ite hτ0 ρ 1 j k) (integrable_gwt_exp_ite hτ0 ρ (-1) j k)]
      have h1 := integral_gwt_exp_tail hτ0 hρ0 1 j k
      have h2 := integral_gwt_exp_tail hτ0 hρ0 (-1) j k
      rw [← hG1] at h1 h2
      have e1 := mul_le_mul_of_nonneg_right (hexp9 1 (by norm_num) (by norm_num)) hZp.le
      have e2 := mul_le_mul_of_nonneg_right (hexp9 (-1) (by norm_num) (by norm_num)) hZp.le
      linarith
    calc W * ∑ j, ∫ x, ∑ k, (gwt τ x * (Real.exp (1 * x j) * (if ρ < |x k| then 1 else 0)) +
          gwt τ x * (Real.exp (-1 * x j) * (if ρ < |x k| then 1 else 0)))
        = W * ∑ j : Fin m, ∑ k : Fin m, ∫ x, (gwt τ x * (Real.exp (1 * x j) * (if ρ < |x k| then 1 else 0)) +
          gwt τ x * (Real.exp (-1 * x j) * (if ρ < |x k| then 1 else 0))) := by
          congr 1
          exact sum_congr rfl fun j _ => integral_finsetSum _ fun k _ => hint2 j k
      _ ≤ W * ∑ _j : Fin m, ∑ _k : Fin m, 36 * E * G1 ^ m :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => sum_le_sum fun k _ => hb j k) hW
      _ = 36 * W * (m : ℝ) ^ 2 * E * G1 ^ m := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hIo : ‖∫ x in (S)ᶜ, h x * (gwt τ x : ℂ)‖ ≤ 36 * W * (m : ℝ) ^ 2 * E * G1 ^ m :=
    (norm_integral_le_of_norm_le hgti.integrableOn
      ((ae_restrict_iff' hSm.compl).2 (Filter.Eventually.of_forall hpt2))).trans
      ((setIntegral_le_integral hgti (Filter.Eventually.of_forall hgt0)).trans hgtint)
  have hIsplit := integral_add_compl hSm hhi
  -- the algebra
  set Ic := ∫ x in S, h x * (gwt τ x : ℂ) with hIcdef
  set Io := ∫ x in (S)ᶜ, h x * (gwt τ x : ℂ) with hIodef
  set Zc := ∫ x in S, gwt τ x with hZcdef
  set Zo := ∫ x in (S)ᶜ, gwt τ x with hZodef
  set Z := G1 ^ m with hZdef
  have hZo2 : Zo ≤ Z / 2 := by
    have : (m : ℝ) * (2 * E) * Z ≤ Z / 2 := by nlinarith
    linarith
  have hZc : Z / 2 ≤ Zc := by linarith
  have hZcp : 0 < Zc := by linarith
  have hEh : Eset τ S h = Ic / (Zc : ℂ) := rfl
  have hEf : Efull τ h = (Ic + Io) / ((Zc + Zo : ℝ) : ℂ) := by
    unfold Efull; rw [← hIsplit, hZ, ← hZsplit]
  have hZc' : (Zc : ℂ) ≠ 0 := by exact_mod_cast hZcp.ne'
  have hZ' : ((Zc : ℂ) + Zo) ≠ 0 := by exact_mod_cast (show Zc + Zo ≠ 0 by linarith)
  have hkey : Eset τ S h - Efull τ h = (Ic * (Zo : ℂ) - Io * (Zc : ℂ)) / ((Zc * (Zc + Zo) : ℝ) : ℂ) := by
    rw [hEh, hEf]
    push_cast
    field_simp
    ring
  rw [hkey, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_le_iff₀ (by nlinarith)]
  have hnum : ‖Ic * (Zo : ℂ) - Io * (Zc : ℂ)‖ ≤ ‖Ic‖ * Zo + ‖Io‖ * Zc := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hZo0,
      Real.norm_of_nonneg hZcp.le]
  have hV : 0 ≤ W * (m : ℝ) ^ 2 * E := by positivity
  have t1 : ‖Ic‖ * Zo ≤ (6 * W * m * Z) * (m * (2 * E) * Z) :=
    mul_le_mul hIc hZo hZo0 (by positivity)
  have t1' : (6 * W * m * Z) * (m * (2 * E) * Z) = 12 * (W * (m : ℝ) ^ 2 * E) * Z * Z := by ring
  have t2 : 12 * (W * (m : ℝ) ^ 2 * E) * Z * Z ≤ 24 * (W * (m : ℝ) ^ 2 * E) * Z * Zc := by
    have := mul_le_mul_of_nonneg_left hZc (by positivity : 0 ≤ 24 * (W * (m : ℝ) ^ 2 * E) * Z)
    nlinarith
  have t3 : ‖Io‖ * Zc ≤ (36 * W * (m : ℝ) ^ 2 * E * Z) * Zc := mul_le_mul_of_nonneg_right hIo hZcp.le
  have hfin : 60 * W * (m : ℝ) ^ 2 * E * (Zc * (Zc + Zo)) = 60 * (W * (m : ℝ) ^ 2 * E) * Z * Zc := by
    rw [hZsplit]; ring
  rw [hfin]
  nlinarith

/-- The truncated Gaussian on `[a, b]` with density `∝ e^{−τx²/2}`. -/
noncomputable def truncGaussI (τ a b : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc a b)).withDensity fun x =>
    ENNReal.ofReal (Real.exp (-(τ * x ^ 2) / 2) / ∫ t in Set.Icc a b, Real.exp (-(τ * t ^ 2) / 2))

theorem gauss_Icc_pos (τ : ℝ) {a b : ℝ} (hab : a < b) : 0 < ∫ t in Set.Icc a b, Real.exp (-(τ * t ^ 2) / 2) := by
  have hec : Continuous fun x : ℝ => Real.exp (-(τ * x ^ 2) / 2) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (hec.intervalIntegrable _ _) (fun x _ => Real.exp_pos _) hab

theorem box_gwt_pos (τ : ℝ) {lo hi : Fin m → ℝ} (hlh : ∀ j, lo j < hi j) : 0 < ∫ x in box lo hi, gwt τ x := by
  have hbox : volume.restrict (box lo hi) = Measure.pi fun j => volume.restrict (Set.Icc (lo j) (hi j)) := by
    rw [volume_pi]; exact Measure.restrict_pi_pi _ _
  rw [hbox]
  simp only [gwt_eq_prod]
  rw [integral_fintype_prod_eq_prod (f := fun _ x => Real.exp (-(τ * x ^ 2) / 2))]
  exact prod_pos fun j _ => gauss_Icc_pos τ (hlh j)

/-- `X̂` on a box has independent components: each `truncGaussI τ (lo j) (hi j)` is a probability measure carried by
`[lo_j, hi_j]`, and `E_box` is the integral against their product. -/
theorem truncGaussI_facts {τ : ℝ} {lo hi : Fin m → ℝ} (hlh : ∀ j, lo j < hi j) :
    (∀ j, IsProbabilityMeasure (truncGaussI τ (lo j) (hi j))) ∧
      (∀ j, truncGaussI τ (lo j) (hi j) (Set.Icc (lo j) (hi j))ᶜ = 0) ∧
      ∀ h : (Fin m → ℝ) → ℂ, Eset τ (box lo hi) h = ∫ x, h x ∂(Measure.pi fun j => truncGaussI τ (lo j) (hi j)) := by
  have hec : Continuous fun x : ℝ => Real.exp (-(τ * x ^ 2) / 2) := by fun_prop
  set Z : Fin m → ℝ := fun j => ∫ t in Set.Icc (lo j) (hi j), Real.exp (-(τ * t ^ 2) / 2) with hZdef
  have hZ : ∀ j, 0 < Z j := fun j => gauss_Icc_pos τ (hlh j)
  set ν : Fin m → Measure ℝ := fun j => volume.restrict (Set.Icc (lo j) (hi j)) with hν
  have hdens : ∀ j, truncGaussI τ (lo j) (hi j) =
      (ν j).withDensity fun x => ENNReal.ofReal (Real.exp (-(τ * x ^ 2) / 2) / Z j) := fun j => rfl
  have hint : ∀ j, Integrable (fun x => Real.exp (-(τ * x ^ 2) / 2) / Z j) (ν j) := fun j =>
    (hec.div_const (Z j)).integrableOn_Icc
  have hmass : ∀ j s, MeasurableSet s → truncGaussI τ (lo j) (hi j) s =
      ENNReal.ofReal (∫ x in s, Real.exp (-(τ * x ^ 2) / 2) / Z j ∂(ν j)) := fun j s hs => by
    rw [hdens, withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal (hint j).restrict
      (Filter.Eventually.of_forall fun x => by have := hZ j; positivity)]
  have hprob : ∀ j, IsProbabilityMeasure (truncGaussI τ (lo j) (hi j)) := fun j => by
    constructor
    rw [hmass j _ MeasurableSet.univ, Measure.restrict_univ, integral_div]
    have : ∫ x, Real.exp (-(τ * x ^ 2) / 2) ∂(ν j) = Z j := rfl
    rw [this, div_self (hZ j).ne', ENNReal.ofReal_one]
  refine ⟨hprob, fun j => ?_, fun h => ?_⟩
  · rw [hmass j _ measurableSet_Icc.compl, hν, Measure.restrict_restrict measurableSet_Icc.compl,
      Set.compl_inter_self, Measure.restrict_empty, integral_zero_measure, ENNReal.ofReal_zero]
  have hgwt : ∀ x : Fin m → ℝ, gwt τ x = ∏ j, Real.exp (-(τ * x j ^ 2) / 2) := gwt_eq_prod τ
  have hbox : volume.restrict (box lo hi) = Measure.pi ν := by
    rw [volume_pi]; exact Measure.restrict_pi_pi _ _
  set ZZ := ∏ j, Z j with hZZ
  have hZZ0 : 0 < ZZ := prod_pos fun j _ => hZ j
  have hfac : ∀ x : Fin m → ℝ, gwt τ x / ZZ = ∏ j, Real.exp (-(τ * x j ^ 2) / 2) / Z j := fun x => by
    rw [hgwt, hZZ, prod_div_distrib]
  -- the product of the one-dimensional laws
  have hpi : (Measure.pi fun j => truncGaussI τ (lo j) (hi j)) =
      (volume.restrict (box lo hi)).withDensity fun x => ENNReal.ofReal (gwt τ x / ZZ) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), hbox, Measure.restrict_pi_pi]
    have hint' : Integrable (fun x : Fin m → ℝ => gwt τ x / ZZ) (Measure.pi fun i => (ν i).restrict (s i)) := by
      simp only [hfac]
      exact Integrable.fintype_prod (f := fun j x => Real.exp (-(τ * x ^ 2) / 2) / Z j) fun j => (hint j).restrict
    rw [← ofReal_integral_eq_lintegral_ofReal hint'
      (Filter.Eventually.of_forall fun x => div_nonneg (gwt_nonneg τ x) hZZ0.le)]
    simp only [hfac]
    rw [integral_fintype_prod_eq_prod (f := fun j x => Real.exp (-(τ * x ^ 2) / 2) / Z j),
      ENNReal.ofReal_prod_of_nonneg (fun j _ => integral_nonneg fun x => by have := hZ j; positivity)]
    exact prod_congr rfl fun j _ => (hmass j (s j) (hs j)).symm
  -- `E_box` as an integral against the product measure
  have hZm : ∫ x in box lo hi, gwt τ x = ZZ := by
    rw [hbox]
    simp only [hgwt]
    rw [integral_fintype_prod_eq_prod (f := fun _ x => Real.exp (-(τ * x ^ 2) / 2))]
  rw [hpi]
  have hnn : ∀ x : Fin m → ℝ, 0 ≤ gwt τ x / ZZ := fun x => div_nonneg (gwt_nonneg τ x) hZZ0.le
  change Eset τ (box lo hi) h = ∫ x, h x ∂(volume.restrict (box lo hi)).withDensity fun x =>
    ((Real.toNNReal (gwt τ x / ZZ) : NNReal) : ENNReal)
  have hmeas : Measurable fun x : Fin m → ℝ => gwt τ x / ZZ := by unfold gwt; fun_prop
  rw [integral_withDensity_eq_integral_smul hmeas.real_toNNReal]
  unfold Eset
  rw [hZm]
  have hZm' : ((ZZ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hZZ0.ne'
  rw [div_eq_iff hZm', ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (hnn x), Complex.real_smul]
  push_cast
  field_simp

/-- **The daughter theorem on a box** ([Isaev, arXiv:2508.16952, Theorem 1.2], `daughterthm`): for the truncated
Gaussian `X̂` on `Π_j [lo_j, hi_j]`, `E e^{g(X̂)} = (1 + κ)^m exp(Σ_{r≤s} κ_r(g(X̂))/r!)` with `|κ| ≤ e^{(100α)^{s+1}} − 1`. -/
theorem eset_daughter {τ : ℝ} {lo hi : Fin m → ℝ} (hlh : ∀ j, lo j < hi j) (g : (Fin m → ℝ) → ℂ)
    (hg : Measurable g) (M : ℝ) (hM : ∀ x ∈ box lo hi, ‖g x‖ ≤ M) (D : Finset (Fin m) → ℝ)
    (hD : DeltaBounds g (box lo hi) D) (Dh : ℕ → ℝ) (hDh : DhatBounds D Dh) (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ m)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 100) (hneed : AlphaNeed m s α Dh) :
    ∃ κ : ℂ, ‖κ‖ ≤ Real.exp ((100 * α) ^ (s + 1)) - 1 ∧
      Eset τ (box lo hi) (fun x => Complex.exp (g x)) =
        (1 + κ) ^ m * Complex.exp (∑ r ∈ Icc 1 s, cumulant (fun s' => Eset τ (box lo hi) fun x => g x ^ s') r /
          r.factorial) := by
  obtain ⟨hprob, hsupp, hE⟩ := truncGaussI_facts (τ := τ) hlh
  obtain ⟨κ, hκ, heq⟩ := daughterthm (fun j => truncGaussI τ (lo j) (hi j)) (fun j => Set.Icc (lo j) (hi j))
    (fun _ => measurableSet_Icc) hsupp g hg M hM D hD Dh hDh s hs hsn α hα0 hα1 hneed
  refine ⟨κ, hκ, ?_⟩
  rw [hE, heq]
  congr 2
  refine sum_congr rfl fun r _ => ?_
  unfold cumMeasure
  congr 2
  funext s'
  exact (hE _).symm

end MainAux

end RegularSampling.IM
