/-
  The edge function `f_μ(z) = log(1 + μ(e^{iz} − 1))` for a complex parameter `μ` ([IM] §4.3, Isaev–McKay,
  arXiv:2508.18731, https://arxiv.org/abs/2508.18731, where `μ = λ̃_jk` is not real). Write `GoodMu μ` for
  `|μ| ≤ 0.55 ∨ |1 − μ| ≤ 0.55`. Then on the closed unit disc `1 + μ(e^{iz} − 1)` lies in the slit plane, so `f_μ` is
  analytic there, and by Cauchy estimates on the unit circle its Taylor coefficients `c_ℓ(μ)` satisfy:
  * `c₀ = 0`, `c₁ = iμ`, `c₂ = −μ(1 − μ)/2`;
  * `|c_ℓ(μ)| ≤ 18|μ|` when `|μ| ≤ 0.55`, and `|c_ℓ(μ)| ≤ 18|1 − μ|` for `ℓ ≥ 2` when `|1 − μ| ≤ 0.55`
    (from `f_μ(z) − iz = f_{1−μ}(−z)`);
  * `|c_ℓ(μ) − c_ℓ(μ′)| ≤ 32|μ − μ′|` when `μ, μ′` lie in the same one of the two discs.
-/
import RegularSampling.Analysis.IMProof.Taylor
import RegularSampling.Analysis.IMProof.InboxDefs
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Calculus.MeanValue

namespace RegularSampling.IM

namespace FlCAux

open Complex

/-- `f_μ(z) = log(1 + μ(e^{iz} − 1))`. -/
noncomputable def flc (μ z : ℂ) : ℂ := log (1 + μ * (exp (I * z) - 1))

/-- The Taylor coefficients `c_ℓ(μ)` of `f_μ` at `0`. -/
noncomputable def tcC (ℓ : ℕ) (μ : ℂ) : ℂ := iteratedDeriv ℓ (flc μ) 0 / ℓ.factorial

/-- `|μ| ≤ 0.55` or `|1 − μ| ≤ 0.55`. -/
def GoodMu (μ : ℂ) : Prop := ‖μ‖ ≤ 0.55 ∨ ‖1 - μ‖ ≤ 0.55

theorem tcC_ofReal (ℓ : ℕ) (lam : ℝ) : tcC ℓ lam = taylorCoeff ℓ lam := rfl

theorem e_sub_one_le : Real.exp 1 - 1 ≤ 1.7183 := by
  have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith

theorem norm_w_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖exp (I * z) - 1‖ ≤ 1.7183 :=
  (ElemAux.norm_exp_I_sub_one_le hz).trans e_sub_one_le

theorem norm_mul_w_le {μ z : ℂ} (hμ : ‖μ‖ ≤ 0.55) (hz : ‖z‖ ≤ 1) : ‖μ * (exp (I * z) - 1)‖ ≤ 0.946 := by
  rw [norm_mul]
  have h := norm_w_le hz
  have := norm_nonneg (exp (I * z) - 1)
  have := norm_nonneg μ
  nlinarith

theorem norm_log_one_add_le' {w : ℂ} (hw : ‖w‖ ≤ 0.946) : ‖log (1 + w)‖ ≤ 10 * ‖w‖ := by
  have h := Complex.norm_log_one_add_le (show ‖w‖ < 1 by linarith)
  have hw0 := norm_nonneg w
  have h1 : (1 - ‖w‖)⁻¹ ≤ 1000 / 54 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h3 : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ ≤ ‖w‖ * 0.946 * (1000 / 54) := by
    rw [sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hw hw0) h1 (inv_nonneg.2 (by linarith)) (by positivity)
  nlinarith

theorem re_pos_of_small {w : ℂ} (hw : ‖w‖ ≤ 0.946) : 0 < (1 + w).re := by
  have h := Complex.re_le_norm (-w)
  rw [norm_neg] at h
  simp only [add_re, one_re, neg_re] at h ⊢
  linarith

theorem ne_zero_of_small {w : ℂ} (hw : ‖w‖ ≤ 0.946) : 1 + w ≠ 0 := fun h => by
  have := re_pos_of_small hw; rw [h] at this; simp at this

/-- `|f_μ(z)| ≤ 18|μ|` on the closed unit disc when `|μ| ≤ 0.55`. -/
theorem norm_flc_le {μ z : ℂ} (hμ : ‖μ‖ ≤ 0.55) (hz : ‖z‖ ≤ 1) : ‖flc μ z‖ ≤ 18 * ‖μ‖ := by
  unfold flc
  refine (norm_log_one_add_le' (norm_mul_w_le hμ hz)).trans ?_
  rw [norm_mul]
  have h := norm_w_le hz
  have := norm_nonneg μ
  nlinarith

/-- For `|1 − μ| ≤ 0.55`: `f_μ(z) = iz + f_{1−μ}(−z)` on the closed unit disc, and the argument of `f_μ` stays in
the slit plane. -/
theorem flc_compl {μ z : ℂ} (hμ : ‖1 - μ‖ ≤ 0.55) (hz : ‖z‖ ≤ 1) :
    flc μ z = I * z + flc (1 - μ) (-z) ∧ 1 + μ * (exp (I * z) - 1) ∈ slitPlane := by
  set u := 1 + μ * (exp (I * z) - 1) with hu
  set v := 1 + (1 - μ) * (exp (I * -z) - 1) with hv
  have hz' : ‖-z‖ ≤ 1 := by rwa [norm_neg]
  have hvs := norm_mul_w_le hμ hz'
  have hvre : 0 < v.re := re_pos_of_small hvs
  have hv0 : v ≠ 0 := ne_zero_of_small hvs
  have huv : u = exp (I * z) * v := by
    have hee : exp (I * z) * exp (I * -z) = 1 := by rw [← Complex.exp_add]; simp
    simp only [hu, hv]
    linear_combination (-(1 - μ)) * hee
  have hu0 : u ≠ 0 := by rw [huv]; exact mul_ne_zero (Complex.exp_ne_zero _) hv0
  have hexp : exp (log u) = exp (I * z + log v) := by
    rw [Complex.exp_log hu0, Complex.exp_add, Complex.exp_log hv0, huv]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hargv := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hvre))
  have him := congrArg Complex.im hk
  have h2 : (I * z + log v + (k : ℂ) * (2 * Real.pi * I)).im = z.re + v.arg + k * (2 * Real.pi) := by
    simp [Complex.log_im]
  rw [Complex.log_im, h2] at him
  have hzre := abs_le.1 ((abs_re_le_norm z).trans hz)
  have hargu1 := Complex.neg_pi_lt_arg u
  have hargu2 := Complex.arg_le_pi u
  have hpi := Real.pi_gt_three
  have hk0 : k = 0 := by
    have hk1 : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith
    have hk2 : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith
    have hk1' : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hk2' : -1 < (k : ℝ) := by nlinarith [Real.pi_pos]
    have : k < 1 := by exact_mod_cast hk1'
    have : -1 < k := by exact_mod_cast hk2'
    omega
  rw [hk0] at hk him
  simp only [Int.cast_zero, zero_mul, add_zero] at hk him
  refine ⟨?_, ?_⟩
  · show log u = I * z + log v
    exact hk
  · rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun h => ?_, hu0⟩
    rw [h] at him
    linarith

theorem slit_of_good {μ z : ℂ} (hμ : GoodMu μ) (hz : ‖z‖ ≤ 1) : 1 + μ * (exp (I * z) - 1) ∈ slitPlane := by
  rcases hμ with h | h
  · exact Or.inl (re_pos_of_small (norm_mul_w_le h hz))
  · exact (flc_compl h hz).2

theorem hasDerivAt_factor (μ z : ℂ) :
    HasDerivAt (fun z : ℂ => 1 + μ * (exp (I * z) - 1)) (μ * (I * exp (I * z))) z := by
  have h1 : HasDerivAt (fun z : ℂ => exp (I * z)) (exp (I * z) * I) z :=
    ((hasDerivAt_id z).const_mul I |>.cexp).congr_deriv (by simp)
  have := ((h1.sub_const 1).const_mul μ).const_add 1
  convert this using 1; ring

theorem hasDerivAt_flc {μ z : ℂ} (hμ : GoodMu μ) (hz : ‖z‖ ≤ 1) :
    HasDerivAt (flc μ) (μ * (I * exp (I * z)) / (1 + μ * (exp (I * z) - 1))) z := by
  unfold flc
  exact (hasDerivAt_factor μ z).clog (slit_of_good hμ hz)

theorem differentiableOn_flc {μ : ℂ} (hμ : GoodMu μ) : DifferentiableOn ℂ (flc μ) (Metric.closedBall 0 1) :=
  fun z hz => (hasDerivAt_flc hμ (by simpa using hz)).differentiableAt.differentiableWithinAt

/-- `f_μ(z) = Σ_ℓ c_ℓ(μ) z^ℓ` for `|z| < 1`. -/
theorem flc_hasSum {μ : ℂ} (hμ : GoodMu μ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => tcC k μ * z ^ k) (flc μ z) := by
  have hdiff : DifferentiableOn ℂ (flc μ) (Metric.ball 0 1) :=
    (differentiableOn_flc hμ).mono Metric.ball_subset_closedBall
  have h := Complex.hasSum_taylorSeries_on_ball hdiff (by simpa using hz)
  convert h using 1
  funext k
  rw [tcC, sub_zero, smul_eq_mul, smul_eq_mul]
  field_simp

theorem tcC_zero (μ : ℂ) : tcC 0 μ = 0 := by simp [tcC, flc]

theorem tcC_one {μ : ℂ} (hμ : GoodMu μ) : tcC 1 μ = I * μ := by
  rw [tcC, iteratedDeriv_one, (hasDerivAt_flc hμ (by simp)).deriv]
  simp; ring

theorem tcC_two {μ : ℂ} (hμ : GoodMu μ) : tcC 2 μ = -(μ * (1 - μ)) / 2 := by
  set g : ℂ → ℂ := fun z => μ * (I * exp (I * z)) / (1 + μ * (exp (I * z) - 1)) with hg
  have hev : deriv (flc μ) =ᶠ[nhds 0] g := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
    exact (hasDerivAt_flc hμ (le_of_lt (by simpa using hz))).deriv
  have hnum : HasDerivAt (fun z : ℂ => μ * (I * exp (I * z))) (μ * (I * (exp (I * 0) * I))) 0 := by
    have h1 : HasDerivAt (fun z : ℂ => exp (I * z)) (exp (I * 0) * I) 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_mul I |>.cexp).congr_deriv (by simp)
    exact (h1.const_mul I).const_mul μ
  have hden := hasDerivAt_factor μ 0
  have hg' : HasDerivAt g ((μ * (I * (exp (I * 0) * I)) * (1 + μ * (exp (I * 0) - 1)) -
      μ * (I * exp (I * 0)) * (μ * (I * exp (I * 0)))) / (1 + μ * (exp (I * 0) - 1)) ^ 2) 0 :=
    hnum.div hden (by simp)
  rw [tcC, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hg'.deriv]
  simp only [mul_zero, Complex.exp_zero, sub_self, mul_zero, add_zero, one_pow, div_one]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem closure_ball_one : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 := closure_ball 0 one_ne_zero

/-- **Coefficient bound, small `μ`**: `|c_ℓ(μ)| ≤ 18|μ|`. -/
theorem norm_tcC_le_small {μ : ℂ} (hμ : ‖μ‖ ≤ 0.55) (ℓ : ℕ) : ‖tcC ℓ μ‖ ≤ 18 * ‖μ‖ := by
  rw [tcC, norm_div, Complex.norm_natCast]
  have hfact : (0 : ℝ) < ℓ.factorial := by exact_mod_cast Nat.factorial_pos ℓ
  rw [div_le_iff₀ hfact]
  have hd := differentiableOn_flc (Or.inl hμ)
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := flc μ) (c := 0) (R := 1)
    (C := 18 * ‖μ‖) ℓ one_pos (by rw [← closure_ball_one] at hd; exact hd.diffContOnCl)
    (fun z hz => norm_flc_le hμ (by rw [mem_sphere_zero_iff_norm] at hz; linarith))
  rw [one_pow, div_one] at hC
  have : 0 ≤ 18 * ‖μ‖ := by positivity
  nlinarith [show (1 : ℝ) ≤ ℓ.factorial by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero ℓ)]

/-- `iteratedDeriv ℓ (f_μ − i·) 0 = iteratedDeriv ℓ f_μ 0` for `ℓ ≥ 2`. -/
theorem iteratedDeriv_flc_sub_lin {μ : ℂ} (hμ : GoodMu μ) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    iteratedDeriv ℓ (fun z => flc μ z - I * z) 0 = iteratedDeriv ℓ (flc μ) 0 := by
  have hnhds : Metric.closedBall (0 : ℂ) 1 ∈ nhds (0 : ℂ) := Metric.closedBall_mem_nhds 0 one_pos
  have hfa : ContDiffAt ℂ ℓ (flc μ) 0 := ((differentiableOn_flc hμ).analyticAt hnhds).contDiffAt
  have hla : ContDiffAt ℂ ℓ (fun z : ℂ => I * z) 0 := by fun_prop
  have h1 := iteratedDeriv_sub (n := ℓ) hfa hla
  have h2 : iteratedDeriv ℓ (fun z : ℂ => I * z) 0 = 0 := by
    rw [iteratedDeriv_const_mul_field I (fun z : ℂ => z), iteratedDeriv_fun_id_zero, if_neg (by omega), mul_zero]
  rw [h2, sub_zero] at h1
  exact h1

/-- **Coefficient bound, `μ` near `1`**: `|c_ℓ(μ)| ≤ 18|1 − μ|` for `ℓ ≥ 2`. -/
theorem norm_tcC_le_big {μ : ℂ} (hμ : ‖1 - μ‖ ≤ 0.55) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : ‖tcC ℓ μ‖ ≤ 18 * ‖1 - μ‖ := by
  rw [tcC, norm_div, Complex.norm_natCast]
  have hfact : (0 : ℝ) < ℓ.factorial := by exact_mod_cast Nat.factorial_pos ℓ
  rw [div_le_iff₀ hfact, ← iteratedDeriv_flc_sub_lin (Or.inr hμ) ℓ hℓ]
  have hd : DifferentiableOn ℂ (fun z => flc μ z - I * z) (Metric.closedBall 0 1) :=
    (differentiableOn_flc (Or.inr hμ)).sub (by fun_prop)
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := fun z => flc μ z - I * z) (c := 0)
    (R := 1) (C := 18 * ‖1 - μ‖) ℓ one_pos (by rw [← closure_ball_one] at hd; exact hd.diffContOnCl)
    (fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      have h := (flc_compl hμ hz.le).1
      rw [h, add_sub_cancel_left]
      exact norm_flc_le hμ (by rw [norm_neg]; linarith))
  rw [one_pow, div_one] at hC
  have : 0 ≤ 18 * ‖1 - μ‖ := by positivity
  nlinarith [show (1 : ℝ) ≤ ℓ.factorial by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero ℓ)]

/-- `log(1 + ξw)` is `32`-Lipschitz in `ξ` on `|ξ| ≤ 0.55` when `|w| ≤ 1.7183`. -/
theorem log_lip {w ξ ξ' : ℂ} (hw : ‖w‖ ≤ 1.7183) (hξ : ‖ξ‖ ≤ 0.55) (hξ' : ‖ξ'‖ ≤ 0.55) :
    ‖log (1 + ξ * w) - log (1 + ξ' * w)‖ ≤ 32 * ‖ξ - ξ'‖ := by
  have hsmall : ∀ x : ℂ, ‖x‖ ≤ 0.55 → ‖x * w‖ ≤ 0.946 := fun x hx => by
    rw [norm_mul]; have := norm_nonneg w; have := norm_nonneg x; nlinarith
  have hder : ∀ x ∈ Metric.closedBall (0 : ℂ) 0.55,
      HasDerivAt (fun x : ℂ => log (1 + x * w)) (w / (1 + x * w)) x := fun x hx => by
    have hx' : ‖x‖ ≤ 0.55 := by simpa using hx
    have h1 : HasDerivAt (fun x : ℂ => 1 + x * w) w x := by
      simpa using ((hasDerivAt_id x).mul_const w).const_add 1
    exact (h1.clog (Or.inl (re_pos_of_small (hsmall x hx')))).congr_deriv (by ring)
  have hbound : ∀ x ∈ Metric.closedBall (0 : ℂ) 0.55, ‖deriv (fun x : ℂ => log (1 + x * w)) x‖ ≤ 32 := by
    intro x hx
    have hx' : ‖x‖ ≤ 0.55 := by simpa using hx
    rw [(hder x hx).deriv, norm_div]
    have hre := re_pos_of_small (hsmall x hx')
    have hn : 0.054 ≤ ‖1 + x * w‖ := by
      have h := Complex.re_le_norm (-(x * w))
      rw [norm_neg] at h
      have h2 := Complex.re_le_norm (1 + x * w)
      simp only [add_re, one_re] at h2
      simp only [neg_re] at h
      have := hsmall x hx'
      linarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun x : ℂ => log (1 + x * w))
    (fun x hx => (hder x hx).differentiableAt) hbound (convex_closedBall 0 0.55) (by simpa using hξ')
    (by simpa using hξ)
  simpa using h

/-- `|f_μ(z) − f_{μ′}(z)| ≤ 32|μ − μ′|` on the closed unit disc when `μ, μ′` lie in the same disc. -/
theorem norm_flc_sub_le {μ μ' z : ℂ}
    (hμ : (‖μ‖ ≤ 0.55 ∧ ‖μ'‖ ≤ 0.55) ∨ (‖1 - μ‖ ≤ 0.55 ∧ ‖1 - μ'‖ ≤ 0.55)) (hz : ‖z‖ ≤ 1) :
    ‖flc μ z - flc μ' z‖ ≤ 32 * ‖μ - μ'‖ := by
  rcases hμ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact log_lip (norm_w_le hz) h1 h2
  · rw [(flc_compl h1 hz).1, (flc_compl h2 hz).1, add_sub_add_left_eq_sub]
    refine (log_lip (norm_w_le (by rwa [norm_neg])) h1 h2).trans (le_of_eq ?_)
    rw [show (1 - μ) - (1 - μ') = -(μ - μ') by ring, norm_neg]

/-- **Lipschitz bound on the coefficients**: `|c_ℓ(μ) − c_ℓ(μ′)| ≤ 32|μ − μ′|`. -/
theorem norm_tcC_sub_le {μ μ' : ℂ}
    (hμ : (‖μ‖ ≤ 0.55 ∧ ‖μ'‖ ≤ 0.55) ∨ (‖1 - μ‖ ≤ 0.55 ∧ ‖1 - μ'‖ ≤ 0.55)) (ℓ : ℕ) :
    ‖tcC ℓ μ - tcC ℓ μ'‖ ≤ 32 * ‖μ - μ'‖ := by
  have hg : GoodMu μ := by rcases hμ with ⟨h, -⟩ | ⟨h, -⟩; exacts [Or.inl h, Or.inr h]
  have hg' : GoodMu μ' := by rcases hμ with ⟨-, h⟩ | ⟨-, h⟩; exacts [Or.inl h, Or.inr h]
  have hnhds : Metric.closedBall (0 : ℂ) 1 ∈ nhds (0 : ℂ) := Metric.closedBall_mem_nhds 0 one_pos
  have hfa : ContDiffAt ℂ ℓ (flc μ) 0 := ((differentiableOn_flc hg).analyticAt hnhds).contDiffAt
  have hfa' : ContDiffAt ℂ ℓ (flc μ') 0 := ((differentiableOn_flc hg').analyticAt hnhds).contDiffAt
  have hsub := iteratedDeriv_sub (n := ℓ) hfa hfa'
  rw [tcC, tcC, ← sub_div, ← hsub, norm_div, Complex.norm_natCast]
  have hfact : (0 : ℝ) < ℓ.factorial := by exact_mod_cast Nat.factorial_pos ℓ
  rw [div_le_iff₀ hfact]
  have hd : DifferentiableOn ℂ (fun z => flc μ z - flc μ' z) (Metric.closedBall 0 1) :=
    (differentiableOn_flc hg).sub (differentiableOn_flc hg')
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := fun z => flc μ z - flc μ' z) (c := 0)
    (R := 1) (C := 32 * ‖μ - μ'‖) ℓ one_pos (by rw [← closure_ball_one] at hd; exact hd.diffContOnCl)
    (fun z hz => norm_flc_sub_le hμ (by rw [mem_sphere_zero_iff_norm] at hz; linarith))
  rw [one_pow, div_one] at hC
  have e : iteratedDeriv ℓ (flc μ - flc μ') 0 = iteratedDeriv ℓ (fun z => flc μ z - flc μ' z) 0 := rfl
  rw [e]
  have : 0 ≤ 32 * ‖μ - μ'‖ := by positivity
  nlinarith [show (1 : ℝ) ≤ ℓ.factorial by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero ℓ)]

/-! ### The cubic remainder `f₃(μ, z) = f_μ(z) − iμz + μ(1 − μ)z²/2` -/

/-- `f₃(μ, z) = f_μ(z) − c₁z − c₂z²`. -/
noncomputable def f3c (μ z : ℂ) : ℂ := flc μ z - I * μ * z + μ * (1 - μ) * z ^ 2 / 2

theorem f3c_ofReal (lam : ℝ) (z : ℂ) : f3c lam z = MainAux.f3 lam z := rfl

/-- The coefficients of `f₃(μ, ·)`: `c_ℓ(μ)` for `ℓ ≥ 3`, `0` below. -/
noncomputable def a3c (μ : ℂ) (n : ℕ) : ℂ := if 3 ≤ n then tcC n μ else 0

/-- `f₃(μ, z) − Σ_{k=3}^{ℓ} c_k z^k = Σ_{k>ℓ} c_k z^k` for `|z| < 1`, `ℓ ≥ 2`. -/
theorem f3c_sub_hasSum {μ : ℂ} (hμ : GoodMu μ) {z : ℂ} (hz : ‖z‖ < 1) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    HasSum (fun k : ℕ => tcC (k + (ℓ + 1)) μ * z ^ (k + (ℓ + 1)))
      (f3c μ z - ∑ k ∈ Finset.Icc 3 ℓ, tcC k μ * z ^ k) := by
  have h2 := (hasSum_nat_add_iff' (ℓ + 1)).mpr (flc_hasSum hμ hz)
  convert h2 using 1
  have hsplit : ∑ k ∈ Finset.range (ℓ + 1), tcC k μ * z ^ k =
      tcC 0 μ * z ^ 0 + tcC 1 μ * z ^ 1 + tcC 2 μ * z ^ 2 + ∑ k ∈ Finset.Icc 3 ℓ, tcC k μ * z ^ k := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 3) (by omega : 3 ≤ ℓ + 1),
      Finset.Ico_add_one_right_eq_Icc]
    simp [Finset.sum_range_succ]
  rw [hsplit, tcC_zero, tcC_one hμ, tcC_two hμ]
  unfold f3c
  ring

theorem f3c_hasSum {μ : ℂ} (hμ : GoodMu μ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => a3c μ n * z ^ n) (f3c μ z) := by
  have h := f3c_sub_hasSum hμ hz 2 le_rfl
  simp only [show Finset.Icc 3 2 = (∅ : Finset ℕ) by rfl, Finset.sum_empty, sub_zero] at h
  rw [← hasSum_nat_add_iff' 3]
  have hz3 : ∑ i ∈ Finset.range 3, a3c μ i * z ^ i = 0 := by simp [a3c, Finset.sum_range_succ]
  rw [hz3, sub_zero]
  convert h using 2 with n
  simp [a3c]

end FlCAux

end RegularSampling.IM
