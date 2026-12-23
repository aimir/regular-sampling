/-
  [IM] §4.1–4.2, elementary bounds (proofs from notes/im_explicit.md Step 1):
  * `boring` (a), (b): `|1 + λ(e^{ix} − 1)| ≤ e^{−(2/π²) Λ |x|²_{2π}}` and `≤ e^{−Λx²/2 + Λx⁴/24}`;
  * `ckbound`: the Taylor coefficients `c_ℓ(λ)` of `log(1 + λ(e^{iz} − 1))` satisfy `|c_ℓ(λ)| ≤ 25 λ(1 − λ)` for `ℓ ≥ 2`
    ([IM] has `8`; any constant suffices).
-/
import RegularSampling.Analysis.TamePair
import RegularSampling.Analysis.IMProof.Fourier

namespace RegularSampling.IM

open Complex

namespace ElemAux

/-! ### `boring` -/

theorem normSq_factor (lam x : ℝ) :
    ‖1 + (lam : ℂ) * (exp (I * x) - 1)‖ ^ 2 = 1 - 2 * (lam * (1 - lam)) * (1 - Real.cos x) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have h : I * (x : ℂ) = (x : ℂ) * I := mul_comm _ _
  rw [h, Complex.exp_mul_I]
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, sub_re, add_im, one_im, mul_im, sub_im,
    cos_ofReal_re, sin_ofReal_re, I_re, I_im, cos_ofReal_im, sin_ofReal_im]
  have := Real.sin_sq_add_cos_sq x
  ring_nf
  nlinarith [this]

theorem norm_factor_le {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (x : ℝ) :
    ‖1 + (lam : ℂ) * (exp (I * x) - 1)‖ ≤ Real.exp (-(lam * (1 - lam) * (1 - Real.cos x))) := by
  have hsq := normSq_factor lam x
  set u := lam * (1 - lam) * (1 - Real.cos x)
  have h1 : ‖1 + (lam : ℂ) * (exp (I * x) - 1)‖ ^ 2 ≤ Real.exp (-u) ^ 2 := by
    rw [hsq, ← Real.exp_nat_mul]
    have := Real.add_one_le_exp (-(2 * u))
    have e : ((2 : ℕ) : ℝ) * -u = -(2 * u) := by push_cast; ring
    rw [e]; simp only [u] at this ⊢; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 h1

/-- **`boring` (a)**, with the constant `2/π²` (`> 1/5`). -/
theorem boring_a {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (x : ℝ) (k : ℤ) (hk : |x - 2 * Real.pi * k| ≤ Real.pi) :
    ‖1 + (lam : ℂ) * (exp (I * x) - 1)‖ ≤
      Real.exp (-(2 / Real.pi ^ 2 * (lam * (1 - lam)) * (x - 2 * Real.pi * k) ^ 2)) := by
  refine (norm_factor_le hl0 hl1 x).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  set y := x - 2 * Real.pi * k
  have hcos : Real.cos x = Real.cos y := by
    rw [show x = y + (k : ℝ) * (2 * Real.pi) by simp only [y]; ring, Real.cos_add_int_mul_two_pi]
  have hw : 0 ≤ lam * (1 - lam) := mul_nonneg hl0 (by linarith)
  have hcos' : 2 / Real.pi ^ 2 * y ^ 2 ≤ 1 - Real.cos x := by
    rw [hcos]
    have hy : |y| / 2 ≤ Real.pi / 2 := by linarith
    have hs := Real.mul_le_sin (abs_nonneg y |>.trans_eq' rfl |> fun h => by positivity : 0 ≤ |y| / 2) hy
    have h2 : 1 - Real.cos y = 2 * Real.sin (|y| / 2) ^ 2 := by
      rw [← Real.cos_abs y, show |y| = 2 * (|y| / 2) by ring, Real.cos_two_mul, Real.cos_sq']
      ring_nf
    rw [h2]
    have h3 : 0 ≤ 2 / Real.pi * (|y| / 2) := by positivity
    have h4 : (2 / Real.pi * (|y| / 2)) ^ 2 ≤ Real.sin (|y| / 2) ^ 2 := pow_le_pow_left₀ h3 hs 2
    have h5 : (2 / Real.pi * (|y| / 2)) ^ 2 = y ^ 2 / Real.pi ^ 2 := by
      rw [mul_pow, div_pow, div_pow, sq_abs]; field_simp
    rw [h5] at h4
    have : 2 / Real.pi ^ 2 * y ^ 2 = 2 * (y ^ 2 / Real.pi ^ 2) := by ring
    linarith
  calc 2 / Real.pi ^ 2 * (lam * (1 - lam)) * y ^ 2 = lam * (1 - lam) * (2 / Real.pi ^ 2 * y ^ 2) := by ring
    _ ≤ lam * (1 - lam) * (1 - Real.cos x) := mul_le_mul_of_nonneg_left hcos' hw

/-- **`boring` (b)**. -/
theorem boring_b {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (x : ℝ) :
    ‖1 + (lam : ℂ) * (exp (I * x) - 1)‖ ≤
      Real.exp (-(lam * (1 - lam)) * x ^ 2 / 2 + lam * (1 - lam) * x ^ 4 / 24) := by
  refine (norm_factor_le hl0 hl1 x).trans (Real.exp_le_exp.2 ?_)
  have h := Real.cos_le_one_sub_sq_div_two_add_pow_four x
  have hw : 0 ≤ lam * (1 - lam) := mul_nonneg hl0 (by linarith)
  have : x ^ 2 / 2 - x ^ 4 / 24 ≤ 1 - Real.cos x := by linarith
  nlinarith [mul_le_mul_of_nonneg_left this hw]

/-! ### `ckbound` -/

/-- `f_λ(z) = log(1 + λ(e^{iz} − 1))`. -/
noncomputable def fl (lam : ℝ) (z : ℂ) : ℂ := log (1 + lam * (exp (I * z) - 1))

theorem taylorCoeff_eq (ℓ : ℕ) (lam : ℝ) : taylorCoeff ℓ lam = iteratedDeriv ℓ (fl lam) 0 / ℓ.factorial := rfl

theorem norm_exp_I_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖exp (I * z) - 1‖ ≤ Real.exp 1 - 1 := by
  have h := norm_exp_sub_sum_le_exp_norm_sub_sum (I * z) 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    norm_mul, norm_I, one_mul] at h
  exact h.trans (by linarith [Real.exp_le_exp.2 hz])

theorem e_bound : (Real.exp 1 - 1) / 2 ≤ 0.86 := by
  have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith

theorem norm_log_le {w : ℂ} (hw : ‖w‖ ≤ 0.86) : ‖log (1 + w)‖ ≤ 5 * ‖w‖ := by
  have h := Complex.norm_log_one_add_le (show ‖w‖ < 1 by linarith)
  have hw0 := norm_nonneg w
  have h1 : (1 - ‖w‖)⁻¹ ≤ 100 / 14 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h2 : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 ≤ ‖w‖ * (0.86 * (100 / 14) / 2) := by
    have h3 : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ ≤ ‖w‖ * 0.86 * (100 / 14) := by
      rw [sq]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hw hw0) h1 (inv_nonneg.2 (by linarith)) (by positivity)
    linarith
  nlinarith

/-- `Re(1 + λ(e^{iz} − 1)) > 0` for `‖z‖ ≤ 1`. -/
theorem re_factor_pos {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 < (1 + (lam : ℂ) * (exp (I * z) - 1)).re := by
  have hre : (exp (I * z)).re = Real.exp (-z.im) * Real.cos z.re := by
    rw [Complex.exp_re]; simp
  have hcos : 0 < Real.cos z.re := by
    apply Real.cos_pos_of_mem_Ioo
    have := (abs_re_le_norm z).trans hz
    rw [abs_le] at this
    constructor <;> linarith [Real.pi_gt_three]
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, sub_re, sub_im, one_im, zero_mul, sub_zero, hre]
  nlinarith [Real.exp_pos (-z.im), mul_pos (Real.exp_pos (-z.im)) hcos]

theorem differentiableAt_fl {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    DifferentiableAt ℂ (fl lam) z := by
  unfold fl
  refine DifferentiableAt.clog ?_ (Or.inl (re_factor_pos hl0 hl1 hz))
  fun_prop

theorem differentiableOn_fl {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) :
    DifferentiableOn ℂ (fl lam) (Metric.closedBall 0 1) := fun z hz =>
  (differentiableAt_fl hl0 hl1 (by simpa using hz)).differentiableWithinAt

/-- For `λ > 1/2`: `f_λ(z) − iz = log(1 + (1 − λ)(e^{−iz} − 1))` on the closed unit disc. -/
theorem fl_sub_eq {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (hhalf : 1 / 2 < lam) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    fl lam z - I * z = log (1 + ((1 - lam : ℝ) : ℂ) * (exp (-(I * z)) - 1)) := by
  set u := 1 + (lam : ℂ) * (exp (I * z) - 1)
  set v := 1 + ((1 - lam : ℝ) : ℂ) * (exp (-(I * z)) - 1)
  have hz' : ‖-z‖ ≤ 1 := by rwa [norm_neg]
  have hv : ‖((1 - lam : ℝ) : ℂ) * (exp (-(I * z)) - 1)‖ ≤ 0.86 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h := norm_exp_I_sub_one_le hz'
    rw [show I * -z = -(I * z) by ring] at h
    have := e_bound
    nlinarith [norm_nonneg (exp (-(I * z)) - 1)]
  have hvre : 0 < v.re := by
    have h1 := Complex.re_le_norm (-(((1 - lam : ℝ) : ℂ) * (exp (-(I * z)) - 1)))
    rw [norm_neg] at h1
    simp only [v, add_re, one_re, neg_re] at h1 ⊢
    linarith
  have hure : 0 < u.re := re_factor_pos hl0 hl1 hz
  have huv : u = exp (I * z) * v := by
    have hee : exp (I * z) * exp (-(I * z)) = 1 := by rw [← Complex.exp_add]; simp
    simp only [u, v]; push_cast
    linear_combination (-(1 - (lam : ℂ))) * hee
  have hu0 : u ≠ 0 := fun h => by rw [h] at hure; simp at hure
  have hv0 : v ≠ 0 := fun h => by rw [h] at hvre; simp at hvre
  have hexp : exp (log u) = exp (I * z + log v) := by
    rw [Complex.exp_log hu0, Complex.exp_add, Complex.exp_log hv0, huv]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hargu := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hure))
  have hargv := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hvre))
  have him := congrArg Complex.im hk
  have h2 : (I * z + log v + (k : ℂ) * (2 * Real.pi * I)).im = z.re + v.arg + k * (2 * Real.pi) := by
    simp [Complex.log_im]
  rw [Complex.log_im, h2] at him
  have hzre := abs_le.1 ((abs_re_le_norm z).trans hz)
  have hk0 : k = 0 := by
    have hb1 : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hb2 : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [Real.pi_gt_three]
    have hk1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hk2 : -1 < (k : ℝ) := by nlinarith [Real.pi_pos]
    have : k < 1 := by exact_mod_cast hk1
    have : -1 < k := by exact_mod_cast hk2
    omega
  rw [hk0] at hk
  simp only [Int.cast_zero, zero_mul, add_zero] at hk
  show log u - I * z = log v
  rw [hk]; ring

theorem norm_fl_le {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam ≤ 1 / 2) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖fl lam z‖ ≤ 25 * (lam * (1 - lam)) := by
  have hw : ‖(lam : ℂ) * (exp (I * z) - 1)‖ ≤ 0.86 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl0]
    have h := norm_exp_I_sub_one_le hz
    have := e_bound
    nlinarith [norm_nonneg (exp (I * z) - 1)]
  refine (norm_log_le hw).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl0]
  have h := norm_exp_I_sub_one_le hz
  have he := Real.exp_one_lt_d9
  have : ‖exp (I * z) - 1‖ ≤ 1.72 := by norm_num at he; linarith
  nlinarith [norm_nonneg (exp (I * z) - 1)]

/-- **`ckbound`**: `|c_ℓ(λ)| ≤ 25 λ(1 − λ)` for `ℓ ≥ 2` and `0 < λ < 1`. -/
theorem ckbound (ℓ : ℕ) (hℓ : 2 ≤ ℓ) {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) :
    ‖taylorCoeff ℓ lam‖ ≤ 25 * (lam * (1 - lam)) := by
  rw [taylorCoeff_eq, norm_div, Complex.norm_natCast]
  have hfact : (0 : ℝ) < ℓ.factorial := by exact_mod_cast Nat.factorial_pos ℓ
  rw [div_le_iff₀ hfact]
  have hball : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 := closure_ball 0 one_ne_zero
  have hnhds : Metric.closedBall (0 : ℂ) 1 ∈ nhds (0 : ℂ) := Metric.closedBall_mem_nhds 0 one_pos
  by_cases hhalf : lam ≤ 1 / 2
  · have hd := differentiableOn_fl hl0 hl1
    have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := fl lam) (c := 0) (R := 1)
      (C := 25 * (lam * (1 - lam))) ℓ one_pos (by rw [← hball] at hd; exact hd.diffContOnCl)
      (fun z hz => norm_fl_le hl0 hhalf (by rw [mem_sphere_zero_iff_norm] at hz; linarith))
    rw [one_pow, div_one] at hC
    linarith
  · push_neg at hhalf
    set g : ℂ → ℂ := fun z => fl lam z - I * z with hg
    have hd : DifferentiableOn ℂ g (Metric.closedBall 0 1) :=
      (differentiableOn_fl hl0 hl1).sub (by fun_prop)
    have hgle : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖g z‖ ≤ 25 * (lam * (1 - lam)) := by
      intro z hz
      rw [mem_sphere_zero_iff_norm] at hz
      simp only [hg]
      rw [fl_sub_eq hl0 hl1 hhalf hz.le]
      have h := norm_fl_le (lam := 1 - lam) (by linarith) (by linarith) (z := -z) (by rw [norm_neg]; linarith)
      unfold fl at h
      rw [show I * -z = -(I * z) by ring] at h
      calc ‖log (1 + ((1 - lam : ℝ) : ℂ) * (exp (-(I * z)) - 1))‖ ≤ 25 * ((1 - lam) * (1 - (1 - lam))) := h
        _ = 25 * (lam * (1 - lam)) := by ring
    have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := g) (c := 0) (R := 1)
      (C := 25 * (lam * (1 - lam))) ℓ one_pos (by rw [← hball] at hd; exact hd.diffContOnCl) hgle
    rw [one_pow, div_one] at hC
    have hfa : ContDiffAt ℂ ℓ (fl lam) 0 :=
      ((differentiableOn_fl hl0 hl1).analyticAt hnhds).contDiffAt
    have hla : ContDiffAt ℂ ℓ (fun z : ℂ => I * z) 0 := by fun_prop
    have hsub : iteratedDeriv ℓ g 0 = iteratedDeriv ℓ (fl lam) 0 := by
      have h1 := iteratedDeriv_sub (n := ℓ) hfa hla
      have h2 : iteratedDeriv ℓ (fun z : ℂ => I * z) 0 = 0 := by
        rw [iteratedDeriv_const_mul_field I (fun z : ℂ => z), iteratedDeriv_fun_id_zero, if_neg (by omega),
          mul_zero]
      rw [h2, sub_zero] at h1
      exact h1
    rw [hsub] at hC
    linarith

/-! ### `lambdarange` -/

section Range

variable {m : ℕ}

open Finset FourierAux

/-- Each edge is counted twice in a sum over vertices and their neighbours. -/
theorem sum_adj_eq_two_mul (G : Host m) (f : Fin m → Fin m → ℝ) (hf : ∀ j k, f j k = f k j) :
    ∑ j, ∑ k ∈ univ.filter (fun k => G.adj j k = true), f j k = 2 * ∑ p ∈ edges G, f p.1 p.2 := by
  have h1 : ∑ j, ∑ k ∈ univ.filter (fun k => G.adj j k = true), f j k =
      ∑ p ∈ univ.filter (fun p : Fin m × Fin m => G.adj p.1 p.2 = true), f p.1 p.2 := by
    rw [← univ_product_univ, sum_filter, sum_product]
    exact sum_congr rfl fun j _ => by rw [sum_filter]
  rw [h1, ← sum_filter_add_sum_filter_not _ (fun p : Fin m × Fin m => p.1 < p.2), filter_filter, filter_filter]
  have h2 : (univ.filter fun p : Fin m × Fin m => G.adj p.1 p.2 = true ∧ p.1 < p.2) = edges G := by
    ext p; simp [edges, and_comm]
  have h3 : ∑ p ∈ univ.filter (fun p : Fin m × Fin m => G.adj p.1 p.2 = true ∧ ¬ p.1 < p.2), f p.1 p.2 =
      ∑ p ∈ edges G, f p.1 p.2 := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · intro p hp
      rw [mem_filter] at hp
      rw [mem_edges, Prod.fst_swap, Prod.snd_swap]
      refine ⟨lt_of_le_of_ne (not_lt.1 hp.2.2) ?_, by rw [G.symm]; exact hp.2.1⟩
      intro h; have := hp.2.1; rw [h, G.loopless] at this; exact Bool.false_ne_true this
    · intro p hp
      rw [mem_edges] at hp
      rw [mem_filter, Prod.fst_swap, Prod.snd_swap]
      exact ⟨mem_univ _, by rw [G.symm]; exact hp.2, not_lt.2 hp.1.le⟩
    · intro p _; simp only [Prod.fst_swap, Prod.snd_swap]; exact hf _ _
  rw [h2, h3]; ring

theorem sum_hostDeg (G : Host m) : ∑ j, (hostDeg G j : ℝ) = 2 * (edges G).card := by
  have := sum_adj_eq_two_mul G (fun _ _ => 1) (fun _ _ => rfl)
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  unfold hostDeg; push_cast; rw [this]

/-- The average of `λ_jk` over the edges is `λ + Σ_j δ_j / (2|E|)`. -/
theorem edge_average (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (hE : (edges G).Nonempty) :
    (∑ p ∈ edges G, lam β p.1 p.2) / (edges G).card =
      density G y + (∑ j, delta G y β j) / (2 * (edges G).card) := by
  have hcard : (0 : ℝ) < (edges G).card := by exact_mod_cast hE.card_pos
  have h1 := sum_adj_eq_two_mul G (lam β) (fun j k => by unfold lam; rw [add_comm])
  have h2 : ∑ j, delta G y β j = ∑ j, ∑ k ∈ univ.filter (fun k => G.adj j k = true), lam β j k - ∑ j, (y j : ℝ) := by
    unfold delta; rw [sum_sub_distrib]
  unfold density
  rw [sum_hostDeg, h2, h1]
  field_simp
  ring

/-- **`lambdarange`**: if the edge average of `λ_jk` is within `ε₀` of `λ`, with `ε₀ ≤ (1 − e^{−C}) min(λ, 1 − λ)`,
then every `λ_jk` is in `e^{±3C} λ` and every `1 − λ_jk` in `e^{±3C}(1 − λ)`. -/
theorem lambdarange (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hsp : ∀ j k, |β j - β k| ≤ C) (hE : (edges G).Nonempty) (hl0 : 0 ≤ density G y) (hl1 : density G y ≤ 1)
    {ε₀ : ℝ} (havg : |(∑ p ∈ edges G, lam β p.1 p.2) / (edges G).card - density G y| ≤ ε₀)
    (hε : ε₀ ≤ (1 - Real.exp (-C)) * density G y) (hε' : ε₀ ≤ (1 - Real.exp (-C)) * (1 - density G y))
    (j k : Fin m) :
    Real.exp (-(3 * C)) * density G y ≤ lam β j k ∧ lam β j k ≤ Real.exp (3 * C) * density G y ∧
      Real.exp (-(3 * C)) * (1 - density G y) ≤ 1 - lam β j k ∧
      1 - lam β j k ≤ Real.exp (3 * C) * (1 - density G y) := by
  set E := edges G
  set S := ∑ p ∈ E, lam β p.1 p.2 with hS
  set N : ℝ := (E.card : ℝ) with hN
  set lamd := density G y
  have hcard : (0 : ℝ) < N := by simp only [hN]; exact_mod_cast hE.card_pos
  have he2 : Real.exp (2 * C) * Real.exp (-(2 * C)) = 1 := by rw [← Real.exp_add]; simp
  have hp2 := Real.exp_pos (2 * C)
  have hn2 := Real.exp_pos (-(2 * C))
  -- pair comparisons, summed over the edges
  have s1 : N * lam β j k ≤ Real.exp (2 * C) * S := by
    rw [hS, mul_sum, hN, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun p _ => TiltAux.pair_le β C hsp j k p.1 p.2
  have s2 : S ≤ Real.exp (2 * C) * (N * lam β j k) := by
    rw [hN, ← nsmul_eq_mul, ← sum_const, mul_sum]
    exact sum_le_sum fun p _ => TiltAux.pair_le β C hsp p.1 p.2 j k
  have s3 : N * (1 - lam β j k) ≤ Real.exp (2 * C) * (N - S) := by
    have h := sum_le_sum fun p (_ : p ∈ E) => TiltAux.pair_le' β C hsp j k p.1 p.2
    rw [sum_const, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one] at h
    exact h
  have s4 : N - S ≤ Real.exp (2 * C) * (N * (1 - lam β j k)) := by
    have h := sum_le_sum fun p (_ : p ∈ E) => TiltAux.pair_le' β C hsp p.1 p.2 j k
    rw [sum_const, sum_sub_distrib, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one] at h
    calc N - S = (E.card : ℝ) - ∑ p ∈ E, logistic (β p.1 + β p.2) := rfl
      _ ≤ _ := h
      _ = Real.exp (2 * C) * (N * (1 - lam β j k)) := by simp only [hN, lam]; ring
  -- the average `lbar = S/N` against `λ`
  set lbar := S / N with hlbar
  have hSN : S = lbar * N := by rw [hlbar, div_mul_cancel₀ _ hcard.ne']
  have hav := abs_le.1 havg
  have hε0 : 0 ≤ ε₀ := (abs_nonneg _).trans havg
  have hC1 : Real.exp (-C) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hCC : Real.exp C * Real.exp (-C) = 1 := by rw [← Real.exp_add]; simp
  have hC2 : 1 - Real.exp (-C) ≤ Real.exp C - 1 := by
    have h1 := Real.add_one_le_exp C
    have h2 := Real.add_one_le_exp (-C)
    nlinarith [Real.exp_pos C, Real.exp_pos (-C)]
  have hlb1 : lbar ≤ Real.exp C * lamd := by
    have := mul_le_mul_of_nonneg_right hC2 hl0
    linarith [hav.2]
  have hlb2 : Real.exp (-C) * lamd ≤ lbar := by linarith [hav.1]
  have hlb3 : 1 - lbar ≤ Real.exp C * (1 - lamd) := by
    have := mul_le_mul_of_nonneg_right hC2 (by linarith : (0 : ℝ) ≤ 1 - lamd)
    linarith [hav.1]
  have hlb4 : Real.exp (-C) * (1 - lamd) ≤ 1 - lbar := by linarith [hav.2]
  have e3 : Real.exp (3 * C) = Real.exp (2 * C) * Real.exp C := by rw [← Real.exp_add]; ring_nf
  have e3' : Real.exp (-(3 * C)) = Real.exp (-(2 * C)) * Real.exp (-C) := by rw [← Real.exp_add]; ring_nf
  -- per-edge bounds against `lbar`
  have hup : lam β j k ≤ Real.exp (2 * C) * lbar := by
    rw [hSN] at s1
    have := le_of_mul_le_mul_left (show N * lam β j k ≤ N * (Real.exp (2 * C) * lbar) by linarith) hcard
    exact this
  have hlo : Real.exp (-(2 * C)) * lbar ≤ lam β j k := by
    rw [hSN] at s2
    have h : lbar ≤ Real.exp (2 * C) * lam β j k :=
      le_of_mul_le_mul_right (show lbar * N ≤ Real.exp (2 * C) * lam β j k * N by linarith) hcard
    calc Real.exp (-(2 * C)) * lbar ≤ Real.exp (-(2 * C)) * (Real.exp (2 * C) * lam β j k) :=
          mul_le_mul_of_nonneg_left h hn2.le
      _ = lam β j k := by rw [← mul_assoc, mul_comm (Real.exp _), he2, one_mul]
  have hup' : 1 - lam β j k ≤ Real.exp (2 * C) * (1 - lbar) := by
    rw [hSN] at s3
    exact le_of_mul_le_mul_left (show N * (1 - lam β j k) ≤ N * (Real.exp (2 * C) * (1 - lbar)) by linarith) hcard
  have hlo' : Real.exp (-(2 * C)) * (1 - lbar) ≤ 1 - lam β j k := by
    rw [hSN] at s4
    have h : 1 - lbar ≤ Real.exp (2 * C) * (1 - lam β j k) :=
      le_of_mul_le_mul_right (show (1 - lbar) * N ≤ Real.exp (2 * C) * (1 - lam β j k) * N by linarith) hcard
    calc Real.exp (-(2 * C)) * (1 - lbar) ≤ Real.exp (-(2 * C)) * (Real.exp (2 * C) * (1 - lam β j k)) :=
          mul_le_mul_of_nonneg_left h hn2.le
      _ = 1 - lam β j k := by rw [← mul_assoc, mul_comm (Real.exp _), he2, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e3', mul_assoc]; exact (mul_le_mul_of_nonneg_left hlb2 hn2.le).trans hlo
  · rw [e3, mul_assoc]; exact hup.trans (mul_le_mul_of_nonneg_left hlb1 hp2.le)
  · rw [e3', mul_assoc]; exact (mul_le_mul_of_nonneg_left hlb4 hn2.le).trans hlo'
  · rw [e3, mul_assoc]; exact hup'.trans (mul_le_mul_of_nonneg_left hlb3 hp2.le)

/-- **`lambdarange`, third part**: `e^{−6C} Λ ≤ λ_jk (1 − λ_jk) ≤ e^{6C} Λ`. -/
theorem lambdarange_w (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hsp : ∀ j k, |β j - β k| ≤ C) (hE : (edges G).Nonempty) (hl0 : 0 ≤ density G y) (hl1 : density G y ≤ 1)
    {ε₀ : ℝ} (havg : |(∑ p ∈ edges G, lam β p.1 p.2) / (edges G).card - density G y| ≤ ε₀)
    (hε : ε₀ ≤ (1 - Real.exp (-C)) * density G y) (hε' : ε₀ ≤ (1 - Real.exp (-C)) * (1 - density G y))
    (j k : Fin m) :
    Real.exp (-(6 * C)) * bigLambda G y ≤ lam β j k * (1 - lam β j k) ∧
      lam β j k * (1 - lam β j k) ≤ Real.exp (6 * C) * bigLambda G y := by
  obtain ⟨h1, h2, h3, h4⟩ := lambdarange G y β hC hsp hE hl0 hl1 havg hε hε' j k
  have e6 : Real.exp (6 * C) = Real.exp (3 * C) * Real.exp (3 * C) := by rw [← Real.exp_add]; ring_nf
  have e6' : Real.exp (-(6 * C)) = Real.exp (-(3 * C)) * Real.exp (-(3 * C)) := by rw [← Real.exp_add]; ring_nf
  unfold bigLambda
  constructor
  · calc Real.exp (-(6 * C)) * (density G y * (1 - density G y))
        = (Real.exp (-(3 * C)) * density G y) * (Real.exp (-(3 * C)) * (1 - density G y)) := by rw [e6']; ring
      _ ≤ lam β j k * (1 - lam β j k) := mul_le_mul h1 h3 (by positivity) (le_trans (by positivity) h1)
  · calc lam β j k * (1 - lam β j k)
        ≤ (Real.exp (3 * C) * density G y) * (Real.exp (3 * C) * (1 - density G y)) :=
          mul_le_mul h2 h4 (le_trans (by positivity) h3) (by positivity)
      _ = Real.exp (6 * C) * (density G y * (1 - density G y)) := by rw [e6]; ring

end Range

end ElemAux

end RegularSampling.IM
