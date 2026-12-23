/-
  Lemma TAME-λ (full_proof.md II.4, two-sided form), centred at the regular point `b = logit(λ)/2`. The approximate
  solution `β̂` is `b` on the bulk and `logit(y_j/|B|) − b` on the outliers, so the outlier rows are exact up to the
  outlier–outlier terms. `|β̂_j − b| ≤ C₁` (`logit_gap_le`, via `log z ≤ z − 1`), the residual is `≤ ζD`, and MV (II.3)
  with `w_lo = e^{−S}λ(1 − λ)`, `w_hi = e^{S}λ` (`S = 2C₁ + 2`) moves `β̂` to the exact solution within
  `48ζe^{5S} < 1`. Uniqueness identifies it with `β*(y)`.
-/
import RegularSampling.Analysis.NearReg

namespace RegularSampling.IM

open Finset

variable {m : ℕ}

theorem abs_log_le_of_mem {z lo hi : ℝ} (hlo : 0 < lo) (hz1 : lo ≤ z) (hz2 : z ≤ hi) :
    |Real.log z| ≤ max (hi - 1) (1 / lo - 1) := by
  have hz : 0 < z := lt_of_lt_of_le hlo hz1
  rw [abs_le]
  constructor
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
    rw [Real.log_inv] at h
    have : z⁻¹ ≤ 1 / lo := by rw [one_div]; exact inv_anti₀ hlo hz1
    have := le_max_right (hi - 1) (1 / lo - 1)
    linarith
  · have h := Real.log_le_sub_one_of_pos hz
    have := le_max_left (hi - 1) (1 / lo - 1)
    linarith

/-- **The outlier logits** (step 1 of II.4): `|logit(y/|B|) − logit(λ)| ≤ C₁`. -/
theorem logit_gap_le {mr lam δ ε' K' nB y : ℝ} (hm : 32 ≤ mr) (hlam0 : 0 < lam) (hlam : lam ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε' / 8) (hε'0 : 0 < ε') (hε' : ε' ≤ 1 / 2)
    (hK' : 1 ≤ K') (hm' : 1 / mr ≤ ε' / 16) (hnB1 : (1 - δ) * mr ≤ nB) (hnB2 : nB ≤ mr)
    (hr1 : ε' ≤ y / (lam * (mr - 1))) (hr2 : y / (lam * (mr - 1)) ≤ K')
    (hrb : ε' ≤ ((mr - 1) - y) / ((1 - lam) * (mr - 1))) :
    0 < y / nB ∧ y / nB < 1 ∧
      |Real.log ((y / nB) / (1 - y / nB)) - Real.log (lam / (1 - lam))| ≤
        Real.log (K' / ε') + Real.log (1 / ε') + 2 := by
  have hm1 : 0 < mr - 1 := by linarith
  have hmr0 : 0 < mr := by linarith
  have hl1 : 0 < 1 - lam := by linarith
  have hD : 0 < lam * (mr - 1) := mul_pos hlam0 hm1
  have hD' : 0 < (1 - lam) * (mr - 1) := mul_pos hl1 hm1
  have hδ1 : δ ≤ 1 / 16 := by linarith
  have hnB : 0 < nB := by nlinarith
  set r := y / (lam * (mr - 1)) with hr
  set rb := ((mr - 1) - y) / ((1 - lam) * (mr - 1)) with hrb'
  have hrpos : 0 < r := lt_of_lt_of_le hε'0 hr1
  have hrbpos : 0 < rb := lt_of_lt_of_le hε'0 hrb
  have hy : y = r * (lam * (mr - 1)) := by rw [hr, div_mul_cancel₀ _ hD.ne']
  have hypos : 0 < y := by rw [hy]; exact mul_pos hrpos hD
  have hy2 : (mr - 1) - y = rb * ((1 - lam) * (mr - 1)) := by rw [hrb', div_mul_cancel₀ _ hD'.ne']
  have hyle : y < mr - 1 := by nlinarith [mul_pos hrbpos hD']
  set x := y / nB with hx
  set a := 1 - y / (mr - 1) with ha
  have ha_eq : a = rb * (1 - lam) := by
    have : a * (mr - 1) = rb * (1 - lam) * (mr - 1) := by
      rw [ha, sub_mul, div_mul_cancel₀ _ hm1.ne', one_mul, hy2]; ring
    exact mul_right_cancel₀ hm1.ne' this
  have ha0 : ε' / 2 ≤ a := by rw [ha_eq]; nlinarith
  have hya : 0 ≤ y / (mr - 1) := div_nonneg hypos.le hm1.le
  have hylt : y / (mr - 1) ≤ 1 := by rw [div_le_one hm1]; exact hyle.le
  have hx_up : x ≤ (y / (mr - 1)) * (1 + 2 * δ) := by
    rw [hx, div_le_iff₀ hnB]
    have h1 : (mr - 1) ≤ (1 + 2 * δ) * nB := by nlinarith
    calc y = y / (mr - 1) * (mr - 1) := by rw [div_mul_cancel₀ _ hm1.ne']
      _ ≤ y / (mr - 1) * ((1 + 2 * δ) * nB) := mul_le_mul_of_nonneg_left h1 hya
      _ = y / (mr - 1) * (1 + 2 * δ) * nB := by ring
  have h1x_lo : a / 2 ≤ 1 - x := by
    have : (y / (mr - 1)) * (1 + 2 * δ) ≤ 1 - a + 2 * δ := by rw [ha]; nlinarith
    linarith
  have hx_lo : y / mr ≤ x := by
    rw [hx]; exact div_le_div_of_nonneg_left hypos.le hnB hnB2
  have h1x_hi : 1 - x ≤ 9 / 8 * a := by
    have e : 1 - y / mr = a + y / (mr * (mr - 1)) := by
      rw [ha]; field_simp; ring
    have h2 : y / (mr * (mr - 1)) ≤ 1 / mr := by
      rw [div_le_div_iff₀ (mul_pos hmr0 hm1) hmr0]; nlinarith
    linarith
  have hx0 : 0 < x := div_pos hypos hnB
  have ha1 : 0 < a := by linarith
  have h1x : 0 < 1 - x := by linarith
  refine ⟨hx0, by linarith, ?_⟩
  set u := (mr - 1) / nB with hu
  set v := a / (1 - x) with hv
  have hupos : 0 < u := div_pos hm1 hnB
  have hvpos : 0 < v := div_pos ha1 h1x
  have hu1 : 1 / 2 ≤ u := by rw [hu, le_div_iff₀ hnB]; linarith
  have hu2 : u ≤ 2 := by rw [hu, div_le_iff₀ hnB]; nlinarith
  have hv1 : 8 / 9 ≤ v := by rw [hv, le_div_iff₀ h1x]; linarith
  have hv2 : v ≤ 2 := by rw [hv, div_le_iff₀ h1x]; linarith
  have hrb2 : rb ≤ 2 := by
    have : rb * (1 - lam) ≤ 1 := by rw [← ha_eq, ha]; linarith
    nlinarith
  have key : x / (1 - x) = lam / (1 - lam) * (r * u * v / rb) := by
    have hrb_eq : rb = a / (1 - lam) := by rw [ha_eq, mul_div_cancel_right₀ _ hl1.ne']
    rw [hrb_eq, hv, hu, hr, hx]
    field_simp
  have hlog : Real.log (x / (1 - x)) - Real.log (lam / (1 - lam)) =
      Real.log r + Real.log u + Real.log v - Real.log rb := by
    rw [key, Real.log_mul (div_pos hlam0 hl1).ne' (by positivity), Real.log_div (by positivity) hrbpos.ne',
      Real.log_mul (by positivity) hvpos.ne', Real.log_mul hrpos.ne' hupos.ne']
    ring
  rw [hlog]
  have hlu : |Real.log u| ≤ 1 := by
    have := abs_log_le_of_mem (by norm_num : (0 : ℝ) < 1 / 2) hu1 hu2
    norm_num at this; linarith
  have hlv : |Real.log v| ≤ 1 := by
    have := abs_log_le_of_mem (by norm_num : (0 : ℝ) < 8 / 9) hv1 hv2
    norm_num at this; linarith
  have hKe : Real.log (K' / ε') = Real.log K' - Real.log ε' := Real.log_div (by linarith) hε'0.ne'
  have h1e : Real.log (1 / ε') = -Real.log ε' := by rw [one_div, Real.log_inv]
  have hK0 : 0 ≤ Real.log K' := Real.log_nonneg hK'
  have he0 : Real.log ε' ≤ 0 := Real.log_nonpos hε'0.le (by linarith)
  have hlr : |Real.log r| ≤ Real.log (K' / ε') := by
    have h1 := Real.log_le_log hrpos hr2
    have h2 := Real.log_le_log hε'0 hr1
    rw [abs_le, hKe]; constructor <;> linarith
  have hlrb : |Real.log rb| ≤ Real.log (1 / ε') := by
    have h1 := Real.log_le_log hrbpos hrb2
    have h2 := Real.log_le_log hε'0 hrb
    have h3 : Real.log 2 ≤ Real.log (1 / ε') :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε'0]; linarith)
    rw [abs_le]; rw [h1e] at h3 ⊢; constructor <;> linarith
  calc |Real.log r + Real.log u + Real.log v - Real.log rb|
      ≤ |Real.log r| + |Real.log u| + |Real.log v| + |Real.log rb| := by
        have := abs_sub (Real.log r + Real.log u + Real.log v) (Real.log rb)
        have := abs_add_three (Real.log r) (Real.log u) (Real.log v)
        linarith
    _ ≤ Real.log (K' / ε') + 1 + 1 + Real.log (1 / ε') := by gcongr
    _ = Real.log (K' / ε') + Real.log (1 / ε') + 2 := by ring

theorem logistic_mono {x y : ℝ} (h : x ≤ y) : logistic x ≤ logistic y := by
  unfold logistic
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := Real.exp_le_exp.2 h
  nlinarith [Real.exp_pos x, Real.exp_pos y]

/-- `w = λ′` within `S` of `x₀`: `e^{−S}λ(x₀)(1 − λ(x₀)) ≤ w(x) ≤ e^{S}λ(x₀)` (one of the two factors only moves
towards `1/2`). -/
theorem logisticDeriv_bounds (x₀ x S : ℝ) (hx : |x - x₀| ≤ S) :
    Real.exp (-S) * (logistic x₀ * (1 - logistic x₀)) ≤ logisticDeriv x ∧
      logisticDeriv x ≤ Real.exp S * logistic x₀ := by
  unfold logisticDeriv
  set t := x - x₀ with ht
  have hx' : x = x₀ + t := by rw [ht]; ring
  have a1 := logistic_add_le x₀ t
  have a2 := le_logistic_add x₀ t
  have b2 := le_logistic_add (-x₀) (-t)
  rw [abs_neg, ← one_sub_logistic, show -x₀ + -t = -(x₀ + t) by ring, ← one_sub_logistic] at b2
  rw [hx']
  have p0 := logistic_pos' x₀
  have q0 : 0 < 1 - logistic x₀ := by rw [one_sub_logistic]; exact logistic_pos' _
  have p1 := logistic_pos' (x₀ + t)
  have q1 : 0 < 1 - logistic (x₀ + t) := by rw [one_sub_logistic]; exact logistic_pos' _
  have e1 : Real.exp |t| ≤ Real.exp S := Real.exp_le_exp.2 hx
  have e2 : Real.exp (-S) ≤ Real.exp (-|t|) := Real.exp_le_exp.2 (by linarith)
  constructor
  · rcases le_total 0 t with h | h
    · have m1 : logistic x₀ ≤ logistic (x₀ + t) := logistic_mono (by linarith)
      calc Real.exp (-S) * (logistic x₀ * (1 - logistic x₀))
          = logistic x₀ * (Real.exp (-S) * (1 - logistic x₀)) := by ring
        _ ≤ logistic (x₀ + t) * (1 - logistic (x₀ + t)) :=
          mul_le_mul m1 (le_trans (mul_le_mul_of_nonneg_right e2 q0.le) b2) (by positivity) p1.le
    · have m1 : 1 - logistic x₀ ≤ 1 - logistic (x₀ + t) := by
        have := logistic_mono (show x₀ + t ≤ x₀ by linarith); linarith
      calc Real.exp (-S) * (logistic x₀ * (1 - logistic x₀))
          = (Real.exp (-S) * logistic x₀) * (1 - logistic x₀) := by ring
        _ ≤ logistic (x₀ + t) * (1 - logistic (x₀ + t)) :=
          mul_le_mul (le_trans (mul_le_mul_of_nonneg_right e2 p0.le) a2) m1 q0.le p1.le
  · calc logistic (x₀ + t) * (1 - logistic (x₀ + t)) ≤ logistic (x₀ + t) := by nlinarith
      _ ≤ Real.exp |t| * logistic x₀ := a1
      _ ≤ Real.exp S * logistic x₀ := mul_le_mul_of_nonneg_right e1 p0.le

theorem sum_ite_compl (Bk : Finset (Fin m)) (c : ℝ) :
    ∑ k, (if k ∈ Bk then (0 : ℝ) else c) = ((Bkᶜ).card : ℝ) * c := by
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  congr 3
  ext k; simp

/-- **TAME-λ (II.4, two-sided form).** Let `D = λ(m − 1)` and `D̄ = (1 − λ)(m − 1)` with `0 < λ ≤ 1/2`. If a bulk
`Bk` of at least `(1 − δ)m` vertices has `|y_j − D| ≤ ηD`, every other vertex has `ε′ ≤ y_j/D ≤ K′` and
`(m − 1 − y_j)/D̄ ≥ ε′`, and `δ ≤ ε′/8`, `η ≤ 1/4`, `1/m ≤ ε′/16`, `ζ · 2¹⁰ e^{10C₁+10} < 1` with
`ζ = 2η + 2δ + 3δe^{2C₁}` and `C₁ = log(K′/ε′) + log(1/ε′) + 2`, then `y` is `(2C₁ + 2)`-tame. -/
theorem tame_lambda (hm : 6 ≤ m) (y : Fin m → ℕ) (lam ε' K' η δ : ℝ) (hlam0 : 0 < lam) (hlam : lam ≤ 1 / 2)
    (hε'0 : 0 < ε') (hε' : ε' ≤ 1 / 2) (hK' : 1 ≤ K') (Bk : Finset (Fin m))
    (hcard : (1 - δ) * m ≤ Bk.card)
    (hbulk : ∀ j ∈ Bk, |(y j : ℝ) - lam * ((m : ℝ) - 1)| ≤ η * (lam * ((m : ℝ) - 1)))
    (hout : ∀ j ∉ Bk, ε' ≤ (y j : ℝ) / (lam * ((m : ℝ) - 1)) ∧ (y j : ℝ) / (lam * ((m : ℝ) - 1)) ≤ K' ∧
      ε' ≤ (((m : ℝ) - 1) - y j) / ((1 - lam) * ((m : ℝ) - 1)))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε' / 8) (hη0 : 0 ≤ η) (_hη : η ≤ 1 / 4) (hm' : 1 / (m : ℝ) ≤ ε' / 16)
    (hζ : (2 * η + 2 * δ + 3 * δ * Real.exp (2 * (Real.log (K' / ε') + Real.log (1 / ε') + 2))) * 2 ^ 10 *
      Real.exp (10 * (Real.log (K' / ε') + Real.log (1 / ε') + 2) + 10) < 1) :
    Tame (2 * (Real.log (K' / ε') + Real.log (1 / ε') + 2) + 2) y := by
  set C₁ := Real.log (K' / ε') + Real.log (1 / ε') + 2 with hC₁
  have hC₁0 : 0 ≤ C₁ := by
    have h1 : 0 ≤ Real.log (K' / ε') := Real.log_nonneg (by rw [le_div_iff₀ hε'0]; linarith)
    have h2 : 0 ≤ Real.log (1 / ε') := Real.log_nonneg (by rw [le_div_iff₀ hε'0]; linarith)
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmr : (32 : ℝ) ≤ m := by
    rw [div_le_iff₀ hm0] at hm'
    nlinarith
  set mr := (m : ℝ) with hmr_def
  set nB := (Bk.card : ℝ) with hnB_def
  have hcardle : Bk.card ≤ m := by simpa using Finset.card_le_univ Bk
  have hnB2 : nB ≤ mr := by rw [hnB_def, hmr_def]; exact_mod_cast hcardle
  have hcomp : ((Bkᶜ).card : ℝ) = mr - nB := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hcardle]
  have hcompδ : ((Bkᶜ).card : ℝ) ≤ δ * mr := by rw [hcomp]; linarith
  have hm1 : 0 < mr - 1 := by linarith
  have hl1 : lam < 1 := by linarith
  have hq : 0 < 1 - lam := by linarith
  set D := lam * (mr - 1) with hD
  have hDpos : 0 < D := mul_pos hlam0 hm1
  have hmD : lam * mr ≤ 2 * D := by rw [hD]; nlinarith
  set b := Real.log (lam / (1 - lam)) / 2 with hb
  have h2b : logistic (2 * b) = lam := by
    rw [hb, mul_div_cancel₀ _ two_ne_zero, logistic_logit hlam0 hl1]
  -- the outlier logits
  set L : Fin m → ℝ := fun j => Real.log (((y j : ℝ) / nB) / (1 - (y j : ℝ) / nB)) with hL
  have hgap : ∀ j ∉ Bk, 0 < (y j : ℝ) / nB ∧ (y j : ℝ) / nB < 1 ∧ |L j - 2 * b| ≤ C₁ := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hout j hj
    rw [hb, mul_div_cancel₀ _ two_ne_zero]
    exact logit_gap_le hmr hlam0 hlam hδ0 hδ hε'0 hε' hK' hm' hcard hnB2 h1 h2 h3
  set g : Fin m → ℝ := fun j => if j ∈ Bk then 0 else L j - 2 * b with hg
  have hgC : ∀ j, |g j| ≤ C₁ := by
    intro j
    by_cases hj : j ∈ Bk
    · simp [hg, hj, hC₁0]
    · simp only [hg, hj, ite_false]; exact (hgap j hj).2.2
  set βh : Fin m → ℝ := fun j => b + g j with hβh
  have hsum : ∀ j k, βh j + βh k = 2 * b + (g j + g k) := fun j k => by simp only [hβh]; ring
  -- the residual
  set Δ : Fin m → ℝ := fun j => (y j : ℝ) - degMap βh j with hΔ
  set ζ := 2 * η + 2 * δ + 3 * δ * Real.exp (2 * C₁) with hζdef
  have hEC : Real.exp C₁ ≤ Real.exp (2 * C₁) := Real.exp_le_exp.2 (by linarith)
  have hδD : 0 ≤ δ * D := mul_nonneg hδ0 hDpos.le
  have hres : ∀ j, |Δ j| ≤ ζ * D := by
    intro j
    by_cases hj : j ∈ Bk
    · have hgj : g j = 0 := by simp [hg, hj]
      have hdeg : |degMap βh j - D| ≤ ((Bkᶜ).card : ℝ) * (Real.exp C₁ * lam) := by
        have e1 : degMap βh j - D = ∑ k ∈ univ.erase j, (logistic (βh j + βh k) - lam) := by
          rw [sum_sub_distrib, sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          unfold degMap; rw [hD]; ring
        rw [e1]
        calc |∑ k ∈ univ.erase j, (logistic (βh j + βh k) - lam)|
            ≤ ∑ k ∈ univ.erase j, |logistic (βh j + βh k) - lam| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ univ.erase j, (if k ∈ Bk then 0 else Real.exp C₁ * lam) := by
              apply sum_le_sum; intro k _
              rw [hsum, hgj, zero_add]
              by_cases hk : k ∈ Bk
              · have hgk : g k = 0 := by simp [hg, hk]
                simp [hk, hgk, h2b]
              · simp only [hk, ite_false]
                have u1 := logistic_add_le (2 * b) (g k)
                have u0 := logistic_pos' (2 * b + g k)
                rw [h2b] at u1
                have e3 : Real.exp |g k| ≤ Real.exp C₁ := Real.exp_le_exp.2 (hgC k)
                have e4 : 1 ≤ Real.exp C₁ := Real.one_le_exp hC₁0
                have e5 : Real.exp |g k| * lam ≤ Real.exp C₁ * lam := mul_le_mul_of_nonneg_right e3 hlam0.le
                rw [abs_le]; constructor <;> nlinarith
          _ ≤ ∑ k, (if k ∈ Bk then 0 else Real.exp C₁ * lam) :=
              sum_le_sum_of_subset_of_nonneg (subset_univ _)
                (fun k _ _ => by split_ifs <;> positivity)
          _ = ((Bkᶜ).card : ℝ) * (Real.exp C₁ * lam) := sum_ite_compl Bk _
      have h1 := hbulk j hj
      have h2 : ((Bkᶜ).card : ℝ) * (Real.exp C₁ * lam) ≤ 2 * (δ * D) * Real.exp (2 * C₁) := by
        calc ((Bkᶜ).card : ℝ) * (Real.exp C₁ * lam) ≤ δ * mr * (Real.exp C₁ * lam) :=
              mul_le_mul_of_nonneg_right hcompδ (by positivity)
          _ = δ * Real.exp C₁ * (lam * mr) := by ring
          _ ≤ δ * Real.exp C₁ * (2 * D) := mul_le_mul_of_nonneg_left hmD (by positivity)
          _ = 2 * (δ * D) * Real.exp C₁ := by ring
          _ ≤ 2 * (δ * D) * Real.exp (2 * C₁) := mul_le_mul_of_nonneg_left hEC (by positivity)
      have h3 : |Δ j| ≤ η * D + 2 * (δ * D) * Real.exp (2 * C₁) := by
        have : Δ j = ((y j : ℝ) - D) - (degMap βh j - D) := by simp only [hΔ]; ring
        rw [this]
        have := abs_sub ((y j : ℝ) - D) (degMap βh j - D)
        linarith
      have h4 : 0 ≤ η * D := mul_nonneg hη0 hDpos.le
      have h5 : 0 ≤ (δ * D) * Real.exp (2 * C₁) := by positivity
      have hζD : ζ * D = 2 * (η * D) + 2 * (δ * D) + 3 * ((δ * D) * Real.exp (2 * C₁)) := by rw [hζdef]; ring
      rw [hζD]; linarith
    · have hgj : g j = L j - 2 * b := by simp [hg, hj]
      obtain ⟨hx0, hx1, -⟩ := hgap j hj
      have hnB0 : 0 < nB := by nlinarith
      have hsub : Bk ⊆ univ.erase j := fun k hk => mem_erase.2 ⟨fun h => hj (h ▸ hk), mem_univ k⟩
      have hdeg : degMap βh j = (y j : ℝ) + ∑ k ∈ univ.erase j \ Bk, logistic (βh j + βh k) := by
        unfold degMap
        rw [← sum_sdiff hsub]
        have : ∑ k ∈ Bk, logistic (βh j + βh k) = (y j : ℝ) := by
          have e : ∀ k ∈ Bk, logistic (βh j + βh k) = (y j : ℝ) / nB := by
            intro k hk
            have hgk : g k = 0 := by simp [hg, hk]
            rw [hsum, hgj, hgk, add_zero, show 2 * b + (L j - 2 * b) = L j by ring]
            exact logistic_logit hx0 hx1
          rw [sum_congr rfl e, sum_const, nsmul_eq_mul, ← hnB_def, mul_div_cancel₀ _ hnB0.ne']
        rw [this]; ring
      have hO : 0 ≤ ∑ k ∈ univ.erase j \ Bk, logistic (βh j + βh k) :=
        sum_nonneg fun k _ => (logistic_pos' _).le
      have hO2 : ∑ k ∈ univ.erase j \ Bk, logistic (βh j + βh k) ≤
          ((Bkᶜ).card : ℝ) * (Real.exp (2 * C₁) * lam) := by
        calc ∑ k ∈ univ.erase j \ Bk, logistic (βh j + βh k) ≤ ∑ k ∈ Bkᶜ, logistic (βh j + βh k) :=
              sum_le_sum_of_subset_of_nonneg (fun k hk => by simp at hk ⊢; exact hk.2)
                (fun k _ _ => (logistic_pos' _).le)
          _ ≤ ∑ k ∈ Bkᶜ, Real.exp (2 * C₁) * lam := sum_le_sum fun k _ => by
              rw [hsum]
              have u1 := logistic_add_le (2 * b) (g j + g k)
              rw [h2b] at u1
              have h6 : |g j + g k| ≤ 2 * C₁ := by
                have := abs_add_le (g j) (g k); linarith [hgC j, hgC k]
              have := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h6) hlam0.le
              linarith
          _ = ((Bkᶜ).card : ℝ) * (Real.exp (2 * C₁) * lam) := by rw [sum_const, nsmul_eq_mul]
      have h2 : ((Bkᶜ).card : ℝ) * (Real.exp (2 * C₁) * lam) ≤ 2 * (δ * D) * Real.exp (2 * C₁) := by
        calc ((Bkᶜ).card : ℝ) * (Real.exp (2 * C₁) * lam) ≤ δ * mr * (Real.exp (2 * C₁) * lam) :=
              mul_le_mul_of_nonneg_right hcompδ (by positivity)
          _ = δ * Real.exp (2 * C₁) * (lam * mr) := by ring
          _ ≤ δ * Real.exp (2 * C₁) * (2 * D) := mul_le_mul_of_nonneg_left hmD (by positivity)
          _ = 2 * (δ * D) * Real.exp (2 * C₁) := by ring
      have h3 : |Δ j| ≤ 2 * (δ * D) * Real.exp (2 * C₁) := by
        have : Δ j = -∑ k ∈ univ.erase j \ Bk, logistic (βh j + βh k) := by simp only [hΔ]; rw [hdeg]; ring
        rw [this, abs_neg, abs_of_nonneg hO]; linarith
      have h4 : 0 ≤ η * D := mul_nonneg hη0 hDpos.le
      have h5 : 0 ≤ (δ * D) * Real.exp (2 * C₁) := by positivity
      have hζD : ζ * D = 2 * (η * D) + 2 * (δ * D) + 3 * ((δ * D) * Real.exp (2 * C₁)) := by rw [hζdef]; ring
      rw [hζD]; linarith
  -- MV with `T = 1`, `w_lo = e^{−S}λ(1 − λ)`, `w_hi = e^{S}λ`
  set S := 2 * C₁ + 2 with hS
  set E := Real.exp S with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
  set wlo := Real.exp (-S) * (lam * (1 - lam)) with hwlo
  set whi := E * lam with hwhi
  have hwlo0 : 0 < wlo := mul_pos (Real.exp_pos _) (mul_pos hlam0 hq)
  have hw : ∀ j k, j ≠ k → ∀ x, |x - (βh j + βh k)| ≤ 2 * 1 →
      wlo ≤ logisticDeriv x ∧ logisticDeriv x ≤ whi := by
    intro j k _ x hx
    rw [hsum] at hx
    have hx' : |x - 2 * b| ≤ S := by
      have h1 := abs_sub_le x (2 * b + (g j + g k)) (2 * b)
      rw [show 2 * b + (g j + g k) - 2 * b = g j + g k by ring] at h1
      have := abs_add_le (g j) (g k)
      linarith [hgC j, hgC k]
    have := logisticDeriv_bounds (2 * b) x S hx'
    rw [h2b] at this
    exact this
  have hζ0 : 0 ≤ ζ := by
    rw [hζdef]
    exact add_nonneg (add_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (Real.exp_pos _).le)
  set Z := E ^ 2 / (1 - lam) with hZ
  have hE2 : 1 ≤ E ^ 2 := one_le_pow₀ hE1
  have hZ1 : 1 ≤ Z := by rw [hZ, le_div_iff₀ hq]; linarith
  have hZ2 : Z ≤ 2 * E ^ 2 := by
    rw [hZ, div_le_iff₀ hq]
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * (1 - lam) by linarith) (sq_nonneg E)
    linarith
  have hα : wlo / whi = (1 - lam) / E ^ 2 := by
    rw [hwlo, hwhi, Real.exp_neg, ← hE]; field_simp
  have hxi : xi (wlo / whi) ≤ 24 * E ^ 4 := by
    rw [hα]; unfold xi
    have e1 : 2 / ((1 - lam) / E ^ 2) = 2 * Z := by rw [hZ]; field_simp
    have e2 : 3 / ((1 - lam) / E ^ 2) ^ 2 = 3 * Z ^ 2 := by rw [hZ]; field_simp
    rw [e1, e2]
    have h1 : Z ^ 2 ≤ (2 * E ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hZ2 2
    have h2 : Z * 1 ≤ Z * Z := mul_le_mul_of_nonneg_left hZ1 (by linarith)
    have h3 : (2 * E ^ 2) ^ 2 = 4 * E ^ 4 := by ring
    have h4 : Z ^ 2 = Z * Z := sq Z
    linarith
  have hratio : ζ * D * xi (wlo / whi) / ((mr - 1) * wlo) = ζ * E * xi (wlo / whi) / (1 - lam) := by
    rw [hwlo, hD, Real.exp_neg, ← hE]; field_simp
  have hE5 : E ^ 5 = Real.exp (10 * C₁ + 10) := by
    rw [hE, ← Real.exp_natCast_mul]; congr 1; rw [hS]; push_cast; ring
  have hρ : ζ * D * xi (wlo / whi) / ((mr - 1) * wlo) < 1 := by
    rw [hratio, div_lt_one hq]
    have h1 : ζ * E * xi (wlo / whi) ≤ ζ * E * (24 * E ^ 4) :=
      mul_le_mul_of_nonneg_left hxi (mul_nonneg hζ0 hE0.le)
    have h2 : 0 ≤ ζ * E ^ 5 := mul_nonneg hζ0 (by positivity)
    have h3 : ζ * 2 ^ 10 * E ^ 5 < 1 := by rw [hE5]; exact hζ
    have h4 : ζ * E * (24 * E ^ 4) = 24 * (ζ * E ^ 5) := by ring
    rw [show ζ * 2 ^ 10 * E ^ 5 = 1024 * (ζ * E ^ 5) by ring] at h3
    have h5 : 24 * (ζ * E ^ 5) < (1 - lam) := by linarith
    linarith
  obtain ⟨ηv, hη1, hη2, -⟩ := mv hm βh Δ (ζ * D) 1 wlo whi one_pos hwlo0 hw hres hρ
  have hdeg : ∀ j, degMap (βh + ηv) j = y j := by
    intro j; rw [hη1 j]; simp only [hΔ]; ring
  have hβ := sol_unique (by omega) y _ hdeg
  refine ⟨fun j => ?_, fun j k => ?_⟩
  · rw [delta_complete, hβ, hdeg]; ring
  · rw [hβ]
    simp only [Pi.add_apply, hβh]
    have h1 := lt_of_le_of_lt (hη2 j) hρ
    have h2 := lt_of_le_of_lt (hη2 k) hρ
    have e : b + g j + ηv j - (b + g k + ηv k) = (g j + ηv j) - (g k + ηv k) := by ring
    rw [e]
    have := abs_sub (g j + ηv j) (g k + ηv k)
    have := abs_add_le (g j) (ηv j)
    have := abs_add_le (g k) (ηv k)
    linarith [hgC j, hgC k]

end RegularSampling.IM
