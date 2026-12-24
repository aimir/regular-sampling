/-
  [IM] §3 and §5.1, the cumulant side: `R_{ℓ₀}` as a polynomial in [IM]'s variables `Y_jk = τ^{1/2}(θ_j + θ_k)`
  (`τ = Λm`; `polyR_eq_pairPoly`, coefficients `coefR`), its coefficient bounds (`ckbound` and `lambdarange`,
  `param_bounds`, `coefR_bounds`), and [IM] Lemma `better` (`κ_r(R_ℓ(Y)) = O(m^{1−⌈r/2⌉σ})`) from Theorem `maxcumcor`
  by the parity count `r − (#odd ℓ_i)/2 ≥ ⌈r/2⌉`.
  Leaf: `covbounds_Qw` ([IM] Lemma `quadform` (d); notes/im_explicit.md, Corollary COV from QINV′).
-/
import RegularSampling.Analysis.IMProof.Cumulants
import RegularSampling.Analysis.IMProof.Core
import RegularSampling.Analysis.IMProof.Fourier
import RegularSampling.Analysis.IMProof.Remove
import RegularSampling.Analysis.IMProof.Box
import RegularSampling.Analysis.IMProof.QwBounds
import RegularSampling.Analysis.IMProof.InvBounds

namespace RegularSampling.IM
namespace MainAux
open Finset MvPolynomial CumAux

variable {m : ℕ}

/-- The coefficients of `R_{ℓ₀}` in [IM]'s variables `Y_jk = τ^{1/2}(θ_j + θ_k)`: `c¹_jj = iδ_j/(2τ^{1/2})`,
`c^{(ℓ)}_jk = c_ℓ(λ_jk) τ^{−ℓ/2}` for `jk ∈ G`, `j < k`, `3 ≤ ℓ ≤ ℓ₀`, and `0` otherwise. -/
noncomputable def coefR (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (τ : ℝ) (ℓ₀ : ℕ) :
    ℕ → Fin m → Fin m → ℂ := fun ℓ j k =>
  if ℓ = 1 then (if j = k then Complex.I * delta G y β j / (2 * (Real.sqrt τ : ℂ)) else 0)
  else if 3 ≤ ℓ ∧ ℓ ≤ ℓ₀ ∧ j < k ∧ G.adj j k = true then taylorCoeff ℓ (lam β j k) / (Real.sqrt τ : ℂ) ^ ℓ
  else 0

theorem coefR_one (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (τ : ℝ) (ℓ₀ : ℕ) (j : Fin m) :
    coefR G y β τ ℓ₀ 1 j j = Complex.I * delta G y β j / (2 * (Real.sqrt τ : ℂ)) := by
  simp [coefR]

theorem coefR_two (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (τ : ℝ) (ℓ₀ : ℕ) (j k : Fin m) :
    coefR G y β τ ℓ₀ 2 j k = 0 := by
  simp [coefR]

theorem coefR_high (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (τ : ℝ) (ℓ₀ : ℕ) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (j k : Fin m) :
    coefR G y β τ ℓ₀ ℓ j k =
      if ℓ ≤ ℓ₀ ∧ j < k ∧ G.adj j k = true then taylorCoeff ℓ (lam β j k) / (Real.sqrt τ : ℂ) ^ ℓ else 0 := by
  have h1 : ℓ ≠ 1 := by omega
  simp [coefR, h1, hℓ]

theorem polyR_eq_pairPoly (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) {τ : ℝ} (hτ : 0 < τ) {ℓ₀ ℓhat : ℕ}
    (hℓ : ℓ₀ ≤ ℓhat) : polyR G y β ℓ₀ = pairPoly τ ℓhat (coefR G y β τ ℓ₀) := by
  have hs : (Real.sqrt τ : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hτ).ne'
  unfold polyR pairPoly Yv
  simp_rw [coefR_one, coefR_two, map_zero, zero_mul, sum_const_zero, add_zero]
  have h1 : ∀ j : Fin m, C (Complex.I * (delta G y β j : ℂ) / (2 * (Real.sqrt τ : ℂ))) *
      (C ((Real.sqrt τ : ℝ) : ℂ) * (X j + X j)) = C (Complex.I * (delta G y β j : ℂ)) * (X j : MvPolynomial (Fin m) ℂ) := by
    intro j
    set a := Complex.I * (delta G y β j : ℂ)
    set sq := (Real.sqrt τ : ℂ)
    have e1 : a / (2 * sq) * sq = a / 2 := by field_simp
    calc C (a / (2 * sq)) * (C sq * (X j + X j)) = C (a / (2 * sq) * sq) * (X j + X j) := by
          rw [map_mul]; ring
      _ = C (a / 2) * (X j + X j) := by rw [e1]
      _ = C (a / 2) * C 2 * X j := by rw [map_ofNat]; ring
      _ = C a * X j := by rw [← map_mul, div_mul_cancel₀ a two_ne_zero]
  have h2 : ∀ ℓ ∈ Icc 3 ℓ₀, ∀ j k : Fin m, j < k → G.adj j k = true →
      C (taylorCoeff ℓ (lam β j k) / (Real.sqrt τ : ℂ) ^ ℓ) * (C ((Real.sqrt τ : ℝ) : ℂ) * (X j + X k)) ^ ℓ =
        C (taylorCoeff ℓ (lam β j k)) * (X j + X k : MvPolynomial (Fin m) ℂ) ^ ℓ := by
    intro ℓ _ j k _ _
    have e : taylorCoeff ℓ (lam β j k) / (Real.sqrt τ : ℂ) ^ ℓ * (Real.sqrt τ : ℂ) ^ ℓ = taylorCoeff ℓ (lam β j k) := by
      field_simp
    rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul, e]
  simp_rw [h1]
  congr 1
  rw [← Finset.sum_subset (Icc_subset_Icc le_rfl hℓ)]
  · refine sum_congr rfl fun ℓ hℓ' => ?_
    obtain ⟨h3, hℓ0⟩ := mem_Icc.1 hℓ'
    rw [sum_filter, ← univ_product_univ, sum_product]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun k _ => ?_
    rw [coefR_high G y β τ ℓ₀ h3]
    by_cases hjk : j < k
    · by_cases hadj : G.adj j k = true
      · simp only [hjk, hadj, hℓ0, and_self, ite_true]
        exact (h2 ℓ hℓ' j k hjk hadj).symm
      · simp [hjk, hadj]
    · simp [hjk]
  · intro ℓ hℓ' hnot
    have h3 : 3 ≤ ℓ := (mem_Icc.1 hℓ').1
    have : ¬ ℓ ≤ ℓ₀ := fun h => hnot (mem_Icc.2 ⟨h3, h⟩)
    refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
    simp [coefR_high G y β τ ℓ₀ h3, this]

/-- Under `IMCore 2`, for `m ≥ m₀`: `τ = Λm ≥ 1`, `τ ≥ B m^σ`, and `|c_ℓ(λ_jk)| ≤ 25 e^{6C} Λ` for `ℓ ≥ 2`
(`ckbound` with `lambdarange`). -/
theorem param_bounds (a b σ B C : ℝ) (hσ0 : 0 < σ) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      1 ≤ bigLambda G y * m ∧ B * (m : ℝ) ^ σ ≤ bigLambda G y * m ∧
        ∀ ℓ, 2 ≤ ℓ → ∀ j k, ‖taylorCoeff ℓ (lam β j k)‖ ≤ 25 * Real.exp (6 * C) * bigLambda G y := by
  obtain ⟨m₁, hlb⟩ := lam_bounds a b σ B C hσ0 hB hC
  obtain ⟨m₂, hm₂⟩ := exists_rpow_ge hσ0 (1 / B)
  refine ⟨max (max m₁ m₂) 1, fun m hm G y β hcore => ?_⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hΛ := hcore.lam
  rw [rpow_sub_one_eq (by omega : 0 < m)] at hΛ
  have hτ : B * (m : ℝ) ^ σ ≤ bigLambda G y * m := by
    have := mul_le_mul_of_nonneg_right hΛ hmpos.le
    rwa [mul_assoc, div_mul_cancel₀ _ hmpos.ne'] at this
  refine ⟨?_, hτ, fun ℓ hℓ j k => ?_⟩
  · have h := hm₂ m (by omega)
    have : 1 ≤ B * (m : ℝ) ^ σ := by rw [div_le_iff₀ hB] at h; linarith
    linarith
  · obtain ⟨h1, h2, h3, h4⟩ := hlb m (by omega) G y β hcore j k
    obtain ⟨l0, l1⟩ := lam_mem β j k
    refine (ElemAux.ckbound ℓ hℓ l0 l1).trans ?_
    have e6 : Real.exp (6 * C) = Real.exp (3 * C) * Real.exp (3 * C) := by rw [← Real.exp_add]; ring_nf
    have hd0 := density_nonneg G y
    have hd1 : 0 ≤ 1 - density G y := by linarith [density_le_one G y hcore.le_host]
    have : lam β j k * (1 - lam β j k) ≤ Real.exp (6 * C) * bigLambda G y := by
      rw [e6]; unfold bigLambda
      calc lam β j k * (1 - lam β j k) ≤ (Real.exp (3 * C) * density G y) * (Real.exp (3 * C) * (1 - density G y)) :=
            mul_le_mul h2 h4 (by linarith) (by positivity)
        _ = _ := by ring
    linarith

/-- The bounds `C_ℓ` for `coefR`: `C₁ = a/(2m τ^{1/2})`, `C₂ = 0`, `C_ℓ = c_L τ^{−ℓ/2}` (`ℓ ≥ 3`). -/
noncomputable def CbR (m : ℕ) (a cL τ : ℝ) (ℓ : ℕ) : ℝ :=
  if ℓ = 1 then a / (2 * m * Real.sqrt τ) else if ℓ = 2 then 0 else cL / Real.sqrt τ ^ ℓ

theorem coefR_bounds (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) {τ a cL : ℝ} (hτ : 0 < τ) (hm : 1 ≤ m)
    (hδ : ∀ j, |delta G y β j| ≤ a) (hc : ∀ ℓ, 2 ≤ ℓ → ∀ j k, ‖taylorCoeff ℓ (lam β j k)‖ ≤ cL) (ℓ₀ ℓhat : ℕ) :
    CoefBounds ℓhat (coefR G y β τ ℓ₀) (CbR m a cL τ) := by
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine ⟨fun j => ?_, fun j => ?_, fun j k _ => ?_, fun ℓ hℓ j k _ => ?_⟩
  · simp only [coefR_one, CbR, ite_true]
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, Complex.norm_ofNat]
    rw [div_le_iff₀ (by positivity)]
    have := hδ j
    field_simp
    nlinarith
  · simp [coefR_two, CbR]
  · simp [coefR_two, CbR]
  · have h3 : 3 ≤ ℓ := (mem_Icc.1 hℓ).1
    rw [coefR_high G y β τ ℓ₀ h3]
    simp only [CbR, show ℓ ≠ 1 by omega, show ℓ ≠ 2 by omega, ite_false]
    split_ifs
    · rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
      exact div_le_div_of_nonneg_right (hc ℓ (by omega) j k) (by positivity)
    · simp only [norm_zero]
      have := (norm_nonneg _).trans (hc ℓ (by omega) j k)
      positivity

/-! ### [IM] Lemma `better` -/

/-- The parity count: if `Σ ℓ_i` is even then `Σ_i (1 − (ℓ_i mod 2)/2) ≥ ⌈r/2⌉`. -/
theorem sum_weight_ge {r : ℕ} (ℓv : Fin r → ℕ) (hev : Even (∑ i, ℓv i)) :
    (((r + 1) / 2 : ℕ) : ℝ) ≤ ∑ i, (1 - ((ℓv i % 2 : ℕ) : ℝ) / 2) := by
  set o := ∑ i, ℓv i % 2 with ho
  have hmod : (∑ i, ℓv i) % 2 = o % 2 := by rw [ho, Finset.sum_nat_mod]
  have heven : o % 2 = 0 := by rw [← hmod]; exact Nat.even_iff.1 hev
  have hle : o ≤ r := by
    calc o ≤ ∑ _i : Fin r, 1 := sum_le_sum fun i _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
      _ = r := by simp
  have hsum : ∑ i, (1 - ((ℓv i % 2 : ℕ) : ℝ) / 2) = r - (o : ℝ) / 2 := by
    rw [sum_sub_distrib, ← sum_div, ho]; push_cast; simp
  rw [hsum]
  set q := (r + 1) / 2 with hq
  have : 2 * q ≤ 2 * r - o := by omega
  have h3 : ((2 * q : ℕ) : ℝ) ≤ ((2 * r - o : ℕ) : ℝ) := by exact_mod_cast this
  rw [Nat.cast_mul, Nat.cast_sub (by omega : o ≤ 2 * r), Nat.cast_mul, Nat.cast_ofNat] at h3
  linarith

/-- If `x C_ℓ ≤ C♯ x^{−σ e(ℓ)}` for `ℓ ∈ [1, ℓ̂]`, with `e(ℓ) = 1/2` for odd `ℓ` and `1` for even `ℓ`, then
`Π_i C_{ℓ_i} ≤ x^{−r} C♯^r x^{−σ⌈r/2⌉}` whenever `Σ ℓ_i` is even. -/
theorem prodBound_better {r ℓhat : ℕ} {x σ Csh : ℝ} (hx : 1 ≤ x) (hσ : 0 ≤ σ) (hC : 0 ≤ Csh) {Cb : ℕ → ℝ}
    (hCb : ∀ ℓ, 0 ≤ Cb ℓ)
    (hfac : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ ℓhat → x * Cb ℓ ≤ Csh * x ^ (-(σ * (1 - ((ℓ % 2 : ℕ) : ℝ) / 2)))) :
    ProdBound r ℓhat Cb (fun _ => 1) (x ^ (-(r : ℝ)) * Csh ^ r * x ^ (-(σ * ((r + 1) / 2 : ℕ)))) := by
  intro ℓv hrange hev
  have hx0 : 0 < x := by linarith
  rw [mul_one]
  have h1 : ∏ i, Cb (ℓv i) = x ^ (-(r : ℝ)) * ∏ i, (x * Cb (ℓv i)) := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← mul_assoc, Real.rpow_neg hx0.le,
      Real.rpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hx0.ne'), one_mul]
  have h2 : ∏ i, (x * Cb (ℓv i)) ≤ ∏ i, (Csh * x ^ (-(σ * (1 - ((ℓv i % 2 : ℕ) : ℝ) / 2)))) :=
    Finset.prod_le_prod₀ (fun i _ => mul_nonneg hx0.le (hCb _)) fun i _ => hfac _ (hrange i).1 (hrange i).2
  have h3 : ∏ i, (Csh * x ^ (-(σ * (1 - ((ℓv i % 2 : ℕ) : ℝ) / 2)))) =
      Csh ^ r * x ^ (-(σ * ∑ i, (1 - ((ℓv i % 2 : ℕ) : ℝ) / 2))) := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.rpow_sum_of_pos hx0, mul_sum,
      ← sum_neg_distrib]
  have h4 : x ^ (-(σ * ∑ i, (1 - ((ℓv i % 2 : ℕ) : ℝ) / 2))) ≤ x ^ (-(σ * ((r + 1) / 2 : ℕ))) :=
    Real.rpow_le_rpow_of_exponent_le hx (by nlinarith [sum_weight_ge ℓv hev])
  rw [h1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hx0 _).le
  rw [h3] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left h4 (pow_nonneg hC _))

/-- `τ^{−1/2} ≤ B^{−1/2} x^{−σ/2}` and `τ^{−1} ≤ B^{−1} x^{−σ}` when `τ ≥ B x^σ`. -/
theorem tau_pow_le {x τ B σ : ℝ} (hx : 0 < x) (hB : 0 < B) (hτB : B * x ^ σ ≤ τ) (z : ℝ) (hz : z ≤ 0) :
    τ ^ z ≤ B ^ z * x ^ (σ * z) := by
  have hpos : 0 < B * x ^ σ := mul_pos hB (Real.rpow_pos_of_pos hx _)
  calc τ ^ z ≤ (B * x ^ σ) ^ z := Real.rpow_le_rpow_of_nonpos hpos hτB hz
    _ = B ^ z * x ^ (σ * z) := by rw [Real.mul_rpow hB.le (Real.rpow_pos_of_pos hx _).le, ← Real.rpow_mul hx.le]

/-- The per-factor bound for `CbR`, with `c_L = c₀ τ/m` and `C♯ = (a/2 + c₀)(B^{−1/2} + B^{−1})`. -/
theorem CbR_factor {m : ℕ} {τ a B σ c₀ : ℝ} (hm : 1 ≤ m) (ha : 0 ≤ a) (hc₀ : 0 ≤ c₀) (hB : 0 < B)
    (hτ1 : 1 ≤ τ) (hτB : B * (m : ℝ) ^ σ ≤ τ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (m : ℝ) * CbR m a (c₀ * τ / m) τ ℓ ≤
      ((a / 2 + c₀) * (B ^ (-(1 / 2 : ℝ)) + B⁻¹)) * (m : ℝ) ^ (-(σ * (1 - ((ℓ % 2 : ℕ) : ℝ) / 2))) := by
  have hx : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hτ : 0 < τ := by linarith
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  have hs1 : 1 ≤ Real.sqrt τ := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hτ1
  have hsq : Real.sqrt τ = τ ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow τ
  have hBh : 0 < B ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hB _
  have hBi : 0 < B⁻¹ := inv_pos.2 hB
  -- `1/√τ ≤ B^{−1/2} x^{−σ/2}` and `1/τ ≤ B^{−1} x^{−σ}`
  have k1 : 1 / Real.sqrt τ ≤ B ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(σ / 2)) := by
    have := tau_pow_le hx hB hτB (-(1 / 2 : ℝ)) (by norm_num)
    rw [hsq, one_div, ← Real.rpow_neg hτ.le]
    convert this using 2; ring
  have k2 : 1 / τ ≤ B⁻¹ * (m : ℝ) ^ (-σ) := by
    have := tau_pow_le hx hB hτB (-1) (by norm_num)
    rw [Real.rpow_neg_one, Real.rpow_neg_one, mul_neg_one] at this
    rwa [one_div]
  have hxσ1 : 0 < (m : ℝ) ^ (-(σ / 2)) := Real.rpow_pos_of_pos hx _
  have hxσ2 : 0 < (m : ℝ) ^ (-σ) := Real.rpow_pos_of_pos hx _
  rcases Nat.lt_or_ge ℓ 3 with h3 | h3
  · interval_cases ℓ
    · -- `ℓ = 1`
      simp only [CbR, ite_true]
      norm_num
      have e : (m : ℝ) * (a / (2 * m * Real.sqrt τ)) = a / 2 * (1 / Real.sqrt τ) := by field_simp
      rw [e]
      calc a / 2 * (1 / Real.sqrt τ) ≤ a / 2 * (B ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(σ / 2))) :=
            mul_le_mul_of_nonneg_left k1 (by linarith)
        _ ≤ (a / 2 + c₀) * (B ^ (-(1 / 2 : ℝ)) + B⁻¹) * (m : ℝ) ^ (-(σ / 2)) := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ hxσ1.le
            exact mul_le_mul (by linarith) (by linarith) hBh.le (by linarith)
        _ = _ := by congr 2; ring
    · -- `ℓ = 2`
      simp only [CbR]; norm_num
      positivity
  · -- `ℓ ≥ 3`: `m C_ℓ = c₀ / √τ^{ℓ−2}`
    simp only [CbR, show ℓ ≠ 1 by omega, show ℓ ≠ 2 by omega, ite_false]
    have e : (m : ℝ) * (c₀ * τ / m / Real.sqrt τ ^ ℓ) = c₀ / Real.sqrt τ ^ (ℓ - 2) := by
      have : Real.sqrt τ ^ ℓ = Real.sqrt τ ^ (ℓ - 2) * τ := by
        have h2 : Real.sqrt τ ^ ℓ = Real.sqrt τ ^ (ℓ - 2) * Real.sqrt τ ^ 2 := by
          rw [← pow_add]; congr 1; omega
        rw [h2, Real.sq_sqrt hτ.le]
      rw [this]; field_simp
    rw [e]
    rcases Nat.even_or_odd ℓ with hev | hodd
    · have hmod : ℓ % 2 = 0 := Nat.even_iff.1 hev
      rw [hmod]; norm_num
      have : τ ≤ Real.sqrt τ ^ (ℓ - 2) := by
        calc τ = Real.sqrt τ ^ 2 := (Real.sq_sqrt hτ.le).symm
          _ ≤ Real.sqrt τ ^ (ℓ - 2) := pow_le_pow_right₀ hs1 (by obtain ⟨k, hk⟩ := hev; omega)
      calc c₀ / Real.sqrt τ ^ (ℓ - 2) ≤ c₀ * (1 / τ) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_left hc₀ hτ this
        _ ≤ c₀ * (B⁻¹ * (m : ℝ) ^ (-σ)) := mul_le_mul_of_nonneg_left k2 hc₀
        _ ≤ (a / 2 + c₀) * (B ^ (-(1 / 2 : ℝ)) + B⁻¹) * (m : ℝ) ^ (-σ) := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ hxσ2.le
            exact mul_le_mul (by linarith) (by linarith) hBi.le (by positivity)
    · have hmod : ℓ % 2 = 1 := Nat.odd_iff.1 hodd
      rw [hmod]; norm_num
      have : Real.sqrt τ ≤ Real.sqrt τ ^ (ℓ - 2) := by
        calc Real.sqrt τ = Real.sqrt τ ^ 1 := (pow_one _).symm
          _ ≤ Real.sqrt τ ^ (ℓ - 2) := pow_le_pow_right₀ hs1 (by omega)
      calc c₀ / Real.sqrt τ ^ (ℓ - 2) ≤ c₀ * (1 / Real.sqrt τ) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_left hc₀ hs this
        _ ≤ c₀ * (B ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(σ / 2))) := mul_le_mul_of_nonneg_left k1 hc₀
        _ ≤ (a / 2 + c₀) * (B ^ (-(1 / 2 : ℝ)) + B⁻¹) * (m : ℝ) ^ (-(σ / 2)) := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ hxσ1.le
            exact mul_le_mul (by linarith) (by linarith) hBh.le (by positivity)
        _ = _ := by congr 2; ring

/-- **[IM] Lemma `quadform` (d)** (covariance bounds; notes/im_explicit.md, Corollary COV from QINV′): for `m ≥ m₀`,
`Y ~ N(0, Q_w⁻¹)` satisfies (covarbounds) with `τ = Λm`. -/
theorem covbounds_Qw (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ A : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      CovBounds (Qw G β)⁻¹ (bigLambda G y * m) A := by
  obtain ⟨m₁, hwb⟩ := Qw_weight_bounds a b σ B C hσ0 hB hC
  obtain ⟨m₂, hdb⟩ := Qw_diag_bounds a b σ B C hσ0 hB hC
  set e6 := Real.exp (6 * C) with he6
  set c₀ := 2 * e6 * (1 + 2 * e6 * e6) with hc₀
  have he6p : 0 < e6 := Real.exp_pos _
  have he6m : Real.exp (-(6 * C)) = e6⁻¹ := by rw [he6, Real.exp_neg]
  have he1 : 1 ≤ e6 := Real.one_le_exp (by linarith)
  refine ⟨max (max m₁ m₂) 12, 8 * e6 * e6 * c₀, fun m hm G y β hcore => ?_⟩
  have hm12 : (12 : ℝ) ≤ m := by exact_mod_cast (le_of_max_le_right hm)
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by linarith
  have hΛ := bigLambda_pos_of_core hcore hB hmpos
  set Λ := bigLambda G y with hΛdef
  set Q := Qw G β with hQ
  have hw := hwb m (by omega) G y β hcore
  have hd := hdb m (by omega) G y β hcore
  have hs : 0 < Λ * m := mul_pos hΛ hmr
  set wlo := e6⁻¹ * Λ with hwlo
  set ω := e6 * Λ with hω
  set μ := wlo * ((m : ℝ) - 6) with hμ
  have hwlo0 : 0 < wlo := by positivity
  have hμ0 : 0 < μ := mul_pos hwlo0 (by linarith)
  have hquad : ∀ x : Fin m → ℝ, μ * ∑ j, x j ^ 2 ≤ ∑ j, x j * (Q.mulVec x) j := fun x =>
    Qw_quad_ge G β (by omega) hcore.host hwlo0.le (fun j k => by rw [hwlo, ← he6m]; exact (hw j k).1) x
  have hdiagpos : ∀ j, 0 < Q j j := fun j => by
    have h1 := (hd j).1
    rw [le_div_iff₀ hs] at h1
    have : 0 < Real.exp (-(6 * C)) / 2 * (Λ * m) := by positivity
    linarith
  have hoff : ∀ j k, j ≠ k → |Q j k| ≤ ω := fun j k hjk => by
    simp only [hQ, Qw, hjk, ↓reduceIte]
    split_ifs
    · rw [abs_of_pos (mul_pos (lam_mem β j k).1 (by linarith [(lam_mem β j k).2]))]
      exact (hw j k).2
    · simp only [abs_zero]; positivity
  have hω0 : 0 ≤ ω := (mul_pos he6p hΛ).le
  have hnum : 0 ≤ 1 + (m : ℝ) * ω / μ := by
    have : 0 ≤ (m : ℝ) * ω / μ := div_nonneg (mul_nonneg hmr.le hω0) hμ0.le
    linarith
  obtain ⟨-, hcol, hoffb, -⟩ := InvAux.inv_bounds Q hμ0 hω0 hquad hdiagpos hoff
  -- `1/Q_kk ≤ 2e^{6C}/(Λm)` and `mω/μ ≤ 2e^{12C}`
  have hinvd : ∀ k, 1 / Q k k ≤ 2 * e6 / (Λ * m) := fun k => by
    have h1 := (hd k).1
    rw [le_div_iff₀ hs, he6m] at h1
    rw [div_le_div_iff₀ (hdiagpos k) hs]
    have : (Λ * m) = e6 * (e6⁻¹ / 2 * (Λ * m)) * 2 := by field_simp
    nlinarith
  have hmω : (m : ℝ) * ω / μ ≤ 2 * e6 * e6 := by
    rw [hμ, hω, hwlo, div_le_iff₀ (by positivity)]
    have : (m : ℝ) ≤ 2 * ((m : ℝ) - 6) := by linarith
    have h2 : (m : ℝ) * (e6 * Λ) = e6 * e6 * Λ * e6⁻¹ * m := by field_simp
    rw [h2]
    have h3 : 2 * e6 * e6 * (e6⁻¹ * Λ * ((m : ℝ) - 6)) = e6 * e6 * Λ * e6⁻¹ * (2 * ((m : ℝ) - 6)) := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hcolb : ∀ k, ∑ l, |Q⁻¹ l k| ≤ c₀ / (Λ * m) := fun k => by
    refine (hcol k).trans ?_
    rw [div_eq_mul_one_div (1 + _)]
    calc (1 + (m : ℝ) * ω / μ) * (1 / Q k k) ≤ (1 + 2 * e6 * e6) * (2 * e6 / (Λ * m)) :=
          mul_le_mul (by linarith) (hinvd k) (one_div_pos.mpr (hdiagpos k)).le (by positivity)
      _ = c₀ / (Λ * m) := by rw [hc₀]; ring
  have hentry : ∀ j k, |Q⁻¹ j k| ≤ c₀ / (Λ * m) := fun j k =>
    (single_le_sum (f := fun l => |Q⁻¹ l k|) (fun l _ => abs_nonneg _) (mem_univ j)).trans (hcolb k)
  have hoffe : ∀ j k, j ≠ k → |Q⁻¹ j k| ≤ 2 * e6 * e6 / m * (c₀ / (Λ * m)) := fun j k hjk => by
    refine (hoffb j k hjk).trans ?_
    have hωQ : ω / Q j j ≤ 2 * e6 * e6 / m := by
      rw [div_eq_mul_one_div ω]
      calc ω * (1 / Q j j) ≤ (e6 * Λ) * (2 * e6 / (Λ * m)) := mul_le_mul_of_nonneg_left (hinvd j) hω0
        _ = 2 * e6 * e6 / m := by field_simp
    refine mul_le_mul hωQ ?_ (div_nonneg hnum (hdiagpos k).le) (by positivity)
    calc (1 + (m : ℝ) * ω / μ) / Q k k = (1 + (m : ℝ) * ω / μ) * (1 / Q k k) := by ring
      _ ≤ (1 + 2 * e6 * e6) * (2 * e6 / (Λ * m)) :=
          mul_le_mul (by linarith) (hinvd k) (one_div_pos.mpr (hdiagpos k)).le (by positivity)
      _ = c₀ / (Λ * m) := by rw [hc₀]; ring
  intro j k u v
  have hsum4 : ∀ M : ℝ, (|Q⁻¹ j u| ≤ M) → (|Q⁻¹ j v| ≤ M) → (|Q⁻¹ k u| ≤ M) → (|Q⁻¹ k v| ≤ M) →
      |Λ * m * (Q⁻¹ j u + Q⁻¹ j v + Q⁻¹ k u + Q⁻¹ k v)| ≤ Λ * m * (4 * M) := fun M h1 h2 h3 h4 => by
    rw [abs_mul, abs_of_pos hs]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    calc |Q⁻¹ j u + Q⁻¹ j v + Q⁻¹ k u + Q⁻¹ k v| ≤ |Q⁻¹ j u| + |Q⁻¹ j v| + |Q⁻¹ k u| + |Q⁻¹ k v| := by
          have := abs_add_le (Q⁻¹ j u + Q⁻¹ j v + Q⁻¹ k u) (Q⁻¹ k v)
          have := abs_add_le (Q⁻¹ j u + Q⁻¹ j v) (Q⁻¹ k u)
          have := abs_add_le (Q⁻¹ j u) (Q⁻¹ j v)
          linarith
      _ ≤ 4 * M := by linarith
  have hc₀0 : 0 < c₀ := by positivity
  split_ifs with hmeet
  · refine (hsum4 _ (hentry j u) (hentry j v) (hentry k u) (hentry k v)).trans ?_
    have e1 : Λ * m * (4 * (c₀ / (Λ * m))) = 4 * c₀ := by field_simp
    rw [e1]
    have h11 : 1 ≤ e6 * e6 := by nlinarith
    nlinarith
  · push Not at hmeet
    obtain ⟨h1, h2, h3, h4⟩ := hmeet
    refine (hsum4 _ (hoffe j u h1) (hoffe j v h2) (hoffe k u h3) (hoffe k v h4)).trans (le_of_eq ?_)
    field_simp
    ring

theorem Qw_inv_symm (G : Host m) (β : Fin m → ℝ) : ((Qw G β)⁻¹).IsSymm := by
  have h : (Qw G β).IsSymm := by
    have := (Qw_symm G β).eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  exact h.inv

theorem kappa_eq (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) {τ : ℝ} (hτ : 0 < τ) {ℓ ℓhat : ℕ} (hℓ : ℓ ≤ ℓhat)
    (r : ℕ) : kappa G y β ℓ r = kappaPoly (Qw G β)⁻¹ (pairPoly τ ℓhat (coefR G y β τ ℓ)) r := by
  rw [kappa, kappaPoly, polyR_eq_pairPoly G y β hτ hℓ]

/-- **[IM] Lemma `better`** (case `γ ≡ 0`): `κ_r(R_ℓ(Y)) = O(m^{1−⌈r/2⌉σ})`, uniformly for `ℓ ≤ ℓ̂`, `1 ≤ r ≤ r̂`. -/
theorem better (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) (ℓhat rhat : ℕ) :
    ∃ m₀ : ℕ, ∃ K : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      ∀ ℓ ≤ ℓhat, ∀ r ∈ Icc 1 rhat, ‖kappa G y β ℓ r‖ ≤ K * (m : ℝ) ^ (1 - σ * ((r + 1) / 2 : ℕ)) := by
  obtain ⟨m₁, A, hcov⟩ := covbounds_Qw a b σ B C hσ0 hσ1 hB hC
  obtain ⟨m₂, hpar⟩ := param_bounds a b σ B C hσ0 hB hC
  have hK : ∀ r : ℕ, ∃ K : ℝ, 1 ≤ r → ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
      (c : ℕ → Fin n → Fin n → ℂ) (Cb : ℕ → ℝ) (M : ℝ), 1 ≤ n → S.PosDef → 0 < τ → CovBounds S τ A →
        (∀ ℓ, 0 ≤ Cb ℓ) → CoefBounds ℓhat c Cb → ProdBound r (max ℓhat 2) Cb (fun _ => 1) M →
          ‖kappaPoly S (pairPoly τ ℓhat c) r‖ ≤ K * (n : ℝ) ^ (r + 1) * M := by
    intro r
    by_cases hr : 1 ≤ r
    · obtain ⟨K, hK⟩ := maxcumcor r ℓhat hr A
      exact ⟨K, fun _ => hK⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose Kf hKf using hK
  set c₀ := 25 * Real.exp (6 * C) with hc₀
  set Csh := (a / 2 + c₀) * (B ^ (-(1 / 2 : ℝ)) + B⁻¹) with hCsh
  refine ⟨max (max m₁ m₂) 7, ∑ r ∈ Icc 1 rhat, |Kf r| * Csh ^ r, fun m hm G y β hcore ℓ hℓ r hr => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hx : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hx1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  obtain ⟨hτ1, hτB, hck⟩ := hpar m (by omega) G y β hcore
  set τ := bigLambda G y * m with hτdef
  have hτ : 0 < τ := by linarith
  have ha : 0 ≤ a := (abs_nonneg _).trans (hcore.delta_inf ⟨0, by omega⟩)
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hCsh : 0 ≤ Csh := by
    have : 0 ≤ B ^ (-(1 / 2 : ℝ)) := (Real.rpow_pos_of_pos hB _).le
    have : 0 ≤ B⁻¹ := (inv_pos.2 hB).le
    positivity
  -- the coefficient bounds, with `c_L = c₀ Λ = c₀ τ / m`
  have hcL : ∀ ℓ', 2 ≤ ℓ' → ∀ j k, ‖taylorCoeff ℓ' (lam β j k)‖ ≤ c₀ * τ / m := by
    intro ℓ' hℓ' j k
    have := hck ℓ' hℓ' j k
    rw [hτdef, mul_div_assoc, mul_div_cancel_right₀ _ hx.ne']
    linarith
  have hcb := coefR_bounds G y β hτ hm1 hcore.delta_inf hcL ℓ ℓhat
  have hCb0 : ∀ ℓ', 0 ≤ CbR m a (c₀ * τ / m) τ ℓ' := by
    intro ℓ'; unfold CbR; split_ifs <;> positivity
  have hpb := prodBound_better (r := r) (ℓhat := max ℓhat 2) hx1 hσ0.le hCsh hCb0
    (fun ℓ' h1 _ => CbR_factor hm1 ha hc₀0 hB hτ1 hτB ℓ' h1)
  have hmain := hKf r (mem_Icc.1 hr).1 m (Qw G β)⁻¹ τ (coefR G y β τ ℓ) (CbR m a (c₀ * τ / m) τ) _ hm1
    (MainAux.Qw_posDef G β (by omega) hcore.host).inv hτ (hcov m (by omega) G y β hcore) hCb0 hcb hpb
  rw [kappa_eq G y β hτ hℓ r]
  refine hmain.trans ?_
  -- `K_r m^{r+1} · m^{−r} C♯^r m^{−σ⌈r/2⌉} = K_r C♯^r m^{1−σ⌈r/2⌉}`
  have e : (m : ℝ) ^ (r + 1) * ((m : ℝ) ^ (-(r : ℝ)) * Csh ^ r * (m : ℝ) ^ (-(σ * ((r + 1) / 2 : ℕ)))) =
      Csh ^ r * (m : ℝ) ^ (1 - σ * ((r + 1) / 2 : ℕ)) := by
    rw [show (1 : ℝ) - σ * ((r + 1) / 2 : ℕ) = ((r + 1 : ℕ) : ℝ) + -(r : ℝ) + -(σ * ((r + 1) / 2 : ℕ)) by
      push_cast; ring, Real.rpow_add hx, Real.rpow_add hx, Real.rpow_natCast]
    ring
  have hxe : 0 ≤ (m : ℝ) ^ (1 - σ * ((r + 1) / 2 : ℕ)) := (Real.rpow_pos_of_pos hx _).le
  calc Kf r * (m : ℝ) ^ (r + 1) * ((m : ℝ) ^ (-(r : ℝ)) * Csh ^ r * (m : ℝ) ^ (-(σ * ((r + 1) / 2 : ℕ))))
      = Kf r * Csh ^ r * (m : ℝ) ^ (1 - σ * ((r + 1) / 2 : ℕ)) := by rw [mul_assoc, e]; ring
    _ ≤ |Kf r| * Csh ^ r * (m : ℝ) ^ (1 - σ * ((r + 1) / 2 : ℕ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hCsh _)) hxe
    _ ≤ (∑ r ∈ Icc 1 rhat, |Kf r| * Csh ^ r) * (m : ℝ) ^ (1 - σ * ((r + 1) / 2 : ℕ)) := by
        refine mul_le_mul_of_nonneg_right ?_ hxe
        exact single_le_sum (f := fun r => |Kf r| * Csh ^ r) (fun i _ => by positivity) hr

end MainAux

end RegularSampling.IM
