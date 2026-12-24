/-
  [IM] §4.3 (Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731), Lemma `cumdifference`: the
  coefficient hypotheses of the comparison `TileCmp` for the base exponent `R` (forms `T`) and the tile exponent
  `R̃` (forms `TP`). For the comparison the quadratic part of `R̃` is taken *before* redistribution (`B`, not `Γ`):
  both give the same polynomial on the range of `TP`, hence the same cumulants.
  With `τ = Λm ≥ 1`, coefficient bounds `C_ℓ = s_ℓ/m`:
  * `s₁ = (a + 1 + 4e₆K²Λ(mX₀ + 3X₃))/(2√τ)`, `s₂ = 16πe₆`, `s₃ = 72e₆/√τ`;
  * `L₁ = 2e₆K²ΛmX₃/√τ`, `L₂ = 16e₆X₃`, `L₃ = 128e₆X₃/√τ`.
-/
import RegularSampling.Analysis.IMProof.TileHyp

namespace RegularSampling.IM

namespace IBoundAux

open Finset Matrix Complex FlCAux MainAux CumAux

variable {m : ℕ}

/-- On the range of `TP`, the polynomial with `Γ` equals the one with `B`. -/
theorem evalR_polyRG_redist (G : Host m) (y : Fin m → ℕ) (β θ : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
    (hdet : T.det ≠ 0) (J : Finset (Fin m)) (μ : Fin m × Fin m → ℂ) (ℓ : ℕ) (x : Fin m → ℝ) :
    evalR ((T * Pm J) *ᵥ x) (polyRG (FourierAux.edges G) (linR G y β θ (PiM T J)) (gamR G β θ (PiM T J)) μ ℓ) =
      evalR ((T * Pm J) *ᵥ x) (polyRG (FourierAux.edges G) (linR G y β θ (PiM T J)) (Bco G β θ) μ ℓ) := by
  rw [evalR_polyRG, evalR_polyRG]
  have h2 : pairForm (gamR G β θ (PiM T J)) ((T * Pm J) *ᵥ x) = pairForm (Bco G β θ) ((T * Pm J) *ᵥ x) := by
    unfold gamR
    rw [polar_eq _ (sandwich_symm _ _ (pairMat_symm _)), quad_redist _ _ _ (PiM_fix hdet J x),
      ← pairForm_eq_quad]
  unfold pairForm at h2
  rw [h2]

theorem Bco_diag (G : Host m) (β θ : Fin m → ℝ) (j : Fin m) : Bco G β θ j j = 0 := by
  unfold Bco
  rw [if_neg]
  intro h
  exact lt_irrefl _ (FourierAux.mem_edges.1 h).1

theorem sqrt_pow_ge {τ : ℝ} (hτ1 : 1 ≤ τ) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : τ * Real.sqrt τ ≤ Real.sqrt τ ^ ℓ := by
  have hs1 : 1 ≤ Real.sqrt τ := Real.one_le_sqrt.2 hτ1
  calc τ * Real.sqrt τ = Real.sqrt τ ^ 3 := by
        rw [pow_succ, sq, Real.mul_self_sqrt (by linarith)]
    _ ≤ Real.sqrt τ ^ ℓ := pow_le_pow_right₀ hs1 hℓ

/-- An order-`≥ 3` coefficient `z` with `|z| ≤ cΛ`, divided by `τ^{ℓ/2}`, is `≤ c/(m√τ)`. -/
theorem coef3_le {τ Λ c : ℝ} (hτ : τ = Λ * m) (hτ1 : 1 ≤ τ) (hm : 0 < m) {z : ℂ} (hz : ‖z‖ ≤ c * Λ)
    {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : ‖z / ((Real.sqrt τ : ℝ) : ℂ) ^ ℓ‖ ≤ c / Real.sqrt τ / m := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hτ0 : 0 < τ := by linarith
  have hΛ : 0 < Λ := by
    rw [hτ] at hτ0; exact pos_of_mul_pos_left hτ0 hmr.le
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ0
  have hp := sqrt_pow_ge hτ1 hℓ
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le, div_le_iff₀ (by positivity)]
  have hc : 0 ≤ c := by
    have := (norm_nonneg z).trans hz; exact nonneg_of_mul_nonneg_left this hΛ
  calc ‖z‖ ≤ c * Λ := hz
    _ = c / Real.sqrt τ / m * (τ * Real.sqrt τ) := by rw [hτ]; field_simp
    _ ≤ c / Real.sqrt τ / m * Real.sqrt τ ^ ℓ := mul_le_mul_of_nonneg_left hp (by positivity)

section cRGApply

variable {E : Finset (Fin m × Fin m)} {lin : Fin m → ℂ} {γ : Fin m → Fin m → ℂ} {μ : Fin m × Fin m → ℂ} {τ : ℝ}

theorem cRG_one (j k : Fin m) : cRG E lin γ μ τ 1 j k = lin j / (2 * ((Real.sqrt τ : ℝ) : ℂ)) := by
  simp [cRG]

theorem cRG_two_diag (j : Fin m) : cRG E lin γ μ τ 2 j j = γ j j / (τ : ℂ) := by
  simp [cRG]

theorem cRG_two_lt {j k : Fin m} (h : j < k) : cRG E lin γ μ τ 2 j k = (γ j k + γ k j) / (τ : ℂ) := by
  simp [cRG, h]

theorem cRG_ge3 {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (j k : Fin m) :
    cRG E lin γ μ τ ℓ j k = if (j, k) ∈ E then tcC ℓ (μ (j, k)) / ((Real.sqrt τ : ℝ) : ℂ) ^ ℓ else 0 := by
  simp [cRG, show ℓ ≠ 1 by omega, show ℓ ≠ 2 by omega]

end cRGApply

theorem sOf_one (s1 s2 s3 : ℝ) : sOf s1 s2 s3 1 = s1 := by simp [sOf]
theorem sOf_two (s1 s2 s3 : ℝ) : sOf s1 s2 s3 2 = s2 := by simp [sOf]
theorem sOf_ge3 (s1 s2 s3 : ℝ) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : sOf s1 s2 s3 ℓ = s3 := by
  simp [sOf, show ℓ ≠ 1 by omega, show ℓ ≠ 2 by omega]

theorem norm_div_two_sqrt (z : ℂ) (τ : ℝ) :
    ‖z / (2 * ((Real.sqrt τ : ℝ) : ℂ))‖ = ‖z‖ / (2 * Real.sqrt τ) := by
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]; norm_num

theorem norm_div_ofReal (z : ℂ) {τ : ℝ} (hτ : 0 ≤ τ) : ‖z / (τ : ℂ)‖ = ‖z‖ / τ := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hτ]

section Coef

variable {G : Host m} {y : Fin m → ℕ} {β θ : Fin m → ℝ} {Λ e6 a X₀ X₃ τ : ℝ}
  {Q : Matrix (Fin m) (Fin m) ℝ} {s K : ℝ} {T : Matrix (Fin m) (Fin m) ℝ}

/-- `CoefBounds` for the base exponent. -/
theorem coefBounds_base (ℓhat : ℕ) (hτ : τ = Λ * m) (hτ1 : 1 ≤ τ) (hm : 0 < m)
    (he6 : 0 ≤ e6) (hl : ∀ j k, lam β j k * (1 - lam β j k) ≤ e6 * Λ) (hδ : ∀ j, |delta G y β j| ≤ a)
    {s1 s2 s3 : ℝ} (hs1 : a / (2 * Real.sqrt τ) ≤ s1) (hs2 : 0 ≤ s2) (hs3 : 72 * e6 / Real.sqrt τ ≤ s3) :
    CoefBounds ℓhat (cRG (FourierAux.edges G) (fun j => Complex.I * delta G y β j) (fun _ _ => 0)
      (fun q => (lam β q.1 q.2 : ℂ)) τ) (fun ℓ => sOf s1 s2 s3 ℓ / m) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hτ0 : 0 ≤ τ := by linarith
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.2 (by linarith)
  refine ⟨fun j => ?_, fun j => ?_, fun j k hjk => ?_, fun ℓ hℓ j k hjk => ?_⟩ <;> beta_reduce
  · rw [cRG_one, sOf_one, mul_div_cancel₀ _ hmr.ne', norm_div_two_sqrt, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact (div_le_div_of_nonneg_right (hδ j) (by positivity)).trans hs1
  · rw [cRG_two_diag, sOf_two, mul_div_cancel₀ _ hmr.ne']
    simpa using hs2
  · rw [cRG_two_lt hjk, sOf_two]
    simpa using div_nonneg hs2 hmr.le
  · have hℓ3 : 3 ≤ ℓ := (mem_Icc.1 hℓ).1
    rw [cRG_ge3 hℓ3, sOf_ge3 _ _ _ hℓ3]
    split_ifs
    · refine (coef3_le hτ hτ1 hm ?_ hℓ3).trans (div_le_div_of_nonneg_right hs3 hmr.le)
      have h := norm_tcC_lam_le β j k ℓ (by omega)
      have := hl j k
      linarith
    · rw [norm_zero]
      exact div_nonneg ((div_nonneg (by linarith) hs.le).trans hs3) hmr.le

/-- `CoefBounds` for the tile exponent (quadratic part `B`). -/
theorem coefBounds_tile (hT : GoodT Q s K T) (J : Finset (Fin m)) (ℓhat : ℕ) (hτ : τ = Λ * m) (hτ1 : 1 ≤ τ)
    (hm : 0 < m) (he6 : 0 ≤ e6) (he : 0 ≤ e6 * Λ) (hl : ∀ j k, lam β j k * (1 - lam β j k) ≤ e6 * Λ)
    (hreg : ∀ p ∈ FourierAux.edges G, Regime (lam β p.1 p.2) (θ p.1 + θ p.2)) (hX₀ : 0 ≤ X₀)
    (hout : ∀ j, j ∉ J → |θ j| ≤ X₀) (hsum : ∑ j, |θ j| ≤ X₃) (hπ : ∀ j, |θ j| ≤ Real.pi)
    (hδ : ∀ j, |delta G y β j| ≤ a) {s1 s2 s3 : ℝ}
    (hs1 : (a + 4 * e6 * K ^ 2 * Λ * (m * X₀ + 3 * X₃)) / (2 * Real.sqrt τ) ≤ s1)
    (hs2 : 16 * Real.pi * e6 ≤ s2) (hs3 : 72 * e6 / Real.sqrt τ ≤ s3) :
    CoefBounds ℓhat (cRG (FourierAux.edges G) (linR G y β θ (PiM T J)) (Bco G β θ)
      (fun q => lamT β θ q.1 q.2) τ) (fun ℓ => sOf s1 s2 s3 ℓ / m) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hτ0 : 0 < τ := by linarith
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ0
  have hR := rgHyp_tile (y := y) (a := a) hT J he hl hreg hX₀ hout hsum hm hδ
  refine ⟨fun j => ?_, fun j => ?_, fun j k hjk => ?_, fun ℓ hℓ j k hjk => ?_⟩ <;> beta_reduce
  · rw [cRG_one, sOf_one, mul_div_cancel₀ _ hmr.ne', norm_div_two_sqrt]
    exact (div_le_div_of_nonneg_right (hR.lin j) (by positivity)).trans hs1
  · rw [cRG_two_diag, sOf_two, mul_div_cancel₀ _ hmr.ne', Bco_diag]
    simpa using (by positivity : (0 : ℝ) ≤ 16 * Real.pi * e6).trans hs2
  · rw [cRG_two_lt hjk, sOf_two, norm_div_ofReal _ hτ0.le]
    have h1 := norm_Bco_le hl hreg j k
    have h2 := norm_Bco_le hl hreg k j
    have h3 : ‖Bco G β θ j k + Bco G β θ k j‖ ≤ 16 * Real.pi * (e6 * Λ) := by
      refine (norm_add_le _ _).trans ?_
      have := hπ j; have := hπ k
      nlinarith
    rw [div_le_div_iff₀ hτ0 hmr, hτ]
    calc ‖Bco G β θ j k + Bco G β θ k j‖ * m ≤ 16 * Real.pi * (e6 * Λ) * m :=
          mul_le_mul_of_nonneg_right h3 hmr.le
      _ ≤ s2 * (Λ * m) := by nlinarith [Real.pi_pos]
  · have hℓ3 : 3 ≤ ℓ := (mem_Icc.1 hℓ).1
    rw [cRG_ge3 hℓ3, sOf_ge3 _ _ _ hℓ3]
    split_ifs with he'
    · refine (coef3_le hτ hτ1 hm ?_ hℓ3).trans (div_le_div_of_nonneg_right hs3 hmr.le)
      have := hR.coef (j, k) he' ℓ hℓ3
      simp only at this
      linarith
    · rw [norm_zero]
      exact div_nonneg ((div_nonneg (by linarith) hs.le).trans hs3) hmr.le

theorem sum_filter_le_sum (f : Fin m → Fin m → ℝ) (hf : ∀ j k, 0 ≤ f j k) :
    ∑ j, ∑ k ∈ univ.filter (j < ·), f j k ≤ ∑ j, ∑ k, f j k :=
  sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => hf j k

theorem sum_sum_abs_add (θ : Fin m → ℝ) : ∑ j : Fin m, ∑ k : Fin m, (|θ j| + |θ k|) = 2 * m * ∑ j, |θ j| := by
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  ring

/-- `L₁`: the linear coefficients change by `α`. -/
theorem L1_bound (hT : GoodT Q s K T) (J : Finset (Fin m)) (he : 0 ≤ e6 * Λ)
    (hl : ∀ j k, lam β j k * (1 - lam β j k) ≤ e6 * Λ)
    (hreg : ∀ p ∈ FourierAux.edges G, Regime (lam β p.1 p.2) (θ p.1 + θ p.2)) (hsum : ∑ j, |θ j| ≤ X₃)
    (γ γ' : Fin m → Fin m → ℂ) (μ μ' : Fin m × Fin m → ℂ) :
    ∑ j, ‖cRG (FourierAux.edges G) (fun j => Complex.I * delta G y β j) γ μ τ 1 j j -
      cRG (FourierAux.edges G) (linR G y β θ (PiM T J)) γ' μ' τ 1 j j‖ ≤
        K ^ 2 * (4 * (e6 * Λ) * m * X₃) / (2 * Real.sqrt τ) := by
  have e : ∀ j, cRG (FourierAux.edges G) (fun j => Complex.I * delta G y β j) γ μ τ 1 j j -
      cRG (FourierAux.edges G) (linR G y β θ (PiM T J)) γ' μ' τ 1 j j =
      -(∑ l, (PiM T J l j : ℂ) * Avec G β θ l) / (2 * ((Real.sqrt τ : ℝ) : ℂ)) := fun j => by
    rw [cRG_one, cRG_one, ← sub_div]
    unfold linR
    ring
  simp only [e, norm_div_two_sqrt, norm_neg]
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (sum_alpha_le hT J he hl hreg hsum) (by positivity)

/-- `L₂` (diagonal): both are `0`. -/
theorem L2d_bound (μ μ' : Fin m × Fin m → ℂ) (lin lin' : Fin m → ℂ) :
    ∑ j, ‖cRG (FourierAux.edges G) lin (fun _ _ => 0) μ τ 2 j j -
      cRG (FourierAux.edges G) lin' (Bco G β θ) μ' τ 2 j j‖ ≤ 0 := by
  simp [cRG_two_diag, Bco_diag]

/-- `L₂` (off-diagonal): the pair coefficients `B`. -/
theorem L2_bound (hτ : τ = Λ * m) (hτ1 : 1 ≤ τ) (hm : 0 < m) (he : 0 ≤ e6 * Λ)
    (hl : ∀ j k, lam β j k * (1 - lam β j k) ≤ e6 * Λ)
    (hreg : ∀ p ∈ FourierAux.edges G, Regime (lam β p.1 p.2) (θ p.1 + θ p.2)) (hsum : ∑ j, |θ j| ≤ X₃)
    (μ μ' : Fin m × Fin m → ℂ) (lin lin' : Fin m → ℂ) :
    ∑ j, ∑ k ∈ univ.filter (j < ·), ‖cRG (FourierAux.edges G) lin (fun _ _ => 0) μ τ 2 j k -
      cRG (FourierAux.edges G) lin' (Bco G β θ) μ' τ 2 j k‖ ≤ 16 * e6 * X₃ := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hτ0 : 0 < τ := by linarith
  have hΛ : 0 < Λ := by rw [hτ] at hτ0; exact pos_of_mul_pos_left hτ0 hmr.le
  have hpt : ∀ j, ∀ k ∈ univ.filter (j < ·), ‖cRG (FourierAux.edges G) lin (fun _ _ => 0) μ τ 2 j k -
      cRG (FourierAux.edges G) lin' (Bco G β θ) μ' τ 2 j k‖ ≤ 8 * (e6 * Λ) * (|θ j| + |θ k|) / τ :=
    fun j k hk => by
      rw [cRG_two_lt (mem_filter.1 hk).2, cRG_two_lt (mem_filter.1 hk).2, ← sub_div, norm_div_ofReal _ hτ0.le]
      refine div_le_div_of_nonneg_right ?_ hτ0.le
      have h1 := norm_Bco_le hl hreg j k
      have h2 := norm_Bco_le hl hreg k j
      have : ‖(0 : ℂ) + 0 - (Bco G β θ j k + Bco G β θ k j)‖ ≤ ‖Bco G β θ j k‖ + ‖Bco G β θ k j‖ := by
        rw [zero_add, zero_sub, norm_neg]; exact norm_add_le _ _
      linarith
  calc _ ≤ ∑ j, ∑ k ∈ univ.filter (j < ·), 8 * (e6 * Λ) * (|θ j| + |θ k|) / τ :=
        sum_le_sum fun j _ => sum_le_sum fun k hk => hpt j k hk
    _ ≤ ∑ j, ∑ k, 8 * (e6 * Λ) * (|θ j| + |θ k|) / τ :=
        sum_filter_le_sum _ fun j k => by positivity
    _ = 8 * (e6 * Λ) / τ * (2 * m * ∑ j, |θ j|) := by
        rw [← sum_sum_abs_add, mul_sum]
        exact sum_congr rfl fun j _ => by rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ ≤ 8 * (e6 * Λ) / τ * (2 * m * X₃) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)
    _ = 16 * e6 * X₃ := by rw [hτ]; field_simp; ring

/-- `L₃`: the coefficients of order `ℓ ≥ 3` change by `c_ℓ(λ̃) − c_ℓ(λ)`. -/
theorem L3_bound {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hτ : τ = Λ * m) (hτ1 : 1 ≤ τ) (hm : 0 < m) (he : 0 ≤ e6 * Λ)
    (hl : ∀ j k, lam β j k * (1 - lam β j k) ≤ e6 * Λ)
    (hreg : ∀ p ∈ FourierAux.edges G, Regime (lam β p.1 p.2) (θ p.1 + θ p.2)) (hsum : ∑ j, |θ j| ≤ X₃)
    (lin lin' : Fin m → ℂ) (γ γ' : Fin m → Fin m → ℂ) :
    ∑ j, ∑ k ∈ univ.filter (j < ·), ‖cRG (FourierAux.edges G) lin γ (fun q => (lam β q.1 q.2 : ℂ)) τ ℓ j k -
      cRG (FourierAux.edges G) lin' γ' (fun q => lamT β θ q.1 q.2) τ ℓ j k‖ ≤ 128 * e6 * X₃ / Real.sqrt τ := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hτ0 : 0 < τ := by linarith
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ0
  have hΛ : 0 < Λ := by rw [hτ] at hτ0; exact pos_of_mul_pos_left hτ0 hmr.le
  have hp := sqrt_pow_ge hτ1 hℓ
  have hpt : ∀ j k, ‖cRG (FourierAux.edges G) lin γ (fun q => (lam β q.1 q.2 : ℂ)) τ ℓ j k -
      cRG (FourierAux.edges G) lin' γ' (fun q => lamT β θ q.1 q.2) τ ℓ j k‖ ≤
        64 * (e6 * Λ) * (|θ j| + |θ k|) / (τ * Real.sqrt τ) := fun j k => by
    rw [cRG_ge3 hℓ, cRG_ge3 hℓ]
    split_ifs with hE
    · rw [← sub_div, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
      have hd := norm_tcC_lamTil_sub_le (lam_mem β j k).1 (lam_mem β j k).2 (hreg (j, k) hE) ℓ
      have h1 : ‖tcC ℓ (lam β j k : ℂ) - tcC ℓ (lamT β θ j k)‖ ≤ 64 * (e6 * Λ) * (|θ j| + |θ k|) := by
        rw [norm_sub_rev]
        unfold lamT
        refine hd.trans ?_
        have := hl j k
        have h2 : |θ j + θ k| ≤ |θ j| + |θ k| := abs_add_le _ _
        have h0 : 0 ≤ lam β j k * (1 - lam β j k) :=
          mul_nonneg (lam_mem β j k).1.le (by linarith [(lam_mem β j k).2])
        calc 64 * (lam β j k * (1 - lam β j k)) * |θ j + θ k| ≤ 64 * (e6 * Λ) * |θ j + θ k| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ ≤ 64 * (e6 * Λ) * (|θ j| + |θ k|) := mul_le_mul_of_nonneg_left h2 (by linarith)
      simp only
      calc ‖tcC ℓ (lam β j k : ℂ) - tcC ℓ (lamT β θ j k)‖ / Real.sqrt τ ^ ℓ
          ≤ 64 * (e6 * Λ) * (|θ j| + |θ k|) / Real.sqrt τ ^ ℓ :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ 64 * (e6 * Λ) * (|θ j| + |θ k|) / (τ * Real.sqrt τ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hp
    · rw [sub_zero, norm_zero]; positivity
  calc _ ≤ ∑ j, ∑ k ∈ univ.filter (j < ·), 64 * (e6 * Λ) * (|θ j| + |θ k|) / (τ * Real.sqrt τ) :=
        sum_le_sum fun j _ => sum_le_sum fun k _ => hpt j k
    _ ≤ ∑ j, ∑ k, 64 * (e6 * Λ) * (|θ j| + |θ k|) / (τ * Real.sqrt τ) :=
        sum_filter_le_sum _ fun j k => by positivity
    _ = 64 * (e6 * Λ) / (τ * Real.sqrt τ) * (2 * m * ∑ j, |θ j|) := by
        rw [← sum_sum_abs_add, mul_sum]
        exact sum_congr rfl fun j _ => by rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ ≤ 64 * (e6 * Λ) / (τ * Real.sqrt τ) * (2 * m * X₃) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)
    _ = 128 * e6 * X₃ / Real.sqrt τ := by rw [hτ]; field_simp; ring

end Coef

end IBoundAux

end RegularSampling.IM
