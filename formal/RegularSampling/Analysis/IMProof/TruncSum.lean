/-
  [IM] Lemma `truncatedsum` (§3): `Σ_{r≤r₁} κ_r(R(TX̂))/r! = Σ_{r≤r₁} κ_r(R_{ℓ₁}(Y))/r! + O(m^{−p})`, `Y ~ N(0, Q_w⁻¹)`.
  Two comparisons of cumulants through their moments (`CumAux.cumulant_lip`):
  1. *Series truncation* on the cube: `|R(θ)| ≤ R_max` and `|R(θ) − R_{ℓ₁}(θ)| ≤ Δ` for `|θ_j| ≤ X = Kρ`
     (`rfull_poly_bounds`, from the Taylor series and `ckbound`), so the moments under `X̂` move by `≤ s M^{s−1} Δ` and
     the cumulants by `O(Δ M^{r−1})`, `M = R_max + Δ + 1`; `trunc_arith` checks `Δ M^{r₁−1} ≤ m^{−p}` ([IM]'s
     exponent count with `ℓ₁ = ⌊11(p+1)/σ²⌋`, `ε ≤ σ/16`).
  2. *Untruncation* `X̂ → X`: the moments of the polynomial `R_{ℓ₁}(TX̂)` and `R_{ℓ₁}(TX)` differ by `O(m^{−q})` for every
     `q` (`untrunc_moments`, [mother, Lemma 4.1]), and `E P(TX) = gaussExp Q_w⁻¹ P` (`gaussExp_eq_Efull`, L3 with
     `θ = Tφ`).
-/
import RegularSampling.Analysis.IMProof.InboxDefs
import RegularSampling.Analysis.IMProof.ApplyDaughter
import RegularSampling.Analysis.IMProof.Asymp
import RegularSampling.Analysis.IMProof.Taylor

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MeasureTheory CumAux

variable {m : ℕ}

/-- A complex polynomial evaluated at a real point. -/
noncomputable def evalR (θ : Fin m → ℝ) (P : MvPolynomial (Fin m) ℂ) : ℂ :=
  MvPolynomial.eval (fun j => (θ j : ℂ)) P

/-- `E h(X)` for the (untruncated) Gaussian `X` with density `∝ e^{−τ|x|²/2}`. -/
noncomputable def Efull (τ : ℝ) (h : (Fin m → ℝ) → ℂ) : ℂ :=
  (∫ x, h x * (gwt τ x : ℂ)) / ((∫ x : Fin m → ℝ, gwt τ x : ℝ) : ℂ)

/-- `R_max(X) = m a X + m² c_L (2X)³/(1 − 2X)`, `c_L = 25 e^{6C} Λ`: a bound on `|R(θ)|` for `|θ_j| ≤ X`. -/
noncomputable def Rmax (m : ℕ) (a C Λ X : ℝ) : ℝ :=
  m * a * X + (m : ℝ) ^ 2 * (25 * Real.exp (6 * C) * Λ) * (2 * X) ^ 3 / (1 - 2 * X)

/-- `Δ_ℓ(X) = m² c_L (2X)^{ℓ+1}/(1 − 2X)`: a bound on `|R(θ) − R_ℓ(θ)|` for `|θ_j| ≤ X`. -/
noncomputable def Rdelta (m : ℕ) (C Λ X : ℝ) (ℓ : ℕ) : ℝ :=
  (m : ℝ) ^ 2 * (25 * Real.exp (6 * C) * Λ) * (2 * X) ^ (ℓ + 1) / (1 - 2 * X)

/-! ### The series of `f3` -/

/-- `f3(λ, z) − Σ_{k=3}^{ℓ} c_k z^k = Σ_{k>ℓ} c_k z^k` for `|z| < 1`, `ℓ ≥ 2`. -/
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

/-- `‖f3(λ, z) − Σ_{k=3}^{ℓ} c_k z^k‖ ≤ M |z|^{ℓ+1}/(1 − |z|)` when `|c_k| ≤ M` for `k ≥ 3`. -/
theorem norm_f3_sub_le {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {z : ℂ} (hz : ‖z‖ < 1) (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    {M : ℝ} (hM : ∀ k, 3 ≤ k → ‖taylorCoeff k lam‖ ≤ M) :
    ‖f3 lam z - ∑ k ∈ Icc 3 ℓ, taylorCoeff k lam * z ^ k‖ ≤ M * ‖z‖ ^ (ℓ + 1) / (1 - ‖z‖) := by
  have hg : HasSum (fun k : ℕ => M * ‖z‖ ^ (ℓ + 1) * ‖z‖ ^ k) (M * ‖z‖ ^ (ℓ + 1) * (1 - ‖z‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg _) hz).mul_left _
  rw [div_eq_mul_inv]
  refine (f3_sub_hasSum hl0 hl1 hz ℓ hℓ).norm_le_of_bounded hg fun k => ?_
  rw [norm_mul, norm_pow, show M * ‖z‖ ^ (ℓ + 1) * ‖z‖ ^ k = M * ‖z‖ ^ (k + (ℓ + 1)) by ring]
  exact mul_le_mul_of_nonneg_right (hM _ (by omega)) (pow_nonneg (norm_nonneg _) _)

/-! ### Leaves -/

/-- **Series truncation**: for `m ≥ m₀` and `|θ_j| ≤ X ≤ 1/8`, `|R(θ)| ≤ R_max(X)` and `|R(θ) − R_ℓ(θ)| ≤ Δ_ℓ(X)` for
`ℓ ≥ 3` (`R = Σ_{ℓ'≥3} c_{ℓ'}(θ_j + θ_k)^{ℓ'}` with `|c_{ℓ'}| ≤ 25 e^{6C} Λ`; the linear parts agree). -/
theorem rfull_poly_bounds (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      ∀ X : ℝ, 0 ≤ X → X ≤ 1 / 8 → ∀ θ : Fin m → ℝ, (∀ j, |θ j| ≤ X) → ∀ ℓ, 3 ≤ ℓ →
        ‖Rfull G y β θ‖ ≤ Rmax m a C (bigLambda G y) X ∧
          ‖Rfull G y β θ - evalR θ (polyR G y β ℓ)‖ ≤ Rdelta m C (bigLambda G y) X ℓ := by
  obtain ⟨m₁, hpb⟩ := param_bounds a b σ B C hσ0 hB hC
  refine ⟨max m₁ 1, fun m hm G y β hcore X hX0 hX1 θ hθ ℓ hℓ => ?_⟩
  obtain ⟨-, -, hc⟩ := hpb m (le_of_max_le_left hm) G y β hcore
  have hmpos : 0 < m := by omega
  set cL := 25 * Real.exp (6 * C) * bigLambda G y with hcL
  have hX2 : 2 * X < 1 := by linarith
  have hz : ∀ q : Fin m × Fin m, ‖((θ q.1 : ℂ) + θ q.2)‖ ≤ 2 * X := fun q => by
    rw [show ((θ q.1 : ℂ) + θ q.2) = ((θ q.1 + θ q.2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by linarith [hθ q.1, hθ q.2])
  have hedge : ∀ q : Fin m × Fin m, ∀ ℓ', 2 ≤ ℓ' →
      ‖f3 (lam β q.1 q.2) ((θ q.1 : ℂ) + θ q.2) -
          ∑ k ∈ Icc 3 ℓ', taylorCoeff k (lam β q.1 q.2) * ((θ q.1 : ℂ) + θ q.2) ^ k‖ ≤
        cL * (2 * X) ^ (ℓ' + 1) / (1 - 2 * X) := fun q ℓ' hℓ' => by
    have hl := lam_mem β q.1 q.2
    have hzq := hz q
    refine (norm_f3_sub_le hl.1 hl.2 (by linarith) ℓ' hℓ' fun k hk => hc k (by omega) q.1 q.2).trans ?_
    have hcL0 : 0 ≤ cL := le_trans (norm_nonneg _) (hc 2 le_rfl q.1 q.2)
    have h1 : 0 < 1 - 2 * X := by linarith
    rw [mul_div_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hcL0
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hzq _) h1 (by linarith)
  have hcard : ((FourierAux.edges G).card : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : (FourierAux.edges G).card ≤ m ^ 2 := by
      calc (FourierAux.edges G).card ≤ (univ : Finset (Fin m × Fin m)).card := card_le_univ _
        _ = m ^ 2 := by simp [sq]
    exact_mod_cast this
  have hnn : ∀ ℓ', 0 ≤ cL * (2 * X) ^ (ℓ' + 1) / (1 - 2 * X) := fun ℓ' => by
    have hcL0 : 0 ≤ cL := le_trans (norm_nonneg _) (hc 2 le_rfl ⟨0, by omega⟩ ⟨0, by omega⟩)
    exact div_nonneg (mul_nonneg hcL0 (by positivity)) (by linarith)
  have hsum_edges : ∀ ℓ', 2 ≤ ℓ' →
      ‖∑ q ∈ FourierAux.edges G, (f3 (lam β q.1 q.2) ((θ q.1 : ℂ) + θ q.2) -
          ∑ k ∈ Icc 3 ℓ', taylorCoeff k (lam β q.1 q.2) * ((θ q.1 : ℂ) + θ q.2) ^ k)‖ ≤
        (m : ℝ) ^ 2 * (cL * (2 * X) ^ (ℓ' + 1) / (1 - 2 * X)) := fun ℓ' hℓ' => by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun q _ => hedge q ℓ' hℓ').trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (hnn ℓ')
  constructor
  · -- `|R| ≤ R_max`
    have hlin : ‖Complex.I * ∑ j, (delta G y β j : ℂ) * θ j‖ ≤ m * a * X := by
      rw [norm_mul, Complex.norm_I, one_mul]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j, ‖(delta G y β j : ℂ) * θ j‖ ≤ ∑ _j : Fin m, a * X := sum_le_sum fun j _ => by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul (hcore.delta_inf j) (hθ j) (abs_nonneg _) ((abs_nonneg _).trans (hcore.delta_inf j))
        _ = m * a * X := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hf3 := hsum_edges 2 le_rfl
    simp only [show Icc 3 2 = (∅ : Finset ℕ) by rfl, sum_empty, sub_zero] at hf3
    unfold Rfull Rmax
    refine (norm_add_le _ _).trans ?_
    have : (m : ℝ) ^ 2 * (cL * (2 * X) ^ (2 + 1) / (1 - 2 * X)) =
        (m : ℝ) ^ 2 * (25 * Real.exp (6 * C) * bigLambda G y) * (2 * X) ^ 3 / (1 - 2 * X) := by
      rw [hcL]; ring
    linarith
  · -- `|R − R_ℓ| ≤ Δ_ℓ`
    have heval : evalR θ (polyR G y β ℓ) = Complex.I * ∑ j, (delta G y β j : ℂ) * θ j +
        ∑ q ∈ FourierAux.edges G, ∑ k ∈ Icc 3 ℓ, taylorCoeff k (lam β q.1 q.2) * ((θ q.1 : ℂ) + θ q.2) ^ k := by
      unfold evalR polyR
      simp only [map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [mul_sum, sum_comm]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    rw [heval]
    unfold Rfull Rdelta
    rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
    refine (hsum_edges ℓ (by omega)).trans (le_of_eq ?_)
    rw [hcL]; ring

/-- **`E P(TX) = gaussExp Q⁻¹ P`** for `TᵀQT = τI` (L3, `gaussExp_mul_integral`, with the change of variables
`θ = Tφ`). -/
theorem gaussExp_eq_Efull {Q T : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosDef) {τ : ℝ} (hτ : 0 < τ)
    (hT : T.transpose * (τ⁻¹ • Q) * T = 1) (P : MvPolynomial (Fin m) ℂ) :
    gaussExp Q⁻¹ P = Efull τ fun φ => evalR (T *ᵥ φ) P := by
  have hdet : T.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hT
    rw [det_mul, det_mul, det_one, h0, mul_zero] at h
    exact zero_ne_one h
  have hTQT : T.transpose * Q * T = τ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have h := congrArg (fun A => τ • A) hT
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hτ.ne', one_smul] at h
    exact h
  have hgw : ∀ φ : Fin m → ℝ, GaussAux.gw Q (T *ᵥ φ) = gwt τ φ := fun φ => by
    have hq : GaussAux.qf Q (T *ᵥ φ) = τ * ∑ j, φ j ^ 2 := by
      unfold GaussAux.qf
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec,
        hTQT, smul_mulVec, one_mulVec, smul_dotProduct, smul_eq_mul]
      simp [dotProduct, sq]
    unfold GaussAux.gw gwt
    rw [hq]
  have hcont : Continuous fun x : Fin m → ℝ => MvPolynomial.eval (fun j => (x j : ℂ)) P * (GaussAux.gw Q x : ℂ) := by
    have := MvPolynomial.continuous_eval P
    unfold GaussAux.gw GaussAux.qf
    fun_prop
  have h1 : ∫ φ, evalR (T *ᵥ φ) P * (gwt τ φ : ℂ) =
      (|T.det|⁻¹ : ℝ) • ∫ x, MvPolynomial.eval (fun j => (x j : ℂ)) P * (GaussAux.gw Q x : ℂ) := by
    have h := setIntegral_comp_mulVec hdet MeasurableSet.univ hcont.aestronglyMeasurable
    simp only [Set.preimage_univ, Measure.restrict_univ] at h
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
    simp only [evalR, hgw]
  have h2 : ∫ φ : Fin m → ℝ, gwt τ φ = |T.det|⁻¹ * ∫ x, GaussAux.gw Q x := by
    have hc : Continuous (GaussAux.gw Q) := by unfold GaussAux.gw GaussAux.qf; fun_prop
    have h := setIntegral_comp_mulVec hdet MeasurableSet.univ hc.aestronglyMeasurable
    simp only [Set.preimage_univ, Measure.restrict_univ, hgw, smul_eq_mul] at h
    exact h
  have hI : 0 < ∫ x, GaussAux.gw Q x := by
    rw [GaussAux.integral_gw hQ]
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hQ.det_pos _)
  have hL3 := GaussAux.gaussExp_mul_integral hQ P
  unfold Efull
  rw [h1, h2, ← hL3]
  have hd : (|T.det|⁻¹ : ℝ) ≠ 0 := inv_ne_zero (abs_ne_zero.mpr hdet)
  have hI' : ((∫ x, GaussAux.gw Q x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hI.ne'
  rw [Complex.real_smul]
  push_cast
  field_simp

/-- **Untruncation** ([mother, Lemma 4.1]): for every `q`, the moments of `R_{ℓ₁}(TX̂)` and `R_{ℓ₁}(TX)` of order
`s ≤ r₁` differ by `O(m^{−q})`, uniformly (the Gaussian tail outside `U(ρ)` is `e^{−Ω(m^{2ε})}`). -/
theorem untrunc_moments (p q : ℕ) (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    BoxEv q a b σ B C fun {m} G y β T ε e => ∀ s ≤ r1 p σ,
      ‖Ehat (bigLambda G y * m) (rho G y ε) (fun φ => evalR (T *ᵥ φ) (polyR G y β (ell1 p σ)) ^ s) -
        Efull (bigLambda G y * m) (fun φ => evalR (T *ᵥ φ) (polyR G y β (ell1 p σ)) ^ s)‖ ≤ e := by
  sorry

/-! ### Moments under `X̂` -/

theorem norm_pow_sub_pow_le' {a b : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) (s : ℕ) :
    ‖a ^ s - b ^ s‖ ≤ s * R ^ (s - 1) * ‖a - b‖ := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  have hR : 0 ≤ R := (norm_nonneg _).trans ha
  rw [← geom_sum₂_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖∑ i ∈ range s, a ^ i * b ^ (s - 1 - i)‖ ≤ ∑ i ∈ range s, ‖a ^ i * b ^ (s - 1 - i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range s, R ^ (s - 1) := by
        refine sum_le_sum fun i hi => ?_
        have hi' : i ≤ s - 1 := by have := mem_range.1 hi; omega
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖a‖ ^ i * ‖b‖ ^ (s - 1 - i) ≤ R ^ i * R ^ (s - 1 - i) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha _) (pow_le_pow_left₀ (norm_nonneg _) hb _)
                (by positivity) (by positivity)
          _ = R ^ (s - 1) := by rw [← pow_add]; congr 1; omega
    _ = s * R ^ (s - 1) := by rw [sum_const, card_range, nsmul_eq_mul]

theorem gwt_le_one {τ : ℝ} (hτ : 0 ≤ τ) (x : Fin m → ℝ) : gwt τ x ≤ 1 := by
  unfold gwt
  rw [Real.exp_le_one_iff]
  have : 0 ≤ τ * ∑ j, x j ^ 2 := mul_nonneg hτ (sum_nonneg fun j _ => sq_nonneg _)
  linarith

theorem gwt_nonneg (τ : ℝ) (x : Fin m → ℝ) : 0 ≤ gwt τ x := (Real.exp_pos _).le

theorem continuous_gwt (τ : ℝ) : Continuous (gwt (m := m) τ) := by
  unfold gwt; fun_prop

theorem isCompact_cube (ρ : ℝ) : IsCompact (cube m ρ) := isCompact_univ_pi fun _ => isCompact_Icc

theorem measurableSet_cube (ρ : ℝ) : MeasurableSet (cube m ρ) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem integrableOn_cube {τ ρ : ℝ} (hτ : 0 ≤ τ) {h : (Fin m → ℝ) → ℂ} (hh : Measurable h) {R : ℝ}
    (hR : ∀ x ∈ cube m ρ, ‖h x‖ ≤ R) : IntegrableOn (fun x => h x * (gwt τ x : ℂ)) (cube m ρ) := by
  refine IntegrableOn.of_bound (isCompact_cube ρ).measure_lt_top
    ((hh.mul (Complex.measurable_ofReal.comp (continuous_gwt τ).measurable)).aestronglyMeasurable) R ?_
  refine (ae_restrict_iff' (measurableSet_cube ρ)).2 (Filter.Eventually.of_forall fun x hx => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gwt_nonneg τ x)]
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR x hx)
  calc ‖h x‖ * gwt τ x ≤ R * 1 := mul_le_mul (hR x hx) (gwt_le_one hτ x) (gwt_nonneg τ x) hR0
    _ = R := mul_one R

theorem ehat_norm_le {τ ρ : ℝ} {h : (Fin m → ℝ) → ℂ} {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ x ∈ cube m ρ, ‖h x‖ ≤ R) : ‖Ehat τ ρ h‖ ≤ R := by
  unfold Ehat
  set Z := ∫ x in cube m ρ, gwt τ x
  have hZ0 : 0 ≤ Z := setIntegral_nonneg (measurableSet_cube ρ) fun x _ => gwt_nonneg τ x
  have hint : IntegrableOn (fun x => R * gwt τ x) (cube m ρ) :=
    ((continuous_const.mul (continuous_gwt τ)).continuousOn).integrableOn_compact (isCompact_cube ρ)
  have hle : ‖∫ x in cube m ρ, h x * (gwt τ x : ℂ)‖ ≤ ∫ x in cube m ρ, R * gwt τ x := by
    refine norm_integral_le_of_norm_le hint ((ae_restrict_iff' (measurableSet_cube ρ)).2
      (Filter.Eventually.of_forall fun x hx => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gwt_nonneg τ x)]
    exact mul_le_mul_of_nonneg_right (hR x hx) (gwt_nonneg τ x)
  rw [integral_const_mul] at hle
  rcases hZ0.lt_or_eq with hZ | hZ
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZ0, div_le_iff₀ hZ]; exact hle
  · rw [← hZ]; simp [hR0]

theorem ehat_sub {τ ρ : ℝ} (hτ : 0 ≤ τ) {h h' : (Fin m → ℝ) → ℂ} (hh : Measurable h) (hh' : Measurable h')
    {R : ℝ} (hR : ∀ x ∈ cube m ρ, ‖h x‖ ≤ R) (hR' : ∀ x ∈ cube m ρ, ‖h' x‖ ≤ R) :
    Ehat τ ρ h - Ehat τ ρ h' = Ehat τ ρ (fun x => h x - h' x) := by
  unfold Ehat
  rw [← sub_div, ← integral_sub (integrableOn_cube hτ hh hR) (integrableOn_cube hτ hh' hR')]
  congr 1; congr 1; funext x; ring

theorem r1_pos (p : ℕ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) : 1 ≤ r1 p σ := by
  unfold r1
  apply Nat.le_floor
  rw [le_div_iff₀ hσ0]; push_cast
  nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

theorem ell1_ge_three (p : ℕ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) : 3 ≤ ell1 p σ := by
  unfold ell1
  apply Nat.le_floor
  have hσ2 : σ ^ 2 < 1 := by nlinarith
  rw [le_div_iff₀ (by positivity)]; push_cast
  nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

/-- The exponent count: with `A = (p + 1)/σ`, `ε ≤ σ/22` and `2ε ≤ (A − p − 1)/2`,
`r₁ + 2ε − (σ/2 − ε)(ℓ₁ − 1) ≤ −p − (A − p − 1)/2`. -/
theorem trunc_exponent (p : ℕ) {σ ε : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hε1 : ε ≤ σ / 22)
    (hε2 : ε ≤ (((p : ℝ) + 1) / σ - ((p : ℝ) + 1)) / 4) :
    (r1 p σ : ℝ) + 2 * ε - (σ / 2 - ε) * ((ell1 p σ : ℝ) - 1) ≤
      -(p : ℝ) - (((p : ℝ) + 1) / σ - ((p : ℝ) + 1)) / 2 := by
  have hP : (0 : ℝ) < p + 1 := by positivity
  have hr : (r1 p σ : ℝ) ≤ 4 * (((p : ℝ) + 1) / σ) := by
    have := Nat.floor_le (show 0 ≤ 4 * ((p : ℝ) + 1) / σ by positivity)
    show (⌊4 * ((p : ℝ) + 1) / σ⌋₊ : ℝ) ≤ _
    exact this.trans (le_of_eq (by ring))
  have hl : 11 * ((p : ℝ) + 1) / σ ^ 2 - 1 < (ell1 p σ : ℝ) := by
    have := Nat.lt_floor_add_one (11 * ((p : ℝ) + 1) / σ ^ 2); unfold ell1; linarith
  have hfac : 5 * σ / 11 ≤ σ / 2 - ε := by linarith
  have hL0 : 0 ≤ 11 * ((p : ℝ) + 1) / σ ^ 2 - 2 := by
    have hσ2 : σ ^ 2 ≤ 1 := by nlinarith
    rw [sub_nonneg, le_div_iff₀ (by positivity)]; nlinarith
  have hprod : 5 * σ / 11 * (11 * ((p : ℝ) + 1) / σ ^ 2 - 2) ≤ (σ / 2 - ε) * ((ell1 p σ : ℝ) - 1) :=
    mul_le_mul hfac (by linarith) hL0 (by linarith)
  have heq : 5 * σ / 11 * (11 * ((p : ℝ) + 1) / σ ^ 2 - 2) = 5 * (((p : ℝ) + 1) / σ) - 10 * σ / 11 := by
    field_simp; ring
  rw [heq] at hprod
  linarith

/-- `Δ_ℓ(Kρ) ≤ (4/3) c (2K)^{ℓ+1} m² (Λρ²) ρ^{ℓ−1}` for `Kρ ≤ 1/8`, `c = 25 e^{6C}`. -/
theorem rdelta_le (m : ℕ) (C Λ K ρ : ℝ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hK : 0 ≤ K) (hρ : 0 < ρ) (hX : K * ρ ≤ 1 / 8)
    (hΛρ : 0 ≤ Λ * ρ ^ 2) :
    Rdelta m C Λ (K * ρ) ℓ ≤ 4 / 3 * (25 * Real.exp (6 * C)) * (2 * K) ^ (ℓ + 1) * ((m : ℝ) ^ 2 * (Λ * ρ ^ 2)) *
      ρ ^ (ℓ - 1) := by
  unfold Rdelta
  have h12 : 3 / 4 ≤ 1 - 2 * (K * ρ) := by linarith
  have hpow : (2 * (K * ρ)) ^ (ℓ + 1) = (2 * K) ^ (ℓ + 1) * ρ ^ 2 * ρ ^ (ℓ - 1) := by
    rw [show 2 * (K * ρ) = (2 * K) * ρ by ring, mul_pow,
      show ρ ^ (ℓ + 1) = ρ ^ 2 * ρ ^ (ℓ - 1) by rw [← pow_add]; congr 1; omega]
    ring
  rw [hpow, div_le_iff₀ (by linarith)]
  have hN : 0 ≤ 25 * Real.exp (6 * C) * (2 * K) ^ (ℓ + 1) * ((m : ℝ) ^ 2 * (Λ * ρ ^ 2)) * ρ ^ (ℓ - 1) := by positivity
  nlinarith

/-- **The exponent count in [IM] Lemma `truncatedsum`**: with `X = Kρ`, `M = R_max(X) + Δ_{ℓ₁}(X) + 1`, for small `ε`
and large `m`: `Kρ ≤ 1/8`, `M ≤ m`, and `Δ_{ℓ₁}(X) M^{r₁−1} ≤ m^{−p}`. -/
theorem trunc_arith (p : ℕ) (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (_hC : 0 < C) (K : ℝ)
    (hK : 0 ≤ K) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ),
      IMCore 2 a b σ B C G y β →
        K * rho G y ε ≤ 1 / 8 ∧
          Rmax m a C (bigLambda G y) (K * rho G y ε) + Rdelta m C (bigLambda G y) (K * rho G y ε) (ell1 p σ) + 1 ≤ m ∧
          Rdelta m C (bigLambda G y) (K * rho G y ε) (ell1 p σ) *
              (Rmax m a C (bigLambda G y) (K * rho G y ε) + Rdelta m C (bigLambda G y) (K * rho G y ε) (ell1 p σ) + 1) ^
                (r1 p σ - 1) ≤ (m : ℝ) ^ (-(p : ℝ)) := by
  set A := ((p : ℝ) + 1) / σ with hA
  have hA1 : (p : ℝ) + 1 < A := by
    rw [hA, lt_div_iff₀ hσ0]; nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  set δ := (A - ((p : ℝ) + 1)) / 2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  obtain ⟨ε₁, hε₁, hrs⟩ := rho_eventually_le (a := a) (b := b) (C := C) hσ0 hB (1 / (8 * K + 1)) (by positivity)
  refine ⟨min (min (σ / 22) (δ / 2)) ε₁, lt_min (lt_min (by positivity) (by positivity)) hε₁,
    fun ε hε hεle => ?_⟩
  simp only [le_min_iff] at hεle
  obtain ⟨⟨hε22, hεδ⟩, hερ⟩ := hεle
  have hε2 : ε ≤ (A - ((p : ℝ) + 1)) / 4 := by rw [hδ] at hεδ; linarith
  obtain ⟨m₁, hm₁⟩ := hrs ε hε hερ
  set c₁ := 25 * Real.exp (6 * C) with hc₁
  have hc₁pos : 0 < c₁ := by positivity
  set B' := B ^ (-(1 : ℝ) / 2) with hB'def
  have hB' : 0 < B' := Real.rpow_pos_of_pos hB _
  set A₁ := (|a| * K + 64 / 3 * c₁ * K ^ 3) * B' with hA₁
  have hA₁0 : 0 ≤ A₁ := by positivity
  obtain ⟨m₂, hm₂⟩ := eventually_rpow_le (a := -σ / 4) (by linarith) (by positivity : (0 : ℝ) < 1 / (2 * A₁ + 1))
  have hℓ₁ : 3 ≤ ell1 p σ := ell1_ge_three p hσ0 hσ1
  have hr₁ : 1 ≤ r1 p σ := r1_pos p hσ0 hσ1
  set Cst := 4 / 3 * c₁ * (2 * K) ^ (ell1 p σ + 1) * B' ^ (ell1 p σ - 1) with hCst
  have hCst0 : 0 ≤ Cst := by positivity
  obtain ⟨m₃, hm₃⟩ := eventually_rpow_le (a := -δ) (by linarith) (by positivity : (0 : ℝ) < 1 / (Cst + 1))
  refine ⟨max (max m₁ m₂) (max m₃ 2), fun m hm G y β hcore => ?_⟩
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  obtain ⟨hρ, hρle⟩ := hm₁ m (by omega) G y β hcore
  have hX : K * rho G y ε ≤ 1 / 8 := by
    calc K * rho G y ε ≤ K * (1 / (8 * K + 1)) := mul_le_mul_of_nonneg_left hρle hK
      _ ≤ 1 / 8 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hΛ := bigLambda_pos_of_core hcore hB hmpos
  have hΛρ : bigLambda G y * rho G y ε ^ 2 = (m : ℝ) ^ (-1 + 2 * ε) := by
    rw [rho_sq hΛ hmpos ε]; field_simp
  have hm2E : (m : ℝ) ^ 2 * (bigLambda G y * rho G y ε ^ 2) = (m : ℝ) ^ (1 + 2 * ε) := by
    rw [hΛρ, ← Real.rpow_natCast, ← Real.rpow_add hmr]; congr 1; push_cast; ring
  have hρB : rho G y ε ≤ B' * (m : ℝ) ^ (-σ / 2 + ε) := rho_le_of_core hcore hB hmpos ε
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (hcore.delta_inf ⟨0, hmpos⟩)
  set ρ := rho G y ε with hρdef
  set Λ := bigLambda G y with hΛdef
  set ℓ₁ := ell1 p σ with hℓ₁def
  set r₁ := r1 p σ with hr₁def
  have h12 : 0 < 1 - 2 * (K * ρ) := by linarith
  have hRd := rdelta_le m C Λ K ρ ℓ₁ (by omega) hK hρ hX (by positivity)
  have hRd2 := rdelta_le m C Λ K ρ 2 (by omega) hK hρ hX (by positivity)
  rw [hm2E] at hRd hRd2
  simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hRd2
  have hRmax : Rmax m a C Λ (K * ρ) = m * a * (K * ρ) + Rdelta m C Λ (K * ρ) 2 := by
    unfold Rmax Rdelta; ring
  have hmono : Rdelta m C Λ (K * ρ) ℓ₁ ≤ Rdelta m C Λ (K * ρ) 2 := by
    unfold Rdelta
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)) (by positivity)) h12.le
  have hRd0 : 0 ≤ Rdelta m C Λ (K * ρ) ℓ₁ := by unfold Rdelta; positivity
  have hRd20 : 0 ≤ Rdelta m C Λ (K * ρ) 2 := by unfold Rdelta; positivity
  -- part 2
  have hmρ : (m : ℝ) * ρ ≤ B' * (m : ℝ) ^ (1 - σ / 4) := by
    calc (m : ℝ) * ρ ≤ m * (B' * (m : ℝ) ^ (-σ / 2 + ε)) := mul_le_mul_of_nonneg_left hρB hmr.le
      _ = B' * (m : ℝ) ^ (1 + (-σ / 2 + ε)) := by rw [Real.rpow_add hmr 1 (-σ / 2 + ε), Real.rpow_one]; ring
      _ ≤ B' * (m : ℝ) ^ (1 - σ / 4) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)) hB'.le
  have hm2ρ : (m : ℝ) ^ (1 + 2 * ε) * ρ ≤ B' * (m : ℝ) ^ (1 - σ / 4) := by
    calc (m : ℝ) ^ (1 + 2 * ε) * ρ ≤ (m : ℝ) ^ (1 + 2 * ε) * (B' * (m : ℝ) ^ (-σ / 2 + ε)) :=
          mul_le_mul_of_nonneg_left hρB (by positivity)
      _ = B' * (m : ℝ) ^ (1 + 2 * ε + (-σ / 2 + ε)) := by rw [Real.rpow_add hmr (1 + 2 * ε) (-σ / 2 + ε)]; ring
      _ ≤ B' * (m : ℝ) ^ (1 - σ / 4) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)) hB'.le
  have hMb : Rmax m a C Λ (K * ρ) + Rdelta m C Λ (K * ρ) ℓ₁ + 1 ≤ 1 + A₁ * (m : ℝ) ^ (1 - σ / 4) := by
    rw [hRmax]
    have e1 : (m : ℝ) * a * (K * ρ) ≤ |a| * K * (B' * (m : ℝ) ^ (1 - σ / 4)) := by
      calc (m : ℝ) * a * (K * ρ) = a * K * ((m : ℝ) * ρ) := by ring
        _ ≤ |a| * K * ((m : ℝ) * ρ) := by
            gcongr
            exact le_abs_self a
        _ ≤ |a| * K * (B' * (m : ℝ) ^ (1 - σ / 4)) := by gcongr
    have e2 : Rdelta m C Λ (K * ρ) 2 ≤ 4 / 3 * c₁ * (2 * K) ^ 3 * (B' * (m : ℝ) ^ (1 - σ / 4)) := by
      refine hRd2.trans ?_
      calc 4 / 3 * c₁ * (2 * K) ^ (2 + 1) * (m : ℝ) ^ (1 + 2 * ε) * ρ
          = 4 / 3 * c₁ * (2 * K) ^ 3 * ((m : ℝ) ^ (1 + 2 * ε) * ρ) := by ring
        _ ≤ _ := by gcongr
    have e3 : |a| * K * (B' * (m : ℝ) ^ (1 - σ / 4)) + 2 * (4 / 3 * c₁ * (2 * K) ^ 3 * (B' * (m : ℝ) ^ (1 - σ / 4))) =
        A₁ * (m : ℝ) ^ (1 - σ / 4) := by rw [hA₁]; ring
    linarith
  have hA₁m : A₁ * (m : ℝ) ^ (1 - σ / 4) ≤ m / 2 := by
    have h := hm₂ m (by omega)
    have e : (m : ℝ) ^ (1 - σ / 4) = m * (m : ℝ) ^ (-σ / 4) := by
      rw [← Real.rpow_one_add' hmr.le (by linarith), show (1 : ℝ) + -σ / 4 = 1 - σ / 4 by ring]
    rw [e]
    have h2 : A₁ * (m : ℝ) ^ (-σ / 4) ≤ 1 / 2 := by
      calc A₁ * (m : ℝ) ^ (-σ / 4) ≤ A₁ * (1 / (2 * A₁ + 1)) := mul_le_mul_of_nonneg_left h hA₁0
        _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    nlinarith
  have hpart2 : Rmax m a C Λ (K * ρ) + Rdelta m C Λ (K * ρ) ℓ₁ + 1 ≤ m := by linarith
  refine ⟨hX, hpart2, ?_⟩
  -- part 3
  set M := Rmax m a C Λ (K * ρ) + Rdelta m C Λ (K * ρ) ℓ₁ + 1 with hMdef
  have hM0 : 0 ≤ M := by
    rw [hMdef, hRmax]
    have : 0 ≤ (m : ℝ) * a * (K * ρ) := by positivity
    linarith
  have hMpow : M ^ (r₁ - 1) ≤ (m : ℝ) ^ ((r₁ : ℝ) - 1) := by
    rw [show ((r₁ : ℝ) - 1) = ((r₁ - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hr₁, Nat.cast_one], Real.rpow_natCast]
    exact pow_le_pow_left₀ hM0 hpart2 _
  have hρpow : ρ ^ (ℓ₁ - 1) ≤ B' ^ (ℓ₁ - 1) * (m : ℝ) ^ ((-σ / 2 + ε) * ((ℓ₁ : ℝ) - 1)) := by
    calc ρ ^ (ℓ₁ - 1) ≤ (B' * (m : ℝ) ^ (-σ / 2 + ε)) ^ (ℓ₁ - 1) := pow_le_pow_left₀ hρ.le hρB _
      _ = B' ^ (ℓ₁ - 1) * (m : ℝ) ^ ((-σ / 2 + ε) * ((ℓ₁ : ℝ) - 1)) := by
          rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (-σ / 2 + ε)), ← Real.rpow_mul hmr.le,
            Nat.cast_sub (by omega : 1 ≤ ℓ₁), Nat.cast_one]
  have hexp := trunc_exponent p hσ0 hσ1 hε22 (by rw [← hA]; exact hε2)
  rw [← hA, ← hδ] at hexp
  have hE : (m : ℝ) ^ (1 + 2 * ε) * (m : ℝ) ^ ((-σ / 2 + ε) * ((ℓ₁ : ℝ) - 1)) * (m : ℝ) ^ ((r₁ : ℝ) - 1) ≤
      (m : ℝ) ^ (-δ) * (m : ℝ) ^ (-(p : ℝ)) := by
    rw [← Real.rpow_add hmr, ← Real.rpow_add hmr, ← Real.rpow_add hmr]
    have hneg : (-σ / 2 + ε) * ((ℓ₁ : ℝ) - 1) = -((σ / 2 - ε) * ((ℓ₁ : ℝ) - 1)) := by ring
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by rw [hneg]; linarith)
  have hCm : Cst * (m : ℝ) ^ (-δ) ≤ 1 := by
    have h := hm₃ m (by omega)
    calc Cst * (m : ℝ) ^ (-δ) ≤ Cst * (1 / (Cst + 1)) := mul_le_mul_of_nonneg_left h hCst0
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  calc Rdelta m C Λ (K * ρ) ℓ₁ * M ^ (r₁ - 1)
      ≤ (4 / 3 * c₁ * (2 * K) ^ (ℓ₁ + 1) * (m : ℝ) ^ (1 + 2 * ε) * ρ ^ (ℓ₁ - 1)) * (m : ℝ) ^ ((r₁ : ℝ) - 1) :=
        mul_le_mul hRd hMpow (pow_nonneg hM0 _) (by positivity)
    _ ≤ (4 / 3 * c₁ * (2 * K) ^ (ℓ₁ + 1) * (m : ℝ) ^ (1 + 2 * ε) *
          (B' ^ (ℓ₁ - 1) * (m : ℝ) ^ ((-σ / 2 + ε) * ((ℓ₁ : ℝ) - 1)))) * (m : ℝ) ^ ((r₁ : ℝ) - 1) := by
        gcongr
    _ = Cst * ((m : ℝ) ^ (1 + 2 * ε) * (m : ℝ) ^ ((-σ / 2 + ε) * ((ℓ₁ : ℝ) - 1)) * (m : ℝ) ^ ((r₁ : ℝ) - 1)) := by
        rw [hCst]; ring
    _ ≤ Cst * ((m : ℝ) ^ (-δ) * (m : ℝ) ^ (-(p : ℝ))) := mul_le_mul_of_nonneg_left hE hCst0
    _ = (Cst * (m : ℝ) ^ (-δ)) * (m : ℝ) ^ (-(p : ℝ)) := by ring
    _ ≤ 1 * (m : ℝ) ^ (-(p : ℝ)) := mul_le_mul_of_nonneg_right hCm (by positivity)
    _ = (m : ℝ) ^ (-(p : ℝ)) := one_mul _

/-- **[IM] Lemma `truncatedsum`** (proof of the leaf of the same name in `Inbox.lean`). -/
theorem truncatedsum_proof (p : ℕ) (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    BoxEv p a b σ B C fun {m} G y β T ε e =>
      ∃ η : ℂ, ‖η‖ ≤ e ∧
        ∑ r ∈ Icc 1 (r1 p σ), cumHat (bigLambda G y * m) (rho G y ε) (fun φ => Rfull G y β (T *ᵥ φ)) r /
            r.factorial =
          ∑ r ∈ Icc 1 (r1 p σ), kappa G y β (ell1 p σ) r / r.factorial + η := by
  intro K
  set s₁ := r1 p σ with hs₁
  set ℓ₁ := ell1 p σ with hℓ₁
  have hs₁1 : 1 ≤ s₁ := r1_pos p hσ0 hσ1
  have hℓ₁3 : 3 ≤ ℓ₁ := ell1_ge_three p hσ0 hσ1
  obtain ⟨m₁, hRb⟩ := rfull_poly_bounds a b σ B C hσ0 hσ1 hB hC
  by_cases hK : 0 ≤ K
  swap
  · refine ⟨1, one_pos, fun ε _ _ => ⟨1, 0, fun m hm G y β _ T hT => ?_⟩⟩
    exact absurd ((sum_nonneg fun k _ => abs_nonneg _).trans (hT.row ⟨0, by omega⟩)) hK
  obtain ⟨ε₁, hε₁, har⟩ := trunc_arith p a b σ B C hσ0 hσ1 hB hC K hK
  obtain ⟨ε₂, hε₂, hun⟩ := untrunc_moments p (p + s₁) a b σ B C hσ0 hσ1 hB hC K
  have hL : ∀ r : ℕ, ∃ c : ℝ, ∀ (μ μ' : ℕ → ℂ) (M δ : ℝ), 1 ≤ M → 0 ≤ δ → (∀ s ∈ Icc 1 r, ‖μ s‖ ≤ M ^ s) →
      (∀ s ∈ Icc 1 r, ‖μ' s‖ ≤ M ^ s) → (∀ s ∈ Icc 1 r, ‖μ s - μ' s‖ ≤ δ * M ^ s) →
        ‖cumulant μ r - cumulant μ' r‖ ≤ c * δ * M ^ r := fun r => cumulant_lip r
  choose cL hcL using hL
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hεle => ?_⟩
  obtain ⟨m₂, har'⟩ := har ε hε (le_trans hεle (min_le_left _ _))
  obtain ⟨m₃, c₃, hun'⟩ := hun ε hε (le_trans hεle (min_le_right _ _))
  have hq : (0 : ℝ) < ((p + s₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p + s₁)
  obtain ⟨m₄, hm₄⟩ := exists_rpow_ge hq (max c₃ 0)
  refine ⟨max (max (max m₁ m₂) (max m₃ m₄)) 7,
    ∑ r ∈ Icc 1 s₁, |cL r| * (s₁ + max c₃ 0 * 2 ^ s₁), fun m hm G y β hcore T hT => ?_⟩
  have hm7 : 7 ≤ m := by omega
  have hx : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hx1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  obtain ⟨hKρ, hMm, hΔM⟩ := har' m (by omega) G y β hcore
  have hun'' := hun' m (by omega) G y β hcore T hT
  set Λ := bigLambda G y with hΛdef
  set τ := Λ * m with hτdef
  set ρ := rho G y ε with hρdef
  have hΛ : 0 < Λ := lt_of_lt_of_le (by positivity) hcore.lam
  have hτ : 0 < τ := mul_pos hΛ hx
  have hρ : 0 < ρ := mul_pos (Real.rpow_pos_of_pos hΛ _) (Real.rpow_pos_of_pos hx _)
  set X := K * ρ with hX
  have hX0 : 0 ≤ X := mul_nonneg hK hρ.le
  set R₀ := Rmax m a C Λ X with hR₀
  set Δ := Rdelta m C Λ X ℓ₁ with hΔ
  set M := R₀ + Δ + 1 with hM
  set P := polyR G y β ℓ₁ with hP
  set Z : (Fin m → ℝ) → ℂ := fun φ => Rfull G y β (T *ᵥ φ) with hZ
  set Z' : (Fin m → ℝ) → ℂ := fun φ => evalR (T *ᵥ φ) P with hZ'
  -- pointwise bounds on the cube
  have hpt : ∀ φ ∈ cube m ρ, ‖Z φ‖ ≤ R₀ ∧ ‖Z φ - Z' φ‖ ≤ Δ := fun φ hφ =>
    hRb m (by omega) G y β hcore X hX0 hKρ (T *ᵥ φ) (fun j => mulVec_abs_le hρ.le hT.row hφ j) ℓ₁
      hℓ₁3
  have h0cube : (0 : Fin m → ℝ) ∈ cube m ρ := fun j _ => ⟨by simp; linarith, by simp; linarith⟩
  have hΔ0 : 0 ≤ Δ := (norm_nonneg _).trans (hpt 0 h0cube).2
  have hR₀0 : 0 ≤ R₀ := (norm_nonneg _).trans (hpt 0 h0cube).1
  have hM1 : 1 ≤ M := by rw [hM]; linarith
  have hM0 : 0 < M := by linarith
  have hZb : ∀ φ ∈ cube m ρ, ‖Z φ‖ ≤ M := fun φ hφ => by linarith [(hpt φ hφ).1]
  have hZ'b : ∀ φ ∈ cube m ρ, ‖Z' φ‖ ≤ M := fun φ hφ => by
    have h1 : ‖Z' φ‖ ≤ ‖Z φ‖ + ‖Z φ - Z' φ‖ := by
      calc ‖Z' φ‖ = ‖Z φ - (Z φ - Z' φ)‖ := by ring_nf
        _ ≤ ‖Z φ‖ + ‖Z φ - Z' φ‖ := norm_sub_le _ _
    linarith [(hpt φ hφ).1, (hpt φ hφ).2]
  -- measurability
  have hZm : Measurable Z := by simp only [hZ]; unfold Rfull f3 ElemAux.fl; fun_prop
  have hZ'm : Measurable Z' := by
    simp only [hZ', evalR]
    exact ((MvPolynomial.continuous_eval P).comp (by fun_prop)).measurable
  -- the three moment sequences
  set μ : ℕ → ℂ := fun s => Ehat τ ρ fun φ => Z φ ^ s with hμ
  set μ' : ℕ → ℂ := fun s => Ehat τ ρ fun φ => Z' φ ^ s with hμ'
  set ν : ℕ → ℂ := fun s => gaussExp (Qw G β)⁻¹ (P ^ s) with hν
  have hpow_b : ∀ h : (Fin m → ℝ) → ℂ, (∀ φ ∈ cube m ρ, ‖h φ‖ ≤ M) → ∀ s, ∀ φ ∈ cube m ρ, ‖h φ ^ s‖ ≤ M ^ s :=
    fun h hh s φ hφ => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hh φ hφ) s
  have hμb : ∀ s, ‖μ s‖ ≤ M ^ s := fun s => ehat_norm_le (by positivity) (hpow_b Z hZb s)
  have hμ'b : ∀ s, ‖μ' s‖ ≤ M ^ s := fun s => ehat_norm_le (by positivity) (hpow_b Z' hZ'b s)
  -- step 1: `R` vs `R_{ℓ₁}` under `X̂`
  have hd1 : ∀ s ∈ Icc 1 s₁, ‖μ s - μ' s‖ ≤ (s₁ * Δ / M) * M ^ s := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := mem_Icc.1 hs
    have e : μ s - μ' s = Ehat τ ρ (fun φ => Z φ ^ s - Z' φ ^ s) :=
      ehat_sub hτ.le (hZm.pow_const s) (hZ'm.pow_const s) (hpow_b Z hZb s) (hpow_b Z' hZ'b s)
    rw [e]
    refine ehat_norm_le (by positivity) fun φ hφ => ?_
    have hs2' : (s : ℝ) ≤ s₁ := by exact_mod_cast hs2
    calc ‖Z φ ^ s - Z' φ ^ s‖ ≤ s * M ^ (s - 1) * ‖Z φ - Z' φ‖ :=
          norm_pow_sub_pow_le' (hZb φ hφ) (hZ'b φ hφ) s
      _ ≤ s₁ * M ^ (s - 1) * Δ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hs2' (by positivity)) (hpt φ hφ).2 (norm_nonneg _)
            (by positivity)
      _ = s₁ * Δ / M * M ^ s := by
          rw [show M ^ s = M ^ (s - 1) * M by rw [← pow_succ]; congr 1; omega]
          field_simp
  -- step 2: `X̂` vs `X` for the polynomial `R_{ℓ₁}`
  have hS : (Qw G β).PosDef := Qw_posDef G β hm7 hcore.host
  have hνE : ∀ s, ν s = Efull τ (fun φ => Z' φ ^ s) := by
    intro s
    simp only [hν, hZ']
    rw [gaussExp_eq_Efull hS hτ hT.diag]
    congr 1; funext φ; simp [evalR, map_pow]
  set δ' := max c₃ 0 * (m : ℝ) ^ (-((p + s₁ : ℕ) : ℝ)) with hδ'
  have hδ'0 : 0 ≤ δ' := mul_nonneg (le_max_right _ _) (Real.rpow_pos_of_pos hx _).le
  have hδ'1 : δ' ≤ 1 := by
    have h := hm₄ m (by omega)
    rw [hδ', Real.rpow_neg hx.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hx _)]
    exact h
  have h2M : ∀ s, 1 ≤ s → M ^ s + 1 ≤ (2 * M) ^ s := by
    intro s hs
    have h1 : 1 ≤ M ^ s := one_le_pow₀ hM1
    have h2 : (2 : ℝ) ≤ 2 ^ s := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
    rw [mul_pow]; nlinarith
  have hd2 : ∀ s ∈ Icc 1 s₁, ‖μ' s - ν s‖ ≤ δ' * (2 * M) ^ s := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := mem_Icc.1 hs
    rw [hνE s]
    have h := hun'' s hs2
    have h1 : c₃ * (m : ℝ) ^ (-((p + s₁ : ℕ) : ℝ)) ≤ δ' :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hx _).le
    have h2 : δ' ≤ δ' * (2 * M) ^ s := le_mul_of_one_le_right hδ'0 (by linarith [h2M s hs1, pow_nonneg hM0.le s])
    exact h.trans (h1.trans h2)
  have hνb : ∀ s ∈ Icc 1 s₁, ‖ν s‖ ≤ (2 * M) ^ s := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := mem_Icc.1 hs
    rw [hνE s]
    have h := hun'' s hs2
    have h1 : c₃ * (m : ℝ) ^ (-((p + s₁ : ℕ) : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hx _).le).trans hδ'1
    have : ‖Efull τ fun φ => Z' φ ^ s‖ ≤ ‖μ' s‖ + 1 := by
      calc ‖Efull τ fun φ => Z' φ ^ s‖ = ‖μ' s - (μ' s - Efull τ fun φ => Z' φ ^ s)‖ := by ring_nf
        _ ≤ ‖μ' s‖ + ‖μ' s - Efull τ fun φ => Z' φ ^ s‖ := norm_sub_le _ _
        _ ≤ ‖μ' s‖ + 1 := by linarith
    linarith [hμ'b s, h2M s hs1]
  -- each cumulant
  have hMp : ∀ r ≤ s₁, (2 * M) ^ r ≤ 2 ^ s₁ * (m : ℝ) ^ s₁ := by
    intro r hr
    calc (2 * M) ^ r ≤ (2 * M) ^ s₁ := pow_le_pow_right₀ (by linarith) hr
      _ = 2 ^ s₁ * M ^ s₁ := mul_pow _ _ _
      _ ≤ 2 ^ s₁ * (m : ℝ) ^ s₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0.le hMm _) (by positivity)
  have hmq : (m : ℝ) ^ (-((p + s₁ : ℕ) : ℝ)) * (m : ℝ) ^ s₁ = (m : ℝ) ^ (-(p : ℝ)) := by
    rw [← Real.rpow_natCast (m : ℝ) s₁, ← Real.rpow_add hx]; congr 1; push_cast; ring
  have hr : ∀ r ∈ Icc 1 s₁, ‖(cumulant μ r - cumulant ν r) / r.factorial‖ ≤
      |cL r| * (s₁ + max c₃ 0 * 2 ^ s₁) * (m : ℝ) ^ (-(p : ℝ)) := by
    intro r hr'
    obtain ⟨hr1, hr2⟩ := mem_Icc.1 hr'
    have hsub : ∀ s ∈ Icc 1 r, s ∈ Icc 1 s₁ := fun s hs => mem_Icc.2 ⟨(mem_Icc.1 hs).1, (mem_Icc.1 hs).2.trans hr2⟩
    have e1 := hcL r μ μ' M (s₁ * Δ / M) hM1 (by positivity) (fun s _ => hμb s) (fun s _ => hμ'b s)
      (fun s hs => hd1 s (hsub s hs))
    have e2 := hcL r μ' ν (2 * M) δ' (by linarith) hδ'0 (fun s hs => (hμ'b s).trans (by
        linarith [h2M s (mem_Icc.1 hs).1])) (fun s hs => hνb s (hsub s hs)) (fun s hs => hd2 s (hsub s hs))
    have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero r)
    rw [norm_div, Complex.norm_natCast]
    refine (div_le_self (norm_nonneg _) hfac).trans ?_
    have hxp : 0 < (m : ℝ) ^ (-(p : ℝ)) := Real.rpow_pos_of_pos hx _
    -- the first comparison: `c_r (s₁Δ/M) M^r ≤ |c_r| s₁ Δ M^{s₁−1} ≤ |c_r| s₁ m^{−p}`
    have b1 : cL r * (s₁ * Δ / M) * M ^ r ≤ |cL r| * s₁ * (m : ℝ) ^ (-(p : ℝ)) := by
      have e : s₁ * Δ / M * M ^ r = s₁ * (Δ * M ^ (r - 1)) := by
        rw [show M ^ r = M ^ (r - 1) * M by rw [← pow_succ]; congr 1; omega]; field_simp
      have hle : Δ * M ^ (r - 1) ≤ Δ * M ^ (s₁ - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (by omega)) hΔ0
      rw [mul_assoc, e]
      calc cL r * (s₁ * (Δ * M ^ (r - 1))) ≤ |cL r| * (s₁ * (Δ * M ^ (r - 1))) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |cL r| * (s₁ * (m : ℝ) ^ (-(p : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle.trans hΔM) (by positivity)) (abs_nonneg _)
        _ = |cL r| * s₁ * (m : ℝ) ^ (-(p : ℝ)) := by ring
    -- the second: `c_r δ' (2M)^r ≤ |c_r| max(c₃, 0) 2^{s₁} m^{−p}`
    have b2 : cL r * δ' * (2 * M) ^ r ≤ |cL r| * (max c₃ 0 * 2 ^ s₁) * (m : ℝ) ^ (-(p : ℝ)) := by
      calc cL r * δ' * (2 * M) ^ r ≤ |cL r| * δ' * (2 * M) ^ r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hδ'0) (by positivity)
        _ ≤ |cL r| * δ' * (2 ^ s₁ * (m : ℝ) ^ s₁) :=
            mul_le_mul_of_nonneg_left (hMp r hr2) (mul_nonneg (abs_nonneg _) hδ'0)
        _ = |cL r| * (max c₃ 0 * 2 ^ s₁) * ((m : ℝ) ^ (-((p + s₁ : ℕ) : ℝ)) * (m : ℝ) ^ s₁) := by
            rw [hδ']; ring
        _ = |cL r| * (max c₃ 0 * 2 ^ s₁) * (m : ℝ) ^ (-(p : ℝ)) := by rw [hmq]
    calc ‖cumulant μ r - cumulant ν r‖ ≤ ‖cumulant μ r - cumulant μ' r‖ + ‖cumulant μ' r - cumulant ν r‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ cL r * (s₁ * Δ / M) * M ^ r + cL r * δ' * (2 * M) ^ r := add_le_add e1 e2
      _ ≤ |cL r| * s₁ * (m : ℝ) ^ (-(p : ℝ)) + |cL r| * (max c₃ 0 * 2 ^ s₁) * (m : ℝ) ^ (-(p : ℝ)) :=
          add_le_add b1 b2
      _ = |cL r| * (s₁ + max c₃ 0 * 2 ^ s₁) * (m : ℝ) ^ (-(p : ℝ)) := by ring
  refine ⟨∑ r ∈ Icc 1 s₁, (cumulant μ r - cumulant ν r) / r.factorial, ?_, ?_⟩
  · calc ‖∑ r ∈ Icc 1 s₁, (cumulant μ r - cumulant ν r) / r.factorial‖
        ≤ ∑ r ∈ Icc 1 s₁, ‖(cumulant μ r - cumulant ν r) / r.factorial‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Icc 1 s₁, |cL r| * (s₁ + max c₃ 0 * 2 ^ s₁) * (m : ℝ) ^ (-(p : ℝ)) := sum_le_sum hr
      _ = (∑ r ∈ Icc 1 s₁, |cL r| * (s₁ + max c₃ 0 * 2 ^ s₁)) * (m : ℝ) ^ (-(p : ℝ)) := by rw [sum_mul]
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    show cumulant μ r / r.factorial = cumulant ν r / r.factorial + (cumulant μ r - cumulant ν r) / r.factorial
    ring

end MainAux

end RegularSampling.IM
