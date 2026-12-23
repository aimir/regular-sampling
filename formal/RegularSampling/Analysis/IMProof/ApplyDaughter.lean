/-
  [IM] Lemma `applydaughter` (§3), from the daughter theorem and Lemma `Deltabound` (layer L5). With `τ = Λm`,
  `X̂` the Gaussian with density `∝ e^{−τ|φ|²/2}` truncated to `U_m(ρ)` (a product measure, `truncGauss_facts`), and
  `g(φ) = R(Tφ)`:
  * `deltabound` bounds `Δ̂_t(g)` by `‖T‖_∞^{t−1} ‖T‖₁ (2ρ)^t/(t−1)! · max_{u₁} Σ_{u₂,…} sup |∂^t R|`;
  * `rfull_derivs` ([IM] (diff1), (diff2) with `ckbound`) bounds the derivative sums by `MR t (Kρ)`;
  * `alpha_check` (arithmetic; notes/im_explicit.md, Lemma AD) verifies (alphaneed) with `α = m^{−σ/2+4ε}`,
    `s = r₁`, and `(1 + K)^m = 1 + O(m^{−p})`;
  * `daughterthm` then gives `E e^{g(X̂)} = (1 + K)^m exp(Σ_{r≤r₁} κ_r(g(X̂))/r!)`.
-/
import RegularSampling.Analysis.IMProof.InboxDefs
import RegularSampling.Analysis.IMProof.Daughter

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MeasureTheory DaughterAux

variable {m : ℕ}

/-- The truncated Gaussian on `[−ρ, ρ]` with density `∝ e^{−τx²/2}`: the law of each component of `X̂`. -/
noncomputable def truncGauss (τ ρ : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc (-ρ) ρ)).withDensity fun x =>
    ENNReal.ofReal (Real.exp (-(τ * x ^ 2) / 2) / ∫ t in Set.Icc (-ρ) ρ, Real.exp (-(τ * t ^ 2) / 2))

/-- `Σ_{ℓ≥3} (ℓ)_t w^{ℓ−t}` in closed form, for `0 ≤ w < 1` and `t ≥ 1`. -/
noncomputable def Fser (t : ℕ) (w : ℝ) : ℝ :=
  if t = 1 then 1 / (1 - w) ^ 2 - 1 - 2 * w
  else if t = 2 then 2 / (1 - w) ^ 3 - 2
  else t.factorial / (1 - w) ^ (t + 1)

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

/-- **[IM] (diff1), (diff2)** with `ckbound`: for `m ≥ m₀`, `R` is smooth on `U₀`, and on `|θ_j| ≤ X ≤ 1/8` its
partial derivatives obey `max_{u₁} Σ_{u₂,…,u_t} |∂^t R| ≤ MR t X`. -/
theorem rfull_derivs (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      ContDiffOn ℝ (⊤ : ℕ∞) (Rfull G y β) (U0 m) ∧
        ∀ X : ℝ, 0 ≤ X → X ≤ 1 / 8 → ∀ t : ℕ, ∃ dB : (Fin (t + 1) → Fin m) → ℝ,
          (∀ u θ, (∀ j, |θ j| ≤ X) → ‖pderiv (Rfull G y β) θ u‖ ≤ dB u) ∧
            ∀ u₁, ∑ u ∈ univ.filter (fun u : Fin (t + 1) → Fin m => u 0 = u₁), dB u ≤
              MR m a C (bigLambda G y) X (t + 1) := by
  sorry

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
  sorry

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
      obtain ⟨dB, h1, h2⟩ := hder (K * ρ) (mul_nonneg hK hρ.le) hKρ t
      exact ⟨dB, fun u φ hφ => h1 u _ (hTX φ hφ), h2⟩)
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
