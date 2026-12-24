/-
  Daughter theorem, layer D4d: the increments `d_r = κ_{j+1,r} − κ_{j,r}` of one level: with the `Z` bound,
  `Σ_{r ≤ B} R^r ‖d_r‖_γ ≤ 1/3` for every `B`, and `‖d_1‖_γ ≤ Γ_{{j}}(P)`.
-/
import RegularSampling.Analysis.IMProof.DBounds2

namespace RegularSampling.IM.DAlg

open MeasureTheory Finset Function DMob DExp PowerSeries

variable {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, Nonempty (Ω i)]
variable (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)] (γ : ℝ) (P : A Ω)

theorem N_coeff_hser_le {j : ℕ} (hj : j < n) (r : ℕ) :
    N γ (coeff r (hser μ ⟨j, hj⟩ (kap μ P (j + 1)))) ≤ Gam γ {⟨j, hj⟩} (coeff r (kap μ P (j + 1))) := by
  rw [← Gam_empty, hser, map_sub, coeff_cmap]
  exact Gam_sub_E μ (notMem_empty _) _

theorem Gam_single_le_Yf {j : ℕ} (hj : j < n) (r : ℕ) :
    Gam γ {⟨j, hj⟩} (coeff r (kap μ P (j + 1))) ≤ Yf μ γ P ⟨j, hj⟩ r := by
  unfold Yf
  have := single_le_sum (f := fun A => Gam γ (insert (⟨j, hj⟩ : Fin n) A) (coeff r (kap μ P (j + 1))))
    (fun A _ => Gam_nonneg _ _ _) (empty_mem_powerset (Lset j))
  simpa using this

/-- **Increment bounds** for one level. -/
theorem incr_bounds (hγ : 0 ≤ γ) {R : ℝ} (hR : 0 ≤ R)
    (hZ : ∀ B (i : Fin n), ∑ b ∈ range (B + 1), R ^ b * Zf μ γ P b i ≤ 1 / 4) {j : ℕ} (hj : j < n) :
    (∀ B, ∑ r ∈ range (B + 1), R ^ r * N γ (coeff r (kap μ P (j + 1) - kap μ P j)) ≤ 1 / 3) ∧
      N γ (coeff 1 (kap μ P (j + 1) - kap μ P j)) ≤ Gam γ {⟨j, hj⟩} P := by
  set k : Fin n := ⟨j, hj⟩
  set K := kap μ P (j + 1)
  have hK : constantCoeff K = 0 := constantCoeff_kap μ P _
  have hsub := kap_sub μ P hj
  refine ⟨fun B => ?_, ?_⟩
  · have hT := Tf_isMaj (Ω := Ω) hγ (Lset j)
    have h1 : ∀ r, N γ (coeff r (kap μ P (j + 1) - kap μ P j)) ≤
        Zf μ γ P r k + Tf γ (Lset j) (coeff r (dser μ k K)) := fun r => by
      rw [hsub, map_sub]
      refine (N_sub γ _ _).trans (add_le_add ?_ (N_le_Tf γ _ _))
      exact (N_coeff_hser_le μ γ P hj r).trans ((Gam_single_le_Yf μ γ P hj r).trans (Yf_le_Zf μ γ P k r))
    have h2 : ev (Tf γ (Lset j)) R B (dser μ k K) ≤ 1 / 15 := by
      rcases Nat.eq_zero_or_pos B with hB | hB
      · subst hB
        simp [ev, coeff_zero_eq_constantCoeff_apply, dser, constantCoeff_plog, hT.zero]
      · set y := ev (Tf γ (Lset j)) R (B - 1) (hser μ k K)
        have hy0 : 0 ≤ y := ev_nonneg hT.nonneg hR _ _
        have hy : y ≤ 1 / 4 := by
          refine le_trans (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
            ((Tf_hser_le μ γ P (hγ := hγ) k c).trans (Yf_le_Zf μ γ P k c)) (pow_nonneg hR c)) (hZ (B - 1) k)
        obtain ⟨hsq, hμ1, -⟩ := exp_facts hy0 hy
        have hd := (delta_maj hT (Tfi_isDer (Ω := Ω) hγ (Lset j) k) hR (E μ k) (Tf_E μ hγ (notMem_Lset k))
          (Tfi_E μ hγ (notMem_Lset k) k) (E_one μ k) (constantCoeff_hser μ k hK)
          (E_coeff_hser μ k K) (B := B) hB hμ1).1
        refine hd.trans ?_
        have hμ0 : 0 ≤ Real.exp y - 1 - y := by have := Real.add_one_le_exp y; linarith
        rw [div_le_iff₀ (by linarith)]
        nlinarith
    calc ∑ r ∈ range (B + 1), R ^ r * N γ (coeff r (kap μ P (j + 1) - kap μ P j))
        ≤ ∑ r ∈ range (B + 1), (R ^ r * Zf μ γ P r k + R ^ r * Tf γ (Lset j) (coeff r (dser μ k K))) :=
          sum_le_sum fun r _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (h1 r) (pow_nonneg hR r)
      _ = ∑ r ∈ range (B + 1), R ^ r * Zf μ γ P r k + ev (Tf γ (Lset j)) R B (dser μ k K) := by
          rw [sum_add_distrib]; rfl
      _ ≤ 1 / 4 + 1 / 15 := add_le_add (hZ B k) h2
      _ ≤ 1 / 3 := by norm_num
  · rw [hsub, map_sub, coeff_one_dser μ k hK, sub_zero]
    refine (N_coeff_hser_le μ γ P hj 1).trans ?_
    have := Gam_kap_le μ γ P (hγ := hγ) 1 (j + 1) (W := {k}) (fun k' hk' => by
      rw [mem_singleton] at hk'; subst hk'; exact Nat.lt_succ_self j)
    refine this.trans (le_of_eq ?_)
    rw [coeff_monomial_one, if_pos rfl]
    have : ∀ j'' : Fin n, Gam γ {k} (coeff 1 (dser μ j'' (kap μ P (j''.val + 1)))) = 0 := fun j'' => by
      rw [coeff_one_dser μ j'' (constantCoeff_kap μ P _), Gam_zero]
    simp [this]

/-- `Σ_{r=1}^s ‖d_r‖_γ ≤ ‖d_1‖_γ + (1/3) R^{−2}` for `R ≥ 1`. -/
theorem incr_sum_le {R : ℝ} (hR : 1 ≤ R) (d : ℕ → ℝ) (hd0 : ∀ r, 0 ≤ d r)
    (hd : ∀ B, ∑ r ∈ range (B + 1), R ^ r * d r ≤ 1 / 3) (s : ℕ) :
    ∑ r ∈ Icc 1 s, d r ≤ d 1 + 1 / 3 * (R ^ 2)⁻¹ := by
  rcases Nat.lt_or_ge s 1 with hs | hs
  · have : Icc 1 s = ∅ := by ext; simp; omega
    rw [this, sum_empty]; exact add_nonneg (hd0 1) (by positivity)
  have hR0 : 0 < R := by linarith
  rw [← add_sum_Ioc_eq_sum_Icc hs]
  refine add_le_add le_rfl ?_
  have h1 : ∀ r ∈ Ioc 1 s, d r ≤ (R ^ 2)⁻¹ * (R ^ r * d r) := fun r hr => by
    simp only [mem_Ioc] at hr
    rw [← mul_assoc, mul_comm (R ^ 2)⁻¹, ← pow_sub₀ R hR0.ne' (by omega)]
    exact le_mul_of_one_le_left (hd0 r) (one_le_pow₀ hR)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun r _ _ =>
    mul_nonneg (pow_nonneg hR0.le r) (hd0 r)) (hd s)
  simp only [mem_Ioc] at hr; simp; omega

end RegularSampling.IM.DAlg
