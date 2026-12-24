/-
  [IM] §4.3, Corollary `Ibound`, dense case (IBOUND_PLAN.md, D1): a lower bound for `|J₀|` with the cumulants
  bounded at a second exponent `σ′` (from `better` at `σ′`), and the inbox formula at `σ`.
-/
import RegularSampling.Analysis.IMProof.IBoundFactor

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MeasureTheory

variable {m : ℕ}

/-- **`|J₀| ≥ e^{−K m^{1−σ′}} ∫ e^{−θᵀQθ/2}`** whenever `IMCore` also holds at `σ′` (`better` at `σ′`). -/
theorem J0_lower_gen (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∀ K : ℝ, ∃ ε₀ > 0, ∀ σ' : ℝ, 0 < σ' → σ' < 1 → ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β → IMCore 2 a b σ' B C G y β →
        ∀ T, GoodT (Qw G β) (bigLambda G y * m) K T →
          (∫ x, GaussAux.gw (Qw G β) x) * Real.exp (-(Kc * (m : ℝ) ^ (1 - σ') + 1)) ≤
            ‖J0 G y β T (rho G y ε)‖ := by
  intro K
  obtain ⟨ε₀, hε₀, hin⟩ := inbox 1 le_rfl a b σ B C K hσ0 hσ1 hB hC
  refine ⟨ε₀, hε₀, fun σ' hσ'0 hσ'1 => ?_⟩
  obtain ⟨m₁, Kb, hbet⟩ := better a b σ' B C hσ'0 hσ'1 hB hC (ell0 1 σ) (ell0 1 σ - 2)
  refine ⟨(ell0 1 σ : ℝ) * |Kb|, by positivity, fun ε hε hεle => ?_⟩
  obtain ⟨m₄, c, hc⟩ := hin ε hε hεle
  obtain ⟨m₅, hm₅⟩ := exists_nat_gt |c|
  refine ⟨max (max m₁ m₄) (max m₅ 1), fun m hm G y β hcore hcore' T hT => ?_⟩
  have hmpos : 0 < m := by omega
  have hmr1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
  have hmr : (0 : ℝ) < m := by linarith
  obtain ⟨θ, hθ, hJ⟩ := hc m (by omega) G y β hcore T hT
  set Q := Qw G β with hQ
  have hcum : ‖cumSum G y β (ell0 1 σ) (ell0 1 σ - 2)‖ ≤ (ell0 1 σ : ℝ) * |Kb| * (m : ℝ) ^ (1 - σ') := by
    unfold cumSum
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ Icc 1 (ell0 1 σ - 2), ‖kappa G y β (ell0 1 σ) r / (r.factorial : ℂ)‖
        ≤ ∑ _r ∈ Icc 1 (ell0 1 σ - 2), |Kb| * (m : ℝ) ^ (1 - σ') := sum_le_sum fun r hr => by
          rw [norm_div, Complex.norm_natCast]
          have hk := hbet m (by omega) G y β hcore' (ell0 1 σ) le_rfl r hr
          have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast r.factorial_pos
          have hr1 : 1 ≤ r := (mem_Icc.1 hr).1
          have hp : (m : ℝ) ^ (1 - σ' * (((r + 1) / 2 : ℕ) : ℝ)) ≤ (m : ℝ) ^ (1 - σ') := by
            apply Real.rpow_le_rpow_of_exponent_le hmr1
            have : (1 : ℝ) ≤ (((r + 1) / 2 : ℕ) : ℝ) := by
              exact_mod_cast (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
            nlinarith
          calc ‖kappa G y β (ell0 1 σ) r‖ / r.factorial ≤ ‖kappa G y β (ell0 1 σ) r‖ :=
                div_le_self (norm_nonneg _) hfac
            _ ≤ Kb * (m : ℝ) ^ (1 - σ' * (((r + 1) / 2 : ℕ) : ℝ)) := hk
            _ ≤ |Kb| * (m : ℝ) ^ (1 - σ') := by
                rcases le_or_gt 0 Kb with hK0 | hK0
                · rw [abs_of_nonneg hK0]; exact mul_le_mul_of_nonneg_left hp hK0
                · have : Kb * (m : ℝ) ^ (1 - σ' * (((r + 1) / 2 : ℕ) : ℝ)) ≤ 0 :=
                    mul_nonpos_of_nonpos_of_nonneg hK0.le (by positivity)
                  have : 0 ≤ |Kb| * (m : ℝ) ^ (1 - σ') := by positivity
                  linarith
      _ = ((ell0 1 σ - 2 : ℕ) : ℝ) * (|Kb| * (m : ℝ) ^ (1 - σ')) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 2
      _ ≤ (ell0 1 σ : ℝ) * |Kb| * (m : ℝ) ^ (1 - σ') := by
          have : ((ell0 1 σ - 2 : ℕ) : ℝ) ≤ ell0 1 σ := by exact_mod_cast Nat.sub_le _ _
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right this (by positivity)
  have hθ' : ‖θ‖ ≤ 1 := by
    refine hθ.trans ?_
    have hm5 : |c| < m := lt_of_lt_of_le hm₅ (by exact_mod_cast (by omega : m₅ ≤ m))
    rw [Nat.cast_one, Real.rpow_neg_one]
    calc c * (m : ℝ)⁻¹ ≤ |c| * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
      _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hmr]; exact hm5.le
  unfold J0
  rw [hJ, norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp, Complex.norm_exp,
    Real.norm_of_nonneg (integral_nonneg fun x => (Real.exp_pos _).le : (0 : ℝ) ≤ ∫ x, GaussAux.gw Q x)]
  have hre1 : -‖cumSum G y β (ell0 1 σ) (ell0 1 σ - 2)‖ ≤ (cumSum G y β (ell0 1 σ) (ell0 1 σ - 2)).re :=
    (abs_le.mp (Complex.abs_re_le_norm _)).1
  have hre2 : -‖θ‖ ≤ θ.re := (abs_le.mp (Complex.abs_re_le_norm _)).1
  have he : Real.exp (-((ell0 1 σ : ℝ) * |Kb| * (m : ℝ) ^ (1 - σ') + 1)) ≤
      Real.exp (cumSum G y β (ell0 1 σ) (ell0 1 σ - 2)).re * Real.exp θ.re := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  calc (∫ x, GaussAux.gw Q x) * Real.exp (-((ell0 1 σ : ℝ) * |Kb| * (m : ℝ) ^ (1 - σ') + 1))
      ≤ (∫ x, GaussAux.gw Q x) * (Real.exp (cumSum G y β (ell0 1 σ) (ell0 1 σ - 2)).re * Real.exp θ.re) :=
        mul_le_mul_of_nonneg_left he (integral_nonneg fun x => (Real.exp_pos _).le)
    _ = _ := by ring


end MainAux

end RegularSampling.IM
