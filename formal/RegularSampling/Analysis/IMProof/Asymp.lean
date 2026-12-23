/-
  Elementary asymptotics shared by the [IM] arithmetic leaves: bounds on `ρ = Λ^{−1/2} m^{−1/2+ε}` under `IMCore`
  (`Λ ≥ B m^{σ−1}`), `m^a → 0` for `a < 0`, `m^k e^{−c m^ε} → 0`, and `log m ≤ m^δ/δ`.
-/
import RegularSampling.Analysis.IMProof.Core
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace RegularSampling.IM

namespace MainAux

open Finset Filter MeasureTheory Matrix

variable {m : ℕ}

theorem bigLambda_pos_of_core {e : ℕ} {a b σ B C : ℝ} {G : Host m} {y : Fin m → ℕ} {β : Fin m → ℝ}
    (h : IMCore e a b σ B C G y β) (hB : 0 < B) (hm : 0 < m) : 0 < bigLambda G y :=
  lt_of_lt_of_le (mul_pos hB (Real.rpow_pos_of_pos (by exact_mod_cast hm) _)) h.lam

theorem rho_pos_of_core {e : ℕ} {a b σ B C : ℝ} {G : Host m} {y : Fin m → ℕ} {β : Fin m → ℝ}
    (h : IMCore e a b σ B C G y β) (hB : 0 < B) (hm : 0 < m) (ε : ℝ) : 0 < rho G y ε :=
  mul_pos (Real.rpow_pos_of_pos (bigLambda_pos_of_core h hB hm) _) (Real.rpow_pos_of_pos (by exact_mod_cast hm) _)

/-- `ρ ≤ B^{−1/2} m^{−σ/2+ε}`, from `Λ ≥ B m^{σ−1}`. -/
theorem rho_le_of_core {e : ℕ} {a b σ B C : ℝ} {G : Host m} {y : Fin m → ℕ} {β : Fin m → ℝ}
    (h : IMCore e a b σ B C G y β) (hB : 0 < B) (hm : 0 < m) (ε : ℝ) :
    rho G y ε ≤ B ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (-σ / 2 + ε) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < B * (m : ℝ) ^ (σ - 1) := mul_pos hB (Real.rpow_pos_of_pos hmr _)
  have h1 : bigLambda G y ^ (-(1 : ℝ) / 2) ≤ (B * (m : ℝ) ^ (σ - 1)) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hpos h.lam (by norm_num)
  rw [Real.mul_rpow hB.le (Real.rpow_nonneg hmr.le _), ← Real.rpow_mul hmr.le] at h1
  unfold rho
  calc bigLambda G y ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (-(1 : ℝ) / 2 + ε)
      ≤ B ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ ((σ - 1) * (-(1 : ℝ) / 2)) * (m : ℝ) ^ (-(1 : ℝ) / 2 + ε) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hmr.le _)
    _ = B ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (-σ / 2 + ε) := by
        rw [mul_assoc, ← Real.rpow_add hmr]; congr 2; ring

/-- `m^a ≤ c` eventually, for `a < 0` and `c > 0`. -/
theorem eventually_rpow_le {a : ℝ} (ha : a < 0) {c : ℝ} (hc : 0 < c) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, (m : ℝ) ^ a ≤ c := by
  obtain ⟨m₀, hm₀⟩ := exists_rpow_ge (neg_pos.mpr ha) c⁻¹
  refine ⟨max m₀ 1, fun m hm => ?_⟩
  have hmr : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h := hm₀ m (by omega)
  rw [show a = -(-a) by ring, Real.rpow_neg hmr.le]
  rw [inv_le_comm₀ (Real.rpow_pos_of_pos hmr _) hc]
  exact h

/-- `m^k e^{−c m^ε} ≤ δ` eventually. -/
theorem eventually_rpow_mul_exp_le (k : ℝ) {c ε δ : ℝ} (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, (m : ℝ) ^ k * Real.exp (-(c * (m : ℝ) ^ ε)) ≤ δ := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k / ε) c hc).comp
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (h.eventually (ge_mem_nhds hδ))
  refine ⟨m₀, fun m hm => ?_⟩
  have := hm₀ m hm
  simp only [Function.comp_apply] at this
  rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hε.ne', neg_mul] at this

/-- `log m ≤ m^δ/δ`. -/
theorem log_le_rpow (m : ℕ) {δ : ℝ} (hδ : 0 < δ) : Real.log m ≤ (m : ℝ) ^ δ / δ :=
  Real.log_le_rpow_div (Nat.cast_nonneg _) hδ

/-- `ρ² = Λ^{−1} m^{−1+2ε}`. -/
theorem rho_sq {G : Host m} {y : Fin m → ℕ} (hΛ : 0 < bigLambda G y) (hm : 0 < m) (ε : ℝ) :
    rho G y ε ^ 2 = (bigLambda G y)⁻¹ * (m : ℝ) ^ (-1 + 2 * ε) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have a1 : (bigLambda G y ^ (-(1 : ℝ) / 2)) ^ 2 = (bigLambda G y)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hΛ.le, ← Real.rpow_neg_one]; norm_num
  have a2 : ((m : ℝ) ^ (-(1 : ℝ) / 2 + ε)) ^ 2 = (m : ℝ) ^ (-1 + 2 * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmr.le]; congr 1; push_cast; ring
  unfold rho
  rw [mul_pow, a1, a2]

/-- On `[−π, π]`, `cos x > 0 ↔ |x| < π/2`. -/
theorem cos_pos_iff_abs {x : ℝ} (hx : |x| ≤ Real.pi) : 0 < Real.cos x ↔ |x| < Real.pi / 2 := by
  rw [← Real.cos_abs]
  constructor
  · intro h
    by_contra h'
    exact absurd h (not_lt.mpr (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp h') (by linarith [Real.pi_pos])))
  · intro h
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg x, Real.pi_pos], h⟩

/-- **Change of variables** `θ = Tφ`: `∫_{T⁻¹S} g(Tφ) dφ = |det T|⁻¹ ∫_S g`. -/
theorem setIntegral_comp_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.det ≠ 0) {S : Set (Fin m → ℝ)} (hS : MeasurableSet S)
    {g : (Fin m → ℝ) → E} (hg : AEStronglyMeasurable g) :
    ∫ φ in (fun φ => T *ᵥ φ) ⁻¹' S, g (T *ᵥ φ) = |T.det|⁻¹ • ∫ θ in S, g θ := by
  have hf : Measurable fun φ : Fin m → ℝ => T *ᵥ φ :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hmap : Measure.map (fun φ : Fin m → ℝ => T *ᵥ φ) volume = ENNReal.ofReal |T.det⁻¹| • volume :=
    Real.map_matrix_volume_pi_eq_smul_volume_pi hT
  rw [← setIntegral_map hS (by rw [hmap]; exact hg.smul_measure _) hf.aemeasurable, hmap, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

/-- `0 < ρ ≤ r` for large `m`, once `ε ≤ σ/4`. -/
theorem rho_eventually_le {a b σ B C : ℝ} (hσ0 : 0 < σ) (hB : 0 < B) (r : ℝ) (hr : 0 < r) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ),
      IMCore 2 a b σ B C G y β → 0 < rho G y ε ∧ rho G y ε ≤ r := by
  refine ⟨σ / 4, by positivity, fun ε hε hεle => ?_⟩
  have hB' : 0 < B ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hB _
  obtain ⟨m₀, hm₀⟩ := eventually_rpow_le (a := -σ / 2 + ε) (by linarith) (div_pos hr hB')
  refine ⟨max m₀ 1, fun m hm G y β hcore => ?_⟩
  have hmpos : 0 < m := by omega
  refine ⟨rho_pos_of_core hcore hB hmpos ε, (rho_le_of_core hcore hB hmpos ε).trans ?_⟩
  have := hm₀ m (by omega)
  rw [le_div_iff₀ hB'] at this
  linarith

end MainAux

end RegularSampling.IM
