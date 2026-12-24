/-
  **[IM] Theorem `genbox`** (§3; Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731) for the general
  exponent `R̃` of `GenR.lean`, on a box `ρ/3 ≤ −lo_j, hi_j ≤ 2ρ` and for any `T` with row and column sums `≤ K`:
    `E e^{R̃(TX̂)} = exp(Σ_{r≤r₁} κ_r(R̃_{ℓ₁}(TX))/r!) (1 + O(m^{−p}))`,
  where `X̂` is the Gaussian `∝ e^{−τ|x|²/2}`, `τ = Λm`, truncated to the box, and `X` is untruncated. The proof is that
  of [IM] Lemmas `applydaughter` and `truncatedsum` (`ApplyDaughter.lean`, `TruncSum.lean`) for `R̃`:
  1. `deltabound` + `rg_derivs` bound `Δ̂_t`; `gen_alpha_arith` checks (alphaneed); `eset_daughter` applies the daughter
     theorem;
  2. `rg_poly_bounds` + `gen_trunc_arith` replace `R̃` by `R̃_{ℓ₁}`, and `gen_untrunc` replaces `X̂` by `X`.
-/
import RegularSampling.Analysis.IMProof.GenBoxArith

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MeasureTheory DaughterAux CumAux

variable {m : ℕ}

/-- **Untruncation for `R̃_{ℓ₁}`**: the moments of `R̃_{ℓ₁}(TX̂)` and `R̃_{ℓ₁}(TX)` of order `s ≤ r₁` differ by
`≤ m^{−q}`, for `X̂` truncated to any measurable `S ⊇ U_m(ρ/3)`. -/
theorem gen_untrunc (p q : ℕ) {σ B cC K : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hcC : 0 ≤ cC) (hK : 0 ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (Λ : ℝ) (E : Finset (Fin m × Fin m)) (lin : Fin m → ℂ) (γ : Fin m → Fin m → ℂ)
      (μ : Fin m × Fin m → ℂ) (aL γL : ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (S : Set (Fin m → ℝ)),
      MeasurableSet S → B * (m : ℝ) ^ (σ - 1) ≤ Λ → Λ ≤ 1 → RGHyp E lin γ μ aL γL (cC * Λ) → aL ≤ m → γL ≤ m →
      (∀ j, ∑ k, |T j k| ≤ K) → cube m (rhoL Λ m ε / 3) ⊆ S → rhoL Λ m ε ≤ 3 →
        ∀ s ≤ r1 p σ, ‖Eset (Λ * m) S (fun x => evalR (T *ᵥ x) (polyRG E lin γ μ (ell1 p σ)) ^ s) -
          Efull (Λ * m) (fun x => evalR (T *ᵥ x) (polyRG E lin γ μ (ell1 p σ)) ^ s)‖ ≤ (m : ℝ) ^ (-(q : ℝ)) := by
  have hℓ2 : 2 ≤ ell1 p σ := le_trans (by norm_num) (ell1_ge_three p hσ0 hσ1)
  set ℓ := ell1 p σ with hℓ
  set r := r1 p σ with hr
  set A : ℝ := K + 4 * K ^ 2 + cC * ℓ * (2 * K + 1) ^ ℓ + 1 with hA
  have hA1 : 1 ≤ A := by
    have : 0 ≤ K + 4 * K ^ 2 + cC * ℓ * (2 * K + 1) ^ ℓ := by positivity
    linarith
  set W0 : ℝ := A ^ r * ((ℓ * r).factorial : ℝ) * Real.exp 1 with hW0
  have hW0p : 0 < W0 := by positivity
  obtain ⟨m₃, hm₃⟩ := eventually_rpow_mul_exp_le ((3 * r + 2 + q : ℕ) : ℝ) (c := 1 / 18) (ε := 2 * ε)
    (δ := 1 / (60 * W0)) (by norm_num) (by linarith) (by positivity)
  obtain ⟨m₄, hm₄⟩ := eventually_rpow_mul_exp_le 1 (c := 1 / 18) (ε := 2 * ε) (δ := 1 / 4)
    (by norm_num) (by linarith) (by norm_num)
  obtain ⟨m₅, hm₅⟩ := exists_rpow_ge hσ0 (1 / B)
  refine ⟨max (max m₃ m₄) (max m₅ 1), fun m hm Λ E lin γ μ aL γL T S hSm hΛ hΛ1 hRG haL hγL hrow hcS hρ3 s hs => ?_⟩
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hmr1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
  obtain ⟨hΛ0, hρ, -, -, hΛρm⟩ := rhoL_facts (ε := ε) hB hmpos hΛ hΛ1
  set ρ := rhoL Λ m ε with hρdef
  have hτ1 : 1 ≤ Λ * m := by
    have h1 := hm₅ m (by omega)
    have h2 : B * (m : ℝ) ^ σ ≤ Λ * m := by
      have := mul_le_mul_of_nonneg_right hΛ hmr.le
      rwa [mul_assoc, ← Real.rpow_add_one hmr.ne', show σ - 1 + 1 = σ by ring] at this
    have h3 : 1 ≤ B * (m : ℝ) ^ σ := by rw [div_le_iff₀ hB] at h1; linarith
    linarith
  have hτρ : Λ * m * (ρ / 3) ^ 2 = (m : ℝ) ^ (2 * ε) / 9 := by rw [div_pow, ← mul_div_assoc, hΛρm]; ring
  have hE : Real.exp (-(Λ * m * (ρ / 3) ^ 2) / 2) = Real.exp (-(1 / 18 * (m : ℝ) ^ (2 * ε))) := by
    rw [hτρ]; congr 1; ring
  have hsmall : 4 * m * Real.exp (-(Λ * m * (ρ / 3) ^ 2) / 2) ≤ 1 := by
    have := hm₄ m (by omega)
    rw [Real.rpow_one] at this
    rw [hE]; linarith
  -- the pointwise bound `|R̃_ℓ(Tφ)|^s ≤ m^{3r} W₀ Σ_j (e^{φ_j} + e^{−φ_j})`
  set P := polyRG E lin γ μ ℓ with hP
  have hcL0 := hRG.cL0
  have haL0 := hRG.aL0 hmpos
  have hγL0 := hRG.γL0 hmpos
  have hbd : ∀ φ : Fin m → ℝ, ‖evalR (T *ᵥ φ) P ^ s‖ ≤
      ((m : ℝ) ^ 3) ^ r * W0 * ∑ j, (Real.exp (φ j) + Real.exp (-φ j)) := fun φ => by
    have hev := evalR_polyRG_le hRG hmpos hK hrow ℓ hℓ2 φ
    set M := ‖φ‖ with hM
    have hM0 : 0 ≤ M := norm_nonneg _
    have hcoef : aL * K + 4 * γL * K ^ 2 + cC * Λ * ℓ * (2 * K + 1) ^ ℓ ≤ m * A := by
      have h1 : aL * K ≤ m * K := mul_le_mul_of_nonneg_right haL hK
      have h2 : 4 * γL * K ^ 2 ≤ m * (4 * K ^ 2) := by nlinarith [sq_nonneg K]
      have h3 : cC * Λ * ℓ * (2 * K + 1) ^ ℓ ≤ m * (cC * ℓ * (2 * K + 1) ^ ℓ) := by
        have : cC * Λ * ℓ * (2 * K + 1) ^ ℓ ≤ cC * 1 * ℓ * (2 * K + 1) ^ ℓ := by gcongr
        have h0 : 0 ≤ cC * ℓ * (2 * K + 1) ^ ℓ := by positivity
        nlinarith
      rw [hA]; nlinarith
    have hev' : ‖evalR (T *ᵥ φ) P‖ ≤ (m : ℝ) ^ 3 * A * (1 + M) ^ ℓ := by
      refine hev.trans ?_
      calc (m : ℝ) ^ 2 * (aL * K + 4 * γL * K ^ 2 + cC * Λ * ℓ * (2 * K + 1) ^ ℓ) * (1 + M) ^ ℓ
          ≤ (m : ℝ) ^ 2 * (m * A) * (1 + M) ^ ℓ := by gcongr
        _ = (m : ℝ) ^ 3 * A * (1 + M) ^ ℓ := by ring
    have hbase : 1 ≤ (m : ℝ) ^ 3 * A * (1 + M) ^ ℓ := by
      have h1 : 1 ≤ (m : ℝ) ^ 3 := one_le_pow₀ hmr1
      have h2 : 1 ≤ (1 + M) ^ ℓ := one_le_pow₀ (by linarith)
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ (m : ℝ) ^ 3 * A * (1 + M) ^ ℓ :=
            mul_le_mul (mul_le_mul h1 hA1 zero_le_one (by positivity)) h2 zero_le_one (by positivity)
    have hfact : (1 + M) ^ (ℓ * r) ≤ ((ℓ * r).factorial : ℝ) * (Real.exp 1 * Real.exp M) := by
      have := Real.pow_div_factorial_le_exp (1 + M) (by linarith) (ℓ * r)
      rw [div_le_iff₀ (by positivity), Real.exp_add] at this
      linarith
    have hexpM : Real.exp M ≤ ∑ j, (Real.exp (φ j) + Real.exp (-φ j)) := exp_norm_le_sum hmpos φ
    rw [norm_pow]
    calc ‖evalR (T *ᵥ φ) P‖ ^ s ≤ ((m : ℝ) ^ 3 * A * (1 + M) ^ ℓ) ^ s := pow_le_pow_left₀ (norm_nonneg _) hev' s
      _ ≤ ((m : ℝ) ^ 3 * A * (1 + M) ^ ℓ) ^ r := pow_le_pow_right₀ hbase hs
      _ = ((m : ℝ) ^ 3) ^ r * A ^ r * (1 + M) ^ (ℓ * r) := by rw [mul_pow, mul_pow, ← pow_mul (1 + M) ℓ r]
      _ ≤ ((m : ℝ) ^ 3) ^ r * A ^ r * (((ℓ * r).factorial : ℝ) * (Real.exp 1 * Real.exp M)) :=
          mul_le_mul_of_nonneg_left hfact (by positivity)
      _ ≤ ((m : ℝ) ^ 3) ^ r * A ^ r *
            (((ℓ * r).factorial : ℝ) * (Real.exp 1 * ∑ j, (Real.exp (φ j) + Real.exp (-φ j)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexpM (Real.exp_pos 1).le) (by positivity)) (by positivity)
      _ = ((m : ℝ) ^ 3) ^ r * W0 * ∑ j, (Real.exp (φ j) + Real.exp (-φ j)) := by rw [hW0]; ring
  have hcont : Continuous fun φ : Fin m → ℝ => evalR (T *ᵥ φ) P ^ s := by
    unfold evalR
    refine Continuous.pow ?_ s
    refine (MvPolynomial.continuous_eval P).comp ?_
    refine continuous_pi fun j => Complex.continuous_ofReal.comp ?_
    simp only [mulVec, dotProduct]
    fun_prop
  have hmain := eset_sub_efull_le hSm hcS hmpos hτ1 (by positivity) (by linarith) (by positivity) hsmall
    hcont.measurable hbd
  refine hmain.trans ?_
  rw [hE]
  have h3 := hm₃ m (by omega)
  rw [Real.rpow_natCast] at h3
  rw [Real.rpow_neg hmr.le, Real.rpow_natCast, ← one_div, le_div_iff₀ (by positivity)]
  have hpow : ((m : ℝ) ^ 3) ^ r * (m : ℝ) ^ 2 * (m : ℝ) ^ q = (m : ℝ) ^ (3 * r + 2 + q) := by ring
  have hX := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 60 * W0)
  calc 60 * (((m : ℝ) ^ 3) ^ r * W0) * (m : ℝ) ^ 2 * Real.exp (-(1 / 18 * (m : ℝ) ^ (2 * ε))) * (m : ℝ) ^ q
      = 60 * W0 * ((m : ℝ) ^ (3 * r + 2 + q) * Real.exp (-(1 / 18 * (m : ℝ) ^ (2 * ε)))) := by
        rw [← hpow]; ring
    _ ≤ 60 * W0 * (1 / (60 * W0)) := hX
    _ = 1 := by field_simp

end MainAux

end RegularSampling.IM
