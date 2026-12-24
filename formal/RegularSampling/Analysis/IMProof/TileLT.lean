/-
  [IM] §4.3 (Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731), Lemma LT of notes/im_explicit.md, edge
  by edge: for `λ ∈ (0, 1)` and real `ζ` in one of the three regimes
    `λ ≤ ¼`,  `λ ≥ ¾`,  `|ζ| ≤ 1/10`,
  the denominator `1 + λ(e^{iζ} − 1)` has modulus `≥ ½`, `λ̃ = λe^{iζ}/(1 + λ(e^{iζ} − 1))` satisfies
  `|λ̃ − λ| ≤ 2λ(1 − λ)|ζ|`, `λ̃` and `λ` lie in the same disc of `FlC.lean`, and the Taylor coefficients obey
  `|c_ℓ(λ̃)| ≤ 72λ(1 − λ)` (`ℓ ≥ 2`) and `|c_ℓ(λ̃) − c_ℓ(λ)| ≤ 64λ(1 − λ)|ζ|`.
-/
import RegularSampling.Analysis.IMProof.FlC
import RegularSampling.Analysis.IMProof.IBoundFactor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace RegularSampling.IM

namespace IBoundAux

open Complex FlCAux

/-- The regime of one edge. -/
def Regime (lam ζ : ℝ) : Prop := lam ≤ 1 / 4 ∨ 3 / 4 ≤ lam ∨ |ζ| ≤ 1 / 10

theorem norm_eI_sub_one_le (ζ : ℝ) : ‖exp (I * ζ) - 1‖ ≤ |ζ| := by
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := ζ)
  rwa [Real.norm_eq_abs] at this

theorem norm_eI (ζ : ℝ) : ‖exp (I * ζ)‖ = 1 := by
  rw [show I * (ζ : ℂ) = (ζ : ℂ) * I from mul_comm _ _]; exact norm_exp_ofReal_mul_I ζ

theorem norm_eI_sub_one_le_two (ζ : ℝ) : ‖exp (I * ζ) - 1‖ ≤ 2 := by
  calc ‖exp (I * ζ) - 1‖ ≤ ‖exp (I * ζ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_eI, norm_one]; norm_num

/-- `|1 + λ(e^{iζ} − 1)| ≥ ½` in each regime. -/
theorem denom_ge_half {lam ζ : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hr : Regime lam ζ) :
    1 / 2 ≤ ‖1 + (lam : ℂ) * (exp (I * ζ) - 1)‖ := by
  rcases hr with h | h | h
  · have := norm_denom_ge hl0 ζ; linarith
  · have e : 1 + (lam : ℂ) * (exp (I * ζ) - 1) = lam * exp (I * ζ) + ((1 - lam : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    have h1 := norm_sub_norm_le ((lam : ℂ) * exp (I * ζ)) (-(((1 - lam : ℝ) : ℂ)))
    rw [sub_neg_eq_add, norm_neg, norm_mul, norm_eI, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl0, abs_of_nonneg (by linarith)] at h1
    linarith
  · have h1 := norm_sub_norm_le (1 : ℂ) (-((lam : ℂ) * (exp (I * ζ) - 1)))
    rw [sub_neg_eq_add, norm_neg, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0] at h1
    have h2 := norm_eI_sub_one_le ζ
    have h3 : lam * ‖exp (I * ζ) - 1‖ ≤ 1 * (1 / 10) :=
      mul_le_mul hl1 (h2.trans h) (norm_nonneg _) zero_le_one
    linarith

theorem denom_ne_zero {lam ζ : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hr : Regime lam ζ) :
    1 + (lam : ℂ) * (exp (I * ζ) - 1) ≠ 0 := fun h => by
  have := denom_ge_half hl0 hl1 hr; rw [h, norm_zero] at this; linarith

/-- `λ̃ − λ = λ(1 − λ)(e^{iζ} − 1)/(1 + λ(e^{iζ} − 1))`. -/
theorem lamTil_sub_eq {lam ζ : ℝ} (hd : 1 + (lam : ℂ) * (exp (I * ζ) - 1) ≠ 0) :
    lamTil lam ζ - lam = lam * (1 - lam) * (exp (I * ζ) - 1) / (1 + (lam : ℂ) * (exp (I * ζ) - 1)) := by
  unfold lamTil
  field_simp
  ring

/-- `1 − λ̃ = (1 − λ)/(1 + λ(e^{iζ} − 1))`. -/
theorem one_sub_lamTil_eq {lam ζ : ℝ} (hd : 1 + (lam : ℂ) * (exp (I * ζ) - 1) ≠ 0) :
    1 - lamTil lam ζ = (1 - lam) / (1 + (lam : ℂ) * (exp (I * ζ) - 1)) := by
  unfold lamTil
  field_simp
  ring

theorem norm_lamTil_sub_le {lam ζ : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hr : Regime lam ζ) :
    ‖lamTil lam ζ - lam‖ ≤ 2 * (lam * (1 - lam)) * |ζ| := by
  have hd := denom_ge_half hl0 hl1 hr
  rw [lamTil_sub_eq (denom_ne_zero hl0 hl1 hr), norm_div, div_le_iff₀ (by linarith), norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0,
    show ‖(1 : ℂ) - lam‖ = 1 - lam by
      rw [show (1 : ℂ) - lam = ((1 - lam : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]]
  have h2 := norm_eI_sub_one_le ζ
  have h0 : 0 ≤ lam * (1 - lam) := mul_nonneg hl0 (by linarith)
  calc lam * (1 - lam) * ‖exp (I * ζ) - 1‖ ≤ lam * (1 - lam) * |ζ| := mul_le_mul_of_nonneg_left h2 h0
    _ = 2 * (lam * (1 - lam)) * |ζ| * (1 / 2) := by ring
    _ ≤ 2 * (lam * (1 - lam)) * |ζ| * ‖1 + (lam : ℂ) * (exp (I * ζ) - 1)‖ :=
        mul_le_mul_of_nonneg_left hd (by positivity)

/-- `λ̃` and `λ` lie in the same disc, and `min(|λ̃|, |1 − λ̃|) ≤ 2.7 λ(1 − λ)`. -/
theorem lamTil_disc {lam ζ : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (hr : Regime lam ζ) :
    (‖lamTil lam ζ‖ ≤ 0.55 ∧ ‖(lam : ℂ)‖ ≤ 0.55 ∧ ‖lamTil lam ζ‖ ≤ 2.7 * (lam * (1 - lam))) ∨
      (‖1 - lamTil lam ζ‖ ≤ 0.55 ∧ ‖1 - (lam : ℂ)‖ ≤ 0.55 ∧ ‖1 - lamTil lam ζ‖ ≤ 2.7 * (lam * (1 - lam))) := by
  have hd := denom_ge_half hl0.le hl1.le hr
  have hdn := denom_ne_zero hl0.le hl1.le hr
  have hn1 : ‖(lam : ℂ)‖ = lam := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl0]
  have hn2 : ‖1 - (lam : ℂ)‖ = 1 - lam := by
    rw [show (1 : ℂ) - lam = ((1 - lam : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have hlt : ‖lamTil lam ζ‖ ≤ 2 * lam := by
    unfold lamTil
    rw [norm_div, norm_mul, norm_eI, mul_one, hn1, div_le_iff₀ (by linarith)]
    nlinarith
  have h1t : ‖1 - lamTil lam ζ‖ ≤ 2 * (1 - lam) := by
    rw [one_sub_lamTil_eq hdn, norm_div, hn2, div_le_iff₀ (by linarith)]
    nlinarith
  have hsub := norm_lamTil_sub_le hl0.le hl1.le hr
  by_cases hA : lam ≤ 1 / 4
  · left
    refine ⟨by linarith, by rw [hn1]; norm_num; linarith, ?_⟩
    nlinarith
  by_cases hB : 3 / 4 ≤ lam
  · right
    refine ⟨by linarith, by rw [hn2]; norm_num; linarith, ?_⟩
    nlinarith
  have hζ : |ζ| ≤ 1 / 10 := by
    rcases hr with h | h | h
    · exact absurd h hA
    · exact absurd h hB
    · exact h
  push_neg at hA hB
  have hsub' : ‖lamTil lam ζ - lam‖ ≤ 2 * (lam * (1 - lam)) * (1 / 10) :=
    hsub.trans (mul_le_mul_of_nonneg_left hζ (by nlinarith))
  have hl4 : lam * (1 - lam) ≤ 1 / 4 := by nlinarith [sq_nonneg (lam - 1 / 2)]
  by_cases hC : lam ≤ 1 / 2
  · left
    have hlt' : ‖lamTil lam ζ‖ ≤ lam + 2 * (lam * (1 - lam)) * (1 / 10) := by
      have := norm_le_norm_add_norm_sub' (lamTil lam ζ) (lam : ℂ)
      rw [hn1] at this
      linarith
    refine ⟨by nlinarith, by rw [hn1]; norm_num; linarith, ?_⟩
    nlinarith
  · right
    push_neg at hC
    have h1t' : ‖1 - lamTil lam ζ‖ ≤ (1 - lam) + 2 * (lam * (1 - lam)) * (1 / 10) := by
      have e : 1 - lamTil lam ζ = (1 - (lam : ℂ)) - (lamTil lam ζ - lam) := by ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [hn2]; linarith
    refine ⟨by nlinarith, by rw [hn2]; norm_num; linarith, ?_⟩
    nlinarith

theorem lamTil_good {lam ζ : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (hr : Regime lam ζ) : GoodMu (lamTil lam ζ) := by
  rcases lamTil_disc hl0 hl1 hr with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

theorem lam_good {lam : ℝ} (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) : GoodMu (lam : ℂ) := by
  by_cases h : lam ≤ 1 / 2
  · left; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]; norm_num; linarith
  · right
    rw [show (1 : ℂ) - lam = ((1 - lam : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    norm_num; linarith

/-- `|c_ℓ(λ̃)| ≤ 72 λ(1 − λ)` for `ℓ ≥ 2`. -/
theorem norm_tcC_lamTil_le {lam ζ : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (hr : Regime lam ζ) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    ‖tcC ℓ (lamTil lam ζ)‖ ≤ 72 * (lam * (1 - lam)) := by
  have h0 : 0 ≤ lam * (1 - lam) := mul_nonneg hl0.le (by linarith)
  rcases lamTil_disc hl0 hl1 hr with h | h
  · exact (norm_tcC_le_small h.1 ℓ).trans (by linarith [h.2.2])
  · exact (norm_tcC_le_big h.1 ℓ hℓ).trans (by linarith [h.2.2])

/-- `|c_ℓ(λ̃) − c_ℓ(λ)| ≤ 64 λ(1 − λ)|ζ|`. -/
theorem norm_tcC_lamTil_sub_le {lam ζ : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) (hr : Regime lam ζ) (ℓ : ℕ) :
    ‖tcC ℓ (lamTil lam ζ) - tcC ℓ lam‖ ≤ 64 * (lam * (1 - lam)) * |ζ| := by
  have hdisc : (‖lamTil lam ζ‖ ≤ 0.55 ∧ ‖(lam : ℂ)‖ ≤ 0.55) ∨ (‖1 - lamTil lam ζ‖ ≤ 0.55 ∧ ‖1 - (lam : ℂ)‖ ≤ 0.55) := by
    rcases lamTil_disc hl0 hl1 hr with h | h
    · exact Or.inl ⟨h.1, h.2.1⟩
    · exact Or.inr ⟨h.1, h.2.1⟩
  refine (norm_tcC_sub_le hdisc ℓ).trans ?_
  have := norm_lamTil_sub_le hl0.le hl1.le hr
  linarith

end IBoundAux

end RegularSampling.IM
