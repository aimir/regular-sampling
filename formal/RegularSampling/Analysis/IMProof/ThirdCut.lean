/-
  [IM] (arXiv:2508.18731) §4.2, Lemma `thirdcut` (notes/im_explicit.md, Lemma CUT3 and Correction 4): near `0`, where at
  least `m − m^{1−ε/2}` coordinates satisfy `|θ_j| ≤ ηρ/2` and `Σ_{|θ_j| > ηρ} θ_j² > b m^{−σ}Λ^{−1}`, the integral of
  `|F_β|` is `O(m^{−p}) |J₀|`.
-/
import RegularSampling.Analysis.IMProof.Cuts

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MeasureTheory

variable {m : ℕ}

/-- `Σ_{j ∈ M(x, t)} x_j²`, where `M(x, t) = {j : |x_j| > t}`. -/
noncomputable def sqOut (t : ℝ) (x : Fin m → ℝ) : ℝ := ∑ j, if t < |x j| then x j ^ 2 else 0

theorem measurable_sqOut (t : ℝ) : Measurable (sqOut t : (Fin m → ℝ) → ℝ) := by
  unfold sqOut
  refine Finset.measurable_sum _ fun j _ => ?_
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const

/-- [IM] Lemma `thirdcut`'s region `𝓑‴`: at least `m − g` coordinates with `|θ_j| ≤ t/2`, and
`Σ_{|θ_j| > t} θ_j² > cap` (`t = ηρ`, `g = m^{1−ε/2}`, `cap = b m^{−σ}Λ^{−1}`). -/
noncomputable def Bcut3 (m : ℕ) (t g cap : ℝ) : Set (Fin m → ℝ) :=
  FourierAux.box ∩ {θ | (m : ℝ) - g ≤ (univ.filter fun j => |θ j| ≤ t / 2).card ∧ cap < sqOut t θ}

theorem measurableSet_Bcut3 (t g cap : ℝ) : MeasurableSet (Bcut3 m t g cap) := by
  refine measurableSet_box.inter ?_
  rw [Set.setOf_and]
  refine MeasurableSet.inter ?_ (measurableSet_lt measurable_const (measurable_sqOut t))
  have hc : Measurable fun θ : Fin m → ℝ => ((univ.filter fun j => |θ j| ≤ t / 2).card : ℝ) :=
    measurable_from_nat.comp (measurable_card_filter _ fun j => measurableSet_le (by fun_prop) measurable_const)
  exact measurableSet_le measurable_const hc

theorem norm_Fbeta_le_one (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (θ : Fin m → ℝ) :
    ‖FourierAux.Fbeta G y β θ‖ ≤ 1 := by
  unfold FourierAux.Fbeta
  rw [norm_mul, norm_prod]
  have h2 : ‖Complex.exp (-(Complex.I * ∑ j, (y j : ℂ) * θ j))‖ = 1 := by
    have : -(Complex.I * ∑ j, (y j : ℂ) * θ j) = ((-(∑ j, (y j : ℝ) * θ j) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [h2, mul_one]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun q _ => ?_
  have hl := lam_mem β q.1 q.2
  have h := ElemAux.norm_factor_le hl.1.le hl.2.le (θ q.1 + θ q.2)
  have hc : (Complex.I * (↑(θ q.1) + ↑(θ q.2)) : ℂ) = Complex.I * ((θ q.1 + θ q.2 : ℝ) : ℂ) := by push_cast; ring
  rw [hc]
  refine h.trans (Real.exp_le_one_iff.mpr ?_)
  have := Real.cos_le_one (θ q.1 + θ q.2)
  have : 0 ≤ lam β q.1 q.2 * (1 - lam β q.1 q.2) := mul_nonneg hl.1.le (by linarith [hl.2])
  nlinarith

theorem Fbeta_add_two_pi (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (θ : Fin m → ℝ) (k : Fin m → ℤ) :
    FourierAux.Fbeta G y β (θ + fun j => (k j : ℝ) * (2 * Real.pi)) = FourierAux.Fbeta G y β θ := by
  have h1 : ∀ q : Fin m × Fin m, Complex.exp (Complex.I * ((((θ + fun j => (k j : ℝ) * (2 * Real.pi)) q.1 : ℝ) : ℂ) +
      (((θ + fun j => (k j : ℝ) * (2 * Real.pi)) q.2 : ℝ) : ℂ))) = Complex.exp (Complex.I * ((θ q.1 : ℂ) + θ q.2)) := by
    intro q
    have : Complex.I * ((((θ + fun j => (k j : ℝ) * (2 * Real.pi)) q.1 : ℝ) : ℂ) +
        (((θ + fun j => (k j : ℝ) * (2 * Real.pi)) q.2 : ℝ) : ℂ)) =
        Complex.I * ((θ q.1 : ℂ) + θ q.2) + ((k q.1 + k q.2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [Pi.add_apply]; push_cast; ring
    rw [this, Complex.exp_periodic.int_mul _ _]
  have h2 : Complex.exp (-(Complex.I * ∑ j, (y j : ℂ) * (((θ + fun j => (k j : ℝ) * (2 * Real.pi)) j : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * ∑ j, (y j : ℂ) * θ j)) := by
    have : -(Complex.I * ∑ j, (y j : ℂ) * (((θ + fun j => (k j : ℝ) * (2 * Real.pi)) j : ℝ) : ℂ)) =
        -(Complex.I * ∑ j, (y j : ℂ) * θ j) + ((-∑ j, (y j : ℤ) * k j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [Pi.add_apply]; push_cast
      rw [mul_sum, mul_sum, neg_mul, sum_mul, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_neg_distrib,
        ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_; ring
    rw [this, Complex.exp_periodic.int_mul _ _]
  simp only [FourierAux.Fbeta, h1, h2]

section Leaves

variable (p : ℕ) (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C)
include hσ0 hσ1 hB hC

/-- **[IM] Lemma `thirdcut`** (notes/im_explicit.md, Lemma CUT3). -/
theorem thirdcut (η : ℝ) (hη : 0 < η) : ∃ b₀ > 0, ∀ bb ≥ b₀, BoxEv p a b σ B C fun {m} G y β T ε e =>
    ∫ t in Bcut3 m (η * rho G y ε) ((m : ℝ) ^ (1 - ε / 2)) (bb * (m : ℝ) ^ (-σ) / bigLambda G y),
      ‖FourierAux.Fbeta G y β t‖ ≤ e * ‖J0 G y β T (rho G y ε)‖ := by
  sorry

end Leaves

end MainAux

end RegularSampling.IM
