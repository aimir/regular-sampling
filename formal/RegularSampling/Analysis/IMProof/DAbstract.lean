/-
  Daughter theorem, layer D5e: the theorem on a general product of probability spaces. For bounded measurable
  `f` with `|Σ_{S ⊆ V} (−1)^{|S|} f(z with z_S := p_S)| ≤ Δ_V`, `Σ_{V ∈ ([n] choose t), V ∋ j} Δ_V ≤ Δ̂_t` and
  `Σ_{t=1}^n 12^t Δ̂_t ≤ α ≤ 1/100`:
  `|e^{−Σ_{r≤s} κ_r(f)/r!} E e^f − 1| ≤ e^{n(16α)^{s+1}} − 1`.
-/
import RegularSampling.Analysis.IMProof.DCumId

namespace RegularSampling.IM.DAlg

open MeasureTheory Finset Function DMob DExp PowerSeries

variable {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, Nonempty (Ω i)]
variable (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

theorem daughter_abstract {f : (∀ i, Ω i) → ℂ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M)
    (D : Finset (Fin n) → ℝ) (hD0 : ∀ V, 0 ≤ D V)
    (hD : ∀ V (z p : ∀ i, Ω i), ‖∑ S ∈ V.powerset, (-1 : ℂ) ^ S.card * f (S.piecewise p z)‖ ≤ D V)
    (Dh : ℕ → ℝ) (hDh : ∀ t, 1 ≤ t → ∀ j : Fin n, ∑ V ∈ (univ.powersetCard t).filter (j ∈ ·), D V ≤ Dh t)
    {s : ℕ} (hs : 1 ≤ s) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 100)
    (hneed : ∑ t ∈ Icc 1 n, (12 : ℝ) ^ t * Dh t ≤ α) :
    ‖Complex.exp (-∑ r ∈ Icc 1 s, cumulant (fun q => ∫ z, f z ^ q ∂Measure.pi μ) r / (r.factorial : ℂ)) *
        ∫ z, Complex.exp (f z) ∂Measure.pi μ - 1‖ ≤ Real.exp (n * (16 * α) ^ (s + 1)) - 1 := by
  set P := hoeff μ hf hM
  set a := 2 * α
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 16 := by linarith
  have hP : ∀ i : Fin n, ∑ W ∈ univ.filter (i ∈ ·), Gam a W P ≤ a / 2 := fun i =>
    (hoeff_hyp μ hf hM D hD0 hD Dh hDh ha0.le (by linarith) i).trans (by linarith)
  have hlam := lam_zero_bound μ P s hs ha0 ha1 hP
  set z₀ : ∀ i, Ω i := fun i => Classical.arbitrary _
  have hnorm := norm_le_N (γ := a) (lam μ P s 0) z₀
  have hS : ∀ z, (Ssum μ P s 0).1 univ z =
      ∑ r ∈ Icc 1 s, cumulant (fun q => ∫ z, f z ^ q ∂Measure.pi μ) r / (r.factorial : ℂ) := fun z => by
    rw [free_all_const (Ssum_free μ P s 0 · (Nat.zero_le _)) univ z z₀, Ssum, A.sum_apply]
    refine sum_congr rfl fun r _ => ?_
    rw [kap_zero_eval μ P z₀ r]
    simp only [P, hoeff_univ]
  have hval : (lam μ P s 0).1 ∅ z₀ =
      Complex.exp (-∑ r ∈ Icc 1 s, cumulant (fun q => ∫ z, f z ^ q ∂Measure.pi μ) r / (r.factorial : ℂ)) *
        ∫ z, Complex.exp (f z) ∂Measure.pi μ - 1 := by
    rw [lam, A.sub_apply, A.one_apply, Eiter_zero_apply]
    congr 1
    rw [← integral_const_mul]
    congr 1; funext z
    rw [expA_apply, A.sub_apply, hS, ← Complex.exp_add, hoeff_univ]
    ring_nf
  rw [← hval]
  refine hnorm.trans (hlam.trans (le_of_eq ?_))
  congr 3
  ring

end RegularSampling.IM.DAlg
