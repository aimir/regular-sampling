/-
  [IM] layer L5: the daughter theorem, the first imported tool of [IM] §2.2 (definitions in `DaughterDefs.lean`,
  proof in `DaughterProof.lean`).
  * `daughterthm`: M. Isaev, *A tail bound for cumulant series for complex functions of independent random
    variables*, [arXiv:2508.16952](https://arxiv.org/abs/2508.16952), Theorem 1.2 (quoted in [IM] as Theorem
    `daughterthm`), in the form proved in `DAUGHTER_PLAN.md`.
-/
import RegularSampling.Analysis.IMProof.DaughterProof

namespace RegularSampling.IM

namespace DaughterAux

open Finset MeasureTheory

variable {n : ℕ}

/-- **[Isaev, arXiv:2508.16952, Theorem 1.2]** ([IM] Theorem `daughterthm`). Let `X` have independent components with
laws `μ_j` supported on `S_j`, and let `g` be measurable and bounded on `S = Π S_j`. If (alphaneed)
`Σ_{t=1}^n 12^t Δ̂_t ≤ α` holds for some `0 ≤ α ≤ 1/100`, and `1 ≤ s ≤ n`, then
`E e^{g(X)} = (1 + K) exp(Σ_{r=1}^s κ_r(g(X))/r!)` with `|K| ≤ e^{n(100α)^{s+1}} − 1`. Two changes from the paper
(see `DAUGHTER_PLAN.md`): the paper states `(1 + δ)^n` with `|δ| ≤ e^{(100α)^{s+1}} − 1`, but for complex `g` its
proof gives only `|E e^{g − Σκ_r/r!} − 1| ≤ e^{n(100α)^{s+1}} − 1`, which is what we state and what [IM] uses; and
(alphaneed) is in the summed form above, which [IM] verifies the same way. -/
theorem daughterthm (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (S : Fin n → Set ℝ)
    (hS : ∀ i, MeasurableSet (S i)) (hμS : ∀ i, μ i (S i)ᶜ = 0) (g : (Fin n → ℝ) → ℂ) (hg : Measurable g)
    (M : ℝ) (hgM : ∀ x ∈ Set.univ.pi S, ‖g x‖ ≤ M) (D : Finset (Fin n) → ℝ) (hD : DeltaBounds g (Set.univ.pi S) D)
    (Dh : ℕ → ℝ) (hDh : DhatBounds D Dh) (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) (α : ℝ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1 / 100) (hneed : AlphaNeed n α Dh) :
    ∃ K : ℂ, ‖K‖ ≤ Real.exp (n * (100 * α) ^ (s + 1)) - 1 ∧
      ∫ x, Complex.exp (g x) ∂(Measure.pi μ) =
        (1 + K) * Complex.exp (∑ r ∈ Icc 1 s, cumMeasure (Measure.pi μ) g r / r.factorial) :=
  daughter_proof μ S hS hμS g hg M hgM D hD Dh hDh s hs α hα0 hα1 hneed

end DaughterAux

end RegularSampling.IM
