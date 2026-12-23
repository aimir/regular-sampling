/-
  [IM] layer L5: the two imported tools of [IM] §2.2.
  * `daughterthm`: M. Isaev, *A tail bound for cumulant series for complex functions of independent random
    variables*, [arXiv:2508.16952](https://arxiv.org/abs/2508.16952), Theorem 1.2 (quoted in [IM] as Theorem
    `daughterthm`). Stated with the deterministic `Δ_V` of [IM] (the paper's expectation version `Δ̄_V ≤ Δ_V` is
    weaker), for product probability measures on `ℝ^n`. The alternating sum is over `g(x ▷_W y)` (the paper's form;
    [IM] prints `x ▷_V y`, a typo).
  * `deltabound`: [IM] Lemma `Deltabound` (from Isaev–McKay–Zhang, JCTB 172 (2025)): for `g = f ∘ T` on a box with
    sides `≤ z`, `Δ̂_t(g) ≤ ‖T‖_∞^{t−1} ‖T‖₁ z^t/(t−1)! · max_{u₁} Σ_{u₂,…,u_t} sup |∂^t f/∂x_{u₁} ⋯ ∂x_{u_t}|`.
-/
import RegularSampling.Analysis.BetaModel

namespace RegularSampling.IM

namespace DaughterAux

open Finset MeasureTheory

variable {n : ℕ}

/-- `Σ_{W ⊆ V} (−1)^{|W|} g(x ▷_W y)`, where `x ▷_W y` agrees with `y` on `W` and with `x` off `W`. -/
def altSum (g : (Fin n → ℝ) → ℂ) (x y : Fin n → ℝ) (V : Finset (Fin n)) : ℂ :=
  ∑ W ∈ V.powerset, (-1 : ℂ) ^ W.card * g (W.piecewise y x)

/-- `D V` bounds `Δ_V(g) = sup_{x, y ∈ S} |Σ_{W ⊆ V} (−1)^{|W|} g(x ▷_W y)|` for every `V`. -/
def DeltaBounds (g : (Fin n → ℝ) → ℂ) (S : Set (Fin n → ℝ)) (D : Finset (Fin n) → ℝ) : Prop :=
  ∀ V x y, x ∈ S → y ∈ S → ‖altSum g x y V‖ ≤ D V

/-- `Dh t` bounds `Δ̂_t = max_j Σ_{|V| = t, j ∈ V} Δ_V` for `t ≥ 1`. -/
def DhatBounds (D : Finset (Fin n) → ℝ) (Dh : ℕ → ℝ) : Prop :=
  ∀ t, 1 ≤ t → ∀ j : Fin n, ∑ V ∈ (univ.powersetCard t).filter (j ∈ ·), D V ≤ Dh t

/-- The condition (alphaneed): `Σ_{t=u}^{n} C(t−1, u−1) e^{3αt/2} 2^u Δ̂_t ≤ α` for every `u ∈ [1, s]`. -/
def AlphaNeed (n s : ℕ) (α : ℝ) (Dh : ℕ → ℝ) : Prop :=
  ∀ u ∈ Icc 1 s, ∑ t ∈ Icc u n, ((t - 1).choose (u - 1) : ℝ) * Real.exp (3 * α * t / 2) * 2 ^ u * Dh t ≤ α

/-- The cumulants `κ_r(g(X))` under a measure `μ`, from the moments `E g(X)^s`. -/
noncomputable def cumMeasure (μ : Measure (Fin n → ℝ)) (g : (Fin n → ℝ) → ℂ) : ℕ → ℂ :=
  cumulant fun s => ∫ x, g x ^ s ∂μ

/-- The box `Π_j [lo_j, hi_j]`. -/
def box (lo hi : Fin n → ℝ) : Set (Fin n → ℝ) := Set.univ.pi fun j => Set.Icc (lo j) (hi j)

/-- The partial derivative `∂^t f/∂x_{u₀} ⋯ ∂x_{u_{t−1}}` at `x`. -/
noncomputable def pderiv {t : ℕ} (f : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) (u : Fin t → Fin n) : ℂ :=
  iteratedFDeriv ℝ t f x fun i => Pi.single (u i) 1

/-- **[Isaev, arXiv:2508.16952, Theorem 1.2]** ([IM] Theorem `daughterthm`). Let `X` have independent components with
laws `μ_j` supported on `S_j`, and let `g` be measurable and bounded on `S = Π S_j`. If (alphaneed) holds for some
`1 ≤ s ≤ n` and `0 ≤ α ≤ 1/100`, then `E e^{g(X)} = (1 + K)^n exp(Σ_{r=1}^s κ_r(g(X))/r!)` with
`|K| ≤ e^{(100α)^{s+1}} − 1`. -/
theorem daughterthm (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (S : Fin n → Set ℝ)
    (hS : ∀ i, MeasurableSet (S i)) (hμS : ∀ i, μ i (S i)ᶜ = 0) (g : (Fin n → ℝ) → ℂ) (hg : Measurable g)
    (M : ℝ) (hgM : ∀ x ∈ Set.univ.pi S, ‖g x‖ ≤ M) (D : Finset (Fin n) → ℝ) (hD : DeltaBounds g (Set.univ.pi S) D)
    (Dh : ℕ → ℝ) (hDh : DhatBounds D Dh) (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n) (α : ℝ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1 / 100) (hneed : AlphaNeed n s α Dh) :
    ∃ K : ℂ, ‖K‖ ≤ Real.exp ((100 * α) ^ (s + 1)) - 1 ∧
      ∫ x, Complex.exp (g x) ∂(Measure.pi μ) =
        (1 + K) ^ n * Complex.exp (∑ r ∈ Icc 1 s, cumMeasure (Measure.pi μ) g r / r.factorial) := by
  sorry

/-- **[IM] Lemma `Deltabound`** (Isaev–McKay–Zhang, JCTB 172 (2025)). For `g = f ∘ T` on a box with sides `≤ z`,
`f` smooth on an open set containing `T(box)`, and derivative bounds `dB` with
`max_{u₁} Σ_{u₂,…,u_t} dB(u) ≤ M_t`: `Δ̂_t(g) ≤ ‖T‖_∞^{t−1} ‖T‖₁ z^t/(t−1)! · M_t` (row sums `≤ b_∞`, column sums `≤ b₁`). -/
theorem deltabound (lo hi : Fin n → ℝ) (z : ℝ) (hlh : ∀ j, lo j ≤ hi j) (hz : ∀ j, hi j - lo j ≤ z)
    (T : Matrix (Fin n) (Fin n) ℝ) (bInf b1 : ℝ) (hrow : ∀ j, ∑ k, |T j k| ≤ bInf) (hcol : ∀ k, ∑ j, |T j k| ≤ b1)
    (f : (Fin n → ℝ) → ℂ) (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hTU : ∀ φ ∈ box lo hi, T.mulVec φ ∈ U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (Mt : ℕ → ℝ)
    (hM : ∀ t : ℕ, ∃ dB : (Fin (t + 1) → Fin n) → ℝ,
      (∀ u, ∀ φ ∈ box lo hi, ‖pderiv f (T.mulVec φ) u‖ ≤ dB u) ∧
        ∀ u₁ : Fin n, ∑ u ∈ univ.filter (fun u : Fin (t + 1) → Fin n => u 0 = u₁), dB u ≤ Mt (t + 1)) :
    ∃ D, DeltaBounds (fun φ => f (T.mulVec φ)) (box lo hi) D ∧
      DhatBounds D fun t => bInf ^ (t - 1) * b1 * z ^ t / (t - 1).factorial * Mt t := by
  sorry

end DaughterAux

end RegularSampling.IM
