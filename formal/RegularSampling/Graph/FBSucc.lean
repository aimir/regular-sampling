/-
  Lemma FB-SUCC′ (full_proof.md III.3): the success probabilities of FB and FB′, from the deterministic part
  (`Graph/Success.lean`) and Lemma FB-INIT (`Graph/Init.lean`).
-/
import RegularSampling.Graph.Init

namespace RegularSampling

namespace DegSeq

/-- **Lemma FB-SUCC′ (a)** (milestone M3). For fixed `K₁ ≥ 1`, `0 < κ ≤ 1` and `C_D`, there are `C_FB` and `m₀` such
that, for a graphical degree sequence on `m ≥ m₀` vertices with average degree `D̄ ≥ 1`, `Δ ≤ K₁D̄`, `M₂ ≥ κMD̄` and `D̄ ≤ C_D √m`, FB succeeds with
probability at least `e^{−C_FB D̄}`. -/
theorem fb_succ (K₁ κ C_D : ℝ) (hK : 1 ≤ K₁) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hC : 0 < C_D) :
    ∃ C_FB : ℝ, ∃ m₀ : ℕ, ∀ (n : ℕ) (D : DegSeq n), D.graphs.Nonempty → m₀ ≤ D.R.card → 1 ≤ D.avgDeg → (D.maxDeg : ℝ) ≤ K₁ * D.avgDeg →
      κ * D.M * D.avgDeg ≤ D.M2 → D.avgDeg ^ 2 ≤ C_D ^ 2 * D.R.card →
        Real.exp (-(C_FB * D.avgDeg)) ≤ D.cFB * D.graphs.card := by
  sorry

/-- **Lemma FB-SUCC′ (b)** (milestone M3). For fixed `K₁ ≥ 1` and `0 < κ ≤ 1` there are `η > 0` and `m₀` such that,
for a graphical degree sequence on `m ≥ m₀` vertices with `D̄ ≥ 1`, `Δ ≤ K₁D̄`, `M₂ ≥ κMD̄` and `D̄³ ≤ η m`, FB′ succeeds with probability at least
`1/3`. -/
theorem fbp_succ (K₁ κ : ℝ) (hK : 1 ≤ K₁) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, ∀ (n : ℕ) (D : DegSeq n), D.graphs.Nonempty → m₀ ≤ D.R.card → 1 ≤ D.avgDeg → (D.maxDeg : ℝ) ≤ K₁ * D.avgDeg →
      κ * D.M * D.avgDeg ≤ D.M2 → D.avgDeg ^ 3 ≤ η * D.R.card →
        (1 : ℝ) / 3 ≤ D.cFBp * D.graphs.card := by
  sorry

end DegSeq

end RegularSampling
