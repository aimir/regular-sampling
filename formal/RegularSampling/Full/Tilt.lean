/-
  The node-level β-model lemmas of full_proof.md, stated as leaves:
  * TILT (II.6): at a node whose residual sequence and all of whose children satisfy II.1, the true law of the
    exposed row is within a factor `e^{K₃}` of the conditional-Bernoulli law `q_β`;
  * RD (IV.2 (ii)): the per-step domination of the true row law by the product law `Π Bernoulli(λ(β*_u + β*_j))`,
    from TILT and the Poisson-binomial mode bound.
  `P(row = S | v) = N(child_S) / N(v)`, so both are stated with completion counts.
-/
import RegularSampling.Analysis.Tame
import RegularSampling.Full.Algorithm

namespace RegularSampling

namespace FullParams

variable {n : ℕ} (d : ℕ) (v : RegNode n)

/-- The conditional-Bernoulli law `q_β(S) = Π_{j∈S} e^{β*_j} / e_{y_u}(e^{β*})` of `u`'s row at `v`. -/
noncomputable def qBeta (u : Fin n) (S : Finset (Fin n)) : ℝ :=
  (∏ j ∈ S, weight d v j) / (((v.cands d u).sort (· ≤ ·)).map (weight d v) : Multiset ℝ).esymm (v.resDeg d u)

/-- The edge probabilities `p_uj = λ(β*_u + β*_j)` of the product law at `v`. -/
noncomputable def pEdge (u j : Fin n) : ℝ := IM.logistic (betaAt d v u + betaAt d v j)

/-- The product law of `u`'s row at `v`: independent `Bernoulli(p_uj)` over the candidates `j`, evaluated on a set
`E` of rows. -/
noncomputable def prodLaw (u : Fin n) (E : Finset (Finset (Fin n))) : ℝ :=
  ∑ S ∈ E, ∏ j ∈ v.cands d u, if j ∈ S then pEdge d v u j else 1 - pEdge d v u j

/-- **TILT (II.6).** For fixed `(σ, B, C)` there are `m₀` and `K₃` such that at every consistent node `v` with
`m ≥ m₀` whose residual sequence and all of whose children (exposing `u`) satisfy II.1, every child satisfies
`N(child_S) ≤ e^{K₃} q_β(S) N(v)`. (SWAP (ii) along `≤ y_u` swaps, MV (a) for `β*(child) − β*|`, and
`E_{q_β}[LR] = 1`.) -/
theorem tilt (σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ K₃ : ℝ, ∀ n d (v : RegNode n), v.Consistent d → m₀ ≤ v.m → IM.IIone σ B C (resSeq d v) →
      ∀ u ∈ v.residual, (∀ S ∈ v.nbhds d u, IM.IIone σ B C (resSeq d (v.expose u S))) →
        ∀ S ∈ v.nbhds d u,
          (((v.expose u S).completions d).card : ℝ) ≤ Real.exp K₃ * qBeta d v u S * (v.completions d).card := by
  sorry

/-- **RD (IV.2 (ii)), one step.** Under TILT's hypotheses, for every set `E` of rows,
`P(row ∈ E | v) ≤ 2 e^{K₃} (4√y_u + 1) · P_prod(E)`: `q_β` is the product law conditioned on `|row| = y_u`, the
product law has mean `y_u`, and `P_prod(|row| = y_u) ≥ (3/4)/(4√V + 1)` with `V ≤ y_u` (`IM.pb_mode`). -/
theorem rd_step (σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ K₃ : ℝ, ∀ n d (v : RegNode n), v.Consistent d → m₀ ≤ v.m → IM.IIone σ B C (resSeq d v) →
      ∀ u ∈ v.residual, (∀ S ∈ v.nbhds d u, IM.IIone σ B C (resSeq d (v.expose u S))) →
        ∀ E ⊆ v.nbhds d u,
          ∑ S ∈ E, (((v.expose u S).completions d).card : ℝ) ≤
            2 * Real.exp K₃ * (4 * Real.sqrt (v.resDeg d u) + 1) * prodLaw d v u E * (v.completions d).card := by
  sorry

end FullParams

end RegularSampling
