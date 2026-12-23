/-
  The node-level β-model lemmas of full_proof.md (proofs in `Full/TiltProof.lean` and `Full/CondBern.lean`):
  * TILT (II.6): at a node whose residual sequence and all of whose children satisfy II.1, the true law of the
    exposed row is within a factor `e^{K₃}` of the conditional-Bernoulli law `q_β`;
  * RD (IV.2 (ii)): the per-step domination of the true row law by the product law `Π Bernoulli(λ(β*_u + β*_j))`,
    proved here from TILT and the Poisson-binomial mode bound (`Full/CondBern.lean`).
  `P(row = S | v) = N(child_S) / N(v)`, so both are stated with completion counts.
-/
import RegularSampling.Analysis.Tame
import RegularSampling.Full.Algorithm
import RegularSampling.Full.CondBern
import RegularSampling.Full.TiltProof

namespace RegularSampling

namespace FullParams

variable {n : ℕ} (d : ℕ) (v : RegNode n)

/-! `qBeta`, `pEdge` and `prodLaw` are defined in `Full/CondBern.lean`. -/

open Finset

/-- **TILT (II.6).** For fixed `(σ, B, C)` there are `m₀` and `K₃` such that at every consistent node `v` with
`m ≥ m₀` whose residual sequence and all of whose children (exposing `u`) satisfy II.1, every child satisfies
`N(child_S) ≤ e^{K₃} q_β(S) N(v)`. (SWAP (ii) along `≤ y_u` swaps, MV (a) for `β*(child) − β*|`, and
`E_{q_β}[LR] = 1`.) -/
theorem tilt (σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ K₃ : ℝ, ∀ n d (v : RegNode n), v.Consistent d → m₀ ≤ v.m → IM.IIone σ B C (resSeq d v) →
      ∀ u ∈ v.residual, (∀ S ∈ v.nbhds d u, IM.IIone σ B C (resSeq d (v.expose u S))) →
        ∀ S ∈ v.nbhds d u,
          (((v.expose u S).completions d).card : ℝ) ≤ Real.exp K₃ * qBeta d v u S * (v.completions d).card :=
  TiltAux.tilt_main σ B C hσ0 hσ1 hB hC

/-- **RD (IV.2 (ii)), one step.** Under TILT's hypotheses, for every set `E` of rows,
`P(row ∈ E | v) ≤ 2 e^{K₃} (4√y_u + 1) · P_prod(E)`: `q_β` is the product law conditioned on `|row| = y_u`, the
product law has mean `y_u`, and `P_prod(|row| = y_u) ≥ (3/4)/(4√V + 1)` with `V ≤ y_u` (`IM.pb_mode`). -/
theorem rd_step (σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ K₃ : ℝ, ∀ n d (v : RegNode n), v.Consistent d → m₀ ≤ v.m → IM.IIone σ B C (resSeq d v) →
      ∀ u ∈ v.residual, (∀ S ∈ v.nbhds d u, IM.IIone σ B C (resSeq d (v.expose u S))) →
        ∀ E ⊆ v.nbhds d u,
          ∑ S ∈ E, (((v.expose u S).completions d).card : ℝ) ≤
            2 * Real.exp K₃ * (4 * Real.sqrt (v.resDeg d u) + 1) * prodLaw d v u E * (v.completions d).card := by
  obtain ⟨m₀, K₃, hT⟩ := tilt σ B C hσ0 hσ1 hB hC
  refine ⟨max m₀ 2, K₃, fun n d v hv hm hII u hu hch E hE => ?_⟩
  have hm₀ : m₀ ≤ v.m := le_trans (le_max_left _ _) hm
  have hm2 : 2 ≤ v.m := le_trans (le_max_right _ _) hm
  have hsol := hII.2.1.1
  have hmean : ∑ j ∈ v.cands d u, pEdge d v u j = v.resDeg d u := by
    rw [CBAux.cands_eq hm2 hsol u]; exact CBAux.mean_pEdge hsol hu
  have h1 : ∑ S ∈ E, (((v.expose u S).completions d).card : ℝ) ≤
      Real.exp K₃ * (∑ S ∈ E, qBeta d v u S) * (v.completions d).card := by
    rw [mul_sum, sum_mul]
    exact sum_le_sum fun S hS => hT n d v hv hm₀ hII u hu hch S (hE hS)
  have h2 := CBAux.qBeta_le hmean E hE
  calc _ ≤ _ := h1
    _ ≤ Real.exp K₃ * (2 * (4 * Real.sqrt (v.resDeg d u) + 1) * prodLaw d v u E) * (v.completions d).card := by
        gcongr
    _ = _ := by ring

end FullParams

end RegularSampling
