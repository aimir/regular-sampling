/-
  One SAR-BF step (full_proof.md I.5, V.2): proposal, base coins, Huber's factory, then the acceptance stage.
  The LEAF-COIN coins of fallback children (one FB run AND a rational coin) are an instance of `coinFor`.
-/
import RegularSampling.Prob.Factory

namespace RegularSampling

open scoped ENNReal

/-- A SAR-BF step over child indices `ι`. The base coin draws `i ~ q` and flips `coinFor i`. Huber's factory with
constant `Bt` turns base coins into an event of probability `Bt · P(base coin) = Σ target`. On that event, the
acceptance stage repeats `i ~ q` and `coinFor i` until heads, and moves to `i`. -/
def sarbfStep {ι : Type} (q : Rand ι) (coinFor : ι → Rand Bool) (Bt ε : ℚ) : Rand (Option ι) :=
  .bind (Rand.huber (.bind q coinFor) Bt ε) fun h =>
    if h then
      .bind (Rand.loop (.bind q fun i => .bind (coinFor i) fun c => .pure (if c then some i else none)))
        fun i => .pure (some i)
    else .pure none

/-! ### Skeleton leaves (to be proved in M2) -/

/-- **Lemma SAR-BF (B2).**
* `q` is a proper distribution with point masses `qp i`;
* each base coin is proper, and `P(coinFor i = true) · qp i · Bt = target i` (this forces the envelope condition
  (E2) `target i ≤ qp i · Bt`, since the left side has a probability as a factor);
* the targets sum to at most `1 - ε` (superadditivity (E1) with slack).
Then the step moves to each `i` with probability exactly `target i`. -/
theorem sarbfStep_dist {ι : Type} (q : Rand ι) (qp : ι → ℝ≥0∞) (hq : ∀ i, q.dist i = qp i) (hqm : q.mass = 1)
    (coinFor : ι → Rand Bool) (hcm : ∀ i, (coinFor i).mass = 1) (target : ι → ℝ≥0∞) (Bt ε : ℚ)
    (hBt : 2 ≤ Bt) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hcoin : ∀ i, (coinFor i).dist true * qp i * ENNReal.ofReal Bt = target i)
    (hsum : ∑' i, target i ≤ ENNReal.ofReal (1 - ε)) (i : ι) :
    (sarbfStep q coinFor Bt ε).dist (some i) = target i := by
  sorry

/-- **Cost of a SAR-BF step.** The factory's cost, plus the acceptance stage. The acceptance stage runs with
probability `Σ target` and then takes `Bt / Σ target` iterations in expectation, so its contribution is at most
`Bt` iterations. -/
theorem sarbfStep_cost (e : ℕ) : ∃ K : ℕ, ∀ {ι : Type} (q : Rand ι) (coinFor : ι → Rand Bool) (Bt ε : ℚ) (c : ℝ≥0∞),
    q.mass = 1 → (∀ i, (coinFor i).mass = 1) → 2 ≤ Bt → 0 < ε → ε < 1 →
    ENNReal.ofReal Bt * (Rand.bind q coinFor).dist true ≤ ENNReal.ofReal (1 - ε) →
    (∀ i, (coinFor i).cost e ≤ c) →
      (sarbfStep q coinFor Bt ε).cost e ≤
        K * ENNReal.ofReal (Bt / ε) * ((Rand.bitSize Bt + Rand.bitSize ε) ^ K : ℕ) * (q.cost e + c + 1) := by
  sorry

end RegularSampling
