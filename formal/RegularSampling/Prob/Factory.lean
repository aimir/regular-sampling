/-
  Geometric draws, and Huber's linear Bernoulli factory
  (M. Huber, Nearly optimal Bernoulli factories for linear functions, CPC 25 (2016), arXiv:1308.1562, §2.2).
  Programs are defined here; their correctness and cost theorems are skeleton leaves (`sorry`).
-/
import RegularSampling.Prob.Basic

namespace RegularSampling

open scoped ENNReal

namespace Rand

/-- Geometric(a) on `{1, 2, …}` (number of trials up to and including the first success), for rational `0 < a ≤ 1`. -/
def geometric (a : ℚ) : Rand ℕ :=
  .iter 1 fun g => .bind (bernoulli a) fun s => .pure (if s then .inr g else .inl (g + 1))

/-- State of Huber's factory: the exponent `i` and the current `C`, `ε`, `k`. -/
structure HuberState where
  i : ℕ
  C : ℚ
  ε : ℚ
  k : ℚ

/-- Bit size of a factory state, declared as the size of each iteration's work. -/
def HuberState.size (s : HuberState) : ℕ := Nat.log2 s.i + bitSize s.C + bitSize s.ε + bitSize s.k

/-- Huber's linear Bernoulli factory with `γ = 1/2`, driven by a base coin. One iteration of the body is one pass of
lines 4–5 of [H, §2.2], followed by lines 7–10 when `i ≥ k`. Returns `true` iff `i` reaches `0`. The coin
`R ~ Bernoulli((1 + ε/2)^{−i})` is drawn as `i` coins of probability `1/(1 + ε/2)`, so that the numbers stay small. -/
def huber (base : Rand Bool) (C ε : ℚ) : Rand Bool :=
  let ε₀ := min ε (161 / 250)  -- min{ε, 0.644}
  .iter (⟨1, C, ε₀, 2.3 / (ε₀ / 2)⟩ : HuberState) fun s =>
    .bind (.work 1 s.size) fun _ =>
    .bind base fun B => .bind (geometric ((s.C - 1) / s.C)) fun G =>
      let i' := s.i - 1 + (if B then 0 else G)
      if i' = 0 then .pure (.inr true)
      else if (s.k ≤ i') then
        .bind (bernoulliPow (1 / (1 + s.ε / 2)) i') fun R =>
          if R then .pure (.inl ⟨i', s.C * (1 + s.ε / 2), s.ε / 2, s.k * 2⟩) else .pure (.inr false)
      else .pure (.inl { s with i := i' })

/-! ### Skeleton leaves (milestone M2) -/

theorem geometric_dist (a : ℚ) (h0 : 0 < a) (h1 : a ≤ 1) (g : ℕ) (hg : 1 ≤ g) :
    (geometric a).dist g = ENNReal.ofReal ((1 - a) ^ (g - 1) * a) := by
  sorry

/-- Huber's theorem, exactness: if the base coin is a proper coin with heads probability `p` and `C p ≤ 1 - ε`,
the factory returns `true` with probability exactly `C p`. -/
theorem huber_dist (base : Rand Bool) (p : ℝ≥0∞) (hheads : base.dist true = p) (hmass : base.mass = 1)
    (C ε : ℚ) (hC : 1 < C) (hε0 : 0 < ε) (hε1 : ε < 1) (hp : ENNReal.ofReal C * p ≤ ENNReal.ofReal (1 - ε)) :
    (huber base C ε).dist true = ENNReal.ofReal C * p ∧
      (huber base C ε).dist false = 1 - ENNReal.ofReal C * p := by
  sorry

/-- Huber's theorem, cost: the expected number of base-coin calls is `O(C/ε)` ([H, Thm 1]: at most `9.5 C/ε`). The
other costs (geometric draws, the coins `R`, and the declared work on the growing state) are polynomial in `C/ε` and
the bit sizes, for every size exponent `e`, because the number of phases has a geometric tail. -/
theorem huber_cost (e : ℕ) : ∃ K : ℕ, ∀ (base : Rand Bool) (p : ℝ≥0∞), base.dist true = p → base.mass = 1 →
    ∀ (C ε : ℚ), 2 ≤ C → 0 < ε → ε < 1 → ENNReal.ofReal C * p ≤ ENNReal.ofReal (1 - ε) →
      (huber base C ε).cost e ≤
        K * ENNReal.ofReal (C / ε) * ((bitSize C + bitSize ε) ^ K : ℕ) * (base.cost e + 1) := by
  sorry

end Rand

end RegularSampling
