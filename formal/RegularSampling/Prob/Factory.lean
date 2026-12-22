/-
  Exact coins from fair coins (all probabilities rational), and Huber's linear Bernoulli factory
  (M. Huber, Nearly optimal Bernoulli factories for linear functions, CPC 25 (2016), arXiv:1308.1562, §2.2).
  Programs are defined here; their correctness and cost theorems are skeleton leaves (`sorry`).
-/
import RegularSampling.Prob.Rand

namespace RegularSampling

open scoped ENNReal

namespace Rand

/-- `k` fair coins read as a binary number in `[0, 2^k)`. -/
def bits : ℕ → Rand ℕ
  | 0 => .pure 0
  | k + 1 => .bind .coin fun b => .bind (bits k) fun r => .pure (2 * r + if b then 1 else 0)

/-- Exact Bernoulli(q) for rational `0 ≤ q ≤ 1`, by rejection: draw a uniform integer `u < 2^k` with `2^k > den q`;
reject if `u ≥ den q`, otherwise return `u < num q`. -/
def bernoulli (q : ℚ) : Rand Bool :=
  loop (.bind (bits (Nat.log2 q.den + 1)) fun u =>
    .pure (if u < q.den then some (decide (u < q.num.toNat)) else none))

/-- Geometric(a) on `{1, 2, …}` (number of trials up to and including the first success), for rational `0 < a ≤ 1`. -/
def geometric (a : ℚ) : Rand ℕ :=
  .iter 1 fun g => .bind (bernoulli a) fun s => .pure (if s then .inr g else .inl (g + 1))

/-- State of Huber's factory: the exponent `i` and the current `C`, `ε`, `k`. -/
structure HuberState where
  i : ℕ
  C : ℚ
  ε : ℚ
  k : ℚ

/-- Huber's linear Bernoulli factory with `γ = 1/2`, driven by a base coin. One iteration of the body is one pass of
lines 4–5 of [H, §2.2], followed by lines 7–10 when `i ≥ k`. Returns `true` iff `i` reaches `0`. -/
def huber (base : Rand Bool) (C ε : ℚ) : Rand Bool :=
  let ε₀ := min ε (161 / 250)  -- min{ε, 0.644}
  .iter (⟨1, C, ε₀, 2.3 / (ε / 2)⟩ : HuberState) fun s =>
    .bind base fun B => .bind (geometric ((s.C - 1) / s.C)) fun G =>
      let i' := s.i - 1 + (if B then 0 else G)
      if i' = 0 then .pure (.inr true)
      else if (s.k ≤ i') then
        .bind (bernoulli ((1 + s.ε / 2) ^ (-(i' : ℤ)))) fun R =>
          if R then .pure (.inl ⟨i', s.C * (1 + s.ε / 2), s.ε / 2, s.k * 2⟩) else .pure (.inr false)
      else .pure (.inl { s with i := i' })

/-- Bit size of a rational, used in cost bounds. -/
def bitSize (q : ℚ) : ℕ := Nat.log2 q.num.natAbs + Nat.log2 q.den + 2

/-! ### Skeleton leaves (to be proved in M2) -/

theorem bernoulli_dist (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (b : Bool) :
    (bernoulli q).dist b = ENNReal.ofReal (if b then (q : ℝ) else 1 - q) := by
  sorry

theorem bernoulli_cost (q : ℚ) : (bernoulli q).cost ≤ 2 * (Nat.log2 q.den + 1) := by
  sorry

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

/-- Huber's theorem, cost: the expected number of base-coin calls is `O(C/ε)` ([H, Thm 1]: at most `9.5 C/ε`).
Counting all fair coins (also those of the geometric and Bernoulli draws, whose rationals grow along the run), the
expected cost is polynomial in `C/ε` and the bit sizes. Requiring `2 ≤ C` keeps the geometric draws cheap. -/
theorem huber_cost : ∃ K : ℕ, ∀ (base : Rand Bool) (p : ℝ≥0∞), base.dist true = p → base.mass = 1 →
    ∀ (C ε : ℚ), 2 ≤ C → 0 < ε → ε < 1 → ENNReal.ofReal C * p ≤ ENNReal.ofReal (1 - ε) →
      (huber base C ε).cost ≤
        K * ENNReal.ofReal (C / ε) * ((bitSize C + bitSize ε) ^ K : ℕ) * (base.cost + 1) := by
  sorry

end Rand

end RegularSampling
