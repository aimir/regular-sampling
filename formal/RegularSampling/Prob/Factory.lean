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

/-- The one-step law of `geometric`. -/
noncomputable def geomD (a : ℚ) : ℕ → ℕ ⊕ ℕ → ℝ≥0∞ := fun g x =>
  ((Rand.bind (bernoulli a) fun s => .pure (if s then .inr g else .inl (g + 1)) : Rand (ℕ ⊕ ℕ))).dist x

theorem geomD_eq (a : ℚ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (g : ℕ) (x : ℕ ⊕ ℕ) :
    geomD a g x = Sum.elim (fun m => if m = g + 1 then ENNReal.ofReal (1 - a) else 0)
      (fun n => if n = g then ENNReal.ofReal a else 0) x := by
  classical
  unfold geomD
  rw [dist_bind, tsum_bool, bernoulli_dist a h0 h1, bernoulli_dist a h0 h1]
  cases x with
  | inl m => by_cases hm : m = g + 1 <;> simp [dist_pure, hm, eq_comm]
  | inr n => by_cases hn : n = g <;> simp [dist_pure, hn, eq_comm]

/-! ### Skeleton leaves (milestone M2) -/

theorem geometric_dist (a : ℚ) (h0 : 0 < a) (h1 : a ≤ 1) (g : ℕ) (hg : 1 ≤ g) :
    (geometric a).dist g = ENNReal.ofReal ((1 - a) ^ (g - 1) * a) := by
  classical
  have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast h0.le
  have ha1 : (a : ℝ) ≤ 1 := by exact_mod_cast h1
  let V : ℕ → ℕ → ℝ≥0∞ := fun n t => if n ≤ t then ENNReal.ofReal ((1 - a) ^ (t - n) * a) else 0
  have hV : ∀ n t, V n t = stepOp (geomD a) V n t := by
    intro n t
    unfold stepOp
    rw [tsum_sum_type]
    simp only [geomD_eq a h0.le h1, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul]
    rw [tsum_eq_single (n + 1) (fun m hm => by simp [hm]), tsum_eq_single n (fun m hm => by simp [hm])]
    simp only [↓reduceIte, V]
    by_cases hnt : n = t
    · subst hnt; simp
    · by_cases hlt : n < t
      · have h1' : n + 1 ≤ t := hlt
        simp only [h1', ↓reduceIte, hlt.le, hnt, mul_zero, add_zero]
        rw [← ENNReal.ofReal_mul (by linarith)]
        congr 1
        rw [show t - n = (t - (n + 1)) + 1 by omega, pow_succ]; ring
      · have : ¬ n ≤ t := by omega
        have : ¬ n + 1 ≤ t := by omega
        simp [*]
  have hVle : ∀ n t, V n t ≤ 1 := by
    intro n t
    simp only [V]
    split_ifs
    · rename_i h
      have hp1 : (1 - (a : ℝ)) ^ (t - n) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have hp0 : 0 ≤ (1 - (a : ℝ)) ^ (t - n) := pow_nonneg (by linarith) _
      exact ENNReal.ofReal_le_one.2 (by nlinarith)
    · exact zero_le
  have hrun : ∀ n, runAux (geomD a) 1 n ≤ ENNReal.ofReal (1 - a) := by
    intro n
    simp only [runAux]
    rw [tsum_sum_type]
    simp only [geomD_eq a h0.le h1, Sum.elim_inl, Sum.elim_inr, mul_zero, tsum_zero, add_zero, mul_one]
    rw [tsum_eq_single (n + 1) (fun m hm => by simp [hm])]; simp
  have hq : ENNReal.ofReal (1 - a) < 1 := by
    rw [ENNReal.ofReal_lt_one]; have : (0 : ℝ) < a := by exact_mod_cast h0
    linarith
  have hterm : ⨅ N, runAux (geomD a) N 1 = 0 := iInf_runAux_eq_zero (geomD a) 1 _ hq hrun 1
  have key : iterLim (geomD a) 1 g = V 1 g :=
    le_antisymm (iterLim_le_of_super _ V (fun n t => (hV n t).ge) 1 g)
      (le_iterLim_of_sub _ V 1 ENNReal.one_ne_top hVle (fun n t => (hV n t).le) 1 hterm g)
  rw [geometric, dist_iter]
  exact key.trans (by simp [V, hg])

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
