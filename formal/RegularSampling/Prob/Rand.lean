/-
  Randomized programs with fair coins and state-carrying loops, with their denotational semantics:
  * `Rand.dist P b`: the probability that `P` terminates with result `b` (a sub-probability distribution);
  * `Rand.cost P`: the expected number of fair coins `P` flips.
  The algorithm is written and analysed at this level. `Machine/Realize.lean` links it to the coin-machine semantics
  of the main statement.
-/
import Mathlib

namespace RegularSampling

open scoped ENNReal

/-- Randomized programs: return a value, flip a fair coin, sequence, or iterate a body from an initial state until it
returns a result (`Sum.inr`) instead of a new state (`Sum.inl`). -/
inductive Rand : Type → Type 1 where
  | pure {α : Type} : α → Rand α
  | coin : Rand Bool
  | bind {α β : Type} : Rand α → (α → Rand β) → Rand β
  | iter {σ α : Type} : σ → (σ → Rand (σ ⊕ α)) → Rand α

namespace Rand

open Classical in
/-- Probability of terminating with result `b` within `N` iterations, given the one-iteration law `D`. -/
noncomputable def iterDistAux {σ α : Type} (D : σ → σ ⊕ α → ℝ≥0∞) : ℕ → σ → α → ℝ≥0∞
  | 0, _, _ => 0
  | N + 1, s, b => ∑' x, D s x * (match x with
      | .inl s' => iterDistAux D N s' b
      | .inr a => if a = b then 1 else 0)

/-- Expected number of coins flipped during the first `N` iterations, given the one-iteration law `D` and the
one-iteration cost `K`. -/
noncomputable def iterCostAux {σ α : Type} (D : σ → σ ⊕ α → ℝ≥0∞) (K : σ → ℝ≥0∞) : ℕ → σ → ℝ≥0∞
  | 0, _ => 0
  | N + 1, s => K s + ∑' x, D s x * (match x with
      | .inl s' => iterCostAux D K N s'
      | .inr _ => 0)

open Classical in
/-- Denotation: `dist P b` is the probability that `P` terminates with result `b`. An iteration terminates with
result `b` with probability equal to the limit (supremum) of the probabilities of doing so within `N` iterations. -/
noncomputable def dist : {α : Type} → Rand α → α → ℝ≥0∞
  | _, .pure a, b => if a = b then 1 else 0
  | _, .coin, _ => 2⁻¹
  | _, .bind p k, b => ∑' a, dist p a * dist (k a) b
  | _, .iter s f, b => ⨆ N, iterDistAux (fun s x => dist (f s) x) N s b

/-- Expected number of coins flipped (a value in `[0, ∞]`). -/
noncomputable def cost : {α : Type} → Rand α → ℝ≥0∞
  | _, .pure _ => 0
  | _, .coin => 1
  | _, .bind p k => cost p + ∑' a, dist p a * cost (k a)
  | _, .iter s f => ⨆ N, iterCostAux (fun s x => dist (f s) x) (fun s => cost (f s)) N s

/-- Total termination probability. -/
noncomputable def mass {α : Type} (P : Rand α) : ℝ≥0∞ := ∑' b, P.dist b

instance : Monad Rand where
  pure := Rand.pure
  bind := Rand.bind

/-- Repeat a body until it returns `some`. -/
def loop {α : Type} (p : Rand (Option α)) : Rand α :=
  .iter () fun _ => .bind p fun o => .pure (match o with | none => .inl () | some a => .inr a)

end Rand

end RegularSampling
