/-
  Randomized programs with fair coins, declared deterministic work, and state-carrying loops, with their denotational
  semantics:
  * `Rand.dist P b`: the probability that `P` terminates with result `b` (a sub-probability distribution);
  * `Rand.cost e P`: the expected cost of `P`, where a coin costs 1 and `work c s` costs `c · (s + 1)^e`.
  The algorithm is written and analysed at this level. `Machine/Realize.lean` links it to the coin-machine semantics
  of the main statement.

  Programs are mathematical objects: they may branch on, and flip coins with, noncomputable real numbers. The
  implementation (milestone M5) realizes their output distributions, not their syntax.

  **Declared work.** `work c s` stands for `c` steps of deterministic computation on local data of `s` bits (for
  instance exact counting at a BASE node, or the arithmetic of Huber's factory on rationals that grow along the run).
  A coin-machine step on a state of length `ℓ` costs a polynomial in `ℓ`, whose degree depends on the implementation.
  So the implementation theorem holds for some exponent `e`, and the running-time theorem must hold for every `e`.
-/
import Mathlib

namespace RegularSampling

open scoped ENNReal

/-- Randomized programs: return a value, flip a fair coin, declare deterministic work (`work c s`: `c` steps on data of
`s` bits), sequence, or iterate a body from an initial state until it returns a result (`Sum.inr`) instead of a new
state (`Sum.inl`). -/
inductive Rand : Type → Type 1 where
  | pure {α : Type} : α → Rand α
  | coin : Rand Bool
  | work : ℕ → ℕ → Rand Unit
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

/-- Expected cost of the first `N` iterations, given the one-iteration law `D` and the one-iteration cost `K`. -/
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
  | _, .work _ _, _ => 1
  | _, .bind p k, b => ∑' a, dist p a * dist (k a) b
  | _, .iter s f, b => ⨆ N, iterDistAux (fun s x => dist (f s) x) N s b

/-- Expected cost with size exponent `e` (a value in `[0, ∞]`): a coin costs 1, and `work c s` costs `c · (s + 1)^e`. -/
noncomputable def cost (e : ℕ) : {α : Type} → Rand α → ℝ≥0∞
  | _, .pure _ => 0
  | _, .coin => 1
  | _, .work c s => (c * (s + 1) ^ e : ℕ)
  | _, .bind p k => cost e p + ∑' a, dist p a * cost e (k a)
  | _, .iter s f => ⨆ N, iterCostAux (fun s x => dist (f s) x) (fun s => cost e (f s)) N s

/-- Total termination probability. -/
noncomputable def mass {α : Type} (P : Rand α) : ℝ≥0∞ := ∑' b, P.dist b

instance : Monad Rand where
  pure := Rand.pure
  bind := Rand.bind

/-- Apply a function to the result. -/
def map {α β : Type} (f : α → β) (p : Rand α) : Rand β := .bind p fun a => .pure (f a)

/-- Repeat a body until it returns `some`. -/
def loop {α : Type} (p : Rand (Option α)) : Rand α :=
  .iter () fun _ => .bind p fun o => .pure (match o with | none => .inl () | some a => .inr a)

end Rand

end RegularSampling
