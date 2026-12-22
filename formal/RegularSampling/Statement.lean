/-
  Main statement to be formalised: an exactly uniform sampler for labelled d-regular graphs on n vertices,
  for every 1 ≤ d ≤ n - 1 with nd even, in expected polynomial time in n, using fair coins.

  Typechecks against Mathlib v4.37.1 (Lean 4.37.1); the only `sorry` is the proof. Sanity checks of the
  definitions are in RegularSampling/Sanity.lean.

  Model of computation (see formal/STATEMENT.md for the rationale):
  * A randomized algorithm is a `CoinMachine`: a deterministic initial-state map and a deterministic transition map,
    both on bit strings. Each transition is fed one fresh fair coin (it may ignore it).
  * Both maps must be polynomial-time computable in Mathlib's sense (`Turing.TM2ComputableInPolyTime`, multi-stack
    Turing machines).
  * The state length must stay below a polynomial q(n), and the expected number of transitions below a polynomial r(n).
    Together these bound the expected number of Turing-machine steps by a polynomial in n.
  * The input is (n, d) in unary, so "polynomial time" means polynomial in n.
  * Probabilities are defined by counting coin strings, with no measure theory: an event decided within the first t
    steps has probability #{good r ∈ {0,1}^t} / 2^t.
-/
import Mathlib

namespace RegularSampling

open scoped ENNReal

/-- Inputs, states and outputs are bit strings. -/
abbrev Bits := List Bool

/-- Bit strings are encoded by themselves, over the alphabet `Bool`. -/
def encBits : Bits → List Bool := id

/-- A Las Vegas algorithm driven by fair coins. `init` maps the input to the initial state. `step` maps
`coin :: state` to the next state. The first bit of a state is the halting flag. Once it is set, the state is
frozen, and the output is read off the state. -/
structure CoinMachine where
  init : Bits → Bits
  step : Bits → Bits

/-- The halting flag of a state. -/
def halted (s : Bits) : Bool := s.headD false

/-- The state after `t` steps on input `x` with coin sequence `ω`. A halted state is never changed. -/
def CoinMachine.run (M : CoinMachine) (x : Bits) (ω : ℕ → Bool) : ℕ → Bits
  | 0 => M.init x
  | t + 1 =>
    let s := CoinMachine.run M x ω t
    if halted s then s else M.step (ω t :: s)

/-- Extends a finite coin string arbitrarily. The first `t` steps only read the first `t` coins. -/
def extend {t : ℕ} (r : Fin t → Bool) : ℕ → Bool :=
  fun i => if h : i < t then r ⟨i, h⟩ else false

/-- The state after `t` steps when the first `t` coins are `r`. -/
def CoinMachine.after (M : CoinMachine) (x : Bits) {t : ℕ} (r : Fin t → Bool) : Bits :=
  M.run x (extend r) t

open Classical in
/-- Probability that the machine has halted within `t` steps in a state satisfying `P`. -/
noncomputable def CoinMachine.probBy (M : CoinMachine) (x : Bits) (t : ℕ) (P : Bits → Prop) : ℝ≥0∞ :=
  ((Finset.univ.filter (fun r : Fin t → Bool => halted (M.after x r) = true ∧ P (M.after x r))).card : ℝ≥0∞)
    / 2 ^ t

/-- Output convention: a halted state `s` encodes the adjacency matrix of a graph on `Fin n` in positions
`1, …, n²` (row-major). -/
def outAdj (n : ℕ) (s : Bits) : Fin n → Fin n → Bool :=
  fun i j => s.getD (1 + i.val * n + j.val) false

/-- Probability that the machine halts with output adjacency matrix `A`. The events grow with `t`, because
halted states are frozen, so the supremum is the limit. -/
noncomputable def CoinMachine.outputProb (M : CoinMachine) (x : Bits) (n : ℕ)
    (A : Fin n → Fin n → Bool) : ℝ≥0∞ :=
  ⨆ t, M.probBy x t (fun s => outAdj n s = A)

open Classical in
/-- Expected number of steps, E[T] = Σ_t P(T > t), where T is the halting time. -/
noncomputable def CoinMachine.expectedSteps (M : CoinMachine) (x : Bits) : ℝ≥0∞ :=
  ∑' t, ((Finset.univ.filter (fun r : Fin t → Bool => halted (M.after x r) = false)).card : ℝ≥0∞) / 2 ^ t

/-- Unary encoding of the input `(n, d)`. -/
def inputCode (n d : ℕ) : Bits :=
  List.replicate n true ++ false :: List.replicate d true

/-- `A` is the adjacency matrix of a simple d-regular graph on the labelled vertex set `Fin n`: symmetric, no
loops, every row has exactly `d` ones. -/
def IsRegAdj (n d : ℕ) (A : Fin n → Fin n → Bool) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i, A i i = false) ∧
    ∀ i, (Finset.univ.filter (fun j => A i j = true)).card = d

open Classical in
/-- The finite set of all such adjacency matrices, i.e. all labelled d-regular graphs on `n` vertices. -/
noncomputable def regAdj (n d : ℕ) : Finset (Fin n → Fin n → Bool) :=
  Finset.univ.filter (IsRegAdj n d)

/-- **Main theorem (to be proved).** There is one fair-coin machine `M` with polynomial-time `init` and `step`,
together with polynomials `q` and `r`, such that for **all** `n` and `d` (input length `n + d + 1`):
1. the state never exceeds `q(n + d)` bits;
2. the expected number of steps is at most `r(n + d)`;
3. any two labelled d-regular graphs on `n` vertices are output with the same probability;
4. if some d-regular graph on `n` vertices exists, then `M` outputs a d-regular graph with probability 1.
When no d-regular graph exists (d ≥ n, or n * d odd), 3 and 4 hold trivially. Together, 3 and 4 say that the output is
exactly uniform over labelled d-regular graphs whenever there are any (see `Sanity.uniform_of_main`). -/
theorem exists_exact_poly_time_regular_sampler :
    ∃ M : CoinMachine,
      Nonempty (Turing.TM2ComputableInPolyTime encBits encBits M.init) ∧
      Nonempty (Turing.TM2ComputableInPolyTime encBits encBits M.step) ∧
      ∃ q r : Polynomial ℕ, ∀ n d : ℕ,
        (∀ (ω : ℕ → Bool) (t : ℕ), (M.run (inputCode n d) ω t).length ≤ q.eval (n + d)) ∧
        M.expectedSteps (inputCode n d) ≤ ((r.eval (n + d) : ℕ) : ℝ≥0∞) ∧
        (∀ A ∈ regAdj n d, ∀ B ∈ regAdj n d,
          M.outputProb (inputCode n d) n A = M.outputProb (inputCode n d) n B) ∧
        ((regAdj n d).Nonempty → ∑ A ∈ regAdj n d, M.outputProb (inputCode n d) n A = 1) := by
  sorry

end RegularSampling
