/-
  The bridge between the coin-machine semantics of the main statement and the denotational semantics of `Rand`.
-/
import RegularSampling.Statement
import RegularSampling.Prob.Rand

namespace RegularSampling

open scoped ENNReal

/-- `M` realizes the program `P` on input `x` (outputs being adjacency matrices on `Fin n`) at overhead `K` for the
step cost `c`, if its output probabilities are those of `P` and its expected running time is at most `K` times the
expected number of coins of `P` plus one. `K` absorbs the deterministic work between coins, which depends on the
sizes of the values the program holds; for programs whose values can grow (Huber's factory), proving such a bound
needs the growth to be rare. -/
def Realizes (M : CoinMachine) (x : Bits) (n : ℕ) (P : Rand (Fin n → Fin n → Bool)) (c : ℕ → ℕ) (K : ℝ≥0∞) :
    Prop :=
  (∀ A, M.outputProb x n A = P.dist A) ∧ M.expectedCost x c ≤ K * (P.cost + 1)

end RegularSampling
