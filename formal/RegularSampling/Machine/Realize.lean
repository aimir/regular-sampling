/-
  The bridge between the coin-machine semantics of the main statement and the denotational semantics of `Rand`.
-/
import RegularSampling.Statement
import RegularSampling.Prob.Rand

namespace RegularSampling

open scoped ENNReal

/-- `M` realizes the program `P` on input `x` (outputs being adjacency matrices on `Fin n`) if its output
probabilities are those of `P` and its expected number of steps is at most the expected number of coins of `P`
plus one. (Each machine step consumes one coin and does a bounded amount of deterministic work in between.) -/
def Realizes (M : CoinMachine) (x : Bits) (n : ℕ) (P : Rand (Fin n → Fin n → Bool)) : Prop :=
  (∀ A, M.outputProb x n A = P.dist A) ∧ M.expectedSteps x ≤ P.cost + 1

end RegularSampling
