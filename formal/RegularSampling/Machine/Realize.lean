/-
  The bridge between the coin-machine semantics of the main statement and the denotational semantics of `Rand`.
-/
import RegularSampling.Statement
import RegularSampling.Prob.Rand

namespace RegularSampling

open scoped ENNReal

/-- `M` realizes the program `P` on input `x` (outputs being adjacency matrices on `Fin n`) at overhead `K`, for the
machine step cost `c` and the program size exponent `e`: its output probabilities are those of `P`, and its expected
running time is at most `K` times the expected cost of `P` plus one. Each coin of `P` and each unit of its declared
work (`Rand.work`) is matched by machine steps whose cost is at most `K` times the declared cost. -/
def Realizes (M : CoinMachine) (x : Bits) (n : ℕ) (P : Rand (Fin n → Fin n → Bool)) (c : ℕ → ℕ) (e : ℕ)
    (K : ℝ≥0∞) : Prop :=
  (∀ A, M.outputProb x n A = P.dist A) ∧ M.expectedCost x c ≤ K * (P.cost e + 1)

end RegularSampling
