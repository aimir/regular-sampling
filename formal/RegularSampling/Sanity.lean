/-
  Sanity checks for Statement.lean (not part of the statement). They run in seconds.
-/
import RegularSampling.Statement

namespace RegularSampling

open scoped ENNReal

instance (n d : ℕ) : DecidablePred (IsRegAdj n d) := fun A => by
  unfold IsRegAdj; infer_instance

/-- Number of labelled d-regular graphs on 4 vertices, computed through `IsRegAdj`. The known values are 1-regular: 3,
2-regular: 3 (the three 4-cycles), 3-regular: 1 (K₄). -/
def countReg4 (d : ℕ) : ℕ := (Finset.univ.filter (IsRegAdj 4 d)).card

/-- info: [1, 3, 3, 1, 0] -/
#guard_msgs in
#eval [0, 1, 2, 3, 4].map countReg4

/-- The machine that halts at once and outputs the empty graph on 0 vertices. Its halting time is 0, so its expected
number of steps is 0. This checks the tail-sum definition of `expectedSteps` on the simplest case. -/
def haltNow : CoinMachine := ⟨fun _ => [true], fun s => s⟩

theorem haltNow_run (ω : ℕ → Bool) : ∀ t, haltNow.run [] ω t = [true]
  | 0 => rfl
  | t + 1 => by simp [CoinMachine.run, haltNow_run ω t, halted]

example : haltNow.expectedSteps [] = 0 := by
  simp [CoinMachine.expectedSteps, CoinMachine.after, haltNow_run, halted]

/-- `haltNow` outputs the (unique) graph on 0 vertices with probability exactly 1: a check of `outputProb`. -/
example (A : Fin 0 → Fin 0 → Bool) : haltNow.outputProb [] 0 A = 1 := by
  have hA : ∀ s, outAdj 0 s = A := fun s => funext fun i => i.elim0
  simp only [CoinMachine.outputProb, CoinMachine.probBy, CoinMachine.after, haltNow_run, halted, hA]
  simp [ENNReal.div_self]

/-- Clauses 3 and 4 of the main theorem (equal probabilities, total probability 1) give exact uniformity: every d-regular graph has probability
`1 / #(d-regular graphs)`. This is the form of the earlier draft. -/
theorem uniform_of_main {α : Type*} (s : Finset α) (f : α → ℝ≥0∞)
    (heq : ∀ A ∈ s, ∀ B ∈ s, f A = f B) (hsum : ∑ A ∈ s, f A = 1) :
    ∀ A ∈ s, f A = (s.card : ℝ≥0∞)⁻¹ := by
  intro A hA
  have hconst : ∑ B ∈ s, f B = ∑ _B ∈ s, f A := Finset.sum_congr rfl fun B hB => heq B hB A hA
  have h1 : (s.card : ℝ≥0∞) * f A = 1 := by
    rw [← hsum, hconst, Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at h1)

end RegularSampling
