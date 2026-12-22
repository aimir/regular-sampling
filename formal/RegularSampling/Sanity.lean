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

/-- The machine that halts after one step and outputs the empty graph on 0 vertices. It takes exactly one step, from
the initial state `[false]` of length 1, so its expected running time is `c 1`. This checks the definition of
`expectedCost` on the simplest case. -/
def haltNow : CoinMachine := ⟨fun _ => [true]⟩

theorem haltNow_run (ω : ℕ → Bool) : ∀ t, haltNow.run [] ω (t + 1) = [true]
  | 0 => by simp [CoinMachine.run, haltNow, halted]
  | t + 1 => by rw [CoinMachine.run, haltNow_run ω t]; simp [halted]

example (c : ℕ → ℕ) : haltNow.expectedCost [] c = c 1 := by
  rw [CoinMachine.expectedCost, tsum_eq_single 0]
  · simp [CoinMachine.after, CoinMachine.run, halted]
  · intro t ht
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    simp [CoinMachine.after, haltNow_run, halted]

/-- `haltNow` outputs the (unique) graph on 0 vertices with probability exactly 1: a check of `outputProb`. -/
example (A : Fin 0 → Fin 0 → Bool) : haltNow.outputProb [] 0 A = 1 := by
  have hA : ∀ s, outAdj 0 s = A := fun s => funext fun i => i.elim0
  apply le_antisymm
  · refine iSup_le fun t => ?_
    simp only [CoinMachine.probBy, hA, and_true]
    refine ENNReal.div_le_of_le_mul ?_
    have h := Finset.card_filter_le (Finset.univ : Finset (Fin t → Bool))
      (fun r => halted (haltNow.after [] r) = true)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    simpa using (Nat.cast_le (α := ℝ≥0∞)).2 h
  · refine le_iSup_of_le 1 ?_
    simp only [CoinMachine.probBy, CoinMachine.after, haltNow_run, halted, hA]
    simp only [List.headD, and_true, Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, pow_one, Nat.cast_ofNat]
    exact (ENNReal.div_self (by norm_num) (by norm_num)).ge

/-- Clauses 2 and 3 of the main theorem (equal probabilities, total probability 1) give exact uniformity: every d-regular graph has probability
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
