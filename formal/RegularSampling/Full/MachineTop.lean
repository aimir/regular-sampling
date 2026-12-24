/-
  M5, top level: the coin machine of SAR-FULL from a value-stack (VM) program.

  `vm_sampler` is the remaining implementation leaf: for supported parameters, one VM program that, started from the
  input item `inItem (inputCode n d)`, simulates `Θ.sampler n d` (the top item of its result, read as an adjacency
  matrix, has the sampler's law) with polynomial overhead and polynomially bounded results. `exists_machine'` derives
  the coin machine from it with `RM.vm_machine` (input and output phases, compilation, Turing-machine bound). Its
  overhead is polynomial in the input length `n + d`.
-/
import RegularSampling.Full.Leaves
import RegularSampling.Machine.RM.NAssemble

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM Polynomial

/-- **The VM sampler** (M5.5): for supported parameters, a program over `k + 1` natural-number variables that,
started from the input number in variable 0, simulates SAR-FULL (variable 0 at exit holds the adjacency matrix),
with polynomial overhead (in `n + d`) and polynomially bounded results. -/
theorem vm_sampler : ∃ e : ℕ, ∀ Θ : FullParams, Θ.Supported → ∃ (k : ℕ) (B : NCode (k + 1)) (K V : Polynomial ℕ),
    ∀ n d, (regAdj n d).Nonempty →
      Sim (B.aden (nInit k (bitsVal (inputCode n d)))) (outN n) (Θ.sampler n d) ((K.eval (n + d) : ℕ) : ℝ≥0∞) e ∧
      ∀ ν, (B.aden (nInit k (bitsVal (inputCode n d)))).dist ν ≠ 0 → nsz ν ≤ V.eval (n + d) := by
  sorry

/-! ### The phase costs as polynomials -/

/-- `skW` as a polynomial. -/
noncomputable def skWP : Polynomial ℕ := (X + 1) + 4 * (X + 2) ^ 2

theorem skWP_eval (W : ℕ) : skWP.eval W = skW W := by simp [skWP, skW]

/-- `RM.U` as a polynomial. -/
noncomputable def UP : Polynomial ℕ := 4 * skWP.comp (2 * X + 4)

theorem UP_eval (T : ℕ) : UP.eval T = RM.U T := by simp [UP, RM.U, skWP_eval]

/-- `Kin` as a polynomial. -/
noncomputable def KinP : Polynomial ℕ :=
  4 * (X + 1) ^ 2 + (2 * X + 1) * (4 * skWP.comp (2 * X + 2)) + skWP.comp (2 * X) + (5 * X + 1) * UP.comp (6 * X + 2)

theorem KinP_eval (m : ℕ) : KinP.eval m = Kin m := by simp [KinP, Kin, skWP_eval, UP_eval]

/-- `Kfin` as a polynomial. -/
noncomputable def KfinP : Polynomial ℕ :=
  (5 * X + 1) * UP.comp (6 * X + 1) + (2 * (12 * X + 2) + 1) * (4 * skWP.comp (12 * X + 3))

theorem KfinP_eval (m : ℕ) : KfinP.eval m = Kfin m := by simp [KfinP, Kfin, skWP_eval, UP_eval]

/-- `Lfin` as a polynomial. -/
noncomputable def LfinP : Polynomial ℕ := 12 * X + 2

theorem LfinP_eval (m : ℕ) : LfinP.eval m = Lfin m := by simp [LfinP, Lfin]

/-- `W` as a polynomial. -/
noncomputable def WP : Polynomial ℕ := 40 * (X + 1) * UP.comp (41 * (X + 1))

theorem WP_eval (V : ℕ) : WP.eval V = W V := by simp [WP, W, UP_eval]

/-- `Kprep k` as a polynomial. -/
noncomputable def KprepP (k : ℕ) : Polynomial ℕ := C (k + 3) * WP.comp (C (spB (prepL k)) * (X + 3))

theorem KprepP_eval (k m : ℕ) : (KprepP k).eval m = Kprep k m := by simp [KprepP, Kprep, WP_eval]

theorem length_inputCode (n d : ℕ) : (inputCode n d).length = n + d + 1 := by
  simp [inputCode]; ring

/-- **Implementation**, with overhead polynomial in the input length: one coin machine per supported parameter
choice, with a polynomial-time transition map, realizing SAR-FULL's output distribution. -/
theorem exists_machine' : ∃ e : ℕ, ∀ Θ : FullParams, Θ.Supported → ∃ (M : CoinMachine) (T S k : Polynomial ℕ),
    Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength M.step encBits encBits
      (fun ℓ => T.eval ℓ) (fun ℓ => S.eval ℓ) ∧
    ∀ n d, (regAdj n d).Nonempty →
      Realizes M (inputCode n d) n (Θ.sampler n d) (fun ℓ => T.eval (ℓ + 1) + 1) e
        ((k.eval (n + d) : ℕ) : ℝ≥0∞) := by
  obtain ⟨e, hvm⟩ := vm_sampler
  refine ⟨e, fun Θ hΘ => ?_⟩
  obtain ⟨k, B, K, V, hB⟩ := hvm Θ hΘ
  obtain ⟨M, T, κ, hT, hM⟩ := vm_machineN B
  set Q : Polynomial ℕ := X + 2 + KinP.comp (X + 1) + (KprepP k).comp (X + 1) + KfinP.comp V + LfinP.comp V + 1
  refine ⟨M, T, 0, Polynomial.C κ * (Q + K), hT, fun n d hne => ?_⟩
  obtain ⟨hsim, hsize⟩ := hB n d hne
  have h := hM (inputCode n d) n (Θ.sampler n d) _ e (V.eval (n + d)) (fun b => marker_inputCode b n d) hsim hsize
  have hk : ((((Polynomial.C κ * (Q + K)).eval (n + d)) : ℕ) : ℝ≥0∞) =
      κ * ((((inputCode n d).length + 1 + Kin (inputCode n d).length + Kprep k (inputCode n d).length +
        Kfin (V.eval (n + d)) + Lfin (V.eval (n + d)) + 1 : ℕ) : ℝ≥0∞) + ((K.eval (n + d) : ℕ) : ℝ≥0∞)) := by
    simp only [Q, eval_mul, eval_C, eval_add, eval_comp, eval_X, eval_one, eval_ofNat, KinP_eval, KfinP_eval,
      LfinP_eval, KprepP_eval, length_inputCode]
    push_cast; ring
  rw [hk]
  exact h

end FullParams

end RegularSampling
