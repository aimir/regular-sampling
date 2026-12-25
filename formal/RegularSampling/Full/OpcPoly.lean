/-
  M5: the machine's per-operation cost `opc k` and its ingredients as polynomials over `ℕ`.
-/
import RegularSampling.Machine.RM.NAssemble
import RegularSampling.Machine.RM.NBridge

namespace RegularSampling

namespace FullParams

open RM Polynomial

/-- `skW` as a polynomial. -/
noncomputable def skWP : Polynomial ℕ := (X + 1) + 4 * (X + 2) ^ 2

theorem skWP_eval (W : ℕ) : skWP.eval W = skW W := by simp [skWP, skW]

/-- `RM.U` as a polynomial. -/
noncomputable def UP : Polynomial ℕ := 4 * skWP.comp (2 * X + 4)

theorem UP_eval (T : ℕ) : UP.eval T = RM.U T := by simp [UP, RM.U, skWP_eval]

/-- `W` as a polynomial. -/
noncomputable def WP : Polynomial ℕ := 40 * (X + 1) * UP.comp (41 * (X + 1))

theorem WP_eval (V : ℕ) : WP.eval V = W V := by simp [WP, W, UP_eval]

/-- `nA (k + 1)` as a polynomial. -/
noncomputable def nAP (k : ℕ) : Polynomial ℕ := (X + C (30 * (k + 4) + 2)) ^ 12

theorem nAP_eval (k B : ℕ) : (nAP k).eval B = nA (k + 1) B := by
  simp only [nAP, eval_pow, eval_add, eval_X, eval_C, nA]; ring_nf

/-- `opc k` as a polynomial. -/
noncomputable def opcP (k : ℕ) : Polynomial ℕ :=
  nAP k * (C (k + 1) * (X + 1) + 1) ^ 2 * WP.comp (nAP k * (C (k + 1) * (X + 1) + 1))

theorem opcP_eval (k B : ℕ) : (opcP k).eval B = opc k B := by
  simp only [opcP, opc, nK, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_one, eval_comp, nAP_eval, WP_eval]

theorem opc_mono {k B B' : ℕ} (h : B ≤ B') : opc k B ≤ opc k B' :=
  nK_mono (nA_le_of h) (Nat.mul_le_mul_left _ (by omega))

/-- Polynomials over `ℕ` are monotone. -/
theorem natPoly_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial m c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h m)

end FullParams

end RegularSampling
