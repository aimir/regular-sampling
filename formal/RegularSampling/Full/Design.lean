/-
  The design constants of SAR-FULL (full_proof.md V.1 (1)–(2)) and the threshold predicates on the later constants,
  shared by the leaves of `Full/Split.lean` and their proofs.
-/
import RegularSampling.Full.Algorithm

namespace RegularSampling

open scoped ENNReal

namespace FullParams

/-! ### Design constants (V.1 (1)–(2)) -/

/-- TAME-λ's constant `C₁ = log(K′/ε′) + log(1/ε′) + 2` at `(ε′, K′) = (ε/4, 4K)` (II.4). Formula nodes and their
children are `(2C₁ + 2)`-tame. -/
noncomputable def tameC1 (ε K : ℚ) : ℝ := Real.log (16 * K / ε) + Real.log (4 / ε) + 2

/-- **Design constraints (V.1 (1)–(2)).** Bands `0 < ε ≤ 1/8` and `K ≥ 2`. The Z2 thresholds are
`(η_Z, δ_Z) = (η_T/2, δ_T/2)`, where `(η_T, δ_T)` satisfy TAME-λ's conditions at `(ε′, K′) = (ε/4, 4K)`:
`δ_T ≤ ε′/8`, `η_T ≤ 1/4` and `ζ · 2¹⁰ e^{10C₁+10} < 1` with `ζ = 2η_T + 2δ_T + 3δ_T e^{2C₁}`. The hand-off scale is
`B > 0`. -/
structure Design (ε K ηZ δZ B : ℚ) : Prop where
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 8
  K_ge : 2 ≤ K
  ηZ_pos : 0 < ηZ
  δZ_pos : 0 < δZ
  ηT_le : 2 * ηZ ≤ 1 / 4
  δT_le : 2 * δZ ≤ ε / 32
  zeta : (((4 * ηZ + 4 * δZ : ℚ) : ℝ) + 6 * (δZ : ℝ) * Real.exp (2 * tameC1 ε K)) * 2 ^ 10 *
    Real.exp (10 * tameC1 ε K + 10) < 1
  B_pos : 0 < B

/-- `Θ` has the given design constants and fallback split `C_*`. -/
def HasDesign (Θ : FullParams) (ε K ηZ δZ B Cstar : ℚ) : Prop :=
  Θ.ε = ε ∧ Θ.K = K ∧ Θ.ηZ = ηZ ∧ Θ.δZ = δZ ∧ Θ.B = B ∧ Θ.Cstar = Cstar

/-- `Θ`'s literature constants and BASE cutoff are at least the given thresholds, `Γ ≥ 3`, and `2 c_p ≤ m₁³`. -/
def Above (Θ : FullParams) (cp Bstar Cenv : ℚ) (m₁ : ℕ) : Prop :=
  cp ≤ Θ.cp ∧ Bstar ≤ Θ.Bstar ∧ Cenv ≤ Θ.Cenv ∧ 3 ≤ Θ.Γ ∧ m₁ ≤ Θ.m₁ ∧ 2 * Θ.cp ≤ (Θ.m₁ : ℚ) ^ 3

/-! ### A design choice -/

/-- **Design constants exist:** `ε = 1/8`, `K = 2`, `η_Z = δ_Z = 10⁻⁸⁰`, `B = 1`. Here `C₁ = log 256 + log 32 + 2`,
so `e^{C₁} = 8192 e²`. -/
theorem exists_design : ∃ ε K ηZ δZ B : ℚ, Design ε K ηZ δZ B := by
  refine ⟨1 / 8, 2, 1 / 10 ^ 80, 1 / 10 ^ 80, 1, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, by norm_num⟩⟩
  have hX : Real.exp (tameC1 (1 / 8) 2) = 8192 * Real.exp 1 ^ 2 := by
    have h1 : tameC1 (1 / 8) 2 = Real.log 256 + Real.log 32 + 2 := by unfold tameC1; norm_num
    rw [h1, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num), Real.exp_one_pow]
    norm_num
  have hE : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hE0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2 : Real.exp (2 * tameC1 (1 / 8) 2) = (8192 * Real.exp 1 ^ 2) ^ 2 := by
    rw [← hX, ← Real.exp_natCast_mul]; norm_num
  have h10 : Real.exp (10 * tameC1 (1 / 8) 2 + 10) = (8192 * Real.exp 1 ^ 2) ^ 10 * Real.exp 1 ^ 10 := by
    rw [Real.exp_add, ← hX, ← Real.exp_natCast_mul, Real.exp_one_pow]; norm_num
  rw [h2, h10]
  calc (((4 * (1 / 10 ^ 80) + 4 * (1 / 10 ^ 80) : ℚ) : ℝ) + 6 * ((1 / 10 ^ 80 : ℚ) : ℝ) *
        (8192 * Real.exp 1 ^ 2) ^ 2) * 2 ^ 10 * ((8192 * Real.exp 1 ^ 2) ^ 10 * Real.exp 1 ^ 10)
      ≤ (((4 * (1 / 10 ^ 80) + 4 * (1 / 10 ^ 80) : ℚ) : ℝ) + 6 * ((1 / 10 ^ 80 : ℚ) : ℝ) *
        (8192 * 3 ^ 2) ^ 2) * 2 ^ 10 * ((8192 * 3 ^ 2) ^ 10 * 3 ^ 10) := by gcongr
    _ < 1 := by norm_num

end FullParams

end RegularSampling
