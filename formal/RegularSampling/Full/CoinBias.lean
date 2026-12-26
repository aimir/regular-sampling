/-
  M5, formula nodes: the coins' biases from the machine's fractions.

  * `Fp_pos`: `F_p > 0` at a tame sequence on `m ≥ 7` vertices (every factor of `Fp_real` is positive).
  * `lerr_coin`: the bias `a / (b (g c k) B)` moves by at most the sum of the log-errors of `a`, `b`, `c` (`g, k, B`
    exact).
  * `lerr_budget`: two `F_p` errors `2^{−p}` and the proposal's error `2k · 2 · 2^{−(p+L)}` with `4k ≤ 2^L` stay below
    `2^{−(p−2)}`; at `p = j + 5` this is the `2^{−(j+3)}` of the rounding.
-/
import RegularSampling.Full.CoinRound
import RegularSampling.Analysis.FpApx

namespace RegularSampling

namespace Num

open Finset IM

/-- **`F_p` is positive** at a tame sequence. -/
theorem Fp_pos {m : ℕ} (hm : 7 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) (ℓ₀ r₀ : ℕ) :
    0 < (formulaF (completeHost m) y (betaStar y) ℓ₀ r₀).re := by
  rw [Fp_real hm ht]
  have hdet : 0 < (Qw (completeHost m) (betaStar y)).det :=
    (MainAux.Qw_posDef _ _ hm (completeHost_nearComplete 2)).det_pos
  have hM0 : 0 < bigM (completeHost m) y (betaStar y) := by
    unfold bigM; exact mul_pos (prod_pos fun p _ => by positivity) (Real.exp_pos _)
  have hS0 : 0 < Real.sqrt ((Qw (completeHost m) (betaStar y)).det * (2 * Real.pi) ^ m) :=
    Real.sqrt_pos.2 (by positivity)
  positivity

/-- **The coin's log-error** from its three approximated factors. -/
theorem lerr_coin {a a' b b' c c' g k B : ℝ} (ha : 0 < a) (ha' : 0 < a') (hb : 0 < b) (hb' : 0 < b') (hc : 0 < c)
    (hc' : 0 < c') (hg : 0 < g) (hk : 0 < k) (hB : 0 < B) :
    lerr (a / (b * (g * c * k) * B)) (a' / (b' * (g * c' * k) * B)) ≤ lerr a a' + lerr b b' + lerr c c' := by
  unfold lerr
  rw [Real.log_div ha.ne' (by positivity), Real.log_div ha'.ne' (by positivity),
    Real.log_mul (by positivity) hB.ne', Real.log_mul (by positivity) hB.ne', Real.log_mul hb.ne' (by positivity),
    Real.log_mul hb'.ne' (by positivity), Real.log_mul (by positivity) hk.ne', Real.log_mul (by positivity) hk.ne',
    Real.log_mul hg.ne' hc.ne', Real.log_mul hg.ne' hc'.ne']
  have e : Real.log a - (Real.log b + (Real.log g + Real.log c + Real.log k) + Real.log B) -
      (Real.log a' - (Real.log b' + (Real.log g + Real.log c' + Real.log k) + Real.log B)) =
      (Real.log a - Real.log a') - (Real.log b - Real.log b') - (Real.log c - Real.log c') := by ring
  rw [e]
  calc |(Real.log a - Real.log a') - (Real.log b - Real.log b') - (Real.log c - Real.log c')|
      ≤ |(Real.log a - Real.log a') - (Real.log b - Real.log b')| + |Real.log c - Real.log c'| := abs_sub _ _
    _ ≤ |Real.log a - Real.log a'| + |Real.log b - Real.log b'| + |Real.log c - Real.log c'| := by
        gcongr; exact abs_sub _ _

/-- An exact factor does not change the log-error. -/
theorem lerr_scale {a a' g k : ℝ} (ha : 0 < a) (ha' : 0 < a') (hg : 0 < g) (hk : 0 < k) :
    lerr (g * a * k) (g * a' * k) = lerr a a' := by
  unfold lerr
  rw [Real.log_mul (by positivity) hk.ne', Real.log_mul (by positivity) hk.ne', Real.log_mul hg.ne' ha.ne',
    Real.log_mul hg.ne' ha'.ne']
  ring_nf

/-- **The error budget**: `2 · 2^{−p} + 2k · (2 · 2^{−(p+L)}) ≤ 2^{−(p−2)}` when `4k ≤ 2^L`. -/
theorem lerr_budget (j k L : ℕ) (hk : 4 * k ≤ 2 ^ L) :
    (1 / 2 : ℝ) ^ (j + 5) + (1 / 2) ^ (j + 5) + 2 * k * (2 * (1 / 2) ^ (j + 5 + L)) ≤ (1 / 2) ^ (j + 3) := by
  have hk' : (4 * k : ℝ) ≤ 2 ^ L := by exact_mod_cast hk
  have e1 : (1 / 2 : ℝ) ^ (j + 5 + L) * 2 ^ L = (1 / 2) ^ (j + 5) := by
    rw [pow_add, mul_assoc, ← mul_pow]; norm_num
  have e2 : (1 / 2 : ℝ) ^ (j + 5) = (1 / 2) ^ (j + 3) / 4 := by rw [pow_add]; norm_num; ring
  have hp : (0 : ℝ) ≤ (1 / 2) ^ (j + 5 + L) := by positivity
  have h3 : 2 * k * (2 * (1 / 2 : ℝ) ^ (j + 5 + L)) ≤ (1 / 2) ^ (j + 5) := by
    calc 2 * k * (2 * (1 / 2 : ℝ) ^ (j + 5 + L)) = (4 * k) * (1 / 2) ^ (j + 5 + L) := by ring
      _ ≤ 2 ^ L * (1 / 2) ^ (j + 5 + L) := by gcongr
      _ = (1 / 2) ^ (j + 5) := by rw [mul_comm]; exact e1
  have hq : (0 : ℝ) ≤ (1 / 2) ^ (j + 3) := by positivity
  rw [e2] at h3 ⊢
  linarith

end Num

end RegularSampling
