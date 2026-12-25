/-
  Certified numerics: `π`, square roots and `exp` of rationals.

  * `piApx N = 16 S₅ − 4 S₂₃₉` (Machin's formula, Mathlib's `four_mul_arctan_inv_5_sub_arctan_inv_239`) with `S_k`
    the first `N` terms of the arctan series at `1/k`; `|π − piApx N| ≤ 40/5^{2N+1}` (`piApx_err`).
  * `Nat.sqrt n` is within log-error `1/Nat.sqrt n` of `√n` (`sqrt_lerr`).
  * `expQ`: `e^{u/v}` from the fixed-point exponential, within log-error `2(N/2^Q + 2·2^{−N}) + 2^{−Q}`
    (`expQ_lerr`).
-/
import RegularSampling.Analysis.WeightApx

namespace RegularSampling.Num

open Finset

/-! ### `π` -/

/-- The first `N` terms of the arctan series at `1/k`. -/
def atS (k N : ℕ) : ℚ := ∑ n ∈ range N, (-1) ^ n / ((2 * n + 1) * (k : ℚ) ^ (2 * n + 1))

theorem atS_err (k N : ℕ) (hk : 2 ≤ k) : |Real.arctan (1 / k) - (atS k N : ℝ)| ≤ 2 / (k : ℝ) ^ (2 * N + 1) := by
  set x : ℝ := 1 / k with hx
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := by rw [hx]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk'
  have hs := Real.hasSum_arctan (x := x) (by rw [Real.norm_eq_abs, abs_of_pos hx0]; linarith)
  set f : ℕ → ℝ := fun n => (-1) ^ n * x ^ (2 * n + 1) / ↑(2 * n + 1) with hf
  have hpart : (atS k N : ℝ) = ∑ n ∈ range N, f n := by
    unfold atS; push_cast
    refine sum_congr rfl fun n _ => ?_
    simp only [hf, hx, one_div, inv_pow]
    push_cast
    field_simp
  have htail := hs.summable.sum_add_tsum_nat_add N
  rw [hs.tsum_eq] at htail
  rw [hpart, ← htail, add_sub_cancel_left]
  have hx2 : 0 ≤ x ^ 2 := by positivity
  have hx21 : x ^ 2 < 1 := by nlinarith
  have hg : Summable (fun i : ℕ => x ^ (2 * N + 1) * (x ^ 2) ^ i) :=
    (summable_geometric_of_lt_one hx2 hx21).mul_left _
  have hb : ∀ i, ‖f (i + N)‖ ≤ x ^ (2 * N + 1) * (x ^ 2) ^ i := by
    intro i
    rw [hf, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
      abs_of_pos hx0]
    have h1 : (1 : ℝ) ≤ |(↑(2 * (i + N) + 1) : ℝ)| := by
      rw [abs_of_pos (by positivity)]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    calc x ^ (2 * (i + N) + 1) / |(↑(2 * (i + N) + 1) : ℝ)| ≤ x ^ (2 * (i + N) + 1) :=
          div_le_self (by positivity) h1
      _ = x ^ (2 * N + 1) * (x ^ 2) ^ i := by rw [← pow_mul]; ring_nf
  calc |∑' i, f (i + N)| = ‖∑' i, f (i + N)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' i, x ^ (2 * N + 1) * (x ^ 2) ^ i :=
        tsum_of_norm_bounded hg.hasSum hb
    _ = x ^ (2 * N + 1) * (1 - x ^ 2)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hx2 hx21]
    _ ≤ x ^ (2 * N + 1) * 2 := by
        gcongr
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; nlinarith
    _ = 2 / (k : ℝ) ^ (2 * N + 1) := by rw [hx, div_pow, one_pow]; ring

/-- **`π` by Machin's formula.** -/
def piApx (N : ℕ) : ℚ := 16 * atS 5 N - 4 * atS 239 N

theorem piApx_err (N : ℕ) : |Real.pi - (piApx N : ℝ)| ≤ 40 / 5 ^ (2 * N + 1) := by
  have hM := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have h5 := atS_err 5 N (by norm_num)
  have h239 := atS_err 239 N (by norm_num)
  have e5 : (1 : ℝ) / (5 : ℕ) = 5⁻¹ := by norm_num
  have e239 : (1 : ℝ) / (239 : ℕ) = 239⁻¹ := by norm_num
  rw [e5] at h5; rw [e239] at h239
  have hpi : Real.pi = 16 * Real.arctan 5⁻¹ - 4 * Real.arctan 239⁻¹ := by linarith
  have hb : (2 : ℝ) / ((239 : ℕ) : ℝ) ^ (2 * N + 1) ≤ 2 / 5 ^ (2 * N + 1) := by
    gcongr; norm_num
  unfold piApx
  push_cast
  rw [hpi]
  have e : 16 * Real.arctan 5⁻¹ - 4 * Real.arctan 239⁻¹ - (16 * (atS 5 N : ℝ) - 4 * (atS 239 N : ℝ)) =
      16 * (Real.arctan 5⁻¹ - atS 5 N) - 4 * (Real.arctan 239⁻¹ - atS 239 N) := by ring
  rw [e]
  push_cast at h5 h239
  calc |16 * (Real.arctan 5⁻¹ - (atS 5 N : ℝ)) - 4 * (Real.arctan 239⁻¹ - (atS 239 N : ℝ))|
      ≤ 16 * |Real.arctan 5⁻¹ - (atS 5 N : ℝ)| + 4 * |Real.arctan 239⁻¹ - (atS 239 N : ℝ)| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]; norm_num
    _ ≤ 16 * (2 / 5 ^ (2 * N + 1)) + 4 * (2 / 5 ^ (2 * N + 1)) := by
        gcongr
        all_goals first | exact h5 | exact h239.trans hb
    _ = 40 / 5 ^ (2 * N + 1) := by ring

/-! ### Square roots -/

theorem sqrt_lerr (n : ℕ) (hn : 1 ≤ n) : lerr (Nat.sqrt n : ℝ) (Real.sqrt n) ≤ 1 / Nat.sqrt n := by
  have hs1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
  have hs : (0 : ℝ) < Nat.sqrt n := by exact_mod_cast hs1
  have hlo : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast Nat.sqrt_le' n
  have hhi : Real.sqrt n ≤ Nat.sqrt n + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    exact_mod_cast (Nat.lt_succ_sqrt' n).le
  unfold lerr
  rw [abs_sub_comm, abs_of_nonneg (by
    rw [sub_nonneg]; exact Real.log_le_log hs hlo)]
  calc Real.log (Real.sqrt n) - Real.log (Nat.sqrt n) = Real.log (Real.sqrt n / Nat.sqrt n) := by
        rw [Real.log_div (by positivity) hs.ne']
    _ ≤ Real.sqrt n / Nat.sqrt n - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ ≤ 1 / Nat.sqrt n := by
        rw [div_sub_one hs.ne', div_le_div_iff_of_pos_right hs]; linarith


/-! ### `exp` of a rational -/

/-- `e^{u/v}` from the fixed-point exponential at `Q` bits with `N` Taylor terms. -/
def expQ (Q N : ℕ) (u : ℤ) (v : ℕ) : ℚ :=
  if 0 ≤ u then (expFix Q (u.natAbs * 2 ^ Q / v) N : ℚ) / 2 ^ Q else 2 ^ Q / (expFix Q (u.natAbs * 2 ^ Q / v) N : ℚ)

theorem fx_floor (Q a v : ℕ) (hv : 0 < v) :
    (a : ℝ) / v - 1 / 2 ^ Q ≤ fx Q (a * 2 ^ Q / v) ∧ fx Q (a * 2 ^ Q / v) ≤ (a : ℝ) / v := by
  unfold fx
  have h1 := cast_div_ge (a * 2 ^ Q) v hv
  have h2 := cast_div_le' (a * 2 ^ Q) v
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  push_cast at h1 h2
  constructor
  · rw [le_div_iff₀ hQ]
    have : ((a : ℝ) / v - 1 / 2 ^ Q) * 2 ^ Q = (a : ℝ) * 2 ^ Q / v - 1 := by field_simp
    rw [this]; exact h1
  · rw [div_le_iff₀ hQ]
    calc ((a * 2 ^ Q / v : ℕ) : ℝ) ≤ (a : ℝ) * 2 ^ Q / v := h2
      _ = (a : ℝ) / v * 2 ^ Q := by ring

/-- **`exp` of a rational**, within log-error `2(N/2^Q + 2·2^{−N}) + 2^{−Q}`. -/
theorem expQ_lerr (Q N : ℕ) (u : ℤ) (v : ℕ) (hv : 0 < v) (X : ℝ) (hX : (u.natAbs : ℝ) / v ≤ X)
    (hN : 6 * X ≤ N) (hN1 : 1 ≤ N) (hsmall : (N : ℝ) / 2 ^ Q + 2 * (1 / 2) ^ N ≤ 1 / 2) :
    lerr (expQ Q N u v : ℝ) (Real.exp ((u : ℝ) / v)) ≤ 2 * ((N : ℝ) / 2 ^ Q + 2 * (1 / 2) ^ N) + 1 / 2 ^ Q := by
  set z := u.natAbs * 2 ^ Q / v with hz
  obtain ⟨hlo, hhi⟩ := fx_floor Q u.natAbs v hv
  rw [← hz] at hlo hhi
  have hE := expFix_lerr Q z N X (hhi.trans hX) hN hN1 hsmall
  have hEpos : (0 : ℝ) < expFix Q z N := by exact_mod_cast expFix_pos Q z N hN1
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  -- `E / 2^Q` against `e^{fx}`
  have h1 : lerr ((expFix Q z N : ℝ) / 2 ^ Q) (Real.exp (fx Q z)) ≤ 2 * ((N : ℝ) / 2 ^ Q + 2 * (1 / 2) ^ N) := by
    have := lerr_div hEpos (by positivity : (0 : ℝ) < 2 ^ Q * Real.exp (fx Q z)) hQ hQ
    rw [show 2 ^ Q * Real.exp (fx Q z) / 2 ^ Q = Real.exp (fx Q z) by field_simp, lerr_self, add_zero] at this
    exact this.trans hE
  have h2 : lerr (Real.exp (fx Q z)) (Real.exp ((u.natAbs : ℝ) / v)) ≤ 1 / 2 ^ Q := by
    rw [lerr_exp, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have h3 := (lerr_trans _ _ _).trans (add_le_add h1 h2)
  unfold expQ
  split_ifs with hu
  · have hcast : ((u.natAbs : ℕ) : ℝ) = (u : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast hu)]
    rw [hcast] at h3
    push_cast
    exact h3
  · have hcast : ((u.natAbs : ℕ) : ℝ) = -(u : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast (not_le.1 hu))]
    rw [hcast] at h3
    push_cast
    rw [show (2 : ℝ) ^ Q / (expFix Q z N : ℝ) = ((expFix Q z N : ℝ) / 2 ^ Q)⁻¹ by rw [inv_div],
      show Real.exp ((u : ℝ) / v) = (Real.exp (-(u : ℝ) / v))⁻¹ by rw [← Real.exp_neg]; ring_nf, lerr_inv]
    exact h3

end RegularSampling.Num
