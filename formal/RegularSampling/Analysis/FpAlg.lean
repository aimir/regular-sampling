/-
  Certified numerics: the `F_p` algorithm.

  `FpAlg c₀ L ℓ₀ r₀ y p` computes, in rational arithmetic built from integers, an approximation of
  `F_p(y) = Re formulaF(K_m, y, β*, ℓ₀, r₀)`:
  * `β*` by the averaged CDS iteration at precision `p + L` (`BetaParams`), the weights `aW/bW` (`WeightApx`);
  * the dyadic logistic values `aL` (`FpApx`), the covariance by bordering (`cov_exact`), the exponent
    `numE/denE` (`expoT_exact`) and its exponential (`expQ`);
  * `M̃` from the weights (`MtilQ`), and `√(det · (2π)^m)` from the bordered determinant, `piApx` and `Nat.sqrt`
    (`sqrtQ`).
  The log-error bound (`FpAlg_lerr`) assembles `Fp_lerr`, `Mtil_lerr`, `stageC`, `det_ratio`, `expQ_lerr`,
  `piApx_err` and `sqrt_lerr`.
-/
import RegularSampling.Analysis.FpApx
import RegularSampling.Analysis.FpStageC
import RegularSampling.Analysis.WeightApx

namespace RegularSampling.Num

open Finset Matrix IM IM.MVAux IM.BetaIter IM.CumAux IM.ElemAux

variable {m : ℕ}

/-! ### Rational `M̃` and square roots -/

/-- `M̃` from rational weights. -/
def MtilQ (y : Fin m → ℕ) (w : Fin m → ℚ) : ℚ :=
  (∏ p ∈ univ.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ (completeHost m).adj p.1 p.2 = true),
    (1 + w p.1 * w p.2)) * ∏ j, (w j)⁻¹ ^ (y j)

theorem MtilQ_cast (y : Fin m → ℕ) (w : Fin m → ℚ) : ((MtilQ y w : ℚ) : ℝ) = Mtil y (fun j => (w j : ℝ)) := by
  unfold MtilQ Mtil; push_cast; rfl

/-- The square root of a nonnegative rational `a/b` to `K` bits: `⌊√(a b 4^K)⌋ / (b 2^K)`. -/
def sqrtQ (q : ℚ) (K : ℕ) : ℚ := (Nat.sqrt (q.num.toNat * q.den * 4 ^ K) : ℚ) / (q.den * 2 ^ K)

theorem sqrtQ_lerr (q : ℚ) (hq : 0 < q) (K : ℕ) : lerr (sqrtQ q K : ℝ) (Real.sqrt q) ≤ 1 / 2 ^ K := by
  have hnum : 0 < q.num := Rat.num_pos.2 hq
  set a := q.num.toNat with ha
  have ha0 : 0 < a := by omega
  have hqa : (q : ℝ) = (a : ℝ) / q.den := by
    have : (q.num : ℝ) = (a : ℝ) := by rw [ha]; exact_mod_cast (Int.toNat_of_nonneg hnum.le).symm
    rw [← this]; exact_mod_cast (Rat.num_div_den q).symm
  set n := a * q.den * 4 ^ K with hn
  have hn1 : 4 ^ K ≤ n := by
    rw [hn]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos ha0 q.den_pos)
  have hs : 2 ^ K ≤ Nat.sqrt n := Nat.le_sqrt.2 (by rw [← pow_two, ← pow_mul, mul_comm]; simpa [pow_mul] using hn1)
  have hd : (0 : ℝ) < q.den * 2 ^ K := by positivity
  have hsq : Real.sqrt q = Real.sqrt n / (q.den * 2 ^ K) := by
    rw [hqa, hn]
    push_cast
    rw [show (4 : ℝ) ^ K = ((2 : ℝ) ^ K) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_div' _ (Nat.cast_nonneg _)]
    have hD : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    have hsD : Real.sqrt (q.den : ℝ) ^ 2 = q.den := Real.sq_sqrt hD.le
    have hsD0 : 0 < Real.sqrt (q.den : ℝ) := Real.sqrt_pos.2 hD
    field_simp
    nlinarith [hsD]
  have hs0 : (0 : ℝ) < Nat.sqrt n := by exact_mod_cast (Nat.one_le_two_pow).trans hs
  have hn0 : 0 < n := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hn1
  unfold sqrtQ
  push_cast
  rw [hsq]
  have e : lerr ((Nat.sqrt n : ℝ) / (q.den * 2 ^ K)) (Real.sqrt n / (q.den * 2 ^ K)) =
      lerr (Nat.sqrt n : ℝ) (Real.sqrt n) := by
    unfold lerr
    rw [Real.log_div hs0.ne' hd.ne', Real.log_div (Real.sqrt_pos.2 (by exact_mod_cast hn0)).ne' hd.ne']
    ring_nf
  rw [e]
  refine (sqrt_lerr n hn0).trans ?_
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hs)

/-! ### The algorithm -/

section Alg

variable (c₀ L ℓ₀ r₀ : ℕ) (y : Fin m → ℕ) (p : ℕ)

/-- The β* parameters at the working precision `p + L`. -/
def fpBP : BP := bP c₀ m (p + L)

/-- The β* iterate. -/
def fpU : Fin m → ℕ := iterT (fpBP (m := m) c₀ L p) y (bT c₀ m (p + L) + 1)

/-- The integer weights. -/
def fpAW (j : Fin m) : ℕ := aW (fpBP (m := m) c₀ L p) (fpU c₀ L y p) j

/-- The weights' common denominator. -/
def fpBW : ℕ := bW (fpBP (m := m) c₀ L p)

/-- The dyadic logistic values (numerators over `2^{p+L}`). -/
def fpA : Fin m → Fin m → ℕ := aL (p + L) (fpAW c₀ L y p) (fpBW (m := m) c₀ L p)

/-- The bordered determinant and adjugate. -/
def fpB : ℤ × (ℕ → ℕ → ℤ) := Border.bord (NI (p + L) (fpA c₀ L y p)) m

/-- The determinant `D` and the adjugate. -/
def fpD : ℤ := (fpB c₀ L y p).1
def fpAdj (j k : Fin m) : ℤ := (fpB c₀ L y p).2 j k

/-- The exponent's numerator and denominator. -/
noncomputable def fpNE : ℤ := numE (fpAdj c₀ L y p) (fpD c₀ L y p) (p + L) (fpA c₀ L y p) ℓ₀ r₀
def fpDE : ℤ := denE (fpD c₀ L y p) ℓ₀ r₀

/-- The exponential's parameters. -/
noncomputable def fpNe : ℕ := 6 * ((fpNE c₀ L ℓ₀ r₀ y p).natAbs / (fpDE c₀ L ℓ₀ r₀ y p).toNat + 1) + p + 10
noncomputable def fpQe : ℕ := fpNe c₀ L ℓ₀ r₀ y p + p + 10

/-- `e^{expo}`. -/
noncomputable def fpE : ℚ :=
  expQ (fpQe c₀ L ℓ₀ r₀ y p) (fpNe c₀ L ℓ₀ r₀ y p) (fpNE c₀ L ℓ₀ r₀ y p) (fpDE c₀ L ℓ₀ r₀ y p).toNat

/-- `det · (2π)^m` with `π ≈ piApx (p + L)`. -/
def fpV : ℚ := (fpD c₀ L y p : ℚ) / 2 ^ (2 * (p + L) * m) * (2 * piApx (p + L)) ^ m

/-- **The `F_p` algorithm.** -/
noncomputable def FpAlg : ℚ :=
  2 * MtilQ y (fun j => (fpAW c₀ L y p j : ℚ) / fpBW (m := m) c₀ L p) * fpE c₀ L ℓ₀ r₀ y p /
    sqrtQ (fpV c₀ L y p) (p + 10)

end Alg

/-! ### Weights and logistic values -/

theorem fp_weights (hm : 3 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) {c₀ : ℕ} (hC : C + 2 ≤ c₀) (L p : ℕ)
    (j : Fin m) :
    lerr ((fpAW c₀ L y p j : ℝ) / fpBW (m := m) c₀ L p) (Real.exp (betaStar y j)) ≤ 2 * (1 / 2) ^ (p + L) :=
  weightApx hm ht hC (p + L) j

theorem fpBW_pos (c₀ L p : ℕ) : 0 < fpBW (m := m) c₀ L p :=
  expFix_pos _ _ _ (by show 1 ≤ (bP c₀ m (p + L)).N; simp only [bP, bN]; omega)

theorem fpAW_pos (c₀ L : ℕ) (y : Fin m → ℕ) (p : ℕ) (j : Fin m) : 0 < fpAW c₀ L y p j :=
  expFix_pos _ _ _ (by show 1 ≤ (bP c₀ m (p + L)).N; simp only [bP, bN]; omega)

theorem fp_logistic (hm : 3 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) {c₀ : ℕ} (hC : C + 2 ≤ c₀) (L p : ℕ)
    (j k : Fin m) :
    |(fpA c₀ L y p j k : ℝ) / 2 ^ (p + L) - logistic (betaStar y j + betaStar y k)| ≤ 2 * (1 / 2) ^ (p + L) := by
  have h := aL_err (p + L) (fpAW c₀ L y p) (fpBW (m := m) c₀ L p) (fpBW_pos c₀ L p) (fpAW_pos c₀ L y p)
    (betaStar y) (fp_weights hm ht hC L p) j k
  refine h.trans (le_of_eq ?_)
  rw [_root_.one_div_pow]; ring

theorem fpA_symm (c₀ L : ℕ) (y : Fin m → ℕ) (p : ℕ) (j k : Fin m) : fpA c₀ L y p j k = fpA c₀ L y p k j := by
  unfold fpA aL; rw [mul_comm (fpAW c₀ L y p j)]

end RegularSampling.Num
