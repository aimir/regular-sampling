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

theorem fpA_lt (c₀ L : ℕ) (y : Fin m → ℕ) (p : ℕ) (j k : Fin m) : fpA c₀ L y p j k < 2 ^ (p + L) := by
  unfold fpA aL
  have hb := fpBW_pos (m := m) c₀ L p
  have hx : 0 < fpAW c₀ L y p j * fpAW c₀ L y p k := Nat.mul_pos (fpAW_pos c₀ L y p j) (fpAW_pos c₀ L y p k)
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have : fpAW c₀ L y p j * fpAW c₀ L y p k < fpBW (m := m) c₀ L p ^ 2 + fpAW c₀ L y p j * fpAW c₀ L y p k := by
    have := pow_pos hb 2; omega
  exact Nat.mul_lt_mul_of_pos_left this (by positivity)

theorem fpA_pos (hm : 3 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) {c₀ : ℕ} (hC : C + 2 ≤ c₀) (L p : ℕ)
    (hε : 2 * (1 / 2) ^ (p + L) < wLo C m) (j k : Fin m) : 0 < fpA c₀ L y p j k := by
  have h := fp_logistic hm ht hC L p j k
  have hw := wstar_ge hm ht j k
  have hl : logisticDeriv (betaStar y j + betaStar y k) ≤ logistic (betaStar y j + betaStar y k) := by
    unfold logisticDeriv
    have h0 := logistic_pos' (betaStar y j + betaStar y k)
    have h1 : 0 ≤ 1 - logistic (betaStar y j + betaStar y k) := by
      unfold logistic
      rw [sub_nonneg, div_le_one (by positivity)]; linarith [Real.exp_pos (betaStar y j + betaStar y k)]
    nlinarith
  have hpos : (0 : ℝ) < (fpA c₀ L y p j k : ℝ) / 2 ^ (p + L) := by
    have := (abs_le.1 h).1; linarith
  have : (0 : ℝ) < fpA c₀ L y p j k := by
    have h2 : (0 : ℝ) < 2 ^ (p + L) := by positivity
    rwa [div_pos_iff_of_pos_right h2] at hpos
  exact_mod_cast this

/-! ### The exponent -/

/-- The exponent's error constant: `Σ_r c_r (Σ_s momErr(1)) M^r`. -/
noncomputable def KC1 (C : ℝ) (m ℓ₀ r₀ : ℕ) : ℝ :=
  ∑ r ∈ Icc 1 r₀, cumC r * (∑ s ∈ Icc 1 r₀, momErr m ℓ₀ C 1 0 s) * MB m ℓ₀ r₀ (KcB ℓ₀) (KB C m 0) ^ r

theorem momErr_lin (m ℓ₀ : ℕ) (C ε : ℝ) (s : ℕ) : momErr m ℓ₀ C ε 0 s = ε * momErr m ℓ₀ C 1 0 s := by
  unfold momErr epsCov KB; ring

theorem fp_expo (hm : 7 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) {c₀ : ℕ} (hC : C + 2 ≤ c₀) (L ℓ₀ r₀ p : ℕ)
    (hℓ : Even ℓ₀) (hε : 2 * (1 / 2) ^ (p + L) ≤ wLo C m / 2) :
    |expoR y (betaStar y) ℓ₀ r₀ - (fpNE c₀ L ℓ₀ r₀ y p : ℝ) / (fpDE c₀ L ℓ₀ r₀ y p : ℝ)| ≤
      2 * (1 / 2) ^ (p + L) * KC1 C m ℓ₀ r₀ := by
  have hm3 : 3 ≤ m := by omega
  have hwl := wLo_pos C (show 2 ≤ m by omega)
  have hε' : 2 * (1 / 2) ^ (p + L) < wLo C m := by linarith
  have ha : ∀ j k, 0 < fpA c₀ L y p j k ∧ fpA c₀ L y p j k < 2 ^ (p + L) := fun j k =>
    ⟨fpA_pos hm3 ht hC L p hε' j k, fpA_lt c₀ L y p j k⟩
  obtain ⟨hD, hinv, -⟩ := cov_exact hm3 ha (fpA_symm c₀ L y p)
  set lt := ltD (p + L) (fpA c₀ L y p) with hltdef
  have h01 : ∀ j k, 0 < lt j k ∧ lt j k < 1 := fun j k => by
    have h2 : (0 : ℝ) < 2 ^ (p + L) := by positivity
    have h1 : (0 : ℝ) < fpA c₀ L y p j k := by exact_mod_cast (ha j k).1
    have h3 : (fpA c₀ L y p j k : ℝ) < 2 ^ (p + L) := by exact_mod_cast (ha j k).2
    refine ⟨div_pos h1 h2, (div_lt_one h2).2 h3⟩
  have hsym : ∀ j k, lt j k = lt k j := fun j k => by simp only [hltdef, ltD, fpA_symm c₀ L y p j k]
  have hC' := stageC hm ht ℓ₀ r₀ lt (2 * (1 / 2) ^ (p + L)) hsym h01 (fp_logistic hm3 ht hC L p) hε
    ((slap fun j k => lt j k * (1 - lt j k))⁻¹) 0 (fun j k => by simp)
  rw [hinv, expoT_exact _ hD.ne' ha hℓ r₀] at hC'
  refine hC'.trans (le_of_eq ?_)
  unfold KC1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp_rw [momErr_lin m ℓ₀ C (2 * (1 / 2) ^ (p + L))]
  rw [← Finset.mul_sum]
  ring

/-! ### The determinant, `π` and the square root -/

theorem lerr_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : lerr (Real.sqrt a) (Real.sqrt b) = lerr a b / 2 := by
  unfold lerr
  rw [Real.log_sqrt ha.le, Real.log_sqrt hb.le, ← sub_div, abs_div, abs_two]

theorem pow_one_add_le_three {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hxm : x * m ≤ 1) : (1 + x) ^ (m - 1) ≤ 3 := by
  calc (1 + x) ^ (m - 1) ≤ (Real.exp x) ^ (m - 1) := by
        gcongr; linarith [Real.add_one_le_exp x]
    _ = Real.exp (x * (m - 1 : ℕ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.2
        have : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
        nlinarith
    _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith

theorem piApx_pos (N : ℕ) (hN1 : 1 ≤ N) : (0 : ℝ) < piApx N := by
  have h := piApx_err N
  have hp := Real.pi_gt_three
  have h5 : (40 : ℝ) / 5 ^ (2 * N + 1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    have : (5 : ℝ) ^ 3 ≤ 5 ^ (2 * N + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have := (abs_le.1 h).2
  linarith [(abs_le.1 h).1]

theorem fp_pi (N : ℕ) (hN1 : 1 ≤ N) :
    lerr (2 * piApx N : ℝ) (2 * Real.pi) ≤ 40 / 5 ^ (2 * N + 1) := by
  have hp := Real.pi_gt_three
  have hpa := piApx_pos N hN1
  have hN : (40 : ℝ) / 5 ^ (2 * N + 1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    have : (5 : ℝ) ^ 3 ≤ 5 ^ (2 * N + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have h := piApx_err N
  have e : lerr (2 * piApx N : ℝ) (2 * Real.pi) = lerr (piApx N : ℝ) Real.pi := by
    unfold lerr; rw [Real.log_mul (by norm_num) hpa.ne', Real.log_mul (by norm_num) (by positivity)]; ring_nf
  rw [e]
  have h1 : |(piApx N : ℝ) - Real.pi| ≤ (40 / 5 ^ (2 * N + 1) / Real.pi) * Real.pi := by
    rw [div_mul_cancel₀ _ (by positivity), abs_sub_comm]; exact h
  refine (lerr_le_of_abs_sub hpa (by positivity) h1 ?_).trans ?_
  · rw [div_le_iff₀ (by positivity)]; linarith
  · rw [mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    have h0 : (0 : ℝ) ≤ 40 / 5 ^ (2 * N + 1) := by positivity
    nlinarith

theorem sqrtQ_pos (q : ℚ) (hq : 0 < q) (K : ℕ) : (0 : ℝ) < sqrtQ q K := by
  have hnum : 0 < q.num := Rat.num_pos.2 hq
  have ha0 : 0 < q.num.toNat := by omega
  have hn1 : 4 ^ K ≤ q.num.toNat * q.den * 4 ^ K := Nat.le_mul_of_pos_left _ (Nat.mul_pos ha0 q.den_pos)
  have hs : 2 ^ K ≤ Nat.sqrt (q.num.toNat * q.den * 4 ^ K) :=
    Nat.le_sqrt.2 (by rw [← pow_two, ← pow_mul, mul_comm]; simpa [pow_mul] using hn1)
  have hs1 : (0 : ℝ) < Nat.sqrt (q.num.toNat * q.den * 4 ^ K) := by exact_mod_cast (Nat.one_le_two_pow).trans hs
  unfold sqrtQ; push_cast
  have : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  positivity

theorem fp_S (hm : 7 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) {c₀ : ℕ} (hC : C + 2 ≤ c₀) (L p : ℕ)
    (hε : 2 * (1 / 2) ^ (p + L) ≤ wLo C m / 2) (hL1 : 1 ≤ p + L)
    (hx : rS C m * m * (((m : ℝ) - 1) * (2 * (1 / 2) ^ (p + L))) * m ≤ 1)
    (hρ : 3 * m * (rS C m * m * (((m : ℝ) - 1) * (2 * (1 / 2) ^ (p + L)))) ≤ 1 / 2) :
    0 < (sqrtQ (fpV c₀ L y p) (p + 10) : ℝ) ∧
      lerr (sqrtQ (fpV c₀ L y p) (p + 10) : ℝ) (Real.sqrt ((Qw (completeHost m) (betaStar y)).det * (2 * Real.pi) ^ m)) ≤
        1 / 2 ^ (p + 10) + (2 * (3 * m * (rS C m * m * (((m : ℝ) - 1) * (2 * (1 / 2) ^ (p + L))))) +
          m * (40 / 5 ^ (2 * (p + L) + 1))) / 2 := by
  have hm3 : 3 ≤ m := by omega
  have hwl := wLo_pos C (show 2 ≤ m by omega)
  have hε' : 2 * (1 / 2) ^ (p + L) < wLo C m := by linarith
  have ha : ∀ j k, 0 < fpA c₀ L y p j k ∧ fpA c₀ L y p j k < 2 ^ (p + L) := fun j k =>
    ⟨fpA_pos hm3 ht hC L p hε' j k, fpA_lt c₀ L y p j k⟩
  obtain ⟨hD, -, hdet⟩ := cov_exact hm3 ha (fpA_symm c₀ L y p)
  have hQw : 0 < (Qw (completeHost m) (betaStar y)).det :=
    (MainAux.Qw_posDef _ _ (by omega) (completeHost_nearComplete 2)).det_pos
  set ε := 2 * (1 / 2 : ℝ) ^ (p + L) with hεdef
  set x := rS C m * m * (((m : ℝ) - 1) * ε) with hxdef
  have hx0 : 0 ≤ x := by
    have := rS_nonneg C (show 2 ≤ m by omega)
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have h7 : (7 : ℝ) ≤ m := (by exact_mod_cast hm)
      linarith
    rw [hxdef]; positivity
  set lt := ltD (p + L) (fpA c₀ L y p)
  have h01 : ∀ j k, 0 ≤ lt j k ∧ lt j k ≤ 1 := fun j k => by
    have h2 : (0 : ℝ) < 2 ^ (p + L) := by positivity
    have h1 : (0 : ℝ) < fpA c₀ L y p j k := by exact_mod_cast (ha j k).1
    have h3 : (fpA c₀ L y p j k : ℝ) < 2 ^ (p + L) := by exact_mod_cast (ha j k).2
    exact ⟨(div_pos h1 h2).le, ((div_lt_one h2).2 h3).le⟩
  have hsym : ∀ j k, lt j k = lt k j := fun j k => by simp only [lt, ltD, fpA_symm c₀ L y p j k]
  have hdr := det_ratio (by omega) ht lt ε hsym h01 (fp_logistic hm3 ht hC L p) hε
  -- the ratio bound
  have h3 : (1 + x) ^ (m - 1) ≤ 3 := pow_one_add_le_three hx0 hx
  have hρ' : |(slap (fun j k => lt j k * (1 - lt j k))).det / (Qw (completeHost m) (betaStar y)).det - 1| ≤
      3 * m * x := by
    refine hdr.trans ?_
    have : (m : ℝ) * x * (1 + x) ^ (m - 1) ≤ (m : ℝ) * x * 3 := by gcongr
    calc _ = (m : ℝ) * x * (1 + x) ^ (m - 1) := by rw [hxdef]; unfold rS; ring
      _ ≤ _ := by linarith
  have hdet' : (slap (fun j k => lt j k * (1 - lt j k))).det = (fpD c₀ L y p : ℝ) / 2 ^ (2 * (p + L) * m) := hdet
  have hDpos : (0 : ℝ) < (fpD c₀ L y p : ℝ) / 2 ^ (2 * (p + L) * m) := by
    have : (0 : ℝ) < (fpD c₀ L y p : ℝ) := by exact_mod_cast hD
    positivity
  have hl1 : lerr ((fpD c₀ L y p : ℝ) / 2 ^ (2 * (p + L) * m)) (Qw (completeHost m) (betaStar y)).det ≤
      2 * (3 * m * x) := by
    refine lerr_le_of_abs_sub hDpos hQw ?_ hρ
    rw [← hdet']
    have e : (slap (fun j k => lt j k * (1 - lt j k))).det - (Qw (completeHost m) (betaStar y)).det =
        ((slap (fun j k => lt j k * (1 - lt j k))).det / (Qw (completeHost m) (betaStar y)).det - 1) *
          (Qw (completeHost m) (betaStar y)).det := by field_simp
    rw [e, abs_mul, abs_of_pos hQw]
    exact mul_le_mul_of_nonneg_right hρ' hQw.le
  have hpa := piApx_pos (p + L) hL1
  have hl2 := fp_pi (p + L) hL1
  have hV : ((fpV c₀ L y p : ℚ) : ℝ) = (fpD c₀ L y p : ℝ) / 2 ^ (2 * (p + L) * m) * (2 * piApx (p + L)) ^ m := by
    unfold fpV; push_cast; ring
  have hVpos : (0 : ℝ) < (fpV c₀ L y p : ℚ) := by rw [hV]; positivity
  have hVq : 0 < fpV c₀ L y p := by exact_mod_cast hVpos
  have hl3 : lerr ((fpV c₀ L y p : ℚ) : ℝ) ((Qw (completeHost m) (betaStar y)).det * (2 * Real.pi) ^ m) ≤
      2 * (3 * m * x) + m * (40 / 5 ^ (2 * (p + L) + 1)) := by
    rw [hV]
    refine (lerr_mul hDpos hQw (by positivity) (by positivity)).trans ?_
    rw [lerr_pow (by positivity) (by positivity)]
    gcongr
  refine ⟨sqrtQ_pos _ hVq _, ?_⟩
  refine (lerr_trans _ (Real.sqrt ((fpV c₀ L y p : ℚ) : ℝ)) _).trans ?_
  refine add_le_add (sqrtQ_lerr _ hVq _) ?_
  rw [lerr_sqrt hVpos (by positivity)]
  gcongr

end RegularSampling.Num
