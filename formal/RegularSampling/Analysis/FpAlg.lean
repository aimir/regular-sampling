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
import RegularSampling.Analysis.PolyBd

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

theorem fpV_pos (hm : 7 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) {c₀ : ℕ} (hC : C + 2 ≤ c₀) (L p : ℕ)
    (hε : 2 * (1 / 2) ^ (p + L) ≤ wLo C m / 2) (hL1 : 1 ≤ p + L) : 0 < fpV c₀ L y p ∧ 0 < fpD c₀ L y p := by
  have hm3 : 3 ≤ m := by omega
  have hwl := wLo_pos C (show 2 ≤ m by omega)
  have hε' : 2 * (1 / 2) ^ (p + L) < wLo C m := by linarith
  have ha : ∀ j k, 0 < fpA c₀ L y p j k ∧ fpA c₀ L y p j k < 2 ^ (p + L) := fun j k =>
    ⟨fpA_pos hm3 ht hC L p hε' j k, fpA_lt c₀ L y p j k⟩
  obtain ⟨hD, -, -⟩ := cov_exact hm3 ha (fpA_symm c₀ L y p)
  have hpa := piApx_pos (p + L) hL1
  have hDr : (0 : ℝ) < (fpD c₀ L y p : ℝ) := by exact_mod_cast hD
  have hV : ((fpV c₀ L y p : ℚ) : ℝ) = (fpD c₀ L y p : ℝ) / 2 ^ (2 * (p + L) * m) * (2 * piApx (p + L)) ^ m := by
    unfold fpV; push_cast; ring
  have hVpos : (0 : ℝ) < (fpV c₀ L y p : ℚ) := by rw [hV]; positivity
  exact ⟨by exact_mod_cast hVpos, hD⟩

theorem fp_S (hm : 7 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) {c₀ : ℕ} (hC : C + 2 ≤ c₀) (L p : ℕ)
    (hε : 2 * (1 / 2) ^ (p + L) ≤ wLo C m / 2) (hL1 : 1 ≤ p + L)
    (hx : rS C m * m * (((m : ℝ) - 1) * (2 * (1 / 2) ^ (p + L))) * m ≤ 1)
    (hρ : 3 * m * (rS C m * m * (((m : ℝ) - 1) * (2 * (1 / 2) ^ (p + L)))) ≤ 1 / 2)
    (S : ℝ) (hS : lerr S (Real.sqrt ((fpV c₀ L y p : ℚ) : ℝ)) ≤ 1 / 2 ^ (p + 10)) :
      lerr S (Real.sqrt ((Qw (completeHost m) (betaStar y)).det * (2 * Real.pi) ^ m)) ≤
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
  refine (lerr_trans _ (Real.sqrt ((fpV c₀ L y p : ℚ) : ℝ)) _).trans ?_
  refine add_le_add hS ?_
  rw [lerr_sqrt hVpos (by positivity)]
  gcongr

/-! ### The exponential -/

theorem fpDE_pos (hm : 7 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) {c₀ : ℕ} (hC : C + 2 ≤ c₀) (L ℓ₀ r₀ p : ℕ)
    (hε : 2 * (1 / 2) ^ (p + L) < wLo C m) : 0 < fpDE c₀ L ℓ₀ r₀ y p := by
  have hm3 : 3 ≤ m := by omega
  have ha : ∀ j k, 0 < fpA c₀ L y p j k ∧ fpA c₀ L y p j k < 2 ^ (p + L) := fun j k =>
    ⟨fpA_pos hm3 ht hC L p hε j k, fpA_lt c₀ L y p j k⟩
  obtain ⟨hD, -⟩ := cov_exact hm3 ha (fpA_symm c₀ L y p)
  have hD' : 0 < fpD c₀ L y p := hD
  unfold fpDE denE denM
  positivity

theorem fp_E (hm : 7 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) {c₀ : ℕ} (hC : C + 2 ≤ c₀) (L ℓ₀ r₀ p : ℕ)
    (hℓ : Even ℓ₀) (hε : 2 * (1 / 2) ^ (p + L) ≤ wLo C m / 2) :
    0 < (fpE c₀ L ℓ₀ r₀ y p : ℝ) ∧
      lerr (fpE c₀ L ℓ₀ r₀ y p : ℝ) (Real.exp (expoR y (betaStar y) ℓ₀ r₀)) ≤
        7 * (1 / 2) ^ (p + 10) + 2 * (1 / 2) ^ (p + L) * KC1 C m ℓ₀ r₀ := by
  have hwl := wLo_pos C (show 2 ≤ m by omega)
  have hε' : 2 * (1 / 2) ^ (p + L) < wLo C m := by linarith
  have hv := fpDE_pos hm ht hC L ℓ₀ r₀ p hε'
  set u := fpNE c₀ L ℓ₀ r₀ y p
  set v := (fpDE c₀ L ℓ₀ r₀ y p).toNat with hvdef
  have hv0 : 0 < v := by omega
  have hvr : ((v : ℕ) : ℝ) = (fpDE c₀ L ℓ₀ r₀ y p : ℝ) := by
    rw [hvdef]; exact_mod_cast Int.toNat_of_nonneg hv.le
  set X : ℕ := u.natAbs / v + 1 with hX
  have hXr : (u.natAbs : ℝ) / v ≤ X := by
    rw [hX, div_le_iff₀ (by exact_mod_cast hv0)]
    have := Nat.lt_div_mul_add (a := u.natAbs) hv0
    push_cast
    have h2 : (u.natAbs : ℝ) < (u.natAbs / v : ℕ) * v + v := by exact_mod_cast this
    nlinarith
  set Ne := fpNe c₀ L ℓ₀ r₀ y p with hNe
  set Qe := fpQe c₀ L ℓ₀ r₀ y p with hQe
  have hNe' : Ne = 6 * X + p + 10 := rfl
  have hQe' : Qe = Ne + p + 10 := rfl
  have hpow1 : (Ne : ℝ) / 2 ^ Qe ≤ (1 / 2) ^ (p + 10) := by
    have h1 : (Ne : ℝ) < 2 ^ Ne := by exact_mod_cast Nat.lt_two_pow_self
    calc (Ne : ℝ) / 2 ^ Qe ≤ 2 ^ Ne / 2 ^ Qe := div_le_div_of_nonneg_right h1.le (by positivity)
      _ = (1 / 2) ^ (p + 10) := by
        rw [hQe', show Ne + p + 10 = Ne + (p + 10) by ring, pow_add, _root_.one_div_pow]
        field_simp
  have hpow2 : (1 / 2 : ℝ) ^ Ne ≤ (1 / 2) ^ (p + 10) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hpow3 : (1 : ℝ) / 2 ^ Qe ≤ (1 / 2) ^ (p + 10) := by
    rw [← _root_.one_div_pow]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hsmall : (Ne : ℝ) / 2 ^ Qe + 2 * (1 / 2) ^ Ne ≤ 1 / 2 := by
    have : (1 / 2 : ℝ) ^ (p + 10) ≤ (1 / 2) ^ 10 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    norm_num at this ⊢; linarith
  have hE := expQ_lerr Qe Ne u v hv0 X hXr (by rw [hNe']; push_cast; linarith) (by omega) hsmall
  have hpos : (0 : ℝ) < (expQ Qe Ne u v : ℝ) := by
    unfold expQ
    have hb := expFix_pos Qe (u.natAbs * 2 ^ Qe / v) Ne (by omega)
    split_ifs <;> push_cast <;> positivity
  refine ⟨hpos, ?_⟩
  have hx := fp_expo hm ht hC L ℓ₀ r₀ p hℓ hε
  rw [← hvr] at hx
  refine (lerr_trans _ (Real.exp ((u : ℝ) / v)) _).trans ?_
  have h2 : lerr (Real.exp ((u : ℝ) / v)) (Real.exp (expoR y (betaStar y) ℓ₀ r₀)) =
      |expoR y (betaStar y) ℓ₀ r₀ - (u : ℝ) / v| := by
    rw [lerr_exp_eq _ _ (Real.exp_pos _), Real.log_exp, abs_sub_comm]
  rw [h2]
  have h3 : 2 * ((Ne : ℝ) / 2 ^ Qe + 2 * (1 / 2) ^ Ne) + 1 / 2 ^ Qe ≤ 7 * (1 / 2) ^ (p + 10) := by linarith
  exact add_le_add (hE.trans h3) hx

/-! ### Assembly -/

/-- The constant the working precision must dominate. -/
noncomputable def Kall (C : ℝ) (m ℓ₀ r₀ : ℕ) : ℝ :=
  6 * m * m + 2 * |KC1 C m ℓ₀ r₀| + 6 * m * m * m * rS C m + 20 * m + 2 / wLo C m + 1

theorem Mtil_pos (y : Fin m → ℕ) (w : Fin m → ℝ) (hw : ∀ j, 0 < w j) : 0 < Mtil y w := by
  unfold Mtil
  refine mul_pos (prod_pos fun p _ => ?_) (prod_pos fun j _ => by have := hw j; positivity)
  have := hw p.1; have := hw p.2; positivity

theorem FpAlg_cast (c₀ L ℓ₀ r₀ : ℕ) (y : Fin m → ℕ) (p : ℕ) :
    ((FpAlg c₀ L ℓ₀ r₀ y p : ℚ) : ℝ) =
      2 * Mtil y (fun j => (fpAW c₀ L y p j : ℝ) / fpBW (m := m) c₀ L p) * (fpE c₀ L ℓ₀ r₀ y p : ℝ) /
        (sqrtQ (fpV c₀ L y p) (p + 10) : ℝ) := by
  unfold FpAlg
  push_cast
  rw [MtilQ_cast]
  push_cast
  rfl

/-- The working precision's side conditions from `2 Kall ≤ 2^L`. -/
theorem Kall_eps (hm : 7 ≤ m) {C : ℝ} {ℓ₀ r₀ L : ℕ} (hL : 2 * Kall C m ℓ₀ r₀ ≤ 2 ^ L) (p : ℕ) :
    2 * (1 / 2 : ℝ) ^ (p + L) ≤ wLo C m / 2 ∧ 1 ≤ p + L := by
  have hm2 : 2 ≤ m := by omega
  have hwl := wLo_pos C hm2
  have hrS := rS_nonneg C hm2
  set δ : ℝ := (1 / 2) ^ (p + L) with hδ
  have hδ0 : 0 < δ := by positivity
  have hK1 : 1 ≤ Kall C m ℓ₀ r₀ := by
    unfold Kall
    have : 0 ≤ 2 / wLo C m := by positivity
    have : 0 ≤ |KC1 C m ℓ₀ r₀| := abs_nonneg _
    have : 0 ≤ (m : ℝ) * m * m * rS C m := by positivity
    nlinarith
  have h2L : (0 : ℝ) < 2 ^ L := by positivity
  have hδK : δ * Kall C m ℓ₀ r₀ ≤ (1 / 2) ^ (p + 1) := by
    rw [hδ, pow_add, pow_add]
    have : Kall C m ℓ₀ r₀ * (1 / 2) ^ L ≤ 1 / 2 := by
      rw [_root_.one_div_pow, mul_one_div, div_le_iff₀ h2L]; linarith
    have hp : (0 : ℝ) < (1 / 2) ^ p := by positivity
    nlinarith
  have hKwl : 2 / wLo C m ≤ Kall C m ℓ₀ r₀ := by
    unfold Kall
    have : 0 ≤ |KC1 C m ℓ₀ r₀| := abs_nonneg _
    have : 0 ≤ (m : ℝ) * m * m * rS C m := by positivity
    nlinarith
  refine ⟨?_, ?_⟩
  · have h1 : δ * (2 / wLo C m) ≤ 1 / 2 := by
      calc δ * (2 / wLo C m) ≤ δ * Kall C m ℓ₀ r₀ := by gcongr
        _ ≤ (1 / 2) ^ (p + 1) := hδK
        _ ≤ 1 / 2 := by
          rw [pow_succ]; have : (1 / 2 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); nlinarith
    rw [mul_div_assoc', div_le_iff₀ hwl] at h1
    linarith
  · by_contra h0
    have hL0 : L = 0 := by omega
    rw [hL0, pow_zero] at hL; linarith

/-- **The `F_p` algorithm's log-error**, for any square root `S` of `fpV` within log-error `2^{−p−10}`. -/
theorem FpVal_lerr (hm : 7 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) {c₀ : ℕ} (hC : C + 2 ≤ c₀)
    {ℓ₀ : ℕ} (hℓ : Even ℓ₀) (r₀ L : ℕ) (hL : 2 * Kall C m ℓ₀ r₀ ≤ 2 ^ L) (p : ℕ) (S : ℝ) (hS0 : 0 < S)
    (hS : lerr S (Real.sqrt ((fpV c₀ L y p : ℚ) : ℝ)) ≤ 1 / 2 ^ (p + 10)) :
    lerr (2 * Mtil y (fun j => (fpAW c₀ L y p j : ℝ) / fpBW (m := m) c₀ L p) * (fpE c₀ L ℓ₀ r₀ y p : ℝ) / S)
      (formulaF (completeHost m) y (betaStar y) ℓ₀ r₀).re ≤ (1 / 2) ^ p := by
  have hm2 : 2 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  have hwl := wLo_pos C hm2
  have hrS := rS_nonneg C hm2
  have hmr : (7 : ℝ) ≤ m := by exact_mod_cast hm
  set δ : ℝ := (1 / 2) ^ (p + L) with hδ
  have hδ0 : 0 < δ := by positivity
  have hK1 : 1 ≤ Kall C m ℓ₀ r₀ := by
    unfold Kall
    have : 0 ≤ 2 / wLo C m := by positivity
    have : 0 ≤ |KC1 C m ℓ₀ r₀| := abs_nonneg _
    have : 0 ≤ (m : ℝ) * m * m * rS C m := by positivity
    nlinarith
  have hKpos : 0 < Kall C m ℓ₀ r₀ := by linarith
  have h2L : (0 : ℝ) < 2 ^ L := by positivity
  -- `δ · Kall ≤ 2^{-p-1}`
  have hδK : δ * Kall C m ℓ₀ r₀ ≤ (1 / 2) ^ (p + 1) := by
    rw [hδ, pow_add, pow_add]
    have : Kall C m ℓ₀ r₀ * (1 / 2) ^ L ≤ 1 / 2 := by
      rw [_root_.one_div_pow, mul_one_div, div_le_iff₀ h2L]; linarith
    have hp : (0 : ℝ) < (1 / 2) ^ p := by positivity
    nlinarith
  have hδ1 : δ ≤ 1 / (2 * Kall C m ℓ₀ r₀) := by
    rw [le_div_iff₀ (by positivity)]
    have : (1 / 2 : ℝ) ^ (p + 1) ≤ 1 / 2 := by
      rw [pow_succ]; have : (1 / 2 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); nlinarith
    nlinarith
  have hKwl : 2 / wLo C m ≤ Kall C m ℓ₀ r₀ := by
    unfold Kall
    have : 0 ≤ |KC1 C m ℓ₀ r₀| := abs_nonneg _
    have : 0 ≤ (m : ℝ) * m * m * rS C m := by positivity
    nlinarith
  have hKrs : 6 * m * m * m * rS C m ≤ Kall C m ℓ₀ r₀ := by
    unfold Kall
    have : 0 ≤ 2 / wLo C m := by positivity
    have : 0 ≤ |KC1 C m ℓ₀ r₀| := abs_nonneg _
    nlinarith
  -- side conditions
  have hε : 2 * δ ≤ wLo C m / 2 := by
    have h1 : δ * (2 / wLo C m) ≤ 1 / 2 := by
      calc δ * (2 / wLo C m) ≤ δ * Kall C m ℓ₀ r₀ := by gcongr
        _ ≤ (1 / 2) ^ (p + 1) := hδK
        _ ≤ 1 / 2 := by rw [pow_succ]; have : (1 / 2 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); nlinarith
    rw [mul_div_assoc', div_le_iff₀ hwl] at h1
    linarith
  have hm1 : ((m : ℝ) - 1) ≤ m := by linarith
  have hxm : rS C m * m * (((m : ℝ) - 1) * (2 * δ)) ≤ 2 * (m * m * rS C m) * δ := by
    have : 0 ≤ rS C m * m := by positivity
    nlinarith
  have hrδ : (m : ℝ) * m * m * rS C m * δ ≤ 1 / 12 := by
    have : 6 * ((m : ℝ) * m * m * rS C m) * δ ≤ 1 / 2 := by
      calc 6 * ((m : ℝ) * m * m * rS C m) * δ ≤ Kall C m ℓ₀ r₀ * δ := by gcongr; linarith
        _ ≤ (1 / 2) ^ (p + 1) := by linarith
        _ ≤ 1 / 2 := by rw [pow_succ]; have : (1 / 2 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); nlinarith
    linarith
  have hx : rS C m * m * (((m : ℝ) - 1) * (2 * δ)) * m ≤ 1 := by
    have : 0 ≤ (m : ℝ) := by positivity
    nlinarith
  have hρ : 3 * m * (rS C m * m * (((m : ℝ) - 1) * (2 * δ))) ≤ 1 / 2 := by
    have : 0 ≤ (m : ℝ) := by positivity
    nlinarith
  have hL1 : 1 ≤ p + L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    rw [hL0, pow_zero] at hL; linarith
  -- the three factors
  have hS' := fp_S hm ht hC L p hε hL1 hx hρ S hS
  obtain ⟨hEpos, hE⟩ := fp_E hm ht hC L ℓ₀ r₀ p hℓ hε
  have hw0 : ∀ j, (0 : ℝ) < (fpAW c₀ L y p j : ℝ) / fpBW (m := m) c₀ L p := fun j => by
    have := fpAW_pos c₀ L y p j; have := fpBW_pos (m := m) c₀ L p; positivity
  have hM := Mtil_lerr y (betaStar y) _ hw0 (by positivity) (fp_weights hm3 ht hC L p)
  have hMpos := Mtil_pos y _ hw0
  refine (Fp_lerr hm ht ℓ₀ r₀ hMpos hEpos hS0 hM hE hS').trans ?_
  -- arithmetic
  have hsy : (∑ j, (y j : ℝ)) ≤ m * m := by
    calc (∑ j, (y j : ℝ)) ≤ ∑ _j : Fin m, (m : ℝ) := sum_le_sum fun j _ => by
          have := IM.SwapAux.z_lt ht hm2 j; linarith
      _ = m * m := by simp
  have h5 : (40 : ℝ) / 5 ^ (2 * (p + L) + 1) ≤ 8 * δ := by
    rw [div_le_iff₀ (by positivity), hδ]
    have e : (1 / 2 : ℝ) ^ (p + L) * 5 ^ (2 * (p + L) + 1) = 5 * (25 / 2) ^ (p + L) := by
      rw [pow_succ, pow_mul]; rw [show (25 / 2 : ℝ) = 5 ^ 2 * (1 / 2) by norm_num, mul_pow]; ring
    have h1 : (1 : ℝ) ≤ (25 / 2) ^ (p + L) := one_le_pow₀ (by norm_num)
    nlinarith
  have hp10 : (1 / 2 : ℝ) ^ (p + 10) = (1 / 2) ^ p / 1024 := by rw [pow_add]; ring
  have hp1 : (1 / 2 : ℝ) ^ (p + 1) = (1 / 2) ^ p / 2 := by rw [pow_succ]; ring
  have hKC : 2 * δ * KC1 C m ℓ₀ r₀ ≤ 2 * |KC1 C m ℓ₀ r₀| * δ := by
    have := le_abs_self (KC1 C m ℓ₀ r₀)
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * δ)
    linarith
  have hp10' : (1 : ℝ) / 2 ^ (p + 10) = (1 / 2) ^ (p + 10) := by rw [_root_.one_div_pow]
  rw [hp10', hp10]
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hsum : (2 * m * m + ∑ j, (y j : ℝ)) * (2 * δ) ≤ 6 * m * m * δ := by
    have := mul_le_mul_of_nonneg_right (add_le_add_left hsy (2 * (m : ℝ) * m)) (by positivity : (0 : ℝ) ≤ 2 * δ)
    linarith
  have h3m : 3 * m * (rS C m * m * (((m : ℝ) - 1) * (2 * δ))) ≤ 6 * m * m * m * rS C m * δ := by
    have h0 : 0 ≤ rS C m * m * m * δ := by positivity
    have := mul_le_mul_of_nonneg_left hm1 h0
    calc 3 * m * (rS C m * m * (((m : ℝ) - 1) * (2 * δ))) = 6 * (rS C m * m * m * δ * ((m : ℝ) - 1)) := by ring
      _ ≤ 6 * (rS C m * m * m * δ * m) := by linarith only [this]
      _ = 6 * m * m * m * rS C m * δ := by ring
  have hπ : (m : ℝ) * (40 / 5 ^ (2 * (p + L) + 1)) ≤ 8 * m * δ := by
    have := mul_le_mul_of_nonneg_left h5 hm0; linarith
  have hfin : 6 * m * m * δ + 2 * |KC1 C m ℓ₀ r₀| * δ + 6 * m * m * m * rS C m * δ + 20 * m * δ ≤
      δ * Kall C m ℓ₀ r₀ := by
    have e : δ * Kall C m ℓ₀ r₀ = 6 * m * m * δ + 2 * |KC1 C m ℓ₀ r₀| * δ + 6 * m * m * m * rS C m * δ +
        20 * m * δ + 2 / wLo C m * δ + δ := by unfold Kall; ring
    rw [e]
    have : 0 ≤ 2 / wLo C m * δ := by positivity
    linarith only [this, hδ0]
  have hmδ : 0 ≤ (m : ℝ) * δ := by positivity
  rw [hp1] at hδK
  have hp0 : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
  linarith only [hsum, hKC, h3m, hπ, hfin, hδK, hmδ, hp0]

/-- **The `F_p` algorithm's log-error.** -/
theorem FpAlg_lerr (hm : 7 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) {c₀ : ℕ} (hC : C + 2 ≤ c₀)
    {ℓ₀ : ℕ} (hℓ : Even ℓ₀) (r₀ L : ℕ) (hL : 2 * Kall C m ℓ₀ r₀ ≤ 2 ^ L) (p : ℕ) :
    lerr ((FpAlg c₀ L ℓ₀ r₀ y p : ℚ) : ℝ) (formulaF (completeHost m) y (betaStar y) ℓ₀ r₀).re ≤ (1 / 2) ^ p := by
  obtain ⟨hε, hL1⟩ := Kall_eps hm hL p
  have hVq : 0 < fpV c₀ L y p := (fpV_pos hm ht hC L p hε hL1).1
  rw [FpAlg_cast]
  exact FpVal_lerr hm ht hC hℓ r₀ L hL p _ (sqrtQ_pos _ hVq _) (sqrtQ_lerr _ hVq _)

/-! ### The working precision is `p + O(log m)` -/

theorem cumC_nonneg (r : ℕ) : 0 ≤ cumC r := by
  unfold cumC
  have h := (cumulant_lip r).choose_spec (fun _ => 0) (fun _ => 0) 1 1 le_rfl zero_le_one
    (fun s _ => by simp) (fun s _ => by simp) (fun s _ => by simp)
  simpa using h

theorem _root_.RegularSampling.PolyBd.sum' {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} (hf : ∀ i ∈ s, PolyBd (f i)) :
    PolyBd (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PolyBd.const 0 le_rfl
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem _root_.RegularSampling.PolyBd.max' {f g : ℕ → ℝ} (hf : PolyBd f) (hg : PolyBd g) : PolyBd (fun n => max (f n) (g n)) :=
  PolyBd.mono (hf.add hg) (fun n => (hf.1 n).trans (le_max_left _ _)) fun n => by
    have := hf.1 n; have := hg.1 n
    rcases le_total (f n) (g n) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith

theorem _root_.RegularSampling.PolyBd.congr' {f g : ℕ → ℝ} (hf : PolyBd f) (h : ∀ n, f n = g n) : PolyBd g := by
  have : f = g := funext h
  rwa [this] at hf

theorem rS_eq (C : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    rS C m = 4 * Real.exp C * (1 + 2 * (Real.exp C * ((m : ℝ) - 1)) + 3 * (Real.exp C * ((m : ℝ) - 1)) ^ 2) := by
  have h1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ m := (by exact_mod_cast hm)
    linarith
  have he := Real.exp_pos C
  unfold rS xi wLo
  field_simp

theorem rT_eq (C : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    rT C m = 8 * Real.exp C * (1 + 4 * (Real.exp C * ((m : ℝ) - 1)) + 12 * (Real.exp C * ((m : ℝ) - 1)) ^ 2) := by
  have h1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ m := (by exact_mod_cast hm)
    linarith
  have he := Real.exp_pos C
  unfold rT xi wLo
  field_simp
  ring

/-- `x ↦ e^C (x + 6)` is polynomially bounded. -/
theorem pb_lin (C : ℝ) : PolyBd (fun n : ℕ => Real.exp C * ((n + 7 : ℕ) - 1 : ℝ)) :=
  (PolyBd.const _ (Real.exp_pos C).le).mul ((PolyBd.natCast_id_add 6).congr' fun n => by push_cast; ring)

theorem pb_rS (C : ℝ) : PolyBd (fun n : ℕ => rS C (n + 7)) := by
  refine PolyBd.congr' (f := fun n : ℕ => 4 * Real.exp C * (1 + 2 * (Real.exp C * ((n + 7 : ℕ) - 1 : ℝ)) +
    3 * (Real.exp C * ((n + 7 : ℕ) - 1 : ℝ)) ^ 2)) ?_ fun n => (rS_eq C (by omega)).symm
  exact (PolyBd.const _ (by positivity)).mul ((PolyBd.const 1 zero_le_one |>.add
    ((PolyBd.const 2 (by norm_num)).mul (pb_lin C))).add ((PolyBd.const 3 (by norm_num)).mul ((pb_lin C).pow 2)))

theorem pb_rT (C : ℝ) : PolyBd (fun n : ℕ => rT C (n + 7)) := by
  refine PolyBd.congr' (f := fun n : ℕ => 8 * Real.exp C * (1 + 4 * (Real.exp C * ((n + 7 : ℕ) - 1 : ℝ)) +
    12 * (Real.exp C * ((n + 7 : ℕ) - 1 : ℝ)) ^ 2)) ?_ fun n => (rT_eq C (by omega)).symm
  exact (PolyBd.const _ (by positivity)).mul ((PolyBd.const 1 zero_le_one |>.add
    ((PolyBd.const 4 (by norm_num)).mul (pb_lin C))).add ((PolyBd.const 12 (by norm_num)).mul ((pb_lin C).pow 2)))

theorem termIdx_card_le (m ℓ₀ : ℕ) : (termIdx m ℓ₀).card ≤ ℓ₀ * (m * m) := by
  unfold termIdx
  rw [Finset.card_product]
  refine Nat.mul_le_mul ((Nat.card_Icc 3 ℓ₀).le.trans (by omega)) ((Finset.card_filter_le _ _).trans (by simp))

theorem pb_card (ℓ₀ : ℕ) : PolyBd (fun n : ℕ => ((termIdx (n + 7) ℓ₀).card : ℝ)) :=
  PolyBd.mono ((PolyBd.natConst ℓ₀).mul ((PolyBd.natCast_id_add 7).mul (PolyBd.natCast_id_add 7)))
    (fun n => Nat.cast_nonneg _) fun n => by
      have := termIdx_card_le (n + 7) ℓ₀
      have h : (((termIdx (n + 7) ℓ₀).card : ℕ) : ℝ) ≤ ((ℓ₀ * ((n + 7) * (n + 7)) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h ⊢; linarith

theorem pb_m1 : PolyBd (fun n : ℕ => ((n + 7 : ℕ) : ℝ) - 1) :=
  (PolyBd.natCast_id_add 6).congr' fun n => by push_cast; ring

theorem pb_m : PolyBd (fun n : ℕ => ((n + 7 : ℕ) : ℝ)) :=
  (PolyBd.natCast_id_add 7).congr' fun n => by push_cast; ring

/-- Closing polynomial bounds of the error constants. -/
macro "pbr" : tactic => `(tactic| repeat (first
  | with_reducible exact pb_card _ | with_reducible exact pb_rS _ | with_reducible exact pb_rT _
  | with_reducible exact pb_m1 | with_reducible exact pb_m
  | with_reducible exact PolyBd.const _ (KcB_nonneg _) | with_reducible exact PolyBd.const _ (LcB_nonneg _)
  | with_reducible exact PolyBd.const _ (pow_nonneg (KcB_nonneg _) _)
  | with_reducible exact PolyBd.const _ (mul_nonneg (by positivity) (pow_nonneg (KcB_nonneg _) _))
  | with_reducible exact PolyBd.const _ (by positivity)
  | with_reducible apply PolyBd.add | with_reducible apply PolyBd.mul | with_reducible apply PolyBd.pow
  | with_reducible apply PolyBd.max'))

theorem pb_momErr (C : ℝ) (ℓ₀ s : ℕ) : PolyBd (fun n : ℕ => momErr (n + 7) ℓ₀ C 1 0 s) := by
  simp only [momErr, epsCov, KB, add_zero, mul_one]
  pbr

theorem pb_MB (C : ℝ) (ℓ₀ r₀ : ℕ) : PolyBd (fun n : ℕ => MB (n + 7) ℓ₀ r₀ (KcB ℓ₀) (KB C (n + 7) 0)) := by
  simp only [MB, KB, add_zero]
  pbr

theorem pb_KC1 (C : ℝ) (ℓ₀ r₀ : ℕ) : PolyBd (fun n : ℕ => KC1 C (n + 7) ℓ₀ r₀) := by
  unfold KC1
  refine PolyBd.sum' _ fun r _ => ?_
  exact ((PolyBd.const _ (cumC_nonneg r)).mul (PolyBd.sum' _ fun s _ => pb_momErr C ℓ₀ s)).mul
    ((pb_MB C ℓ₀ r₀).pow r)

theorem two_div_wLo (C : ℝ) {m : ℕ} (hm : 2 ≤ m) : 2 / wLo C m = 8 * Real.exp C * ((m : ℝ) - 1) := by
  have h1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ m := (by exact_mod_cast hm)
    linarith
  have he := Real.exp_pos C
  unfold wLo; field_simp; ring

theorem pb_Kall (C : ℝ) (ℓ₀ r₀ : ℕ) : PolyBd (fun n : ℕ => Kall C (n + 7) ℓ₀ r₀) := by
  have hK := pb_KC1 C ℓ₀ r₀
  have habs : ∀ n : ℕ, |KC1 C (n + 7) ℓ₀ r₀| = KC1 C (n + 7) ℓ₀ r₀ := fun n => abs_of_nonneg (hK.1 n)
  refine PolyBd.congr' (f := fun n : ℕ => 6 * ((n + 7 : ℕ) : ℝ) * ((n + 7 : ℕ) : ℝ) + 2 * KC1 C (n + 7) ℓ₀ r₀ +
    6 * ((n + 7 : ℕ) : ℝ) * ((n + 7 : ℕ) : ℝ) * ((n + 7 : ℕ) : ℝ) * rS C (n + 7) + 20 * ((n + 7 : ℕ) : ℝ) +
    8 * Real.exp C * (((n + 7 : ℕ) : ℝ) - 1) + 1) ?_ fun n => by
      unfold Kall; rw [habs, two_div_wLo C (by omega)]
  have h8 : PolyBd (fun n : ℕ => 8 * Real.exp C * (((n + 7 : ℕ) : ℝ) - 1)) :=
    (PolyBd.const _ (by positivity)).mul pb_m1
  refine ((((PolyBd.add ?_ ?_).add ?_).add ?_).add h8).add (PolyBd.const 1 zero_le_one)
  · exact ((PolyBd.const 6 (by norm_num)).mul pb_m).mul pb_m
  · exact (PolyBd.const 2 (by norm_num)).mul hK
  · exact ((((PolyBd.const 6 (by norm_num)).mul pb_m).mul pb_m).mul pb_m).mul (pb_rS C)
  · exact (PolyBd.const 20 (by norm_num)).mul pb_m

/-- **The working precision**: `2 Kall ≤ 2^{c₁ + p₀ · size m}` for explicit constants. -/
theorem Kall_bd (C : ℝ) (ℓ₀ r₀ : ℕ) :
    ∃ c₁ p₀ : ℕ, ∀ m, 7 ≤ m → 2 * Kall C m ℓ₀ r₀ ≤ 2 ^ (c₁ + p₀ * Nat.size m) := by
  obtain ⟨-, K, q, hK⟩ := pb_Kall C ℓ₀ r₀
  refine ⟨Nat.size (2 * K) + 2 * q, q, fun m hm => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 7 := ⟨m - 7, by omega⟩
  have h1 := hK n
  have hn2 : (n : ℝ) + 2 ≤ 2 ^ (Nat.size (n + 7) + 2) := by
    have : n + 7 < 2 ^ Nat.size (n + 7) := Nat.lt_size_self _
    have h2 : ((n : ℝ) + 2) ≤ ((n + 7 : ℕ) : ℝ) := by push_cast; linarith
    have h3 : ((n + 7 : ℕ) : ℝ) < 2 ^ Nat.size (n + 7) := by exact_mod_cast this
    have h4 : (2 : ℝ) ^ Nat.size (n + 7) ≤ 2 ^ (Nat.size (n + 7) + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hK2 : (2 * K : ℝ) ≤ 2 ^ Nat.size (2 * K) := by
    have : 2 * K < 2 ^ Nat.size (2 * K) := Nat.lt_size_self _
    exact_mod_cast this.le
  calc 2 * Kall C (n + 7) ℓ₀ r₀ ≤ 2 * (K * ((n : ℝ) + 2) ^ q) := by linarith
    _ = (2 * K : ℝ) * ((n : ℝ) + 2) ^ q := by ring
    _ ≤ 2 ^ Nat.size (2 * K) * (2 ^ (Nat.size (n + 7) + 2)) ^ q := by
        gcongr
    _ = 2 ^ (Nat.size (2 * K) + 2 * q + q * Nat.size (n + 7)) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring

/-- **The `F_p` algorithm's specification**: with working precision `p + c₁ + p₀ · size m`, the log-error is at most
`2^{−p}` at every `C`-tame `y` on `m ≥ 7` vertices. -/
theorem FpAlg_spec (C : ℝ) {ℓ₀ : ℕ} (hℓ : Even ℓ₀) (r₀ : ℕ) :
    ∃ c₁ p₀ : ℕ, ∀ m, 7 ≤ m → ∀ y : Fin m → ℕ, Tame C y → ∀ c₀ : ℕ, C + 2 ≤ c₀ → ∀ p,
      lerr ((FpAlg c₀ (c₁ + p₀ * Nat.size m) ℓ₀ r₀ y p : ℚ) : ℝ)
        (formulaF (completeHost m) y (betaStar y) ℓ₀ r₀).re ≤ (1 / 2) ^ p := by
  obtain ⟨c₁, p₀, h⟩ := Kall_bd C ℓ₀ r₀
  exact ⟨c₁, p₀, fun m hm y ht c₀ hC p => FpAlg_lerr hm ht hC hℓ r₀ _ (h m hm) p⟩

end RegularSampling.Num
