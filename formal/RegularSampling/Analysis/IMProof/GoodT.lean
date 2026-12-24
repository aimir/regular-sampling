/-
  [IM] Lemma `quadform` (c) (from Theorem A.1 = [mother, Lemma 4.9]): a good `T` for `A = Q_w/(Λm)`. `T = A^{−1/2}`
  (`SqrtAux.sqrt_bounds`) is symmetric with `TᵀAT = 1` and `|T_jk − δ_jk A_jj^{−1/2}| ≤ ε/m`; then `T⁻¹ = AT`, and the
  row/column sums and the near-diagonal bounds for `T⁻¹` follow from `|A_jk| ≤ e^{6C}/m` (`j ≠ k`) and
  `A_jj ∈ [e^{−6C}/2, e^{6C}]`.
-/
import RegularSampling.Analysis.IMProof.QwBounds
import RegularSampling.Analysis.IMProof.SqrtBounds

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix

variable {m : ℕ}

/-- **[IM] Lemma `quadform` (c)** (from Theorem A.1): for `m ≥ m₀` there is a good `T` with a constant `K`
depending only on the parameters. -/
theorem exists_goodT (a b σ B C : ℝ) (hσ0 : 0 < σ) (_hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ K : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      ∃ T, GoodT (Qw G β) (bigLambda G y * m) K T := by
  obtain ⟨m₁, hwb⟩ := Qw_weight_bounds a b σ B C hσ0 hB hC
  obtain ⟨m₂, hdb⟩ := Qw_diag_bounds a b σ B C hσ0 hB hC
  set e6 := Real.exp (6 * C) with he6
  have he6p : 0 < e6 := Real.exp_pos _
  have he6m : Real.exp (-(6 * C)) = e6⁻¹ := by rw [he6, Real.exp_neg]
  set d := e6⁻¹ / 2 with hd
  have hd0 : 0 < d := by positivity
  set ε := e6 * (1 + e6 / d) / d * d ^ (-(1 : ℝ) / 2) with hε
  have hε0 : 0 ≤ ε := by positivity
  set K₁ := d ^ (-(1 : ℝ) / 2) + ε with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨max (max m₁ m₂) 12, K₁ + (e6 + e6) * K₁ + ε + (e6 * ε + e6 * K₁), fun m hm G y β hcore => ?_⟩
  have hm12 : (12 : ℝ) ≤ m := by exact_mod_cast (le_of_max_le_right hm)
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by linarith
  have hΛ := bigLambda_pos_of_core hcore hB hmpos
  set Λ := bigLambda G y with hΛdef
  set Q := Qw G β with hQ
  have hw := hwb m (by omega) G y β hcore
  have hdg := hdb m (by omega) G y β hcore
  have hs : 0 < Λ * m := mul_pos hΛ hmr
  set A := (Λ * m)⁻¹ • Q with hA
  have hAapp : ∀ j k, A j k = Q j k / (Λ * m) := fun j k => by
    simp [hA, div_eq_inv_mul]
  have hApd : A.PosDef := (Qw_posDef G β (by omega) hcore.host).smul (inv_pos.mpr hs)
  have hquadA : ∀ x : Fin m → ℝ, d * ∑ j, x j ^ 2 ≤ ∑ j, x j * (A *ᵥ x) j := fun x => by
    have h := Qw_quad_ge G β (by omega) hcore.host (wlo := e6⁻¹ * Λ) (by positivity)
      (fun j k => by rw [← he6m]; exact (hw j k).1) x
    have e : ∑ j, x j * (A *ᵥ x) j = (Λ * m)⁻¹ * ∑ j, x j * (Q *ᵥ x) j := by
      rw [hA, Matrix.smul_mulVec, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    have hS : 0 ≤ ∑ j, x j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
    have h2 : d * ∑ j, x j ^ 2 ≤ (Λ * m)⁻¹ * (e6⁻¹ * Λ * ((m : ℝ) - 6) * ∑ j, x j ^ 2) := by
      have e2 : (Λ * m)⁻¹ * (e6⁻¹ * Λ * ((m : ℝ) - 6) * ∑ j, x j ^ 2) =
          e6⁻¹ * (((m : ℝ) - 6) / m) * ∑ j, x j ^ 2 := by field_simp
      rw [e2, hd]
      have h3 : (1 : ℝ) / 2 ≤ ((m : ℝ) - 6) / m := by rw [le_div_iff₀ hmr]; linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (inv_pos.mpr he6p).le
      have h5 := mul_le_mul_of_nonneg_right h4 hS
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_left h (inv_pos.mpr hs).le)
  have hdiagA : ∀ j, d ≤ A j j := fun j => by rw [hAapp, hd, ← he6m]; exact (hdg j).1
  have hdiagA' : ∀ j, A j j ≤ e6 := fun j => by rw [hAapp]; exact (hdg j).2
  have hoffA : ∀ j k, j ≠ k → |A j k| ≤ e6 / m := fun j k hjk => by
    rw [hAapp, abs_div, abs_of_pos hs, div_le_div_iff₀ hs hmr]
    have hQ' : |Q j k| ≤ e6 * Λ := by
      simp only [hQ, Qw, hjk, ↓reduceIte]
      split_ifs
      · rw [abs_of_pos (mul_pos (lam_mem β j k).1 (by linarith [(lam_mem β j k).2]))]
        exact (hw j k).2
      · simp only [abs_zero]; positivity
    nlinarith
  obtain ⟨T, hTAT, hTsym, hnear0⟩ :=
    SqrtAux.sqrt_bounds A hApd hmpos hd0 he6p.le hd0 hquadA hdiagA hoffA
  have hnear : ∀ j k, |T j k - (if j = k then A j j ^ (-(1 : ℝ) / 2) else 0)| ≤ ε / m := fun j k => by
    have := hnear0 j k
    rwa [← hε] at this
  have hsymm : ∀ j k, T j k = T k j := fun j k => by
    have := congrFun (congrFun hTsym k) j
    simpa [Matrix.transpose_apply] using this
  have hAjj_pos : ∀ j, 0 < A j j := fun j => lt_of_lt_of_le hd0 (hdiagA j)
  have hrpow : ∀ j, A j j ^ (-(1 : ℝ) / 2) ≤ d ^ (-(1 : ℝ) / 2) := fun j =>
    Real.rpow_le_rpow_of_nonpos hd0 (hdiagA j) (by norm_num)
  have hentry : ∀ j k, |T j k| ≤ (if j = k then d ^ (-(1 : ℝ) / 2) else 0) + ε / m := fun j k => by
    have h := hnear j k
    have h2 : |T j k| ≤ |(if j = k then A j j ^ (-(1 : ℝ) / 2) else 0)| + ε / m := by
      have := abs_sub_abs_le_abs_sub (T j k) (if j = k then A j j ^ (-(1 : ℝ) / 2) else 0)
      linarith
    have h3 : |(if j = k then A j j ^ (-(1 : ℝ) / 2) else 0)| ≤ (if j = k then d ^ (-(1 : ℝ) / 2) else 0) := by
      split_ifs with hjk
      · subst hjk
        rw [abs_of_nonneg (Real.rpow_nonneg (hAjj_pos j).le _)]
        exact hrpow j
      · simp
    linarith
  have hrow : ∀ j, ∑ k, |T j k| ≤ K₁ := fun j => by
    calc ∑ k, |T j k| ≤ ∑ k, ((if j = k then d ^ (-(1 : ℝ) / 2) else 0) + ε / m) := sum_le_sum fun k _ => hentry j k
      _ = d ^ (-(1 : ℝ) / 2) + ε := by
          rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ _), sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          field_simp
  have hcolT : ∀ k, ∑ j, |T j k| ≤ K₁ := fun k => by
    simp only [hsymm _ k]; exact hrow k
  have hTinv : T⁻¹ = A * T := by
    refine Matrix.inv_eq_right_inv ?_
    have h := hTAT
    rw [hTsym] at h
    rw [← Matrix.mul_assoc]; exact h
  have hArow : ∀ j, ∑ l, |A j l| ≤ e6 + e6 := fun j => by
    rw [← Finset.add_sum_erase _ _ (mem_univ j), abs_of_pos (hAjj_pos j)]
    have h1 : ∑ l ∈ univ.erase j, |A j l| ≤ ∑ _l ∈ univ.erase j, e6 / m :=
      sum_le_sum fun l hl => hoffA j l (Ne.symm (ne_of_mem_erase hl))
    have h2 : ∑ _l ∈ univ.erase j, e6 / (m : ℝ) ≤ e6 := by
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_assoc', div_le_iff₀ hmr]
      have : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
      nlinarith
    linarith [hdiagA' j]
  refine ⟨T, ?_, fun j => (hrow j).trans ?_, fun k => (hcolT k).trans ?_, fun j => ?_, fun j k => ?_, fun j k => ?_⟩
  · rw [← hA]; exact hTAT
  · have : 0 ≤ (e6 + e6) * K₁ + ε + (e6 * ε + e6 * K₁) := by positivity
    linarith
  · have : 0 ≤ (e6 + e6) * K₁ + ε + (e6 * ε + e6 * K₁) := by positivity
    linarith
  · rw [hTinv]
    calc ∑ k, |(A * T) j k| ≤ ∑ k, ∑ l, |A j l| * |T l k| := sum_le_sum fun k _ => by
          rw [Matrix.mul_apply]
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact sum_congr rfl fun l _ => abs_mul _ _
      _ = ∑ l, |A j l| * ∑ k, |T l k| := by rw [sum_comm]; exact sum_congr rfl fun l _ => by rw [mul_sum]
      _ ≤ ∑ l, |A j l| * K₁ := sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hrow l) (abs_nonneg _)
      _ = (∑ l, |A j l|) * K₁ := by rw [sum_mul]
      _ ≤ (e6 + e6) * K₁ := mul_le_mul_of_nonneg_right (hArow j) hK₁0
      _ ≤ _ := by
          have : 0 ≤ K₁ + ε + (e6 * ε + e6 * K₁) := by positivity
          linarith
  · have h := hnear j k
    have e : Q j j / (Λ * m) = A j j := (hAapp j j).symm
    rw [e]
    refine h.trans (div_le_div_of_nonneg_right ?_ hmr.le)
    have : 0 ≤ K₁ + (e6 + e6) * K₁ + (e6 * ε + e6 * K₁) := by positivity
    linarith
  · rw [hTinv, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (mem_univ j)]
    have e : Q j j / (Λ * m) = A j j := (hAapp j j).symm
    rw [e]
    have hsplit : A j j * T j k - (if j = k then A j j ^ ((1 : ℝ) / 2) else 0) =
        A j j * (T j k - (if j = k then A j j ^ (-(1 : ℝ) / 2) else 0)) := by
      split_ifs with hjk
      · have : A j j * A j j ^ (-(1 : ℝ) / 2) = A j j ^ ((1 : ℝ) / 2) := by
          have h1 := Real.rpow_add (hAjj_pos j) 1 (-(1 : ℝ) / 2)
          rw [Real.rpow_one] at h1
          rw [← h1]; norm_num
        rw [mul_sub, this]
      · ring
    have hrest : |∑ l ∈ univ.erase j, A j l * T l k| ≤ e6 / m * K₁ := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l ∈ univ.erase j, |A j l * T l k| ≤ ∑ l ∈ univ.erase j, e6 / m * |T l k| :=
            sum_le_sum fun l hl => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hoffA j l (Ne.symm (ne_of_mem_erase hl))) (abs_nonneg _)
        _ ≤ ∑ l, e6 / m * |T l k| := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun l _ _ => by positivity
        _ = e6 / m * ∑ l, |T l k| := by rw [mul_sum]
        _ ≤ e6 / m * K₁ := mul_le_mul_of_nonneg_left (hcolT k) (by positivity)
    have hmain : |A j j * (T j k - (if j = k then A j j ^ (-(1 : ℝ) / 2) else 0))| ≤ e6 * (ε / m) := by
      rw [abs_mul, abs_of_pos (hAjj_pos j)]
      exact mul_le_mul (hdiagA' j) (hnear j k) (abs_nonneg _) he6p.le
    calc |A j j * T j k + ∑ l ∈ univ.erase j, A j l * T l k - (if j = k then A j j ^ ((1 : ℝ) / 2) else 0)|
        = |A j j * (T j k - (if j = k then A j j ^ (-(1 : ℝ) / 2) else 0)) + ∑ l ∈ univ.erase j, A j l * T l k| := by
          rw [← hsplit]; ring_nf
      _ ≤ e6 * (ε / m) + e6 / m * K₁ := (abs_add_le _ _).trans (add_le_add hmain hrest)
      _ = (e6 * ε + e6 * K₁) / m := by ring
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ hmr.le
          have : 0 ≤ K₁ + (e6 + e6) * K₁ + ε := by positivity
          linarith

/-- [IM] Theorem A.1's case `n_⊥ = 0` from the weight bounds alone: for `K_m` minus at most two edges with
`w_jk ∈ [e^{−6C}L, e^{6C}L]`, there is a good `T` for `Q_w/(Lm)`. -/
theorem goodT_of_weights (C : ℝ) :
    ∃ m₀ : ℕ, ∃ K : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (β : Fin m → ℝ) (L : ℝ), 0 < L → G.IsNearComplete 2 →
      (∀ j k, Real.exp (-(6 * C)) * L ≤ lam β j k * (1 - lam β j k) ∧
        lam β j k * (1 - lam β j k) ≤ Real.exp (6 * C) * L) →
      ∃ T, GoodT (Qw G β) (L * m) K T := by
  set e6 := Real.exp (6 * C) with he6
  have he6p : 0 < e6 := Real.exp_pos _
  have he6m : Real.exp (-(6 * C)) = e6⁻¹ := by rw [he6, Real.exp_neg]
  set d := e6⁻¹ / 2 with hd
  have hd0 : 0 < d := by positivity
  set ε := e6 * (1 + e6 / d) / d * d ^ (-(1 : ℝ) / 2) with hε
  have hε0 : 0 ≤ ε := by positivity
  set K₁ := d ^ (-(1 : ℝ) / 2) + ε with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨12, K₁ + (e6 + e6) * K₁ + ε + (e6 * ε + e6 * K₁), fun m hm G β Λ hΛ hG hw => ?_⟩
  have hm12 : (12 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by linarith
  set Q := Qw G β with hQ
  have hdg : ∀ j, e6⁻¹ / 2 ≤ Q j j / (Λ * m) ∧ Q j j / (Λ * m) ≤ e6 := fun j => by
    have hQjj : Q j j = ∑ l ∈ univ.filter (fun l => G.adj j l = true), lam β j l * (1 - lam β j l) := by
      simp [hQ, Qw]
    have hcard : ((univ.filter fun l => G.adj j l = true).card : ℝ) = hostDeg G j := rfl
    have hdeg1 : (m : ℝ) ≤ hostDeg G j + 3 := by exact_mod_cast hostDeg_ge G hG j
    have hdeg2 : (hostDeg G j : ℝ) ≤ m := by
      have : hostDeg G j ≤ m := (card_le_univ _).trans (by simp)
      exact_mod_cast this
    have hlo : (hostDeg G j : ℝ) * (e6⁻¹ * Λ) ≤ Q j j := by
      rw [hQjj, ← hcard, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun l _ => by rw [← he6m]; exact (hw j l).1
    have hhi : Q j j ≤ (hostDeg G j : ℝ) * (e6 * Λ) := by
      rw [hQjj, ← hcard, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun l _ => (hw j l).2
    have hs : 0 < Λ * m := mul_pos hΛ hmr
    have hei : 0 < e6⁻¹ := inv_pos.mpr he6p
    constructor
    · rw [le_div_iff₀ hs]
      have : (m : ℝ) / 2 ≤ hostDeg G j := by linarith
      nlinarith [mul_le_mul_of_nonneg_right this (mul_pos hei hΛ).le]
    · rw [div_le_iff₀ hs]
      nlinarith [mul_le_mul_of_nonneg_right hdeg2 (mul_pos he6p hΛ).le]
  have hs : 0 < Λ * m := mul_pos hΛ hmr
  set A := (Λ * m)⁻¹ • Q with hA
  have hAapp : ∀ j k, A j k = Q j k / (Λ * m) := fun j k => by
    simp [hA, div_eq_inv_mul]
  have hApd : A.PosDef := (Qw_posDef G β (by omega) hG).smul (inv_pos.mpr hs)
  have hquadA : ∀ x : Fin m → ℝ, d * ∑ j, x j ^ 2 ≤ ∑ j, x j * (A *ᵥ x) j := fun x => by
    have h := Qw_quad_ge G β (by omega) hG (wlo := e6⁻¹ * Λ) (by positivity)
      (fun j k => by rw [← he6m]; exact (hw j k).1) x
    have e : ∑ j, x j * (A *ᵥ x) j = (Λ * m)⁻¹ * ∑ j, x j * (Q *ᵥ x) j := by
      rw [hA, Matrix.smul_mulVec, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    have hS : 0 ≤ ∑ j, x j ^ 2 := sum_nonneg fun j _ => sq_nonneg _
    have h2 : d * ∑ j, x j ^ 2 ≤ (Λ * m)⁻¹ * (e6⁻¹ * Λ * ((m : ℝ) - 6) * ∑ j, x j ^ 2) := by
      have e2 : (Λ * m)⁻¹ * (e6⁻¹ * Λ * ((m : ℝ) - 6) * ∑ j, x j ^ 2) =
          e6⁻¹ * (((m : ℝ) - 6) / m) * ∑ j, x j ^ 2 := by field_simp
      rw [e2, hd]
      have h3 : (1 : ℝ) / 2 ≤ ((m : ℝ) - 6) / m := by rw [le_div_iff₀ hmr]; linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (inv_pos.mpr he6p).le
      have h5 := mul_le_mul_of_nonneg_right h4 hS
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_left h (inv_pos.mpr hs).le)
  have hdiagA : ∀ j, d ≤ A j j := fun j => by rw [hAapp, hd]; exact (hdg j).1
  have hdiagA' : ∀ j, A j j ≤ e6 := fun j => by rw [hAapp]; exact (hdg j).2
  have hoffA : ∀ j k, j ≠ k → |A j k| ≤ e6 / m := fun j k hjk => by
    rw [hAapp, abs_div, abs_of_pos hs, div_le_div_iff₀ hs hmr]
    have hQ' : |Q j k| ≤ e6 * Λ := by
      simp only [hQ, Qw, hjk, ↓reduceIte]
      split_ifs
      · rw [abs_of_pos (mul_pos (lam_mem β j k).1 (by linarith [(lam_mem β j k).2]))]
        exact (hw j k).2
      · simp only [abs_zero]; positivity
    nlinarith
  obtain ⟨T, hTAT, hTsym, hnear0⟩ :=
    SqrtAux.sqrt_bounds A hApd hmpos hd0 he6p.le hd0 hquadA hdiagA hoffA
  have hnear : ∀ j k, |T j k - (if j = k then A j j ^ (-(1 : ℝ) / 2) else 0)| ≤ ε / m := fun j k => by
    have := hnear0 j k
    rwa [← hε] at this
  have hsymm : ∀ j k, T j k = T k j := fun j k => by
    have := congrFun (congrFun hTsym k) j
    simpa [Matrix.transpose_apply] using this
  have hAjj_pos : ∀ j, 0 < A j j := fun j => lt_of_lt_of_le hd0 (hdiagA j)
  have hrpow : ∀ j, A j j ^ (-(1 : ℝ) / 2) ≤ d ^ (-(1 : ℝ) / 2) := fun j =>
    Real.rpow_le_rpow_of_nonpos hd0 (hdiagA j) (by norm_num)
  have hentry : ∀ j k, |T j k| ≤ (if j = k then d ^ (-(1 : ℝ) / 2) else 0) + ε / m := fun j k => by
    have h := hnear j k
    have h2 : |T j k| ≤ |(if j = k then A j j ^ (-(1 : ℝ) / 2) else 0)| + ε / m := by
      have := abs_sub_abs_le_abs_sub (T j k) (if j = k then A j j ^ (-(1 : ℝ) / 2) else 0)
      linarith
    have h3 : |(if j = k then A j j ^ (-(1 : ℝ) / 2) else 0)| ≤ (if j = k then d ^ (-(1 : ℝ) / 2) else 0) := by
      split_ifs with hjk
      · subst hjk
        rw [abs_of_nonneg (Real.rpow_nonneg (hAjj_pos j).le _)]
        exact hrpow j
      · simp
    linarith
  have hrow : ∀ j, ∑ k, |T j k| ≤ K₁ := fun j => by
    calc ∑ k, |T j k| ≤ ∑ k, ((if j = k then d ^ (-(1 : ℝ) / 2) else 0) + ε / m) := sum_le_sum fun k _ => hentry j k
      _ = d ^ (-(1 : ℝ) / 2) + ε := by
          rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ _), sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          field_simp
  have hcolT : ∀ k, ∑ j, |T j k| ≤ K₁ := fun k => by
    simp only [hsymm _ k]; exact hrow k
  have hTinv : T⁻¹ = A * T := by
    refine Matrix.inv_eq_right_inv ?_
    have h := hTAT
    rw [hTsym] at h
    rw [← Matrix.mul_assoc]; exact h
  have hArow : ∀ j, ∑ l, |A j l| ≤ e6 + e6 := fun j => by
    rw [← Finset.add_sum_erase _ _ (mem_univ j), abs_of_pos (hAjj_pos j)]
    have h1 : ∑ l ∈ univ.erase j, |A j l| ≤ ∑ _l ∈ univ.erase j, e6 / m :=
      sum_le_sum fun l hl => hoffA j l (Ne.symm (ne_of_mem_erase hl))
    have h2 : ∑ _l ∈ univ.erase j, e6 / (m : ℝ) ≤ e6 := by
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_assoc', div_le_iff₀ hmr]
      have : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
      nlinarith
    linarith [hdiagA' j]
  refine ⟨T, ?_, fun j => (hrow j).trans ?_, fun k => (hcolT k).trans ?_, fun j => ?_, fun j k => ?_, fun j k => ?_⟩
  · rw [← hA]; exact hTAT
  · have : 0 ≤ (e6 + e6) * K₁ + ε + (e6 * ε + e6 * K₁) := by positivity
    linarith
  · have : 0 ≤ (e6 + e6) * K₁ + ε + (e6 * ε + e6 * K₁) := by positivity
    linarith
  · rw [hTinv]
    calc ∑ k, |(A * T) j k| ≤ ∑ k, ∑ l, |A j l| * |T l k| := sum_le_sum fun k _ => by
          rw [Matrix.mul_apply]
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact sum_congr rfl fun l _ => abs_mul _ _
      _ = ∑ l, |A j l| * ∑ k, |T l k| := by rw [sum_comm]; exact sum_congr rfl fun l _ => by rw [mul_sum]
      _ ≤ ∑ l, |A j l| * K₁ := sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hrow l) (abs_nonneg _)
      _ = (∑ l, |A j l|) * K₁ := by rw [sum_mul]
      _ ≤ (e6 + e6) * K₁ := mul_le_mul_of_nonneg_right (hArow j) hK₁0
      _ ≤ _ := by
          have : 0 ≤ K₁ + ε + (e6 * ε + e6 * K₁) := by positivity
          linarith
  · have h := hnear j k
    have e : Q j j / (Λ * m) = A j j := (hAapp j j).symm
    rw [e]
    refine h.trans (div_le_div_of_nonneg_right ?_ hmr.le)
    have : 0 ≤ K₁ + (e6 + e6) * K₁ + (e6 * ε + e6 * K₁) := by positivity
    linarith
  · rw [hTinv, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (mem_univ j)]
    have e : Q j j / (Λ * m) = A j j := (hAapp j j).symm
    rw [e]
    have hsplit : A j j * T j k - (if j = k then A j j ^ ((1 : ℝ) / 2) else 0) =
        A j j * (T j k - (if j = k then A j j ^ (-(1 : ℝ) / 2) else 0)) := by
      split_ifs with hjk
      · have : A j j * A j j ^ (-(1 : ℝ) / 2) = A j j ^ ((1 : ℝ) / 2) := by
          have h1 := Real.rpow_add (hAjj_pos j) 1 (-(1 : ℝ) / 2)
          rw [Real.rpow_one] at h1
          rw [← h1]; norm_num
        rw [mul_sub, this]
      · ring
    have hrest : |∑ l ∈ univ.erase j, A j l * T l k| ≤ e6 / m * K₁ := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l ∈ univ.erase j, |A j l * T l k| ≤ ∑ l ∈ univ.erase j, e6 / m * |T l k| :=
            sum_le_sum fun l hl => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hoffA j l (Ne.symm (ne_of_mem_erase hl))) (abs_nonneg _)
        _ ≤ ∑ l, e6 / m * |T l k| := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun l _ _ => by positivity
        _ = e6 / m * ∑ l, |T l k| := by rw [mul_sum]
        _ ≤ e6 / m * K₁ := mul_le_mul_of_nonneg_left (hcolT k) (by positivity)
    have hmain : |A j j * (T j k - (if j = k then A j j ^ (-(1 : ℝ) / 2) else 0))| ≤ e6 * (ε / m) := by
      rw [abs_mul, abs_of_pos (hAjj_pos j)]
      exact mul_le_mul (hdiagA' j) (hnear j k) (abs_nonneg _) he6p.le
    calc |A j j * T j k + ∑ l ∈ univ.erase j, A j l * T l k - (if j = k then A j j ^ ((1 : ℝ) / 2) else 0)|
        = |A j j * (T j k - (if j = k then A j j ^ (-(1 : ℝ) / 2) else 0)) + ∑ l ∈ univ.erase j, A j l * T l k| := by
          rw [← hsplit]; ring_nf
      _ ≤ e6 * (ε / m) + e6 / m * K₁ := (abs_add_le _ _).trans (add_le_add hmain hrest)
      _ = (e6 * ε + e6 * K₁) / m := by ring
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ hmr.le
          have : 0 ≤ K₁ + (e6 + e6) * K₁ + ε := by positivity
          linarith

end MainAux

end RegularSampling.IM
