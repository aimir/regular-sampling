/-
  Covariance bounds for the forms `b_p = τ^{1/2}(T′_{p₁·} + T′_{p₂·})` under `X ~ N(0, I/τ)` ([IM] (covarbounds) and
  the proof of Lemma `cumdifference`; Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731):
  `Cov(b_p, b_q) = Σ_j (T′_{p₁j} + T′_{p₂j})(T′_{q₁j} + T′_{q₂j})`. For `T′` with entries `≤ K` and off-diagonal entries
  `≤ K/m` (a good `T`, or `T P`):
  * `|Cov(b_p, b_q)| ≤ 12K² gK(p, q)`;
  * the change `T → T P_{J^c}` moves it by `≤ 12K² gK(p, q)(Σ_{v∈p∪q} 1[v ∈ J] + |J|/m)` (the sum over `j ∈ J`).
-/
import RegularSampling.Analysis.IMProof.TileCum
import RegularSampling.Analysis.IMProof.TileMat

namespace RegularSampling.IM

namespace IBoundAux

open Finset Matrix MainAux CumAux

variable {m : ℕ}

theorem covL_bT (T' : Matrix (Fin m) (Fin m) ℝ) {τ : ℝ} (hτ : 0 < τ) (p q : Fin m × Fin m) :
    covL (τ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) (bT T' τ p) (bT T' τ q) =
      ((∑ j, (T' p.1 j + T' p.2 j) * (T' q.1 j + T' q.2 j) : ℝ) : ℂ) := by
  unfold covL bT
  have hs : ((Real.sqrt τ : ℝ) : ℂ) * ((Real.sqrt τ : ℝ) : ℂ) * ((τ⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hτ.le, ← Complex.ofReal_mul, mul_inv_cancel₀ hτ.ne',
      Complex.ofReal_one]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (mem_univ j) h)]
  simp only [↓reduceIte]
  linear_combination ((T' p.1 j : ℂ) + T' p.2 j) * ((T' q.1 j : ℂ) + T' q.2 j) * hs

/-- Entry bounds for `T′`: all `≤ K`, off-diagonal `≤ K/m`. -/
structure EntryB (T' : Matrix (Fin m) (Fin m) ℝ) (K : ℝ) : Prop where
  le : ∀ j k, |T' j k| ≤ K
  off : ∀ j k, j ≠ k → |T' j k| ≤ K / m

theorem entryB_of_goodT {Q : Matrix (Fin m) (Fin m) ℝ} {s K : ℝ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : GoodT Q s K T) : EntryB T K :=
  ⟨goodT_entry_le hT, fun _ _ h => goodT_offdiag hT h⟩

theorem entryB_mul_Pm {T : Matrix (Fin m) (Fin m) ℝ} {K : ℝ} (hT : EntryB T K) (hK : 0 ≤ K) (J : Finset (Fin m)) :
    EntryB (T * Pm J) K := by
  have hm : 0 ≤ K / m := div_nonneg hK (Nat.cast_nonneg _)
  refine ⟨fun j k => ?_, fun j k h => ?_⟩ <;> rw [mul_Pm_apply] <;> split_ifs
  · simpa using hK
  · exact hT.le j k
  · simpa using hm
  · exact hT.off j k h

/-- `Σ_{j∈S} |T′_aj||T′_bj|` for `a ≠ b`: at most `K²/m (1[a∈S] + 1[b∈S]) + K²|S|/m²`. -/
theorem cross_ne {T' : Matrix (Fin m) (Fin m) ℝ} {K : ℝ} (hT : EntryB T' K) (hK : 0 ≤ K) (S : Finset (Fin m))
    {a b : Fin m} (hab : a ≠ b) :
    ∑ j ∈ S, |T' a j| * |T' b j| ≤
      K ^ 2 / m * ((if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0)) + K ^ 2 * S.card / (m : ℝ) ^ 2 := by
  have hm : 0 ≤ (K / m) := div_nonneg hK (Nat.cast_nonneg _)
  have hpt : ∀ j ∈ S, |T' a j| * |T' b j| ≤ (if j = a then K * (K / m) else 0) + (if j = b then K / m * K else 0) +
      K / m * (K / m) := fun j _ => by
    by_cases hja : j = a
    · subst hja
      simp only [↓reduceIte, hab, if_false, add_zero]
      have := mul_le_mul (hT.le j j) (hT.off b j (Ne.symm hab)) (abs_nonneg _) hK
      nlinarith [mul_nonneg hm hm]
    · by_cases hjb : j = b
      · subst hjb
        simp only [hja, ↓reduceIte, zero_add]
        have := mul_le_mul (hT.off a j (Ne.symm hja)) (hT.le j j) (abs_nonneg _) hm
        nlinarith [mul_nonneg hm hm]
      · simp only [hja, hjb, ↓reduceIte, zero_add]
        exact mul_le_mul (hT.off a j (Ne.symm hja)) (hT.off b j (Ne.symm hjb)) (abs_nonneg _) hm
  refine (sum_le_sum hpt).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', sum_const, nsmul_eq_mul]
  by_cases hm0 : (m : ℝ) = 0
  · simp [hm0]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp only [ha, hb, ↓reduceIte] <;> field_simp <;> ring

/-- `Σ_{j∈S} |T′_aj|² ≤ K² 1[a∈S] + K²|S|/m²`. -/
theorem cross_eq {T' : Matrix (Fin m) (Fin m) ℝ} {K : ℝ} (hT : EntryB T' K) (hK : 0 ≤ K) (S : Finset (Fin m))
    (a : Fin m) :
    ∑ j ∈ S, |T' a j| * |T' a j| ≤ K ^ 2 * (if a ∈ S then 1 else 0) + K ^ 2 * S.card / (m : ℝ) ^ 2 := by
  have hm : 0 ≤ (K / m) := div_nonneg hK (Nat.cast_nonneg _)
  have hpt : ∀ j ∈ S, |T' a j| * |T' a j| ≤ (if j = a then K * K else 0) + K / m * (K / m) := fun j _ => by
    by_cases hja : j = a
    · subst hja
      simp only [↓reduceIte]
      have := mul_le_mul (hT.le j j) (hT.le j j) (abs_nonneg _) hK
      nlinarith [mul_nonneg hm hm]
    · simp only [hja, ↓reduceIte, zero_add]
      exact mul_le_mul (hT.off a j (Ne.symm hja)) (hT.off a j (Ne.symm hja)) (abs_nonneg _) hm
  refine (sum_le_sum hpt).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_ite_eq', sum_const, nsmul_eq_mul,
    show (if a ∈ S then K * K else 0) = K ^ 2 * (if a ∈ S then 1 else 0) by split_ifs <;> ring]
  by_cases hm0 : (m : ℝ) = 0
  · simp [hm0]
  field_simp

/-- The general cross bound over a set `S`, uniform in whether `a = b`. -/
theorem cross_le {T' : Matrix (Fin m) (Fin m) ℝ} {K : ℝ} (hT : EntryB T' K) (hK : 0 ≤ K) (hm : 0 < m)
    (S : Finset (Fin m)) (a b : Fin m) :
    ∑ j ∈ S, |T' a j| * |T' b j| ≤ K ^ 2 * (if a = b then 1 else 1 / (m : ℝ)) *
      ((if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) + (S.card : ℝ) / m) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hia : (0 : ℝ) ≤ if a ∈ S then 1 else 0 := by split_ifs <;> norm_num
  have hib : (0 : ℝ) ≤ if b ∈ S then 1 else 0 := by split_ifs <;> norm_num
  have hS : (0 : ℝ) ≤ (S.card : ℝ) / m := by positivity
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  by_cases hab : a = b
  · subst hab
    refine (cross_eq hT hK S a).trans ?_
    simp only [↓reduceIte, mul_one]
    have h1 : K ^ 2 * (S.card : ℝ) / (m : ℝ) ^ 2 ≤ K ^ 2 * ((S.card : ℝ) / m) := by
      rw [div_le_iff₀ (by positivity)]
      have e : K ^ 2 * ((S.card : ℝ) / m) * (m : ℝ) ^ 2 = K ^ 2 * S.card * m := by field_simp
      rw [e]
      have : (0 : ℝ) ≤ K ^ 2 * S.card := by positivity
      nlinarith
    nlinarith
  · refine (cross_ne hT hK S hab).trans (le_of_eq ?_)
    simp only [hab, ↓reduceIte]
    field_simp

theorem w_le_gK (hm : 0 < m) {p q : Fin m × Fin m} {a b : Fin m} (ha : a = p.1 ∨ a = p.2) (hb : b = q.1 ∨ b = q.2) :
    (if a = b then 1 else 1 / (m : ℝ)) ≤ gK p q := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  unfold gK
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso; apply h2; subst h1
    rcases ha with rfl | rfl <;> rcases hb with h | h <;> simp [h]
  · rw [div_le_one (by positivity)]; exact hm1
  · exact le_rfl

/-- `|Σ_{j∈S} (x_{p₁j} + x_{p₂j})(x_{q₁j} + x_{q₂j})| ≤ Σ over the four cross terms`. -/
theorem abs_sum_pair_le (x : Matrix (Fin m) (Fin m) ℝ) (S : Finset (Fin m)) (p q : Fin m × Fin m) :
    |∑ j ∈ S, (x p.1 j + x p.2 j) * (x q.1 j + x q.2 j)| ≤
      ∑ j ∈ S, |x p.1 j| * |x q.1 j| + ∑ j ∈ S, |x p.1 j| * |x q.2 j| + ∑ j ∈ S, |x p.2 j| * |x q.1 j| +
        ∑ j ∈ S, |x p.2 j| * |x q.2 j| := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  have h1 := abs_add_le (x p.1 j) (x p.2 j)
  have h2 := abs_add_le (x q.1 j) (x q.2 j)
  calc |x p.1 j + x p.2 j| * |x q.1 j + x q.2 j| ≤ (|x p.1 j| + |x p.2 j|) * (|x q.1 j| + |x q.2 j|) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- **(covarbounds)** for the forms of `T′`: `|Cov(b_p, b_q)| ≤ 12K² gK(p, q)`. -/
theorem cov_bT_le {T' : Matrix (Fin m) (Fin m) ℝ} {K : ℝ} (hT : EntryB T' K) (hK : 0 ≤ K) (hm : 0 < m) {τ : ℝ}
    (hτ : 0 < τ) (p q : Fin m × Fin m) :
    ‖covL (τ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) (bT T' τ p) (bT T' τ q)‖ ≤ 12 * K ^ 2 * gK p q := by
  rw [covL_bT T' hτ, Complex.norm_real, Real.norm_eq_abs]
  have hS := abs_sum_pair_le T' univ p q
  have hc : ∀ a b : Fin m, (a = p.1 ∨ a = p.2) → (b = q.1 ∨ b = q.2) →
      ∑ j ∈ univ, |T' a j| * |T' b j| ≤ 3 * K ^ 2 * gK p q := fun a b ha hb => by
    refine (cross_le hT hK hm univ a b).trans ?_
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    have e : (if a ∈ (univ : Finset (Fin m)) then (1 : ℝ) else 0) + (if b ∈ (univ : Finset (Fin m)) then 1 else 0) +
        ((univ : Finset (Fin m)).card : ℝ) / m = 3 := by
      simp only [mem_univ, ↓reduceIte, card_univ, Fintype.card_fin]
      rw [div_self hmr.ne']; norm_num
    rw [e]
    have := w_le_gK hm ha hb
    nlinarith [sq_nonneg K]
  have := hc p.1 q.1 (Or.inl rfl) (Or.inl rfl)
  have := hc p.1 q.2 (Or.inl rfl) (Or.inr rfl)
  have := hc p.2 q.1 (Or.inr rfl) (Or.inl rfl)
  have := hc p.2 q.2 (Or.inr rfl) (Or.inr rfl)
  linarith

/-- **The change of forms `T → T P_{J^c}`**: the covariances move by `≤ 12K² gK(p, q)(Σ_{v∈p∪q} 1[v ∈ J] + |J|/m)`. -/
theorem cov_bT_diff_le {T : Matrix (Fin m) (Fin m) ℝ} {K : ℝ} (hT : EntryB T K) (hK : 0 ≤ K) (hm : 0 < m)
    (J : Finset (Fin m)) {τ : ℝ} (hτ : 0 < τ) (p q : Fin m × Fin m) :
    ‖covL (τ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) (bT T τ p) (bT T τ q) -
        covL (τ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) (bT (T * Pm J) τ p) (bT (T * Pm J) τ q)‖ ≤
      12 * K ^ 2 * gK p q * ((if p.1 ∈ J then 1 else 0) + (if p.2 ∈ J then 1 else 0) +
        (if q.1 ∈ J then 1 else 0) + (if q.2 ∈ J then 1 else 0) + (J.card : ℝ) / m) := by
  rw [covL_bT T hτ, covL_bT _ hτ, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hdiff : ∑ j, (T p.1 j + T p.2 j) * (T q.1 j + T q.2 j) -
      ∑ j, ((T * Pm J) p.1 j + (T * Pm J) p.2 j) * ((T * Pm J) q.1 j + (T * Pm J) q.2 j) =
      ∑ j ∈ J, (T p.1 j + T p.2 j) * (T q.1 j + T q.2 j) := by
    rw [← sum_sub_distrib, ← sum_filter_add_sum_filter_not univ (fun j => j ∈ J)]
    have h1 : ∑ j ∈ univ.filter (fun j => j ∈ J), ((T p.1 j + T p.2 j) * (T q.1 j + T q.2 j) -
        ((T * Pm J) p.1 j + (T * Pm J) p.2 j) * ((T * Pm J) q.1 j + (T * Pm J) q.2 j)) =
        ∑ j ∈ J, (T p.1 j + T p.2 j) * (T q.1 j + T q.2 j) := by
      rw [filter_mem_eq_inter, univ_inter]
      exact sum_congr rfl fun j hj => by simp [mul_Pm_apply, hj]
    have h2 : ∑ j ∈ univ.filter (fun j => ¬ j ∈ J), ((T p.1 j + T p.2 j) * (T q.1 j + T q.2 j) -
        ((T * Pm J) p.1 j + (T * Pm J) p.2 j) * ((T * Pm J) q.1 j + (T * Pm J) q.2 j)) = 0 :=
      sum_eq_zero fun j hj => by
        rw [mem_filter] at hj
        simp [mul_Pm_apply, hj.2]
    rw [h1, h2, add_zero]
  rw [hdiff]
  have hS := abs_sum_pair_le T J p q
  set I := (if p.1 ∈ J then (1 : ℝ) else 0) + (if p.2 ∈ J then 1 else 0) + (if q.1 ∈ J then 1 else 0) +
    (if q.2 ∈ J then 1 else 0) with hI
  have hind : ∀ v : Fin m, (0 : ℝ) ≤ if v ∈ J then 1 else 0 := fun v => by split_ifs <;> norm_num
  have hc : ∀ a b : Fin m, (a = p.1 ∨ a = p.2) → (b = q.1 ∨ b = q.2) →
      ∑ j ∈ J, |T a j| * |T b j| ≤ K ^ 2 * gK p q * (I + (J.card : ℝ) / m) := fun a b ha hb => by
    refine (cross_le hT hK hm J a b).trans ?_
    have hw := w_le_gK hm ha hb
    have hab : (if a ∈ J then (1 : ℝ) else 0) + (if b ∈ J then 1 else 0) ≤ I := by
      rw [hI]
      have h1 := hind p.1; have h2 := hind p.2; have h3 := hind q.1; have h4 := hind q.2
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> linarith
    have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
    have h0 : 0 ≤ (if a ∈ J then (1 : ℝ) else 0) + (if b ∈ J then 1 else 0) + (J.card : ℝ) / m := by
      have := hind a
      have := hind b
      have : (0 : ℝ) ≤ (J.card : ℝ) / m := by positivity
      linarith
    have e1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hK2) h0
    have e2 : K ^ 2 * gK p q * ((if a ∈ J then 1 else 0) + (if b ∈ J then 1 else 0) + (J.card : ℝ) / m) ≤
        K ^ 2 * gK p q * (I + (J.card : ℝ) / m) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hK2 (gK_nonneg p q))
    exact e1.trans e2
  have := hc p.1 q.1 (Or.inl rfl) (Or.inl rfl)
  have := hc p.1 q.2 (Or.inl rfl) (Or.inr rfl)
  have := hc p.2 q.1 (Or.inr rfl) (Or.inl rfl)
  have := hc p.2 q.2 (Or.inr rfl) (Or.inr rfl)
  have hI0 : 0 ≤ I := by
    rw [hI]
    have := hind p.1
    have := hind p.2
    have := hind q.1
    have := hind q.2
    linarith
  have hX : 0 ≤ K ^ 2 * gK p q * (I + (J.card : ℝ) / m) :=
    mul_nonneg (mul_nonneg (sq_nonneg K) (gK_nonneg p q)) (add_nonneg hI0 (by positivity))
  linarith

end IBoundAux

end RegularSampling.IM
