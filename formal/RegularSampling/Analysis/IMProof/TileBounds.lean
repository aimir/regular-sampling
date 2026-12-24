/-
  Size bounds for the shifted exponent of [IM] §4.3 (Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731),
  Lemma `redistribution`: with `λ_jk(1 − λ_jk) ≤ e₆Λ`,
  * `|λ̃_jk − λ_jk| ≤ 2e₆Λ(|z_j| + |z_k|)`, `|A_j| ≤ 2e₆Λ(m|z_j| + Σ_k|z_k|)`, `|B_jk| ≤ 4e₆Λ(|z_j| + |z_k|)`;
  * for `Π = T P T⁻¹` (good `T`): row sums `≤ K²`, column sums `≤ 2K²`, and `|Π_ai| ≤ 2K²/m` for `a ∈ J`;
  * hence `|(ΠᵀA)_j| ≤ 2K² max_{l∉J}|A_l| + (2K²/m) Σ_l |A_l|`, and similarly for the row sums of `ΠᵀMΠ`.
-/
import RegularSampling.Analysis.IMProof.TileExp
import RegularSampling.Analysis.IMProof.TileMat

namespace RegularSampling.IM

namespace IBoundAux

open Finset Matrix Complex FlCAux MainAux

variable {m : ℕ}

section Edges

variable {G : Host m} {β z : Fin m → ℝ} {Λ e6 : ℝ}

theorem regime_adj (hreg : ∀ p ∈ FourierAux.edges G, Regime (lam β p.1 p.2) (z p.1 + z p.2)) {j k : Fin m}
    (h : G.adj j k = true) : Regime (lam β j k) (z j + z k) := by
  rcases lt_trichotomy j k with hjk | hjk | hjk
  · exact hreg (j, k) (FourierAux.mem_edges.2 ⟨hjk, h⟩)
  · subst hjk; rw [G.loopless] at h; exact absurd h (by simp)
  · have := hreg (k, j) (FourierAux.mem_edges.2 ⟨hjk, by rw [G.symm]; exact h⟩)
    simpa [lam_symm, add_comm] using this

theorem norm_lamT_sub (hl : ∀ j k, lam β j k * (1 - lam β j k) ≤ e6 * Λ)
    (hreg : ∀ p ∈ FourierAux.edges G, Regime (lam β p.1 p.2) (z p.1 + z p.2)) {j k : Fin m}
    (h : G.adj j k = true) : ‖lamT β z j k - lam β j k‖ ≤ 2 * (e6 * Λ) * (|z j| + |z k|) := by
  have hm := lam_mem β j k
  have h1 := norm_lamTil_sub_le hm.1.le hm.2.le (regime_adj hreg h)
  unfold lamT
  refine h1.trans ?_
  have h2 : |z j + z k| ≤ |z j| + |z k| := abs_add_le _ _
  have h0 : 0 ≤ lam β j k * (1 - lam β j k) := mul_nonneg hm.1.le (by linarith [hm.2])
  have h3 : lam β j k * (1 - lam β j k) ≤ e6 * Λ := hl j k
  have he : 0 ≤ e6 * Λ := h0.trans h3
  calc 2 * (lam β j k * (1 - lam β j k)) * |z j + z k| ≤ 2 * (e6 * Λ) * |z j + z k| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ 2 * (e6 * Λ) * (|z j| + |z k|) := mul_le_mul_of_nonneg_left h2 (by linarith)

theorem norm_Avec_le (hl : ∀ j k, lam β j k * (1 - lam β j k) ≤ e6 * Λ)
    (hreg : ∀ p ∈ FourierAux.edges G, Regime (lam β p.1 p.2) (z p.1 + z p.2)) (j : Fin m) :
    ‖Avec G β z j‖ ≤ 2 * (e6 * Λ) * (m * |z j| + ∑ k, |z k|) := by
  have hm := lam_mem β j j
  have he : 0 ≤ e6 * Λ := (mul_nonneg hm.1.le (by linarith [hm.2])).trans (hl j j)
  unfold Avec
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ univ.filter (fun k => G.adj j k = true), ‖I * (lamT β z j k - lam β j k)‖
      ≤ ∑ k ∈ univ.filter (fun k => G.adj j k = true), 2 * (e6 * Λ) * (|z j| + |z k|) :=
        sum_le_sum fun k hk => by
          rw [norm_mul, Complex.norm_I, one_mul]
          exact norm_lamT_sub hl hreg (mem_filter.1 hk).2
    _ ≤ ∑ k, 2 * (e6 * Λ) * (|z j| + |z k|) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = 2 * (e6 * Λ) * (m * |z j| + ∑ k, |z k|) := by
        rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem norm_Bco_le (hl : ∀ j k, lam β j k * (1 - lam β j k) ≤ e6 * Λ)
    (hreg : ∀ p ∈ FourierAux.edges G, Regime (lam β p.1 p.2) (z p.1 + z p.2)) (j k : Fin m) :
    ‖Bco G β z j k‖ ≤ 4 * (e6 * Λ) * (|z j| + |z k|) := by
  have hm := lam_mem β j k
  have he : 0 ≤ e6 * Λ := (mul_nonneg hm.1.le (by linarith [hm.2])).trans (hl j k)
  unfold Bco
  split_ifs with hjk
  · have hadj := (FourierAux.mem_edges.1 hjk).2
    have h1 := norm_lamT_sub hl hreg hadj
    have hdisc := lamTil_disc hm.1 hm.2 (regime_adj hreg hadj)
    have hlt : ‖lamT β z j k‖ ≤ 1.55 := by
      unfold lamT
      rcases hdisc with h | h
      · linarith [h.1]
      · have := norm_le_norm_add_norm_sub' (lamTil (lam β j k) (z j + z k)) 1
        rw [norm_one] at this
        have e : ‖(1 : ℂ) - lamTil (lam β j k) (z j + z k)‖ = ‖lamTil (lam β j k) (z j + z k) - 1‖ := norm_sub_rev _ _
        linarith [h.1]
    have e : lamT β z j k * (1 - lamT β z j k) - lam β j k * (1 - lam β j k) =
        (lamT β z j k - lam β j k) * (1 - lamT β z j k - lam β j k) := by ring
    rw [norm_div, norm_neg, e, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h3 : ‖1 - lamT β z j k - (lam β j k : ℂ)‖ ≤ 4 := by
      have : ‖(lam β j k : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm.1]; exact hm.2.le
      calc ‖1 - lamT β z j k - (lam β j k : ℂ)‖ ≤ ‖(1 : ℂ) - lamT β z j k‖ + ‖(lam β j k : ℂ)‖ := norm_sub_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖lamT β z j k‖) + 1 := by gcongr; exact norm_sub_le _ _
        _ ≤ 4 := by rw [norm_one]; linarith
    have h4 : 0 ≤ |z j| + |z k| := by positivity
    calc ‖lamT β z j k - lam β j k‖ * ‖1 - lamT β z j k - (lam β j k : ℂ)‖ / 2
        ≤ (2 * (e6 * Λ) * (|z j| + |z k|)) * 4 / 2 := by gcongr
      _ = 4 * (e6 * Λ) * (|z j| + |z k|) := by ring
  · rw [norm_zero]; positivity

end Edges

/-! ### `Π = T P T⁻¹` -/

section Pi

variable {Q : Matrix (Fin m) (Fin m) ℝ} {s K : ℝ} {T : Matrix (Fin m) (Fin m) ℝ}

theorem PiM_apply (T : Matrix (Fin m) (Fin m) ℝ) (J : Finset (Fin m)) (a i : Fin m) :
    PiM T J a i = ∑ c, (if c ∈ J then 0 else T a c * T⁻¹ c i) := by
  unfold PiM
  rw [Matrix.mul_apply]
  exact sum_congr rfl fun c _ => by rw [mul_Pm_apply]; split_ifs <;> simp

theorem abs_PiM_le (T : Matrix (Fin m) (Fin m) ℝ) (J : Finset (Fin m)) (a i : Fin m) :
    |PiM T J a i| ≤ ∑ c, |T a c| * |T⁻¹ c i| := by
  rw [PiM_apply]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  split_ifs
  · simp; positivity
  · rw [abs_mul]

theorem PiM_row (hT : GoodT Q s K T) (J : Finset (Fin m)) (a : Fin m) : ∑ i, |PiM T J a i| ≤ K ^ 2 := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (goodT_entry_le hT a a)
  calc ∑ i, |PiM T J a i| ≤ ∑ i, ∑ c, |T a c| * |T⁻¹ c i| := sum_le_sum fun i _ => abs_PiM_le T J a i
    _ = ∑ c, |T a c| * ∑ i, |T⁻¹ c i| := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ c, |T a c| * K := sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hT.rowInv c) (abs_nonneg _)
    _ = (∑ c, |T a c|) * K := by rw [sum_mul]
    _ ≤ K * K := mul_le_mul_of_nonneg_right (hT.row a) hK
    _ = K ^ 2 := by ring

theorem PiM_col (hT : GoodT Q s K T) (J : Finset (Fin m)) (i : Fin m) : ∑ a, |PiM T J a i| ≤ 2 * K ^ 2 := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (goodT_entry_le hT i i)
  calc ∑ a, |PiM T J a i| ≤ ∑ a, ∑ c, |T a c| * |T⁻¹ c i| := sum_le_sum fun a _ => abs_PiM_le T J a i
    _ = ∑ c, (∑ a, |T a c|) * |T⁻¹ c i| := by rw [sum_comm]; simp only [sum_mul]
    _ ≤ ∑ c, K * |T⁻¹ c i| := sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hT.col c) (abs_nonneg _)
    _ = K * ∑ c, |T⁻¹ c i| := by rw [mul_sum]
    _ ≤ K * (2 * K) := mul_le_mul_of_nonneg_left (goodT_inv_col hT i) hK
    _ = 2 * K ^ 2 := by ring

theorem PiM_J (hT : GoodT Q s K T) (J : Finset (Fin m)) {a : Fin m} (ha : a ∈ J) (i : Fin m) :
    |PiM T J a i| ≤ 2 * K ^ 2 / m := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (goodT_entry_le hT a a)
  rw [PiM_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ c, |(if c ∈ J then 0 else T a c * T⁻¹ c i)| ≤ ∑ c, K / m * |T⁻¹ c i| := sum_le_sum fun c _ => by
        split_ifs with hc
        · simp; positivity
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (goodT_offdiag hT (fun h => hc (h ▸ ha))) (abs_nonneg _)
    _ = K / m * ∑ c, |T⁻¹ c i| := by rw [mul_sum]
    _ ≤ K / m * (2 * K) := mul_le_mul_of_nonneg_left (goodT_inv_col hT i) (by positivity)
    _ = 2 * K ^ 2 / m := by ring

/-- **The redistributed linear coefficients**: `|(ΠᵀA)_j| ≤ 2K² max_{l∉J}|A_l| + (2K²/m) Σ_l |A_l|`. -/
theorem norm_PiT_le (hT : GoodT Q s K T) (J : Finset (Fin m)) (A : Fin m → ℂ) {X₁ X₂ : ℝ} (hX₁ : 0 ≤ X₁)
    (hout : ∀ l, l ∉ J → ‖A l‖ ≤ X₁) (hsum : ∑ l, ‖A l‖ ≤ X₂) (j : Fin m) :
    ‖∑ l, (PiM T J l j : ℂ) * A l‖ ≤ 2 * K ^ 2 * X₁ + 2 * K ^ 2 / m * X₂ := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (goodT_entry_le hT j j)
  refine (norm_sum_le _ _).trans ?_
  have hsplit : ∀ l, ‖(PiM T J l j : ℂ) * A l‖ ≤
      (if l ∈ J then 0 else |PiM T J l j| * X₁) + (if l ∈ J then 2 * K ^ 2 / m * ‖A l‖ else 0) := fun l => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    split_ifs with hl
    · simp only [zero_add]
      exact mul_le_mul_of_nonneg_right (PiM_J hT J hl j) (norm_nonneg _)
    · simp only [add_zero]
      exact mul_le_mul_of_nonneg_left (hout l hl) (abs_nonneg _)
  refine (sum_le_sum fun l _ => hsplit l).trans ?_
  rw [sum_add_distrib]
  have h1 : ∑ l, (if l ∈ J then 0 else |PiM T J l j| * X₁) ≤ 2 * K ^ 2 * X₁ := by
    calc ∑ l, (if l ∈ J then 0 else |PiM T J l j| * X₁) ≤ ∑ l, |PiM T J l j| * X₁ := sum_le_sum fun l _ => by
          split_ifs
          · positivity
          · exact le_rfl
      _ = (∑ l, |PiM T J l j|) * X₁ := by rw [sum_mul]
      _ ≤ 2 * K ^ 2 * X₁ := mul_le_mul_of_nonneg_right (PiM_col hT J j) hX₁
  have h2 : ∑ l, (if l ∈ J then 2 * K ^ 2 / m * ‖A l‖ else 0) ≤ 2 * K ^ 2 / m * X₂ := by
    calc ∑ l, (if l ∈ J then 2 * K ^ 2 / m * ‖A l‖ else 0) ≤ ∑ l, 2 * K ^ 2 / m * ‖A l‖ :=
          sum_le_sum fun l _ => by
            split_ifs
            · exact le_rfl
            · positivity
      _ = 2 * K ^ 2 / m * ∑ l, ‖A l‖ := by rw [mul_sum]
      _ ≤ 2 * K ^ 2 / m * X₂ := mul_le_mul_of_nonneg_left hsum (by positivity)
  linarith

/-- `Σ_a |Π_ai| f(a) ≤ 2K² Y₁ + (2K²/m) Y₂` for `f ≥ 0` with `f ≤ Y₁` off `J` and `Σ f ≤ Y₂`. -/
theorem sum_PiM_weight_le (hT : GoodT Q s K T) (J : Finset (Fin m)) (f : Fin m → ℝ) (hf : ∀ a, 0 ≤ f a)
    {Y₁ Y₂ : ℝ} (hY₁ : 0 ≤ Y₁) (hout : ∀ a, a ∉ J → f a ≤ Y₁) (hsum : ∑ a, f a ≤ Y₂) (i : Fin m) :
    ∑ a, |PiM T J a i| * f a ≤ 2 * K ^ 2 * Y₁ + 2 * K ^ 2 / m * Y₂ := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (goodT_entry_le hT i i)
  have hsplit : ∀ a, |PiM T J a i| * f a ≤
      (if a ∈ J then 0 else |PiM T J a i| * Y₁) + (if a ∈ J then 2 * K ^ 2 / m * f a else 0) := fun a => by
    split_ifs with ha
    · simp only [zero_add]; exact mul_le_mul_of_nonneg_right (PiM_J hT J ha i) (hf a)
    · simp only [add_zero]; exact mul_le_mul_of_nonneg_left (hout a ha) (abs_nonneg _)
  refine (sum_le_sum fun a _ => hsplit a).trans ?_
  rw [sum_add_distrib]
  have h1 : ∑ a, (if a ∈ J then 0 else |PiM T J a i| * Y₁) ≤ 2 * K ^ 2 * Y₁ := by
    calc ∑ a, (if a ∈ J then 0 else |PiM T J a i| * Y₁) ≤ ∑ a, |PiM T J a i| * Y₁ := sum_le_sum fun a _ => by
          split_ifs
          · positivity
          · exact le_rfl
      _ = (∑ a, |PiM T J a i|) * Y₁ := by rw [sum_mul]
      _ ≤ 2 * K ^ 2 * Y₁ := mul_le_mul_of_nonneg_right (PiM_col hT J i) hY₁
  have h2 : ∑ a, (if a ∈ J then 2 * K ^ 2 / m * f a else 0) ≤ 2 * K ^ 2 / m * Y₂ := by
    calc ∑ a, (if a ∈ J then 2 * K ^ 2 / m * f a else 0) ≤ ∑ a, 2 * K ^ 2 / m * f a :=
          sum_le_sum fun a _ => by
            split_ifs
            · exact le_rfl
            · have := hf a; positivity
      _ = 2 * K ^ 2 / m * ∑ a, f a := by rw [mul_sum]
      _ ≤ 2 * K ^ 2 / m * Y₂ := mul_le_mul_of_nonneg_left hsum (by positivity)
  linarith

theorem rowsum_pairMat_le (γ : Fin m → Fin m → ℂ) (a : Fin m) :
    ∑ b, ‖pairMat γ a b‖ ≤ 2 * ∑ l, (‖γ a l‖ + ‖γ l a‖) := by
  unfold pairMat
  have h1 : ∀ b, ‖γ a b + γ b a + (if a = b then ∑ l, (γ a l + γ l a) else 0)‖ ≤
      (‖γ a b‖ + ‖γ b a‖) + (if a = b then ∑ l, (‖γ a l‖ + ‖γ l a‖) else 0) := fun b => by
    refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
    split_ifs
    · exact (norm_sum_le _ _).trans (sum_le_sum fun l _ => norm_add_le _ _)
    · simp
  refine (sum_le_sum fun b _ => h1 b).trans ?_
  rw [sum_add_distrib, sum_ite_eq, if_pos (mem_univ _)]
  linarith

/-- **Row sums of `ΠᵀMΠ`**. -/
theorem rowsum_sandwich_le (hT : GoodT Q s K T) (J : Finset (Fin m)) (Mx : Matrix (Fin m) (Fin m) ℂ)
    {Y₁ Y₂ : ℝ} (hY₁ : 0 ≤ Y₁) (hout : ∀ a, a ∉ J → ∑ b, ‖Mx a b‖ ≤ Y₁) (hsum : ∑ a, ∑ b, ‖Mx a b‖ ≤ Y₂)
    (i : Fin m) :
    ∑ j, ‖((cplx (PiM T J)).transpose * Mx * cplx (PiM T J)) i j‖ ≤
      (2 * K ^ 2 * Y₁ + 2 * K ^ 2 / m * Y₂) * K ^ 2 := by
  have hrow : ∀ k, ∑ j, ‖cplx (PiM T J) k j‖ ≤ K ^ 2 := fun k => by
    simp only [cplx, Complex.norm_real, Real.norm_eq_abs]; exact PiM_row hT J k
  refine (rowsum_mul_le _ _ hrow i).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg K))
  calc ∑ k, ‖((cplx (PiM T J)).transpose * Mx) i k‖
      ≤ ∑ k, ∑ a, |PiM T J a i| * ‖Mx a k‖ := sum_le_sum fun k _ => by
        rw [Matrix.mul_apply]
        refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun a _ => ?_))
        simp [cplx, Matrix.transpose_apply, norm_mul, Complex.norm_real]
    _ = ∑ a, |PiM T J a i| * ∑ k, ‖Mx a k‖ := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ 2 * K ^ 2 * Y₁ + 2 * K ^ 2 / m * Y₂ :=
        sum_PiM_weight_le hT J (fun a => ∑ k, ‖Mx a k‖) (fun a => sum_nonneg fun _ _ => norm_nonneg _) hY₁
          hout hsum i

end Pi

end IBoundAux

end RegularSampling.IM
