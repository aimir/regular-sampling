/-
  [IM] §4.3 (Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731), Lemma `redistribution`: the
  coefficient data of the tile exponent `R̃` and of the base exponent `R`. With `λ_jk(1 − λ_jk) ≤ e₆Λ` and a base
  point `θ` with `|θ_j| ≤ X₀` off `J` and `Σ|θ_j| ≤ X₃`:
  * the redistributed linear coefficients are `≤ a + 4e₆K²Λ(mX₀ + 3X₃)`;
  * the redistributed quadratic coefficients have row and column sums `≤ 64e₆K⁴Λ(mX₀ + 3X₃)`;
  * the coefficients of order `≥ 3` are `≤ 72e₆Λ`.
-/
import RegularSampling.Analysis.IMProof.TileGauss
import RegularSampling.Analysis.IMProof.TileCmp

namespace RegularSampling.IM

namespace IBoundAux

open Finset Matrix Complex FlCAux MainAux CumAux

variable {m : ℕ}

theorem lamTil_zero (lam : ℝ) : lamTil lam 0 = lam := by
  unfold lamTil; simp

theorem regime_zero (lam : ℝ) : Regime lam 0 := Or.inr (Or.inr (by norm_num))

theorem norm_tcC_lam_le (β : Fin m → ℝ) (j k : Fin m) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    ‖tcC ℓ (lam β j k : ℂ)‖ ≤ 72 * (lam β j k * (1 - lam β j k)) := by
  have h := norm_tcC_lamTil_le (lam_mem β j k).1 (lam_mem β j k).2 (regime_zero _) ℓ hℓ
  rwa [lamTil_zero] at h

section Hyp

variable {G : Host m} {y : Fin m → ℕ} {β θ : Fin m → ℝ} {Λ e6 a X₀ X₃ : ℝ}
  {Q : Matrix (Fin m) (Fin m) ℝ} {s K : ℝ} {T : Matrix (Fin m) (Fin m) ℝ}

theorem sum_Avec_le (he : 0 ≤ e6 * Λ) (hl : ∀ j k, lam β j k * (1 - lam β j k) ≤ e6 * Λ)
    (hreg : ∀ p ∈ FourierAux.edges G, Regime (lam β p.1 p.2) (θ p.1 + θ p.2)) (hsum : ∑ j, |θ j| ≤ X₃) :
    ∑ l, ‖Avec G β θ l‖ ≤ 4 * (e6 * Λ) * m * X₃ := by
  calc ∑ l, ‖Avec G β θ l‖ ≤ ∑ l, 2 * (e6 * Λ) * (m * |θ l| + ∑ k, |θ k|) :=
        sum_le_sum fun l _ => norm_Avec_le hl hreg l
    _ = 4 * (e6 * Λ) * m * ∑ k, |θ k| := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ 4 * (e6 * Λ) * m * X₃ :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (mul_nonneg (by norm_num) he) (Nat.cast_nonneg _))

/-- The redistributed linear coefficients `α = ΠᵀA`. -/
theorem norm_alpha_le (hT : GoodT Q s K T) (J : Finset (Fin m)) (he : 0 ≤ e6 * Λ)
    (hl : ∀ j k, lam β j k * (1 - lam β j k) ≤ e6 * Λ)
    (hreg : ∀ p ∈ FourierAux.edges G, Regime (lam β p.1 p.2) (θ p.1 + θ p.2)) (hX₀ : 0 ≤ X₀)
    (hout : ∀ j, j ∉ J → |θ j| ≤ X₀) (hsum : ∑ j, |θ j| ≤ X₃) (hm : 0 < m) (j : Fin m) :
    ‖∑ l, (PiM T J l j : ℂ) * Avec G β θ l‖ ≤ 4 * e6 * K ^ 2 * Λ * (m * X₀ + 3 * X₃) := by
  have hX₃ : 0 ≤ X₃ := (sum_nonneg fun _ _ => abs_nonneg _).trans hsum
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hout' : ∀ l, l ∉ J → ‖Avec G β θ l‖ ≤ 2 * (e6 * Λ) * (m * X₀ + X₃) := fun l hlJ => by
    refine (norm_Avec_le hl hreg l).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    have h1 := mul_le_mul_of_nonneg_left (hout l hlJ) hmr.le
    linarith
  have hX₁ : 0 ≤ 2 * (e6 * Λ) * (m * X₀ + X₃) := by positivity
  refine (norm_PiT_le hT J (Avec G β θ) hX₁ hout' (sum_Avec_le he hl hreg hsum) j).trans (le_of_eq ?_)
  field_simp
  ring

theorem sum_alpha_le (hT : GoodT Q s K T) (J : Finset (Fin m)) (he : 0 ≤ e6 * Λ)
    (hl : ∀ j k, lam β j k * (1 - lam β j k) ≤ e6 * Λ)
    (hreg : ∀ p ∈ FourierAux.edges G, Regime (lam β p.1 p.2) (θ p.1 + θ p.2)) (hsum : ∑ j, |θ j| ≤ X₃) :
    ∑ j, ‖∑ l, (PiM T J l j : ℂ) * Avec G β θ l‖ ≤ K ^ 2 * (4 * (e6 * Λ) * m * X₃) := by
  calc ∑ j, ‖∑ l, (PiM T J l j : ℂ) * Avec G β θ l‖ ≤ ∑ j, ∑ l, |PiM T J l j| * ‖Avec G β θ l‖ :=
        sum_le_sum fun j _ => (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun l _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]))
    _ = ∑ l, (∑ j, |PiM T J l j|) * ‖Avec G β θ l‖ := by rw [sum_comm]; simp only [sum_mul]
    _ ≤ ∑ l, K ^ 2 * ‖Avec G β θ l‖ :=
        sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (PiM_row hT J l) (norm_nonneg _)
    _ = K ^ 2 * ∑ l, ‖Avec G β θ l‖ := by rw [mul_sum]
    _ ≤ K ^ 2 * (4 * (e6 * Λ) * m * X₃) :=
        mul_le_mul_of_nonneg_left (sum_Avec_le he hl hreg hsum) (sq_nonneg _)

theorem rowsum_pairMat_Bco_le (hl : ∀ j k, lam β j k * (1 - lam β j k) ≤ e6 * Λ)
    (hreg : ∀ p ∈ FourierAux.edges G, Regime (lam β p.1 p.2) (θ p.1 + θ p.2)) (a : Fin m) :
    ∑ b, ‖pairMat (Bco G β θ) a b‖ ≤ 16 * (e6 * Λ) * (m * |θ a| + ∑ k, |θ k|) := by
  refine (rowsum_pairMat_le _ a).trans ?_
  calc 2 * ∑ l, (‖Bco G β θ a l‖ + ‖Bco G β θ l a‖)
      ≤ 2 * ∑ l, (4 * (e6 * Λ) * (|θ a| + |θ l|) + 4 * (e6 * Λ) * (|θ l| + |θ a|)) := by
        gcongr with l
        · exact norm_Bco_le hl hreg a l
        · exact norm_Bco_le hl hreg l a
    _ = 16 * (e6 * Λ) * (m * |θ a| + ∑ k, |θ k|) := by
        have e : ∀ l, 4 * (e6 * Λ) * (|θ a| + |θ l|) + 4 * (e6 * Λ) * (|θ l| + |θ a|) =
            8 * (e6 * Λ) * |θ a| + 8 * (e6 * Λ) * |θ l| := fun l => by ring
        rw [sum_congr rfl fun l _ => e l, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← mul_sum]
        ring

theorem gamR_row_le (hT : GoodT Q s K T) (J : Finset (Fin m)) (he : 0 ≤ e6 * Λ)
    (hl : ∀ j k, lam β j k * (1 - lam β j k) ≤ e6 * Λ)
    (hreg : ∀ p ∈ FourierAux.edges G, Regime (lam β p.1 p.2) (θ p.1 + θ p.2)) (hX₀ : 0 ≤ X₀)
    (hout : ∀ j, j ∉ J → |θ j| ≤ X₀) (hsum : ∑ j, |θ j| ≤ X₃) (hm : 0 < m) (i : Fin m) :
    ∑ k, ‖((cplx (PiM T J)).transpose * pairMat (Bco G β θ) * cplx (PiM T J)) i k‖ ≤
      32 * e6 * K ^ 4 * Λ * (m * X₀ + 3 * X₃) := by
  have hX₃ : 0 ≤ X₃ := (sum_nonneg fun _ _ => abs_nonneg _).trans hsum
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hY₁ : 0 ≤ 16 * (e6 * Λ) * (m * X₀ + X₃) := by positivity
  have hout' : ∀ a, a ∉ J → ∑ b, ‖pairMat (Bco G β θ) a b‖ ≤ 16 * (e6 * Λ) * (m * X₀ + X₃) := fun a ha => by
    refine (rowsum_pairMat_Bco_le hl hreg a).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    have h1 := mul_le_mul_of_nonneg_left (hout a ha) hmr.le
    linarith
  have hsum' : ∑ a, ∑ b, ‖pairMat (Bco G β θ) a b‖ ≤ 32 * (e6 * Λ) * m * X₃ := by
    calc ∑ a, ∑ b, ‖pairMat (Bco G β θ) a b‖ ≤ ∑ a, 16 * (e6 * Λ) * (m * |θ a| + ∑ k, |θ k|) :=
          sum_le_sum fun a _ => rowsum_pairMat_Bco_le hl hreg a
      _ = 32 * (e6 * Λ) * m * ∑ k, |θ k| := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 32 * (e6 * Λ) * m * X₃ :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg (mul_nonneg (by norm_num) he) hmr.le)
  refine (rowsum_sandwich_le hT J _ hY₁ hout' hsum' i).trans (le_of_eq ?_)
  field_simp
  ring

theorem gamR_rowsum_le (hT : GoodT Q s K T) (J : Finset (Fin m)) (he : 0 ≤ e6 * Λ)
    (hl : ∀ j k, lam β j k * (1 - lam β j k) ≤ e6 * Λ)
    (hreg : ∀ p ∈ FourierAux.edges G, Regime (lam β p.1 p.2) (θ p.1 + θ p.2)) (hX₀ : 0 ≤ X₀)
    (hout : ∀ j, j ∉ J → |θ j| ≤ X₀) (hsum : ∑ j, |θ j| ≤ X₃) (hm : 0 < m) (i : Fin m) :
    ∑ k, ‖gamR G β θ (PiM T J) i k‖ ≤ 64 * e6 * K ^ 4 * Λ * (m * X₀ + 3 * X₃) := by
  unfold gamR
  refine (polar_row_le _ i).trans ?_
  have := gamR_row_le hT J he hl hreg hX₀ hout hsum hm i
  linarith

theorem gamR_colsum_le (hT : GoodT Q s K T) (J : Finset (Fin m)) (he : 0 ≤ e6 * Λ)
    (hl : ∀ j k, lam β j k * (1 - lam β j k) ≤ e6 * Λ)
    (hreg : ∀ p ∈ FourierAux.edges G, Regime (lam β p.1 p.2) (θ p.1 + θ p.2)) (hX₀ : 0 ≤ X₀)
    (hout : ∀ j, j ∉ J → |θ j| ≤ X₀) (hsum : ∑ j, |θ j| ≤ X₃) (hm : 0 < m) (k : Fin m) :
    ∑ j, ‖gamR G β θ (PiM T J) j k‖ ≤ 64 * e6 * K ^ 4 * Λ * (m * X₀ + 3 * X₃) := by
  unfold gamR
  refine (polar_col_le _ (sandwich_symm _ _ (pairMat_symm _)) k).trans ?_
  have := gamR_row_le hT J he hl hreg hX₀ hout hsum hm k
  linarith

/-- **`RGHyp` for the tile exponent.** -/
theorem rgHyp_tile (hT : GoodT Q s K T) (J : Finset (Fin m)) (he : 0 ≤ e6 * Λ)
    (hl : ∀ j k, lam β j k * (1 - lam β j k) ≤ e6 * Λ)
    (hreg : ∀ p ∈ FourierAux.edges G, Regime (lam β p.1 p.2) (θ p.1 + θ p.2)) (hX₀ : 0 ≤ X₀)
    (hout : ∀ j, j ∉ J → |θ j| ≤ X₀) (hsum : ∑ j, |θ j| ≤ X₃) (hm : 0 < m)
    (hδ : ∀ j, |delta G y β j| ≤ a) :
    RGHyp (FourierAux.edges G) (linR G y β θ (PiM T J)) (gamR G β θ (PiM T J)) (fun q => lamT β θ q.1 q.2)
      (a + 4 * e6 * K ^ 2 * Λ * (m * X₀ + 3 * X₃)) (64 * e6 * K ^ 4 * Λ * (m * X₀ + 3 * X₃)) (72 * e6 * Λ) where
  lt q hq := (FourierAux.mem_edges.1 hq).1
  lin j := by
    unfold linR
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_alpha_le hT J he hl hreg hX₀ hout hsum hm j))
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hδ j
  row i := gamR_rowsum_le hT J he hl hreg hX₀ hout hsum hm i
  col k := gamR_colsum_le hT J he hl hreg hX₀ hout hsum hm k
  good q hq := lamTil_good (lam_mem β q.1 q.2).1 (lam_mem β q.1 q.2).2 (hreg q hq)
  coef q hq k hk := by
    have h := norm_tcC_lamTil_le (lam_mem β q.1 q.2).1 (lam_mem β q.1 q.2).2 (hreg q hq) k (by omega)
    have := hl q.1 q.2
    unfold lamT
    linarith
  cL0 := by linarith

/-- **`RGHyp` for the base exponent** (`ℓ = iδ`, `γ = 0`, `μ = λ`). -/
theorem rgHyp_base (he : 0 ≤ e6 * Λ) (hl : ∀ j k, lam β j k * (1 - lam β j k) ≤ e6 * Λ)
    (hδ : ∀ j, |delta G y β j| ≤ a) :
    RGHyp (FourierAux.edges G) (fun j => Complex.I * delta G y β j) (fun _ _ => 0)
      (fun q => (lam β q.1 q.2 : ℂ)) a 0 (72 * e6 * Λ) where
  lt q hq := (FourierAux.mem_edges.1 hq).1
  lin j := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hδ j
  row i := by simp
  col k := by simp
  good q _ := lam_good (lam_mem β q.1 q.2).1.le (lam_mem β q.1 q.2).2.le
  coef q _ k hk := by
    have h := norm_tcC_lam_le β q.1 q.2 k (by omega)
    have := hl q.1 q.2
    linarith
  cL0 := by linarith

end Hyp

end IBoundAux

end RegularSampling.IM
