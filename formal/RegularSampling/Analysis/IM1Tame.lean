/-
  II.1 (IM1): [IM] Theorem 1.2 on `K_m` at `β = β*(y)`. A tame sequence has `δ = 0`, so `count_formula` applies with
  `a = b = 0`; then `N = F e^θ` with `N ∈ ℕ` and `F ≠ 0` (`Q_w` is positive definite), so `N > 0` and
  `Re F = N Re e^{−θ}` is within `2‖θ‖N ≤ 4‖θ‖ Re F` of `N`. (No reality of `F` is needed.)
-/
import RegularSampling.Analysis.NearReg

namespace RegularSampling.IM

open Finset

variable {m : ℕ}

theorem hostDeg_complete (j : Fin m) : hostDeg (completeHost m) j = m - 1 := by
  unfold hostDeg
  have : (univ.filter fun k => (completeHost m).adj j k = true) = univ.erase j := by
    ext k; simp [completeHost, ne_comm]
  rw [this, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]

theorem completeHost_nearComplete (e : ℕ) : (completeHost m).IsNearComplete e := by
  unfold Host.IsNearComplete
  have : (univ.filter fun p : Fin m × Fin m => p.1 < p.2 ∧ (completeHost m).adj p.1 p.2 = false) = ∅ := by
    ext p; simp only [completeHost, mem_filter, mem_univ, true_and, decide_eq_false_iff_not, not_not,
      Finset.notMem_empty, iff_false, not_and]
    intro h1 h2; rw [h2] at h1; exact lt_irrefl _ h1
  rw [this, card_empty]; exact Nat.zero_le _

/-- A tame sequence on `K_m` (`m ≥ 2`) satisfies [IM]'s hypotheses at `β*(y)` with `a = b = 0`. -/
theorem imHyp_of_IIone (hm : 2 ≤ m) {σ B C : ℝ} {y : Fin m → ℕ} (hy : IIone σ B C y) :
    IMHyp 2 0 0 σ B C (completeHost m) y (betaStar y) := by
  obtain ⟨heven, ⟨hdelta, hspread⟩, hdens, hlam⟩ := hy
  have hdeg : ∀ j, degMap (betaStar y) j = y j := fun j => by
    have := hdelta j; rw [delta_complete] at this; linarith
  refine ⟨fun j => ?_, heven, fun j => ?_, completeHost_nearComplete 2, hspread, fun j => by simp [hdelta j],
    by simp [hdelta], hdens, hlam⟩
  · have hne : (univ.erase j).Nonempty := by
      obtain ⟨k, hk⟩ : ∃ k : Fin m, k ≠ j := by
        by_cases h : j.val = 0
        · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
        · exact ⟨⟨0, by omega⟩, fun e => h (by rw [← e])⟩
      exact ⟨k, mem_erase.2 ⟨hk, mem_univ k⟩⟩
    have : (0 : ℝ) < y j := by
      rw [← hdeg j]; unfold degMap; exact sum_pos (fun k _ => logistic_pos' _) hne
    exact_mod_cast this
  · rw [hostDeg_complete]
    have : (y j : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
      rw [← hdeg j]; unfold degMap
      calc ∑ k ∈ univ.erase j, logistic (betaStar y j + betaStar y k) ≤ ∑ k ∈ univ.erase j, (1 : ℝ) :=
            sum_le_sum fun k _ => (SwapAux.logistic_lt_one' _).le
        _ = ((m - 1 : ℕ) : ℝ) := by
            rw [sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast this

/-- **II.1 (IM1)**: [IM] Theorem 1.2 on `K_m` at `β = β*(y)` (so `δ = 0`). `F_p` is real-part positive, and
`|N − Re F_p| ≤ c m^{−p} Re F_p`. Follows from `count_formula`. -/
theorem im1_tame (p : ℕ) (hp : 1 ≤ p) (σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ y : Fin m → ℕ, IIone σ B C y →
      0 < FpSeq p σ y ∧ |(count (completeHost m) y : ℝ) - FpSeq p σ y| ≤ c * (m : ℝ) ^ (-(p : ℝ)) * FpSeq p σ y := by
  obtain ⟨m₀, c, h⟩ := count_formula p hp 0 0 σ B C hσ0 hσ1 hB hC
  set c' := max c 0 with hc'
  have hc'0 : 0 ≤ c' := le_max_right _ _
  refine ⟨max (max m₀ (⌈4 * c'⌉₊ + 1)) 7, 4 * c', fun m hm y hy => ?_⟩
  have hm₀ : m₀ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)
  have hm₁ : ⌈4 * c'⌉₊ + 1 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm)
  have hm₇ : 7 ≤ m := le_trans (le_max_right _ _) hm
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  set t := c' * (m : ℝ) ^ (-(p : ℝ)) with ht
  have ht0 : 0 ≤ t := mul_nonneg hc'0 (Real.rpow_nonneg (by linarith) _)
  have ht4 : t ≤ 1 / 4 := by
    have h1 : (m : ℝ) ^ (-(p : ℝ)) ≤ (m : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hmr (neg_le_neg (by exact_mod_cast hp))
    rw [Real.rpow_neg_one] at h1
    have h2 : 4 * c' ≤ m := by
      have := Nat.le_ceil (4 * c')
      have : ((⌈4 * c'⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm₁
      push_cast at this; linarith
    have hm0 : (0 : ℝ) < m := by linarith
    calc t ≤ c' * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h1 hc'0
      _ ≤ 1 / 4 := by rw [← div_eq_mul_inv, div_le_iff₀ hm0]; linarith
  have hyp := imHyp_of_IIone (by omega) hy
  obtain ⟨θ, hθ, hcount⟩ := h m hm₀ _ y _ hyp
  have hθt : ‖θ‖ ≤ t := le_trans hθ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _))
  set F := formulaF (completeHost m) y (betaStar y) (ell0 p σ) (ell0 p σ - 2) with hFdef
  have hF : F ≠ 0 := MainAux.formulaF_ne_zero _ _ _ (MainAux.Qw_posDef _ _ hm₇ hyp.host) _ _
  have hFp : FpSeq p σ y = F.re := rfl
  rw [hFp]
  set N := count (completeHost m) y with hN
  have hN0 : (N : ℂ) ≠ 0 := by rw [hcount]; exact mul_ne_zero hF (Complex.exp_ne_zero _)
  have hNpos : (0 : ℝ) < N := by
    have : N ≠ 0 := by exact_mod_cast hN0
    exact_mod_cast Nat.pos_of_ne_zero this
  have hFeq : F = (N : ℂ) * Complex.exp (-θ) := by
    rw [hcount, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hre : F.re = (N : ℝ) * (Complex.exp (-θ)).re := by rw [hFeq]; simp [Complex.mul_re]
  have hE : |(Complex.exp (-θ)).re - 1| ≤ 2 * t := by
    have h1 := Complex.norm_exp_sub_one_le (x := -θ) (by rw [norm_neg]; linarith)
    have h2 := Complex.abs_re_le_norm (Complex.exp (-θ) - 1)
    rw [Complex.sub_re, Complex.one_re] at h2
    rw [norm_neg] at h1
    linarith
  rw [abs_le] at hE
  have hFre : (N : ℝ) / 2 ≤ F.re := by rw [hre]; nlinarith
  refine ⟨by linarith, ?_⟩
  rw [hre, show (N : ℝ) - N * (Complex.exp (-θ)).re = N * (1 - (Complex.exp (-θ)).re) by ring, abs_mul,
    abs_of_pos hNpos]
  have h3 : |1 - (Complex.exp (-θ)).re| ≤ 2 * t := by rw [abs_le]; constructor <;> linarith
  rw [← hre]
  calc (N : ℝ) * |1 - (Complex.exp (-θ)).re| ≤ N * (2 * t) := mul_le_mul_of_nonneg_left h3 hNpos.le
    _ = 4 * t * (N / 2) := by ring
    _ ≤ 4 * t * F.re := mul_le_mul_of_nonneg_left hFre (by linarith)
    _ = 4 * c' * (m : ℝ) ^ (-(p : ℝ)) * F.re := by rw [ht]; ring

end RegularSampling.IM
