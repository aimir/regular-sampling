/-
  Bounds on `Q_w` under `IMCore 2`: the weights `w_jk = λ_jk(1 − λ_jk)` lie in `[e^{−6C}Λ, e^{6C}Λ]` (`lambdarange`),
  the diagonal of `Q_w/(Λm)` lies in `[e^{−6C}/2, e^{6C}]`, and `xᵀQ_w x ≥ w_lo (m − 6)|x|²` for any lower bound `w_lo` of
  the weights (`K_m` minus at most two edges).
-/
import RegularSampling.Analysis.IMProof.Remove
import RegularSampling.Analysis.IMProof.Box
import RegularSampling.Analysis.IMProof.Asymp

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix

variable {m : ℕ}

theorem lam_mem (β : Fin m → ℝ) (j k : Fin m) : 0 < lam β j k ∧ lam β j k < 1 := by
  unfold lam logistic
  have := Real.exp_pos (β j + β k)
  exact ⟨div_pos this (by positivity), by rw [div_lt_one (by positivity)]; linarith⟩

/-- `w_jk = λ_jk(1 − λ_jk) ∈ [e^{−6C}Λ, e^{6C}Λ]` for `m ≥ m₀`. -/
theorem Qw_weight_bounds (a b σ B C : ℝ) (hσ0 : 0 < σ) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β → ∀ j l,
      Real.exp (-(6 * C)) * bigLambda G y ≤ lam β j l * (1 - lam β j l) ∧
        lam β j l * (1 - lam β j l) ≤ Real.exp (6 * C) * bigLambda G y := by
  obtain ⟨m₁, hlb⟩ := lam_bounds a b σ B C hσ0 hB hC
  refine ⟨m₁, fun m hm G y β hcore j l => ?_⟩
  have hd0 := density_nonneg G y
  have hd1 := density_le_one G y hcore.le_host
  obtain ⟨h1, h2, h3, h4⟩ := hlb m hm G y β hcore j l
  have hl := lam_mem β j l
  unfold bigLambda
  have e6 : Real.exp (-(6 * C)) = Real.exp (-(3 * C)) * Real.exp (-(3 * C)) := by
    rw [← Real.exp_add]; ring_nf
  have e6' : Real.exp (6 * C) = Real.exp (3 * C) * Real.exp (3 * C) := by rw [← Real.exp_add]; ring_nf
  constructor
  · calc Real.exp (-(6 * C)) * (density G y * (1 - density G y))
        = (Real.exp (-(3 * C)) * density G y) * (Real.exp (-(3 * C)) * (1 - density G y)) := by rw [e6]; ring
      _ ≤ lam β j l * (1 - lam β j l) := mul_le_mul h1 h3 (by positivity) hl.1.le
  · calc lam β j l * (1 - lam β j l)
        ≤ (Real.exp (3 * C) * density G y) * (Real.exp (3 * C) * (1 - density G y)) :=
          mul_le_mul h2 h4 (by linarith [hl.2]) (by positivity)
      _ = Real.exp (6 * C) * (density G y * (1 - density G y)) := by rw [e6']; ring

/-- **`xᵀQ_wx ≥ w_lo (m − 6)|x|²`** for `K_m` minus at most two edges, `m ≥ 7`, if `w_lo ≤ λ_jk(1 − λ_jk)`. -/
theorem Qw_quad_ge (G : Host m) (β : Fin m → ℝ) (hm : 7 ≤ m) (hG : G.IsNearComplete 2) {wlo : ℝ}
    (hwlo0 : 0 ≤ wlo) (hwlo : ∀ j k, wlo ≤ lam β j k * (1 - lam β j k)) (x : Fin m → ℝ) :
    wlo * ((m : ℝ) - 6) * ∑ j, x j ^ 2 ≤ ∑ j, x j * (Qw G β *ᵥ x) j := by
  set w : Fin m → Fin m → ℝ := fun j k => if G.adj j k = true then lam β j k * (1 - lam β j k) else 0 with hw
  have hwsymm : ∀ j k, w j k = w k j := fun j k => by simp only [hw, G.symm j k, lam_symm β j k]
  have hstar : ∑ j, x j * (Qw G β *ᵥ x) j = ∑ j, x j * (slap w).mulVec x j := by
    rw [Qw_eq_slap, ← hw]
  rw [hstar, MVAux.quad_form w hwsymm x]
  set S2 := ∑ j, x j ^ 2
  have hS2 : 0 ≤ S2 := sum_nonneg fun j _ => sq_nonneg _
  set g : Fin m × Fin m → ℝ := fun p => (x p.1 + x p.2) ^ 2
  have hlow : ∀ j k, k ≠ j → wlo * (x j + x k) ^ 2 - wlo * (if G.adj j k = true then 0 else (x j + x k) ^ 2) ≤
      w j k * (x j + x k) ^ 2 := by
    intro j k _
    by_cases h : G.adj j k = true
    · simp only [hw, h, ite_true, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right (hwlo j k) (sq_nonneg _)
    · simp [hw, h]
  have hpair : ∀ j k, j ≠ k → (x j + x k) ^ 2 ≤ 2 * S2 := by
    intro j k hjk
    have h1 : x j ^ 2 + x k ^ 2 ≤ S2 := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => x j ^ 2)
        (show ({j, k} : Finset (Fin m)) ⊆ univ from subset_univ _) (fun _ _ _ => sq_nonneg _)
      rwa [Finset.sum_pair hjk] at this
    nlinarith [sq_nonneg (x j - x k)]
  have hmiss : ∑ j, ∑ k ∈ univ.erase j, (if G.adj j k = true then 0 else (x j + x k) ^ 2) ≤ 4 * (2 * S2) := by
    have e : ∑ j, ∑ k ∈ univ.erase j, (if G.adj j k = true then 0 else (x j + x k) ^ 2) =
        ∑ p ∈ univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2 ∧ G.adj p.1 p.2 = false), g p := by
      rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.sum_erase_add _ _ (mem_univ j)]
      simp only [ne_eq, not_true_eq_false, false_and, ite_false, add_zero]
      apply Finset.sum_congr rfl; intro k hk
      have hkj : k ≠ j := ne_of_mem_erase hk
      by_cases h : G.adj j k = true
      · simp [h]
      · simp [h, Ne.symm hkj, g]
    rw [e]
    calc _ ≤ ∑ p ∈ univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2 ∧ G.adj p.1 p.2 = false), 2 * S2 :=
          Finset.sum_le_sum fun p hp => hpair p.1 p.2 (mem_filter.1 hp).2.1
      _ = _ * (2 * S2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (2 * S2) := by
          have := card_missing_le G hG
          gcongr; exact_mod_cast this
  have hfull := MVAux.sum_sq_pairs x
  have hsum : wlo * (2 * ((m : ℝ) - 2) * S2 + 2 * (∑ j, x j) ^ 2) - wlo * (4 * (2 * S2)) ≤
      ∑ j, ∑ k ∈ univ.erase j, w j k * (x j + x k) ^ 2 := by
    rw [← hfull]
    have := Finset.sum_le_sum fun j (_ : j ∈ univ) => Finset.sum_le_sum fun k (hk : k ∈ univ.erase j) =>
      hlow j k (ne_of_mem_erase hk)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at this
    have hm2 := mul_le_mul_of_nonneg_left hmiss hwlo0
    linarith
  have hsq := mul_nonneg hwlo0 (sq_nonneg (∑ j, x j))
  nlinarith

/-- The diagonal of `Q_w/(Λm)` lies in `[e^{−6C}/2, e^{6C}]` (from `lambdarange` and `m − 3 ≤ g_j ≤ m`). -/
theorem Qw_diag_bounds (a b σ B C : ℝ) (hσ0 : 0 < σ) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β → ∀ j,
      Real.exp (-(6 * C)) / 2 ≤ Qw G β j j / (bigLambda G y * m) ∧
        Qw G β j j / (bigLambda G y * m) ≤ Real.exp (6 * C) := by
  obtain ⟨m₁, hlb⟩ := lam_bounds a b σ B C hσ0 hB hC
  refine ⟨max m₁ 6, fun m hm G y β hcore j => ?_⟩
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hm6 : (6 : ℝ) ≤ m := by exact_mod_cast (by omega : 6 ≤ m)
  have hΛ := bigLambda_pos_of_core hcore hB hmpos
  have hd0 := density_nonneg G y
  have hd1 := density_le_one G y hcore.le_host
  have hterm : ∀ l, Real.exp (-(6 * C)) * bigLambda G y ≤ lam β j l * (1 - lam β j l) ∧
      lam β j l * (1 - lam β j l) ≤ Real.exp (6 * C) * bigLambda G y := fun l => by
    obtain ⟨h1, h2, h3, h4⟩ := hlb m (by omega) G y β hcore j l
    have hl := lam_mem β j l
    unfold bigLambda
    have e6 : Real.exp (-(6 * C)) = Real.exp (-(3 * C)) * Real.exp (-(3 * C)) := by
      rw [← Real.exp_add]; ring_nf
    have e6' : Real.exp (6 * C) = Real.exp (3 * C) * Real.exp (3 * C) := by rw [← Real.exp_add]; ring_nf
    constructor
    · calc Real.exp (-(6 * C)) * (density G y * (1 - density G y))
          = (Real.exp (-(3 * C)) * density G y) * (Real.exp (-(3 * C)) * (1 - density G y)) := by rw [e6]; ring
        _ ≤ lam β j l * (1 - lam β j l) := mul_le_mul h1 h3 (by positivity) hl.1.le
    · calc lam β j l * (1 - lam β j l)
          ≤ (Real.exp (3 * C) * density G y) * (Real.exp (3 * C) * (1 - density G y)) :=
            mul_le_mul h2 h4 (by linarith [hl.2]) (by positivity)
        _ = Real.exp (6 * C) * (density G y * (1 - density G y)) := by rw [e6']; ring
  have hQ : Qw G β j j = ∑ l ∈ univ.filter (fun l => G.adj j l = true), lam β j l * (1 - lam β j l) := by
    simp [Qw]
  have hcard : ((univ.filter fun l => G.adj j l = true).card : ℝ) = hostDeg G j := rfl
  have hdeg1 : (m : ℝ) - 3 ≤ hostDeg G j := by
    have := hostDeg_ge G hcore.host j
    have : (m : ℝ) ≤ hostDeg G j + 3 := by exact_mod_cast this
    linarith
  have hdeg2 : (hostDeg G j : ℝ) ≤ m := by
    have : hostDeg G j ≤ m := (card_le_univ _).trans (by simp)
    exact_mod_cast this
  have hlo : (hostDeg G j : ℝ) * (Real.exp (-(6 * C)) * bigLambda G y) ≤ Qw G β j j := by
    rw [hQ, ← hcard, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun l _ => (hterm l).1
  have hhi : Qw G β j j ≤ (hostDeg G j : ℝ) * (Real.exp (6 * C) * bigLambda G y) := by
    rw [hQ, ← hcard, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun l _ => (hterm l).2
  have hs : 0 < bigLambda G y * m := mul_pos hΛ hmr
  have he : 0 < Real.exp (-(6 * C)) := Real.exp_pos _
  constructor
  · rw [le_div_iff₀ hs]
    have : (m : ℝ) / 2 ≤ hostDeg G j := by linarith
    nlinarith [mul_le_mul_of_nonneg_right this (mul_pos he hΛ).le]
  · rw [div_le_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_right hdeg2 (mul_pos (Real.exp_pos (6 * C)) hΛ).le]

end MainAux

end RegularSampling.IM
