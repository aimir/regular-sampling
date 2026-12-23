/-
  [IM] layer L6 (§3 and §5.1): the integral inside the parallelepiped `𝓑₀ = T U_m(ρ)`.
  Proved: `Qw_posDef` (`xᵀQ_wx ≥ w_min (m − 6)|x|²`). Leaves: `exists_goodT` ([IM] Lemma `quadform`, from Theorem A.1 = [mother, Lemma 4.9]) and
  `inbox` ([IM] Theorem `inbox`, from `genbox`: `applydaughter`, `truncatedsum`, `better`).
-/
import RegularSampling.Analysis.IMProof.Core
import RegularSampling.Analysis.IMProof.Fourier
import RegularSampling.Analysis.IMProof.Gauss
import RegularSampling.Analysis.MVProof

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MeasureTheory

variable {m : ℕ}

/-- `Q_w` is the signless Laplacian of the weights `w_jk = λ_jk(1 − λ_jk) [jk ∈ G]`. -/
theorem Qw_eq_slap (G : Host m) (β : Fin m → ℝ) :
    Qw G β = slap (fun j k => if G.adj j k = true then lam β j k * (1 - lam β j k) else 0) := by
  ext j k
  unfold Qw slap
  by_cases hjk : j = k
  · subst hjk
    simp only [ite_true]
    rw [← Finset.sum_filter, Finset.filter_erase, Finset.erase_eq_of_notMem (by simp [G.loopless])]
  · simp [hjk]

theorem lam_symm (β : Fin m → ℝ) (j k : Fin m) : lam β j k = lam β k j := by
  unfold lam; rw [add_comm]

theorem Qw_symm (G : Host m) (β : Fin m → ℝ) : (Qw G β).IsHermitian := by
  refine Matrix.IsHermitian.ext fun j k => ?_
  simp only [star_trivial]
  unfold Qw
  by_cases hjk : j = k
  · subst hjk; rfl
  · simp [hjk, Ne.symm hjk, G.symm k j, lam_symm β k j]

theorem card_missing_le (G : Host m) (hG : G.IsNearComplete 2) :
    (univ.filter fun p : Fin m × Fin m => p.1 ≠ p.2 ∧ G.adj p.1 p.2 = false).card ≤ 4 := by
  set N := univ.filter fun p : Fin m × Fin m => p.1 < p.2 ∧ G.adj p.1 p.2 = false
  have hN : N.card ≤ 2 := hG
  have hsub : (univ.filter fun p : Fin m × Fin m => p.1 ≠ p.2 ∧ G.adj p.1 p.2 = false) ⊆ N ∪ N.image (Prod.swap : Fin m × Fin m → Fin m × Fin m) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    rcases lt_or_gt_of_ne hp.1 with h | h
    · exact mem_union_left _ (by simp [N, h, hp.2])
    · apply mem_union_right
      apply mem_image.2
      exact ⟨p.swap, by simp [N, h, G.symm p.2 p.1, hp.2], Prod.swap_swap p⟩
  calc _ ≤ (N ∪ N.image (Prod.swap : Fin m × Fin m → Fin m × Fin m)).card := card_le_card hsub
    _ ≤ N.card + (N.image (Prod.swap : Fin m × Fin m → Fin m × Fin m)).card := card_union_le _ _
    _ ≤ N.card + N.card := by
      have := Finset.card_image_le (s := N) (f := (Prod.swap : Fin m × Fin m → Fin m × Fin m)); omega
    _ ≤ 4 := by omega

/-- `Q_w` is positive definite for `K_m` minus at most two edges, `m ≥ 7`: `xᵀQ_wx ≥ w_min (m − 6) |x|²`. -/
theorem Qw_posDef (G : Host m) (β : Fin m → ℝ) (hm : 7 ≤ m) (hG : G.IsNearComplete 2) : (Qw G β).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Qw_symm G β) fun x hx => ?_
  have hne : Nonempty (Fin m × Fin m) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  obtain ⟨p₀, -, hp₀⟩ := Finset.exists_min_image univ (fun p : Fin m × Fin m => lam β p.1 p.2 * (1 - lam β p.1 p.2))
    univ_nonempty
  set wmin := lam β p₀.1 p₀.2 * (1 - lam β p₀.1 p₀.2)
  have hlam : ∀ j k, 0 < lam β j k ∧ lam β j k < 1 := fun j k => by
    unfold lam logistic
    have := Real.exp_pos (β j + β k)
    exact ⟨div_pos this (by positivity), by rw [div_lt_one (by positivity)]; linarith⟩
  have hw0 : 0 < wmin := by
    obtain ⟨h1, h2⟩ := hlam p₀.1 p₀.2; exact mul_pos h1 (by linarith)
  set w : Fin m → Fin m → ℝ := fun j k => if G.adj j k = true then lam β j k * (1 - lam β j k) else 0 with hw
  have hwsymm : ∀ j k, w j k = w k j := fun j k => by simp only [hw, G.symm j k, lam_symm β j k]
  have hstar : star x ⬝ᵥ (Qw G β *ᵥ x) = ∑ j, x j * (slap w).mulVec x j := by
    rw [Qw_eq_slap, ← hw]; simp [dotProduct]
  rw [hstar, MVAux.quad_form w hwsymm x]
  set S2 := ∑ j, x j ^ 2
  have hS2 : 0 < S2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))) (Finset.single_le_sum (f := fun j => x j ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i))
  -- the full sum minus the missing pairs
  set g : Fin m × Fin m → ℝ := fun p => (x p.1 + x p.2) ^ 2
  have hlow : ∀ j k, k ≠ j → wmin * (x j + x k) ^ 2 - wmin * (if G.adj j k = true then 0 else (x j + x k) ^ 2) ≤
      w j k * (x j + x k) ^ 2 := by
    intro j k _
    by_cases h : G.adj j k = true
    · simp only [hw, h, ite_true, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right (hp₀ (j, k) (mem_univ _)) (sq_nonneg _)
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
  have hsum : wmin * (2 * ((m : ℝ) - 2) * S2 + 2 * (∑ j, x j) ^ 2) - wmin * (4 * (2 * S2)) ≤
      ∑ j, ∑ k ∈ univ.erase j, w j k * (x j + x k) ^ 2 := by
    rw [← hfull]
    have := Finset.sum_le_sum fun j (_ : j ∈ univ) => Finset.sum_le_sum fun k (hk : k ∈ univ.erase j) =>
      hlow j k (ne_of_mem_erase hk)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at this
    have hm2 := mul_le_mul_of_nonneg_left hmiss hw0.le
    linarith
  have hm7 : (7 : ℝ) ≤ m := by exact_mod_cast hm
  have : 0 < wmin * (2 * ((m : ℝ) - 2) * S2 + 2 * (∑ j, x j) ^ 2) - wmin * (4 * (2 * S2)) := by
    have := sq_nonneg (∑ j, x j)
    nlinarith [mul_pos hw0 hS2]
  linarith

/-- **[IM] Lemma `quadform` (c)** (from Theorem A.1): for `m ≥ m₀` there is a good `T` with a constant `K`
depending only on the parameters. -/
theorem exists_goodT (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ K : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      ∃ T, GoodT (Qw G β) (bigLambda G y * m) K T := by
  sorry

/-- **[IM] Theorem `inbox`**: `∫_{𝓑₀} F_β = ∫ e^{−θᵀQ_wθ/2} dθ · exp(Σ_{r≤r₀} κ_r/r!) · e^θ` with `|θ| ≤ c m^{−p}`,
for every good `T` and every small enough `ε`. -/
theorem inbox (p : ℕ) (hp : 1 ≤ p) (a b σ B C K : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ),
      IMCore 2 a b σ B C G y β → ∀ T, GoodT (Qw G β) (bigLambda G y * m) K T →
        ∃ θ : ℂ, ‖θ‖ ≤ c * (m : ℝ) ^ (-(p : ℝ)) ∧
          ∫ t in B0 T (rho G y ε), FourierAux.Fbeta G y β t =
            ((∫ x, GaussAux.gw (Qw G β) x : ℝ) : ℂ) * Complex.exp (cumSum G y β (ell0 p σ) (ell0 p σ - 2)) *
              Complex.exp θ := by
  sorry

end MainAux

end RegularSampling.IM
