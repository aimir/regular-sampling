/-
  Proof of HYP (full_proof.md IV.1): the neighbourhood of a vertex is a uniform `d`-subset (`card_nbhd_prop`), so
  `y_j(k)` is hypergeometric, with the Chernoff tails of `Prob/Hypergeom.lean`.
-/
import RegularSampling.Full.RareDefs
import RegularSampling.Prob.Hypergeom

namespace RegularSampling

namespace Rare

open FullParams

open Finset in
/-- **HYP (a).** The neighbourhood of `j` is a uniform `d`-subset, so `y_j(k)` is hypergeometric with mean `D_k`, and
`P(|y_j(k) − D_k| ≥ t D_k) ≤ 2 e^{−t² D_k/3}` for `0 < t ≤ 1` ([Ho]: binomial Chernoff bounds apply). -/
theorem hyp_dev_main (n d k : ℕ) (hk : k ≤ n) (j : Fin n) (hj : j ∈ suffix n k) (h2 : 2 * d ≤ n - 1) (t : ℝ) (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    (cnt n d (fun A => t * Dk n d k ≤ |(yk A j k : ℝ) - Dk n d k|) : ℝ) ≤
      2 * Real.exp (-(t ^ 2 * Dk n d k / 3)) * (regAdj n d).card := by
  classical
  have hd : d ≤ n - 1 := by omega
  rcases Nat.eq_zero_or_pos (n - 1) with hn | hn
  · -- `k ≤ 1`, so `D_k = 0` and the bound is trivial
    have hD : Dk n d k = 0 := by
      rw [Dk_eq]; have : k - 1 = 0 := by omega
      rw [this]; simp
    have hc := cnt_le n d (fun A => t * Dk n d k ≤ |(yk A j k : ℝ) - Dk n d k|)
    have he : Real.exp (-(t ^ 2 * Dk n d k / 3)) = 1 := by rw [hD]; simp
    have hN : (0 : ℝ) ≤ (regAdj n d).card := by positivity
    rw [he]; linarith
  obtain ⟨hUc, hTc, hT⟩ := hyp_setting n k hk j hj
  have hU : 0 < (univ.erase j).card := by rw [hUc]; exact hn
  have hdU : d ≤ (univ.erase j).card := by rw [hUc]; exact hd
  have hμ : (d : ℝ) / (univ.erase j).card * ((suffix n k).erase j).card = Dk n d k := by rw [Dk_eq, hUc, hTc]
  refine hyp_transfer n d k j hd (fun y => t * Dk n d k ≤ |(y : ℝ) - Dk n d k|) _ ?_
  have h1 := Hypergeom.upper_tail_dev (univ.erase j) ((suffix n k).erase j) hT d hdU hU t ht0 ht1
  have h2 := Hypergeom.lower_tail_dev (univ.erase j) ((suffix n k).erase j) hT d hdU hU t ht0 ht1
  rw [hμ, hUc] at h1 h2
  have hsub : (((univ.erase j).powersetCard d).filter fun S =>
        t * Dk n d k ≤ |(((S ∩ (suffix n k).erase j).card : ℕ) : ℝ) - Dk n d k|) ⊆
      (((univ.erase j).powersetCard d).filter fun S =>
        (1 + t) * Dk n d k ≤ (((S ∩ (suffix n k).erase j).card : ℕ) : ℝ)) ∪
      (((univ.erase j).powersetCard d).filter fun S =>
        (((S ∩ (suffix n k).erase j).card : ℕ) : ℝ) ≤ (1 - t) * Dk n d k) := by
    intro S hS
    rw [mem_filter] at hS
    rw [mem_union, mem_filter, mem_filter]
    rcases le_abs'.1 hS.2 with h | h
    · right; exact ⟨hS.1, by linarith⟩
    · left; exact ⟨hS.1, by linarith⟩
  have hc : ((((univ.erase j).powersetCard d).filter fun S =>
        t * Dk n d k ≤ |(((S ∩ (suffix n k).erase j).card : ℕ) : ℝ) - Dk n d k|).card : ℝ) ≤
      ((((univ.erase j).powersetCard d).filter fun S =>
        (1 + t) * Dk n d k ≤ (((S ∩ (suffix n k).erase j).card : ℕ) : ℝ)).card : ℝ) +
      ((((univ.erase j).powersetCard d).filter fun S =>
        (((S ∩ (suffix n k).erase j).card : ℕ) : ℝ) ≤ (1 - t) * Dk n d k).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  refine hc.trans ?_
  linarith


open Finset in
/-- **HYP (b).** Poisson-rate tails: `P(r_j(k) ≤ θ) ≤ e^{−D_k h(θ)}` for `θ < 1`, `P(r_j(k) ≥ θ) ≤ e^{−D_k h(θ)}` for
`θ > 1`, and `P(r̄_j(k) ≤ θ) ≤ e^{−D̄_k h(θ)} ≤ e^{−D_k h(θ)}` for `θ < 1` (as `λ ≤ 1/2`). -/
theorem hyp_rate_main (n d k : ℕ) (hk : k ≤ n) (j : Fin n) (hj : j ∈ suffix n k) (h2 : 2 * d ≤ n - 1) :
    (∀ θ, 0 < θ → θ < 1 →
      (cnt n d (fun A => rk d A j k ≤ θ) : ℝ) ≤ Real.exp (-(Dk n d k * hRate θ)) * (regAdj n d).card) ∧
    (∀ θ, 1 < θ →
      (cnt n d (fun A => θ ≤ rk d A j k) : ℝ) ≤ Real.exp (-(Dk n d k * hRate θ)) * (regAdj n d).card) ∧
    (∀ θ, 0 < θ → θ < 1 →
      (cnt n d (fun A => rbk d A j k ≤ θ) : ℝ) ≤ Real.exp (-(Dk n d k * hRate θ)) * (regAdj n d).card) := by
  classical
  have hd : d ≤ n - 1 := by omega
  by_cases hD : Dk n d k = 0
  · have he : ∀ θ, Real.exp (-(Dk n d k * hRate θ)) = 1 := fun θ => by rw [hD]; simp
    simp only [he, one_mul]
    exact ⟨fun θ _ _ => cnt_le _ _ _, fun θ _ => cnt_le _ _ _, fun θ _ _ => cnt_le _ _ _⟩
  have hDpos : 0 < Dk n d k := lt_of_le_of_ne (Dk_nonneg n d k) (Ne.symm hD)
  have hn : 0 < n - 1 := by
    rcases Nat.eq_zero_or_pos (n - 1) with h | h
    · exact absurd (by rw [Dk_eq, h]; simp) hD
    · exact h
  obtain ⟨hUc, hTc, hT⟩ := hyp_setting n k hk j hj
  have hU : 0 < (univ.erase j).card := by rw [hUc]; exact hn
  have hdU : d ≤ (univ.erase j).card := by rw [hUc]; exact hd
  have hμ : (d : ℝ) / (univ.erase j).card * ((suffix n k).erase j).card = Dk n d k := by rw [Dk_eq, hUc, hTc]
  refine ⟨fun θ hθ0 hθ1 => ?_, fun θ hθ1 => ?_, fun θ hθ0 hθ1 => ?_⟩
  · refine hyp_transfer n d k j hd (fun y => (y : ℝ) / Dk n d k ≤ θ) _ ?_
    have h1 := Hypergeom.lower_tail_rate (univ.erase j) ((suffix n k).erase j) hT d hdU hU θ hθ0 hθ1.le
    rw [hμ, hUc] at h1
    refine le_trans ?_ h1
    exact_mod_cast card_le_card fun S hS => by
      rw [mem_filter] at hS ⊢; exact ⟨hS.1, (div_le_iff₀ hDpos).1 hS.2⟩
  · refine hyp_transfer n d k j hd (fun y => θ ≤ (y : ℝ) / Dk n d k) _ ?_
    have h1 := Hypergeom.upper_tail_rate (univ.erase j) ((suffix n k).erase j) hT d hdU hU θ hθ1.le
    rw [hμ, hUc] at h1
    refine le_trans ?_ h1
    exact_mod_cast card_le_card fun S hS => by
      rw [mem_filter] at hS ⊢; exact ⟨hS.1, (le_div_iff₀ hDpos).1 hS.2⟩
  · have hDle : Dk n d k ≤ Dbk n d k := by
      rw [Dk_eq, Dbk_eq n d k hd hn]
      have : (d : ℝ) ≤ ((n - 1 - d : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ n - 1 - d)
      gcongr
    have hDbpos : 0 < Dbk n d k := hDpos.trans_le hDle
    refine hyp_transfer n d k j hd (fun y => (((k - 1 : ℕ) : ℝ) - y) / Dbk n d k ≤ θ) _ ?_
    have h1 := Hypergeom.compl_lower_tail_rate (univ.erase j) ((suffix n k).erase j) hT d hdU hU θ hθ0 hθ1.le
    rw [hUc, hTc, ← Dbk_eq n d k hd hn] at h1
    have hexp : Real.exp (-(Dbk n d k * Hypergeom.hRate θ)) ≤ Real.exp (-(Dk n d k * hRate θ)) := by
      have hh : 0 ≤ hRate θ := Hypergeom.hRate_nonneg hθ0
      apply Real.exp_le_exp.2
      have : Dk n d k * hRate θ ≤ Dbk n d k * hRate θ := mul_le_mul_of_nonneg_right hDle hh
      exact neg_le_neg this
    have hC : (0 : ℝ) ≤ (n - 1).choose d := by positivity
    refine le_trans ?_ (h1.trans (mul_le_mul_of_nonneg_left hexp hC))
    exact_mod_cast card_le_card fun S hS => by
      rw [mem_filter] at hS ⊢; exact ⟨hS.1, (div_le_iff₀ hDbpos).1 hS.2⟩


end Rare

end RegularSampling
