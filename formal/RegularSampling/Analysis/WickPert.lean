/-
  Certified numerics: perturbation bounds for pairing sums.

  If all slot covariances are at most `K` in modulus under `S` and `S′`, and differ by at most `ε`, then on `k` slots
  `|wickF S| ≤ k! (K + 1)^k` and `|wickF S − wickF S′| ≤ k! k (K + 1)^k ε` (`wickF_bound`, `wickF_pert`).
-/
import RegularSampling.Analysis.WickSum

namespace RegularSampling.IM

namespace CumAux

open Finset

variable {n : ℕ}

theorem wickF_bound (S : Matrix (Fin n) (Fin n) ℝ) (b : ℕ → Fin n → ℂ) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ x y, ‖covL S (b x) (b y)‖ ≤ K) :
    ∀ Z : Finset ℕ, ‖wickF S b Z‖ ≤ (Z.card).factorial * (K + 1) ^ Z.card := by
  intro Z
  induction h : Z.card using Nat.strong_induction_on generalizing Z with
  | _ k ih =>
    by_cases hZ : Z.Nonempty
    · have hz0 := Z.min'_mem hZ
      have hc1 := card_erase_of_mem hz0
      rw [wickF_nonempty S b hZ]
      refine (norm_sum_le _ _).trans ?_
      have hk1 : 1 ≤ k := by rw [← h]; exact card_pos.2 hZ
      have hterm : ∀ y ∈ Z.erase (Z.min' hZ), ‖covL S (b (Z.min' hZ)) (b y) * wickF S b ((Z.erase (Z.min' hZ)).erase y)‖ ≤
          K * ((k - 2).factorial * (K + 1) ^ (k - 2)) := by
        intro y hy
        have hc2 := card_erase_of_mem hy
        rw [norm_mul]
        exact mul_le_mul (hK _ _) (ih (k - 2) (by omega) _ (by omega)) (norm_nonneg _) hK0
      refine (sum_le_sum hterm).trans ?_
      rw [sum_const, hc1, h, nsmul_eq_mul]
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · obtain rfl : k = 1 := by omega
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul]
        positivity
      -- (k − 1) K (k−2)! (K+1)^{k−2} ≤ k! (K+1)^k
      have hf : ((k - 1 : ℕ) : ℝ) * (k - 2).factorial ≤ k.factorial := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        simp only [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega, Nat.factorial_succ]
        push_cast
        have h2 : (0 : ℝ) ≤ ((j : ℝ) + 1) * j.factorial := by positivity
        nlinarith
      have hp : K * (K + 1) ^ (k - 2) ≤ (K + 1) ^ k := by
        calc K * (K + 1) ^ (k - 2) ≤ (K + 1) ^ 2 * (K + 1) ^ (k - 2) := by
              gcongr; nlinarith
          _ = (K + 1) ^ (2 + (k - 2)) := by rw [pow_add]
          _ ≤ (K + 1) ^ k := pow_le_pow_right₀ (by linarith) (by omega)
      calc ((k - 1 : ℕ) : ℝ) * (K * ((k - 2).factorial * (K + 1) ^ (k - 2)))
          = (((k - 1 : ℕ) : ℝ) * (k - 2).factorial) * (K * (K + 1) ^ (k - 2)) := by ring
        _ ≤ k.factorial * (K + 1) ^ k := mul_le_mul hf hp (by positivity) (by positivity)
    · rw [not_nonempty_iff_eq_empty] at hZ
      subst hZ
      rw [wickF_empty] at *
      simp at h; subst h; simp

theorem wickF_pert (S S' : Matrix (Fin n) (Fin n) ℝ) (b : ℕ → Fin n → ℂ) (K ε : ℝ) (hK0 : 0 ≤ K) (hε : 0 ≤ ε)
    (hK : ∀ x y, ‖covL S (b x) (b y)‖ ≤ K) (hK' : ∀ x y, ‖covL S' (b x) (b y)‖ ≤ K)
    (hd : ∀ x y, ‖covL S (b x) (b y) - covL S' (b x) (b y)‖ ≤ ε) :
    ∀ Z : Finset ℕ, ‖wickF S b Z - wickF S' b Z‖ ≤ (Z.card).factorial * Z.card * (K + 1) ^ Z.card * ε := by
  intro Z
  induction h : Z.card using Nat.strong_induction_on generalizing Z with
  | _ k ih =>
    by_cases hZ : Z.Nonempty
    · have hz0 := Z.min'_mem hZ
      have hc1 := card_erase_of_mem hz0
      rw [wickF_nonempty S b hZ, wickF_nonempty S' b hZ, ← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hk1 : 1 ≤ k := by rw [← h]; exact card_pos.2 hZ
      have hterm : ∀ y ∈ Z.erase (Z.min' hZ),
          ‖covL S (b (Z.min' hZ)) (b y) * wickF S b ((Z.erase (Z.min' hZ)).erase y) -
            covL S' (b (Z.min' hZ)) (b y) * wickF S' b ((Z.erase (Z.min' hZ)).erase y)‖ ≤
          ε * ((k - 2).factorial * (K + 1) ^ (k - 2)) +
            K * ((k - 2).factorial * (k - 2 : ℕ) * (K + 1) ^ (k - 2) * ε) := by
        intro y hy
        have hc2 := card_erase_of_mem hy
        have hcard : ((Z.erase (Z.min' hZ)).erase y).card = k - 2 := by omega
        have e : covL S (b (Z.min' hZ)) (b y) * wickF S b ((Z.erase (Z.min' hZ)).erase y) -
            covL S' (b (Z.min' hZ)) (b y) * wickF S' b ((Z.erase (Z.min' hZ)).erase y) =
            (covL S (b (Z.min' hZ)) (b y) - covL S' (b (Z.min' hZ)) (b y)) *
                wickF S b ((Z.erase (Z.min' hZ)).erase y) +
              covL S' (b (Z.min' hZ)) (b y) *
                (wickF S b ((Z.erase (Z.min' hZ)).erase y) - wickF S' b ((Z.erase (Z.min' hZ)).erase y)) := by ring
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]
          have hb := wickF_bound S b K hK0 hK ((Z.erase (Z.min' hZ)).erase y)
          rw [hcard] at hb
          exact mul_le_mul (hd _ _) hb (norm_nonneg _) hε
        · rw [norm_mul]
          have hp := ih (k - 2) (by omega) _ hcard
          exact mul_le_mul (hK' _ _) hp (norm_nonneg _) hK0
      refine (sum_le_sum hterm).trans ?_
      rw [sum_const, hc1, h, nsmul_eq_mul]
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · obtain rfl : k = 1 := by omega
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul]
        positivity
      have hf : ((k - 1 : ℕ) : ℝ) * (k - 2).factorial * (1 + (k - 2 : ℕ)) ≤ k.factorial * k := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        simp only [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega, Nat.factorial_succ]
        push_cast
        have h2 : (0 : ℝ) ≤ ((j : ℝ) + 1) * j.factorial := by positivity
        have h4 : ((j : ℝ) + 1) * j.factorial * (1 + j) ≤ ((j : ℝ) + 1) * j.factorial * ((j + 1 + 1) * (j + 2)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) h2
        nlinarith [h4]
      have hp : (K + 1) ^ (k - 2) * (K + 1) ≤ (K + 1) ^ k := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) (by omega)
      have hp' : (K + 1) ^ (k - 2) ≤ (K + 1) ^ k := pow_le_pow_right₀ (by linarith) (by omega)
      have hfac : (0 : ℝ) ≤ (k - 2).factorial := by positivity
      have hK1 : K ≤ K + 1 := by linarith
      calc ((k - 1 : ℕ) : ℝ) * (ε * ((k - 2).factorial * (K + 1) ^ (k - 2)) +
            K * ((k - 2).factorial * (k - 2 : ℕ) * (K + 1) ^ (k - 2) * ε))
          ≤ ((k - 1 : ℕ) : ℝ) * ((k - 2).factorial * (1 + (k - 2 : ℕ)) * ((K + 1) ^ (k - 2) * (K + 1)) * ε) := by
            gcongr
            have h1 : (0 : ℝ) ≤ (k - 2 : ℕ) := Nat.cast_nonneg _
            have h2 : 0 ≤ (K + 1) ^ (k - 2) := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hK1 (mul_nonneg (mul_nonneg (mul_nonneg hfac h1) h2) hε),
              mul_nonneg (mul_nonneg hfac h2) hε]
        _ = (((k - 1 : ℕ) : ℝ) * (k - 2).factorial * (1 + (k - 2 : ℕ))) * ((K + 1) ^ (k - 2) * (K + 1)) * ε := by ring
        _ ≤ (k.factorial * k) * (K + 1) ^ k * ε := by gcongr
        _ = _ := by ring
    · rw [not_nonempty_iff_eq_empty] at hZ
      subst hZ
      simp only [wickF_empty, sub_self, norm_zero]
      positivity

end CumAux

end RegularSampling.IM
