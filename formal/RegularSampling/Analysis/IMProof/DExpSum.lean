/-
  Daughter theorem, layer D1b: for a complex polynomial `x = Σ_{r=1}^s a_r z^r`, the coefficients of `pexp x` sum
  to `exp(Σ_r a_r)` (absolutely). Used to evaluate the formal exponential at `z = 1` in the tail estimate.
-/
import RegularSampling.Analysis.IMProof.DExp

namespace RegularSampling.IM.DExp

open PowerSeries Finset

theorem coeff_pexp_monomial (c : ℂ) {r : ℕ} (hr : 1 ≤ r) (q : ℕ) :
    coeff q (pexp (𝕜 := ℂ) (C c * X ^ r)) = if r ∣ q then c ^ (q / r) / (q / r).factorial else 0 := by
  rw [pexp, coeff_mk]
  simp only [mul_pow, ← map_pow, ← pow_mul, coeff_C_mul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    rw [sum_eq_single k]
    · rw [if_pos rfl, Nat.mul_div_cancel_left k (by omega : 0 < r), div_eq_mul_inv, mul_comm]
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) h).symm
    · intro hk
      exfalso; simp only [mem_range] at hk; nlinarith
  · refine sum_eq_zero fun k _ => ?_
    rw [if_neg]
    intro h
    exact hd ⟨k, h⟩

theorem hasSum_pexp_monomial (c : ℂ) {r : ℕ} (hr : 1 ≤ r) :
    HasSum (fun q => coeff q (pexp (𝕜 := ℂ) (C c * X ^ r))) (Complex.exp c) ∧
      Summable (fun q => ‖coeff q (pexp (𝕜 := ℂ) (C c * X ^ r))‖) := by
  have hinj : Function.Injective (fun k : ℕ => r * k) := fun a b h =>
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) h
  have hz : ∀ q ∉ Set.range (fun k : ℕ => r * k), coeff q (pexp (𝕜 := ℂ) (C c * X ^ r)) = 0 := by
    intro q hq
    rw [coeff_pexp_monomial c hr, if_neg]
    rintro ⟨k, rfl⟩
    exact hq ⟨k, rfl⟩
  have hcomp : (fun q => coeff q (pexp (𝕜 := ℂ) (C c * X ^ r))) ∘ (fun k => r * k) =
      fun k => c ^ k / (k.factorial : ℂ) := by
    funext k
    simp only [Function.comp, coeff_pexp_monomial c hr, dvd_mul_right, if_true,
      Nat.mul_div_cancel_left k (by omega : 0 < r)]
  have h1 : HasSum (fun k => c ^ k / (k.factorial : ℂ)) (Complex.exp c) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp c
  refine ⟨?_, ?_⟩
  · rw [← hinj.hasSum_iff hz, hcomp]; exact h1
  · have hs : Summable (fun k => ‖c ^ k / (k.factorial : ℂ)‖) := by
      have := Real.summable_pow_div_factorial ‖c‖
      refine this.congr fun k => ?_
      rw [norm_div, norm_pow, Complex.norm_natCast]
    rw [← hinj.summable_iff (f := fun q => ‖coeff q (pexp (𝕜 := ℂ) (C c * X ^ r))‖)
      (fun q hq => by rw [hz q hq, norm_zero])]
    refine hs.congr fun k => ?_
    simp only [Function.comp, coeff_pexp_monomial c hr, dvd_mul_right, if_true,
      Nat.mul_div_cancel_left k (by omega : 0 < r)]

theorem hasSum_cauchy {f g : ℕ → ℂ} {F G : ℂ} (hf : HasSum f F) (hg : HasSum g G) (hf' : Summable (fun n => ‖f n‖))
    (hg' : Summable (fun n => ‖g n‖)) :
    HasSum (fun n => ∑ kl ∈ antidiagonal n, f kl.1 * g kl.2) (F * G) ∧
      Summable (fun n => ‖∑ kl ∈ antidiagonal n, f kl.1 * g kl.2‖) := by
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hf' hg'
  refine ⟨?_, hs⟩
  have e := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf' hg'
  rw [hf.tsum_eq, hg.tsum_eq] at e
  rw [e]
  exact hs.of_norm.hasSum

theorem constantCoeff_poly {R : Type*} [CommRing R] (a : ℕ → R) (s : ℕ) :
    constantCoeff (∑ r ∈ Icc 1 s, C (a r) * X ^ r : R⟦X⟧) = 0 := by
  rw [map_sum]
  refine sum_eq_zero fun r hr => ?_
  rw [map_mul, map_pow, constantCoeff_X, zero_pow (by simp at hr; omega), mul_zero]

/-- **Evaluation at `z = 1`**: the coefficients of `exp(Σ_{r=1}^s a_r z^r)` sum absolutely to `exp(Σ_r a_r)`. -/
theorem hasSum_pexp_poly (a : ℕ → ℂ) (s : ℕ) :
    HasSum (fun q => coeff q (pexp (𝕜 := ℂ) (∑ r ∈ Icc 1 s, C (a r) * X ^ r)))
        (Complex.exp (∑ r ∈ Icc 1 s, a r)) ∧
      Summable (fun q => ‖coeff q (pexp (𝕜 := ℂ) (∑ r ∈ Icc 1 s, C (a r) * X ^ r))‖) := by
  induction s with
  | zero =>
    simp only [show Icc 1 0 = (∅ : Finset ℕ) by rfl, sum_empty, pexp_zero, Complex.exp_zero, coeff_one]
    refine ⟨hasSum_ite_eq 0 1, ?_⟩
    refine summable_of_ne_finset_zero (s := {0}) fun q hq => ?_
    simp only [mem_singleton] at hq; simp [hq]
  | succ s ih =>
    have e1 : (∑ r ∈ Icc 1 (s + 1), C (a r) * X ^ r : ℂ⟦X⟧) =
        (∑ r ∈ Icc 1 s, C (a r) * X ^ r) + C (a (s + 1)) * X ^ (s + 1) := sum_Icc_succ_top (by omega) _
    have e2 : ∑ r ∈ Icc 1 (s + 1), a r = (∑ r ∈ Icc 1 s, a r) + a (s + 1) := sum_Icc_succ_top (by omega) _
    have e3 : pexp (𝕜 := ℂ) (∑ r ∈ Icc 1 (s + 1), C (a r) * X ^ r : ℂ⟦X⟧) =
        pexp (𝕜 := ℂ) (∑ r ∈ Icc 1 s, C (a r) * X ^ r) * pexp (𝕜 := ℂ) (C (a (s + 1)) * X ^ (s + 1)) := by
      rw [e1]
      exact pexp_add (constantCoeff_poly a s) (by rw [map_mul, map_pow, constantCoeff_X, zero_pow (by omega), mul_zero])
    obtain ⟨h1, h1'⟩ := ih
    obtain ⟨h2, h2'⟩ := hasSum_pexp_monomial (a (s + 1)) (r := s + 1) (by omega)
    have key := hasSum_cauchy h1 h2 h1' h2'
    rw [e2, Complex.exp_add, e3]
    simp only [coeff_mul]
    exact key

end RegularSampling.IM.DExp
