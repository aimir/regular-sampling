/-
  Certified numerics on the machine: the combination blocks' size hypotheses, for any values.

  With `s = cvSz Γn Γd V` (the sum of the bit sizes of every saved value), each value is below `2^s`, the child's
  `U` fraction below `2^{3s}`, and the coins' fractions below `2^{8s}`; so `CB` holds with `K = j + 1` and
  `μ = 9 s + 9` (`cbG_sizes`, `cbF_sizes`).
-/
import RegularSampling.Machine.RM.FpComb

namespace RegularSampling

namespace RM

namespace HL

open Num Finset

/-- The sum of the saved values' sizes. -/
def cvSz (Γn Γd : ℕ) (V : CVals) : ℕ :=
  (∑ i : Fin 6, Nat.size (V.a i).natAbs) + (∑ i : Fin 2, Nat.size (V.b i).natAbs) +
    (∑ i : Fin 4, Nat.size (V.c i).natAbs) + Nat.size Γn + Nat.size Γd + Nat.size V.tc + Nat.size V.Nc +
    Nat.size V.j + 4

section

variable (Γn Γd : ℕ) (V : CVals)

theorem abs_lt_of_size {x : ℤ} {s : ℕ} (h : Nat.size x.natAbs ≤ s) : |x| < 2 ^ s := by
  have h1 : x.natAbs < 2 ^ s := Nat.size_le.1 h
  rw [Int.abs_eq_natAbs]; exact_mod_cast h1

theorem nat_lt_of_size {x s : ℕ} (h : Nat.size x ≤ s) : x < 2 ^ s := Nat.size_le.1 h

theorem cv_a (i : Fin 6) : |V.a i| < 2 ^ cvSz Γn Γd V := by
  refine abs_lt_of_size (le_trans ?_ (show (∑ i : Fin 6, Nat.size (V.a i).natAbs) ≤ cvSz Γn Γd V by
    unfold cvSz; omega))
  exact Finset.single_le_sum (f := fun i => Nat.size (V.a i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem cv_b (i : Fin 2) : |V.b i| < 2 ^ cvSz Γn Γd V := by
  refine abs_lt_of_size (le_trans ?_ (show (∑ i : Fin 2, Nat.size (V.b i).natAbs) ≤ cvSz Γn Γd V by
    unfold cvSz; omega))
  exact Finset.single_le_sum (f := fun i => Nat.size (V.b i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem cv_c (i : Fin 4) : |V.c i| < 2 ^ cvSz Γn Γd V := by
  refine abs_lt_of_size (le_trans ?_ (show (∑ i : Fin 4, Nat.size (V.c i).natAbs) ≤ cvSz Γn Γd V by
    unfold cvSz; omega))
  exact Finset.single_le_sum (f := fun i => Nat.size (V.c i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem cv_Γn : (Γn : ℤ) < 2 ^ cvSz Γn Γd V := by
  have := nat_lt_of_size (show Nat.size Γn ≤ cvSz Γn Γd V by unfold cvSz; omega); exact_mod_cast this

theorem cv_Γd : (Γd : ℤ) < 2 ^ cvSz Γn Γd V := by
  have := nat_lt_of_size (show Nat.size Γd ≤ cvSz Γn Γd V by unfold cvSz; omega); exact_mod_cast this

theorem cv_tc : V.tc < 2 ^ cvSz Γn Γd V := nat_lt_of_size (by unfold cvSz; omega)
theorem cv_Nc : V.Nc < 2 ^ cvSz Γn Γd V := nat_lt_of_size (by unfold cvSz; omega)
theorem cv_j : V.j < 2 ^ cvSz Γn Γd V := nat_lt_of_size (by unfold cvSz; omega)
theorem cv_4 : 4 ≤ cvSz Γn Γd V := by unfold cvSz; omega

theorem abs_mul_lt {x y : ℤ} {a b : ℕ} (hx : |x| < 2 ^ a) (hy : |y| < 2 ^ b) : |x * y| < 2 ^ (a + b) := by
  rw [abs_mul, pow_add]
  exact mul_lt_mul'' hx hy (abs_nonneg _) (abs_nonneg _)

theorem ucN_lt : |ucN Γn V| < 2 ^ (3 * cvSz Γn Γd V) := by
  set s := cvSz Γn Γd V
  have hs : (2 : ℤ) ^ s ≤ 2 ^ (3 * s) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hs2 : (2 : ℤ) ^ (2 * s) ≤ 2 ^ (3 * s) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hΓ : |(Γn : ℤ)| < 2 ^ s := by rw [abs_of_nonneg (by positivity)]; exact cv_Γn Γn Γd V
  have hN : |(V.Nc : ℤ)| < 2 ^ s := by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast cv_Nc Γn Γd V
  unfold ucN
  split_ifs
  · have := abs_mul_lt (abs_mul_lt hΓ (cv_c Γn Γd V 0)) (cv_c Γn Γd V 2)
    rwa [show s + s + s = 3 * s by ring] at this
  · simp
  · exact (cv_c Γn Γd V 1).trans_le hs
  · exact (abs_mul_lt hN (cv_c Γn Γd V 0)).trans_le (by rw [show s + s = 2 * s by ring]; exact hs2)

theorem ucD_lt : |ucD Γd V| < 2 ^ (3 * cvSz Γn Γd V) := by
  set s := cvSz Γn Γd V
  have hs : (2 : ℤ) ^ s ≤ 2 ^ (3 * s) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : (1 : ℤ) < 2 ^ (3 * s) := one_lt_pow₀ (by norm_num) (by have := cv_4 Γn Γd V; omega)
  have hΓ : |(Γd : ℤ)| < 2 ^ s := by rw [abs_of_nonneg (by positivity)]; exact cv_Γd Γn Γd V
  unfold ucD
  split_ifs
  · have := abs_mul_lt (abs_mul_lt hΓ (cv_c Γn Γd V 1)) (cv_c Γn Γd V 3)
    rwa [show s + s + s = 3 * s by ring] at this
  · simpa using h1
  · exact (cv_c Γn Γd V 0).trans_le hs
  · simpa using h1

/-- **The combination blocks' size hypotheses.** -/
theorem cb_sizes {xN xD : ℤ} (hN : |xN| < 2 ^ (8 * cvSz Γn Γd V)) (hD : |xD| < 2 ^ (8 * cvSz Γn Γd V)) :
    CB Γn Γd V xN xD (V.j + 1) (9 * cvSz Γn Γd V + 9) := by
  set s := cvSz Γn Γd V
  have up : ∀ k, k ≤ 9 * s + 9 → (2 : ℤ) ^ k ≤ 2 ^ (9 * s + 9) := fun k hk => pow_le_pow_right₀ (by norm_num) hk
  have upn : ∀ k, k ≤ 9 * s + 9 → (2 : ℕ) ^ k ≤ 2 ^ (9 * s + 9) := fun k hk => Nat.pow_le_pow_right (by norm_num) hk
  have h4 := cv_4 Γn Γd V
  refine ⟨by omega, (Nat.succ_le_of_lt (cv_j Γn Γd V)).trans (upn _ (by omega)), by omega,
    le_trans (by norm_num) (upn 2 (by omega)),
    ⟨(nat_lt_of_size (show Nat.size Γn ≤ s by unfold s cvSz; omega)).le.trans (upn _ (by omega)),
      (nat_lt_of_size (show Nat.size Γd ≤ s by unfold s cvSz; omega)).le.trans (upn _ (by omega))⟩,
    fun i => (cv_a Γn Γd V i).le.trans (up _ (by omega)), fun i => (cv_b Γn Γd V i).le.trans (up _ (by omega)),
    fun i => (cv_c Γn Γd V i).le.trans (up _ (by omega)), (cv_tc Γn Γd V).le.trans (upn _ (by omega)),
    (cv_Nc Γn Γd V).le.trans (upn _ (by omega)), hN.le.trans (up _ (by omega)), hD.le.trans (up _ (by omega))⟩

theorem xGN_lt : |xGN Γn Γd V| < 2 ^ (8 * cvSz Γn Γd V) := by
  set s := cvSz Γn Γd V
  have hΓ : |(Γd : ℤ)| < 2 ^ s := by rw [abs_of_nonneg (by positivity)]; exact cv_Γd Γn Γd V
  have := abs_mul_lt (abs_mul_lt (abs_mul_lt (abs_mul_lt (abs_mul_lt (ucN_lt Γn Γd V) (cv_a Γn Γd V 3))
    (cv_a Γn Γd V 1)) (cv_a Γn Γd V 5)) (cv_b Γn Γd V 1)) hΓ
  unfold xGN; rwa [show 3 * s + s + s + s + s + s = 8 * s by ring] at this

theorem xGD_lt : |xGD Γn Γd V| < 2 ^ (8 * cvSz Γn Γd V) := by
  set s := cvSz Γn Γd V
  have hΓ : |(Γn : ℤ)| < 2 ^ s := by rw [abs_of_nonneg (by positivity)]; exact cv_Γn Γn Γd V
  have := abs_mul_lt (abs_mul_lt (abs_mul_lt (abs_mul_lt (abs_mul_lt (ucD_lt Γn Γd V) (cv_a Γn Γd V 2))
    hΓ) (cv_a Γn Γd V 0)) (cv_a Γn Γd V 4)) (cv_b Γn Γd V 0)
  unfold xGD; rwa [show 3 * s + s + s + s + s + s = 8 * s by ring] at this

theorem xFN_lt : |xFN Γd V| < 2 ^ (8 * cvSz Γn Γd V) := by
  set s := cvSz Γn Γd V
  have hΓ : |(Γd : ℤ)| < 2 ^ s := by rw [abs_of_nonneg (by positivity)]; exact cv_Γd Γn Γd V
  have := abs_mul_lt (abs_mul_lt (abs_mul_lt (abs_mul_lt (abs_mul_lt (cv_c Γn Γd V 1) (cv_a Γn Γd V 3))
    (cv_a Γn Γd V 1)) (cv_a Γn Γd V 5)) (cv_b Γn Γd V 1)) hΓ
  unfold xFN
  exact this.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))

theorem xFD_lt : |xFD Γn V| < 2 ^ (8 * cvSz Γn Γd V) := by
  set s := cvSz Γn Γd V
  have hΓ : |(Γn : ℤ)| < 2 ^ s := by rw [abs_of_nonneg (by positivity)]; exact cv_Γn Γn Γd V
  have := abs_mul_lt (abs_mul_lt (abs_mul_lt (abs_mul_lt (abs_mul_lt (cv_c Γn Γd V 0) (cv_a Γn Γd V 2))
    hΓ) (cv_a Γn Γd V 0)) (cv_a Γn Γd V 4)) (cv_b Γn Γd V 0)
  unfold xFD
  exact this.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))

theorem cbG_sizes : CB Γn Γd V (xGN Γn Γd V) (xGD Γn Γd V) (V.j + 1) (9 * cvSz Γn Γd V + 9) :=
  cb_sizes Γn Γd V (xGN_lt Γn Γd V) (xGD_lt Γn Γd V)

theorem cbF_sizes : CB Γn Γd V (xFN Γd V) (xFD Γn V) (V.j + 1) (9 * cvSz Γn Γd V + 9) :=
  cb_sizes Γn Γd V (xFN_lt Γn Γd V) (xFD_lt Γn Γd V)

end

end HL

end RM

end RegularSampling
