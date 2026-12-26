/-
  Certified numerics on the machine: the `F_p` program's Laplacian and determinant are bounded (math).

  The logistic values are below `2^{P'}` (`aLN_le_pow`), the scaled Laplacian's entries lie in `[0, m 4^{P'}]`
  (`niN_bounds_all`), its leading minors are positive (`FpIn.lead_pos`, from `lead_det_pos` at `FpAlg`), so the
  bordering's determinant and adjugate are below `m! (m 4^{P'})^m ≤ 4^{m² + m P'}` (`FpIn.D_le`, `FpIn.Ad_le`).
-/
import RegularSampling.Machine.RM.FpExpoB

namespace RegularSampling

namespace RM

namespace HL

open Num Finset IM IM.CumAux

theorem aLN_le_pow (P bW : ℕ) (w : ℕ → ℕ) (j k : ℕ) : aLN P bW w j k ≤ 2 ^ P := by
  unfold aLN
  rcases Nat.eq_zero_or_pos (bW ^ 2 + w j * w k) with h | h
  · rw [h, Nat.div_zero]; positivity
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (bW ^ 2 + w j * w k)]; exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

theorem niN_bounds_all {m P : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ → ℕ} (ha : ∀ j k, a j k ≤ 2 ^ P) (j k : ℕ) :
    0 ≤ niN P m a j k ∧ niN P m a j k ≤ m * (2 ^ P * 2 ^ P) := by
  unfold niN
  split_ifs with h
  · have hb : ∀ l ∈ range m, 0 ≤ niTerm P a j l ∧ niTerm P a j l ≤ 2 ^ P * 2 ^ P := fun l _ => by
      unfold niTerm; split_ifs
      · exact ⟨le_rfl, by positivity⟩
      · exact wIN_bounds P a j l (ha j l)
    refine ⟨sum_nonneg fun l hl => (hb l hl).1, ?_⟩
    calc ∑ l ∈ range m, niTerm P a j l ≤ ∑ _l ∈ range m, (2 ^ P * 2 ^ P : ℤ) := sum_le_sum fun l hl => (hb l hl).2
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  · obtain ⟨h0, h1⟩ := wIN_bounds P a j k (ha j k)
    refine ⟨h0, h1.trans ?_⟩
    have : (1 : ℤ) ≤ m := by exact_mod_cast hm
    have : (0 : ℤ) ≤ 2 ^ P * 2 ^ P := by positivity
    nlinarith

theorem factorial_mul_pow_le (m P : ℕ) : m.factorial * (m * (2 ^ P * 2 ^ P)) ^ m ≤ 4 ^ (m * m + m * P) := by
  have h1 : m.factorial ≤ m ^ m := Nat.factorial_le_pow m
  have hmm : m * m ≤ 4 ^ m := by
    have h := Nat.mul_le_mul (Nat.lt_two_pow_self (n := m)).le (Nat.lt_two_pow_self (n := m)).le
    rw [← mul_pow] at h; simpa using h
  have h2 : m ^ m * m ^ m ≤ 4 ^ (m * m) := by
    rw [← mul_pow]
    calc (m * m) ^ m ≤ (4 ^ m) ^ m := Nat.pow_le_pow_left hmm m
      _ = 4 ^ (m * m) := by rw [← pow_mul]
  have h4 : (2 : ℕ) ^ P * 2 ^ P = 4 ^ P := by rw [← mul_pow]; norm_num
  rw [h4, mul_pow, ← pow_mul, mul_comm P m, pow_add]
  calc m.factorial * (m ^ m * 4 ^ (m * P)) ≤ m ^ m * (m ^ m * 4 ^ (m * P)) := Nat.mul_le_mul_right _ h1
    _ = (m ^ m * m ^ m) * 4 ^ (m * P) := by ring
    _ ≤ 4 ^ (m * m) * 4 ^ (m * P) := Nat.mul_le_mul_right _ h2

namespace FpIn

variable (I : FpIn)

theorem a_le (j k : ℕ) : I.a j k ≤ 2 ^ I.Pp := aLN_le_pow _ _ _ _ _

theorem Nm_bounds (hm : 1 ≤ I.m) (j k : ℕ) : 0 ≤ I.Nm j k ∧ I.Nm j k ≤ I.m * (2 ^ I.Pp * 2 ^ I.Pp) :=
  niN_bounds_all hm I.a_le j k

theorem lead_eq (k : ℕ) (hk : k ≤ I.m) :
    Border.lead I.Nm k = Border.lead (NI (I.p + I.Lf) (fpA I.c₀ I.Lf I.yF I.p)) k := by
  ext i j
  simp only [Border.lead, Matrix.of_apply]
  rw [NI_eq _ (fpA I.c₀ I.Lf I.yF I.p) I.a (fun j k hj hk => (I.fpA_eq ⟨j, hj⟩ ⟨k, hk⟩).symm)
    (by omega) (by omega), I.pL]; rfl

/-- **The leading minors of the Laplacian are positive.** -/
theorem lead_pos (hm : 7 ≤ I.m) {C : ℝ} (ht : Tame C I.yF) (hC : C + 2 ≤ I.c₀) {ℓ₀ r₀ : ℕ}
    (hL : 2 * Kall C I.m ℓ₀ r₀ ≤ 2 ^ I.Lf) : ∀ k ≤ I.m, 0 < (Border.lead I.Nm k).det := by
  obtain ⟨hε, -⟩ := Kall_eps hm hL I.p
  have hwl := wLo_pos C (show 2 ≤ I.m by omega)
  have ha : ∀ j k, 0 < fpA I.c₀ I.Lf I.yF I.p j k ∧ fpA I.c₀ I.Lf I.yF I.p j k < 2 ^ (I.p + I.Lf) := fun j k =>
    ⟨fpA_pos (by omega) ht hC I.Lf I.p (by linarith) j k, fpA_lt _ _ _ _ j k⟩
  intro k hk
  rw [I.lead_eq k hk]
  exact lead_det_pos (by omega) ha (fpA_symm _ _ _ _) k hk

theorem bord_bounds (hm : 7 ≤ I.m) {C : ℝ} (ht : Tame C I.yF) (hC : C + 2 ≤ I.c₀) {ℓ₀ r₀ : ℕ}
    (hL : 2 * Kall C I.m ℓ₀ r₀ ≤ 2 ^ I.Lf) :
    |I.D| ≤ ((4 ^ (I.m * I.m + I.m * I.Pp) : ℕ) : ℤ) ∧
      ∀ i j, i < I.m → j < I.m → |I.Ad i j| ≤ ((4 ^ (I.m * I.m + I.m * I.Pp) : ℕ) : ℤ) := by
  have hpos := I.lead_pos hm ht hC hL
  set B : ℤ := ((I.m * (2 ^ I.Pp * 2 ^ I.Pp) : ℕ) : ℤ) with hB
  have hB1 : 1 ≤ B := by
    rw [hB]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by positivity))
  have hN : ∀ j k, |I.Nm j k| ≤ B := fun j k => by
    obtain ⟨h0, h1⟩ := I.Nm_bounds (by omega) j k
    rw [abs_of_nonneg h0, hB]; push_cast; exact h1
  obtain ⟨hD, hAd⟩ := bord_bound I.Nm hB1 hN (k := I.m) (fun k hk => (hpos k hk).ne')
  have hfin : ((I.m.factorial : ℕ) : ℤ) * B ^ I.m ≤ ((4 ^ (I.m * I.m + I.m * I.Pp) : ℕ) : ℤ) := by
    rw [hB]; exact_mod_cast factorial_mul_pow_le I.m I.Pp
  exact ⟨hD.trans hfin, fun i j hi hj => (hAd i j hi hj).trans hfin⟩

end FpIn

end HL

end RM

end RegularSampling
