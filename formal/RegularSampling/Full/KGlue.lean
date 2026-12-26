/-
  The correction product `K_m` on the machine: the block `kProg` (`FpK`) with `c_p = qn c_p / qd c_p` computes
  `K_m` as an exact fraction (`Kfac_mach`).
-/
import RegularSampling.Machine.RM.FpK
import RegularSampling.Full.ExactDesign
import RegularSampling.Full.ClsMath
import RegularSampling.Full.Leaves

namespace RegularSampling

namespace FullParams

open RM Finset

variable (Θ : FullParams)

theorem cp_eq (hcp : 0 ≤ Θ.cp) : ((qn Θ.cp : ℕ) : ℚ) / (qd Θ.cp : ℕ) = Θ.cp := by
  unfold qn qd
  have : ((Θ.cp.num.toNat : ℕ) : ℤ) = Θ.cp.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hcp)
  rw [show ((Θ.cp.num.toNat : ℕ) : ℚ) = ((Θ.cp.num : ℤ) : ℚ) by rw [← this]; rfl]
  exact Rat.num_div_den Θ.cp

theorem Ioc_eq_image (a m : ℕ) : Finset.Ioc a m = (range (m - a)).image (fun i => a + 1 + i) := by
  ext k
  simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨k - (a + 1), by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩; omega

/-- **`K_m` on the machine.** -/
theorem Kfac_mach (hcp : 1 ≤ Θ.cp) (hm1 : 1 ≤ Θ.m₁) (hcube : 2 * Θ.cp ≤ (Θ.m₁ : ℚ) ^ 3) (m : ℕ) :
    Θ.Kfac m = (HL.kN (qn Θ.cp) (qd Θ.cp) Θ.m₁ m : ℚ) / HL.kD (qn Θ.cp) (qd Θ.cp) Θ.m₁ m := by
  set a := qn Θ.cp
  set b := qd Θ.cp
  have hb : (0 : ℚ) < b := by exact_mod_cast qd_pos Θ.cp
  have hcpab : (a : ℚ) / b = Θ.cp := cp_eq Θ (by linarith)
  have hfac : ∀ i, (1 + 1 / ((Θ.m₁ + 1 + i : ℕ) : ℚ) ^ 2) * (1 + Θ.cp / ((Θ.m₁ + 1 + i : ℕ) : ℚ) ^ 3) /
      (1 - Θ.cp / ((Θ.m₁ + 1 + i - 1 : ℕ) : ℚ) ^ 3) =
      (HL.kfN a b (Θ.m₁ + 1 + i) : ℚ) / HL.kfD a b (Θ.m₁ + 1 + i) := by
    intro i
    have hk1 : ((Θ.m₁ + 1 + i - 1 : ℕ) : ℚ) = (Θ.m₁ : ℚ) + i := by push_cast [show Θ.m₁ + 1 + i - 1 = Θ.m₁ + i by omega]; ring
    rw [hk1, ← hcpab]
    have hm0 : (1 : ℚ) ≤ Θ.m₁ := by exact_mod_cast hm1
    have hpos : (0 : ℚ) < ((Θ.m₁ : ℚ) + i) ^ 3 := by positivity
    have hge : (Θ.m₁ : ℚ) ^ 3 ≤ ((Θ.m₁ : ℚ) + i) ^ 3 := pow_le_pow_left₀ (by positivity) (by simp) 3
    have hlt : (a : ℚ) < b * ((Θ.m₁ : ℚ) + i) ^ 3 := by
      have h1 : (a : ℚ) / b < ((Θ.m₁ : ℚ) + i) ^ 3 := by rw [hcpab]; nlinarith
      rwa [div_lt_iff₀ hb, mul_comm] at h1
    have hk : (0 : ℚ) < ((Θ.m₁ + 1 + i : ℕ) : ℚ) := by positivity
    have hden : (b : ℚ) * ((Θ.m₁ : ℚ) + i) ^ 3 - a ≠ 0 := by linarith
    simp only [HL.kfN, HL.kfD]
    push_cast
    have e1 : ((Θ.m₁ : ℚ) + 1 + i - 1) = (Θ.m₁ : ℚ) + i := by ring
    rw [e1]
    have hk' : (Θ.m₁ : ℚ) + 1 + i ≠ 0 := by positivity
    have hmi : (Θ.m₁ : ℚ) + i ≠ 0 := by positivity
    have hden' : (b : ℚ) * ((Θ.m₁ : ℚ) + i) * ((Θ.m₁ : ℚ) + i) * ((Θ.m₁ : ℚ) + i) - a ≠ 0 := by
      rw [show (b : ℚ) * ((Θ.m₁ : ℚ) + i) * ((Θ.m₁ : ℚ) + i) * ((Θ.m₁ : ℚ) + i) = b * ((Θ.m₁ : ℚ) + i) ^ 3 by ring]
      exact hden
    have hb' : (b : ℚ) ≠ 0 := hb.ne'
    field_simp
  unfold Kfac HL.kN HL.kD
  rw [Ioc_eq_image, prod_image (fun x _ y _ h => by simpa using h), Int.cast_prod, Int.cast_prod, ← prod_div_distrib]
  exact prod_congr rfl fun i _ => hfac i

end FullParams

end RegularSampling
