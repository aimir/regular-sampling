/-
  Certified numerics on the machine: sizes in the `K_m` block.

  For `1 ≤ k ≤ N` the factors satisfy `|kfN k|, |kfD k| ≤ (a + b + 1)² (N + 1)^8`, so for `m ≤ N` the products
  satisfy `|kN m|, |kD m| ≤ ((a + b + 1)² (N + 1)^8)^N`; the block's size hypotheses hold with `K = N + 1`,
  `μ = N + 1 + a + b + m₁` (`kB_node`).
-/
import RegularSampling.Machine.RM.FpK

namespace RegularSampling

namespace RM

namespace HL

open Num Finset

/-- The bound on a factor. -/
def kfB (a b N : ℕ) : ℕ := (a + b + 1) ^ 2 * (N + 1) ^ 8

theorem kf_cube {a b k N : ℕ} (hk : k ≤ N) : b * k * k * k + a ≤ (a + b + 1) * (N + 1) ^ 3 := by
  have c : k * k * k ≤ (N + 1) ^ 3 := by
    calc k * k * k = k ^ 3 := by ring
      _ ≤ (N + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have c1 : 1 ≤ (N + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  calc b * k * k * k + a = b * (k * k * k) + a * 1 := by ring
    _ ≤ b * (N + 1) ^ 3 + a * (N + 1) ^ 3 := Nat.add_le_add (Nat.mul_le_mul_left _ c) (Nat.mul_le_mul_left _ c1)
    _ ≤ (a + b + 1) * (N + 1) ^ 3 := by nlinarith

theorem kfN_abs {a b k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) : |kfN a b k| ≤ (kfB a b N : ℤ) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have e : kfN a b (k' + 1) = (((((k' + 1) * (k' + 1) + 1) * (b * (k' + 1) * (k' + 1) * (k' + 1) + a) *
      (b * k' * k' * k')) : ℕ) : ℤ) := by
    unfold kfN; push_cast; ring
  rw [e, abs_of_nonneg (by positivity)]
  have h1 : (k' + 1) * (k' + 1) + 1 ≤ (N + 1) ^ 2 := by nlinarith
  have h2 := kf_cube (a := a) (b := b) hkN
  have h3 : b * k' * k' * k' ≤ (a + b + 1) * (N + 1) ^ 3 := le_trans (by omega) (kf_cube (a := a) (b := b) (show k' ≤ N by omega))
  have : ((k' + 1) * (k' + 1) + 1) * (b * (k' + 1) * (k' + 1) * (k' + 1) + a) * (b * k' * k' * k') ≤ kfB a b N := by
    calc _ ≤ (N + 1) ^ 2 * ((a + b + 1) * (N + 1) ^ 3) * ((a + b + 1) * (N + 1) ^ 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = kfB a b N := by unfold kfB; ring
  exact_mod_cast this

theorem kfD_abs {a b k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) : |kfD a b k| ≤ (kfB a b N : ℤ) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set P : ℕ := (k' + 1) * (k' + 1) * (b * (k' + 1) * (k' + 1) * (k' + 1)) with hP
  set Q : ℕ := b * k' * k' * k' with hQ
  have e : kfD a b (k' + 1) = (P : ℤ) * ((Q : ℤ) - a) := by unfold kfD; rw [hP, hQ]; push_cast; ring
  have h1 : (k' + 1) * (k' + 1) ≤ (N + 1) ^ 2 := by nlinarith
  have h2 : b * (k' + 1) * (k' + 1) * (k' + 1) ≤ (a + b + 1) * (N + 1) ^ 3 := le_trans (by omega) (kf_cube hkN)
  have h3 : Q + a ≤ (a + b + 1) * (N + 1) ^ 3 := kf_cube (show k' ≤ N by omega)
  rw [e, abs_mul, abs_of_nonneg (Nat.cast_nonneg P)]
  have h4 : |(Q : ℤ) - a| ≤ ((Q + a : ℕ) : ℤ) := by
    rw [abs_le]; push_cast; constructor <;> linarith [(Nat.cast_nonneg Q : (0 : ℤ) ≤ _),
      (Nat.cast_nonneg a : (0 : ℤ) ≤ _)]
  have h5 : P * (Q + a) ≤ kfB a b N := by
    calc _ ≤ (N + 1) ^ 2 * ((a + b + 1) * (N + 1) ^ 3) * ((a + b + 1) * (N + 1) ^ 3) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = kfB a b N := by unfold kfB; ring
  calc _ ≤ (P : ℤ) * ((Q + a : ℕ) : ℤ) := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg P)
    _ ≤ _ := by exact_mod_cast h5

theorem kfB_pos (a b N : ℕ) : 1 ≤ kfB a b N := by unfold kfB; show 0 < _; positivity

/-- **The products' sizes.** -/
theorem k_abs_le {a b m₁ m N : ℕ} (hm : m ≤ N) :
    |kN a b m₁ m| ≤ ((kfB a b N ^ N : ℕ) : ℤ) ∧ |kD a b m₁ m| ≤ ((kfB a b N ^ N : ℕ) : ℤ) := by
  have hB := kfB_pos a b N
  have hpow : ((kfB a b N : ℤ)) ^ (m - m₁) ≤ ((kfB a b N ^ N : ℕ) : ℤ) := by
    push_cast; exact pow_le_pow_right₀ (by exact_mod_cast hB) (by omega)
  constructor
  · unfold kN; rw [Finset.abs_prod]
    refine le_trans ?_ hpow
    calc _ ≤ ∏ _i ∈ range (m - m₁), (kfB a b N : ℤ) := Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          fun i hi => kfN_abs (by omega) (by have := mem_range.1 hi; omega)
      _ = _ := by rw [prod_const, card_range]
  · unfold kD; rw [Finset.abs_prod]
    refine le_trans ?_ hpow
    calc _ ≤ ∏ _i ∈ range (m - m₁), (kfB a b N : ℤ) := Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          fun i hi => kfD_abs (by omega) (by have := mem_range.1 hi; omega)
      _ = _ := by rw [prod_const, card_range]

/-- **The block's size hypotheses**, with `K = N + 1`, `μ = N + 1 + a + b + m₁`. -/
theorem kB_node {a b m₁ m N : ℕ} (hm : m ≤ N) : KB a b m₁ m (N + 1) (N + 1 + a + b + m₁) := by
  have h : ∀ x, x ≤ N + 1 + a + b + m₁ → x ≤ 2 ^ (N + 1 + a + b + m₁) := fun x hx =>
    hx.trans (Nat.lt_two_pow_self).le
  exact ⟨by omega, h _ (by omega), by omega, h _ (by omega), h _ (by omega), h _ (by omega)⟩

end HL

end RM

end RegularSampling
