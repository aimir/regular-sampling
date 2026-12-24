/-
  M5: scaling bounds for the cost functions of N-level operations.

  `opc k B ≤ opc k 0 · (B + 1)^53` and `coinC k M ≤ coinC k 0 · (M + 1)^5`: a component whose values have
  `O(L)` bits costs `O((L + 1)^54)` per round, so a declared work `(L + 1)^e` with `e ≥ 54` pays for it with a
  constant independent of `L`.
-/
import RegularSampling.Machine.RM.NRand

namespace RegularSampling

namespace RM

noncomputable section

theorem skW_scale (x y : ℕ) (hy : 1 ≤ y) : skW (x * y) ≤ skW x * y ^ 2 := by
  unfold skW
  have hy2 : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ hy
  have hxy : x * y ≤ x * y ^ 2 := Nat.mul_le_mul_left x (by nlinarith)
  have h1 : x * y + 1 ≤ (x + 1) * y ^ 2 := by
    calc x * y + 1 ≤ x * y ^ 2 + y ^ 2 := by omega
      _ = (x + 1) * y ^ 2 := by ring
  have h2 : (x * y + 2) ^ 2 ≤ (x + 2) ^ 2 * y ^ 2 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith) 2
  nlinarith

theorem U_scale (x y : ℕ) (hy : 1 ≤ y) : U (x * y) ≤ U x * y ^ 2 := by
  unfold U
  calc 4 * skW (2 * (x * y) + 4) ≤ 4 * skW ((2 * x + 4) * y) := by
        gcongr; exact skW_mono (by nlinarith)
    _ ≤ 4 * (skW (2 * x + 4) * y ^ 2) := by gcongr; exact skW_scale _ _ hy
    _ = 4 * skW (2 * x + 4) * y ^ 2 := by ring

theorem W_scale (x y : ℕ) (hy : 1 ≤ y) : W (x * y) ≤ W x * y ^ 3 := by
  unfold W
  have h1 : x * y + 1 ≤ (x + 1) * y := by nlinarith
  calc 40 * (x * y + 1) * U (41 * (x * y + 1)) ≤ 40 * ((x + 1) * y) * U (41 * (x + 1) * y) := by
        gcongr
        exact U_mono (by nlinarith)
    _ ≤ 40 * ((x + 1) * y) * (U (41 * (x + 1)) * y ^ 2) := by gcongr; exact U_scale _ _ hy
    _ = 40 * (x + 1) * U (41 * (x + 1)) * y ^ 3 := by ring

theorem nK_scale (A V y z : ℕ) (hy : 1 ≤ y) (hz : 1 ≤ z) : nK (A * y) (V * z) ≤ nK A V * (y * z ^ 2 * (y * z) ^ 3) := by
  unfold nK
  have h1 : V * z + 1 ≤ (V + 1) * z := by nlinarith
  have hyz : 1 ≤ y * z := le_trans (by norm_num) (Nat.mul_le_mul hy hz)
  calc A * y * (V * z + 1) ^ 2 * W (A * y * (V * z + 1)) ≤ A * y * ((V + 1) * z) ^ 2 * W (A * (V + 1) * (y * z)) := by
        gcongr
        exact W_mono (by
          calc A * y * (V * z + 1) ≤ A * y * ((V + 1) * z) := Nat.mul_le_mul_left _ h1
            _ = A * (V + 1) * (y * z) := by ring)
    _ ≤ A * y * ((V + 1) * z) ^ 2 * (W (A * (V + 1)) * (y * z) ^ 3) := by gcongr; exact W_scale _ _ hyz
    _ = A * (V + 1) ^ 2 * W (A * (V + 1)) * (y * z ^ 2 * (y * z) ^ 3) := by ring

theorem nA_scale (k B : ℕ) : nA k B ≤ nA k 0 * (B + 1) ^ 12 := by
  unfold nA
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) 12

/-- **Scaling of the operation cost.** -/
theorem opc_scale (k B : ℕ) : opc k B ≤ opc k 0 * (B + 1) ^ 53 := by
  unfold opc
  have hB : 1 ≤ B + 1 := by omega
  have hy : 1 ≤ (B + 1) ^ 12 := Nat.one_le_pow _ _ hB
  calc nK (nA (k + 1) B) ((k + 1) * (B + 1)) ≤ nK (nA (k + 1) 0 * (B + 1) ^ 12) ((k + 1) * (B + 1)) :=
        nK_mono (nA_scale _ _) le_rfl
    _ ≤ nK (nA (k + 1) 0) (k + 1) * ((B + 1) ^ 12 * (B + 1) ^ 2 * ((B + 1) ^ 12 * (B + 1)) ^ 3) :=
        nK_scale _ _ _ _ hy hB
    _ = nK (nA (k + 1) 0) ((k + 1) * (0 + 1)) * (B + 1) ^ 53 := by ring_nf

/-- **Scaling of the coin cost.** -/
theorem coinC_scale (k M : ℕ) : coinC k M ≤ coinC k 0 * (M + 1) ^ 5 := by
  unfold coinC
  have hM : 1 ≤ M + 1 := by omega
  have e1 : (k + 1) * (M + 1) + 1 ≤ ((k + 1) * (0 + 1) + 1) * (M + 1) := by nlinarith
  have e2 : (k + 1) * (M + 1) + 2 ≤ ((k + 1) * (0 + 1) + 2) * (M + 1) := by nlinarith
  have hU := (U_mono e1).trans (U_scale ((k + 1) * (0 + 1) + 1) (M + 1) hM)
  have hK : nK (nA (k + 1) 0) ((k + 1) * (M + 1) + 2) ≤
      nK (nA (k + 1) 0) ((k + 1) * (0 + 1) + 2) * (M + 1) ^ 5 := by
    calc nK (nA (k + 1) 0) ((k + 1) * (M + 1) + 2)
        ≤ nK (nA (k + 1) 0 * 1) (((k + 1) * (0 + 1) + 2) * (M + 1)) := by rw [mul_one]; exact nK_mono le_rfl e2
      _ ≤ nK (nA (k + 1) 0) ((k + 1) * (0 + 1) + 2) * (1 * (M + 1) ^ 2 * (1 * (M + 1)) ^ 3) :=
        nK_scale _ _ _ _ le_rfl hM
      _ = _ := by ring
  have hp2 : (M + 1) ^ 2 ≤ (M + 1) ^ 5 := Nat.pow_le_pow_right hM (by norm_num)
  have hp0 : 1 ≤ (M + 1) ^ 5 := Nat.one_le_pow _ _ hM
  nlinarith

end

end RM

end RegularSampling
