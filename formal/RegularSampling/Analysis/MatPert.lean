/-
  Certified numerics: perturbation of inverses and determinants.

  * `abs_det_le_colsum`: `|det N| ≤ Π_i Σ_j |N_ji|` (the Leibniz sum is dominated by the expanded product);
  * `det_one_add_sub_one`: `|det(1 + X) − 1| ≤ (1 + ρ)^n − 1` if every row of `X` has `ℓ¹` norm at most `ρ` (replace
    the rows one at a time; multilinearity and the bound above);
  * `inv_sub_le`: `|(Q′⁻¹ − Q⁻¹)_jk| ≤ r′ ε r` from `Q′⁻¹ − Q⁻¹ = Q′⁻¹ (Q − Q′) Q⁻¹`, with row sums of `|Q′⁻¹|` at most
    `r′`, column sums of `|Q⁻¹|` at most `r`, and entries of `Q′ − Q` at most `ε`.
-/
import Mathlib

namespace RegularSampling.Num

open Finset Matrix

variable {n : ℕ}

/-- **The Leibniz bound** by column sums. -/
theorem abs_det_le_colsum (N : Matrix (Fin n) (Fin n) ℝ) : |N.det| ≤ ∏ i, ∑ j, |N j i| := by
  classical
  rw [det_apply]
  calc |∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, N (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ i, N (σ i) i| := abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ i, |N (σ i) i| := by
        refine sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def, abs_zsmul, abs_prod]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    _ = ∑ f ∈ univ.map ⟨fun σ : Equiv.Perm (Fin n) => (σ : Fin n → Fin n), DFunLike.coe_injective⟩,
          ∏ i, |N (f i) i| := by rw [sum_map]; rfl
    _ ≤ ∑ f : Fin n → Fin n, ∏ i, |N (f i) i| :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun f _ _ => prod_nonneg fun i _ => abs_nonneg _
    _ = ∏ i, ∑ j, |N j i| := by
        rw [Finset.prod_univ_sum]; simp [Fintype.piFinset_univ]

/-- **The Leibniz bound** by row sums. -/
theorem abs_det_le_rowsum (N : Matrix (Fin n) (Fin n) ℝ) : |N.det| ≤ ∏ i, ∑ j, |N i j| := by
  rw [← det_transpose]
  exact abs_det_le_colsum Nᵀ

/-- The matrix with the first `t` rows from `1 + X` and the others from `1`. -/
def rowMix (X : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if (i : ℕ) < t then (1 + X) i j else (1 : Matrix (Fin n) (Fin n) ℝ) i j

/-- **The determinant of a perturbed identity**: `|det(1 + X) − 1| ≤ n ρ (1 + ρ)^{n−1}` when every row of `X` has
`ℓ¹` norm at most `ρ`. -/
theorem det_one_add_sub_one (X : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hX : ∀ j, ∑ k, |X j k| ≤ ρ) :
    |(1 + X).det - 1| ≤ n * ρ * (1 + ρ) ^ (n - 1) := by
  classical
  have hrow1 : ∀ i, ∑ j, |(1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1 + ρ := by
    intro i
    rw [sum_eq_single i (fun j _ hj => by rw [one_apply_ne' hj, abs_zero]) (by simp)]
    simp; linarith
  have hrowX : ∀ i, ∑ j, |(1 + X) i j| ≤ 1 + ρ := by
    intro i
    calc ∑ j, |(1 + X) i j| ≤ ∑ j, (|(1 : Matrix (Fin n) (Fin n) ℝ) i j| + |X i j|) :=
          sum_le_sum fun j _ => abs_add_le _ _
      _ = ∑ j, |(1 : Matrix (Fin n) (Fin n) ℝ) i j| + ∑ j, |X i j| := sum_add_distrib
      _ ≤ 1 + ρ := by
        have : ∑ j, |(1 : Matrix (Fin n) (Fin n) ℝ) i j| = 1 := by
          rw [sum_eq_single i (fun j _ hj => by rw [one_apply_ne' hj, abs_zero]) (by simp)]; simp
        rw [this]; linarith [hX i]
  have key : ∀ t, t ≤ n → |(rowMix X t).det - 1| ≤ t * ρ * (1 + ρ) ^ (n - 1) := by
    intro t
    induction t with
    | zero =>
      intro _
      have : rowMix X 0 = 1 := by ext i j; simp [rowMix]
      rw [this, det_one]; simp
    | succ t ih =>
      intro ht
      obtain ⟨τ, hτ⟩ : ∃ τ : Fin n, (τ : ℕ) = t := ⟨⟨t, by omega⟩, rfl⟩
      have hupd : rowMix X (t + 1) = (rowMix X t).updateRow τ ((1 : Matrix (Fin n) (Fin n) ℝ) τ + X τ) := by
        ext i j
        by_cases hi : i = τ
        · subst hi; simp [rowMix, updateRow_self, hτ]
        · rw [updateRow_ne hi]
          have : ((i : ℕ) < t + 1 ↔ (i : ℕ) < t) := by
            constructor
            · intro h; rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
              · exact h
              · exact absurd (Fin.ext (h.trans hτ.symm)) hi
            · intro h; omega
          simp only [rowMix, of_apply, this]
      have hself : (rowMix X t).updateRow τ ((1 : Matrix (Fin n) (Fin n) ℝ) τ) = rowMix X t := by
        ext i j
        by_cases hi : i = τ
        · subst hi; simp [rowMix, updateRow_self, hτ]
        · rw [updateRow_ne hi]
      rw [hupd, det_updateRow_add, hself]
      set N := (rowMix X t).updateRow τ (X τ)
      have hN : |N.det| ≤ ρ * (1 + ρ) ^ (n - 1) := by
        refine (abs_det_le_rowsum N).trans ?_
        rw [← mul_prod_erase _ _ (mem_univ τ)]
        have h1 : ∑ j, |N τ j| ≤ ρ := by simp only [N, updateRow_self]; exact hX τ
        have h2 : ∏ i ∈ univ.erase τ, ∑ j, |N i j| ≤ (1 + ρ) ^ (n - 1) := by
          calc ∏ i ∈ univ.erase τ, ∑ j, |N i j| ≤ ∏ _i ∈ univ.erase τ, (1 + ρ) :=
                prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => abs_nonneg _) fun i hi => by
                  have hi' := ne_of_mem_erase hi
                  simp only [N, updateRow_ne hi', rowMix, of_apply]
                  split_ifs
                  · exact hrowX i
                  · exact hrow1 i
            _ = (1 + ρ) ^ (n - 1) := by
                rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        exact mul_le_mul h1 h2 (prod_nonneg fun i _ => sum_nonneg fun j _ => abs_nonneg _) hρ
      have := ih (by omega)
      calc |(rowMix X t).det + N.det - 1| ≤ |(rowMix X t).det - 1| + |N.det| := by
            rw [show (rowMix X t).det + N.det - 1 = ((rowMix X t).det - 1) + N.det by ring]; exact abs_add_le _ _
        _ ≤ t * ρ * (1 + ρ) ^ (n - 1) + ρ * (1 + ρ) ^ (n - 1) := add_le_add this hN
        _ = ((t + 1 : ℕ) : ℝ) * ρ * (1 + ρ) ^ (n - 1) := by push_cast; ring
  have hn : rowMix X n = 1 + X := by ext i j; simp [rowMix, i.2]
  have := key n le_rfl
  rwa [hn] at this

/-- **Perturbation of the inverse**, entrywise. -/
theorem inv_sub_le (Q Q' : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det) (hQ' : IsUnit Q'.det) (ε r r' : ℝ)
    (hE : ∀ a b, |Q' a b - Q a b| ≤ ε) (hr' : ∀ j, ∑ a, |Q'⁻¹ j a| ≤ r') (hr : ∀ k, ∑ b, |Q⁻¹ b k| ≤ r)
    (j k : Fin n) : |Q'⁻¹ j k - Q⁻¹ j k| ≤ r' * ε * r := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hE j j)
  have e : Q'⁻¹ - Q⁻¹ = Q'⁻¹ * (Q - Q') * Q⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ hQ', Matrix.mul_assoc, mul_nonsing_inv _ hQ, Matrix.one_mul,
      Matrix.mul_one]
  have e2 : Q'⁻¹ j k - Q⁻¹ j k = (Q'⁻¹ * (Q - Q') * Q⁻¹) j k := by rw [← e]; rfl
  rw [e2]
  simp only [Matrix.mul_apply]
  calc |∑ b, (∑ a, Q'⁻¹ j a * (Q - Q') a b) * Q⁻¹ b k| ≤ ∑ b, |(∑ a, Q'⁻¹ j a * (Q - Q') a b) * Q⁻¹ b k| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ b, (r' * ε) * |Q⁻¹ b k| := sum_le_sum fun b _ => by
        rw [abs_mul]
        gcongr
        calc |∑ a, Q'⁻¹ j a * (Q - Q') a b| ≤ ∑ a, |Q'⁻¹ j a * (Q - Q') a b| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ a, |Q'⁻¹ j a| * ε := sum_le_sum fun a _ => by
              rw [abs_mul, Matrix.sub_apply, abs_sub_comm]; gcongr; exact hE a b
          _ = (∑ a, |Q'⁻¹ j a|) * ε := (sum_mul _ _ _).symm
          _ ≤ r' * ε := by gcongr; exact hr' j
    _ = r' * ε * ∑ b, |Q⁻¹ b k| := (mul_sum _ _ _).symm
    _ ≤ r' * ε * r := by
        have : 0 ≤ r' := (sum_nonneg fun a _ => abs_nonneg _).trans (hr' j)
        gcongr; exact hr k

/-- **Perturbation of the determinant**: `|det Q′ / det Q − 1| ≤ n ρ (1 + ρ)^{n−1}` with `ρ = r n ε`. -/
theorem det_ratio_le (Q Q' : Matrix (Fin n) (Fin n) ℝ) (hQ : IsUnit Q.det) (ε r : ℝ) (hε : 0 ≤ ε) (hr0 : 0 ≤ r)
    (hE : ∀ a b, |Q' a b - Q a b| ≤ ε) (hr : ∀ j, ∑ a, |Q⁻¹ j a| ≤ r) :
    |Q'.det / Q.det - 1| ≤ n * (r * n * ε) * (1 + r * n * ε) ^ (n - 1) := by
  have hQ0 : Q.det ≠ 0 := hQ.ne_zero
  have e : Q' = Q * (1 + Q⁻¹ * (Q' - Q)) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv _ hQ, Matrix.one_mul]; abel
  have hd : Q'.det / Q.det = (1 + Q⁻¹ * (Q' - Q)).det := by
    conv_lhs => rw [e]
    rw [det_mul]; field_simp
  rw [hd]
  refine det_one_add_sub_one _ _ (by positivity) fun j => ?_
  simp only [Matrix.mul_apply]
  calc ∑ k, |∑ a, Q⁻¹ j a * (Q' - Q) a k| ≤ ∑ k, ∑ a, |Q⁻¹ j a| * ε := sum_le_sum fun k _ =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => by rw [abs_mul, Matrix.sub_apply]; gcongr; exact hE a k)
    _ = n * ((∑ a, |Q⁻¹ j a|) * ε) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_mul]
    _ ≤ n * (r * ε) := by gcongr; exact hr j
    _ = r * n * ε := by ring

end RegularSampling.Num
