/-
  [IM] §4.3 (Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731): helper steps for the assembly of
  Corollary `Ibound`: monotonicity of `GoodT` in `K`, the size of the comparison terms `L₂ + L₃ + L₁(s₁ + s₃)`
  (`= O(S₁ + ΛS₁²) = O(|J|)`), the regime dichotomy, and the smallness of `Tx` on the cuboid.
-/
import RegularSampling.Analysis.IMProof.TileArith

namespace RegularSampling.IM

namespace IBoundAux

open Finset Matrix MainAux MishaAux

variable {m : ℕ}

theorem GoodT.mono {Q : Matrix (Fin m) (Fin m) ℝ} {s K K' : ℝ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : GoodT Q s K T) (hK : K ≤ K') : GoodT Q s K' T where
  diag := hT.diag
  row j := (hT.row j).trans hK
  col k := (hT.col k).trans hK
  rowInv j := (hT.rowInv j).trans hK
  near j k := (hT.near j k).trans (div_le_div_of_nonneg_right hK (Nat.cast_nonneg _))
  nearInv j k := (hT.nearInv j k).trans (div_le_div_of_nonneg_right hK (Nat.cast_nonneg _))

theorem goodT_det_ne {Q : Matrix (Fin m) (Fin m) ℝ} {s K : ℝ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : GoodT Q s K T) : T.det ≠ 0 := by
  intro h0
  have h := congrArg Matrix.det hT.diag
  rw [det_mul, det_mul, det_one, h0, mul_zero] at h
  exact zero_ne_one h

theorem goodT_TQT {Q : Matrix (Fin m) (Fin m) ℝ} {s K : ℝ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : GoodT Q s K T) (hs : s ≠ 0) : T.transpose * Q * T = s • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have h := congrArg (fun A => s • A) hT.diag
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hs, one_smul] at h
  exact h

/-- **The comparison terms are `O(|J|)`.** -/
theorem Lstuff_le {e6 K a Λ τ S₁ n W : ℝ} {m : ℕ} (he6 : 0 ≤ e6) (hK : 0 ≤ K) (hΛ : 0 < Λ) (hm : 0 < m)
    (hτ : τ = Λ * m) (hτ1 : 1 ≤ τ) (hS₁ : 0 ≤ S₁) (hW : S₁ ≤ n * W) (hsq : Λ * S₁ ^ 2 ≤ 2 * n) :
    16 * e6 * (K * S₁) + 128 * e6 * (K * S₁) / Real.sqrt τ +
        K ^ 2 * (4 * (e6 * Λ) * m * (K * S₁)) / (2 * Real.sqrt τ) *
          ((a + 1 + 4 * e6 * K ^ 2 * Λ * (m * (K * S₁ / m) + 3 * (K * S₁))) / (2 * Real.sqrt τ) +
            72 * e6 / Real.sqrt τ) ≤
      (144 * e6 * K * W + K ^ 3 * e6 * (|a| + 1 + 144 * e6) * W + 32 * e6 ^ 2 * K ^ 6) * n := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hs1 : 1 ≤ Real.sqrt τ := Real.one_le_sqrt.2 hτ1
  have hs0 : 0 < Real.sqrt τ := by linarith
  have hss : Real.sqrt τ * Real.sqrt τ = Λ * m := by rw [Real.mul_self_sqrt (by linarith), hτ]
  have e3 : K ^ 2 * (4 * (e6 * Λ) * m * (K * S₁)) / (2 * Real.sqrt τ) *
      ((a + 1 + 4 * e6 * K ^ 2 * Λ * (m * (K * S₁ / m) + 3 * (K * S₁))) / (2 * Real.sqrt τ) +
        72 * e6 / Real.sqrt τ) =
      K ^ 3 * e6 * S₁ * (a + 1 + 144 * e6) + 16 * e6 ^ 2 * K ^ 6 * (Λ * S₁ ^ 2) := by
    field_simp
    rw [show Real.sqrt τ ^ 2 = Λ * m by rw [sq, hss]]
    field_simp
    ring
  rw [e3]
  have h2 : 128 * e6 * (K * S₁) / Real.sqrt τ ≤ 128 * e6 * (K * S₁) :=
    div_le_self (by positivity) hs1
  have hKS : K * S₁ ≤ K * (n * W) := mul_le_mul_of_nonneg_left hW hK
  have h3 : K ^ 3 * e6 * S₁ * (a + 1 + 144 * e6) ≤ K ^ 3 * e6 * (n * W) * (|a| + 1 + 144 * e6) := by
    have ha : a + 1 + 144 * e6 ≤ |a| + 1 + 144 * e6 := by linarith [le_abs_self a]
    have hp : 0 ≤ |a| + 1 + 144 * e6 := by positivity
    calc K ^ 3 * e6 * S₁ * (a + 1 + 144 * e6) ≤ K ^ 3 * e6 * S₁ * (|a| + 1 + 144 * e6) :=
          mul_le_mul_of_nonneg_left ha (by positivity)
      _ ≤ K ^ 3 * e6 * (n * W) * (|a| + 1 + 144 * e6) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by positivity)) hp
  have h4 : 16 * e6 ^ 2 * K ^ 6 * (Λ * S₁ ^ 2) ≤ 16 * e6 ^ 2 * K ^ 6 * (2 * n) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hKS (by positivity : (0 : ℝ) ≤ 144 * e6)]

/-- `s₁ ≤ (|a| + 1)/2 + 8e₆K³·18κ²` when `ΛS₁ ≤ 18κ²√τ`. -/
theorem s1_le {e6 K a Λ τ S₁ κ : ℝ} {m : ℕ} (he6 : 0 ≤ e6) (hK : 0 ≤ K) (hm : 0 < m) (hτ1 : 1 ≤ τ)
    (hΛS : Λ * S₁ ≤ 18 * κ ^ 2 * Real.sqrt τ) :
    (a + 1 + 4 * e6 * K ^ 2 * Λ * (m * (K * S₁ / m) + 3 * (K * S₁))) / (2 * Real.sqrt τ) ≤
      |a| + 1 + 144 * e6 * K ^ 3 * κ ^ 2 := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hs1 : 1 ≤ Real.sqrt τ := Real.one_le_sqrt.2 hτ1
  have hs0 : 0 < Real.sqrt τ := by linarith
  have e : a + 1 + 4 * e6 * K ^ 2 * Λ * (m * (K * S₁ / m) + 3 * (K * S₁)) =
      a + 1 + 16 * e6 * K ^ 3 * (Λ * S₁) := by field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]
  have h1 : 16 * e6 * K ^ 3 * (Λ * S₁) ≤ 16 * e6 * K ^ 3 * (18 * κ ^ 2 * Real.sqrt τ) :=
    mul_le_mul_of_nonneg_left hΛS (by positivity)
  have h2 : a + 1 ≤ (|a| + 1) * (2 * Real.sqrt τ) := by
    have := le_abs_self a
    have : 0 ≤ |a| + 1 := by positivity
    nlinarith
  nlinarith [sq_nonneg κ, pow_nonneg hK 3]

/-- The regime dichotomy for one edge. -/
theorem regime_of {lam ζ e6 Λ : ℝ} (hl : lam * (1 - lam) ≤ e6 * Λ)
    (hdense : 3 / 16 < e6 * Λ → |ζ| ≤ 1 / 10) : Regime lam ζ := by
  by_cases h : lam * (1 - lam) ≤ 3 / 16
  · by_cases h1 : lam ≤ 1 / 4
    · exact Or.inl h1
    · right; left
      by_contra h2
      push_neg at h1 h2
      nlinarith
  · exact Or.inr (Or.inr (hdense (by linarith)))

/-- `|(Tx)_j| ≤ Kr` for `|x_k| ≤ r`. -/
theorem mulVec_abs_le' {T : Matrix (Fin m) (Fin m) ℝ} {K r : ℝ} (hr : 0 ≤ r) (hrow : ∀ j, ∑ k, |T j k| ≤ K)
    {x : Fin m → ℝ} (hx : ∀ k, |x k| ≤ r) (j : Fin m) : |(T *ᵥ x) j| ≤ K * r := by
  rw [mulVec, dotProduct]
  calc |∑ k, T j k * x k| ≤ ∑ k, |T j k| * r :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hx k) (abs_nonneg _))
    _ = (∑ k, |T j k|) * r := by rw [sum_mul]
    _ ≤ K * r := mul_le_mul_of_nonneg_right (hrow j) hr

theorem extJ_abs_le (J : Finset (Fin m)) {lo hi : Fin m → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hbox : ∀ j, j ∉ J → -r ≤ lo j ∧ hi j ≤ r) {b : {j // j ∉ J} → ℝ} (hb : b ∈ cubJc J lo hi) (k : Fin m) :
    |extJ J b k| ≤ r := by
  unfold extJ
  split_ifs with hk
  · simpa using hr
  · have := hb ⟨k, hk⟩ (Set.mem_univ _)
    rw [abs_le]
    exact ⟨(hbox k hk).1.trans this.1, this.2.trans (hbox k hk).2⟩

/-- The difference of the cumulant sums. -/
theorem cumsum_diff_le (R : ℕ) (κ κ' : ℕ → ℂ) :
    ‖∑ r ∈ Icc 1 R, κ' r / r.factorial - ∑ r ∈ Icc 1 R, κ r / r.factorial‖ ≤ ∑ r ∈ Icc 1 R, ‖κ r - κ' r‖ := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
  rw [← sub_div, norm_div, Complex.norm_natCast, norm_sub_rev]
  exact div_le_self (norm_nonneg _) (by exact_mod_cast r.factorial_pos)

/-- The product bound in the final form `e^{−c₀|J|m^{2ε}}`. -/
theorem prod_exp_le {wlo Λ m n t ρ c₀ e : ℝ} (hΛ : 0 < Λ) (hwlo : wlo = e * Λ) (he : 0 ≤ e)
    (hn : n + 3 ≤ m / 2) (hn0 : 0 ≤ n) (ht : t = ρ / (18 * c₀)) (hc₀ : 0 < c₀) :
    Real.exp (-(wlo / (2 * Real.pi ^ 2) * (m - n - 3) * (n * t ^ 2))) ≤
      Real.exp (-(e / (1296 * Real.pi ^ 2 * c₀ ^ 2) * n * (Λ * m * ρ ^ 2))) := by
  rw [Real.exp_le_exp, neg_le_neg_iff, hwlo, ht]
  have hπ : 0 < Real.pi ^ 2 := by positivity
  have hm2 : m / 2 ≤ m - n - 3 := by linarith
  have e1 : e / (1296 * Real.pi ^ 2 * c₀ ^ 2) * n * (Λ * m * ρ ^ 2) =
      e * Λ / (2 * Real.pi ^ 2) * (m / 2) * (n * (ρ / (18 * c₀)) ^ 2) := by
    field_simp; ring
  rw [e1]
  have h0 : 0 ≤ e * Λ / (2 * Real.pi ^ 2) := by positivity
  have h1 : 0 ≤ n * (ρ / (18 * c₀)) ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm2 h0) h1

end IBoundAux

end RegularSampling.IM
