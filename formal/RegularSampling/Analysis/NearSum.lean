/-
  V.5: the near-event cost weights are summable against the rarity bound of `Rare.near_rare`. In the FB regime
  (`D ≤ C*√ℓ + 1`) the cost `e^{κD}` is beaten by `e^{−aℓ}`, `e^{−cD²}` and `e^{−cℓD}` up to constants; in the BASE
  regime (`C*²(ℓ − 1) ≤ D²`) the cost `8^{(e+1)ℓ}` is beaten once `a, cC* ≥ 3(e + 1)` and `C* ≥ 1`.
-/
import Mathlib

namespace RegularSampling
namespace PathSum

/-- The near-event cost weight at stage `ℓ`: `e^{κD}` in the FB regime `D ≤ C*√ℓ + 1`, and `8^{(e+1)ℓ}` in the
BASE regime `C*²(ℓ − 1) ≤ D²`. -/
noncomputable def E (κ Cs : ℝ) (e : ℕ) (D : ℝ) (ℓ : ℕ) : ℝ :=
  (if D ≤ Cs * Real.sqrt ℓ + 1 then Real.exp (κ * D) else 0) +
    (if Cs ^ 2 * ((ℓ - 1 : ℕ) : ℝ) ≤ D ^ 2 then (8 : ℝ) ^ ((e + 1) * ℓ) else 0)

theorem E_nonneg (κ Cs : ℝ) (e : ℕ) (D : ℝ) (ℓ : ℕ) : 0 ≤ E κ Cs e D ℓ := by
  unfold E; refine add_nonneg ?_ ?_ <;> split_ifs <;> positivity

theorem eight_pow_le (x : ℕ) : (8 : ℝ) ^ x ≤ Real.exp (3 * x) := by
  rw [show (3 : ℝ) * x = x * 3 by ring, Real.exp_natCast_mul]
  have : (8 : ℝ) ≤ Real.exp 3 := by
    have := Real.add_one_le_exp 3
    have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    have h3 := Real.exp_one_gt_d9
    have h4 : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ h3 (by norm_num) (by norm_num)
    rw [h2]; norm_num at h4; linarith
  exact pow_le_pow_left₀ (by norm_num) this x

/-- The constant of `near_term_le`. -/
noncomputable def Ccon (κ Cs a c : ℝ) (e : ℕ) : ℝ :=
  Real.exp (κ + (κ * Cs) ^ 2 / (4 * a)) + Real.exp (κ ^ 2 / (4 * c)) + Real.exp (κ ^ 2 / c) + 1 +
    2 * Real.exp (3 * (e + 1))

/-- **The near-event terms are summable** (V.5): in either regime, the cost weight times the rarity bound of
`near_rare` is `O(n)`, provided `a ≥ 3(e + 1)`, `c C* ≥ 3(e + 1)` and `C* ≥ 1`. -/
theorem near_term_le (κ Cs a c : ℝ) (e n ℓ : ℕ) (D : ℝ) (hκ : 0 ≤ κ) (hCs : 1 ≤ Cs) (ha : 3 * (e + 1) ≤ a)
    (hc : 0 < c) (hcC : 3 * (e + 1) ≤ c * Cs) (hD0 : 0 ≤ D) (hDl : D ≤ ℓ) :
    E κ Cs e D ℓ * (Real.exp (-(a * ℓ)) + n * Real.exp (-(c * D ^ 2)) + Real.exp (-(c * ℓ * D))) ≤
      Ccon κ Cs a c e * (n + 1) := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hX0 : 0 ≤ Real.exp (-(a * ℓ)) + n * Real.exp (-(c * D ^ 2)) + Real.exp (-(c * ℓ * D)) := by positivity
  -- FB regime
  have hFB : D ≤ Cs * Real.sqrt ℓ + 1 → Real.exp (κ * D) *
      (Real.exp (-(a * ℓ)) + n * Real.exp (-(c * D ^ 2)) + Real.exp (-(c * ℓ * D))) ≤
      Real.exp (κ + (κ * Cs) ^ 2 / (4 * a)) + n * Real.exp (κ ^ 2 / (4 * c)) + Real.exp (κ ^ 2 / c) := by
    intro hDs
    rw [mul_add, mul_add, ← Real.exp_add, mul_left_comm, ← Real.exp_add, ← Real.exp_add]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · apply Real.exp_le_exp.2
      have hs := Real.sq_sqrt hl
      have h1 : κ * D ≤ κ * (Cs * Real.sqrt ℓ + 1) := mul_le_mul_of_nonneg_left hDs hκ
      have h2 : κ * Cs * Real.sqrt ℓ ≤ (κ * Cs) ^ 2 / (4 * a) + a * ℓ := by
        have hal : a * (ℓ : ℝ) = a * Real.sqrt ℓ ^ 2 := by rw [hs]
        rw [hal]
        have := sq_nonneg (Real.sqrt ℓ - κ * Cs / (2 * a))
        have e1 : (κ * Cs) ^ 2 / (4 * a) + a * Real.sqrt ℓ ^ 2 - κ * Cs * Real.sqrt ℓ =
            a * (Real.sqrt ℓ - κ * Cs / (2 * a)) ^ 2 := by field_simp; ring
        nlinarith [mul_nonneg ha0.le this]
      nlinarith
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hn
      have := sq_nonneg (D - κ / (2 * c))
      have e1 : κ ^ 2 / (4 * c) - (κ * D + -(c * D ^ 2)) = c * (D - κ / (2 * c)) ^ 2 := by field_simp; ring
      nlinarith [mul_nonneg hc.le this]
    · apply Real.exp_le_exp.2
      by_cases hk : κ ≤ c * ℓ
      · have : κ * D + -(c * ℓ * D) = D * (κ - c * ℓ) := by ring
        rw [this]
        have : D * (κ - c * ℓ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD0 (by linarith)
        have : 0 ≤ κ ^ 2 / c := by positivity
        linarith
      · push Not at hk
        have h1 : D < κ / c := lt_of_le_of_lt hDl (by rw [lt_div_iff₀ hc]; linarith)
        have h2 : κ * D ≤ κ * (κ / c) := mul_le_mul_of_nonneg_left h1.le hκ
        have h3 : κ * (κ / c) = κ ^ 2 / c := by ring
        have : 0 ≤ c * ℓ * D := by positivity
        linarith
  -- BASE regime
  have hBA : Cs ^ 2 * ((ℓ - 1 : ℕ) : ℝ) ≤ D ^ 2 → (8 : ℝ) ^ ((e + 1) * ℓ) *
      (Real.exp (-(a * ℓ)) + n * Real.exp (-(c * D ^ 2)) + Real.exp (-(c * ℓ * D))) ≤
      1 + n * Real.exp (3 * (e + 1)) + Real.exp (3 * (e + 1)) := by
    intro hD2
    have h8 := eight_pow_le ((e + 1) * ℓ)
    have h8' : (8 : ℝ) ^ ((e + 1) * ℓ) * (Real.exp (-(a * ℓ)) + n * Real.exp (-(c * D ^ 2)) + Real.exp (-(c * ℓ * D))) ≤
        Real.exp (3 * ((e + 1) * ℓ : ℕ)) * (Real.exp (-(a * ℓ)) + n * Real.exp (-(c * D ^ 2)) + Real.exp (-(c * ℓ * D))) :=
      mul_le_mul_of_nonneg_right h8 hX0
    refine h8'.trans ?_
    have hsplit : ∀ X : ℝ, Real.exp X * (Real.exp (-(a * ℓ)) + n * Real.exp (-(c * D ^ 2)) +
        Real.exp (-(c * ℓ * D))) = Real.exp (X + -(a * ℓ)) + n * Real.exp (X + -(c * D ^ 2)) +
          Real.exp (X + -(c * ℓ * D)) := fun X => by simp only [Real.exp_add]; ring
    rw [hsplit]
    push_cast
    have hl1 : (ℓ : ℝ) - 1 ≤ ((ℓ - 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos ℓ with h | h
      · subst h; simp
      · rw [Nat.cast_sub h]; simp
    have hl1' : (0 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hCs2 : c * Cs ≤ c * Cs ^ 2 := by
      have : Cs ≤ Cs ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this hc.le
    refine add_le_add (add_le_add ?_ ?_) ?_
    · rw [Real.exp_le_one_iff]
      have : 3 * ((e : ℝ) + 1) * ℓ ≤ a * ℓ := mul_le_mul_of_nonneg_right ha hl
      linarith
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hn
      have h1 : c * (Cs ^ 2 * ((ℓ - 1 : ℕ) : ℝ)) ≤ c * D ^ 2 := mul_le_mul_of_nonneg_left hD2 hc.le
      have h2 : 3 * ((e : ℝ) + 1) * ((ℓ - 1 : ℕ) : ℝ) ≤ c * Cs ^ 2 * ((ℓ - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (hcC.trans hCs2) hl1'
      have h3 : 3 * ((e : ℝ) + 1) * ℓ ≤ 3 * ((e : ℝ) + 1) * ((ℓ - 1 : ℕ) : ℝ) + 3 * (e + 1) := by
        have : (0 : ℝ) ≤ 3 * ((e : ℝ) + 1) := by positivity
        nlinarith
      nlinarith
    · apply Real.exp_le_exp.2
      by_cases hl2 : 2 ≤ ℓ
      · have hl1r : (1 : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ - 1)
        have hDC : Cs ≤ D := by
          have : Cs ^ 2 ≤ D ^ 2 := by nlinarith
          nlinarith
        have h1 : c * Cs * ℓ ≤ c * ℓ * D := by
          have := mul_le_mul_of_nonneg_left hDC (show 0 ≤ c * ℓ by positivity)
          linarith
        have h2 : 3 * ((e : ℝ) + 1) * ℓ ≤ c * Cs * ℓ := mul_le_mul_of_nonneg_right hcC hl
        have : (0 : ℝ) ≤ 3 * (e + 1) := by positivity
        linarith
      · have hl' : (ℓ : ℝ) ≤ 1 := by exact_mod_cast (by omega : ℓ ≤ 1)
        have : 3 * ((e : ℝ) + 1) * ℓ ≤ 3 * ((e : ℝ) + 1) := by
          have : (0 : ℝ) ≤ 3 * (e + 1) := by positivity
          nlinarith
        have : 0 ≤ c * ℓ * D := by positivity
        linarith
  unfold E Ccon
  rw [add_mul]
  have hA : (if D ≤ Cs * Real.sqrt ℓ + 1 then Real.exp (κ * D) else 0) *
      (Real.exp (-(a * ℓ)) + n * Real.exp (-(c * D ^ 2)) + Real.exp (-(c * ℓ * D))) ≤
      Real.exp (κ + (κ * Cs) ^ 2 / (4 * a)) + n * Real.exp (κ ^ 2 / (4 * c)) + Real.exp (κ ^ 2 / c) := by
    split_ifs with h
    · exact hFB h
    · rw [zero_mul]; positivity
  have hB : (if Cs ^ 2 * ((ℓ - 1 : ℕ) : ℝ) ≤ D ^ 2 then (8 : ℝ) ^ ((e + 1) * ℓ) else 0) *
      (Real.exp (-(a * ℓ)) + n * Real.exp (-(c * D ^ 2)) + Real.exp (-(c * ℓ * D))) ≤
      1 + n * Real.exp (3 * (e + 1)) + Real.exp (3 * (e + 1)) := by
    split_ifs with h
    · exact hBA h
    · rw [zero_mul]; positivity
  have p1 := Real.exp_pos (κ + (κ * Cs) ^ 2 / (4 * a))
  have p2 := Real.exp_pos (κ ^ 2 / (4 * c))
  have p3 := Real.exp_pos (κ ^ 2 / c)
  have p4 := Real.exp_pos (3 * ((e : ℝ) + 1))
  nlinarith [mul_nonneg hn p1.le, mul_nonneg hn p3.le, mul_nonneg hn p4.le]

end PathSum
end RegularSampling
