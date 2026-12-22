/-
  Size bounds for rational arithmetic. The height `|num q| + den q` is submultiplicative under `+`, `*` and `/`, so
  `ratLen q = log₂ (height q) + 1` is subadditive, and it is within a factor 2 of `bitSize q`.
-/
import RegularSampling.Prob.Basic

namespace RegularSampling

namespace Rand

/-- The height `|num q| + den q ≥ 1` of a rational. -/
def ratHeight (q : ℚ) : ℕ := q.num.natAbs + q.den

/-- `ℓ(q) = log₂ (height q) + 1`: subadditive under `+`, `*`, `/`, and comparable with `bitSize`. -/
def ratLen (q : ℚ) : ℕ := Nat.log2 (ratHeight q) + 1

theorem ratHeight_pos (q : ℚ) : 1 ≤ ratHeight q := by
  unfold ratHeight; have := q.den_pos; omega

theorem natAbs_num_eq (q : ℚ) : (q.num.natAbs : ℚ) = |q| * q.den := by
  have h : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
  rw [Nat.cast_natAbs, Int.cast_abs, h, abs_mul, Nat.abs_cast]

theorem ratHeight_mul (x y : ℚ) : ratHeight (x * y) ≤ ratHeight x * ratHeight y := by
  have hd : (x * y).den ≤ x.den * y.den := Nat.le_of_dvd (by positivity) (Rat.mul_den_dvd x y)
  have hn : (x * y).num.natAbs ≤ x.num.natAbs * y.num.natAbs := by
    have : ((x * y).num.natAbs : ℚ) ≤ ((x.num.natAbs * y.num.natAbs : ℕ) : ℚ) := by
      rw [natAbs_num_eq, Nat.cast_mul, natAbs_num_eq, natAbs_num_eq, abs_mul]
      calc |x| * |y| * ((x * y).den : ℚ) ≤ |x| * |y| * ((x.den * y.den : ℕ) : ℚ) := by
            gcongr
        _ = |x| * x.den * (|y| * y.den) := by push_cast; ring
    exact_mod_cast this
  unfold ratHeight
  have e : (x.num.natAbs + x.den) * (y.num.natAbs + y.den) =
      (x.num.natAbs * y.num.natAbs + x.den * y.den) + (x.num.natAbs * y.den + x.den * y.num.natAbs) := by ring
  rw [e]; exact (Nat.add_le_add hn hd).trans (Nat.le_add_right _ _)

theorem ratHeight_add (x y : ℚ) : ratHeight (x + y) ≤ ratHeight x * ratHeight y := by
  have hd : (x + y).den ≤ x.den * y.den := Nat.le_of_dvd (by positivity) (Rat.add_den_dvd x y)
  have hn : (x + y).num.natAbs ≤ x.num.natAbs * y.den + y.num.natAbs * x.den := by
    have : ((x + y).num.natAbs : ℚ) ≤ ((x.num.natAbs * y.den + y.num.natAbs * x.den : ℕ) : ℚ) := by
      rw [natAbs_num_eq]; push_cast; rw [natAbs_num_eq, natAbs_num_eq]
      calc |x + y| * ((x + y).den : ℚ) ≤ (|x| + |y|) * ((x.den * y.den : ℕ) : ℚ) := by
            gcongr
            exact abs_add_le x y
        _ = |x| * x.den * y.den + |y| * y.den * x.den := by push_cast; ring
    exact_mod_cast this
  unfold ratHeight
  have e : (x.num.natAbs + x.den) * (y.num.natAbs + y.den) =
      (x.num.natAbs * y.den + y.num.natAbs * x.den + x.den * y.den) + x.num.natAbs * y.num.natAbs := by ring
  rw [e]; exact (Nat.add_le_add hn hd).trans (Nat.le_add_right _ _)

theorem ratHeight_neg (x : ℚ) : ratHeight (-x) = ratHeight x := by simp [ratHeight]

theorem ratHeight_inv (x : ℚ) : ratHeight x⁻¹ = ratHeight x := by
  by_cases hx : x = 0
  · simp [hx]
  have hd : x⁻¹.den = x.num.natAbs := Rat.den_inv_of_ne_zero hx
  have hn : x⁻¹.num.natAbs = x.den := by
    have h1 : (x⁻¹.num.natAbs : ℚ) = |x⁻¹| * x⁻¹.den := natAbs_num_eq _
    have h2 : (x.num.natAbs : ℚ) = |x| * x.den := natAbs_num_eq _
    rw [hd, h2, abs_inv] at h1
    have hx' : |x| ≠ 0 := abs_ne_zero.2 hx
    have : ((x⁻¹.num.natAbs : ℕ) : ℚ) = (x.den : ℚ) := by rw [h1]; field_simp
    exact_mod_cast this
  unfold ratHeight; rw [hd, hn, add_comm]

theorem ratHeight_sub (x y : ℚ) : ratHeight (x - y) ≤ ratHeight x * ratHeight y := by
  rw [sub_eq_add_neg, ← ratHeight_neg y]; exact ratHeight_add x (-y)

theorem ratHeight_div (x y : ℚ) : ratHeight (x / y) ≤ ratHeight x * ratHeight y := by
  rw [div_eq_mul_inv, ← ratHeight_inv y]; exact ratHeight_mul x y⁻¹

theorem log2_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  have h1 : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
    calc a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) :=
          Nat.mul_lt_mul'' Nat.lt_log2_self Nat.lt_log2_self
      _ = 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by rw [← pow_add]; ring_nf
  have := (Nat.log2_lt (by positivity)).2 h1
  omega

theorem ratLen_le_of_height {x y z : ℚ} (h : ratHeight x ≤ ratHeight y * ratHeight z) :
    ratLen x ≤ ratLen y + ratLen z := by
  unfold ratLen
  have := (log2_mono h).trans (log2_mul_le (ratHeight_pos y) (ratHeight_pos z))
  omega

theorem ratLen_mul (x y : ℚ) : ratLen (x * y) ≤ ratLen x + ratLen y := ratLen_le_of_height (ratHeight_mul x y)
theorem ratLen_add (x y : ℚ) : ratLen (x + y) ≤ ratLen x + ratLen y := ratLen_le_of_height (ratHeight_add x y)
theorem ratLen_sub (x y : ℚ) : ratLen (x - y) ≤ ratLen x + ratLen y := ratLen_le_of_height (ratHeight_sub x y)
theorem ratLen_div (x y : ℚ) : ratLen (x / y) ≤ ratLen x + ratLen y := ratLen_le_of_height (ratHeight_div x y)

theorem bitSize_le_ratLen (q : ℚ) : bitSize q ≤ 2 * ratLen q := by
  unfold bitSize ratLen
  have h1 : Nat.log2 q.num.natAbs ≤ Nat.log2 (ratHeight q) := log2_mono (by unfold ratHeight; omega)
  have h2 : Nat.log2 q.den ≤ Nat.log2 (ratHeight q) := log2_mono (by unfold ratHeight; omega)
  omega

theorem ratLen_le_bitSize (q : ℚ) : ratLen q ≤ bitSize q := by
  unfold bitSize ratLen
  set a := Nat.log2 q.num.natAbs
  set b := Nat.log2 q.den
  have h1 : ratHeight q < 2 ^ (a + b + 2) := by
    have ha : q.num.natAbs < 2 ^ (a + 1) := Nat.lt_log2_self
    have hb : q.den < 2 ^ (b + 1) := Nat.lt_log2_self
    have ha' : 2 ^ (a + 1) ≤ 2 ^ (a + b + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hb' : 2 ^ (b + 1) ≤ 2 ^ (a + b + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ (a + b + 2) = 2 * 2 ^ (a + b + 1) := by rw [pow_succ]; ring
    unfold ratHeight; omega
  have := (Nat.log2_lt (by have := ratHeight_pos q; omega)).2 h1
  omega

theorem ratLen_natCast (n : ℕ) : ratLen (n : ℚ) = Nat.log2 (n + 1) + 1 := by
  simp [ratLen, ratHeight]

theorem ratLen_natCast_le (n : ℕ) : ratLen (n : ℚ) ≤ n + 1 := by
  rw [ratLen_natCast]
  have : Nat.log2 (n + 1) < n + 1 := (Nat.log2_lt (by omega)).2 Nat.lt_two_pow_self
  omega

theorem ratLen_two_pow (n : ℕ) : ratLen ((2 : ℚ) ^ n) ≤ n + 2 := by
  have h : ((2 : ℚ) ^ n) = ((2 ^ n : ℕ) : ℚ) := by push_cast; rfl
  rw [h, ratLen_natCast]
  have : Nat.log2 (2 ^ n + 1) < n + 2 := by
    refine (Nat.log2_lt (Nat.succ_ne_zero _)).2 ?_
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ, pow_succ]; omega
  omega

theorem ratLen_min_le (x y : ℚ) : ratLen (min x y) ≤ ratLen x + ratLen y := by
  rcases min_choice x y with h | h <;> rw [h]
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_left _ _

end Rand

end RegularSampling
