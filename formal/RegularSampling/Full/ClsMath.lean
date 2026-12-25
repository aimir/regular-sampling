/-
  M5, classification: the node-type tests of V.2 as natural-number inequalities.

  With `Q = n − 1`, `M₁ = m − 1`, `P = d M₁` and `y = y_j`, the density is `D = P / Q` (`0` when `Q = 0`), and each
  rational test of `nodeType` becomes an inequality between natural numbers after clearing the (positive)
  denominators of `D` and of the parameters (`sevN`, `inBandN`, `devN`, `bfbN`, `hoN`). Lean's `x / 0 = 0` is kept
  exactly: a test against `D = 0` or `D̄ = 0` takes the value it has with the quotient replaced by `0`.
-/
import RegularSampling.Full.Leaves

namespace RegularSampling

namespace FullParams

open scoped ENNReal

/-- The node type as a number. -/
def tyCode : NodeType → ℕ
  | .base => 0
  | .baseFallback => 1
  | .fbFallback => 2
  | .handoff => 3
  | .outOfBand => 4
  | .tame => 5

/-- Numerator and denominator of a nonnegative rational, as naturals. -/
def qn (q : ℚ) : ℕ := q.num.toNat
def qd (q : ℚ) : ℕ := q.den

theorem qd_pos (q : ℚ) : 0 < qd q := q.den_pos

theorem q_eq (q : ℚ) (hq : 0 ≤ q) : q = (qn q : ℚ) / (qd q : ℚ) := by
  unfold qn qd
  have h0 : 0 ≤ q.num := Rat.num_nonneg.2 hq
  rw [show ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) by exact_mod_cast Int.toNat_of_nonneg h0]
  exact (Rat.num_div_den q).symm

theorem qn_pos (q : ℚ) (hq : 0 < q) : 0 < qn q := by
  unfold qn
  have := Rat.num_pos.2 hq
  omega

variable {n : ℕ} (d : ℕ) (v : RegNode n)

/-- `D = P / Q`. -/
theorem Dm_eq : Dm d v = if n - 1 = 0 then 0 else ((d * (v.m - 1) : ℕ) : ℚ) / ((n - 1 : ℕ) : ℚ) := by
  unfold Dm lam
  split_ifs with h
  · rw [h]; simp
  · push_cast; ring

/-- `D̄ = R / S` with `R = (Q − d) M₁`, `S = Q` (or `R = M₁`, `S = 1` when `Q = 0`), for `d ≤ Q`. -/
def Rb (n d m : ℕ) : ℕ := if n - 1 = 0 then m - 1 else (n - 1 - d) * (m - 1)
def Sb (n : ℕ) : ℕ := if n - 1 = 0 then 1 else n - 1

theorem Sb_pos (n : ℕ) : 0 < Sb n := by unfold Sb; split_ifs <;> omega

theorem Dbar_eq (hd : d ≤ n - 1) : Dbar d v = (Rb n d v.m : ℚ) / (Sb n : ℚ) := by
  unfold Dbar lam Rb Sb
  split_ifs with h
  · rw [h]; simp
  · have hQ : ((n - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_sub hd]
    field_simp

theorem frac_lt_iff {a b c e : ℕ} (hb : 0 < b) (he : 0 < e) : (a : ℚ) / b < (c : ℚ) / e ↔ a * e < c * b := by
  rw [div_lt_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast he)]; norm_cast

theorem frac_le_iff {a b c e : ℕ} (hb : 0 < b) (he : 0 < e) : (a : ℚ) / b ≤ (c : ℚ) / e ↔ a * e ≤ c * b := by
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast he)]; norm_cast

variable (j : Fin n)

/-- The ratio `y / D`. -/
theorem ratio_eq : ratio d v j = if n - 1 = 0 ∨ d * (v.m - 1) = 0 then 0
    else ((v.resDeg d j * (n - 1) : ℕ) : ℚ) / ((d * (v.m - 1) : ℕ) : ℚ) := by
  unfold ratio
  rw [Dm_eq]
  by_cases hQ : n - 1 = 0
  · simp [hQ]
  · by_cases hP : d * (v.m - 1) = 0
    · simp [hQ, hP]
    · rw [if_neg hQ, if_neg (by tauto)]
      have h1 : ((n - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hQ
      have h2 : ((d * (v.m - 1) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hP
      push_cast
      field_simp

/-- The co-ratio `(M₁ − y) / D̄`, for `y ≤ M₁`. -/
theorem coratio_eq (hd : d ≤ n - 1) (hy : v.resDeg d j ≤ v.m - 1) : coratio d v j =
    if Rb n d v.m = 0 then 0 else (((v.m - 1 - v.resDeg d j) * Sb n : ℕ) : ℚ) / (Rb n d v.m : ℚ) := by
  unfold coratio
  rw [Dbar_eq d v hd]
  split_ifs with hR
  · rw [hR]; simp
  · have h1 : (Rb n d v.m : ℚ) ≠ 0 := by exact_mod_cast hR
    have h2 : (Sb n : ℚ) ≠ 0 := by exact_mod_cast (Sb_pos n).ne'
    rw [Nat.cast_mul, Nat.cast_sub hy]
    field_simp

/-- The co-ratio is negative when `y > M₁`. -/
theorem coratio_neg (hd : d ≤ n - 1) (hy : v.m - 1 < v.resDeg d j) : coratio d v j ≤ 0 := by
  unfold coratio
  rw [Dbar_eq d v hd]
  have h1 : ((v.m - 1 : ℕ) : ℚ) - (v.resDeg d j : ℚ) < 0 := by
    have : ((v.m - 1 : ℕ) : ℚ) < (v.resDeg d j : ℚ) := by exact_mod_cast hy
    linarith
  exact div_nonpos_of_nonpos_of_nonneg h1.le (by positivity)

/-! ### The tests as natural-number inequalities -/

section Tests
variable (Θ : FullParams)

theorem eps_half (q : ℚ) (hq : 0 ≤ q) : q / 2 = (qn q : ℚ) / ((2 * qd q : ℕ) : ℚ) := by
  conv_lhs => rw [q_eq q hq]
  push_cast; ring

theorem two_mul_q (q : ℚ) (hq : 0 ≤ q) : 2 * q = ((2 * qn q : ℕ) : ℚ) / (qd q : ℚ) := by
  conv_lhs => rw [q_eq q hq]
  push_cast; ring

/-- `severe` without division. -/
def sevN (n d m y : ℕ) : Prop :=
  (n - 1 = 0 ∨ d * (m - 1) = 0 ∨ y * (n - 1) * (2 * qd Θ.ε) < qn Θ.ε * (d * (m - 1))) ∨
  (n - 1 ≠ 0 ∧ d * (m - 1) ≠ 0 ∧ 2 * qn Θ.K * (d * (m - 1)) < y * (n - 1) * qd Θ.K) ∨
  (Rb n d m = 0 ∨ m - 1 < y ∨ (m - 1 - y) * Sb n * (2 * qd Θ.ε) < qn Θ.ε * Rb n d m)

/-- `inBand` without division. -/
def inBandN (n d m y : ℕ) : Prop :=
  (n - 1 ≠ 0 ∧ d * (m - 1) ≠ 0 ∧ qn Θ.ε * (d * (m - 1)) ≤ y * (n - 1) * qd Θ.ε) ∧
  (n - 1 = 0 ∨ d * (m - 1) = 0 ∨ y * (n - 1) * qd Θ.K ≤ qn Θ.K * (d * (m - 1))) ∧
  (Rb n d m ≠ 0 ∧ y ≤ m - 1 ∧ qn Θ.ε * Rb n d m ≤ (m - 1 - y) * Sb n * qd Θ.ε)

theorem ratio_lt_half_iff (hε : 0 < Θ.ε) : ratio d v j < Θ.ε / 2 ↔
    (n - 1 = 0 ∨ d * (v.m - 1) = 0 ∨ v.resDeg d j * (n - 1) * (2 * qd Θ.ε) < qn Θ.ε * (d * (v.m - 1))) := by
  rw [ratio_eq]
  split_ifs with h
  · exact iff_of_true (by positivity) (by tauto)
  · push_neg at h
    rw [eps_half _ hε.le, frac_lt_iff (Nat.pos_of_ne_zero h.2) (by have := qd_pos Θ.ε; omega)]
    simp [h.1, h.2]

theorem two_K_lt_ratio_iff (hK : 0 < Θ.K) : 2 * Θ.K < ratio d v j ↔
    (n - 1 ≠ 0 ∧ d * (v.m - 1) ≠ 0 ∧ 2 * qn Θ.K * (d * (v.m - 1)) < v.resDeg d j * (n - 1) * qd Θ.K) := by
  rw [ratio_eq]
  split_ifs with h
  · constructor
    · intro h'; exfalso; linarith
    · rintro ⟨h1, h2, -⟩; tauto
  · push_neg at h
    rw [two_mul_q _ hK.le, frac_lt_iff (qd_pos _) (Nat.pos_of_ne_zero h.2)]
    exact ⟨fun hh => ⟨h.1, h.2, hh⟩, fun hh => hh.2.2⟩

theorem coratio_lt_half_iff (hε : 0 < Θ.ε) (hd : d ≤ n - 1) : coratio d v j < Θ.ε / 2 ↔
    (Rb n d v.m = 0 ∨ v.m - 1 < v.resDeg d j ∨
      (v.m - 1 - v.resDeg d j) * Sb n * (2 * qd Θ.ε) < qn Θ.ε * Rb n d v.m) := by
  by_cases hy : v.m - 1 < v.resDeg d j
  · simp only [hy, true_or, or_true, iff_true]
    exact lt_of_le_of_lt (coratio_neg d v j hd hy) (by positivity)
  · rw [coratio_eq d v j hd (by omega)]
    split_ifs with h
    · simp only [h, true_or, iff_true]; positivity
    · rw [eps_half _ hε.le, frac_lt_iff (Nat.pos_of_ne_zero h) (by have := qd_pos Θ.ε; omega)]
      simp [h, hy]

/-- **`severe` as a natural-number test.** -/
theorem severe_iff (hε : 0 < Θ.ε) (hK : 0 < Θ.K) (hd : d ≤ n - 1) :
    Θ.severe d v j = true ↔ Θ.sevN n d v.m (v.resDeg d j) := by
  unfold severe sevN
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rw [ratio_lt_half_iff d v j Θ hε, two_K_lt_ratio_iff d v j Θ hK, coratio_lt_half_iff d v j Θ hε hd, or_assoc]

theorem eps_le_ratio_iff (hε : 0 < Θ.ε) : Θ.ε ≤ ratio d v j ↔
    (n - 1 ≠ 0 ∧ d * (v.m - 1) ≠ 0 ∧ qn Θ.ε * (d * (v.m - 1)) ≤ v.resDeg d j * (n - 1) * qd Θ.ε) := by
  rw [ratio_eq]
  split_ifs with h
  · constructor
    · intro h'; exfalso; linarith
    · rintro ⟨h1, h2, -⟩; tauto
  · push_neg at h
    conv_lhs => rw [q_eq Θ.ε hε.le]
    rw [frac_le_iff (qd_pos _) (Nat.pos_of_ne_zero h.2)]
    exact ⟨fun hh => ⟨h.1, h.2, hh⟩, fun hh => hh.2.2⟩

theorem ratio_le_K_iff (hK : 0 < Θ.K) : ratio d v j ≤ Θ.K ↔
    (n - 1 = 0 ∨ d * (v.m - 1) = 0 ∨ v.resDeg d j * (n - 1) * qd Θ.K ≤ qn Θ.K * (d * (v.m - 1))) := by
  rw [ratio_eq]
  split_ifs with h
  · exact iff_of_true hK.le (by tauto)
  · push_neg at h
    conv_lhs => rw [q_eq Θ.K hK.le]
    rw [frac_le_iff (Nat.pos_of_ne_zero h.2) (qd_pos _)]
    simp [h.1, h.2]

theorem eps_le_coratio_iff (hε : 0 < Θ.ε) (hd : d ≤ n - 1) : Θ.ε ≤ coratio d v j ↔
    (Rb n d v.m ≠ 0 ∧ v.resDeg d j ≤ v.m - 1 ∧
      qn Θ.ε * Rb n d v.m ≤ (v.m - 1 - v.resDeg d j) * Sb n * qd Θ.ε) := by
  by_cases hy : v.m - 1 < v.resDeg d j
  · have := coratio_neg d v j hd hy
    constructor
    · intro h'; exfalso; linarith
    · rintro ⟨-, h2, -⟩; omega
  · rw [coratio_eq d v j hd (by omega)]
    split_ifs with h
    · constructor
      · intro h'; exfalso; linarith
      · rintro ⟨h1, -, -⟩; exact absurd h h1
    · conv_lhs => rw [q_eq Θ.ε hε.le]
      rw [frac_le_iff (qd_pos _) (Nat.pos_of_ne_zero h)]
      exact ⟨fun hh => ⟨h, by omega, hh⟩, fun hh => hh.2.2⟩

/-- **`inBand` as a natural-number test.** -/
theorem inBand_iff (hε : 0 < Θ.ε) (hK : 0 < Θ.K) (hd : d ≤ n - 1) :
    Θ.inBand d v j = true ↔ Θ.inBandN n d v.m (v.resDeg d j) := by
  unfold inBand inBandN
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [eps_le_ratio_iff d v j Θ hε, ratio_le_K_iff d v j Θ hK, eps_le_coratio_iff d v j Θ hε hd, and_assoc]

/-- `|x − z|` for naturals. -/
def absN (x z : ℕ) : ℕ := (x - z) + (z - x)

theorem abs_cast_sub (x z : ℕ) : |(x : ℚ) - z| = (absN x z : ℚ) := by
  unfold absN
  rcases le_total z x with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h)), Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
  · rw [abs_of_nonpos (sub_nonpos.2 (by exact_mod_cast h)), Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]; ring

/-- A deviation test `η D − a < |y − D|` without division. -/
def devN (η : ℚ) (a n d m y : ℕ) : Prop :=
  if n - 1 = 0 then 0 < y + a
  else qn η * (d * (m - 1)) < qd η * absN (y * (n - 1)) (d * (m - 1)) + a * (qd η * (n - 1))

instance (η : ℚ) (a n d m y : ℕ) : Decidable (devN η a n d m y) := by unfold devN; infer_instance

theorem dev_iff (η : ℚ) (hη : 0 ≤ η) (a y : ℕ) :
    η * Dm d v - a < |(y : ℚ) - Dm d v| ↔ devN η a n d v.m y := by
  rw [Dm_eq]
  unfold devN
  split_ifs with hQ
  · rw [mul_zero, zero_sub, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    constructor
    · intro h; have : (0 : ℚ) < (y + a : ℕ) := by push_cast; linarith
      exact_mod_cast this
    · intro h; have : (0 : ℚ) < (y + a : ℕ) := by exact_mod_cast h
      push_cast at this; linarith
  · have hQ' : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hQ
    have hd' : (0 : ℚ) < (qd η : ℚ) := by exact_mod_cast qd_pos η
    have e1 : (y : ℚ) - ((d * (v.m - 1) : ℕ) : ℚ) / ((n - 1 : ℕ) : ℚ) =
        (((y * (n - 1) : ℕ) : ℚ) - ((d * (v.m - 1) : ℕ) : ℚ)) / ((n - 1 : ℕ) : ℚ) := by
      push_cast; field_simp
    rw [e1, abs_div, abs_of_pos hQ', abs_cast_sub]
    conv_lhs => rw [q_eq η hη]
    set P : ℚ := ((d * (v.m - 1) : ℕ) : ℚ)
    set Q : ℚ := ((n - 1 : ℕ) : ℚ)
    set A : ℚ := (absN (y * (n - 1)) (d * (v.m - 1)) : ℚ)
    have e2 : (qn η : ℚ) / (qd η) * (P / Q) - a < A / Q ↔ (qn η : ℚ) * P < qd η * A + a * (qd η * Q) := by
      rw [show (qn η : ℚ) / (qd η) * (P / Q) = (qn η * P) / (qd η * Q) by field_simp,
        show A / Q = (qd η * A) / (qd η * Q) by field_simp, sub_lt_iff_lt_add,
        div_lt_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    rw [e2]
    simp only [P, Q, A]
    norm_cast

theorem card_deviants (η : ℚ) (hη : 0 ≤ η) (a : ℕ) :
    (deviants d v η a).card = (v.residual.filter fun j => devN η a n d v.m (v.resDeg d j)).card := by
  unfold deviants
  congr 1
  exact Finset.filter_congr fun j _ => by rw [← dev_iff d v η hη a (v.resDeg d j)]

theorem z2_iff (hδ : 0 < Θ.δZ) (hη : 0 < Θ.ηZ) : Θ.z2 d v = true ↔
    qn Θ.δZ * v.m ≤ (v.residual.filter fun j => devN Θ.ηZ 0 n d v.m (v.resDeg d j)).card * qd Θ.δZ := by
  unfold z2
  rw [decide_eq_true_iff, ← card_deviants d v Θ.ηZ hη.le 0]
  conv_lhs => rw [q_eq Θ.δZ hδ.le]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast qd_pos _)]
  norm_cast

theorem bfb_iff (hC : 0 < Θ.Cstar) : Θ.Cstar ^ 2 * v.m ≤ Dm d v ^ 2 ↔
    (if n - 1 = 0 then v.m = 0 else qn Θ.Cstar ^ 2 * v.m * (n - 1) ^ 2 ≤ (d * (v.m - 1)) ^ 2 * qd Θ.Cstar ^ 2) := by
  rw [Dm_eq]
  split_ifs with hQ
  · rw [zero_pow two_ne_zero]
    constructor
    · intro h
      have h1 : 0 < Θ.Cstar ^ 2 := by positivity
      have : (v.m : ℚ) ≤ 0 := by nlinarith
      exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le _)
    · intro h; rw [h]; simp
  · have hQ' : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hQ
    have hd' : (0 : ℚ) < (qd Θ.Cstar : ℚ) := by exact_mod_cast qd_pos _
    conv_lhs => rw [q_eq Θ.Cstar hC.le]
    rw [div_pow, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_cast

theorem ho_iff (hB : 0 < Θ.B) : Dm d v ^ 8 < (6 * Θ.B) ^ 8 * v.m ↔
    (if n - 1 = 0 then 0 < v.m else (d * (v.m - 1)) ^ 8 * qd Θ.B ^ 8 < (6 * qn Θ.B) ^ 8 * v.m * (n - 1) ^ 8) := by
  rw [Dm_eq]
  split_ifs with hQ
  · rw [zero_pow (by norm_num)]
    constructor
    · intro h
      by_contra h0
      have : v.m = 0 := by omega
      rw [this] at h; simp at h
    · intro h
      have : (0 : ℚ) < v.m := by exact_mod_cast h
      positivity
  · have hQ' : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hQ
    have hd' : (0 : ℚ) < (qd Θ.B : ℚ) := by exact_mod_cast qd_pos _
    conv_lhs => rw [q_eq Θ.B hB.le]
    rw [div_pow, show 6 * ((qn Θ.B : ℚ) / qd Θ.B) = (6 * qn Θ.B : ℚ) / qd Θ.B by ring, div_pow,
      div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    norm_cast

/-- The type code from the five tests. -/
def codeOf (isBase sevZ bfb ho oob : Prop) [Decidable isBase] [Decidable sevZ] [Decidable bfb] [Decidable ho]
    [Decidable oob] : ℕ :=
  if isBase then 0 else if sevZ then (if bfb then 1 else 2) else if ho then 3 else if oob then 4 else 5

instance (n d m y : ℕ) : Decidable (Θ.sevN n d m y) := by unfold sevN; infer_instance
instance (n d m y : ℕ) : Decidable (Θ.inBandN n d m y) := by unfold inBandN; infer_instance

/-- The fallback split without division. -/
def bfbN (n d m : ℕ) : Prop :=
  if n - 1 = 0 then m = 0 else qn Θ.Cstar ^ 2 * m * (n - 1) ^ 2 ≤ (d * (m - 1)) ^ 2 * qd Θ.Cstar ^ 2

/-- The hand-off test without division. -/
def hoN (n d m : ℕ) : Prop :=
  if n - 1 = 0 then 0 < m else (d * (m - 1)) ^ 8 * qd Θ.B ^ 8 < (6 * qn Θ.B) ^ 8 * m * (n - 1) ^ 8

instance (n d m : ℕ) : Decidable (Θ.bfbN n d m) := by unfold bfbN; infer_instance
instance (n d m : ℕ) : Decidable (Θ.hoN n d m) := by unfold hoN; infer_instance

/-- **The node type from natural-number tests.** -/
theorem tyCode_nodeType (hε : 0 < Θ.ε) (hK : 0 < Θ.K) (hδ : 0 < Θ.δZ) (hη : 0 < Θ.ηZ) (hC : 0 < Θ.Cstar)
    (hB : 0 < Θ.B) (hd : d ≤ n - 1) :
    tyCode (Θ.nodeType d v) = codeOf (v.m ≤ Θ.m0 n)
      ((∃ j ∈ v.residual, Θ.sevN n d v.m (v.resDeg d j)) ∨
        qn Θ.δZ * v.m ≤ (v.residual.filter fun j => devN Θ.ηZ 0 n d v.m (v.resDeg d j)).card * qd Θ.δZ)
      (Θ.bfbN n d v.m) (Θ.hoN n d v.m ∨ (v.E = ∅ ∧ d ^ 4 ≤ n))
      (∃ j ∈ v.residual, ¬ Θ.inBandN n d v.m (v.resDeg d j)) := by
  have hsev : ∀ j, Θ.severe d v j = true ↔ Θ.sevN n d v.m (v.resDeg d j) := fun j => Θ.severe_iff d v j hε hK hd
  have hib : ∀ j, Θ.inBand d v j = false ↔ ¬ Θ.inBandN n d v.m (v.resDeg d j) := fun j => by
    rw [← Θ.inBand_iff d v j hε hK hd]; simp
  have hz := Θ.z2_iff d v hδ hη
  have hb := Θ.bfb_iff d v hC
  have hh := Θ.ho_iff d v hB
  unfold nodeType codeOf
  have hb' : (Θ.Cstar ^ 2 * v.m ≤ Dm d v ^ 2) ↔ Θ.bfbN n d v.m := by rw [hb]; rfl
  have hh' : (Dm d v ^ 8 < (6 * Θ.B) ^ 8 * v.m) ↔ Θ.hoN n d v.m := by rw [hh]; rfl
  simp only [hsev, hib, hz, hb', hh']
  split_ifs <;> rfl

end Tests

end FullParams

end RegularSampling
