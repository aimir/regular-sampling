/-
  M5, formula nodes: the setup's tests as natural-number arithmetic.

  With `Q = n − 1`, `P = d (m − 1)`, `R̄ = (Q − d)(m − 1)` (all positive at formula nodes) and `y = y_j`:
  * `scN`: the score `max(ε/r, r/K, ε/r̄)` as a fraction of naturals (`score_eq`);
  * `nsN`: near-severe without division (`nearSevere_iff`);
  * `c1N`: the first clause of `mayFB` (`c1_iff`); the near-Z2 count through `devN` (`ClsMath`);
  * `ceilN`: `⌈C_env D⌉₊` (`ceil_eq`).
-/
import RegularSampling.Full.ClsMath
import RegularSampling.Full.BaseNode

namespace RegularSampling

namespace FullParams

open scoped ENNReal

/-! ### Fractions of naturals -/

/-- The value of a fraction. -/
def fv (a : ℕ × ℕ) : ℚ := (a.1 : ℚ) / (a.2 : ℚ)

/-- The larger of two fractions (the second on ties). -/
def fmax (a b : ℕ × ℕ) : ℕ × ℕ := if a.1 * b.2 ≤ b.1 * a.2 then b else a

theorem fv_le_iff {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) : fv a ≤ fv b ↔ a.1 * b.2 ≤ b.1 * a.2 :=
  frac_le_iff ha hb

theorem fv_lt_iff {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) : fv a < fv b ↔ a.1 * b.2 < b.1 * a.2 :=
  frac_lt_iff ha hb

theorem fmax_pos {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (fmax a b).2 := by
  unfold fmax; split_ifs <;> assumption

theorem fv_fmax {a b : ℕ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) : fv (fmax a b) = max (fv a) (fv b) := by
  unfold fmax
  split_ifs with h
  · rw [max_eq_right ((fv_le_iff ha hb).2 h)]
  · rw [max_eq_left ((fv_le_iff hb ha).2 (by push Not at h; omega))]

/-! ### The score -/

section Score

variable (Θ : FullParams) (n d m : ℕ)

/-- The score's three fractions and their maximum, for residual degree `y`. -/
def scN (y : ℕ) : ℕ × ℕ :=
  fmax (fmax (qn Θ.ε * (d * (m - 1)), qd Θ.ε * (y * (n - 1))) (y * (n - 1) * qd Θ.K, d * (m - 1) * qn Θ.K))
    (qn Θ.ε * Rb n d m, qd Θ.ε * ((m - 1 - y) * Sb n))

theorem scN_pos (hK : 0 < Θ.K) (hQ : 0 < n - 1) (hP : 0 < d * (m - 1)) {y : ℕ} (hy : 0 < y) (hy' : y < m - 1) :
    0 < (Θ.scN n d m y).2 := by
  have h1 := qd_pos Θ.ε
  have h2 := qn_pos Θ.K hK
  have h3 := Sb_pos n
  unfold scN
  refine fmax_pos (fmax_pos (by positivity) (by positivity)) (Nat.mul_pos h1 (Nat.mul_pos (by omega) h3))

variable {n d} (v : RegNode n) (j : Fin n)

/-- **The score as a fraction** (positive ratio and co-ratio). -/
theorem score_eq (hε : 0 < Θ.ε) (hK : 0 < Θ.K) (hd : d ≤ n - 1) (hQ : 0 < n - 1) (hP : 0 < d * (v.m - 1))
    (hR : 0 < Rb n d v.m) (hy : 0 < v.resDeg d j) (hy' : v.resDeg d j < v.m - 1) :
    Θ.score d v j = fv (Θ.scN n d v.m (v.resDeg d j)) := by
  have h1 := qd_pos Θ.ε
  have h2 := qn_pos Θ.K hK
  have h3 := Sb_pos n
  have h4 := qn_pos Θ.ε hε
  have e1 : Θ.ε / ratio d v j = fv (qn Θ.ε * (d * (v.m - 1)), qd Θ.ε * (v.resDeg d j * (n - 1))) := by
    rw [ratio_eq, if_neg (by omega)]
    conv_lhs => rw [q_eq Θ.ε hε.le]
    unfold fv; push_cast
    field_simp
  have e2 : ratio d v j / Θ.K = fv (v.resDeg d j * (n - 1) * qd Θ.K, d * (v.m - 1) * qn Θ.K) := by
    rw [ratio_eq, if_neg (by omega)]
    conv_lhs => rw [q_eq Θ.K hK.le]
    unfold fv; push_cast
    field_simp
  have e3 : Θ.ε / coratio d v j = fv (qn Θ.ε * Rb n d v.m, qd Θ.ε * ((v.m - 1 - v.resDeg d j) * Sb n)) := by
    rw [coratio_eq d v j hd hy'.le, if_neg (by omega)]
    conv_lhs => rw [q_eq Θ.ε hε.le]
    have : (0 : ℚ) < ((v.m - 1 - v.resDeg d j) * Sb n : ℕ) := by exact_mod_cast Nat.mul_pos (by omega) h3
    unfold fv; push_cast at this ⊢
    field_simp
  unfold score scN
  rw [e1, e2, e3, fv_fmax (fmax_pos (by positivity) (by positivity)) (Nat.mul_pos h1 (Nat.mul_pos (by omega) h3)),
    fv_fmax (by positivity) (by positivity)]

end Score

/-! ### Near-severe, the first clause of `mayFB`, the ceiling -/

section Env

variable (Θ : FullParams) {n d : ℕ} (v : RegNode n) (j : Fin n)

/-- `c_K` as a fraction over `K`'s denominator. -/
def cKN : ℕ := 2 * qd Θ.K + 4 * qn Θ.K

/-- Near-severe without division (for `0 < Q, 0 < P, 0 < R̄`, `y ≤ m − 1`). -/
def nsN (n d m y : ℕ) : Prop :=
  y * (n - 1) * (2 * qd Θ.ε * qd Θ.K * (d * (m - 1))) <
      (qn Θ.ε * qd Θ.K * (d * (m - 1)) + 2 * qd Θ.ε * Θ.cKN * (n - 1)) * (d * (m - 1)) ∨
    2 * qn Θ.K * (qd Θ.K * (d * (m - 1))) < (qd Θ.K * (y * (n - 1)) + Θ.cKN * (n - 1)) * qd Θ.K ∨
    (m - 1 - y) * Sb n * (2 * qd Θ.ε * qd Θ.K * (d * (m - 1))) <
      (qn Θ.ε * qd Θ.K * (d * (m - 1)) + 2 * qd Θ.ε * Θ.cKN * (n - 1)) * Rb n d m

instance (n d m y : ℕ) : Decidable (Θ.nsN n d m y) := by unfold nsN; infer_instance

theorem cK_div (hK : 0 < Θ.K) (hQ : 0 < n - 1) (hP : 0 < d * (v.m - 1)) :
    (2 + 4 * Θ.K) / Dm d v = ((Θ.cKN * (n - 1) : ℕ) : ℚ) / ((qd Θ.K * (d * (v.m - 1)) : ℕ) : ℚ) := by
  rw [Dm_eq, if_neg (by omega)]
  conv_lhs => rw [q_eq Θ.K hK.le]
  have h1 := qd_pos Θ.K
  unfold cKN
  have : (0 : ℚ) < ((d * (v.m - 1) : ℕ) : ℚ) := by exact_mod_cast hP
  have : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by exact_mod_cast hQ
  push_cast at *
  field_simp

/-- **Near-severe as a natural-number test.** -/
theorem nearSevere_iff (hε : 0 < Θ.ε) (hK : 0 < Θ.K) (hd : d ≤ n - 1) (hQ : 0 < n - 1) (hP : 0 < d * (v.m - 1))
    (hR : 0 < Rb n d v.m) (hy' : v.resDeg d j ≤ v.m - 1) :
    Θ.nearSevere d v j = true ↔ Θ.nsN n d v.m (v.resDeg d j) := by
  have h1 := qd_pos Θ.ε
  have h2 := qd_pos Θ.K
  have h3 := Sb_pos n
  have hc := cK_div Θ v hK hQ hP
  have eh : Θ.ε / 2 + ((Θ.cKN * (n - 1) : ℕ) : ℚ) / ((qd Θ.K * (d * (v.m - 1)) : ℕ) : ℚ) =
      ((qn Θ.ε * qd Θ.K * (d * (v.m - 1)) + 2 * qd Θ.ε * Θ.cKN * (n - 1) : ℕ) : ℚ) /
        ((2 * qd Θ.ε * qd Θ.K * (d * (v.m - 1)) : ℕ) : ℚ) := by
    conv_lhs => rw [q_eq Θ.ε hε.le]
    have hd0 : (d : ℚ) ≠ 0 := by have : 0 < d := Nat.pos_of_mul_pos_right hP; exact_mod_cast this.ne'
    have hm0 : ((v.m - 1 : ℕ) : ℚ) ≠ 0 := by
      have : 0 < v.m - 1 := Nat.pos_of_mul_pos_left hP; exact_mod_cast this.ne'
    have h1' : (qd Θ.ε : ℚ) ≠ 0 := by exact_mod_cast h1.ne'
    have h2' : (qd Θ.K : ℚ) ≠ 0 := by exact_mod_cast h2.ne'
    push_cast
    field_simp
  have e2 : 2 * Θ.K - ((Θ.cKN * (n - 1) : ℕ) : ℚ) / ((qd Θ.K * (d * (v.m - 1)) : ℕ) : ℚ) < ratio d v j ↔
      2 * qn Θ.K * (qd Θ.K * (d * (v.m - 1))) < (qd Θ.K * (v.resDeg d j * (n - 1)) + Θ.cKN * (n - 1)) * qd Θ.K := by
    rw [sub_lt_iff_lt_add, ratio_eq, if_neg (by omega)]
    conv_lhs => rw [two_mul_q _ hK.le]
    have : ((v.resDeg d j * (n - 1) : ℕ) : ℚ) / ((d * (v.m - 1) : ℕ) : ℚ) +
        ((Θ.cKN * (n - 1) : ℕ) : ℚ) / ((qd Θ.K * (d * (v.m - 1)) : ℕ) : ℚ) =
        ((qd Θ.K * (v.resDeg d j * (n - 1)) + Θ.cKN * (n - 1) : ℕ) : ℚ) / ((qd Θ.K * (d * (v.m - 1)) : ℕ) : ℚ) := by
      have : (0 : ℚ) < ((d * (v.m - 1) : ℕ) : ℚ) := by exact_mod_cast hP
      push_cast at *
      field_simp
    rw [this, frac_lt_iff h2 (by positivity)]
  unfold nearSevere nsN
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rw [hc, eh, e2, ratio_eq, if_neg (by omega), coratio_eq d v j hd hy', if_neg (by omega),
    frac_lt_iff hP (by positivity), frac_lt_iff hR (by positivity), or_assoc]

/-- The first clause of `mayFB` without division. -/
def c1N (n d m : ℕ) : Prop :=
  (d * (m - 2)) ^ 2 * qd Θ.Cstar ^ 2 < qn Θ.Cstar ^ 2 * (m - 1) * (n - 1) ^ 2

instance (n d m : ℕ) : Decidable (Θ.c1N n d m) := by unfold c1N; infer_instance

theorem c1_iff (hC : 0 < Θ.Cstar) (hQ : 0 < n - 1) :
    (lam n d * ((v.m - 2 : ℕ) : ℚ)) ^ 2 < Θ.Cstar ^ 2 * ((v.m - 1 : ℕ) : ℚ) ↔ Θ.c1N n d v.m := by
  have h1 := qd_pos Θ.Cstar
  have e1 : (lam n d * ((v.m - 2 : ℕ) : ℚ)) ^ 2 = (((d * (v.m - 2)) ^ 2 : ℕ) : ℚ) / (((n - 1) ^ 2 : ℕ) : ℚ) := by
    unfold lam; push_cast; ring
  have e2 : Θ.Cstar ^ 2 * ((v.m - 1 : ℕ) : ℚ) =
      ((qn Θ.Cstar ^ 2 * (v.m - 1) : ℕ) : ℚ) / ((qd Θ.Cstar ^ 2 : ℕ) : ℚ) := by
    conv_lhs => rw [q_eq Θ.Cstar hC.le]
    push_cast; ring
  rw [e1, e2, frac_lt_iff (by positivity) (by positivity)]
  unfold c1N
  constructor <;> intro h <;> nlinarith [h]

/-- The near-Z2 test without division. -/
theorem nearZ2_iff (hδ : 0 ≤ Θ.δZ) (c : ℕ) :
    Θ.δZ * ((v.m - 1 : ℕ) : ℚ) ≤ (c : ℚ) ↔ qn Θ.δZ * (v.m - 1) ≤ qd Θ.δZ * c := by
  have h1 := qd_pos Θ.δZ
  conv_lhs => rw [q_eq Θ.δZ hδ]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast h1)]
  norm_cast
  rw [mul_comm c]

/-- `⌈a / b⌉₊` for naturals. -/
theorem ceil_frac (a b : ℕ) (hb : 0 < b) : ⌈(a : ℚ) / b⌉₊ = (a + b - 1) / b := by
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h; simp [Nat.div_eq_of_lt (show b - 1 < b by omega)]
  set k := (a + b - 1) / b with hkdef
  have hdm := Nat.div_add_mod (a + b - 1) b
  have hr := Nat.mod_lt (a + b - 1) hb
  rw [← hkdef] at hdm
  have hk : k ≠ 0 := by intro hk; rw [hk] at hdm; omega
  rw [Nat.ceil_eq_iff hk]
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have e1 : (k - 1) * b = b * k - b := by rw [Nat.sub_mul, one_mul, mul_comm]
  have e2 : b ≤ b * k := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hk)
  constructor
  · rw [lt_div_iff₀ hbq]
    have : (k - 1) * b < a := by omega
    exact_mod_cast this
  · rw [div_le_iff₀ hbq]
    have : a ≤ k * b := by rw [mul_comm]; omega
    exact_mod_cast this

end Env

/-! ### `B̃` and the slack as reduced fractions -/

/-- A positive rational times a positive natural, reduced. -/
theorem mul_nat_num_den (q : ℚ) (hq : 0 < q) (T : ℕ) (hT : 0 < T) :
    (q * T).num.toNat = qn q * T / Nat.gcd (qn q * T) (qd q) ∧ (q * T).den = qd q / Nat.gcd (qn q * T) (qd q) := by
  have hn : 0 ≤ q.num := (Rat.num_pos.2 hq).le
  have e1 : q.num = (qn q : ℤ) := by unfold qn; omega
  have hTn : ((T : ℚ)).num = (T : ℤ) := Rat.num_natCast T
  have hTd : ((T : ℚ)).den = 1 := Rat.den_natCast T
  have g : (q.num * (T : ℚ).num).natAbs = qn q * T := by rw [hTn, e1]; norm_cast
  refine ⟨?_, ?_⟩
  · rw [Rat.mul_num, g, hTn, hTd, mul_one, e1]
    norm_cast
  · rw [Rat.mul_den, g, hTd, mul_one]
    rfl

/-- The slack's numerator and denominator. -/
theorem slack_num_den {n : ℕ} (v : RegNode n) (hm : 0 < v.m) :
    (slack v).num.toNat = 1 ∧ (slack v).den = 2 * v.m * v.m := by
  have e : slack v = ((2 * v.m * v.m : ℕ) : ℚ)⁻¹ := by unfold slack; push_cast; ring
  have hp : 0 < 2 * v.m * v.m := by positivity
  rw [e, Rat.inv_natCast_num_of_pos hp, Rat.inv_natCast_den_of_pos hp]
  exact ⟨rfl, rfl⟩

/-- `⌈C_env D⌉₊` without division. -/
theorem ceil_env (Θ : FullParams) {n d : ℕ} (v : RegNode n) (hC : 0 ≤ Θ.Cenv) (hQ : 0 < n - 1) :
    ⌈Θ.Cenv * Dm d v⌉₊ = (qn Θ.Cenv * (d * (v.m - 1)) + qd Θ.Cenv * (n - 1) - 1) / (qd Θ.Cenv * (n - 1)) := by
  have h1 := qd_pos Θ.Cenv
  have e : Θ.Cenv * Dm d v = ((qn Θ.Cenv * (d * (v.m - 1)) : ℕ) : ℚ) / ((qd Θ.Cenv * (n - 1) : ℕ) : ℚ) := by
    rw [Dm_eq, if_neg (by omega)]
    conv_lhs => rw [q_eq Θ.Cenv hC]
    have : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by exact_mod_cast hQ
    push_cast
    field_simp
  rw [e, ceil_frac _ _ (by positivity)]

/-! ### The first maximum of a scan -/

section Argmax

variable {α : Type} [LinearOrder α] (g : α → ℚ)

/-- One step of the scan: move to `x` on a strict improvement. -/
def amStep (u x : α) : α := if g u < g x then x else u

theorem foldl_argmax : ∀ (L : List α) (u : α), (∀ x ∈ L, u < x) → L.Pairwise (· < ·) →
    ((L.foldl (amStep g) u = u ∨ L.foldl (amStep g) u ∈ L) ∧ g u ≤ g (L.foldl (amStep g) u) ∧
      (∀ x ∈ L, g x ≤ g (L.foldl (amStep g) u)) ∧ (g u = g (L.foldl (amStep g) u) → L.foldl (amStep g) u = u) ∧
      ∀ x ∈ L, g x = g (L.foldl (amStep g) u) → L.foldl (amStep g) u ≤ x)
  | [], u, _, _ => by simp
  | x :: L, u, hu, hp => by
    rw [List.pairwise_cons] at hp
    have hux : u < x := hu x (List.mem_cons_self ..)
    set u' := amStep g u x with hu'
    have h' : ∀ y ∈ L, u' < y := fun y hy => by
      rw [hu']; unfold amStep; split_ifs
      · exact hp.1 y hy
      · exact hu y (List.mem_cons_of_mem _ hy)
    obtain ⟨m1, m2, m3, m4, m5⟩ := foldl_argmax L u' h' hp.2
    simp only [List.foldl_cons]
    set r := L.foldl (amStep g) u' with hr
    have gu : g u ≤ g u' := by rw [hu']; unfold amStep; split_ifs with h <;> [exact h.le; exact le_rfl]
    have gx : g x ≤ g u' := by rw [hu']; unfold amStep; split_ifs with h <;> [exact le_rfl; exact not_lt.1 h]
    refine ⟨?_, gu.trans m2, ?_, ?_, ?_⟩
    · rcases m1 with e | e
      · rw [e, hu']; unfold amStep; split_ifs
        · right; exact List.mem_cons_self ..
        · left; rfl
      · right; exact List.mem_cons_of_mem _ e
    · intro y hy
      rcases List.mem_cons.1 hy with e | e
      · rw [e]; exact gx.trans m2
      · exact m3 y e
    · intro e
      have e' : g u' = g r := le_antisymm m2 (e ▸ gu)
      rw [m4 e', hu']; unfold amStep
      rw [if_neg]; rw [← e, ← e'] at *; exact fun h => absurd (gx.trans_lt h) (lt_irrefl _)
    · intro y hy ey
      rcases List.mem_cons.1 hy with e | e
      · rw [e] at ey ⊢
        by_cases h : g u < g x
        · have hux' : u' = x := by rw [hu']; unfold amStep; rw [if_pos h]
          rw [m4 (by rw [hux']; exact ey), hux']
        · have hux' : u' = u := by rw [hu']; unfold amStep; rw [if_neg h]
          have : g u = g r := le_antisymm (gu.trans m2) (ey ▸ not_lt.1 h)
          rw [m4 (by rw [hux']; exact this), hux']; exact hux.le
      · exact m5 y e ey

end Argmax

/-! ### The exposed vertex as a scan -/

section Exposed

variable (Θ : FullParams) {n : ℕ} (d : ℕ) (v : RegNode n)

theorem posL_pw : (BaseNode.posL v).Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _

theorem mem_posL_iff {j : Fin n} : j ∈ BaseNode.posL v ↔ j ∈ v.residual := by
  rw [BaseNode.mem_posL]; simp [RegNode.residual]

/-- **The exposed vertex** is the first residual vertex of largest score at OUT-OF-BAND nodes, and the least
residual vertex otherwise; `u₀` is the least residual vertex. -/
theorem exposed_scan (h : v.residual.Nonempty) {u₀ : Fin n} {L : List (Fin n)} (hL : BaseNode.posL v = u₀ :: L) :
    RegNode.exposed (Θ.rule d) v h =
      if Θ.nodeType d v = .outOfBand then (u₀ :: L).foldl (amStep (Θ.score d v)) u₀ else u₀ := by
  have hpw := posL_pw v
  rw [hL, List.pairwise_cons] at hpw
  have hmin : u₀ = v.residual.min' h := by
    refine le_antisymm ?_ (Finset.min'_le _ _ ((mem_posL_iff v).1 (by rw [hL]; exact List.mem_cons_self ..)))
    have hm := (mem_posL_iff v).2 (Finset.min'_mem _ h)
    rw [hL] at hm
    rcases List.mem_cons.1 hm with e | e
    · exact e ▸ le_rfl
    · exact (hpw.1 _ e).le
  unfold RegNode.exposed rule
  split_ifs with hob
  · -- OUT-OF-BAND
    obtain ⟨m1, m2, m3, m4, m5⟩ := foldl_argmax (Θ.score d v) L u₀ hpw.1 hpw.2
    set r := L.foldl (amStep (Θ.score d v)) u₀ with hr
    have hfold : (u₀ :: L).foldl (amStep (Θ.score d v)) u₀ = r := by
      rw [List.foldl_cons, show amStep (Θ.score d v) u₀ u₀ = u₀ by unfold amStep; rw [if_neg (lt_irrefl _)]]
    rw [hfold]
    have hrL : r ∈ v.residual := (mem_posL_iff v).1 (by
      rw [hL]; rcases m1 with e | e
      · rw [e]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ e)
    have hmax : ∀ k ∈ v.residual, Θ.score d v k ≤ Θ.score d v r := fun k hk => by
      have := (mem_posL_iff v).2 hk
      rw [hL] at this
      rcases List.mem_cons.1 this with e | e
      · rw [e]; exact m2
      · exact m3 k e
    have hbest : (v.residual.filter fun j => ∀ k ∈ v.residual, Θ.score d v k ≤ Θ.score d v j).Nonempty :=
      ⟨r, Finset.mem_filter.2 ⟨hrL, hmax⟩⟩
    rw [dif_pos hbest]
    simp only
    set b := (v.residual.filter fun j => ∀ k ∈ v.residual, Θ.score d v k ≤ Θ.score d v j).min' hbest with hb
    have hbm := Finset.min'_mem _ hbest
    rw [← hb, Finset.mem_filter] at hbm
    rw [if_pos hbm.1]
    refine le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hrL, hmax⟩)) ?_
    have heq : Θ.score d v b = Θ.score d v r := le_antisymm (hmax b hbm.1) (hbm.2 r hrL)
    have := (mem_posL_iff v).2 hbm.1
    rw [hL] at this
    rcases List.mem_cons.1 this with e | e
    · rw [e] at heq ⊢; rw [m4 heq]
    · exact m5 b e heq
  · rw [hmin]

end Exposed

end FullParams

end RegularSampling
