/-
  Certified numerics on the machine: safety (no overflow) and operation counts of the setup blocks (`HLSet`).

  All values are bounded by powers of `Z = S + n + 2` (`S` the sum of the parameters' numerators and
  denominators), except the envelope's power of `3`; the tactic `zb` bounds an integer expression by a power of `Z`
  structurally.
-/
import RegularSampling.Machine.RM.HLSet
import RegularSampling.Machine.RM.HLBetaSafe

namespace RegularSampling

namespace RM

namespace HL

open FullParams

/-! ### Bounds by powers of `Z` -/

section ZB

variable {Z : ℕ}

theorem zb_mul {i j : ℕ} {a b : ℤ} (ha : |a| ≤ (Z : ℤ) ^ i) (hb : |b| ≤ (Z : ℤ) ^ j) :
    |a * b| ≤ (Z : ℤ) ^ (i + j) := by
  rw [abs_mul, pow_add]; exact mul_le_mul ha hb (abs_nonneg _) (by positivity)

theorem zb_add (hZ : 2 ≤ Z) {i j : ℕ} {a b : ℤ} (ha : |a| ≤ (Z : ℤ) ^ i) (hb : |b| ≤ (Z : ℤ) ^ j) :
    |a + b| ≤ (Z : ℤ) ^ (max i j + 1) := by
  have hZ' : (2 : ℤ) ≤ Z := by exact_mod_cast hZ
  have h1 : (Z : ℤ) ^ i ≤ (Z : ℤ) ^ (max i j) := pow_le_pow_right₀ (by omega) (le_max_left _ _)
  have h2 : (Z : ℤ) ^ j ≤ (Z : ℤ) ^ (max i j) := pow_le_pow_right₀ (by omega) (le_max_right _ _)
  have h3 : (0 : ℤ) ≤ (Z : ℤ) ^ (max i j) := by positivity
  calc |a + b| ≤ |a| + |b| := abs_add_le _ _
    _ ≤ 2 * (Z : ℤ) ^ (max i j) := by linarith
    _ ≤ (Z : ℤ) * (Z : ℤ) ^ (max i j) := by nlinarith
    _ = _ := by ring

theorem zb_sub (hZ : 2 ≤ Z) {i j : ℕ} {a b : ℤ} (ha : |a| ≤ (Z : ℤ) ^ i) (hb : |b| ≤ (Z : ℤ) ^ j) :
    |a - b| ≤ (Z : ℤ) ^ (max i j + 1) := by
  rw [sub_eq_add_neg]; exact zb_add hZ ha (by rwa [abs_neg])

theorem zb_ite {i j : ℕ} (p : Prop) [Decidable p] {a b : ℤ} (hZ : 1 ≤ Z) (ha : |a| ≤ (Z : ℤ) ^ i)
    (hb : |b| ≤ (Z : ℤ) ^ j) : |if p then a else b| ≤ (Z : ℤ) ^ (max i j) := by
  have hZ' : (1 : ℤ) ≤ Z := by exact_mod_cast hZ
  split_ifs
  · exact ha.trans (pow_le_pow_right₀ hZ' (le_max_left _ _))
  · exact hb.trans (pow_le_pow_right₀ hZ' (le_max_right _ _))

theorem zb_pow {i : ℕ} {a : ℤ} (k : ℕ) (ha : |a| ≤ (Z : ℤ) ^ i) : |a ^ k| ≤ (Z : ℤ) ^ (i * k) := by
  rw [abs_pow, pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) ha k

theorem zb_div {i : ℕ} {a : ℤ} (b : ℤ) (ha : |a| ≤ (Z : ℤ) ^ i) : |a / b| ≤ (Z : ℤ) ^ i :=
  (Int.abs_ediv_le_abs a b).trans ha

theorem zb_cast {i x : ℕ} (h : x ≤ Z ^ i) : |(x : ℤ)| ≤ (Z : ℤ) ^ i := by
  rw [Nat.abs_cast]; exact_mod_cast h

theorem zb_zero : |(0 : ℤ)| ≤ (Z : ℤ) ^ 0 := by simp

theorem zb_one : |(1 : ℤ)| ≤ (Z : ℤ) ^ 0 := by simp

theorem zb_two (hZ : 2 ≤ Z) : |(2 : ℤ)| ≤ (Z : ℤ) ^ 1 := by
  simp only [pow_one]; rw [abs_of_nonneg (by norm_num)]; exact_mod_cast hZ

theorem zn_mul {i j x y : ℕ} (hx : x ≤ Z ^ i) (hy : y ≤ Z ^ j) : x * y ≤ Z ^ (i + j) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

theorem zn_add (hZ : 2 ≤ Z) {i j x y : ℕ} (hx : x ≤ Z ^ i) (hy : y ≤ Z ^ j) : x + y ≤ Z ^ (max i j + 1) := by
  have h1 : Z ^ i ≤ Z ^ (max i j) := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : Z ^ j ≤ Z ^ (max i j) := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  rw [pow_succ]; nlinarith

theorem zn_sub {i x : ℕ} (y : ℕ) (hx : x ≤ Z ^ i) : x - y ≤ Z ^ i := (Nat.sub_le _ _).trans hx

theorem zn_div {i x : ℕ} (y : ℕ) (hx : x ≤ Z ^ i) : x / y ≤ Z ^ i := (Nat.div_le_self _ _).trans hx

theorem zn_pow {i x : ℕ} (k : ℕ) (hx : x ≤ Z ^ i) : x ^ k ≤ Z ^ (i * k) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left hx k

theorem zn_atom {x : ℕ} (h : x ≤ Z) : x ≤ Z ^ 1 := by rw [pow_one]; exact h

theorem zn_zero : (0 : ℕ) ≤ Z ^ 0 := Nat.zero_le _

theorem zn_one : (1 : ℕ) ≤ Z ^ 0 := by simp

theorem zn_close {D : ℕ} (hZ : 1 ≤ Z) {x k : ℕ} (h : x ≤ Z ^ k) (hk : k ≤ D) : x ≤ Z ^ D :=
  h.trans (Nat.pow_le_pow_right hZ hk)

theorem zb_close {D O : ℕ} (hZ : 1 ≤ Z) (hO : Z ^ D < O) {e : ℤ} {k : ℕ} (h : |e| ≤ (Z : ℤ) ^ k) (hk : k ≤ D) :
    |e| < O := by
  have : (Z : ℤ) ^ k ≤ (Z : ℤ) ^ D := pow_le_pow_right₀ (by exact_mod_cast hZ) hk
  have h2 : ((Z ^ D : ℕ) : ℤ) < O := by exact_mod_cast hO
  push_cast at h2
  linarith

end ZB

/-- Bounds an integer expression by a power of `Z`, from `hZ2 : 2 ≤ Z` and atoms bounded by `omega`. -/
syntax "zb" term : tactic
macro_rules
  | `(tactic| zb $hZ2) => `(tactic| repeat' (first
      | with_reducible apply zb_mul | with_reducible apply zb_add $hZ2 | with_reducible apply zb_sub $hZ2
      | with_reducible apply zb_ite _ (le_of_lt (lt_of_lt_of_le one_lt_two $hZ2)) | with_reducible apply zb_pow | with_reducible apply zb_div
      | with_reducible exact zb_zero | with_reducible exact zb_one | with_reducible exact zb_two $hZ2
      | with_reducible apply zb_cast
      | with_reducible apply zn_mul | with_reducible apply zn_add $hZ2 | with_reducible apply zn_sub
      | with_reducible apply zn_div | with_reducible apply zn_pow | with_reducible exact zn_zero
      | with_reducible exact zn_one | (show _ ≤ _; with_reducible assumption) | (apply zn_atom; omega)))

/-- Closes `|e| < O` from `hZO : Z ^ D < O`. -/
syntax "zbc" term "," term : tactic
macro_rules
  | `(tactic| zbc $hZ2, $hZO) => `(tactic| (
      apply zb_close (le_of_lt (lt_of_lt_of_le one_lt_two $hZ2)) $hZO
      on_goal 1 => zb $hZ2
      all_goals norm_num))

/-- Closes `x ≤ Z ^ D` for a natural expression `x`. -/
syntax "zbn" term : tactic
macro_rules
  | `(tactic| zbn $hZ2) => `(tactic| (
      apply zn_close (le_of_lt (lt_of_lt_of_le one_lt_two $hZ2))
      on_goal 1 => zb $hZ2
      all_goals norm_num))

/-- The sum of the parameters. -/
def SetK.S (K : SetK) : ℕ := K.en + K.ed + K.kn + K.kd + K.hn + K.hd + K.dn + K.dd + K.csn + K.csd + K.cen + K.ced +
  K.bn + K.bd

/-! ### The arithmetic and score blocks -/

theorem aB_safe (K : SetK) {n d m Z O L : ℕ} (hZ : K.S + n + 4 ≤ Z) (hO : Z ^ 40 < O) (hm : m ≤ n) (hd : d ≤ n)
    (τ : St 40 6) (h0 : τ.s 0 = m) (h32 : τ.s 32 = n) (h33 : τ.s 33 = d) : aB.Safe O L τ := by
  unfold SetK.S at hZ
  have hZ2 : 2 ≤ Z := by omega
  simp (disch := decide) only [aB, HS.Safe, exec_seq, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS_s_self,
    setS_s_ne, h0, h32, h33, reduceCtorEq, or_self, false_implies, and_true]
  repeat' apply And.intro
  all_goals zbc hZ2, hO

theorem scPre_safe (K : SetK) {n d m y Z O L : ℕ} (hZ : K.S + n + 4 ≤ Z) (hO : Z ^ 40 < O) (hm : m ≤ n)
    (hd : d ≤ n) (τ : St 40 6) (h : SCtx n d m τ) (h5 : τ.s 5 = y) (hy : y ≤ n) : (scPre K).Safe O L τ := by
  unfold SetK.S at hZ
  have hZ2 : 2 ≤ Z := by omega
  simp (disch := decide) only [scPre, HS.Safe, exec_seq, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS_s_self,
    setS_s_ne, h.h1, h.h2, h.h3, h.h4, h5, reduceCtorEq, or_self, false_implies, and_true]
  repeat' apply And.intro
  all_goals zbc hZ2, hO

theorem fmax_le {a b : ℕ × ℕ} {V : ℕ} (ha1 : a.1 ≤ V) (ha2 : a.2 ≤ V) (hb1 : b.1 ≤ V) (hb2 : b.2 ≤ V) :
    (fmax a b).1 ≤ V ∧ (fmax a b).2 ≤ V := by
  unfold fmax; split_ifs <;> exact ⟨‹_›, ‹_›⟩

theorem scK_le (K : SetK) {n d m y Z : ℕ} (hZ : K.S + n + 4 ≤ Z) (hm : m ≤ n) (hd : d ≤ n) (hy : y ≤ n) :
    (scK K n d m y).1 ≤ Z ^ 3 ∧ (scK K n d m y).2 ≤ Z ^ 3 := by
  unfold SetK.S at hZ
  have hZ2 : 2 ≤ Z := by omega
  unfold scK
  refine fmax_le ?_ ?_ (by simp only [f3K]; zbn hZ2) (by simp only [f3K]; zbn hZ2)
  · exact (fmax_le (by simp only [f1K]; zbn hZ2) (by simp only [f1K]; zbn hZ2) (by simp only [f2K]; zbn hZ2)
      (by simp only [f2K]; zbn hZ2)).1
  · exact (fmax_le (by simp only [f1K]; zbn hZ2) (by simp only [f1K]; zbn hZ2) (by simp only [f2K]; zbn hZ2)
      (by simp only [f2K]; zbn hZ2)).2

theorem scMax1_safe {O L : ℕ} (hO2 : 2 ≤ O) (τ : St 40 6) (hg : Good O L τ) (h17 : τ.s 17 = 0 ∨ τ.s 17 = 1) :
    scMax1.Safe O L τ := by
  have g := hg.1
  simp (disch := decide) only [scMax1, HS.Safe, exec_seq, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS_s_self,
    setS_s_ne, add_zero, reduceCtorEq, or_self, false_implies, and_true]
  refine ⟨by rcases h17 with h | h <;> rw [h] <;> simp <;> omega, ?_⟩
  split_ifs <;> exact ⟨⟨g _, by simp; omega, g _⟩, g _, by simp; omega, g _⟩

theorem scMax2_safe {O L Z : ℕ} (hZ2 : 2 ≤ Z) (hO : Z ^ 40 < O) (τ : St 40 6) (hg : Good O L τ) {a b : ℕ × ℕ}
    (h6 : τ.s 6 = a.1) (h7 : τ.s 7 = a.2) (h14 : τ.s 14 = b.1) (h13 : τ.s 13 = b.2) (ha1 : a.1 ≤ Z ^ 3)
    (ha2 : a.2 ≤ Z ^ 3) (hb1 : b.1 ≤ Z ^ 3) (hb2 : b.2 ≤ Z ^ 3) : scMax2.Safe O L τ := by
  simp (disch := decide) only [scMax2, HS.Safe, exec_seq, exec_op, exec_ite, Arg.eval_v, Arg.eval_c, Op.f,
    setS_s_self, setS_s_ne, add_zero, h6, h7, h14, h13, reduceCtorEq, or_self, false_implies, and_true]
  split_ifs
  all_goals repeat' apply And.intro
  all_goals first | exact True.intro | zbc hZ2, hO

theorem scB_safe (K : SetK) {n d m y Z O L : ℕ} (hZ : K.S + n + 4 ≤ Z) (hO : Z ^ 40 < O) (hm : m ≤ n)
    (hd : d ≤ n) (hy : y ≤ m - 1) (τ : St 40 6) (hg : Good O L τ) (h : SCtx n d m τ) (h5 : τ.s 5 = y) :
    (scB K).Safe O L τ := by
  have hZ' := hZ
  unfold SetK.S at hZ'
  have hZ2 : 2 ≤ Z := by omega
  have hO1 : 1 ≤ O := by
    have : 1 ≤ Z ^ 40 := Nat.one_le_pow _ _ (by omega)
    omega
  have hO2 : 2 ≤ O := by
    have : Z ≤ Z ^ 40 := Nat.le_self_pow (by norm_num) Z
    omega
  obtain ⟨e9, e10, e11, e12, e14, e13, e17, fr1, ar1⟩ := scPre_exec K hy τ h h5
  refine safe_seqG hO1 hg (scPre_safe K hZ hO hm hd τ h h5 (by omega)) fun g1 => ?_
  refine safe_seqG hO1 g1 (scMax1_safe hO2 _ g1 (by rw [e17]; split_ifs <;> simp)) fun g2 => ?_
  obtain ⟨g6, g7, fr2, ar2⟩ := scMax1_exec _ e9 e10 e11 e12 e17
  have k14 : (scMax1.exec ((scPre K).exec τ)).s 14 = (f3K K n d m y).1 := by
    rw [fr2 14 (by decide) (by decide)]; exact e14
  have k13 : (scMax1.exec ((scPre K).exec τ)).s 13 = (f3K K n d m y).2 := by
    rw [fr2 13 (by decide) (by decide)]; exact e13
  have b1 : (f1K K n d m y).1 ≤ Z ^ 3 := by simp only [f1K]; zbn hZ2
  have b2 : (f1K K n d m y).2 ≤ Z ^ 3 := by simp only [f1K]; zbn hZ2
  have b3 : (f2K K n d m y).1 ≤ Z ^ 3 := by simp only [f2K]; zbn hZ2
  have b4 : (f2K K n d m y).2 ≤ Z ^ 3 := by simp only [f2K]; zbn hZ2
  have b5 : (f3K K n d m y).1 ≤ Z ^ 3 := by simp only [f3K]; zbn hZ2
  have b6 : (f3K K n d m y).2 ≤ Z ^ 3 := by simp only [f3K]; zbn hZ2
  exact scMax2_safe hZ2 hO _ g2 g6 g7 k14 k13 (fmax_le b1 b2 b3 b4).1 (fmax_le b1 b2 b3 b4).2 b5 b6

theorem Z_O {Z O : ℕ} (hZ2 : 2 ≤ Z) (hO : Z ^ 40 < O) : Z < O := by
  have : Z ≤ Z ^ 40 := Nat.le_self_pow (by norm_num) Z
  omega

/-! ### The scan -/

theorem amInit_safe (K : SetK) {n d m Z O L : ℕ} {R Y : ℕ → ℕ} (hZ : K.S + n + 4 ≤ Z) (hO : Z ^ 40 < O)
    (hm : m ≤ n) (hd : d ≤ n) (hm0 : 0 < m) (hYle : ∀ q < m, Y q ≤ m - 1) (hnL : n < L) (τ : St 40 6)
    (hg : Good O L τ) (h : PCtx n d m R Y τ) : (amInit K).Safe O L τ := by
  have hZ' := hZ
  unfold SetK.S at hZ'
  have hZ2 : 2 ≤ Z := by omega
  have hZO := Z_O hZ2 hO
  have hO1 : 1 ≤ O := by omega
  set τ1 := HL.setS τ 5 (Y 0 : ℤ) with hτ1
  have e1 : (HS.get 5 0 (.c 0) : HS 40 6).exec τ = τ1 := by
    simp only [exec_get, Arg.eval_c, Int.toNat_zero, h.hY 0 hm0, hτ1]
  refine safe_seqG hO1 hg (safe_getG hg 5 0 (Arg.ok_c (by simp; omega)) (by simp) (by simp; omega)) fun g1 => ?_
  rw [e1] at g1 ⊢
  have p1 : PCtx n d m R Y τ1 := h.setS 5 (by decide) _
  refine safe_seqG hO1 g1 (scB_safe K hZ hO hm hd (hYle 0 hm0) τ1 g1 p1.ctx (by rw [hτ1, setS_s_self])) fun g2 => ?_
  refine safe_seqG hO1 g2 (safe_opG g2 18 .add trivial (Arg.ok_c (by simp; omega)) ?_ (fun h => absurd h
    not_divmod_add)) fun g3 => ?_
  · simp only [Arg.eval_v, Arg.eval_c, Op.f, add_zero]; exact g2.1 _
  refine safe_seqG hO1 g3 (safe_opG g3 19 .add trivial (Arg.ok_c (by simp; omega)) ?_ (fun h => absurd h
    not_divmod_add)) fun g4 => ?_
  · simp only [Arg.eval_v, Arg.eval_c, Op.f, add_zero]; exact g3.1 _
  exact safe_getG g4 25 5 (Arg.ok_c (by simp; omega)) (by simp) (by simp; omega)

theorem amBody_safe (K : SetK) {n d m Z O L : ℕ} {R Y : ℕ → ℕ} (hZ : K.S + n + 4 ≤ Z) (hO : Z ^ 40 < O)
    (hm : m ≤ n) (hd : d ≤ n) (hYle : ∀ q < m, Y q ≤ m - 1) (hnL : n < L) {j : ℕ} (hj : j < m) (τ : St 40 6)
    (hg : Good O L τ) (h : AInv K n d m R Y j τ) :
    (amBody K).Safe O L τ ∧ |((amBody K).exec τ).s 26 + 1| < O := by
  have hZ' := hZ
  unfold SetK.S at hZ'
  have hZ2 : 2 ≤ Z := by omega
  have hZO := Z_O hZ2 hO
  have hO1 : 1 ≤ O := by omega
  have hb : bestP K n d m Y j < m := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; simp [bestP]; omega
    · exact (bestP_lt K n d m Y j h0).trans hj
  set τ1 := HL.setS τ 5 (Y j : ℤ) with hτ1
  have e1 : (HS.get 5 0 (.v 26) : HS 40 6).exec τ = τ1 := by
    simp only [exec_get, Arg.eval_v, h.h26, Int.toNat_natCast, h.pc.hY j hj, hτ1]
  have p1 : PCtx n d m R Y τ1 := h.pc.setS 5 (by decide) _
  obtain ⟨s6, s7, fr2, ar2⟩ := scB_exec K (hYle j hj) τ1 p1.ctx (by rw [hτ1, setS_s_self])
  set τ2 := (scB K).exec τ1 with hτ2
  have k18 : τ2.s 18 = (scK K n d m (Y (bestP K n d m Y j))).1 := by
    rw [fr2 18 (by unfold scW; decide), hτ1, setS_s_ne _ (by decide), h.h18]
  have k19 : τ2.s 19 = (scK K n d m (Y (bestP K n d m Y j))).2 := by
    rw [fr2 19 (by unfold scW; decide), hτ1, setS_s_ne _ (by decide), h.h19]
  have k26 : τ2.s 26 = j := by rw [fr2 26 (by unfold scW; decide), hτ1, setS_s_ne _ (by decide), h.h26]
  have hy1 := hYle j hj
  have hy2 := hYle _ hb
  obtain ⟨c1, c2⟩ := scK_le K hZ hm hd (y := Y j) (by omega)
  obtain ⟨b1, b2⟩ := scK_le K hZ hm hd (y := Y (bestP K n d m Y j)) (by omega)
  have hS : (amBody K).Safe O L τ := by
    refine safe_seqG hO1 hg (safe_getG hg 5 0 trivial (by simp [h.h26]) (by simp [h.h26]; omega)) fun g1 => ?_
    rw [e1] at g1 ⊢
    refine safe_seqG hO1 g1 (scB_safe K hZ hO hm hd (hYle j hj) τ1 g1 p1.ctx (by rw [hτ1, setS_s_self]))
      fun g2 => ?_
    rw [← hτ2] at g2 ⊢
    simp (disch := decide) only [HS.Safe, amIte, exec_seq, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS_s_self,
      setS_s_ne, add_zero, k18, k19, k26, s6, s7, reduceCtorEq, or_self, false_implies, and_true]
    split_ifs
    all_goals repeat' apply And.intro
    all_goals first | exact True.intro | omega | zbc hZ2, hO
  refine ⟨hS, ?_⟩
  have e26 : ((amBody K).exec τ).s 26 = j :=
    (exec_s_frame 26 (amBody K) τ rfl).trans h.h26
  rw [e26]
  rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl]
  exact abs_natCast_lt (by omega)

theorem amB_safe (K : SetK) {n d m Z O L : ℕ} {R Y : ℕ → ℕ} (hZ : K.S + n + 4 ≤ Z) (hO : Z ^ 40 < O)
    (hm : m ≤ n) (hd : d ≤ n) (hm0 : 0 < m) (hYle : ∀ q < m, Y q ≤ m - 1)
    (hpos : ∀ q < m, 0 < (scK K n d m (Y q)).2) (hnL : n < L) (τ : St 40 6) (hg : Good O L τ)
    (h : PCtx n d m R Y τ) : (amB K).Safe O L τ := by
  have hZ' := hZ
  unfold SetK.S at hZ'
  have hZ2 : 2 ≤ Z := by omega
  have hZO := Z_O hZ2 hO
  have hO1 : 1 ≤ O := by omega
  refine safe_seqG hO1 hg (amInit_safe K hZ hO hm hd hm0 hYle hnL τ hg h) fun g1 => ?_
  have h0 := amInit_exec K hm0 hYle τ h
  have hN : ((Arg.v 0 : Arg 40).eval (HL.setS ((amInit K).exec τ) 26 0).s).toNat = m := by
    rw [Arg.eval_v, h0.pc.ctx.h0]; simp
  refine safe_loopG hO1 26 (.v 0) (amBody K) _ g1 (AInv K n d m R Y) h0
    (fun j σ hj hI => amBody_exec K hYle hpos (by rw [hN] at hj; exact hj) σ hI) ?_
    (fun j σ hj hI hgσ => amBody_safe K hZ hO hm hd hYle hnL (by rw [hN] at hj; exact hj) σ hgσ hI)
  rw [Arg.eval_v, h0.pc.ctx.h0]
  exact abs_natCast_lt (by omega)

/-! ### The counts -/

theorem cntPre_safe (K : SetK) {n d m Z O L : ℕ} (hZ : K.S + n + 4 ≤ Z) (hO : Z ^ 40 < O) (hm : m ≤ n)
    (hd : d ≤ n) (τ : St 40 6) (h : SCtx n d m τ) : (cntPre K).Safe O L τ := by
  unfold SetK.S at hZ
  have hZ2 : 2 ≤ Z := by omega
  simp (disch := decide) only [cntPre, SetK.cK, HS.Safe, exec_seq, exec_op, Arg.eval_v, Arg.eval_c, Op.f,
    setS_s_self, setS_s_ne, h.h1, h.h2, h.h3, h.h4, reduceCtorEq, or_self, false_implies, and_true]
  repeat' apply And.intro
  all_goals first | exact True.intro | zbc hZ2, hO

theorem cnt1_safe (K : SetK) {n d m Z O L : ℕ} {R Y : ℕ → ℕ} {u j : ℕ} (hZ : K.S + n + 4 ≤ Z) (hO : Z ^ 40 < O)
    (hm : m ≤ n) (hd : d ≤ n) (hnL : n < L) (hj : j < m) (hY : Y j ≤ m - 1) (hR : R j < n) (hu : u < n)
    {c : ℕ} (hc22 : c ≤ n) (τ : St 40 6) (h : PCtx n d m R Y τ) (hc : CK K n d m τ) (h26 : τ.s 26 = j)
    (h25 : τ.s 25 = u) (h22 : τ.s 22 = c) : (cnt1 K).Safe O L τ := by
  unfold SetK.S at hZ
  have hZ2 : 2 ≤ Z := by omega
  simp (disch := decide) only [cnt1, SetK.cK, aK, HS.Safe, exec_seq, exec_op, exec_get, Arg.eval_v, Arg.eval_c,
    Op.f, setS_s_self, setS_s_ne, setS_A, h.ctx.h1, h.ctx.h2, h.ctx.h3, h.ctx.h4, hc.h18, hc.h19, hc.h20, hc.h24,
    hc.h27, hc.h28, hc.h29, h26, h25, h22, Int.toNat_natCast, h.hY j hj, h.hR j hj, reduceCtorEq, or_self,
    false_implies, and_true]
  repeat' apply And.intro
  all_goals first | exact True.intro | omega | zbc hZ2, hO

theorem cnt2_safe (K : SetK) {n d m y Z O L : ℕ} (hZ : K.S + n + 4 ≤ Z) (hO : Z ^ 40 < O) (hm : m ≤ n)
    (hd : d ≤ n) (hy : y ≤ n) {c : ℕ} (hc23 : c ≤ n) (τ : St 40 6) (h : SCtx n d m τ) (hc : CK K n d m τ)
    (h8 : τ.s 8 = ((y * (n - 1) : ℕ) : ℤ)) (h23 : τ.s 23 = c) : (cnt2 K).Safe O L τ := by
  unfold SetK.S at hZ
  have hZ2 : 2 ≤ Z := by omega
  simp (disch := decide) only [cnt2, HS.Safe, exec_seq, exec_op, exec_ite, Arg.eval_v, Arg.eval_c, Op.f,
    setS_s_self, setS_s_ne, h.h3, hc.h28, hc.h29, h8, h23, reduceCtorEq, or_self, false_implies, and_true]
  split_ifs
  all_goals try simp (disch := decide) only [setS_s_self, setS_s_ne, hc.h28, hc.h29, h23]
  all_goals repeat' apply And.intro
  all_goals first | exact True.intro | omega | zbc hZ2, hO

theorem cntBody_safe (K : SetK) {n d m Z O L : ℕ} {R Y : ℕ → ℕ} {u : ℕ} (hZ : K.S + n + 4 ≤ Z)
    (hO : Z ^ 40 < O) (hm : m ≤ n) (hd : d ≤ n) (hnL : n < L) (hYle : ∀ q < m, Y q ≤ m - 1)
    (hRn : ∀ q < m, R q < n) (hu : u < n) {j : ℕ} (hj : j < m) (τ : St 40 6) (hg : Good O L τ)
    (h : CInv K n d m R Y u j τ) : (cntBody K).Safe O L τ ∧ |((cntBody K).exec τ).s 26 + 1| < O := by
  have hZ' := hZ
  unfold SetK.S at hZ'
  have hZ2 : 2 ≤ Z := by omega
  have hZO := Z_O hZ2 hO
  have hO1 : 1 ≤ O := by omega
  have c22 : ((Finset.range j).filter fun p => R p ≠ u ∧ nsK K n d m (Y p)).card ≤ n :=
    (Finset.card_filter_le _ _).trans (by simp; omega)
  have c23 : ((Finset.range j).filter fun p => dvK K n d m (Y p)).card ≤ n :=
    (Finset.card_filter_le _ _).trans (by simp; omega)
  obtain ⟨e22, e8, fr1, ar1⟩ := cnt1_exec K hj (hYle j hj) τ h.pc h.ck h.h26 h.h25
  set τ1 := (cnt1 K).exec τ with hτ1
  have fr1' : ∀ x : Fin 40, (x.val ≤ 4 ∨ (18 ≤ x.val ∧ x.val ≤ 20) ∨ (23 ≤ x.val)) → τ1.s x = τ.s x :=
    fun x hx => fr1 x (fun e => by rw [e] at hx; simp at hx) (fun e => by rw [e] at hx; simp at hx)
      (fun e => by rw [e] at hx; simp at hx) (fun e => by omega)
  have p1 : PCtx n d m R Y τ1 := h.pc.of_frame (fun x hx => fr1' x (by omega)) ar1
  have k1 : CK K n d m τ1 := h.ck.of_frame (fun x hx => fr1' x (by fin_cases hx <;> simp))
  have q23 : τ1.s 23 = ((Finset.range j).filter fun p => dvK K n d m (Y p)).card := by
    rw [fr1' 23 (by decide), h.h23]
  refine ⟨safe_seqG hO1 hg (cnt1_safe K hZ hO hm hd hnL hj (hYle j hj) (hRn j hj) hu c22 τ h.pc h.ck h.h26
    h.h25 h.h22) fun g1 => cnt2_safe K hZ hO hm hd (y := Y j) (by have := hYle j hj; omega) c23 τ1 p1.ctx k1 e8 q23,
    ?_⟩
  have e26 : ((cntBody K).exec τ).s 26 = j :=
    (exec_s_frame 26 (cntBody K) τ rfl).trans h.h26
  rw [e26, show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl]
  exact abs_natCast_lt (by omega)

theorem cntB_safe (K : SetK) {n d m Z O L : ℕ} {R Y : ℕ → ℕ} {u : ℕ} (hZ : K.S + n + 4 ≤ Z)
    (hO : Z ^ 40 < O) (hm : m ≤ n) (hd : d ≤ n) (hnL : n < L) (hYle : ∀ q < m, Y q ≤ m - 1)
    (hRn : ∀ q < m, R q < n) (hu : u < n) (τ : St 40 6) (hg : Good O L τ) (h : PCtx n d m R Y τ)
    (h25 : τ.s 25 = u) : (cntB K).Safe O L τ := by
  have hZ' := hZ
  unfold SetK.S at hZ'
  have hZ2 : 2 ≤ Z := by omega
  have hZO := Z_O hZ2 hO
  have hO1 : 1 ≤ O := by omega
  refine safe_seqG hO1 hg (cntPre_safe K hZ hO hm hd τ h.ctx) fun g1 => ?_
  have h0 := cntPre_exec K τ h h25
  have hN : ((Arg.v 0 : Arg 40).eval (HL.setS ((cntPre K).exec τ) 26 0).s).toNat = m := by
    rw [Arg.eval_v, h0.pc.ctx.h0]; simp
  refine safe_loopG hO1 26 (.v 0) (cntBody K) _ g1 (CInv K n d m R Y u) h0
    (fun j σ hj hI => cntBody_exec K hYle (by rw [hN] at hj; exact hj) σ hI) ?_
    (fun j σ hj hI hgσ => cntBody_safe K hZ hO hm hd hnL hYle hRn hu (by rw [hN] at hj; exact hj) σ hgσ hI)
  rw [Arg.eval_v, h0.pc.ctx.h0]
  exact abs_natCast_lt (by omega)

/-! ### `mayFB`, the power of `3`, Euclid and the outputs -/

theorem mfB_safe (K : SetK) {n d m Z O L : ℕ} (hZ : K.S + n + 4 ≤ Z) (hO : Z ^ 40 < O) (hm : m ≤ n)
    (hd : d ≤ n) (hQ : 0 < n - 1) (hced : 0 < K.ced) {ns dv : ℕ} (hns : ns ≤ n) (hdv : dv ≤ n) (τ : St 40 6)
    (h : SCtx n d m τ) (h22 : τ.s 22 = ns) (h23 : τ.s 23 = dv) : (mfB K).Safe O L τ := by
  unfold SetK.S at hZ
  have hZ2 : 2 ≤ Z := by omega
  simp (disch := decide) only [mfB, HS.Safe, exec_seq, exec_op, Arg.eval_v, Arg.eval_c, Op.f,
    setS_s_self, setS_s_ne, h.h0, h.h1, h.h2, h.h3, h.h33, h22, h23, reduceCtorEq, or_self, false_implies,
    and_true, or_false, true_implies]
  repeat' apply And.intro
  all_goals first | exact True.intro | omega | exact Int.mul_pos (by exact_mod_cast hced) (by exact_mod_cast hQ) |
    zbc hZ2, hO

theorem tB_safe {O L : ℕ} (hO2 : 2 ≤ O) (τ : St 40 6) (hg : Good O L τ) {k : ℕ} {b : Prop} [Decidable b]
    (h39 : τ.s 39 = (if b then 1 else 0)) (h31 : τ.s 31 = k) (hT : 3 ^ k < O) : tB.Safe O L τ := by
  have hO1 : 1 ≤ O := by omega
  have hk : k < O := (Nat.lt_pow_self (by norm_num : 1 < 3)).trans hT
  have e1 : (HS.op 38 .add (.c 1) (.c 0) : HS 40 6).exec τ = HL.setS τ 38 1 := by simp [Op.f]
  refine safe_seqG hO1 hg (safe_opG hg 38 .add (Arg.ok_c (by simp; omega)) (Arg.ok_c (by simp; omega))
    (by simp [Op.f]; omega) (fun h => absurd h not_divmod_add)) fun g1 => ?_
  rw [e1] at g1 ⊢
  refine safe_iteG g1 trivial ?_
  split_ifs with hc
  · have q31 : (HL.setS (HL.setS τ 38 1) 26 0).s 31 = k := by
      rw [setS_s_ne _ (by decide), setS_s_ne _ (by decide), h31]
    have hN : ((Arg.v 31 : Arg 40).eval (HL.setS (HL.setS τ 38 1) 26 0).s).toNat = k := by
      rw [Arg.eval_v, q31]; simp
    refine safe_loopG hO1 26 (.v 31) _ _ g1
      (fun i σ => σ.s 38 = ((3 ^ i : ℕ) : ℤ) ∧ σ.s 26 = i) ⟨?_, by rw [setS_s_self]; rfl⟩
      (fun i σ _ hI => ⟨?_, ?_⟩) ?_ (fun i σ hi hI _ => ⟨?_, ?_⟩)
    · rw [setS_s_ne _ (by decide), setS_s_self]; simp
    · show (HL.setS ((HS.op 38 .mul (.v 38) (.c 3)).exec σ) 26 _).s 38 = _
      rw [setS_s_ne _ (by decide)]; simp [Op.f, hI.1, pow_succ]
    · show (HL.setS ((HS.op 38 .mul (.v 38) (.c 3)).exec σ) 26 _).s 26 = _
      rw [setS_s_self, exec_op, setS_s_ne _ (by decide), hI.2]; push_cast; rfl
    · rw [Arg.eval_v, q31]; exact abs_natCast_lt hk
    · rw [hN] at hi
      have h3 : 3 ^ (i + 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hi
      have h3' : 3 ^ i ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hi.le
      have h33 : 3 ≤ 3 ^ k := by
        have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (show 1 ≤ k by omega); simpa using this
      refine ⟨by simp only [Arg.eval_v, hI.1]; exact abs_natCast_lt (by omega), by simp; omega, ?_,
        fun h => absurd h not_divmod_mul⟩
      simp only [Arg.eval_v, Arg.eval_c, Op.f, hI.1]
      rw [show ((3 ^ i : ℕ) : ℤ) * 3 = ((3 ^ (i + 1) : ℕ) : ℤ) by push_cast; ring]
      exact abs_natCast_lt (by omega)
    · rw [hN] at hi
      simp only [exec_op, setS_s_ne σ (show (26 : Fin 40) ≠ 38 by decide), hI.2]
      rw [show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; rfl]
      exact abs_natCast_lt (by omega)
  · trivial

theorem gcdB_safe (K : SetK) {O L : ℕ} (hO2 : 2 ≤ O) (τ : St 40 6) (hg : Good O L τ) {T : ℕ}
    (h38 : τ.s 38 = T) (hM : K.bn * T < O) (hbd : K.bd + 2 < O) (hbn : K.bn < O) : (gcdB K).Safe O L τ := by
  have hO1 : 1 ≤ O := by omega
  set τ1 := HL.setS τ 9 ((K.bn * T : ℕ) : ℤ) with hτ1
  have e1 : (HS.op 9 .mul (.c K.bn) (.v 38) : HS 40 6).exec τ = τ1 := by simp [τ1, Op.f, h38]
  refine safe_seqG hO1 hg (safe_opG hg 9 .mul (Arg.ok_c (z := (K.bn : ℤ)) (by simp; omega)) trivial ?_
    (fun h => absurd h not_divmod_mul)) fun g1 => ?_
  · simp only [Arg.eval_v, Arg.eval_c, Op.f, h38]
    rw [show (K.bn : ℤ) * (T : ℤ) = ((K.bn * T : ℕ) : ℤ) by push_cast; rfl]
    exact abs_natCast_lt hM
  rw [e1] at g1 ⊢
  set τ2 := HL.setS τ1 10 (K.bd : ℤ) with hτ2
  have e2 : (HS.op 10 .add (.c K.bd) (.c 0) : HS 40 6).exec τ1 = τ2 := by simp [τ2, Op.f]
  refine safe_seqG hO1 g1 (safe_opG g1 10 .add (Arg.ok_c (z := (K.bd : ℤ)) (by simp; omega))
    (Arg.ok_c (z := (0 : ℤ)) (by simp; omega)) (by simp [Op.f]; omega) (fun h => absurd h not_divmod_add)) fun g2 => ?_
  rw [e2] at g2 ⊢
  have hN : ((Arg.c (K.bd + 2 : ℤ) : Arg 40).eval (HL.setS τ2 26 0).s).toNat = K.bd + 2 := by
    have : ((K.bd : ℤ) + 2) = ((K.bd + 2 : ℕ) : ℤ) := by push_cast; rfl
    simp only [Arg.eval_c]; rw [this, Int.toNat_natCast]
  refine safe_loopG hO1 26 (.c (K.bd + 2 : ℤ)) eucBody _ g2
    (fun t σ => (∃ a b : ℕ, σ.s 9 = a ∧ σ.s 10 = b ∧ a < O ∧ b < O) ∧ σ.s 26 = t) ⟨⟨K.bn * T, K.bd, ?_, ?_, hM,
      by omega⟩, by rw [setS_s_self]; rfl⟩ (fun t σ _ hI => ?_) ?_ (fun t σ ht hI hgσ => ?_)
  · rw [setS_s_ne _ (by decide), hτ2, setS_s_ne _ (by decide), hτ1, setS_s_self]
  · rw [setS_s_ne _ (by decide), hτ2, setS_s_self]
  · obtain ⟨⟨a, b, ha, hb, haO, hbO⟩, h26⟩ := hI
    show (∃ a b : ℕ, (HL.setS (eucBody.exec σ) 26 _).s 9 = a ∧ (HL.setS (eucBody.exec σ) 26 _).s 10 = b ∧
      a < O ∧ b < O) ∧ (HL.setS (eucBody.exec σ) 26 ((eucBody.exec σ).s 26 + 1)).s 26 = t + 1
    have e26 : (eucBody.exec σ).s 26 = t := (exec_s_frame 26 eucBody σ (by decide)).trans h26
    refine ⟨?_, by rw [setS_s_self, e26]; try norm_num⟩
    rw [setS_s_ne _ (by decide), setS_s_ne _ (by decide)]
    by_cases b0 : b = 0
    · have e : eucBody.exec σ = σ := by simp [eucBody, hb, b0]
      rw [e]; exact ⟨a, b, ha, hb, haO, hbO⟩
    · have e : eucBody.exec σ = HL.setS (HL.setS (HL.setS σ 11 ((a % b : ℕ) : ℤ)) 9 (b : ℤ)) 10
          ((a % b : ℕ) : ℤ) := by
        simp (disch := decide) [eucBody, hb, b0, ha, Op.f, setS_s_ne]
      rw [e]
      refine ⟨b, a % b, ?_, ?_, hbO, ?_⟩
      · rw [setS_s_ne _ (by decide), setS_s_self]
      · rw [setS_s_self]
      · have := Nat.mod_lt a (Nat.pos_of_ne_zero b0); omega
  · simp only [Arg.eval_c]
    rw [show ((K.bd : ℤ) + 2) = ((K.bd + 2 : ℕ) : ℤ) by push_cast; rfl]
    exact abs_natCast_lt hbd
  · rw [hN] at ht
    obtain ⟨⟨a, b, ha, hb, haO, hbO⟩, h26⟩ := hI
    have e26 : (eucBody.exec σ).s 26 = t := (exec_s_frame 26 eucBody σ (by decide)).trans h26
    refine ⟨?_, (by rw [e26, show ((t : ℤ) + 1) = ((t + 1 : ℕ) : ℤ) by push_cast; rfl];
                    exact abs_natCast_lt (by omega))⟩
    refine safe_iteG hgσ trivial ?_
    by_cases b0 : b = 0
    · rw [if_neg (by rw [Arg.eval_v, hb, b0]; simp)]; trivial
    · have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast b0
      rw [if_pos (by rw [Arg.eval_v, hb]; exact hb')]
      have hmod : a % b < O := (Nat.mod_le a b).trans_lt haO
      have m1 : |((a : ℤ) % (b : ℤ))| < O := by
        rw [show ((a : ℤ) % (b : ℤ)) = ((a % b : ℕ) : ℤ) by push_cast; rfl]; exact abs_natCast_lt hmod
      have m2 : |(a : ℤ)| < O := abs_natCast_lt haO
      have m3 : |(b : ℤ)| < O := abs_natCast_lt hbO
      simp (disch := decide) only [eucBody, HS.Safe, exec_seq, exec_op, Arg.eval_v, Arg.eval_c, Op.f,
        setS_s_self, setS_s_ne, ha, hb, add_zero, reduceCtorEq, or_self, false_implies, and_true, or_true,
        true_implies, abs_zero]
      refine ⟨⟨m2, m3, m1, by omega⟩, ⟨m3, by simp; omega, m3⟩, m1, by simp; omega, m1⟩

theorem outB_safe (K : SetK) {n m Z O L : ℕ} (hZ : K.S + n + 4 ≤ Z) (hO : Z ^ 40 < O) (hm : m ≤ n)
    (τ : St 40 6) {T g : ℕ} (h38 : τ.s 38 = T) (h9 : τ.s 9 = g) (h0 : τ.s 0 = m) (hg0 : 0 < g)
    (hM : K.bn * T < O) (hTO : T < O) (hgO : g < O) : (outB K).Safe O L τ := by
  unfold SetK.S at hZ
  have hZ2 : 2 ≤ Z := by omega
  have a1 : |(K.bn : ℤ) * (T : ℤ)| < O := by
    rw [show (K.bn : ℤ) * (T : ℤ) = ((K.bn * T : ℕ) : ℤ) by push_cast; rfl]; exact abs_natCast_lt hM
  have a2 : |(T : ℤ)| < O := abs_natCast_lt hTO
  have a3 : |(g : ℤ)| < O := abs_natCast_lt hgO
  simp (disch := decide) only [outB, HS.Safe, exec_seq, exec_op, Arg.eval_v, Arg.eval_c, Op.f,
    setS_s_self, setS_s_ne, h38, h9, h0, add_zero, reduceCtorEq, or_self, false_implies, and_true, or_false,
    true_implies]
  repeat' apply And.intro
  all_goals first | exact True.intro | omega | with_reducible exact a1 | with_reducible exact a2 |
    with_reducible exact a3 |
    with_reducible exact (Int.abs_ediv_le_abs _ _).trans_lt a1 | (norm_cast; omega) | zbc hZ2, hO

end HL

end RM

end RegularSampling
