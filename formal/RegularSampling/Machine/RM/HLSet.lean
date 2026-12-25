/-
  Certified numerics on the machine: the formula part's setup in HL (layout of `HLParse`, `HS 40 6`).

  After `parseP` (residual vertices in array `5`, their residual degrees in array `0`, `m` in variable `0`):
  * `aB`: `Q = n − 1, M₁ = m − 1, P = d M₁, R̄ = (Q − d) M₁` into variables `1–4`;
  * `scB`: the score fraction of the degree in variable `5` into variables `6, 7` (`FullParams.scN`).
-/
import RegularSampling.Machine.RM.HLParseSafe
import RegularSampling.Full.FormSetMath

namespace RegularSampling

namespace RM

namespace HL

open FullParams

/-- The parameters' numerators and denominators used by the setup. -/
structure SetK where
  en : ℕ
  ed : ℕ
  kn : ℕ
  kd : ℕ
  hn : ℕ
  hd : ℕ
  dn : ℕ
  dd : ℕ
  csn : ℕ
  csd : ℕ
  cen : ℕ
  ced : ℕ
  bn : ℕ
  bd : ℕ

/-- `c_K` over `K`'s denominator. -/
def SetK.cK (K : SetK) : ℕ := 2 * K.kd + 4 * K.kn

/-! ### The arithmetic block -/

/-- `Q := n − 1; M₁ := m − 1; P := d M₁; R̄ := (Q − d) M₁`. -/
def aB : HS 40 6 :=
  .seq (.op 1 .sub (.v 32) (.c 1)) (.seq (.op 2 .sub (.v 0) (.c 1)) (.seq (.op 3 .mul (.v 33) (.v 2))
    (.seq (.op 4 .sub (.v 1) (.v 33)) (.op 4 .mul (.v 4) (.v 2)))))

/-- The setup's context: the node's data and the arithmetic block's values. -/
structure SCtx (n d m : ℕ) (σ : St 40 6) : Prop where
  h0 : σ.s 0 = m
  h32 : σ.s 32 = n
  h33 : σ.s 33 = d
  h1 : σ.s 1 = ((n - 1 : ℕ) : ℤ)
  h2 : σ.s 2 = ((m - 1 : ℕ) : ℤ)
  h3 : σ.s 3 = ((d * (m - 1) : ℕ) : ℤ)
  h4 : σ.s 4 = (((n - 1 - d) * (m - 1) : ℕ) : ℤ)

theorem aB_exec {n d m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hd : d ≤ n - 1) (τ : St 40 6) (h0 : τ.s 0 = m)
    (h32 : τ.s 32 = n) (h33 : τ.s 33 = d) :
    SCtx n d m (aB.exec τ) ∧ (∀ x : Fin 40, 4 < x.val → (aB.exec τ).s x = τ.s x) ∧ (aB.exec τ).A = τ.A := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun x hx => ?_, ?_⟩
  all_goals simp (disch := decide) only [aB, exec_seq, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS_s_self,
    setS_s_ne, setS_A, h0, h32, h33]
  all_goals first | rfl | (push_cast [Nat.cast_sub hn, Nat.cast_sub hm, Nat.cast_sub hd]; ring) | skip
  · simp only [setS, Function.update_apply]
    rw [if_neg (fun e => by rw [e] at hx; simp at hx), if_neg (fun e => by rw [e] at hx; simp at hx),
      if_neg (fun e => by rw [e] at hx; simp at hx), if_neg (fun e => by rw [e] at hx; simp at hx),
      if_neg (fun e => by rw [e] at hx; simp at hx)]


/-! ### The score block -/

/-- The score's fractions for degree `y` (`Q > 0`). -/
def f1K (K : SetK) (n d m y : ℕ) : ℕ × ℕ := (K.en * (d * (m - 1)), K.ed * (y * (n - 1)))
def f2K (K : SetK) (n d m y : ℕ) : ℕ × ℕ := (y * (n - 1) * K.kd, d * (m - 1) * K.kn)
def f3K (K : SetK) (n d m y : ℕ) : ℕ × ℕ := (K.en * ((n - 1 - d) * (m - 1)), K.ed * ((m - 1 - y) * (n - 1)))

/-- The score fraction. -/
def scK (K : SetK) (n d m y : ℕ) : ℕ × ℕ := fmax (fmax (f1K K n d m y) (f2K K n d m y)) (f3K K n d m y)

/-- The three fractions and the first comparison. -/
def scPre (K : SetK) : HS 40 6 :=
  .seq (.op 8 .mul (.v 5) (.v 1)) (.seq (.op 9 .mul (.c K.en) (.v 3)) (.seq (.op 10 .mul (.c K.ed) (.v 8))
    (.seq (.op 11 .mul (.v 8) (.c K.kd)) (.seq (.op 12 .mul (.v 3) (.c K.kn)) (.seq (.op 13 .sub (.v 2) (.v 5))
      (.seq (.op 13 .mul (.v 13) (.v 1)) (.seq (.op 13 .mul (.c K.ed) (.v 13)) (.seq (.op 14 .mul (.c K.en) (.v 4))
        (.seq (.op 15 .mul (.v 9) (.v 12)) (.seq (.op 16 .mul (.v 11) (.v 10)) (.op 17 .lt (.v 16) (.v 15))))))))))))

/-- The first maximum. -/
def scMax1 : HS 40 6 :=
  .ite (.v 17) (.seq (.op 6 .add (.v 9) (.c 0)) (.op 7 .add (.v 10) (.c 0)))
    (.seq (.op 6 .add (.v 11) (.c 0)) (.op 7 .add (.v 12) (.c 0)))

/-- The second maximum. -/
def scMax2 : HS 40 6 :=
  .seq (.op 15 .mul (.v 6) (.v 13)) (.seq (.op 16 .mul (.v 14) (.v 7)) (.seq (.op 17 .lt (.v 16) (.v 15))
    (.ite (.v 17) .skip (.seq (.op 6 .add (.v 14) (.c 0)) (.op 7 .add (.v 13) (.c 0))))))

/-- **The score block**: the score fraction of the degree in variable `5` into variables `6, 7`. -/
def scB (K : SetK) : HS 40 6 := .seq (scPre K) (.seq scMax1 scMax2)

/-- The variables the score block writes. -/
def scW (x : Fin 40) : Prop := 6 ≤ x.val ∧ x.val ≤ 17

theorem scPre_exec (K : SetK) {n d m y : ℕ} (hy : y ≤ m - 1) (τ : St 40 6) (h : SCtx n d m τ) (h5 : τ.s 5 = y) :
    let τ' := (scPre K).exec τ
    τ'.s 9 = (f1K K n d m y).1 ∧ τ'.s 10 = (f1K K n d m y).2 ∧ τ'.s 11 = (f2K K n d m y).1 ∧
      τ'.s 12 = (f2K K n d m y).2 ∧ τ'.s 14 = (f3K K n d m y).1 ∧ τ'.s 13 = (f3K K n d m y).2 ∧
      τ'.s 17 = (if (f2K K n d m y).1 * (f1K K n d m y).2 < (f1K K n d m y).1 * (f2K K n d m y).2 then 1 else 0) ∧
      (∀ x : Fin 40, ¬ scW x → τ'.s x = τ.s x) ∧ τ'.A = τ.A := by
  intro τ'
  have e13 : (((m - 1 : ℕ) : ℤ) - (y : ℤ)) = ((m - 1 - y : ℕ) : ℤ) := by push_cast [Nat.cast_sub hy]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => ?_, ?_⟩
  all_goals simp (disch := decide) only [τ', scPre, exec_seq, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS_s_self,
    setS_s_ne, setS_A, h.h1, h.h2, h.h3, h.h4, h5, e13]
  all_goals first | (simp only [f1K, f2K, f3K]; push_cast; ring1) | skip
  · simp only [f1K, f2K, f3K]
    norm_cast
  · unfold scW at hx
    simp only [setS, Function.update_apply]
    repeat rw [if_neg (fun e => by rw [e] at hx; simp at hx)]

theorem scMax1_exec (τ : St 40 6) {a b : ℕ × ℕ} (h9 : τ.s 9 = a.1) (h10 : τ.s 10 = a.2) (h11 : τ.s 11 = b.1)
    (h12 : τ.s 12 = b.2) (h17 : τ.s 17 = (if b.1 * a.2 < a.1 * b.2 then 1 else 0)) :
    (scMax1.exec τ).s 6 = (fmax a b).1 ∧ (scMax1.exec τ).s 7 = (fmax a b).2 ∧
      (∀ x : Fin 40, x ≠ 6 → x ≠ 7 → (scMax1.exec τ).s x = τ.s x) ∧ (scMax1.exec τ).A = τ.A := by
  unfold scMax1 fmax
  by_cases c : b.1 * a.2 < a.1 * b.2
  · rw [if_pos c] at h17
    have c' : ¬ (a.1 * b.2 ≤ b.1 * a.2) := by omega
    simp (disch := decide) only [exec_ite, h17, ne_eq, one_ne_zero, not_false_eq_true, if_true, exec_seq, exec_op,
      Arg.eval_v, Arg.eval_c, Op.f, add_zero, setS_s_self, setS_s_ne, setS_A, h9, h10, if_neg c']
    refine ⟨by first | rfl | trivial, by first | rfl | trivial, fun x h6 h7 => ?_, by first | rfl | trivial⟩
    rw [setS_s_ne _ h7, setS_s_ne _ h6]
  · rw [if_neg c] at h17
    have c' : a.1 * b.2 ≤ b.1 * a.2 := by omega
    simp (disch := decide) only [exec_ite, h17, ne_eq, not_true_eq_false, if_false, exec_seq, exec_op,
      Arg.eval_v, Arg.eval_c, Op.f, add_zero, setS_s_self, setS_s_ne, setS_A, h11, h12, if_pos c']
    refine ⟨by first | rfl | trivial, by first | rfl | trivial, fun x h6 h7 => ?_, by first | rfl | trivial⟩
    rw [setS_s_ne _ h7, setS_s_ne _ h6]

theorem scMax2_exec (τ : St 40 6) {a b : ℕ × ℕ} (h6 : τ.s 6 = a.1) (h7 : τ.s 7 = a.2) (h14 : τ.s 14 = b.1)
    (h13 : τ.s 13 = b.2) :
    (scMax2.exec τ).s 6 = (fmax a b).1 ∧ (scMax2.exec τ).s 7 = (fmax a b).2 ∧
      (∀ x : Fin 40, ¬ scW x → (scMax2.exec τ).s x = τ.s x) ∧ (scMax2.exec τ).A = τ.A := by
  unfold scMax2 fmax
  have fr : ∀ x : Fin 40, ¬ scW x → x ≠ 15 ∧ x ≠ 16 ∧ x ≠ 17 ∧ x ≠ 6 ∧ x ≠ 7 := fun x hx => by
    unfold scW at hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> rw [e] at hx <;> simp at hx
  by_cases c : b.1 * a.2 < a.1 * b.2
  · have c' : ¬ (a.1 * b.2 ≤ b.1 * a.2) := by omega
    have hc : ((b.1 : ℤ) * a.2 < a.1 * b.2) := by exact_mod_cast c
    simp (disch := decide) only [exec_seq, exec_op, exec_ite, Arg.eval_v, Op.f, setS_s_self, setS_s_ne, setS_A,
      h6, h7, h14, h13, if_pos hc, ne_eq, one_ne_zero, not_false_eq_true, if_true, exec_skip, if_neg c']
    refine ⟨by first | rfl | trivial, by first | rfl | trivial, fun x hx => ?_, by first | rfl | trivial⟩
    obtain ⟨a1, a2, a3, -, -⟩ := fr x hx
    rw [setS_s_ne _ a3, setS_s_ne _ a2, setS_s_ne _ a1]
  · have c' : a.1 * b.2 ≤ b.1 * a.2 := by omega
    have hc : ¬ ((b.1 : ℤ) * a.2 < a.1 * b.2) := by exact_mod_cast c
    simp (disch := decide) only [exec_seq, exec_op, exec_ite, Arg.eval_v, Arg.eval_c, Op.f, setS_s_self, setS_s_ne,
      setS_A, h6, h7, h14, h13, if_neg hc, ne_eq, not_true_eq_false, if_false, add_zero, if_pos c']
    refine ⟨by first | rfl | trivial, by first | rfl | trivial, fun x hx => ?_, by first | rfl | trivial⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := fr x hx
    rw [setS_s_ne _ a5, setS_s_ne _ a4, setS_s_ne _ a3, setS_s_ne _ a2, setS_s_ne _ a1]

/-- **The score block.** -/
theorem scB_exec (K : SetK) {n d m y : ℕ} (hy : y ≤ m - 1) (τ : St 40 6) (h : SCtx n d m τ) (h5 : τ.s 5 = y) :
    ((scB K).exec τ).s 6 = (scK K n d m y).1 ∧ ((scB K).exec τ).s 7 = (scK K n d m y).2 ∧
      (∀ x : Fin 40, ¬ scW x → ((scB K).exec τ).s x = τ.s x) ∧ ((scB K).exec τ).A = τ.A := by
  obtain ⟨e9, e10, e11, e12, e14, e13, e17, fr1, ar1⟩ := scPre_exec K hy τ h h5
  set τ1 := (scPre K).exec τ
  obtain ⟨g6, g7, fr2, ar2⟩ := scMax1_exec τ1 e9 e10 e11 e12 e17
  set τ2 := scMax1.exec τ1
  have k14 : τ2.s 14 = (f3K K n d m y).1 := by rw [fr2 14 (by decide) (by decide)]; exact e14
  have k13 : τ2.s 13 = (f3K K n d m y).2 := by rw [fr2 13 (by decide) (by decide)]; exact e13
  obtain ⟨r6, r7, fr3, ar3⟩ := scMax2_exec τ2 g6 g7 k14 k13
  refine ⟨r6, r7, fun x hx => ?_, ?_⟩
  · have hx6 : x ≠ 6 := fun e => by rw [e] at hx; exact hx ⟨by decide, by decide⟩
    have hx7 : x ≠ 7 := fun e => by rw [e] at hx; exact hx ⟨by decide, by decide⟩
    show (scMax2.exec τ2).s x = τ.s x
    rw [fr3 x hx, fr2 x hx6 hx7, fr1 x hx]
  · show (scMax2.exec τ2).A = τ.A
    rw [ar3, ar2, ar1]

/-! ### The first maximum of the scores (the exposed vertex) -/

/-- The data read by position: the residual vertices `R` and their residual degrees `Y`. -/
structure PCtx (n d m : ℕ) (R Y : ℕ → ℕ) (σ : St 40 6) : Prop where
  ctx : SCtx n d m σ
  hY : ∀ q < m, σ.A 0 q = Y q
  hR : ∀ q < m, σ.A 5 q = R q

theorem PCtx.of_frame {n d m : ℕ} {R Y : ℕ → ℕ} {σ τ : St 40 6} (h : PCtx n d m R Y σ)
    (fr : ∀ x : Fin 40, (x.val ≤ 4 ∨ 32 ≤ x.val) → τ.s x = σ.s x) (ha : τ.A = σ.A) : PCtx n d m R Y τ :=
  ⟨⟨(fr 0 (by decide)).trans h.ctx.h0, (fr 32 (by decide)).trans h.ctx.h32, (fr 33 (by decide)).trans h.ctx.h33,
    (fr 1 (by decide)).trans h.ctx.h1, (fr 2 (by decide)).trans h.ctx.h2, (fr 3 (by decide)).trans h.ctx.h3,
    (fr 4 (by decide)).trans h.ctx.h4⟩, fun q hq => by rw [ha]; exact h.hY q hq,
    fun q hq => by rw [ha]; exact h.hR q hq⟩

/-- The score of a position. -/
def gP (K : SetK) (n d m : ℕ) (Y : ℕ → ℕ) (q : ℕ) : ℚ := fv (scK K n d m (Y q))

/-- The position of the first maximum among the first `j` positions. -/
def bestP (K : SetK) (n d m : ℕ) (Y : ℕ → ℕ) (j : ℕ) : ℕ := (List.range j).foldl (amStep (gP K n d m Y)) 0

theorem bestP_succ (K : SetK) (n d m : ℕ) (Y : ℕ → ℕ) (j : ℕ) :
    bestP K n d m Y (j + 1) = amStep (gP K n d m Y) (bestP K n d m Y j) j := by
  unfold bestP; rw [List.range_succ, List.foldl_append]; rfl

theorem bestP_lt (K : SetK) (n d m : ℕ) (Y : ℕ → ℕ) (j : ℕ) (hj : 0 < j) : bestP K n d m Y j < j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [bestP_succ]; unfold amStep
    split_ifs
    · omega
    · rcases Nat.eq_zero_or_pos j with h | h
      · subst h; simp [bestP]
      · have := ih h; omega

/-- `y := Y[0]; (b₁, b₂) := score; U := R[0]`. -/
def amInit (K : SetK) : HS 40 6 :=
  .seq (.get 5 0 (.c 0)) (.seq (scB K) (.seq (.op 18 .add (.v 6) (.c 0)) (.seq (.op 19 .add (.v 7) (.c 0))
    (.get 25 5 (.c 0)))))

/-- Position `j`: its score, and a move on strict improvement. -/
def amBody (K : SetK) : HS 40 6 :=
  .seq (.get 5 0 (.v 26)) (.seq (scB K) (.seq (.op 15 .mul (.v 18) (.v 7)) (.seq (.op 16 .mul (.v 6) (.v 19))
    (.seq (.op 17 .lt (.v 15) (.v 16)) (.ite (.v 17) (.seq (.op 18 .add (.v 6) (.c 0))
      (.seq (.op 19 .add (.v 7) (.c 0)) (.get 25 5 (.v 26)))) .skip)))))

/-- **The scan**: `U` (variable `25`) is the vertex of the first maximal score. -/
def amB (K : SetK) : HS 40 6 := .seq (amInit K) (.loop 26 (.v 0) (amBody K))

/-- The scan's invariant at position `j`. -/
structure AInv (K : SetK) (n d m : ℕ) (R Y : ℕ → ℕ) (j : ℕ) (τ : St 40 6) : Prop where
  pc : PCtx n d m R Y τ
  h26 : τ.s 26 = j
  h25 : τ.s 25 = R (bestP K n d m Y j)
  h18 : τ.s 18 = (scK K n d m (Y (bestP K n d m Y j))).1
  h19 : τ.s 19 = (scK K n d m (Y (bestP K n d m Y j))).2

theorem SCtx.setS {n d m : ℕ} {σ : St 40 6} (h : SCtx n d m σ) (x : Fin 40) (hx : 4 < x.val ∧ x.val < 32) (v : ℤ) :
    SCtx n d m (HL.setS σ x v) := by
  have ne : ∀ y : Fin 40, (y.val ≤ 4 ∨ 32 ≤ y.val) → y ≠ x := fun y hy e => by rw [e] at hy; omega
  exact ⟨by rw [setS_s_ne _ (ne 0 (by decide))]; exact h.h0, by rw [setS_s_ne _ (ne 32 (by decide))]; exact h.h32,
    by rw [setS_s_ne _ (ne 33 (by decide))]; exact h.h33, by rw [setS_s_ne _ (ne 1 (by decide))]; exact h.h1,
    by rw [setS_s_ne _ (ne 2 (by decide))]; exact h.h2, by rw [setS_s_ne _ (ne 3 (by decide))]; exact h.h3,
    by rw [setS_s_ne _ (ne 4 (by decide))]; exact h.h4⟩

theorem PCtx.setS {n d m : ℕ} {R Y : ℕ → ℕ} {σ : St 40 6} (h : PCtx n d m R Y σ) (x : Fin 40)
    (hx : 4 < x.val ∧ x.val < 32) (v : ℤ) : PCtx n d m R Y (HL.setS σ x v) :=
  ⟨h.ctx.setS x hx v, fun q hq => by rw [setS_A]; exact h.hY q hq, fun q hq => by rw [setS_A]; exact h.hR q hq⟩

theorem PCtx.scB {n d m : ℕ} {R Y : ℕ → ℕ} (K : SetK) {σ : St 40 6} (h : PCtx n d m R Y σ) {y : ℕ}
    (hy : y ≤ m - 1) (h5 : σ.s 5 = y) : PCtx n d m R Y ((scB K).exec σ) := by
  obtain ⟨-, -, fr, ar⟩ := scB_exec K hy σ h.ctx h5
  exact h.of_frame (fun x hx => fr x (fun hw => by unfold scW at hw; omega)) ar

/-- The move. -/
def amIte : HS 40 6 :=
  .ite (.v 17) (.seq (.op 18 .add (.v 6) (.c 0)) (.seq (.op 19 .add (.v 7) (.c 0)) (.get 25 5 (.v 26)))) .skip

theorem amBody_eq (K : SetK) : amBody K = .seq (.get 5 0 (.v 26)) (.seq (scB K) (.seq (.op 15 .mul (.v 18) (.v 7))
    (.seq (.op 16 .mul (.v 6) (.v 19)) (.seq (.op 17 .lt (.v 15) (.v 16)) amIte)))) := rfl

theorem amIte_pos (σ : St 40 6) (h : σ.s 17 ≠ 0) :
    amIte.exec σ = HL.setS (HL.setS (HL.setS σ 18 (σ.s 6)) 19 (σ.s 7)) 25 (σ.A 5 (σ.s 26).toNat) := by
  simp (disch := decide) [amIte, h, setS_s_ne, Op.f]

theorem amIte_neg (σ : St 40 6) (h : σ.s 17 = 0) : amIte.exec σ = σ := by
  simp [amIte, h]

theorem amBody_exec (K : SetK) {n d m : ℕ} {R Y : ℕ → ℕ} (hYle : ∀ q < m, Y q ≤ m - 1)
    (hpos : ∀ q < m, 0 < (scK K n d m (Y q)).2) {j : ℕ} (hj : j < m) (τ : St 40 6) (h : AInv K n d m R Y j τ) :
    AInv K n d m R Y (j + 1) (HS.body 26 (amBody K) τ) := by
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
  have p2 : PCtx n d m R Y τ2 := p1.scB K (hYle j hj) (by rw [hτ1, setS_s_self])
  have k18 : τ2.s 18 = (scK K n d m (Y (bestP K n d m Y j))).1 := by
    rw [fr2 18 (by unfold scW; decide), hτ1, setS_s_ne _ (by decide), h.h18]
  have k19 : τ2.s 19 = (scK K n d m (Y (bestP K n d m Y j))).2 := by
    rw [fr2 19 (by unfold scW; decide), hτ1, setS_s_ne _ (by decide), h.h19]
  have k25 : τ2.s 25 = R (bestP K n d m Y j) := by
    rw [fr2 25 (by unfold scW; decide), hτ1, setS_s_ne _ (by decide), h.h25]
  have k26 : τ2.s 26 = j := by rw [fr2 26 (by unfold scW; decide), hτ1, setS_s_ne _ (by decide), h.h26]
  set b := scK K n d m (Y (bestP K n d m Y j)) with hbd
  set c := scK K n d m (Y j) with hcd
  have hlt : (b.1 * c.2 < c.1 * b.2) ↔ gP K n d m Y (bestP K n d m Y j) < gP K n d m Y j := by
    unfold gP; rw [fv_lt_iff (hpos _ hb) (hpos _ hj)]
  have hstep := bestP_succ K n d m Y j
  unfold amStep at hstep
  show AInv K n d m R Y (j + 1) (HL.setS ((amBody K).exec τ) 26 (((amBody K).exec τ).s 26 + 1))
  have eb : (amBody K).exec τ = amIte.exec
        (HL.setS (HL.setS (HL.setS τ2 15 ((b.1 : ℤ) * c.2)) 16 ((c.1 : ℤ) * b.2))
          17 (if (b.1 : ℤ) * c.2 < (c.1 : ℤ) * b.2 then 1 else 0)) := by
    show amIte.exec ((HS.op 17 .lt (.v 15) (.v 16)).exec ((HS.op 16 .mul (.v 6) (.v 19)).exec
      ((HS.op 15 .mul (.v 18) (.v 7)).exec ((scB K).exec ((HS.get 5 0 (.v 26)).exec τ))))) = _
    rw [e1, ← hτ2]
    simp (disch := decide) only [exec_op, Arg.eval_v, Op.f, setS_s_ne, setS_s_self, k18, k19, s6, s7]
  rw [eb]
  set σ3 := HL.setS (HL.setS (HL.setS τ2 15 ((b.1 : ℤ) * c.2)) 16 ((c.1 : ℤ) * b.2))
          17 (if (b.1 : ℤ) * c.2 < (c.1 : ℤ) * b.2 then 1 else 0) with hσ3
  have p3 : PCtx n d m R Y σ3 := (p2.setS 15 (by decide) _).setS 16 (by decide) _ |>.setS 17 (by decide) _
  have q6 : σ3.s 6 = c.1 := by rw [hσ3]; simp (disch := decide) only [setS_s_ne]; exact s6
  have q7 : σ3.s 7 = c.2 := by rw [hσ3]; simp (disch := decide) only [setS_s_ne]; exact s7
  have q18 : σ3.s 18 = b.1 := by rw [hσ3]; simp (disch := decide) only [setS_s_ne]; exact k18
  have q19 : σ3.s 19 = b.2 := by rw [hσ3]; simp (disch := decide) only [setS_s_ne]; exact k19
  have q25 : σ3.s 25 = R (bestP K n d m Y j) := by rw [hσ3]; simp (disch := decide) only [setS_s_ne]; exact k25
  have q26 : σ3.s 26 = j := by rw [hσ3]; simp (disch := decide) only [setS_s_ne]; exact k26
  have q17 : σ3.s 17 = (if (b.1 : ℤ) * c.2 < (c.1 : ℤ) * b.2 then 1 else 0) := by rw [hσ3, setS_s_self]
  by_cases hc : b.1 * c.2 < c.1 * b.2
  · have hc' : (b.1 : ℤ) * c.2 < (c.1 : ℤ) * b.2 := by exact_mod_cast hc
    rw [if_pos (hlt.1 hc)] at hstep
    rw [if_pos hc'] at q17
    rw [amIte_pos σ3 (by rw [q17]; norm_num), q6, q7, q26, Int.toNat_natCast, p3.hR j hj]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (((p3.setS 18 (by decide) _).setS 19 (by decide) _).setS 25 (by decide) _).setS 26 (by decide) _
    · rw [setS_s_self, setS_s_ne _ (by decide), setS_s_ne _ (by decide), setS_s_ne _ (by decide), q26]; push_cast; rfl
    · rw [setS_s_ne _ (by decide), setS_s_self, hstep]
    · rw [setS_s_ne _ (by decide), setS_s_ne _ (by decide), setS_s_ne _ (by decide), setS_s_self, hstep]
    · rw [setS_s_ne _ (by decide), setS_s_ne _ (by decide), setS_s_self, hstep]
  · have hc' : ¬ (b.1 : ℤ) * c.2 < (c.1 : ℤ) * b.2 := by exact_mod_cast hc
    rw [if_neg (fun e => hc (hlt.2 e))] at hstep
    rw [if_neg hc'] at q17
    rw [amIte_neg σ3 q17]
    refine ⟨p3.setS 26 (by decide) _, ?_, ?_, ?_, ?_⟩
    · rw [setS_s_self, q26]; push_cast; rfl
    · rw [setS_s_ne _ (by decide), q25, hstep]
    · rw [setS_s_ne _ (by decide), q18, hstep]
    · rw [setS_s_ne _ (by decide), q19, hstep]

theorem amInit_exec (K : SetK) {n d m : ℕ} {R Y : ℕ → ℕ} (hm : 0 < m) (hYle : ∀ q < m, Y q ≤ m - 1) (τ : St 40 6)
    (h : PCtx n d m R Y τ) : AInv K n d m R Y 0 (HL.setS ((amInit K).exec τ) 26 0) := by
  set τ1 := HL.setS τ 5 (Y 0 : ℤ) with hτ1
  have e1 : (HS.get 5 0 (.c 0) : HS 40 6).exec τ = τ1 := by
    simp only [exec_get, Arg.eval_c, Int.toNat_zero, h.hY 0 hm, hτ1]
  have p1 : PCtx n d m R Y τ1 := h.setS 5 (by decide) _
  obtain ⟨s6, s7, fr2, ar2⟩ := scB_exec K (hYle 0 hm) τ1 p1.ctx (by rw [hτ1, setS_s_self])
  have p2 : PCtx n d m R Y ((scB K).exec τ1) := p1.scB K (hYle 0 hm) (by rw [hτ1, setS_s_self])
  have e : (amInit K).exec τ = HL.setS (HL.setS (HL.setS ((scB K).exec τ1) 18 (((scB K).exec τ1).s 6)) 19
      (((scB K).exec τ1).s 7)) 25 (((scB K).exec τ1).A 5 0) := by
    show (HS.get 25 5 (.c 0)).exec ((HS.op 19 .add (.v 7) (.c 0)).exec ((HS.op 18 .add (.v 6) (.c 0)).exec
      ((scB K).exec ((HS.get 5 0 (.c 0)).exec τ)))) = _
    rw [e1]
    simp (disch := decide) [Op.f, setS_s_ne]
  rw [e]
  have b0 : bestP K n d m Y 0 = 0 := rfl
  refine ⟨(((p2.setS 18 (by decide) _).setS 19 (by decide) _).setS 25 (by decide) _).setS 26 (by decide) _,
    by rw [setS_s_self]; rfl, ?_, ?_, ?_⟩
  · rw [setS_s_ne _ (by decide), setS_s_self, b0, p2.hR 0 hm]
  · rw [setS_s_ne _ (by decide), setS_s_ne _ (by decide), setS_s_ne _ (by decide), setS_s_self, s6, b0]
  · rw [setS_s_ne _ (by decide), setS_s_ne _ (by decide), setS_s_self, s7, b0]

/-- **The scan's result.** -/
theorem amB_exec (K : SetK) {n d m : ℕ} {R Y : ℕ → ℕ} (hm : 0 < m) (hYle : ∀ q < m, Y q ≤ m - 1)
    (hpos : ∀ q < m, 0 < (scK K n d m (Y q)).2) (τ : St 40 6) (h : PCtx n d m R Y τ) :
    AInv K n d m R Y m ((amB K).exec τ) := by
  have h0 := amInit_exec K hm hYle τ h
  have hN : ((Arg.v 0 : Arg 40).eval (HL.setS ((amInit K).exec τ) 26 0).s).toNat = m := by
    rw [Arg.eval_v, h0.pc.ctx.h0]; simp
  have := loop_result 26 (.v 0) (amBody K) ((amInit K).exec τ) (AInv K n d m R Y) h0
    (fun j σ hj hI => amBody_exec K hYle hpos (by rw [hN] at hj; exact hj) σ hI)
  rw [hN] at this
  exact this

/-! ### The counts of near-severe vertices and of deviants -/

/-- Constants of the counts: `caP = 2 ε_d K_d P`, `A = ε_n K_d P + 2 ε_d c_K Q`, `AP = A P`, `AR = A R̄`,
`B = 2 K_n K_d P`, `C = c_K Q`, `ηP = η_n P`, `ηQ = 2 η_d Q`. -/
def cntPre (K : SetK) : HS 40 6 :=
  .seq (.op 18 .mul (.c (2 * K.ed * K.kd)) (.v 3)) (.seq (.op 19 .mul (.c (K.en * K.kd)) (.v 3))
    (.seq (.op 20 .mul (.c (2 * K.ed * K.cK)) (.v 1)) (.seq (.op 19 .add (.v 19) (.v 20))
      (.seq (.op 20 .mul (.v 19) (.v 4)) (.seq (.op 19 .mul (.v 19) (.v 3))
        (.seq (.op 24 .mul (.c (2 * K.kn * K.kd)) (.v 3)) (.seq (.op 27 .mul (.c K.cK) (.v 1))
          (.seq (.op 28 .mul (.c K.hn) (.v 3)) (.seq (.op 29 .mul (.c (2 * K.hd)) (.v 1))
            (.seq (.op 22 .add (.c 0) (.c 0)) (.op 23 .add (.c 0) (.c 0))))))))))))

/-- The values of the count constants. -/
def aK (K : SetK) (n d m : ℕ) : ℕ := K.en * K.kd * (d * (m - 1)) + 2 * K.ed * K.cK * (n - 1)

/-- Position `p` (variable `26`): near-severe and not `U` (variable `25`). -/
def cnt1 (K : SetK) : HS 40 6 :=
  .seq (.get 5 0 (.v 26)) (.seq (.get 21 5 (.v 26)) (.seq (.op 8 .mul (.v 5) (.v 1)) (.seq (.op 9 .mul (.v 8) (.v 18)) (.seq (.op 10 .lt (.v 9) (.v 19)) (.seq (.op 11 .mul (.v 8) (.c K.kd)) (.seq (.op 11 .add (.v 11) (.v 27)) (.seq (.op 11 .mul (.v 11) (.c K.kd)) (.seq (.op 12 .lt (.v 24) (.v 11)) (.seq (.op 13 .sub (.v 2) (.v 5)) (.seq (.op 13 .mul (.v 13) (.v 1)) (.seq (.op 13 .mul (.v 13) (.v 18)) (.seq (.op 14 .lt (.v 13) (.v 20)) (.seq (.op 15 .add (.v 10) (.v 12)) (.seq (.op 15 .add (.v 15) (.v 14)) (.seq (.op 15 .lt (.c 0) (.v 15)) (.seq (.op 16 .eq (.v 21) (.v 25)) (.seq (.op 16 .sub (.c 1) (.v 16)) (.seq (.op 17 .mul (.v 15) (.v 16)) (.op 22 .add (.v 22) (.v 17))))))))))))))))))))

/-- Position `p`: deviant. -/
def cnt2 (K : SetK) : HS 40 6 :=
  .seq (.op 9 .lt (.v 8) (.v 3)) (.seq (.ite (.v 9) (.op 10 .sub (.v 3) (.v 8)) (.op 10 .sub (.v 8) (.v 3)))
  (.seq (.op 10 .mul (.c K.hd) (.v 10)) (.seq (.op 10 .add (.v 10) (.v 29)) (.seq (.op 11 .lt (.v 28) (.v 10))
    (.op 23 .add (.v 23) (.v 11))))))

def cntBody (K : SetK) : HS 40 6 := .seq (cnt1 K) (cnt2 K)

/-- Near-severe as computed (the HL form of `FullParams.nsN`). -/
def nsK (K : SetK) (n d m y : ℕ) : Prop :=
  y * (n - 1) * (2 * K.ed * K.kd * (d * (m - 1))) < aK K n d m * (d * (m - 1)) ∨
    2 * K.kn * K.kd * (d * (m - 1)) < (y * (n - 1) * K.kd + K.cK * (n - 1)) * K.kd ∨
    (m - 1 - y) * (n - 1) * (2 * K.ed * K.kd * (d * (m - 1))) < aK K n d m * ((n - 1 - d) * (m - 1))

/-- Deviant as computed (the HL form of `devN η 2`). -/
def dvK (K : SetK) (n d m y : ℕ) : Prop :=
  K.hn * (d * (m - 1)) < K.hd * ((y * (n - 1) - d * (m - 1)) + (d * (m - 1) - y * (n - 1))) + 2 * K.hd * (n - 1)

instance (K : SetK) (n d m y : ℕ) : Decidable (nsK K n d m y) := by unfold nsK; infer_instance
instance (K : SetK) (n d m y : ℕ) : Decidable (dvK K n d m y) := by unfold dvK; infer_instance

/-- The count constants in place. -/
structure CK (K : SetK) (n d m : ℕ) (τ : St 40 6) : Prop where
  h18 : τ.s 18 = ((2 * K.ed * K.kd * (d * (m - 1)) : ℕ) : ℤ)
  h19 : τ.s 19 = ((aK K n d m * (d * (m - 1)) : ℕ) : ℤ)
  h20 : τ.s 20 = ((aK K n d m * ((n - 1 - d) * (m - 1)) : ℕ) : ℤ)
  h24 : τ.s 24 = ((2 * K.kn * K.kd * (d * (m - 1)) : ℕ) : ℤ)
  h27 : τ.s 27 = ((K.cK * (n - 1) : ℕ) : ℤ)
  h28 : τ.s 28 = ((K.hn * (d * (m - 1)) : ℕ) : ℤ)
  h29 : τ.s 29 = ((2 * K.hd * (n - 1) : ℕ) : ℤ)

theorem cnt1_exec (K : SetK) {n d m : ℕ} {R Y : ℕ → ℕ} {u j : ℕ} (hj : j < m) (hY : Y j ≤ m - 1) (τ : St 40 6)
    (h : PCtx n d m R Y τ) (hc : CK K n d m τ) (h26 : τ.s 26 = j) (h25 : τ.s 25 = u) :
    let τ' := (cnt1 K).exec τ
    τ'.s 22 = τ.s 22 + (if R j ≠ u ∧ nsK K n d m (Y j) then 1 else 0) ∧ τ'.s 8 = ((Y j * (n - 1) : ℕ) : ℤ) ∧
      (∀ x : Fin 40, x ≠ 5 → x ≠ 21 → x ≠ 22 → ¬ (8 ≤ x.val ∧ x.val ≤ 17) → τ'.s x = τ.s x) ∧ τ'.A = τ.A := by
  intro τ'
  have eM : (((m - 1 : ℕ) : ℤ) - (Y j : ℤ)) = ((m - 1 - Y j : ℕ) : ℤ) := by push_cast [Nat.cast_sub hY]; ring
  refine ⟨?_, ?_, fun x h5 h21 h22 hx => ?_, ?_⟩
  all_goals simp (disch := decide) only [τ', cnt1, exec_seq, exec_op, exec_get, Arg.eval_v, Arg.eval_c, Op.f,
    setS_s_self, setS_s_ne, setS_A, h.ctx.h1, h.ctx.h2, h.ctx.h3, h.ctx.h4, hc.h18, hc.h19, hc.h20, hc.h24, hc.h27,
    hc.h28, hc.h29, h26, h25, Int.toNat_natCast, h.hY j hj, h.hR j hj, eM]
  · congr 1
    unfold nsK aK SetK.cK
    by_cases e : R j = u
    · simp [e]
    · simp only [e, ne_eq, not_false_eq_true, true_and, Nat.cast_inj]
      push_cast
      norm_cast
      rw [mul_one]
      split_ifs <;> simp_all <;> omega
  · push_cast; ring
  · simp only [setS, Function.update_apply]
    repeat rw [if_neg (fun e => by subst e; first | exact h5 rfl | exact h21 rfl | exact h22 rfl | exact hx (by decide))]

theorem cnt2_exec (K : SetK) {n d m : ℕ} {y : ℕ} (τ : St 40 6) (h : SCtx n d m τ) (hc : CK K n d m τ)
    (h8 : τ.s 8 = ((y * (n - 1) : ℕ) : ℤ)) :
    let τ' := (cnt2 K).exec τ
    τ'.s 23 = τ.s 23 + (if dvK K n d m y then 1 else 0) ∧
      (∀ x : Fin 40, x ≠ 23 → ¬ (8 ≤ x.val ∧ x.val ≤ 17) → τ'.s x = τ.s x) ∧ τ'.A = τ.A := by
  intro τ'
  by_cases c : y * (n - 1) < d * (m - 1)
  · have c' : ((y * (n - 1) : ℕ) : ℤ) < ((d * (m - 1) : ℕ) : ℤ) := by exact_mod_cast c
    have e : (((d * (m - 1) : ℕ) : ℤ) - ((y * (n - 1) : ℕ) : ℤ)) =
        (((y * (n - 1) - d * (m - 1)) + (d * (m - 1) - y * (n - 1)) : ℕ) : ℤ) := by
      rw [Nat.sub_eq_zero_of_le c.le, zero_add, Nat.cast_sub c.le]
    refine ⟨?_, fun x h23 hx => ?_, ?_⟩
    all_goals simp (disch := decide) only [τ', cnt2, exec_seq, exec_op, exec_ite, Arg.eval_v, Arg.eval_c, Op.f,
      setS_s_self, setS_s_ne, setS_A, h.h3, hc.h28, hc.h29, h8, if_pos c', ne_eq, one_ne_zero, not_false_eq_true,
      if_true, e]
    · unfold dvK; push_cast; norm_cast
    · simp only [setS, Function.update_apply]
      repeat rw [if_neg (fun e => by subst e; first | exact h23 rfl | exact hx (by decide))]
  · have c' : ¬ ((y * (n - 1) : ℕ) : ℤ) < ((d * (m - 1) : ℕ) : ℤ) := by exact_mod_cast c
    have c2 : d * (m - 1) ≤ y * (n - 1) := by omega
    have e : (((y * (n - 1) : ℕ) : ℤ) - ((d * (m - 1) : ℕ) : ℤ)) =
        (((y * (n - 1) - d * (m - 1)) + (d * (m - 1) - y * (n - 1)) : ℕ) : ℤ) := by
      rw [Nat.sub_eq_zero_of_le c2, add_zero, Nat.cast_sub c2]
    refine ⟨?_, fun x h23 hx => ?_, ?_⟩
    all_goals simp (disch := decide) only [τ', cnt2, exec_seq, exec_op, exec_ite, Arg.eval_v, Arg.eval_c, Op.f,
      setS_s_self, setS_s_ne, setS_A, h.h3, hc.h28, hc.h29, h8, if_neg c', ne_eq, not_true_eq_false,
      if_false, e]
    · unfold dvK; push_cast; norm_cast
    · simp only [setS, Function.update_apply]
      repeat rw [if_neg (fun e => by subst e; first | exact h23 rfl | exact hx (by decide))]

/-- The count loop's invariant at position `j`. -/
structure CInv (K : SetK) (n d m : ℕ) (R Y : ℕ → ℕ) (u j : ℕ) (τ : St 40 6) : Prop where
  pc : PCtx n d m R Y τ
  ck : CK K n d m τ
  h26 : τ.s 26 = j
  h25 : τ.s 25 = u
  h22 : τ.s 22 = ((Finset.range j).filter fun p => R p ≠ u ∧ nsK K n d m (Y p)).card
  h23 : τ.s 23 = ((Finset.range j).filter fun p => dvK K n d m (Y p)).card

theorem CK.of_frame {K : SetK} {n d m : ℕ} {σ τ : St 40 6} (h : CK K n d m σ)
    (fr : ∀ x : Fin 40, x ∈ ({18, 19, 20, 24, 27, 28, 29} : Finset (Fin 40)) → τ.s x = σ.s x) : CK K n d m τ :=
  ⟨(fr 18 (by decide)).trans h.h18, (fr 19 (by decide)).trans h.h19, (fr 20 (by decide)).trans h.h20,
    (fr 24 (by decide)).trans h.h24, (fr 27 (by decide)).trans h.h27, (fr 28 (by decide)).trans h.h28,
    (fr 29 (by decide)).trans h.h29⟩

theorem filter_range_succ_card (P : ℕ → Prop) [DecidablePred P] (j : ℕ) :
    ((Finset.range (j + 1)).filter P).card = ((Finset.range j).filter P).card + (if P j then 1 else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem cntBody_exec (K : SetK) {n d m : ℕ} {R Y : ℕ → ℕ} {u : ℕ} (hYle : ∀ q < m, Y q ≤ m - 1) {j : ℕ}
    (hj : j < m) (τ : St 40 6) (h : CInv K n d m R Y u j τ) :
    CInv K n d m R Y u (j + 1) (HS.body 26 (cntBody K) τ) := by
  obtain ⟨e22, e8, fr1, ar1⟩ := cnt1_exec K hj (hYle j hj) τ h.pc h.ck h.h26 h.h25
  set τ1 := (cnt1 K).exec τ with hτ1
  have fr1' : ∀ x : Fin 40, (x.val ≤ 4 ∨ (18 ≤ x.val ∧ x.val ≤ 20) ∨ (23 ≤ x.val)) → τ1.s x = τ.s x :=
    fun x hx => fr1 x (fun e => by rw [e] at hx; simp at hx) (fun e => by rw [e] at hx; simp at hx)
      (fun e => by rw [e] at hx; simp at hx) (fun e => by omega)
  have p1 : PCtx n d m R Y τ1 := h.pc.of_frame (fun x hx => fr1' x (by omega)) ar1
  have k1 : CK K n d m τ1 := h.ck.of_frame (fun x hx => fr1' x (by fin_cases hx <;> simp))
  obtain ⟨e23, fr2, ar2⟩ := cnt2_exec K (y := Y j) τ1 p1.ctx k1 e8
  set τ2 := (cnt2 K).exec τ1 with hτ2
  have eb : (cntBody K).exec τ = τ2 := rfl
  have fr2' : ∀ x : Fin 40, (x.val ≤ 4 ∨ (18 ≤ x.val ∧ x.val ≤ 22) ∨ (24 ≤ x.val)) → τ2.s x = τ1.s x :=
    fun x hx => fr2 x (fun e => by rw [e] at hx; simp at hx) (fun e => by omega)
  show CInv K n d m R Y u (j + 1) (HL.setS ((cntBody K).exec τ) 26 (((cntBody K).exec τ).s 26 + 1))
  rw [eb]
  have q26 : τ2.s 26 = j := by rw [fr2' 26 (by decide), fr1' 26 (by decide), h.h26]
  refine ⟨(p1.of_frame (fun x hx => fr2' x (by omega)) ar2).setS 26 (by decide) _,
    (k1.of_frame (fun x hx => fr2' x (by fin_cases hx <;> simp))).of_frame
      (fun x hx => setS_s_ne _ (fun e => by rw [e] at hx; simp at hx) _), ?_, ?_, ?_, ?_⟩
  · rw [setS_s_self, q26]; push_cast; rfl
  · rw [setS_s_ne _ (by decide), fr2' 25 (by decide), fr1' 25 (by decide), h.h25]
  · rw [setS_s_ne _ (by decide), fr2' 22 (by decide), e22, h.h22, filter_range_succ_card]
    split_ifs <;> push_cast <;> ring
  · rw [setS_s_ne _ (by decide), e23, fr1' 23 (by decide), h.h23, filter_range_succ_card]
    split_ifs <;> push_cast <;> ring

/-- **The counts.** -/
def cntB (K : SetK) : HS 40 6 := .seq (cntPre K) (.loop 26 (.v 0) (cntBody K))

theorem cntPre_exec (K : SetK) {n d m : ℕ} {R Y : ℕ → ℕ} {u : ℕ} (τ : St 40 6) (h : PCtx n d m R Y τ)
    (h25 : τ.s 25 = u) : CInv K n d m R Y u 0 (HL.setS ((cntPre K).exec τ) 26 0) := by
  have fr : ∀ x : Fin 40, x ∉ ({18, 19, 20, 22, 23, 24, 27, 28, 29} : Finset (Fin 40)) →
      ((cntPre K).exec τ).s x = τ.s x := fun x hx => by
    simp only [cntPre, exec_seq, exec_op, setS, Function.update_apply]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [hx]
  have ar : ((cntPre K).exec τ).A = τ.A := by simp [cntPre]
  refine ⟨(h.of_frame (fun x hx => fr x (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> rw [e] at hx <;> simp at hx)) ar).setS 26
      (by decide) _, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [setS_s_self]; rfl, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [cntPre, exec_seq, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS_s_self,
    setS_s_ne, h.ctx.h1, h.ctx.h3, h.ctx.h4, h25]
  all_goals first | (unfold aK SetK.cK; push_cast; ring1) | simp

theorem cntB_exec (K : SetK) {n d m : ℕ} {R Y : ℕ → ℕ} {u : ℕ} (hYle : ∀ q < m, Y q ≤ m - 1) (τ : St 40 6)
    (h : PCtx n d m R Y τ) (h25 : τ.s 25 = u) : CInv K n d m R Y u m ((cntB K).exec τ) := by
  have h0 := cntPre_exec K τ h h25
  have hN : ((Arg.v 0 : Arg 40).eval (HL.setS ((cntPre K).exec τ) 26 0).s).toNat = m := by
    rw [Arg.eval_v, h0.pc.ctx.h0]; simp
  have := loop_result 26 (.v 0) (cntBody K) ((cntPre K).exec τ) (CInv K n d m R Y u) h0
    (fun j σ hj hI => cntBody_exec K hYle (by rw [hN] at hj; exact hj) σ hI)
  rw [hN] at this
  exact this

/-! ### `mayFB` and the envelope's exponent -/

/-- `s₃₀ = c₁`, `s₃₉ = mayFB`, `s₃₁ = ⌈C_env D⌉`. -/
def mfB (K : SetK) : HS 40 6 :=
  .seq (.op 30 .sub (.v 0) (.c 2)) (.seq (.op 30 .mul (.v 33) (.v 30)) (.seq (.op 30 .mul (.v 30) (.v 30)) (.seq (.op 30 .mul (.v 30) (.c ((K.csd : ℤ) ^ 2))) (.seq (.op 31 .mul (.v 1) (.v 1)) (.seq (.op 31 .mul (.v 31) (.v 2)) (.seq (.op 31 .mul (.v 31) (.c ((K.csn : ℤ) ^ 2))) (.seq (.op 30 .lt (.v 30) (.v 31)) (.seq (.op 31 .mul (.c K.dn) (.v 2)) (.seq (.op 38 .mul (.c K.dd) (.v 23)) (.seq (.op 31 .lt (.v 38) (.v 31)) (.seq (.op 31 .sub (.c 1) (.v 31)) (.seq (.op 39 .lt (.c 0) (.v 22)) (.seq (.op 39 .add (.v 39) (.v 31)) (.seq (.op 39 .lt (.c 0) (.v 39)) (.seq (.op 39 .mul (.v 39) (.v 30)) (.seq (.op 31 .mul (.c K.cen) (.v 3)) (.seq (.op 38 .mul (.c K.ced) (.v 1)) (.seq (.op 31 .add (.v 31) (.v 38)) (.seq (.op 31 .sub (.v 31) (.c 1)) (.op 31 .div (.v 31) (.v 38)))))))))))))))))))))

/-- The first clause as computed. -/
def c1K (K : SetK) (n d m : ℕ) : Prop :=
  d * (m - 2) * (d * (m - 2)) * K.csd ^ 2 < (n - 1) * (n - 1) * (m - 1) * K.csn ^ 2

instance (K : SetK) (n d m : ℕ) : Decidable (c1K K n d m) := by unfold c1K; infer_instance

/-- `mayFB` as computed, from the counts. -/
def mayK (K : SetK) (n d m ns dv : ℕ) : Prop := c1K K n d m ∧ (0 < ns ∨ K.dn * (m - 1) ≤ K.dd * dv)

instance (K : SetK) (n d m ns dv : ℕ) : Decidable (mayK K n d m ns dv) := by unfold mayK; infer_instance

/-- The exponent as computed. -/
def kK (K : SetK) (n d m : ℕ) : ℕ := (K.cen * (d * (m - 1)) + K.ced * (n - 1) - 1) / (K.ced * (n - 1))

theorem mfB_exec (K : SetK) {n d m : ℕ} (hm : 2 ≤ m) (hQ : 0 < n - 1) (hced : 0 < K.ced) {ns dv : ℕ}
    (τ : St 40 6) (h : SCtx n d m τ) (h22 : τ.s 22 = ns) (h23 : τ.s 23 = dv) :
    let τ' := (mfB K).exec τ
    τ'.s 39 = (if mayK K n d m ns dv then 1 else 0) ∧ τ'.s 31 = kK K n d m ∧
      (∀ x : Fin 40, x ∉ ({30, 31, 38, 39} : Finset (Fin 40)) → τ'.s x = τ.s x) ∧ τ'.A = τ.A := by
  intro τ'
  have e2 : ((m : ℤ) - 2) = ((m - 2 : ℕ) : ℤ) := by push_cast [Nat.cast_sub hm]; ring
  have hpos : 0 < K.ced * (n - 1) := Nat.mul_pos hced hQ
  have hk1 : 1 ≤ K.cen * (d * (m - 1)) + K.ced * (n - 1) := by omega
  have ek : ((K.cen : ℤ) * ((d * (m - 1) : ℕ) : ℤ) + (K.ced : ℤ) * ((n - 1 : ℕ) : ℤ) - 1) /
      ((K.ced : ℤ) * ((n - 1 : ℕ) : ℤ)) = ((kK K n d m : ℕ) : ℤ) := by
    unfold kK
    rw [show ((K.cen : ℤ) * ((d * (m - 1) : ℕ) : ℤ) + (K.ced : ℤ) * ((n - 1 : ℕ) : ℤ) - 1) =
      (((K.cen * (d * (m - 1)) + K.ced * (n - 1) - 1 : ℕ) : ℤ)) by push_cast [Nat.cast_sub hk1]; ring,
      show (K.ced : ℤ) * ((n - 1 : ℕ) : ℤ) = ((K.ced * (n - 1) : ℕ) : ℤ) by push_cast; ring]
    norm_cast
  refine ⟨?_, ?_, fun x hx => ?_, ?_⟩
  all_goals simp (disch := decide) only [τ', mfB, exec_seq, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS_s_self,
    setS_s_ne, setS_A, h.h0, h.h1, h.h2, h.h3, h.h33, h22, h23, e2]
  · unfold mayK c1K
    push_cast
    split_ifs with c1 c2 c3 c4 c5 <;> norm_cast at * <;> simp_all <;> omega
  · exact ek
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp only [setS, Function.update_apply]
    simp [hx]

/-! ### The envelope as a reduced fraction -/

/-- `T := 3^k` if `mayFB`, else `1`. -/
def tB : HS 40 6 :=
  .seq (.op 38 .add (.c 1) (.c 0)) (.ite (.v 39) (.loop 26 (.v 31) (.op 38 .mul (.v 38) (.c 3))) .skip)

theorem tB_exec (τ : St 40 6) {k : ℕ} {b : Prop} [Decidable b] (h39 : τ.s 39 = (if b then 1 else 0))
    (h31 : τ.s 31 = k) :
    (tB.exec τ).s 38 = ((if b then 3 ^ k else 1 : ℕ) : ℤ) ∧
      (∀ x : Fin 40, x ≠ 38 → x ≠ 26 → (tB.exec τ).s x = τ.s x) ∧ (tB.exec τ).A = τ.A := by
  set τ1 := HL.setS τ 38 1 with hτ1
  have e1 : (HS.op 38 .add (.c 1) (.c 0) : HS 40 6).exec τ = τ1 := by simp [τ1, Op.f]
  by_cases hb : b
  · rw [if_pos hb] at h39
    have q39 : τ1.s 39 = 1 := by rw [hτ1, setS_s_ne _ (by decide), h39]
    have e2 : tB.exec τ = (HS.loop 26 (.v 31) (.op 38 .mul (.v 38) (.c 3))).exec τ1 := by
      show (HS.ite _ _ _).exec ((HS.op 38 .add (.c 1) (.c 0)).exec τ) = _
      rw [e1]; simp [q39]
    have hN : ((Arg.v 31 : Arg 40).eval (HL.setS τ1 26 0).s).toNat = k := by
      rw [Arg.eval_v, setS_s_ne _ (by decide), hτ1, setS_s_ne _ (by decide), h31]; simp
    have := loop_result 26 (.v 31) (.op 38 .mul (.v 38) (.c 3)) τ1
      (fun i σ => σ.s 38 = ((3 ^ i : ℕ) : ℤ) ∧ (∀ x : Fin 40, x ≠ 38 → x ≠ 26 → σ.s x = τ.s x) ∧ σ.A = τ.A)
      ⟨by rw [setS_s_ne _ (by decide), hτ1, setS_s_self]; simp,
        fun x h1 h2 => by rw [setS_s_ne _ h2, hτ1, setS_s_ne _ h1], by simp [hτ1]⟩
      (fun i σ _ hI => ⟨by
          show (HL.setS ((HS.op 38 .mul (.v 38) (.c 3)).exec σ) 26 _).s 38 = _
          rw [setS_s_ne _ (by decide)]; simp [Op.f, hI.1, pow_succ],
        fun x h1 h2 => by
          show (HL.setS ((HS.op 38 .mul (.v 38) (.c 3)).exec σ) 26 _).s x = _
          rw [setS_s_ne _ h2]; simp only [exec_op]; rw [setS_s_ne _ h1, hI.2.1 x h1 h2],
        by show (HL.setS ((HS.op 38 .mul (.v 38) (.c 3)).exec σ) 26 _).A = _; simp [hI.2.2]⟩)
    rw [hN] at this
    rw [e2, if_pos hb]
    exact this
  · rw [if_neg hb] at h39
    have q39 : τ1.s 39 = 0 := by rw [hτ1, setS_s_ne _ (by decide), h39]
    have e2 : tB.exec τ = τ1 := by
      show (HS.ite _ _ _).exec ((HS.op 38 .add (.c 1) (.c 0)).exec τ) = _
      rw [e1]; simp [q39]
    rw [e2, if_neg hb]
    exact ⟨by rw [hτ1, setS_s_self]; simp, fun x h1 _ => by rw [hτ1, setS_s_ne _ h1], by simp [hτ1]⟩

/-- One step of Euclid's algorithm on `(a, b)` in variables `9, 10`. -/
def eucBody : HS 40 6 :=
  .ite (.v 10) (.seq (.op 11 .mod (.v 9) (.v 10)) (.seq (.op 9 .add (.v 10) (.c 0)) (.op 10 .add (.v 11) (.c 0))))
    .skip

/-- `g := gcd(B_n T, B_d)` into variable `9`. -/
def gcdB (K : SetK) : HS 40 6 :=
  .seq (.op 9 .mul (.c K.bn) (.v 38)) (.seq (.op 10 .add (.c K.bd) (.c 0)) (.loop 26 (.c (K.bd + 2)) eucBody))

theorem gcdB_exec (K : SetK) (τ : St 40 6) {T : ℕ} (h38 : τ.s 38 = T) :
    ((gcdB K).exec τ).s 9 = (Nat.gcd (K.bn * T) K.bd : ℤ) ∧
      (∀ x : Fin 40, x ∉ ({9, 10, 11, 26} : Finset (Fin 40)) → ((gcdB K).exec τ).s x = τ.s x) ∧
      ((gcdB K).exec τ).A = τ.A := by
  set g0 := Nat.gcd (K.bn * T) K.bd
  set τ1 := HL.setS (HL.setS τ 9 ((K.bn * T : ℕ) : ℤ)) 10 (K.bd : ℤ) with hτ1
  have e1 : (HS.seq (.op 9 .mul (.c K.bn) (.v 38)) (.op 10 .add (.c K.bd) (.c 0)) : HS 40 6).exec τ = τ1 := by
    simp [τ1, Op.f, h38]
  let I : ℕ → St 40 6 → Prop := fun t σ => (∃ a b : ℕ, σ.s 9 = a ∧ σ.s 10 = b ∧ Nat.gcd a b = g0 ∧
      (b = 0 ∨ b + t ≤ K.bd + 1)) ∧ (∀ x : Fin 40, x ∉ ({9, 10, 11, 26} : Finset (Fin 40)) → σ.s x = τ.s x) ∧
      σ.A = τ.A
  have h0 : I 0 (HL.setS τ1 26 0) := by
    refine ⟨⟨K.bn * T, K.bd, ?_, ?_, rfl, Or.inr (by omega)⟩, fun x hx => ?_, by simp [hτ1]⟩
    · rw [setS_s_ne _ (by decide), hτ1, setS_s_ne _ (by decide), setS_s_self]
    · rw [setS_s_ne _ (by decide), hτ1, setS_s_self]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [setS_s_ne _ hx.2.2.2, hτ1, setS_s_ne _ hx.2.1, setS_s_ne _ hx.1]
  have hstep : ∀ t σ, t < K.bd + 2 → I t σ → I (t + 1) (HS.body 26 eucBody σ) := by
    rintro t σ - ⟨⟨a, b, ha, hb, hg, hbt⟩, fr, ar⟩
    show I (t + 1) (HL.setS (eucBody.exec σ) 26 _)
    by_cases b0 : b = 0
    · have e : eucBody.exec σ = σ := by simp [eucBody, hb, b0]
      rw [e]
      exact ⟨⟨a, b, by rw [setS_s_ne _ (by decide), ha], by rw [setS_s_ne _ (by decide), hb], hg, Or.inl b0⟩,
        fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          rw [setS_s_ne _ hx.2.2.2, fr x (by simp [hx])], by simp [ar]⟩
    · have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast b0
      have e : eucBody.exec σ = HL.setS (HL.setS (HL.setS σ 11 ((a % b : ℕ) : ℤ)) 9 (b : ℤ)) 10 ((a % b : ℕ) : ℤ) := by
        simp (disch := decide) [eucBody, hb, b0, ha, Op.f, setS_s_ne]
      rw [e]
      refine ⟨⟨b, a % b, ?_, ?_, ?_, Or.inr ?_⟩, fun x hx => ?_, by simp [ar]⟩
      · rw [setS_s_ne _ (by decide), setS_s_ne _ (by decide), setS_s_self]
      · rw [setS_s_ne _ (by decide), setS_s_self]
      · rw [← hg, Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
      · have := Nat.mod_lt a (Nat.pos_of_ne_zero b0); rcases hbt with h | h <;> omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        rw [setS_s_ne _ hx.2.2.2, setS_s_ne _ hx.2.1, setS_s_ne _ hx.1, setS_s_ne _ hx.2.2.1, fr x (by simp [hx])]
  have hN : ((Arg.c (K.bd + 2 : ℤ) : Arg 40).eval (HL.setS τ1 26 0).s).toNat = K.bd + 2 := by
    have : ((K.bd : ℤ) + 2) = ((K.bd + 2 : ℕ) : ℤ) := by push_cast; rfl
    simp only [Arg.eval_c]; rw [this, Int.toNat_natCast]
  have := loop_result 26 (.c (K.bd + 2 : ℤ)) eucBody τ1 I h0 (fun t σ ht hI => hstep t σ (by rw [hN] at ht; exact ht) hI)
  rw [hN] at this
  obtain ⟨⟨a, b, ha, hb, hg, hbt⟩, fr, ar⟩ := this
  have b0 : b = 0 := by rcases hbt with h | h <;> omega
  subst b0
  have ef : (gcdB K).exec τ = (HS.loop 26 (.c (K.bd + 2 : ℤ)) eucBody).exec τ1 := by
    show (HS.loop _ _ _).exec ((HS.op 10 .add (.c K.bd) (.c 0)).exec ((HS.op 9 .mul (.c K.bn) (.v 38)).exec τ)) = _
    rw [← e1]; rfl
  rw [ef]
  refine ⟨by rw [ha, ← hg, Nat.gcd_zero_right], fr, ar⟩

/-! ### The outputs -/

/-- `B_n T / g, B_d / g, 2 m²` into variables `12, 13, 14`. -/
def outB (K : SetK) : HS 40 6 :=
  .seq (.op 12 .mul (.c K.bn) (.v 38)) (.seq (.op 12 .div (.v 12) (.v 9)) (.seq (.op 13 .add (.c K.bd) (.c 0))
    (.seq (.op 13 .div (.v 13) (.v 9)) (.seq (.op 14 .mul (.v 0) (.v 0)) (.op 14 .mul (.c 2) (.v 14))))))

theorem outB_exec (K : SetK) (τ : St 40 6) {T g m : ℕ} (h38 : τ.s 38 = T) (h9 : τ.s 9 = g) (h0 : τ.s 0 = m) :
    ((outB K).exec τ).s 12 = ((K.bn * T / g : ℕ) : ℤ) ∧ ((outB K).exec τ).s 13 = ((K.bd / g : ℕ) : ℤ) ∧
      ((outB K).exec τ).s 14 = ((2 * m * m : ℕ) : ℤ) ∧
      (∀ x : Fin 40, x ∉ ({12, 13, 14} : Finset (Fin 40)) → ((outB K).exec τ).s x = τ.s x) ∧
      ((outB K).exec τ).A = τ.A := by
  refine ⟨?_, ?_, ?_, fun x hx => ?_, ?_⟩
  all_goals simp (disch := decide) only [outB, exec_seq, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS_s_self,
    setS_s_ne, setS_A, h38, h9, h0, add_zero]
  · push_cast; rfl
  · push_cast; rfl
  · push_cast; ring
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp only [setS, Function.update_apply, hx.1, hx.2.1, hx.2.2, if_false]

/-! ### The exposed vertex -/

/-- `U :=` the first maximum's vertex at OUT-OF-BAND nodes (type code `4` in variable `37`), else `R[0]`. -/
def uB (K : SetK) : HS 40 6 := .seq (.op 21 .eq (.v 37) (.c 4)) (.ite (.v 21) (amB K) (.get 25 5 (.c 0)))

theorem uB_exec (K : SetK) {n d m t : ℕ} {R Y : ℕ → ℕ} (hm : 0 < m) (hYle : ∀ q < m, Y q ≤ m - 1)
    (hpos : t = 4 → ∀ q < m, 0 < (scK K n d m (Y q)).2) (τ : St 40 6) (h : PCtx n d m R Y τ) (h37 : τ.s 37 = t) :
    ((uB K).exec τ).s 25 = (if t = 4 then R (bestP K n d m Y m) else R 0) ∧ PCtx n d m R Y ((uB K).exec τ) := by
  set τ1 := HL.setS τ 21 (if (t : ℤ) = 4 then 1 else 0) with hτ1
  have e1 : (HS.op 21 .eq (.v 37) (.c 4) : HS 40 6).exec τ = τ1 := by simp [τ1, Op.f, h37]
  have p1 : PCtx n d m R Y τ1 := h.setS 21 (by decide) _
  have q21 : τ1.s 21 = (if (t : ℤ) = 4 then 1 else 0) := by rw [hτ1, setS_s_self]
  have ee : (uB K).exec τ = (HS.ite (.v 21) (amB K) (.get 25 5 (.c 0))).exec τ1 := by
    show (HS.ite _ _ _).exec ((HS.op 21 .eq (.v 37) (.c 4)).exec τ) = _
    rw [e1]
  rw [ee]
  by_cases ht : t = 4
  · have ht' : (t : ℤ) = 4 := by rw [ht]; rfl
    rw [if_pos ht'] at q21
    rw [exec_ite, if_pos (by rw [Arg.eval_v, q21]; norm_num), if_pos ht]
    have := amB_exec K hm hYle (hpos ht) τ1 p1
    exact ⟨this.h25, this.pc⟩
  · have ht' : ¬ (t : ℤ) = 4 := by exact_mod_cast ht
    rw [if_neg ht'] at q21
    rw [exec_ite, if_neg (by rw [Arg.eval_v, q21]; norm_num), if_neg ht]
    simp only [exec_get, Arg.eval_c, Int.toNat_zero]
    refine ⟨by rw [setS_s_self, p1.hR 0 hm], p1.setS 25 (by decide) _⟩

/-! ### The setup program -/

/-- **The setup program**: parse; `U`; counts; `mayFB` and `k`; `T`; `g`; outputs. -/
def setP (K : SetK) : HS 40 6 :=
  .seq resB (.seq degB (.seq aB (.seq (uB K) (.seq (cntB K) (.seq (mfB K) (.seq tB (.seq (gcdB K) (outB K))))))))

section SetMath

variable (K : SetK) (n d E A t : ℕ)

/-- The number of residual vertices. -/
def mS : ℕ := (resL E n).length
/-- The residual degree at position `q`. -/
def yS (q : ℕ) : ℕ := rdY n d E A (resR E n q)
/-- The exposed vertex as computed. -/
def uS : ℕ := if t = 4 then resR E n (bestP K n d (mS n E) (yS n d E A) (mS n E)) else resR E n 0
/-- The near-severe count (other than `U`) and the deviant count. -/
def nsS : ℕ := ((Finset.range (mS n E)).filter fun p => resR E n p ≠ uS K n d E A t ∧
  nsK K n d (mS n E) (yS n d E A p)).card
def dvS : ℕ := ((Finset.range (mS n E)).filter fun p => dvK K n d (mS n E) (yS n d E A p)).card
/-- The envelope's power `T`. -/
def tS : ℕ := if mayK K n d (mS n E) (nsS K n d E A t) (dvS K n d E A) then 3 ^ kK K n d (mS n E) else 1
/-- The reduced fraction's divisor. -/
def gS : ℕ := Nat.gcd (K.bn * tS K n d E A t) K.bd

end SetMath

/-- The setup's input. -/
structure SIn (n d E A t : ℕ) (τ : St 40 6) : Prop where
  pin : PIn n d E A 0 τ
  h37 : τ.s 37 = t

/-- **The setup program's result.** -/
theorem setP_exec (K : SetK) {n d E A t : ℕ} (hm2 : 2 ≤ mS n E) (hQ : 0 < n - 1) (hd : d ≤ n - 1)
    (hced : 0 < K.ced) (hYle : ∀ q < mS n E, yS n d E A q ≤ mS n E - 1)
    (hpos : t = 4 → ∀ q < mS n E, 0 < (scK K n d (mS n E) (yS n d E A q)).2) (τ : St 40 6) (h : SIn n d E A t τ) :
    ((setP K).exec τ).s 25 = uS K n d E A t ∧
      ((setP K).exec τ).s 12 = ((K.bn * tS K n d E A t / gS K n d E A t : ℕ) : ℤ) ∧
      ((setP K).exec τ).s 13 = ((K.bd / gS K n d E A t : ℕ) : ℤ) ∧
      ((setP K).exec τ).s 14 = ((2 * mS n E * mS n E : ℕ) : ℤ) := by
  set m := mS n E with hmdef
  obtain ⟨h1, h10, h15⟩ := resB_exec τ h.pin
  obtain ⟨h2, h20, h25, h2y⟩ := degB_exec _ h1 h10 h15
  set τ2 := degB.exec (resB.exec τ) with hτ2
  have q37 : τ2.s 37 = t := by
    rw [hτ2, exec_s_frame 37 degB _ (by decide), exec_s_frame 37 resB _ (by decide), h.h37]
  obtain ⟨c3, fr3, ar3⟩ := aB_exec (n := n) (d := d) (m := m) (by omega) (by omega) hd τ2 h20 h2.hn h2.hd
  set τ3 := aB.exec τ2 with hτ3
  have p3 : PCtx n d m (resR E n) (yS n d E A) τ3 :=
    ⟨c3, fun q hq => by rw [ar3]; exact h2y q hq, fun q hq => by rw [ar3, h25 q hq, resR_eq hq]⟩
  have q37' : τ3.s 37 = t := by rw [fr3 37 (by decide), q37]
  have hYle' : ∀ q < m, yS n d E A q ≤ m - 1 := hYle
  obtain ⟨u4, p4⟩ := uB_exec K (by omega) hYle' hpos τ3 p3 q37'
  set τ4 := (uB K).exec τ3 with hτ4
  have I5 := cntB_exec K hYle' τ4 p4 u4
  set τ5 := (cntB K).exec τ4 with hτ5
  obtain ⟨m39, m31, fr6, ar6⟩ := mfB_exec K (n := n) (d := d) (m := m) hm2 hQ hced τ5 I5.pc.ctx I5.h22 I5.h23
  set τ6 := (mfB K).exec τ5 with hτ6
  obtain ⟨t38, fr7, ar7⟩ := tB_exec τ6 m39 m31
  set τ7 := tB.exec τ6 with hτ7
  obtain ⟨g9, fr8, ar8⟩ := gcdB_exec K τ7 t38
  set τ8 := (gcdB K).exec τ7 with hτ8
  have q0 : τ8.s 0 = m := by
    rw [fr8 0 (by decide), fr7 0 (by decide) (by decide), fr6 0 (by decide), I5.pc.ctx.h0]
  have q38 : τ8.s 38 = ((if mayK K n d m (nsS K n d E A t) (dvS K n d E A) then 3 ^ kK K n d m else 1 : ℕ) : ℤ) := by
    rw [fr8 38 (by decide), t38]; rfl
  obtain ⟨o12, o13, o14, fr9, -⟩ := outB_exec K τ8 q38 g9 q0
  have ee : (setP K).exec τ = (outB K).exec τ8 := rfl
  rw [ee]
  refine ⟨?_, o12, o13, o14⟩
  rw [fr9 25 (by decide), fr8 25 (by decide), fr7 25 (by decide) (by decide), fr6 25 (by decide), I5.h25]
  rfl

end HL

end RM

end RegularSampling
