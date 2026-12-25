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

end HL

end RM

end RegularSampling
