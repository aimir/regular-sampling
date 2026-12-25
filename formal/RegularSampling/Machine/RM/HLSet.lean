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

end HL

end RM

end RegularSampling
