/-
  Certified numerics on the machine: the fixed-point exponential `expFix` as an HL program.

  Variables `z, P = 2^Q, N, T, S, i, t`: `T := P; S := 0; for i < N: S += T; T := T z / (P (i + 1))`. The program
  computes `S = expFix Q z N` and `T = expT Q z N` (`expP_exec`), is safe at any offset above
  `2^Q (z + 1)^N (N + 1)` (`expP_safe`), and takes `O(N)` operations (`expP_steps`).
-/
import RegularSampling.Machine.RM.HLLib
import RegularSampling.Analysis.FixExp

namespace RegularSampling

namespace RM

namespace HL

open Num

/-- The loop body. -/
def expBody : HS 7 0 :=
  .seq (.op 4 .add (.v 4) (.v 3)) (.seq (.op 6 .add (.v 5) (.c 1))
    (.seq (.op 6 .mul (.v 1) (.v 6)) (.seq (.op 3 .mul (.v 3) (.v 0)) (.op 3 .div (.v 3) (.v 6)))))

/-- `expFix` in HL. -/
def expP : HS 7 0 :=
  .seq (.op 3 .add (.v 1) (.c 0)) (.seq (.op 4 .add (.c 0) (.c 0)) (.loop 5 (.v 2) expBody))

/-- The loop invariant at iteration `j`. -/
def expInv (Q z N : ℕ) (j : ℕ) (τ : St 7 0) : Prop :=
  τ.s 0 = z ∧ τ.s 1 = 2 ^ Q ∧ τ.s 2 = N ∧ τ.s 5 = j ∧ τ.s 3 = expT Q z j ∧ τ.s 4 = ∑ i ∈ Finset.range j, (expT Q z i : ℤ)

theorem expT_succ' (Q z i : ℕ) : expT Q z (i + 1) = expT Q z i * z / (2 ^ Q * (i + 1)) := rfl

theorem expBody_exec {Q z N j : ℕ} {τ : St 7 0} (h : expInv Q z N j τ) :
    expInv Q z N (j + 1) (HS.body 5 expBody τ) := by
  obtain ⟨h0, h1, h2, h5, h3, h4⟩ := h
  unfold HS.body expBody
  simp only [exec_seq, exec_op, Arg.eval_v, Arg.eval_c, Op.f]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [setS, Function.update_apply, h0, h1, h2, h3, h4, h5]
  · rw [expT_succ']
    push_cast
    rfl
  · rw [Finset.sum_range_succ]

theorem expP_exec (Q z N : ℕ) (σ : St 7 0) (h0 : σ.s 0 = z) (h1 : σ.s 1 = 2 ^ Q) (h2 : σ.s 2 = N) :
    (expP.exec σ).s 4 = expFix Q z N ∧ (expP.exec σ).s 3 = expT Q z N ∧ (expP.exec σ).s 0 = z ∧
      (expP.exec σ).s 1 = 2 ^ Q ∧ (expP.exec σ).s 2 = N := by
  set σ1 := (HS.seq (.op 3 .add (.v 1) (.c 0)) (.op 4 .add (.c 0) (.c 0)) : HS 7 0).exec σ
  have e : expP.exec σ = (HS.loop 5 (.v 2) expBody).exec σ1 := rfl
  have hN : ((Arg.v 2 : Arg 7).eval (setS σ1 5 0).s).toNat = N := by
    simp [σ1, setS, Function.update_apply, h2]
  have hP := loop_result 5 (.v 2) expBody σ1 (expInv Q z N) (by
      simp only [expInv, σ1, exec_seq, exec_op, Arg.eval_v, Arg.eval_c, Op.f]
      simp [setS, Function.update_apply, h0, h1, h2, expT])
    (fun j τ _ hτ => expBody_exec hτ)
  rw [hN, ← e] at hP
  obtain ⟨g0, g1, g2, -, g3, g4⟩ := hP
  refine ⟨?_, g3, g0, g1, g2⟩
  rw [g4]
  unfold expFix
  push_cast
  rfl


/-! ### Safety and operation count -/

/-- The value bound of `expP`. -/
def expB (Q z N : ℕ) : ℕ := 2 ^ Q * (z + 1) ^ N * (N + 1)

theorem expT_le_pow (Q z : ℕ) : ∀ j, expT Q z j ≤ 2 ^ Q * z ^ j
  | 0 => by simp [expT]
  | j + 1 => by
    rw [expT_succ', pow_succ]
    calc expT Q z j * z / (2 ^ Q * (j + 1)) ≤ expT Q z j * z := Nat.div_le_self _ _
      _ ≤ 2 ^ Q * z ^ j * z := Nat.mul_le_mul_right _ (expT_le_pow Q z j)
      _ = 2 ^ Q * (z ^ j * z) := by ring

theorem expBody_safe {Q z N j O L : ℕ} {τ : St 7 0} (h : expInv Q z N j τ) (hj : j < N) (hB : expB Q z N < O) :
    expBody.Safe O L τ := by
  obtain ⟨h0, h1, h2, h5, h3, h4⟩ := h
  have hpow : z ^ (j + 1) ≤ (z + 1) ^ N :=
    (Nat.pow_le_pow_left (Nat.le_succ z) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hpowj : z ^ j ≤ (z + 1) ^ N :=
    (Nat.pow_le_pow_left (Nat.le_succ z) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hT := expT_le_pow Q z j
  have hTz : expT Q z j * z ≤ 2 ^ Q * (z + 1) ^ N := by
    calc expT Q z j * z ≤ 2 ^ Q * z ^ j * z := Nat.mul_le_mul_right _ hT
      _ = 2 ^ Q * z ^ (j + 1) := by ring
      _ ≤ 2 ^ Q * (z + 1) ^ N := Nat.mul_le_mul_left _ hpow
  have hT' : expT Q z j ≤ 2 ^ Q * (z + 1) ^ N := hT.trans (Nat.mul_le_mul_left _ hpowj)
  have hsum : ∑ i ∈ Finset.range (j + 1), expT Q z i ≤ (j + 1) * (2 ^ Q * (z + 1) ^ N) := by
    calc ∑ i ∈ Finset.range (j + 1), expT Q z i ≤ ∑ _i ∈ Finset.range (j + 1), 2 ^ Q * (z + 1) ^ N :=
          Finset.sum_le_sum fun i hi => (expT_le_pow Q z i).trans (Nat.mul_le_mul_left _
            ((Nat.pow_le_pow_left (Nat.le_succ z) _).trans
              (Nat.pow_le_pow_right (by omega) (by have := Finset.mem_range.1 hi; omega))))
      _ = (j + 1) * (2 ^ Q * (z + 1) ^ N) := by simp
  have hBN : (j + 1) * (2 ^ Q * (z + 1) ^ N) ≤ expB Q z N := by
    unfold expB; nlinarith [Nat.zero_le (2 ^ Q * (z + 1) ^ N)]
  have hP1 : 1 ≤ 2 ^ Q * (z + 1) ^ N := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hPj : 2 ^ Q * (j + 1) ≤ expB Q z N := by
    unfold expB
    have : 2 ^ Q ≤ 2 ^ Q * (z + 1) ^ N := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  have hzB : z ≤ expB Q z N := by
    unfold expB
    calc z ≤ (z + 1) ^ N := (Nat.le_succ z).trans (Nat.le_self_pow (by omega) _)
      _ ≤ 2 ^ Q * (z + 1) ^ N := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 2 ^ Q * (z + 1) ^ N * (N + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hsum0 : ∑ i ∈ Finset.range j, expT Q z i ≤ expB Q z N := by
    have := Finset.sum_range_succ (fun i => expT Q z i) j
    omega
  unfold expBody
  simp only [safe_seq, safe_op, exec_op, Arg.eval_v, Arg.eval_c, Op.f]
  simp only [setS, Function.update_apply, h0, h1, h2, h3, h4, h5]
  norm_num
  have hdiv : expT Q z j * z / (2 ^ Q * (j + 1)) ≤ expT Q z j * z := Nat.div_le_self _ _
  have hsj := Finset.sum_range_succ (fun i => expT Q z i) j
  have e1 : (∑ i ∈ Finset.range j, (expT Q z i : ℤ)) = ((∑ i ∈ Finset.range j, expT Q z i : ℕ) : ℤ) := by
    push_cast; rfl
  have e2 : |(j : ℤ) + 1| = ((j + 1 : ℕ) : ℤ) := by push_cast; exact abs_of_nonneg (by positivity)
  have e3 : ((expT Q z j : ℤ) * z / (2 ^ Q * ((j : ℤ) + 1))) = ((expT Q z j * z / (2 ^ Q * (j + 1)) : ℕ) : ℤ) := by
    push_cast; rfl
  rw [e1, e2, e3]
  simp only [Nat.abs_cast]
  norm_cast
  have hPB : 2 ^ Q * (z + 1) ^ N ≤ expB Q z N := Nat.le_mul_of_pos_right _ (by omega)
  have hj1 : j + 1 ≤ 2 ^ Q * (j + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have hq1 : 2 ^ Q ≤ 2 ^ Q * (j + 1) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega


theorem expBody_x (τ : St 7 0) : (expBody.exec τ).s 5 = τ.s 5 := by
  simp [expBody, setS, Function.update_apply]

theorem expP_init (Q z N : ℕ) (σ : St 7 0) (h0 : σ.s 0 = z) (h1 : σ.s 1 = 2 ^ Q) (h2 : σ.s 2 = N) :
    expInv Q z N 0 (setS ((HS.seq (.op 3 .add (.v 1) (.c 0)) (.op 4 .add (.c 0) (.c 0)) : HS 7 0).exec σ) 5 0) := by
  simp only [expInv, exec_seq, exec_op, Arg.eval_v, Arg.eval_c, Op.f]
  simp [setS, Function.update_apply, h0, h1, h2, expT]

theorem expP_N (Q z N : ℕ) (σ : St 7 0) (h2 : σ.s 2 = N) :
    ((Arg.v 2 : Arg 7).eval (setS ((HS.seq (.op 3 .add (.v 1) (.c 0)) (.op 4 .add (.c 0) (.c 0)) : HS 7 0).exec σ)
      5 0).s).toNat = N := by
  simp [setS, Function.update_apply, h2]

/-- **Safety of `expP`.** -/
theorem expP_safe (Q z N O L : ℕ) (σ : St 7 0) (h0 : σ.s 0 = z) (h1 : σ.s 1 = 2 ^ Q) (h2 : σ.s 2 = N)
    (hB : expB Q z N < O) : expP.Safe O L σ := by
  have hP1 : 1 ≤ 2 ^ Q * (z + 1) ^ N := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hQB : 2 ^ Q ≤ expB Q z N := by
    unfold expB
    calc 2 ^ Q ≤ 2 ^ Q * (z + 1) ^ N := Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ 2 ^ Q * (z + 1) ^ N * (N + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hNB : N + 1 ≤ expB Q z N := by unfold expB; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [safe_op, Arg.eval_v, Arg.eval_c, Op.f, h1, add_zero]
    have : |(2 : ℤ) ^ Q| = ((2 ^ Q : ℕ) : ℤ) := by push_cast; exact abs_of_nonneg (by positivity)
    rw [this]
    refine ⟨by exact_mod_cast (by omega : 2 ^ Q < O), by simp; omega, by exact_mod_cast (by omega : 2 ^ Q < O),
      fun h => by rcases h with h | h <;> cases h⟩
  · refine ⟨by simp; omega, by simp; omega, by simp [Op.f]; omega, fun h => by rcases h with h | h <;> cases h⟩
  · show HS.Safe O L (HS.loop 5 (.v 2) expBody)
      ((HS.seq (.op 3 .add (.v 1) (.c 0)) (.op 4 .add (.c 0) (.c 0)) : HS 7 0).exec σ)
    refine safe_loop 5 (.v 2) expBody _ (expInv Q z N) (expP_init Q z N σ h0 h1 h2)
      (fun j τ _ hτ => expBody_exec hτ) ?_ ?_
    · rw [← Int.toNat_of_nonneg (show (0 : ℤ) ≤ (Arg.v 2 : Arg 7).eval _ by
        simp [setS, Function.update_apply, h2]), expP_N Q z N σ h2]
      simp; omega
    · intro j τ hj hτ
      rw [expP_N Q z N σ h2] at hj
      refine ⟨expBody_safe hτ hj hB, ?_⟩
      rw [expBody_x, hτ.2.2.2.1]
      have : |(j : ℤ) + 1| = ((j + 1 : ℕ) : ℤ) := by push_cast; exact abs_of_nonneg (by positivity)
      rw [this]
      exact_mod_cast (by omega : j + 1 < O)

/-- **Operation count of `expP`.** -/
theorem expP_steps (Q z N L : ℕ) (σ : St 7 0) (h0 : σ.s 0 = z) (h1 : σ.s 1 = 2 ^ Q) (h2 : σ.s 2 = N) :
    expP.steps L σ ≤ 180 + N * 412 := by
  have := steps_loop_le L 5 (.v 2) expBody _ (expInv Q z N) (expP_init Q z N σ h0 h1 h2)
    (fun j τ _ hτ => expBody_exec hτ) 400 (fun j τ _ _ => by simp [expBody, HS.steps])
  rw [expP_N Q z N σ h2] at this
  show 80 + (80 + HS.steps L (HS.loop 5 (.v 2) expBody)
    ((HS.seq (.op 3 .add (.v 1) (.c 0)) (.op 4 .add (.c 0) (.c 0)) : HS 7 0).exec σ)) ≤ _
  omega

end HL

end RM

end RegularSampling
