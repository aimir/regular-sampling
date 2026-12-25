/-
  Certified numerics on the machine: the exposure `v ↦ v.expose u S` on encodings.

  * `xBit`, `xA`: the decided entries of the exposed node, bit by bit from the bit strings of `E`, `A` and `S`;
    `xA_eq`: `xA = encA (v.expose u S).A`.
-/
import RegularSampling.Machine.RM.HLTriple
import RegularSampling.Machine.RM.HLLib
import RegularSampling.Machine.RM.NodeData

namespace RegularSampling

namespace RM

namespace HL

open Finset Comp

/-! ### The exposure on bit strings -/

/-- The new entry at position `t = i n + j` of the exposed node's decided entries. -/
def xBit (n u E A S t : ℕ) : ℕ :=
  if t / n = u then (if t % n = u then 0 else if (E / 2 ^ (t % n)) % 2 = 1 then (A / 2 ^ t) % 2
    else (S / 2 ^ (t % n)) % 2)
  else if t % n = u then (if (E / 2 ^ (t / n)) % 2 = 1 then (A / 2 ^ t) % 2 else (S / 2 ^ (t / n)) % 2)
  else (A / 2 ^ t) % 2

/-- The exposed node's decided entries as a bit string. -/
def xA (n u E A S : ℕ) : ℕ := ∑ t ∈ range (n * n), xBit n u E A S t * 2 ^ t

theorem xA_eq {n : ℕ} (v : RegNode n) (u : Fin n) (S : Finset (Fin n)) :
    xA n u (encE v.E) (Comp.encA v.A) (encE S) = Comp.encA (v.expose u S).A := by
  unfold xA
  conv_rhs => unfold Comp.encA
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := Finset.mem_range.1 ht
  rw [dif_pos ht']
  congr 1
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at ht')
  set i : Fin n := ⟨t / n, Nat.div_lt_of_lt_mul ht'⟩ with hi
  set j : Fin n := ⟨t % n, Nat.mod_lt _ hn⟩ with hj
  have htij : t = (i : ℕ) * n + j := by simp only [hi, hj]; exact (Nat.div_add_mod' t n).symm
  have hEi : (encE v.E / 2 ^ (t / n)) % 2 = (decide (i ∈ v.E)).toNat := encE_bit v.E i
  have hEj : (encE v.E / 2 ^ (t % n)) % 2 = (decide (j ∈ v.E)).toNat := encE_bit v.E j
  have hSi : (encE S / 2 ^ (t / n)) % 2 = (decide (i ∈ S)).toNat := encE_bit S i
  have hSj : (encE S / 2 ^ (t % n)) % 2 = (decide (j ∈ S)).toNat := encE_bit S j
  have hA : (Comp.encA v.A / 2 ^ t) % 2 = (v.A i j).toNat := by
    conv_lhs => rw [htij]
    exact encA_bit v.A i j
  have hiu : t / n = u ↔ i = u := by rw [Fin.ext_iff]
  have hju : t % n = u ↔ j = u := by rw [Fin.ext_iff]
  unfold xBit RegNode.expose
  rw [hEi, hEj, hSi, hSj, hA]
  simp only [hiu, hju]
  clear_value i j
  clear hiu hju hEi hEj hSi hSj hA htij hi hj
  by_cases h1 : i = u <;> by_cases h2 : j = u <;> by_cases h3 : j ∈ v.E <;> by_cases h4 : i ∈ v.E <;>
    simp [h1, h2, h3, h4]

/-! ### The program

Variables of `HS 24 1`: `0 n, 1 u, 2 E, 3 A, 4 S` (inputs), `5 t, 6 R, 7 2^t, 8 i, 9 j, 10 n², 11 q, 12 k,
13 2^i, 14 2^j, 15–18` the bits of `E` and `S` at `i` and `j`, `19` the bit of `A` at `t`, `20 [i = u]`,
`21 [j = u]`, `22` scratch, `23` the new bit; array `0` holds the powers `2^k`, `k < n`. -/

/-- `x := ⌊src / p⌋ mod 2`. -/
def bitB (x src p : Fin 24) : HS 24 1 := .seq (.op x .div (.v src) (.v p)) (.op x .mod (.v x) (.c 2))

/-- Position `t`: `i, j`, `2^i, 2^j`, the five bits and the two tests. -/
def xRead : HS 24 1 :=
  .seq (.op 8 .div (.v 5) (.v 0)) (.seq (.op 9 .mod (.v 5) (.v 0)) (.seq (.get 13 0 (.v 8)) (.seq (.get 14 0 (.v 9))
    (.seq (bitB 15 2 13) (.seq (bitB 16 2 14) (.seq (bitB 17 4 13) (.seq (bitB 18 4 14) (.seq (bitB 19 3 7)
      (.seq (.op 20 .eq (.v 8) (.v 1)) (.op 21 .eq (.v 9) (.v 1)))))))))))

/-- The new bit. -/
def xSel : HS 24 1 :=
  .ite (.v 20)
    (.ite (.v 21) (.op 23 .add (.c 0) (.c 0)) (.ite (.v 16) (.op 23 .add (.v 19) (.c 0)) (.op 23 .add (.v 18) (.c 0))))
    (.ite (.v 21) (.ite (.v 15) (.op 23 .add (.v 19) (.c 0)) (.op 23 .add (.v 17) (.c 0))) (.op 23 .add (.v 19) (.c 0)))

/-- `R := R + b 2^t; 2^t := 2^(t+1)`. -/
def xAcc : HS 24 1 :=
  .seq (.op 22 .mul (.v 23) (.v 7)) (.seq (.op 6 .add (.v 6) (.v 22)) (.op 7 .add (.v 7) (.v 7)))

def xBody : HS 24 1 := .seq xRead (.seq xSel xAcc)

/-- `N := n²; q := 1; P[k] := 2^k (k < n); 2^t := 1; R := 0`. -/
def xPre : HS 24 1 :=
  .seq (.op 10 .mul (.v 0) (.v 0)) (.seq (.op 11 .add (.c 1) (.c 0))
    (.seq (.loop 12 (.v 0) (.seq (.put 0 (.v 12) (.v 11)) (.op 11 .add (.v 11) (.v 11))))
      (.seq (.op 7 .add (.c 1) (.c 0)) (.op 6 .add (.c 0) (.c 0)))))

/-- **The exposure program**: the exposed node's decided entries in variable `6`. -/
def xP : HS 24 1 := .seq xPre (.loop 5 (.v 10) xBody)

/-! ### The read block -/

theorem exec_bitB (x src p : Fin 24) (τ : St 24 1) :
    (bitB x src p).exec τ = setS τ x ((τ.s src / τ.s p) % 2) := by
  simp [bitB, setS, Op.f, Function.update_idem]

/-- The state at position `t` of the main loop. -/
structure XInv (n u E A S t R : ℕ) (τ : St 24 1) : Prop where
  h0 : τ.s 0 = n
  h1 : τ.s 1 = u
  h2 : τ.s 2 = E
  h3 : τ.s 3 = A
  h4 : τ.s 4 = S
  h5 : τ.s 5 = t
  h6 : τ.s 6 = R
  h7 : τ.s 7 = 2 ^ t
  h10 : τ.s 10 = n * n
  hP : ∀ k < n, τ.A 0 k = 2 ^ k

theorem xRead_exec {n u E A S t R : ℕ} (τ : St 24 1) (h : XInv n u E A S t R τ) (ht : t < n * n) :
    XInv n u E A S t R (xRead.exec τ) ∧
    (xRead.exec τ).s 15 = ((E / 2 ^ (t / n)) % 2 : ℕ) ∧ (xRead.exec τ).s 16 = ((E / 2 ^ (t % n)) % 2 : ℕ) ∧
    (xRead.exec τ).s 17 = ((S / 2 ^ (t / n)) % 2 : ℕ) ∧ (xRead.exec τ).s 18 = ((S / 2 ^ (t % n)) % 2 : ℕ) ∧
    (xRead.exec τ).s 19 = ((A / 2 ^ t) % 2 : ℕ) ∧
    (xRead.exec τ).s 20 = (if t / n = u then 1 else 0) ∧ (xRead.exec τ).s 21 = (if t % n = u then 1 else 0) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at ht)
  have hi : t / n < n := Nat.div_lt_of_lt_mul ht
  have hj : t % n < n := Nat.mod_lt _ hn
  have e8 : (t : ℤ) / (n : ℤ) = ((t / n : ℕ) : ℤ) := by push_cast; rfl
  have e9 : (t : ℤ) % (n : ℤ) = ((t % n : ℕ) : ℤ) := by push_cast; rfl
  have hPi := h.hP _ hi
  have hPj := h.hP _ hj
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [xRead, exec_seq, exec_op, exec_get, exec_bitB, Arg.eval_v, Op.f]
  all_goals simp (disch := decide) only [setS_s_ne, setS_s_self, setS_A, h.h0, h.h1, h.h2, h.h3, h.h4, h.h5,
    h.h6, h.h7, h.h10, e8, e9, Int.toNat_natCast, hPi, hPj, Nat.cast_inj]
  all_goals first | rfl | (push_cast; rfl) | exact h.hP

theorem xRead_steps (L : ℕ) (τ : St 24 1) : xRead.steps L τ = 1320 + 24 * L := by
  simp only [xRead, bitB, HS.steps]
  ring

theorem xRead_safe {O L n u E A S t R : ℕ} (hO : 2 ^ (n * n + 1) ≤ O) (hL : n ≤ L) (τ : St 24 1)
    (h : XInv n u E A S t R τ) (ht : t < n * n) (hE : E < 2 ^ n) (hS : S < 2 ^ n) (hA : A < 2 ^ (n * n))
    (hu : u < n) : xRead.Safe O L τ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at ht)
  have hi : t / n < n := Nat.div_lt_of_lt_mul ht
  have hj : t % n < n := Nat.mod_lt _ hn
  have e8 : (t : ℤ) / (n : ℤ) = ((t / n : ℕ) : ℤ) := by push_cast; rfl
  have e9 : (t : ℤ) % (n : ℤ) = ((t % n : ℕ) : ℤ) := by push_cast; rfl
  have hPi := h.hP _ hi
  have hPj := h.hP _ hj
  have hnn : n ≤ n * n := Nat.le_mul_of_pos_left n hn
  have p1 : n * n < 2 ^ (n * n + 1) := (Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have p2 : 2 ^ n < 2 ^ (n * n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have p3 : 2 ^ (n * n) < 2 ^ (n * n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have p4 : 2 ^ t < 2 ^ (n * n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have p5 : 2 ^ (t / n) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hi.le
  have p6 : 2 ^ (t % n) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hj.le
  have q1 := Nat.div_le_self E (2 ^ (t / n))
  have q2 := Nat.div_le_self E (2 ^ (t % n))
  have q3 := Nat.div_le_self S (2 ^ (t / n))
  have q4 := Nat.div_le_self S (2 ^ (t % n))
  have q5 := Nat.div_le_self A (2 ^ t)
  have r1 := Nat.mod_lt (E / 2 ^ (t / n)) (show 0 < 2 by norm_num)
  have r2 := Nat.mod_lt (E / 2 ^ (t % n)) (show 0 < 2 by norm_num)
  have r3 := Nat.mod_lt (S / 2 ^ (t / n)) (show 0 < 2 by norm_num)
  have r4 := Nat.mod_lt (S / 2 ^ (t % n)) (show 0 < 2 by norm_num)
  have r5 := Nat.mod_lt (A / 2 ^ t) (show 0 < 2 by norm_num)
  have s1 : 0 < 2 ^ (t / n) := by positivity
  have s2 : 0 < 2 ^ (t % n) := by positivity
  have s3 : 0 < 2 ^ t := by positivity
  simp only [xRead, bitB, HS.Safe, exec_seq, exec_op, exec_get, Arg.eval_v, Arg.eval_c, Op.f]
  simp (disch := decide) only [setS_s_ne, setS_s_self, setS_A, h.h0, h.h1, h.h2, h.h3, h.h4, h.h5,
    h.h7, e8, e9, Int.toNat_natCast, hPi, hPj]
  simp only [true_or, or_true, true_implies, show ¬ (Op.eq = Op.div ∨ Op.eq = Op.mod) by decide, false_implies,
    and_true]
  norm_cast
  have p0 : 4 ≤ 2 ^ (n * n + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n * n + 1) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  repeat' apply And.intro
  all_goals first | omega | exact Nat.zero_le _ | (split_ifs <;> omega)

/-! ### Selection and accumulation -/

/-- The selected bit, from the tests and bits. -/
def selV (τ : St 24 1) : ℤ :=
  if τ.s 20 ≠ 0 then (if τ.s 21 ≠ 0 then 0 else if τ.s 16 ≠ 0 then τ.s 19 else τ.s 18)
  else (if τ.s 21 ≠ 0 then (if τ.s 15 ≠ 0 then τ.s 19 else τ.s 17) else τ.s 19)

theorem xSel_exec (τ : St 24 1) : xSel.exec τ = setS τ 23 (selV τ) := by
  unfold xSel selV
  simp only [exec_ite, exec_op, Arg.eval_v, Arg.eval_c, Op.f, add_zero]
  split_ifs <;> rfl

theorem xSel_steps (L : ℕ) (τ : St 24 1) : xSel.steps L τ ≤ 170 := by
  unfold xSel
  simp only [HS.steps]
  split_ifs <;> omega

theorem xSel_safe {O L : ℕ} (hO : 2 ≤ O) (τ : St 24 1) (hg : Good O L τ)
    (h19 : |τ.s 19| < O) (h18 : |τ.s 18| < O) (h17 : |τ.s 17| < O) : xSel.Safe O L τ := by
  have h20 := hg.1 20
  have h21 := hg.1 21
  have h15 := hg.1 15
  have h16 := hg.1 16
  unfold xSel
  simp only [HS.Safe, Arg.eval_v, Arg.eval_c, Op.f, add_zero, abs_zero]
  have h0 : (0 : ℤ) < O := by omega
  refine ⟨h20, ?_⟩
  split_ifs <;> simp_all [show ¬ (Op.add = Op.div ∨ Op.add = Op.mod) by decide]

theorem xBit_le (n u E A S t : ℕ) : xBit n u E A S t ≤ 1 := by
  unfold xBit
  split_ifs <;> omega

theorem selV_eq {n u E A S t : ℕ} (τ : St 24 1)
    (b15 : τ.s 15 = ((E / 2 ^ (t / n)) % 2 : ℕ)) (b16 : τ.s 16 = ((E / 2 ^ (t % n)) % 2 : ℕ))
    (b17 : τ.s 17 = ((S / 2 ^ (t / n)) % 2 : ℕ)) (b18 : τ.s 18 = ((S / 2 ^ (t % n)) % 2 : ℕ))
    (b19 : τ.s 19 = ((A / 2 ^ t) % 2 : ℕ)) (b20 : τ.s 20 = (if t / n = u then 1 else 0))
    (b21 : τ.s 21 = (if t % n = u then 1 else 0)) : selV τ = xBit n u E A S t := by
  have m1 := Nat.mod_two_eq_zero_or_one (E / 2 ^ (t / n))
  have m2 := Nat.mod_two_eq_zero_or_one (E / 2 ^ (t % n))
  unfold selV xBit
  rw [b15, b16, b17, b18, b19, b20, b21]
  by_cases c1 : t / n = u <;> by_cases c2 : t % n = u <;>
    rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2 <;> simp [c1, c2, m1, m2]

/-! ### One position -/

/-- The bits written before position `t`. -/
def xPart (n u E A S t : ℕ) : ℕ := ∑ s ∈ range t, xBit n u E A S s * 2 ^ s

theorem xPart_lt (n u E A S t : ℕ) : xPart n u E A S t < 2 ^ t := by
  induction t with
  | zero => simp [xPart]
  | succ t ih =>
    unfold xPart at ih ⊢
    rw [sum_range_succ, pow_succ]
    have h1 := xBit_le n u E A S t
    have : xBit n u E A S t * 2 ^ t ≤ 2 ^ t :=
      (Nat.mul_le_mul_right _ h1).trans (by rw [one_mul])
    omega

theorem xPart_succ (n u E A S t : ℕ) :
    xPart n u E A S (t + 1) = xPart n u E A S t + xBit n u E A S t * 2 ^ t := by
  unfold xPart; rw [sum_range_succ]

theorem xAcc_exec (τ : St 24 1) : xAcc.exec τ =
    setS (setS (setS τ 22 (τ.s 23 * τ.s 7)) 6 (τ.s 6 + τ.s 23 * τ.s 7)) 7 (τ.s 7 + τ.s 7) := by
  simp (disch := decide) only [xAcc, exec_seq, exec_op, Arg.eval_v, Op.f, setS_s_ne, setS_s_self]

theorem xBody_HT {O L n u E A S t : ℕ} (hO : 2 ^ (n * n + 1) ≤ O) (hL : n ≤ L) (hE : E < 2 ^ n)
    (hS : S < 2 ^ n) (hA : A < 2 ^ (n * n)) (hu : u < n) (ht : t < n * n) :
    HT O L (XInv n u E A S t (xPart n u E A S t)) xBody
      (fun τ => |τ.s 5 + 1| < O ∧ XInv n u E A S (t + 1) (xPart n u E A S (t + 1)) (setS τ 5 (τ.s 5 + 1)))
      (1730 + 24 * L) := by
  have hO1 : 1 ≤ O := le_trans Nat.one_le_two_pow hO
  have p4 : 2 ^ (t + 1) ≤ 2 ^ (n * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p5 : 2 ^ (n * n) < 2 ^ (n * n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have p6 : n * n < 2 ^ (n * n + 1) := (Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hR := xPart_lt n u E A S t
  have hb := xBit_le n u E A S t
  have hpart := xPart_succ n u E A S t
  refine HT.of (fun τ hg h => ?_) (fun τ h => ?_) (fun τ h => ?_)
  · obtain ⟨h1, b15, b16, b17, b18, b19, b20, b21⟩ := xRead_exec τ h ht
    have hs1 := xRead_safe hO hL τ h ht hE hS hA hu
    have g1 := good_exec hO1 hg hs1
    refine ⟨hs1, xSel_safe (by omega) _ g1 (g1.1 19) (g1.1 18) (g1.1 17), ?_⟩
    rw [xSel_exec, selV_eq _ b15 b16 b17 b18 b19 b20 b21]
    simp (disch := decide) only [xAcc, HS.Safe, exec_seq, exec_op, Arg.eval_v, Op.f, setS_s_ne, setS_s_self,
      h1.h6, h1.h7]
    simp only [show ¬ (Op.mul = Op.div ∨ Op.mul = Op.mod) by decide,
      show ¬ (Op.add = Op.div ∨ Op.add = Op.mod) by decide, false_implies, and_true]
    norm_cast
    have hm : xBit n u E A S t * 2 ^ t ≤ 2 ^ t := by nlinarith
    have : 2 ^ t + 2 ^ t = 2 ^ (t + 1) := by rw [pow_succ]; ring
    refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩
  · obtain ⟨h1, b15, b16, b17, b18, b19, b20, b21⟩ := xRead_exec τ h ht
    have hx : xBody.exec τ = xAcc.exec (setS (xRead.exec τ) 23 (xBit n u E A S t)) := by
      show xAcc.exec (xSel.exec (xRead.exec τ)) = _
      rw [xSel_exec, selV_eq _ b15 b16 b17 b18 b19 b20 b21]
    rw [hx, xAcc_exec]
    generalize xRead.exec τ = τ1 at h1
    have e5 := h1.h5
    have e6 := h1.h6
    have e7 := h1.h7
    refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals simp (disch := decide) only [setS_s_ne, setS_s_self, setS_A]
    · rw [e5, abs_lt]; constructor <;> push_cast <;> omega
    · exact h1.h0
    · exact h1.h1
    · exact h1.h2
    · exact h1.h3
    · exact h1.h4
    · rw [e5]; push_cast; ring
    · rw [e6, e7, hpart]; push_cast; ring
    · rw [e7]; push_cast; ring
    · exact h1.h10
    · exact h1.hP
  · show HS.steps L (.seq xRead (.seq xSel xAcc)) τ ≤ _
    simp only [HS.steps]
    rw [xRead_steps]
    have := xSel_steps L (xRead.exec τ)
    have e : xAcc.steps L (xSel.exec (xRead.exec τ)) = 240 := by simp [xAcc, HS.steps]
    omega

/-! ### The whole program -/

/-- The inputs. -/
def XIn (n u E A S : ℕ) (σ : St 24 1) : Prop :=
  σ.s 0 = n ∧ σ.s 1 = u ∧ σ.s 2 = E ∧ σ.s 3 = A ∧ σ.s 4 = S

/-- The precomputation's invariant at `k`. -/
def XJ (n u E A S k : ℕ) (σ : St 24 1) : Prop :=
  XIn n u E A S σ ∧ σ.s 10 = n * n ∧ σ.s 11 = 2 ^ k ∧ σ.s 12 = k ∧ ∀ k' < k, σ.A 0 k' = 2 ^ k'

def xPow : HS 24 1 := .seq (.put 0 (.v 12) (.v 11)) (.op 11 .add (.v 11) (.v 11))

theorem xPow_HT {O L n u E A S k : ℕ} (hO : 2 ^ (n * n + 1) ≤ O) (hL : n ≤ L) (hk : k < n) :
    HT O L (XJ n u E A S k) xPow (fun τ => |τ.s 12 + 1| < O ∧ XJ n u E A S (k + 1) (setS τ 12 (τ.s 12 + 1)))
      (240 + 12 * L) := by
  have p1 : 2 ^ (k + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hk
  have p2 : 2 ^ n < 2 ^ (n * n + 1) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
  have p3 : n < 2 ^ n := Nat.lt_two_pow_self
  have p4 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
  refine HT.of (fun τ hg h => ?_) (fun τ h => ?_) (fun τ h => ?_)
  · obtain ⟨-, -, h11, h12, -⟩ := h
    simp (disch := decide) only [xPow, HS.Safe, exec_seq, exec_put, exec_op, Arg.eval_v, Op.f, setA_s, h11, h12]
    simp only [show ¬ (Op.add = Op.div ∨ Op.add = Op.mod) by decide, false_implies, and_true, Int.toNat_natCast]
    norm_cast
    refine ⟨⟨Nat.zero_le _, by omega, by omega, by omega⟩, by omega, by omega, by omega⟩
  · obtain ⟨⟨h0, h1, h2, h3, h4⟩, h10, h11, h12, hP⟩ := h
    simp (disch := decide) only [xPow, exec_seq, exec_put, exec_op, Arg.eval_v, Op.f, setA_s, setS_s_ne, setS_s_self,
      h11, h12]
    refine ⟨by rw [abs_lt]; constructor <;> push_cast <;> omega, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals simp (disch := decide) only [setS_s_ne, setS_s_self, setS_A, setA_s, h0, h1, h2, h3, h4, h10, h11, h12]
    · rw [pow_succ]; ring
    · push_cast; ring
    · intro k' hk'
      rw [setA_A, Int.toNat_natCast]
      by_cases e : k' = k
      · subst e; simp [h11]
      · rw [if_neg (by tauto)]; exact hP k' (by omega)
  · simp only [xPow, HS.steps]; omega

/-- The precomputation's operation count. -/
def xPreS (n L : ℕ) : ℕ := 80 + (80 + ((20 + n * (240 + 12 * L + 12)) + (80 + 80)))

theorem xPre_HT {O L n u E A S : ℕ} (hn : 0 < n) (hO : 2 ^ (n * n + 1) ≤ O) (hL : n ≤ L) :
    HT O L (XIn n u E A S) xPre
      (fun σ => XIn n u E A S σ ∧ σ.s 10 = n * n ∧ σ.s 7 = 1 ∧ σ.s 6 = 0 ∧ ∀ k < n, σ.A 0 k = 2 ^ k)
      (xPreS n L) := by
  have hO1 : 1 ≤ O := le_trans Nat.one_le_two_pow hO
  have p0 : 4 ≤ 2 ^ (n * n + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n * n + 1) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have p6 : n * n < 2 ^ (n * n + 1) := (Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have p7 : n ≤ n * n := Nat.le_mul_of_pos_left n hn
  have hn2 : n < 2 ^ (n * n + 1) := by omega
  have h1 : HT O L (XIn n u E A S) (.op 10 .mul (.v 0) (.v 0)) (fun σ => XIn n u E A S σ ∧ σ.s 10 = n * n) 80 :=
    HT.op 10 .mul (Arg.ok_v 0) (Arg.ok_v 0) fun σ _ h => by
      obtain ⟨h0, h1, h2, h3, h4⟩ := h
      refine ⟨?_, fun h => absurd h (by decide), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      all_goals simp (disch := decide) only [Arg.eval_v, Op.f, setS_s_ne, setS_s_self, h0, h1, h2, h3, h4]
      norm_cast; omega
  have h2 : HT O L (fun σ => XIn n u E A S σ ∧ σ.s 10 = n * n) (.op 11 .add (.c 1) (.c 0))
      (fun σ => XIn n u E A S σ ∧ σ.s 10 = n * n ∧ σ.s 11 = 1) 80 :=
    HT.op 11 .add (Arg.ok_c (by simp; omega)) (Arg.ok_c (by simp; omega)) fun σ _ h => by
      obtain ⟨⟨h0, h1, h2, h3, h4⟩, h10⟩ := h
      refine ⟨?_, fun h => absurd h (by decide), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      all_goals simp (disch := decide) only [Arg.eval_c, Op.f, setS_s_ne, setS_s_self, h0, h1, h2, h3, h4, h10]
      · norm_num; omega
      · norm_num
  have h3 : HT O L (fun σ => XIn n u E A S σ ∧ σ.s 10 = n * n ∧ σ.s 11 = 1)
      (.loop 12 (.v 0) (.seq (.put 0 (.v 12) (.v 11)) (.op 11 .add (.v 11) (.v 11))))
      (fun σ => XJ n u E A S n σ) (20 + n * (240 + 12 * L + 12)) :=
    HT.loop hO1 12 (.v 0) _ n _ (fun k σ => XJ n u E A S k σ)
      (fun σ _ h => by
        obtain ⟨⟨h0, h1, h2, h3, h4⟩, h10, h11⟩ := h
        simp (disch := decide) only [Arg.eval_v, setS_s_ne, h0, Int.toNat_natCast]
        refine ⟨by rw [abs_lt]; constructor <;> push_cast <;> omega, by first | rfl | trivial, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
        all_goals simp (disch := decide) only [setS_s_ne, setS_s_self, setS_A, h0, h1, h2, h3, h4, h10, h11]
        · norm_num
        · norm_num
        · intro k' hk'; omega)
      (fun k hk => xPow_HT hO hL hk) (fun τ h => h)
  have h4 : HT O L (fun σ => XJ n u E A S n σ) (.seq (.op 7 .add (.c 1) (.c 0)) (.op 6 .add (.c 0) (.c 0)))
      (fun σ => XIn n u E A S σ ∧ σ.s 10 = n * n ∧ σ.s 7 = 1 ∧ σ.s 6 = 0 ∧ ∀ k < n, σ.A 0 k = 2 ^ k) (80 + 80) := by
    refine HT.of (fun τ hg h => ?_) (fun τ h => ?_) (fun τ h => by simp [HS.steps])
    · simp only [HS.Safe, exec_op, Arg.eval_c, Op.f, show ¬ (Op.add = Op.div ∨ Op.add = Op.mod) by decide,
        false_implies, and_true]
      norm_num; omega
    · obtain ⟨⟨h0, h1, h2, h3, h4⟩, h10, -, -, hP⟩ := h
      simp only [exec_seq, exec_op, Arg.eval_c, Op.f]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      all_goals simp (disch := decide) only [setS_s_ne, setS_s_self, setS_A, h0, h1, h2, h3, h4, h10]
      · norm_num
      · norm_num
      · exact hP
  exact HT.seq hO1 h1 (HT.seq hO1 h2 (HT.seq hO1 h3 h4))

/-- The exposure program's operation count. -/
def xS (n L : ℕ) : ℕ := xPreS n L + (20 + n * n * (1730 + 24 * L + 12))

/-- **The exposure program**: from the inputs `n ≥ 1, u < n, E, A, S` (bit strings), variable `6` ends with the
exposed node's decided entries. -/
theorem xP_HT {O L n u E A S : ℕ} (hn : 0 < n) (hO : 2 ^ (n * n + 1) ≤ O) (hL : n ≤ L) (hE : E < 2 ^ n)
    (hS : S < 2 ^ n) (hA : A < 2 ^ (n * n)) (hu : u < n) :
    HT O L (XIn n u E A S) xP (fun σ => σ.s 6 = xA n u E A S) (xS n L) := by
  have hO1 : 1 ≤ O := le_trans Nat.one_le_two_pow hO
  have p6 : n * n < 2 ^ (n * n + 1) := (Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have h1 := xPre_HT (u := u) (E := E) (A := A) (S := S) hn hO hL
  have h2 : HT O L (fun σ => XIn n u E A S σ ∧ σ.s 10 = n * n ∧ σ.s 7 = 1 ∧ σ.s 6 = 0 ∧ ∀ k < n, σ.A 0 k = 2 ^ k)
      (.loop 5 (.v 10) xBody) (fun σ => σ.s 6 = xA n u E A S) (20 + n * n * (1730 + 24 * L + 12)) :=
    HT.loop hO1 5 (.v 10) xBody (n * n) _ (fun t σ => XInv n u E A S t (xPart n u E A S t) σ)
      (fun σ _ h => by
        obtain ⟨⟨h0, h1, h2, h3, h4⟩, h10, h7, h6, hP⟩ := h
        simp (disch := decide) only [Arg.eval_v, setS_s_ne, h10]
        refine ⟨by rw [abs_lt]; constructor <;> push_cast <;> omega, by norm_cast, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
        all_goals simp (disch := decide) only [setS_s_ne, setS_s_self, setS_A, h0, h1, h2, h3, h4, h10, h7, h6]
        all_goals first | exact hP | simp [xPart] | norm_num)
      (fun t ht => xBody_HT hO hL hE hS hA hu ht) (fun τ h => h.h6)
  exact HT.seq hO1 h1 h2

/-! ### The exposed set -/

theorem encE_insert' {n : ℕ} (S : Finset (Fin n)) (a : Fin n) (ha : a ∉ S) :
    encE (insert a S) = encE S + 2 ^ (a : ℕ) := by
  unfold encE
  have hm : (a : ℕ) ∈ Finset.range n := Finset.mem_range.2 a.2
  rw [← Finset.sum_erase_add _ _ hm, ← Finset.sum_erase_add _ _ hm]
  have h1 : ∀ i ∈ (Finset.range n).erase (a : ℕ),
      (decide (∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ insert a S)).toNat * 2 ^ i =
        (decide (∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ S)).toNat * 2 ^ i := by
    intro i hi
    have hia : i ≠ (a : ℕ) := Finset.ne_of_mem_erase hi
    congr 3
    apply propext
    constructor
    · rintro ⟨h, hm⟩
      refine ⟨h, ?_⟩
      rcases Finset.mem_insert.1 hm with he | he
      · exact absurd (congrArg Fin.val he) hia
      · exact he
    · rintro ⟨h, hm⟩; exact ⟨h, Finset.mem_insert_of_mem hm⟩
  rw [Finset.sum_congr rfl h1]
  have h2 : (decide (∃ h : (a : ℕ) < n, (⟨a, h⟩ : Fin n) ∈ insert a S)).toNat = 1 := by
    simp
  have h3 : (decide (∃ h : (a : ℕ) < n, (⟨a, h⟩ : Fin n) ∈ S)).toNat = 0 := by
    simp [ha]
  rw [h2, h3]
  ring

/-- `E ∪ {u}` on bit strings. -/
def xE (u E : ℕ) : ℕ := if (E / 2 ^ u) % 2 = 1 then E else E + 2 ^ u

theorem xE_eq {n : ℕ} (E : Finset (Fin n)) (u : Fin n) : xE u (encE E) = encE (insert u E) := by
  unfold xE
  rw [encE_bit E u]
  by_cases h : u ∈ E
  · simp [h, Finset.insert_eq_of_mem h]
  · simp [h, encE_insert' E u h]

/-- Variables `0 u, 1 E, 2 q, 3 k, 4 b, 5` result, `6` scratch: `q := 2^u; b := ⌊E/q⌋ mod 2; E + q (1 − b)`. -/
def xEP : HS 8 1 :=
  .seq (.op 2 .add (.c 1) (.c 0)) (.seq (.loop 3 (.v 0) (.op 2 .add (.v 2) (.v 2)))
    (.seq (.op 4 .div (.v 1) (.v 2)) (.seq (.op 4 .mod (.v 4) (.c 2)) (.seq (.op 6 .sub (.c 1) (.v 4))
      (.seq (.op 6 .mul (.v 2) (.v 6)) (.op 5 .add (.v 1) (.v 6)))))))

theorem xEP_HT {O L n u E : ℕ} (hO : 2 ^ (n + 2) ≤ O) (hE : E < 2 ^ n) (hu : u < n) :
    HT O L (fun σ => σ.s 0 = u ∧ σ.s 1 = E) xEP (fun σ => σ.s 5 = xE u E) (600 + u * 92) := by
  have hO1 : 1 ≤ O := le_trans Nat.one_le_two_pow hO
  have p1 : 2 ^ u < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hu
  have p2 : 2 ^ n + 2 ^ n ≤ 2 ^ (n + 2) := by rw [pow_add]; omega
  have p3 : 4 ≤ 2 ^ (n + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have pn : n < 2 ^ n := Nat.lt_two_pow_self
  have h1 : HT O L (fun σ : St 8 1 => σ.s 0 = u ∧ σ.s 1 = E) (.op 2 .add (.c 1) (.c 0))
      (fun σ => σ.s 0 = u ∧ σ.s 1 = E ∧ σ.s 2 = 1) 80 :=
    HT.op 2 .add (Arg.ok_c (by simp; omega)) (Arg.ok_c (by simp; omega)) fun σ _ h => by
      obtain ⟨h0, h1⟩ := h
      refine ⟨?_, fun h => absurd h (by decide), ?_, ?_, ?_⟩
      · simp only [Arg.eval_c, Op.f]; norm_num; omega
      · rw [setS_s_ne σ (show (0 : Fin 8) ≠ 2 by decide)]; exact h0
      · rw [setS_s_ne σ (show (1 : Fin 8) ≠ 2 by decide)]; exact h1
      · rw [setS_s_self]; simp [Arg.eval_c, Op.f]
  have h2 : HT O L (fun σ : St 8 1 => σ.s 0 = u ∧ σ.s 1 = E ∧ σ.s 2 = 1) (.loop 3 (.v 0) (.op 2 .add (.v 2) (.v 2)))
      (fun σ => σ.s 0 = u ∧ σ.s 1 = E ∧ σ.s 2 = 2 ^ u) (20 + u * (80 + 12)) :=
    HT.loop hO1 3 (.v 0) _ u 80 (fun k σ => (σ.s 0 = u ∧ σ.s 1 = E ∧ σ.s 2 = 2 ^ k) ∧ σ.s 3 = k)
      (fun σ _ h => by
        obtain ⟨e0, e1, e2⟩ := h
        refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
        all_goals simp (disch := decide) only [Arg.eval_v, setS_s_ne, setS_s_self, e0, e1, e2]
        · rw [abs_lt]; constructor <;> push_cast <;> omega
        · norm_cast
        · norm_num
        · norm_num)
      (fun k hk => HT.op 2 .add (Arg.ok_v 2) (Arg.ok_v 2) fun σ _ h => by
        obtain ⟨⟨e0, e1, e2⟩, e3⟩ := h
        have pk : 2 ^ (k + 1) ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hk
        have pk2 : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
        refine ⟨?_, fun h => absurd h (by decide), ?_, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
        all_goals simp (disch := decide) only [Arg.eval_v, Op.f, setS_s_ne, setS_s_self, e0, e1, e2, e3]
        · have : (0 : ℤ) < 2 ^ k := by positivity
          rw [abs_lt]; constructor
          · omega
          · norm_cast; omega
        · rw [abs_lt]; constructor <;> push_cast <;> omega
        · rw [pow_succ]; ring
        · push_cast; ring)
      (fun τ h => h.1)
  have h3 : HT O L (fun σ : St 8 1 => σ.s 0 = u ∧ σ.s 1 = E ∧ σ.s 2 = 2 ^ u)
      (.seq (.op 4 .div (.v 1) (.v 2)) (.seq (.op 4 .mod (.v 4) (.c 2)) (.seq (.op 6 .sub (.c 1) (.v 4))
        (.seq (.op 6 .mul (.v 2) (.v 6)) (.op 5 .add (.v 1) (.v 6))))))
      (fun σ => σ.s 5 = xE u E) 400 := by
    have q1 := Nat.div_le_self E (2 ^ u)
    have q2 := Nat.mod_two_eq_zero_or_one (E / 2 ^ u)
    have q3 : 0 < 2 ^ u := by positivity
    have e4 : (E : ℤ) / 2 ^ u = ((E / 2 ^ u : ℕ) : ℤ) := by push_cast; rfl
    refine HT.of (fun τ hg h => ?_) (fun τ h => ?_) (fun τ h => by simp [HS.steps])
    · simp (disch := decide) only [HS.Safe, exec_seq, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS_s_ne, setS_s_self,
        h.1, h.2.1, h.2.2, e4]
      simp only [show ¬ (Op.add = Op.div ∨ Op.add = Op.mod) by decide,
        show ¬ (Op.sub = Op.div ∨ Op.sub = Op.mod) by decide, show ¬ (Op.mul = Op.div ∨ Op.mul = Op.mod) by decide,
        false_implies, and_true, true_or, or_true, true_implies]
      have e5 : (((E / 2 ^ u : ℕ) : ℤ) % 2) = (((E / 2 ^ u) % 2 : ℕ) : ℤ) := by push_cast; rfl
      rw [e5]
      have hEO : E + 2 ^ u < O := by omega
      rcases q2 with q2 | q2 <;> rw [q2] <;> norm_num <;> norm_cast <;> refine ⟨?_, ?_⟩ <;> omega
    · simp (disch := decide) only [exec_seq, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS_s_ne, setS_s_self,
        h.1, h.2.1, h.2.2, e4]
      have e5 : (((E / 2 ^ u : ℕ) : ℤ) % 2) = (((E / 2 ^ u) % 2 : ℕ) : ℤ) := by push_cast; rfl
      rw [e5]
      unfold xE
      rcases q2 with q2 | q2 <;> rw [q2] <;> simp
  refine (HT.seq hO1 h1 (HT.seq hO1 h2 h3)).weaken ?_
  nlinarith

end HL

end RM

end RegularSampling
