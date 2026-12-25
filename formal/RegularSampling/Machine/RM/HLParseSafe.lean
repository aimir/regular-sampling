/-
  Certified numerics on the machine: safety and operation counts of the node reader `parseP` (`HLParse`).

  Every value is below one of `E, A, 2^n, d, n + 1, u` (bits, quotients by powers of two, counts), so `parseP` is safe
  at any offset above these; it takes `O((n + L) n)` operations per vertex.
-/
import RegularSampling.Machine.RM.HLParse

namespace RegularSampling

namespace RM

namespace HL

open Num FullParams Comp

/-- Side conditions of the node reader. -/
structure ParseOK (n d E A u O L : ℕ) : Prop where
  hE : E < O
  hA : A < O
  hpn : 2 ^ n < O
  hd : d < O
  hn : n + 2 ≤ O
  hu : u < O
  hnL : n < L

namespace ParseOK
variable {n d E A u O L : ℕ} (B : ParseOK n d E A u O L)
include B
theorem O1 : 1 ≤ O := by have := B.hn; omega
theorem O2 : 2 ≤ O := by have := B.hn; omega
theorem resL_len : (resL E n).length ≤ n := setM_le E n
end ParseOK

theorem resL_len_le (E i : ℕ) : (resL E i).length ≤ i := setM_le E i

/-! ### The residual vertices -/

theorem resBody_safe {n d E A u O L : ℕ} (B : ParseOK n d E A u O L) (i : ℕ) (hi : i < n) (τ : St 40 6)
    (hg : Good O L τ) (h : ResInv n d E A u i τ) :
    resBody.Safe O L τ ∧ |(resBody.exec τ).s 28 + 1| < O := by
  have hO1 := B.O1
  have hO2 := B.O2
  have hn := B.hn
  have hnL := B.hnL
  have hpn := B.hpn
  have hE := B.hE
  have hpi : 2 ^ i ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hi.le
  have hpi1 : 2 ^ (i + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hi
  have hlen := resL_len_le E i
  obtain ⟨hin, h28, h0, h38, h5⟩ := h
  refine ⟨?_, ?_⟩
  swap
  · rw [exec_s_frame 28 resBody τ (by decide), h28]
    rw [show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; rfl]
    exact abs_natCast_lt (by omega)
  unfold resBody
  refine safe_seqG hO1 hg (safe_opG hg 39 .div trivial trivial ?_ (fun _ => ?_)) fun g1 => ?_
  · simp only [Arg.eval_v, Op.f, hin.hE, h38]; rw [← Int.natCast_div]
    exact abs_natCast_lt ((Nat.div_le_self _ _).trans_lt hE)
  · simp only [Arg.eval_v, h38]; exact_mod_cast Nat.two_pow_pos i
  set τ1 := (HS.op 39 .div (.v 34) (.v 38) : HS 40 6).exec τ with hτ1
  refine safe_seqG hO1 g1 (safe_opG g1 39 .mod trivial (Arg.ok_c (by simp; omega)) ?_ (fun _ => by simp))
    fun g2 => ?_
  · simp only [Arg.eval_v, Arg.eval_c, Op.f]
    rw [show τ1.s 39 = ((E / 2 ^ i : ℕ) : ℤ) by
      simp only [τ1, exec_op, Arg.eval_v, Op.f, setS_s_self, hin.hE, h38]; rw [Int.natCast_div]]
    rw [show (((E / 2 ^ i : ℕ) : ℤ) % 2) = ((E / 2 ^ i % 2 : ℕ) : ℤ) by norm_cast]
    exact abs_natCast_lt (by omega)
  set τ2 := (HS.op 39 .mod (.v 39) (.c 2) : HS 40 6).exec τ1 with hτ2
  refine safe_seqG hO1 g2 (safe_opG g2 29 .eq trivial (Arg.ok_c (by simp; omega)) (abs_ite_lt hO2 _)
    (fun h => absurd h not_divmod_eq)) fun g3 => ?_
  set τ3 := (HS.op 29 .eq (.v 39) (.c 0) : HS 40 6).exec τ2 with hτ3
  have c0 : τ3.s 0 = (resL E i).length := by simp [τ3, τ2, τ1, setS, Function.update_apply, h0]
  have c28 : τ3.s 28 = i := by simp [τ3, τ2, τ1, setS, Function.update_apply, h28]
  have c38 : τ3.s 38 = ((2 ^ i : ℕ) : ℤ) := by simp [τ3, τ2, τ1, setS, Function.update_apply, h38]
  refine safe_seqG hO1 g3 (safe_iteG g3 trivial ?_) fun g4 => ?_
  · split_ifs
    · refine safe_seqG hO1 g3 (safe_putG g3 5 trivial trivial (by simp [c0]) (by simp [c0]; omega))
        fun g5 => ?_
      refine safe_opG g5 0 .add trivial (Arg.ok_c (by simp; omega)) ?_ (fun h => absurd h not_divmod_add)
      simp only [exec_put, setA_s, Arg.eval_v, Arg.eval_c, Op.f, c0]
      rw [show (((resL E i).length : ℤ) + 1) = (((resL E i).length + 1 : ℕ) : ℤ) by push_cast; rfl]
      exact abs_natCast_lt (by omega)
    · trivial
  · refine safe_opG g4 38 .mul trivial (Arg.ok_c (by simp; omega)) ?_ (fun h => absurd h not_divmod_mul)
    have e38 : ((HS.ite (.v 29) (.seq (.put 5 (.v 0) (.v 28)) (.op 0 .add (.v 0) (.c 1))) .skip : HS 40 6).exec
        τ3).s 38 = ((2 ^ i : ℕ) : ℤ) := by
      rw [exec_ite]; split_ifs <;> simp [setS, setA, Function.update_apply, c38]
    simp only [Arg.eval_v, Arg.eval_c, Op.f, e38]
    rw [show (((2 ^ i : ℕ) : ℤ) * 2) = ((2 ^ (i + 1) : ℕ) : ℤ) by push_cast; ring]
    exact abs_natCast_lt (by omega)

theorem resB_safe {n d E A u O L : ℕ} (B : ParseOK n d E A u O L) (τ : St 40 6) (hg : Good O L τ)
    (h : PIn n d E A u τ) : resB.Safe O L τ := by
  have hO1 := B.O1
  have hO2 := B.O2
  have hn := B.hn
  refine safe_seqG hO1 hg (safe_opG hg 0 .add (Arg.ok_c (by simp; omega)) (Arg.ok_c (by simp; omega))
    (by simp [Op.f]; omega) (fun h => absurd h not_divmod_add)) fun g1 => ?_
  refine safe_seqG hO1 g1 (safe_opG g1 38 .add (Arg.ok_c (by simp; omega)) (Arg.ok_c (by simp; omega))
    (by simp [Op.f]; omega) (fun h => absurd h not_divmod_add)) fun g2 => ?_
  set τ1 := (HS.op 38 .add (.c 1) (.c 0) : HS 40 6).exec ((HS.op 0 .add (.c 0) (.c 0) : HS 40 6).exec τ) with hτ1
  have h1 : PIn n d E A u τ1 := h.of_frame (fun x hx => by fin_cases hx <;> simp [τ1, setS, Function.update_apply])
  have hN : ((Arg.v 32 : Arg 40).eval (setS τ1 28 0).s).toNat = n := by
    simp [setS, Function.update_apply, h1.hn]
  have h0 : ResInv n d E A u 0 (setS τ1 28 0) := by
    refine ⟨h1.of_frame (fun x hx => by fin_cases hx <;> simp [setS, Function.update_apply]), by simp, ?_, ?_,
      fun p hp => by simp [resL] at hp⟩
    · simp [τ1, setS, Function.update_apply, Op.f, resL]
    · simp [τ1, setS, Function.update_apply, Op.f]
  refine safe_loopG hO1 28 (.v 32) resBody τ1 g2 (ResInv n d E A u) h0 (fun i σ _ hσ => (resBody_exec σ hσ).1)
    ?_ (fun i σ hi hσ hgσ => resBody_safe B i (by rw [hN] at hi; exact hi) σ hgσ hσ)
  simp only [Arg.eval_v, setS, Function.update_apply, show (32 : Fin 40) ≠ 28 by decide, if_false, h1.hn]
  exact abs_natCast_lt (by omega)

theorem resB_steps (L n : ℕ) {d E A u : ℕ} (τ : St 40 6) (h : PIn n d E A u τ) :
    resB.steps L τ ≤ 180 + n * (612 + 12 * L) := by
  set τ1 := (HS.op 38 .add (.c 1) (.c 0) : HS 40 6).exec ((HS.op 0 .add (.c 0) (.c 0) : HS 40 6).exec τ) with hτ1
  have h1 : PIn n d E A u τ1 := h.of_frame (fun x hx => by fin_cases hx <;> simp [τ1, setS, Function.update_apply])
  have hN : ((Arg.v 32 : Arg 40).eval (setS τ1 28 0).s).toNat = n := by
    simp [setS, Function.update_apply, h1.hn]
  have s := steps_loop_le L 28 (.v 32) resBody τ1 (fun _ _ => True) trivial (fun _ _ _ _ => trivial)
    (600 + 12 * L) (fun i σ _ _ => by
      simp only [resBody, HS.steps]
      split_ifs <;> omega)
  rw [hN, show 600 + 12 * L + 12 = 612 + 12 * L by ring] at s
  show 80 + (80 + HS.steps L (HS.loop 28 (.v 32) resBody) τ1) ≤ _
  omega

/-! ### Doubling loops -/

theorem dbl_loop_safe {O L : ℕ} (hO1 : 1 ≤ O) (hO3 : 2 < O) {x y z : Fin 40} (hxz : x ≠ z) (hyx : y ≠ x) (hyz : y ≠ z)
    (τ : St 40 6) (hg : Good O L τ) (N : ℕ) (hy : τ.s y = N) (hz : τ.s z = 1) (hN : 2 ^ N < O) :
    (HS.loop x (.v y) (.op z .mul (.v z) (.c 2)) : HS 40 6).Safe O L τ := by
  have hN' : ((Arg.v y : Arg 40).eval (setS τ x 0).s).toNat = N := by
    simp [setS, Function.update_of_ne hyx, hy]
  have hNO : N < O := (Nat.lt_two_pow_self).trans hN
  refine safe_loopG hO1 x (.v y) _ τ hg (fun j τ' => τ'.s z = ((2 ^ j : ℕ) : ℤ) ∧ τ'.s x = j)
    ⟨by simp [setS, Function.update_of_ne (Ne.symm hxz), hz], by simp⟩ (fun j τ' _ hτ => ⟨?_, ?_⟩) ?_
    (fun j τ' hj hτ hgτ => ?_)
  · simp only [HS.body, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS, Function.update_of_ne (Ne.symm hxz),
      Function.update_self, hτ.1, pow_succ]
    push_cast; ring
  · simp [HS.body, setS, Function.update_of_ne hxz, hτ.2]
  · simp only [Arg.eval_v, setS, Function.update_of_ne hyx, hy]
    exact abs_natCast_lt hNO
  · rw [hN'] at hj
    refine ⟨safe_opG hgτ z .mul trivial (Arg.ok_c (by simp; omega)) ?_ (fun h => absurd h not_divmod_mul), ?_⟩
    · simp only [Arg.eval_v, Arg.eval_c, Op.f, hτ.1]
      rw [show (((2 ^ j : ℕ) : ℤ) * 2) = ((2 ^ (j + 1) : ℕ) : ℤ) by push_cast; ring]
      exact abs_natCast_lt ((Nat.pow_le_pow_right (by norm_num) hj).trans_lt hN)
    · simp only [exec_op, setS, Function.update_of_ne hxz, hτ.2]
      rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl]
      exact abs_natCast_lt (by omega)

theorem dbl_loop_steps (L : ℕ) (x y z : Fin 40) (hyx : y ≠ x) (τ : St 40 6) (N : ℕ) (hy : τ.s y = N) :
    (HS.loop x (.v y) (.op z .mul (.v z) (.c 2)) : HS 40 6).steps L τ ≤ 20 + N * 92 := by
  have hN' : ((Arg.v y : Arg 40).eval (setS τ x 0).s).toNat = N := by
    simp [setS, Function.update_of_ne hyx, hy]
  have := steps_loop_le L x (.v y) (.op z .mul (.v z) (.c 2)) τ (fun _ _ => True) trivial
    (fun _ _ _ _ => trivial) 80 (fun _ _ _ _ => by simp [HS.steps])
  rw [hN'] at this
  exact this

/-! ### The residual degrees -/

theorem degInner_safe {n d E A u O L : ℕ} (B : ParseOK n d E A u O L) {v : ℕ} (i : ℕ) (hi : i < n) (τ : St 40 6)
    (hg : Good O L τ) (h : InInv n E A v i τ) : degInner.Safe O L τ ∧ |(degInner.exec τ).s 29 + 1| < O := by
  have hO1 := B.O1
  have hO2 := B.O2
  have hn := B.hn
  have hE := B.hE
  have hA := B.hA
  obtain ⟨h38, h29, h22, h21, h31⟩ := h
  have hrd := rdC_le E A n v i
  refine ⟨?_, ?_⟩
  swap
  · rw [exec_s_frame 29 degInner τ (by decide), h29]
    rw [show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; rfl]
    exact abs_natCast_lt (by omega)
  unfold degInner
  refine safe_seqG hO1 hg (safe_opG hg 23 .mod trivial (Arg.ok_c (by simp; omega)) ?_ (fun _ => by simp))
    fun g1 => ?_
  · simp only [Arg.eval_v, Arg.eval_c, Op.f, h22]
    rw [show (((E / 2 ^ i : ℕ) : ℤ) % 2) = ((E / 2 ^ i % 2 : ℕ) : ℤ) by norm_cast]
    exact abs_natCast_lt (by omega)
  set τ1 := (HS.op 23 .mod (.v 22) (.c 2) : HS 40 6).exec τ with hτ1
  have a23 : τ1.s 23 = ((E / 2 ^ i % 2 : ℕ) : ℤ) := by
    simp only [τ1, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS_s_self, h22]; norm_cast
  have a21 : τ1.s 21 = ((A / 2 ^ (i * n + v) : ℕ) : ℤ) := by simp [τ1, setS, Function.update_apply, h21]
  refine safe_seqG hO1 g1 (safe_opG g1 20 .mod trivial (Arg.ok_c (by simp; omega)) ?_ (fun _ => by simp))
    fun g2 => ?_
  · simp only [Arg.eval_v, Arg.eval_c, Op.f, a21]
    rw [show (((A / 2 ^ (i * n + v) : ℕ) : ℤ) % 2) = ((A / 2 ^ (i * n + v) % 2 : ℕ) : ℤ) by norm_cast]
    exact abs_natCast_lt (by omega)
  set τ2 := (HS.op 20 .mod (.v 21) (.c 2) : HS 40 6).exec τ1 with hτ2
  have b20 : τ2.s 20 = ((A / 2 ^ (i * n + v) % 2 : ℕ) : ℤ) := by
    simp only [τ2, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS_s_self, a21]; norm_cast
  have b23 : τ2.s 23 = ((E / 2 ^ i % 2 : ℕ) : ℤ) := by simp [τ2, setS, Function.update_apply, a23]
  have hb1 : E / 2 ^ i % 2 * (A / 2 ^ (i * n + v) % 2) ≤ 1 := by
    have h1 : E / 2 ^ i % 2 ≤ 1 := by omega
    have h2 : A / 2 ^ (i * n + v) % 2 ≤ 1 := by omega
    calc E / 2 ^ i % 2 * (A / 2 ^ (i * n + v) % 2) ≤ 1 * 1 := Nat.mul_le_mul h1 h2
      _ = 1 := by norm_num
  refine safe_seqG hO1 g2 (safe_opG g2 23 .mul trivial trivial ?_ (fun h => absurd h not_divmod_mul))
    fun g3 => ?_
  · simp only [Arg.eval_v, Op.f, b23, b20]; rw [← Nat.cast_mul]
    exact abs_natCast_lt (by omega)
  set τ3 := (HS.op 23 .mul (.v 23) (.v 20) : HS 40 6).exec τ2 with hτ3
  have c23 : τ3.s 23 = ((E / 2 ^ i % 2 * (A / 2 ^ (i * n + v) % 2) : ℕ) : ℤ) := by
    simp [τ3, setS, Op.f, b23, b20]
  have c31 : τ3.s 31 = ((rdC E A n v i : ℕ) : ℤ) := by simp [τ3, τ2, τ1, setS, Function.update_apply, h31]
  refine safe_seqG hO1 g3 (safe_opG g3 31 .add trivial trivial ?_ (fun h => absurd h not_divmod_add))
    fun g4 => ?_
  · simp only [Arg.eval_v, Op.f, c31, c23]; rw [← Nat.cast_add]
    exact abs_natCast_lt (by omega)
  set τ4 := (HS.op 31 .add (.v 31) (.v 23) : HS 40 6).exec τ3 with hτ4
  have d22 : τ4.s 22 = ((E / 2 ^ i : ℕ) : ℤ) := by simp [τ4, τ3, τ2, τ1, setS, Function.update_apply, h22]
  refine safe_seqG hO1 g4 (safe_opG g4 22 .div trivial (Arg.ok_c (by simp; omega)) ?_ (fun _ => by simp))
    fun g5 => ?_
  · simp only [Arg.eval_v, Arg.eval_c, Op.f, d22]
    rw [show (((E / 2 ^ i : ℕ) : ℤ) / 2) = ((E / 2 ^ i / 2 : ℕ) : ℤ) by norm_cast]
    exact abs_natCast_lt (((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)).trans_lt hE)
  set τ5 := (HS.op 22 .div (.v 22) (.c 2) : HS 40 6).exec τ4 with hτ5
  have e21 : τ5.s 21 = ((A / 2 ^ (i * n + v) : ℕ) : ℤ) := by
    simp [τ5, τ4, τ3, τ2, setS, Function.update_apply, a21]
  have e38 : τ5.s 38 = ((2 ^ n : ℕ) : ℤ) := by simp [τ5, τ4, τ3, τ2, τ1, setS, Function.update_apply, h38]
  refine safe_opG g5 21 .div trivial trivial ?_ (fun _ => ?_)
  · simp only [Arg.eval_v, Op.f, e21, e38]; rw [← Int.natCast_div]
    exact abs_natCast_lt (((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)).trans_lt hA)
  · simp only [Arg.eval_v, e38]; exact_mod_cast Nat.two_pow_pos n

set_option maxHeartbeats 2000000 in
theorem degBody_safe {n d E A u O L : ℕ} (B : ParseOK n d E A u O L) (p : ℕ) (hp : p < (resL E n).length)
    (τ : St 40 6) (hg : Good O L τ) (h : DegInv n d E A u p τ) :
    degBody.Safe O L τ ∧ |(degBody.exec τ).s 28 + 1| < O := by
  have hO1 := B.O1
  have hO2 := B.O2
  have hn := B.hn
  have hnL := B.hnL
  have hpn := B.hpn
  have hd := B.hd
  have hE := B.hE
  have hA := B.hA
  have hlen := resL_len_le E n
  obtain ⟨hin, h28, h0, h38, h5, hy⟩ := h
  set vv := (resL E n)[p] with hvv
  have hvn : vv < n := resL_lt vv (List.getElem_mem _)
  refine ⟨?_, ?_⟩
  swap
  · rw [exec_s_frame 28 degBody τ (by decide), h28]
    rw [show ((p : ℤ) + 1) = ((p + 1 : ℕ) : ℤ) by push_cast; rfl]
    exact abs_natCast_lt (by omega)
  unfold degBody
  refine safe_seqG hO1 hg (safe_getG hg 30 5 trivial (by simp [h28]) (by simp [h28]; omega)) fun g1 => ?_
  set τ1 := (HS.get 30 5 (.v 28) : HS 40 6).exec τ with hτ1
  have a30 : τ1.s 30 = vv := by
    simp only [τ1, exec_get, setS_s_self, Arg.eval_v, h28, Int.toNat_natCast]; exact h5 p hp
  refine safe_seqG hO1 g1 (safe_opG g1 39 .add (Arg.ok_c (by simp; omega)) (Arg.ok_c (by simp; omega))
    (by simp [Op.f]; omega) (fun h => absurd h not_divmod_add)) fun g2 => ?_
  set τ2 := (HS.op 39 .add (.c 1) (.c 0) : HS 40 6).exec τ1 with hτ2
  have b30 : τ2.s 30 = vv := by simp [τ2, setS, Function.update_apply, a30]
  have b39 : τ2.s 39 = 1 := by simp [τ2, setS, Op.f]
  have hpv : 2 ^ vv < O := (Nat.pow_le_pow_right (by norm_num) hvn.le).trans_lt hpn
  refine safe_seqG hO1 g2 (dbl_loop_safe hO1 (by omega) (by decide) (by decide) (by decide) τ2 g2 vv b30 b39 hpv)
    fun g3 => ?_
  obtain ⟨c39, cA⟩ := dbl_loop (x := 29) (y := 30) (z := 39) (by decide) (by decide) (by decide) τ2 vv b30
  set τ3 := (HS.loop 29 (.v 30) (.op 39 .mul (.v 39) (.c 2)) : HS 40 6).exec τ2 with hτ3
  have f3 : ∀ x : Fin 40, x ≠ 29 → x ≠ 39 → τ3.s x = τ2.s x := fun x h1 h2 => exec_s_frame x _ τ2 (by
    simp [HS.wS, h1.symm, h2.symm])
  have d39 : τ3.s 39 = ((2 ^ vv : ℕ) : ℤ) := by rw [c39, b39]; push_cast; ring
  have e35 : τ3.s 35 = A := by rw [f3 35 (by decide) (by decide)]; simp [τ2, τ1, setS, Function.update_apply, hin.hA]
  refine safe_seqG hO1 g3 (safe_opG g3 21 .div trivial trivial ?_ (fun _ => ?_)) fun g4 => ?_
  · simp only [Arg.eval_v, Op.f, e35, d39]; rw [← Int.natCast_div]
    exact abs_natCast_lt ((Nat.div_le_self _ _).trans_lt hA)
  · simp only [Arg.eval_v, d39]; exact_mod_cast Nat.two_pow_pos vv
  set τ4 := (HS.op 21 .div (.v 35) (.v 39) : HS 40 6).exec τ3 with hτ4
  have g34 : τ3.s 34 = E := by rw [f3 34 (by decide) (by decide)]; simp [τ2, τ1, setS, Function.update_apply, hin.hE]
  refine safe_seqG hO1 g4 (safe_opG g4 22 .add trivial (Arg.ok_c (by simp; omega)) ?_
    (fun h => absurd h not_divmod_add)) fun g5 => ?_
  · simp only [Arg.eval_v, Arg.eval_c, Op.f, add_zero]
    rw [show τ4.s 34 = E by simp [τ4, setS, Function.update_apply, g34]]
    exact abs_natCast_lt hE
  set τ5 := (HS.op 22 .add (.v 34) (.c 0) : HS 40 6).exec τ4 with hτ5
  refine safe_seqG hO1 g5 (safe_opG g5 31 .add (Arg.ok_c (by simp; omega)) (Arg.ok_c (by simp; omega))
    (by simp [Op.f]; omega) (fun h => absurd h not_divmod_add)) fun g6 => ?_
  set τ6 := (HS.op 31 .add (.c 0) (.c 0) : HS 40 6).exec τ5 with hτ6
  -- the incidence loop
  have g38 : τ3.s 38 = ((2 ^ n : ℕ) : ℤ) := by
    rw [f3 38 (by decide) (by decide)]; simp [τ2, τ1, setS, Function.update_apply, h38]
  have g32 : τ3.s 32 = n := by rw [f3 32 (by decide) (by decide)]; simp [τ2, τ1, setS, Function.update_apply, hin.hn]
  have g33 : τ3.s 33 = d := by rw [f3 33 (by decide) (by decide)]; simp [τ2, τ1, setS, Function.update_apply, hin.hd]
  have g28 : τ3.s 28 = p := by rw [f3 28 (by decide) (by decide)]; simp [τ2, τ1, setS, Function.update_apply, h28]
  have e21 : τ4.s 21 = ((A / 2 ^ (0 * n + vv) : ℕ) : ℤ) := by
    simp only [τ4, exec_op, Arg.eval_v, Op.f, setS_s_self, e35, d39]; rw [Int.natCast_div]; simp
  have hI0 : InInv n E A vv 0 (setS τ6 29 0) := by
    refine ⟨?_, by simp, ?_, ?_, ?_⟩
    · simp [τ6, τ5, τ4, setS, Function.update_apply, g38]
    · simp [τ6, τ5, τ4, setS, Function.update_apply, g34, Op.f]
    · simp only [setS, Function.update_apply, show (21 : Fin 40) ≠ 29 by decide, if_false, τ6, τ5,
        show (21 : Fin 40) ≠ 31 by decide, show (21 : Fin 40) ≠ 22 by decide]
      exact e21
    · simp [τ6, setS, Function.update_apply, Op.f, rdC]
  have hN6 : ((Arg.v 32 : Arg 40).eval (setS τ6 29 0).s).toNat = n := by
    simp [setS, Function.update_apply, τ6, τ5, τ4, g32]
  refine safe_seqG hO1 g6 (safe_loopG hO1 29 (.v 32) degInner τ6 g6 (InInv n E A vv) hI0
    (fun i σ _ hσ => degInner_exec σ hσ) ?_ (fun i σ hi hσ hgσ => degInner_safe B i (by rw [hN6] at hi; exact hi)
      σ hgσ hσ)) fun g7 => ?_
  · rw [show ((Arg.v 32 : Arg 40).eval (setS τ6 29 0).s) = (n : ℤ) by
      simp [setS, Function.update_apply, τ6, τ5, τ4, g32]]
    exact abs_natCast_lt (by omega)
  have hI := loop_result 29 (.v 32) degInner τ6 (InInv n E A vv) hI0 (fun i σ _ hσ => degInner_exec σ hσ)
  rw [hN6] at hI
  set τ7 := (HS.loop 29 (.v 32) degInner : HS 40 6).exec τ6 with hτ7
  have f7 : ∀ x : Fin 40, x ∈ ({28, 33} : Finset (Fin 40)) → τ7.s x = τ6.s x := fun x hx =>
    exec_s_frame x _ τ6 (by fin_cases hx <;> decide)
  have h31 : τ7.s 31 = ((rdC E A n vv n : ℕ) : ℤ) := hI.2.2.2.2
  have h33 : τ7.s 33 = d := by rw [f7 33 (by decide)]; simp [τ6, τ5, τ4, setS, Function.update_apply, g33]
  have h28' : τ7.s 28 = p := by rw [f7 28 (by decide)]; simp [τ6, τ5, τ4, setS, Function.update_apply, g28]
  have hrd := rdC_le E A n vv n
  refine safe_seqG hO1 g7 (safe_opG g7 20 .lt trivial trivial (abs_ite_lt hO2 _)
    (fun h => absurd h not_divmod_lt)) fun g8 => ?_
  set τ8 := (HS.op 20 .lt (.v 33) (.v 31) : HS 40 6).exec τ7 with hτ8
  have i33 : τ8.s 33 = d := by simp [τ8, setS, Function.update_apply, h33]
  have i31 : τ8.s 31 = ((rdC E A n vv n : ℕ) : ℤ) := by simp [τ8, setS, Function.update_apply, h31]
  have i28 : τ8.s 28 = p := by simp [τ8, setS, Function.update_apply, h28']
  refine safe_seqG hO1 g8 (safe_iteG g8 trivial ?_) fun g9 => ?_
  · split_ifs
    · exact safe_opG g8 31 .add (Arg.ok_c (by simp; omega)) (Arg.ok_c (by simp; omega)) (by simp [Op.f]; omega)
        (fun h => absurd h not_divmod_add)
    · refine safe_opG g8 31 .sub trivial trivial ?_ (fun h => absurd h not_divmod_sub)
      simp only [Arg.eval_v, Op.f, i33, i31]
      rw [abs_lt]; constructor <;> omega
  · have j28 : ((HS.ite (.v 20) (.op 31 .add (.c 0) (.c 0)) (.op 31 .sub (.v 33) (.v 31)) : HS 40 6).exec τ8).s 28
        = p := by rw [exec_s_frame 28 _ τ8 (by decide), i28]
    exact safe_putG g9 0 trivial trivial (by simp only [Arg.eval_v, j28]; positivity)
      (by simp only [Arg.eval_v, j28]; exact_mod_cast (by omega : p < L))


end HL

end RM

end RegularSampling
