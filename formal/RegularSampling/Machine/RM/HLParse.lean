/-
  Certified numerics on the machine: reading a node in HL.

  Layout as `HLCB` (40 variables, 6 arrays); inputs `32 n, 33 d, 34 E = encE, 35 A = encA, 36 u` (the exposed vertex).
  The program `parseP` writes
  * the residual vertices `resL E n` into array `5` and their number `m` into variable `0` (`resB`);
  * their residual degrees `rdY n d E A` into array `0` (`degB`);
  * the candidate positions `clL n d E A u` (positions whose vertex is not `u` and has positive residual degree)
    into array `3`, and their number into variable `24` (`clB`).
  It only writes variables `0, 20–24, 28–31, 38, 39` and arrays `0, 3, 5`.
-/
import RegularSampling.Machine.RM.HLCBSafe
import RegularSampling.Full.BaseIO

namespace RegularSampling

namespace RM

namespace HL

open Num FullParams Comp

/-! ### Math -/

/-- The residual vertex at position `p`. -/
def resR (E n p : ℕ) : ℕ := (resL E n).getD p 0

/-- The candidate positions: residual vertices other than `u` of positive residual degree. -/
def clL (n d E A u : ℕ) : List ℕ :=
  (List.range (resL E n).length).filter fun p => resR E n p ≠ u ∧ 0 < rdY n d E A (resR E n p)

/-! ### The inputs -/

structure PIn (n d E A u : ℕ) (τ : St 40 6) : Prop where
  hn : τ.s 32 = n
  hd : τ.s 33 = d
  hE : τ.s 34 = E
  hA : τ.s 35 = A
  hu : τ.s 36 = u

theorem PIn.of_frame {n d E A u : ℕ} {τ τ' : St 40 6} (h : PIn n d E A u τ)
    (fr : ∀ x : Fin 40, x ∈ ({32, 33, 34, 35, 36} : Finset (Fin 40)) → τ'.s x = τ.s x) : PIn n d E A u τ' :=
  ⟨(fr 32 (by decide)).trans h.hn, (fr 33 (by decide)).trans h.hd, (fr 34 (by decide)).trans h.hE,
    (fr 35 (by decide)).trans h.hA, (fr 36 (by decide)).trans h.hu⟩

/-! ### The residual vertices -/

/-- One vertex: if bit `i` of `E` is zero, append `i`. -/
def resBody : HS 40 6 :=
  .seq (.op 39 .div (.v 34) (.v 38)) (.seq (.op 39 .mod (.v 39) (.c 2)) (.seq (.op 29 .eq (.v 39) (.c 0))
    (.seq (.ite (.v 29) (.seq (.put 5 (.v 0) (.v 28)) (.op 0 .add (.v 0) (.c 1))) .skip)
      (.op 38 .mul (.v 38) (.c 2)))))

/-- `R := resL E n`, `m := |R|`. -/
def resB : HS 40 6 :=
  .seq (.op 0 .add (.c 0) (.c 0)) (.seq (.op 38 .add (.c 1) (.c 0)) (.loop 28 (.v 32) resBody))

def ResInv (n d E A u : ℕ) (i : ℕ) (τ : St 40 6) : Prop :=
  PIn n d E A u τ ∧ τ.s 28 = i ∧ τ.s 0 = (resL E i).length ∧ τ.s 38 = ((2 ^ i : ℕ) : ℤ) ∧
    ∀ p (hp : p < (resL E i).length), τ.A 5 p = (resL E i)[p]

theorem resBody_exec {n d E A u i : ℕ} (τ : St 40 6) (h : ResInv n d E A u i τ) :
    ResInv n d E A u (i + 1) (HS.body 28 resBody τ) ∧ (∀ B : Fin 6, B ≠ 5 → (HS.body 28 resBody τ).A B = τ.A B) := by
  obtain ⟨hin, h28, h0, h38, h5⟩ := h
  have hfr : ∀ x : Fin 40, x ∈ ({32, 33, 34, 35, 36} : Finset (Fin 40)) →
      (HS.body 28 resBody τ).s x = τ.s x := fun x hx => by
    simp only [HS.body]
    rw [setS_s_ne _ (by fin_cases hx <;> decide), exec_s_frame x resBody τ (by fin_cases hx <;> decide)]
  have hA : ∀ B : Fin 6, B ≠ 5 → (HS.body 28 resBody τ).A B = τ.A B := fun B hB => by
    simp only [HS.body, setS_A]
    exact exec_A_frame B resBody τ (by fin_cases B <;> simp_all <;> decide)
  set τ1 := (HS.op 39 .div (.v 34) (.v 38) : HS 40 6).exec τ with hτ1
  have a39 : τ1.s 39 = ((E / 2 ^ i : ℕ) : ℤ) := by
    simp only [τ1, exec_op, Arg.eval_v, Op.f, setS_s_self, hin.hE, h38]; rw [Int.natCast_div]
  set τ2 := (HS.op 39 .mod (.v 39) (.c 2) : HS 40 6).exec τ1 with hτ2
  have b39 : τ2.s 39 = ((E / 2 ^ i % 2 : ℕ) : ℤ) := by
    simp only [τ2, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS_s_self, a39]; norm_cast
  set τ3 := (HS.op 29 .eq (.v 39) (.c 0) : HS 40 6).exec τ2 with hτ3
  have c29 : τ3.s 29 = if E / 2 ^ i % 2 = 0 then 1 else 0 := by
    simp only [τ3, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS_s_self, b39]
    by_cases hb : E / 2 ^ i % 2 = 0
    · rw [if_pos (by rw [hb]; rfl), if_pos hb]
    · rw [if_neg (by exact_mod_cast hb), if_neg hb]
  have c0 : τ3.s 0 = (resL E i).length := by simp [τ3, τ2, τ1, setS, Function.update_apply, h0]
  have c28 : τ3.s 28 = i := by simp [τ3, τ2, τ1, setS, Function.update_apply, h28]
  have c38 : τ3.s 38 = ((2 ^ i : ℕ) : ℤ) := by simp [τ3, τ2, τ1, setS, Function.update_apply, h38]
  have cA : τ3.A = τ.A := rfl
  have e : HS.body 28 resBody τ = setS ((HS.op 38 .mul (.v 38) (.c 2) : HS 40 6).exec
      ((HS.ite (.v 29) (.seq (.put 5 (.v 0) (.v 28)) (.op 0 .add (.v 0) (.c 1))) .skip : HS 40 6).exec τ3)) 28
      (((HS.op 38 .mul (.v 38) (.c 2) : HS 40 6).exec
      ((HS.ite (.v 29) (.seq (.put 5 (.v 0) (.v 28)) (.op 0 .add (.v 0) (.c 1))) .skip : HS 40 6).exec τ3)).s 28 + 1) :=
    rfl
  refine ⟨⟨hin.of_frame hfr, ?_, ?_, ?_, ?_⟩, hA⟩
  · rw [e]; simp only [setS_s_self]
    by_cases hb : E / 2 ^ i % 2 = 0
    · rw [exec_ite, if_pos (by rw [Arg.eval_v, c29, if_pos hb]; norm_num)]
      simp [setS, setA, Function.update_apply, c28]
    · rw [exec_ite, if_neg (by rw [Arg.eval_v, c29, if_neg hb]; norm_num)]
      simp [setS, Function.update_apply, c28]
  · rw [e, resL_succ]
    by_cases hb : E / 2 ^ i % 2 = 0
    · rw [exec_ite, if_pos (by rw [Arg.eval_v, c29, if_pos hb]; norm_num), if_pos hb]
      simp [setS, setA, Function.update_apply, c0, Op.f]
    · rw [exec_ite, if_neg (by rw [Arg.eval_v, c29, if_neg hb]; norm_num), if_neg hb]
      simp [setS, Function.update_apply, c0]
  · rw [e]
    by_cases hb : E / 2 ^ i % 2 = 0
    · rw [exec_ite, if_pos (by rw [Arg.eval_v, c29, if_pos hb]; norm_num)]
      simp [setS, setA, Function.update_apply, c38, pow_succ, Op.f]
    · rw [exec_ite, if_neg (by rw [Arg.eval_v, c29, if_neg hb]; norm_num)]
      simp [setS, Function.update_apply, c38, pow_succ, Op.f]
  · intro p hp
    rw [e]
    by_cases hb : E / 2 ^ i % 2 = 0
    · have hp' : p < (resL E i).length + 1 := by rw [resL_succ, if_pos hb] at hp; simpa using hp
      rw [exec_ite, if_pos (by rw [Arg.eval_v, c29, if_pos hb]; norm_num)]
      simp only [exec_seq, exec_put, exec_op, setS_A, Arg.eval_v, c0, c28, Int.toNat_natCast, setA,
        Function.update_self]
      have hR : (resL E (i + 1))[p]'hp = (resL E i ++ [i])[p]'(by simpa using hp') := by
        simp only [resL_succ, if_pos hb]
      rw [hR]
      by_cases hpl : p = (resL E i).length
      · subst hpl; simp
      · rw [Function.update_of_ne hpl, List.getElem_append_left (by omega), ← h5 p (by omega)]
        rfl
    · have hp' : p < (resL E i).length := by rw [resL_succ, if_neg hb] at hp; simpa using hp
      rw [exec_ite, if_neg (by rw [Arg.eval_v, c29, if_neg hb]; norm_num)]
      simp only [exec_skip, exec_op, setS_A]
      have hR : (resL E (i + 1))[p]'hp = (resL E i)[p]'hp' := by
        simp only [resL_succ, if_neg hb, List.append_nil]
      rw [hR, ← h5 p hp']
      rfl

theorem resB_exec {n d E A u : ℕ} (τ : St 40 6) (h : PIn n d E A u τ) :
    PIn n d E A u (resB.exec τ) ∧ (resB.exec τ).s 0 = (resL E n).length ∧
      ∀ p (hp : p < (resL E n).length), (resB.exec τ).A 5 p = (resL E n)[p] := by
  set τ1 := (HS.op 38 .add (.c 1) (.c 0) : HS 40 6).exec ((HS.op 0 .add (.c 0) (.c 0) : HS 40 6).exec τ) with hτ1
  have h1 : PIn n d E A u τ1 := h.of_frame (fun x hx => by fin_cases hx <;> simp [τ1, setS, Function.update_apply])
  have hN : ((Arg.v 32 : Arg 40).eval (setS τ1 28 0).s).toNat = n := by
    simp [setS, Function.update_apply, h1.hn]
  have h0 : ResInv n d E A u 0 (setS τ1 28 0) := by
    refine ⟨h1.of_frame (fun x hx => by fin_cases hx <;> simp [setS, Function.update_apply]), by simp, ?_, ?_,
      fun p hp => by simp [resL] at hp⟩
    · simp [τ1, setS, Function.update_apply, Op.f, resL]
    · simp [τ1, setS, Function.update_apply, Op.f]
  have hres := loop_result 28 (.v 32) resBody τ1 (ResInv n d E A u) h0 (fun i σ _ hσ => (resBody_exec σ hσ).1)
  rw [hN] at hres
  exact ⟨hres.1, hres.2.2.1, hres.2.2.2.2⟩

/-! ### Powers of two by doubling -/

theorem dbl_loop {x y z : Fin 40} (hxz : x ≠ z) (hyx : y ≠ x) (hyz : y ≠ z) (τ : St 40 6) (N : ℕ)
    (hy : τ.s y = N) : ((HS.loop x (.v y) (.op z .mul (.v z) (.c 2)) : HS 40 6).exec τ).s z = τ.s z * 2 ^ N ∧
      ((HS.loop x (.v y) (.op z .mul (.v z) (.c 2)) : HS 40 6).exec τ).A = τ.A := by
  have hN : ((Arg.v y : Arg 40).eval (setS τ x 0).s).toNat = N := by
    simp [setS, Function.update_of_ne hyx, hy]
  have hres := loop_result x (.v y) (.op z .mul (.v z) (.c 2)) τ
    (fun j τ' => τ'.s z = τ.s z * 2 ^ j ∧ τ'.A = τ.A)
    ⟨by simp [setS, Function.update_of_ne (Ne.symm hxz)], rfl⟩ (fun j τ' _ hτ => ⟨?_, ?_⟩)
  · rw [hN] at hres; exact hres
  · simp only [HS.body, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS, Function.update_of_ne (Ne.symm hxz),
      Function.update_self, hτ.1, pow_succ]
    ring
  · simp [HS.body, setS, hτ.2]

/-! ### The residual degrees -/

/-- One term of the incidence count: `cnt += (ee mod 2)(aa mod 2)`, `ee := ee / 2`, `aa := aa / 2^n`. -/
def degInner : HS 40 6 :=
  .seq (.op 23 .mod (.v 22) (.c 2)) (.seq (.op 20 .mod (.v 21) (.c 2)) (.seq (.op 23 .mul (.v 23) (.v 20))
    (.seq (.op 31 .add (.v 31) (.v 23)) (.seq (.op 22 .div (.v 22) (.c 2)) (.op 21 .div (.v 21) (.v 38))))))

def InInv (n E A v : ℕ) (i : ℕ) (τ : St 40 6) : Prop :=
  τ.s 38 = ((2 ^ n : ℕ) : ℤ) ∧ τ.s 29 = i ∧ τ.s 22 = ((E / 2 ^ i : ℕ) : ℤ) ∧
    τ.s 21 = ((A / 2 ^ (i * n + v) : ℕ) : ℤ) ∧ τ.s 31 = ((rdC E A n v i : ℕ) : ℤ)

theorem rdC_succ (E A n v i : ℕ) :
    rdC E A n v (i + 1) = rdC E A n v i + E / 2 ^ i % 2 * (A / 2 ^ (i * n + v) % 2) := by
  unfold rdC; rw [Finset.sum_range_succ]

theorem degInner_exec {n E A v i : ℕ} (τ : St 40 6) (h : InInv n E A v i τ) :
    InInv n E A v (i + 1) (HS.body 29 degInner τ) := by
  obtain ⟨h38, h29, h22, h21, h31⟩ := h
  have e1 : (E / 2 ^ i / 2 : ℕ) = E / 2 ^ (i + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
  have e2 : (A / 2 ^ (i * n + v) / 2 ^ n : ℕ) = A / 2 ^ ((i + 1) * n + v) := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; ring
  unfold degInner
  simp only [HS.body, exec_seq, exec_op, Arg.eval_v, Arg.eval_c, Op.f]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [setS, Function.update_apply, h38]
  · simp [setS, Function.update_apply, h29]
  · simp only [setS, Function.update_apply]
    simp only [show (22 : Fin 40) ≠ 29 by decide, show (22 : Fin 40) ≠ 21 by decide, if_false, if_true,
      show (22 : Fin 40) ≠ 31 by decide, show (22 : Fin 40) ≠ 23 by decide, show (22 : Fin 40) ≠ 20 by decide, h22]
    rw [← e1]; push_cast; rfl
  · simp only [setS, Function.update_apply]
    simp only [show (21 : Fin 40) ≠ 29 by decide, if_false, if_true, show (21 : Fin 40) ≠ 22 by decide,
      show (21 : Fin 40) ≠ 31 by decide, show (21 : Fin 40) ≠ 23 by decide, show (21 : Fin 40) ≠ 20 by decide,
      show (38 : Fin 40) ≠ 22 by decide, show (38 : Fin 40) ≠ 31 by decide, show (38 : Fin 40) ≠ 23 by decide,
      show (38 : Fin 40) ≠ 20 by decide, h21, h38]
    rw [← e2]; push_cast; rfl
  · simp only [setS, Function.update_apply]
    simp only [show (31 : Fin 40) ≠ 29 by decide, show (31 : Fin 40) ≠ 21 by decide, show (31 : Fin 40) ≠ 22 by decide,
      if_false, if_true, show (31 : Fin 40) ≠ 23 by decide, show (31 : Fin 40) ≠ 20 by decide,
      show (23 : Fin 40) ≠ 20 by decide, show (20 : Fin 40) ≠ 23 by decide, h31, h22, h21, rdC_succ]
    push_cast; rfl


/-- The residual degree of the vertex at position `p` (variable `28`) into `y_p`. -/
def degBody : HS 40 6 :=
  .seq (.get 30 5 (.v 28)) (.seq (.op 39 .add (.c 1) (.c 0)) (.seq (.loop 29 (.v 30) (.op 39 .mul (.v 39) (.c 2)))
    (.seq (.op 21 .div (.v 35) (.v 39)) (.seq (.op 22 .add (.v 34) (.c 0)) (.seq (.op 31 .add (.c 0) (.c 0))
      (.seq (.loop 29 (.v 32) degInner) (.seq (.op 20 .lt (.v 33) (.v 31))
        (.seq (.ite (.v 20) (.op 31 .add (.c 0) (.c 0)) (.op 31 .sub (.v 33) (.v 31))) (.put 0 (.v 28) (.v 31))))))))))

/-- `2^n` into variable `38`, then the residual degrees. -/
def degB : HS 40 6 :=
  .seq (.op 38 .add (.c 1) (.c 0)) (.seq (.loop 29 (.v 32) (.op 38 .mul (.v 38) (.c 2))) (.loop 28 (.v 0) degBody))

def DegInv (n d E A u : ℕ) (p : ℕ) (τ : St 40 6) : Prop :=
  PIn n d E A u τ ∧ τ.s 28 = p ∧ τ.s 0 = (resL E n).length ∧ τ.s 38 = ((2 ^ n : ℕ) : ℤ) ∧
    (∀ q (hq : q < (resL E n).length), τ.A 5 q = (resL E n)[q]) ∧
    ∀ q < p, τ.A 0 q = rdY n d E A (resR E n q)

theorem resR_eq {E n q : ℕ} (hq : q < (resL E n).length) : resR E n q = (resL E n)[q] := by
  unfold resR; rw [List.getD_eq_getElem]

theorem degBody_exec {n d E A u p : ℕ} (hp : p < (resL E n).length) (τ : St 40 6) (h : DegInv n d E A u p τ) :
    DegInv n d E A u (p + 1) (HS.body 28 degBody τ) := by
  obtain ⟨hin, h28, h0, h38, h5, hy⟩ := h
  set vv := (resL E n)[p] with hvv
  have fr : ∀ x : Fin 40, degBody.wS x = false → (degBody.exec τ).s x = τ.s x := fun x hx =>
    exec_s_frame x degBody τ hx
  have frA : ∀ B : Fin 6, B ≠ 0 → (degBody.exec τ).A B = τ.A B := fun B hB =>
    exec_A_frame B degBody τ (by fin_cases B <;> simp_all <;> decide)
  set τ1 := (HS.get 30 5 (.v 28) : HS 40 6).exec τ with hτ1
  have a30 : τ1.s 30 = vv := by
    simp only [τ1, exec_get, setS_s_self, Arg.eval_v, h28, Int.toNat_natCast]; exact h5 p hp
  set τ2 := (HS.op 39 .add (.c 1) (.c 0) : HS 40 6).exec τ1 with hτ2
  have b39 : τ2.s 39 = 1 := by simp [τ2, setS, Op.f]
  have b30 : τ2.s 30 = vv := by simp [τ2, setS, Function.update_apply, a30]
  obtain ⟨c39, cA⟩ := dbl_loop (x := 29) (y := 30) (z := 39) (by decide) (by decide) (by decide) τ2 vv b30
  set τ3 := (HS.loop 29 (.v 30) (.op 39 .mul (.v 39) (.c 2)) : HS 40 6).exec τ2 with hτ3
  have f3 : ∀ x : Fin 40, x ≠ 29 → x ≠ 39 → τ3.s x = τ2.s x := fun x h1 h2 => exec_s_frame x _ τ2 (by
    simp [HS.wS, h1.symm, h2.symm])
  have d39 : τ3.s 39 = ((2 ^ vv : ℕ) : ℤ) := by rw [c39, b39]; push_cast; ring
  set τ4 := (HS.op 21 .div (.v 35) (.v 39) : HS 40 6).exec τ3 with hτ4
  have e35 : τ3.s 35 = A := by rw [f3 35 (by decide) (by decide)]; simp [τ2, τ1, setS, Function.update_apply, hin.hA]
  have e21 : τ4.s 21 = ((A / 2 ^ (0 * n + vv) : ℕ) : ℤ) := by
    simp only [τ4, exec_op, Arg.eval_v, Op.f, setS_s_self, e35, d39]; rw [Int.natCast_div]; simp
  set τ5 := (HS.op 22 .add (.v 34) (.c 0) : HS 40 6).exec τ4 with hτ5
  set τ6 := (HS.op 31 .add (.c 0) (.c 0) : HS 40 6).exec τ5 with hτ6
  have g34 : τ3.s 34 = E := by rw [f3 34 (by decide) (by decide)]; simp [τ2, τ1, setS, Function.update_apply, hin.hE]
  have g38 : τ3.s 38 = ((2 ^ n : ℕ) : ℤ) := by
    rw [f3 38 (by decide) (by decide)]; simp [τ2, τ1, setS, Function.update_apply, h38]
  have g32 : τ3.s 32 = n := by rw [f3 32 (by decide) (by decide)]; simp [τ2, τ1, setS, Function.update_apply, hin.hn]
  have g33 : τ3.s 33 = d := by rw [f3 33 (by decide) (by decide)]; simp [τ2, τ1, setS, Function.update_apply, hin.hd]
  have g28 : τ3.s 28 = p := by rw [f3 28 (by decide) (by decide)]; simp [τ2, τ1, setS, Function.update_apply, h28]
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
  have hI := loop_result 29 (.v 32) degInner τ6 (InInv n E A vv) hI0 (fun i σ _ hσ => degInner_exec σ hσ)
  rw [hN6] at hI
  set τ7 := (HS.loop 29 (.v 32) degInner : HS 40 6).exec τ6 with hτ7
  have f7 : ∀ x : Fin 40, x ∈ ({28, 33} : Finset (Fin 40)) → τ7.s x = τ6.s x := fun x hx =>
    exec_s_frame x _ τ6 (by fin_cases hx <;> decide)
  have h31 : τ7.s 31 = ((rdC E A n vv n : ℕ) : ℤ) := hI.2.2.2.2
  have h33 : τ7.s 33 = d := by rw [f7 33 (by decide)]; simp [τ6, τ5, τ4, setS, Function.update_apply, g33]
  have h28' : τ7.s 28 = p := by rw [f7 28 (by decide)]; simp [τ6, τ5, τ4, setS, Function.update_apply, g28]
  have hval : (if (d : ℤ) < (rdC E A n vv n : ℕ) then (0 : ℤ) else (d : ℤ) - (rdC E A n vv n : ℕ)) =
      ((d - rdC E A n vv n : ℕ) : ℤ) := by
    split_ifs with hc <;> omega
  set τ8 := (HS.op 20 .lt (.v 33) (.v 31) : HS 40 6).exec τ7 with hτ8
  have i33 : τ8.s 33 = d := by simp [τ8, setS, Function.update_apply, h33]
  have i31 : τ8.s 31 = ((rdC E A n vv n : ℕ) : ℤ) := by simp [τ8, setS, Function.update_apply, h31]
  have i28 : τ8.s 28 = p := by simp [τ8, setS, Function.update_apply, h28']
  have i20 : τ8.s 20 = if (d : ℤ) < (rdC E A n vv n : ℕ) then 1 else 0 := by
    simp only [τ8, exec_op, Arg.eval_v, Op.f, setS_s_self, h33, h31]
  have hite : (HS.ite (.v 20) (.op 31 .add (.c 0) (.c 0)) (.op 31 .sub (.v 33) (.v 31)) : HS 40 6).exec τ8 =
      setS τ8 31 ((d - rdC E A n vv n : ℕ) : ℤ) := by
    rw [exec_ite, ← hval]
    by_cases hc : (d : ℤ) < (rdC E A n vv n : ℕ)
    · rw [if_pos (by rw [Arg.eval_v, i20, if_pos hc]; norm_num), if_pos hc]
      simp [Op.f]
    · rw [if_neg (by rw [Arg.eval_v, i20, if_neg hc]; norm_num), if_neg hc]
      simp [Op.f, i33, i31]
  have hτ7A : τ7.A = τ.A := by
    rw [show τ7.A = τ6.A from funext fun B => exec_A_frame B _ τ6 (by fin_cases B <;> decide)]
    simp [τ6, τ5, τ4, cA, τ2, τ1, setS]
  have e : degBody.exec τ = (HS.put 0 (.v 28) (.v 31) : HS 40 6).exec (setS τ8 31 ((d - rdC E A n vv n : ℕ) : ℤ)) := by
    rw [← hite]; rfl
  have hA0 : (degBody.exec τ).A 0 = Function.update (τ.A 0) p ((d - rdC E A n vv n : ℕ) : ℤ) := by
    rw [e]
    simp only [exec_put, Arg.eval_v, setS_s_self, setA, Function.update_self]
    rw [show (setS τ8 31 ((d - rdC E A n vv n : ℕ) : ℤ)).s 28 = p by
      simp [setS, Function.update_apply, i28]]
    simp only [Int.toNat_natCast]
    rw [show (setS τ8 31 ((d - rdC E A n vv n : ℕ) : ℤ)).A 0 = τ.A 0 by
      simp [setS, τ8, hτ7A]]
  refine ⟨hin.of_frame (fun x hx => ?_), ?_, ?_, ?_, fun q hq => ?_, fun q hq => ?_⟩
  · simp only [HS.body]; rw [setS_s_ne _ (by fin_cases hx <;> decide), fr x (by fin_cases hx <;> decide)]
  · simp only [HS.body, setS_s_self]; rw [fr 28 (by decide), h28]; push_cast; ring
  · simp only [HS.body]; rw [setS_s_ne _ (by decide), fr 0 (by decide), h0]
  · simp only [HS.body]; rw [setS_s_ne _ (by decide), fr 38 (by decide), h38]
  · simp only [HS.body, setS_A]; rw [frA 5 (by decide)]; exact h5 q hq
  · simp only [HS.body, setS_A]; rw [hA0]
    by_cases hqp : q = p
    · subst hqp; rw [Function.update_self, resR_eq hp]; rfl
    · rw [Function.update_of_ne hqp]; exact hy q (by omega)


theorem degB_exec {n d E A u : ℕ} (τ : St 40 6) (h : PIn n d E A u τ) (h0 : τ.s 0 = (resL E n).length)
    (h5 : ∀ q (hq : q < (resL E n).length), τ.A 5 q = (resL E n)[q]) :
    PIn n d E A u (degB.exec τ) ∧ (degB.exec τ).s 0 = (resL E n).length ∧
      (∀ q (hq : q < (resL E n).length), (degB.exec τ).A 5 q = (resL E n)[q]) ∧
      ∀ q < (resL E n).length, (degB.exec τ).A 0 q = rdY n d E A (resR E n q) := by
  set τ1 := (HS.op 38 .add (.c 1) (.c 0) : HS 40 6).exec τ with hτ1
  have a32 : τ1.s 32 = n := by simp [τ1, setS, Function.update_apply, h.hn]
  obtain ⟨b38, bA⟩ := dbl_loop (x := 29) (y := 32) (z := 38) (by decide) (by decide) (by decide) τ1 n a32
  set τ2 := (HS.loop 29 (.v 32) (.op 38 .mul (.v 38) (.c 2)) : HS 40 6).exec τ1 with hτ2
  have f2 : ∀ x : Fin 40, x ≠ 29 → x ≠ 38 → τ2.s x = τ1.s x := fun x h1 h2 => exec_s_frame x _ τ1 (by
    simp [HS.wS, h1.symm, h2.symm])
  have hin2 : PIn n d E A u τ2 := h.of_frame (fun x hx => by
    rw [f2 x (by fin_cases hx <;> decide) (by fin_cases hx <;> decide)]
    fin_cases hx <;> simp [τ1, setS, Function.update_apply])
  have c0 : τ2.s 0 = (resL E n).length := by
    rw [f2 0 (by decide) (by decide)]; simp [τ1, setS, Function.update_apply, h0]
  have c38 : τ2.s 38 = ((2 ^ n : ℕ) : ℤ) := by rw [b38]; simp [τ1, setS, Op.f]
  have cA : τ2.A = τ.A := bA
  have hN : ((Arg.v 0 : Arg 40).eval (setS τ2 28 0).s).toNat = (resL E n).length := by
    simp [setS, Function.update_apply, c0]
  have hI0 : DegInv n d E A u 0 (setS τ2 28 0) :=
    ⟨hin2.of_frame (fun x hx => by fin_cases hx <;> simp [setS, Function.update_apply]), by simp,
      by simp [setS, Function.update_apply, c0], by simp [setS, Function.update_apply, c38],
      fun q hq => by simp [setS, cA, h5 q hq], fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  have hres := loop_result 28 (.v 0) degBody τ2 (DegInv n d E A u) hI0
    (fun p σ hp hσ => degBody_exec (by rw [hN] at hp; exact hp) σ hσ)
  rw [hN] at hres
  exact ⟨hres.1, hres.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2⟩

/-! ### The candidate positions -/

/-- The candidate condition at position `q`. -/
def clCond (n d E A u q : ℕ) : Prop := resR E n q ≠ u ∧ 0 < rdY n d E A (resR E n q)

instance (n d E A u q : ℕ) : Decidable (clCond n d E A u q) := by unfold clCond; infer_instance

/-- The candidate positions below `p`. -/
def clPre (n d E A u p : ℕ) : List ℕ := (List.range p).filter fun q => clCond n d E A u q

theorem clPre_succ (n d E A u p : ℕ) :
    clPre n d E A u (p + 1) = clPre n d E A u p ++ (if clCond n d E A u p then [p] else []) := by
  unfold clPre
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : clCond n d E A u p <;> simp [h]

theorem clL_eq (n d E A u : ℕ) : clL n d E A u = clPre n d E A u (resL E n).length := by
  unfold clL clPre clCond; rfl

/-- Position `p` (variable `28`): append it if its vertex is not `u` and has positive residual degree. -/
def clBody : HS 40 6 :=
  .seq (.get 30 5 (.v 28)) (.seq (.get 31 0 (.v 28)) (.seq (.op 20 .eq (.v 30) (.v 36))
    (.seq (.op 21 .lt (.c 0) (.v 31))
      (.ite (.v 20) .skip (.ite (.v 21) (.seq (.put 3 (.v 24) (.v 28)) (.op 24 .add (.v 24) (.c 1))) .skip)))))

def clB : HS 40 6 := .seq (.op 24 .add (.c 0) (.c 0)) (.loop 28 (.v 0) clBody)

def ClInv (n d E A u : ℕ) (p : ℕ) (τ : St 40 6) : Prop :=
  PIn n d E A u τ ∧ τ.s 28 = p ∧ τ.s 0 = (resL E n).length ∧
    (∀ q (hq : q < (resL E n).length), τ.A 5 q = (resL E n)[q]) ∧
    (∀ q < (resL E n).length, τ.A 0 q = rdY n d E A (resR E n q)) ∧
    τ.s 24 = (clPre n d E A u p).length ∧ ∀ i (hi : i < (clPre n d E A u p).length), τ.A 3 i = (clPre n d E A u p)[i]

theorem clBody_exec {n d E A u p : ℕ} (hp : p < (resL E n).length) (τ : St 40 6) (h : ClInv n d E A u p τ) :
    ClInv n d E A u (p + 1) (HS.body 28 clBody τ) := by
  obtain ⟨hin, h28, h0, h5, hy, h24, h3⟩ := h
  have fr : ∀ x : Fin 40, clBody.wS x = false → (clBody.exec τ).s x = τ.s x := fun x hx =>
    exec_s_frame x clBody τ hx
  have frA : ∀ B : Fin 6, B ≠ 3 → (clBody.exec τ).A B = τ.A B := fun B hB =>
    exec_A_frame B clBody τ (by fin_cases B <;> simp_all <;> decide)
  set τ1 := (HS.get 30 5 (.v 28) : HS 40 6).exec τ with hτ1
  have a30 : τ1.s 30 = resR E n p := by
    simp only [τ1, exec_get, setS_s_self, Arg.eval_v, h28, Int.toNat_natCast]; rw [h5 p hp, resR_eq hp]
  set τ2 := (HS.get 31 0 (.v 28) : HS 40 6).exec τ1 with hτ2
  have b31 : τ2.s 31 = rdY n d E A (resR E n p) := by
    simp only [τ2, exec_get, setS_s_self, Arg.eval_v, Int.toNat_natCast]
    rw [show τ1.s 28 = p by simp [τ1, setS, Function.update_apply, h28], Int.toNat_natCast]
    exact hy p hp
  have b30 : τ2.s 30 = resR E n p := by simp [τ2, setS, Function.update_apply, a30]
  set τ3 := (HS.op 20 .eq (.v 30) (.v 36) : HS 40 6).exec τ2 with hτ3
  set τ4 := (HS.op 21 .lt (.c 0) (.v 31) : HS 40 6).exec τ3 with hτ4
  have d20 : τ4.s 20 = if resR E n p = u then 1 else 0 := by
    simp only [τ4, τ3, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS, Function.update_apply]
    simp only [show (20 : Fin 40) ≠ 21 by decide, if_false, if_true, b30]
    rw [show τ2.s 36 = u by simp [τ2, τ1, setS, Function.update_apply, hin.hu]]
    by_cases e : resR E n p = u <;> simp [e]
  have d21 : τ4.s 21 = if 0 < rdY n d E A (resR E n p) then 1 else 0 := by
    have e31 : τ3.s 31 = rdY n d E A (resR E n p) := by simp [τ3, setS, Function.update_apply, b31]
    simp only [τ4, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS_s_self, e31]
    by_cases e : 0 < rdY n d E A (resR E n p) <;> simp [e]
  have d24 : τ4.s 24 = (clPre n d E A u p).length := by
    simp [τ4, τ3, τ2, τ1, setS, Function.update_apply, h24]
  have d28 : τ4.s 28 = p := by simp [τ4, τ3, τ2, τ1, setS, Function.update_apply, h28]
  have dA : τ4.A = τ.A := rfl
  have e : clBody.exec τ = (HS.ite (.v 20) .skip (.ite (.v 21) (.seq (.put 3 (.v 24) (.v 28))
      (.op 24 .add (.v 24) (.c 1))) .skip) : HS 40 6).exec τ4 := rfl
  -- the effect on `24` and array `3`
  have key : (clBody.exec τ).s 24 = (clPre n d E A u (p + 1)).length ∧
      ∀ i (hi : i < (clPre n d E A u (p + 1)).length), (clBody.exec τ).A 3 i = (clPre n d E A u (p + 1))[i] := by
    rw [e]
    by_cases c1 : resR E n p = u
    · have hc : ¬ clCond n d E A u p := fun hc => hc.1 c1
      rw [exec_ite, if_pos (by rw [Arg.eval_v, d20, if_pos c1]; norm_num), exec_skip]
      simp only [clPre_succ, if_neg hc, List.append_nil]
      exact ⟨d24, fun i hi => by rw [dA]; exact h3 i hi⟩
    · rw [exec_ite, if_neg (by rw [Arg.eval_v, d20, if_neg c1]; norm_num)]
      by_cases c2 : 0 < rdY n d E A (resR E n p)
      · have hc : clCond n d E A u p := ⟨c1, c2⟩
        rw [exec_ite, if_pos (by rw [Arg.eval_v, d21, if_pos c2]; norm_num)]
        simp only [exec_seq, exec_put, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS_s_self, setA_s, d24, d28,
          Int.toNat_natCast]
        simp only [clPre_succ, if_pos hc, List.length_append, List.length_singleton]
        refine ⟨by push_cast; ring, fun i hi => ?_⟩
        simp only [setS_A, setA, Function.update_self]
        by_cases hil : i = (clPre n d E A u p).length
        · subst hil; simp
        · rw [Function.update_of_ne hil, List.getElem_append_left (by omega), dA]
          exact h3 i (by omega)
      · have hc : ¬ clCond n d E A u p := fun hc => c2 hc.2
        rw [exec_ite, if_neg (by rw [Arg.eval_v, d21, if_neg c2]; norm_num), exec_skip]
        simp only [clPre_succ, if_neg hc, List.append_nil]
        exact ⟨d24, fun i hi => by rw [dA]; exact h3 i hi⟩
  refine ⟨hin.of_frame (fun x hx => ?_), ?_, ?_, fun q hq => ?_, fun q hq => ?_, ?_, fun i hi => ?_⟩
  · simp only [HS.body]; rw [setS_s_ne _ (by fin_cases hx <;> decide), fr x (by fin_cases hx <;> decide)]
  · simp only [HS.body, setS_s_self]; rw [fr 28 (by decide), h28]; push_cast; ring
  · simp only [HS.body]; rw [setS_s_ne _ (by decide), fr 0 (by decide), h0]
  · simp only [HS.body, setS_A]; rw [frA 5 (by decide)]; exact h5 q hq
  · simp only [HS.body, setS_A]; rw [frA 0 (by decide)]; exact hy q hq
  · simp only [HS.body]; rw [setS_s_ne _ (by decide)]; exact key.1
  · simp only [HS.body, setS_A]; exact key.2 i hi

theorem clB_exec {n d E A u : ℕ} (τ : St 40 6) (h : PIn n d E A u τ) (h0 : τ.s 0 = (resL E n).length)
    (h5 : ∀ q (hq : q < (resL E n).length), τ.A 5 q = (resL E n)[q])
    (hy : ∀ q < (resL E n).length, τ.A 0 q = rdY n d E A (resR E n q)) :
    ClInv n d E A u (resL E n).length (clB.exec τ) := by
  set τ1 := (HS.op 24 .add (.c 0) (.c 0) : HS 40 6).exec τ with hτ1
  have c0 : τ1.s 0 = (resL E n).length := by simp [τ1, setS, Function.update_apply, h0]
  have hN : ((Arg.v 0 : Arg 40).eval (setS τ1 28 0).s).toNat = (resL E n).length := by
    simp [setS, Function.update_apply, c0]
  have hI0 : ClInv n d E A u 0 (setS τ1 28 0) :=
    ⟨h.of_frame (fun x hx => by fin_cases hx <;> simp [τ1, setS, Function.update_apply]), by simp,
      by simp [setS, Function.update_apply, c0], fun q hq => by simp [τ1, setS, h5 q hq],
      fun q hq => by simp [τ1, setS, hy q hq], by simp [τ1, setS, Function.update_apply, Op.f, clPre],
      fun i hi => by simp [clPre] at hi⟩
  have hres := loop_result 28 (.v 0) clBody τ1 (ClInv n d E A u) hI0
    (fun p σ hp hσ => clBody_exec (by rw [hN] at hp; exact hp) σ hσ)
  rw [hN] at hres
  exact hres

/-! ### The node reader -/

def parseP : HS 40 6 := .seq resB (.seq degB clB)

/-- **The node reader.** -/
theorem parseP_exec {n d E A u : ℕ} (τ : St 40 6) (h : PIn n d E A u τ) :
    PIn n d E A u (parseP.exec τ) ∧ (parseP.exec τ).s 0 = (resL E n).length ∧
      (∀ q < (resL E n).length, (parseP.exec τ).A 0 q = rdY n d E A (resR E n q)) ∧
      (parseP.exec τ).s 24 = (clL n d E A u).length ∧
      ∀ i (hi : i < (clL n d E A u).length), (parseP.exec τ).A 3 i = (clL n d E A u)[i] := by
  obtain ⟨h1, h10, h15⟩ := resB_exec τ h
  obtain ⟨h2, h20, h25, h2y⟩ := degB_exec _ h1 h10 h15
  have h3 := clB_exec _ h2 h20 h25 h2y
  obtain ⟨hin, -, h0, -, hy, h24, hA3⟩ := h3
  exact ⟨hin, h0, hy, h24, hA3⟩


end HL

end RM

end RegularSampling
