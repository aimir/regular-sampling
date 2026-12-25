/-
  Certified numerics on the machine: the parameters of the β* algorithm in HL.

  Layout as `HLCB`. From `m` (variable `0`) and the precision `j` (variable `37`), `parP` writes the parameters of
  `bP c₀ m p`, `p = cbP m j` (`BetaParams`): `1 2^Q, 2 N, 3 W, 4 2^W, 6 L_q, 7 T = bT + 1`, and `27 2^{j+1}`.
  It uses `size` (`sizeB`, by doubling) and powers (`powB`), and writes only variables `1–4, 6–23, 27`.
-/
import RegularSampling.Machine.RM.HLParseSafe
import RegularSampling.Analysis.BetaParams

namespace RegularSampling

namespace RM

namespace HL

open Num FullParams

/-! ### Powers -/

/-- `y := b^e` (counter `i`). -/
def powB (b : ℤ) (e y i : Fin 40) : HS 40 6 := .seq (.op y .add (.c 1) (.c 0)) (.loop i (.v e) (.op y .mul (.v y) (.c b)))

theorem powB_exec (b : ℤ) {e y i : Fin 40} (hey : e ≠ y) (hei : e ≠ i) (hiy : i ≠ y) (τ : St 40 6) (N : ℕ)
    (he : τ.s e = N) : ((powB b e y i).exec τ).s y = b ^ N ∧
      (∀ x : Fin 40, x ≠ y → x ≠ i → ((powB b e y i).exec τ).s x = τ.s x) ∧ ((powB b e y i).exec τ).A = τ.A := by
  set τ1 := (HS.op y .add (.c 1) (.c 0) : HS 40 6).exec τ with hτ1
  have h1e : τ1.s e = N := by simp [τ1, setS, Function.update_of_ne hey, he]
  have hN : ((Arg.v e : Arg 40).eval (setS τ1 i 0).s).toNat = N := by
    simp [setS, Function.update_of_ne hei, h1e]
  have hres := loop_result i (.v e) (.op y .mul (.v y) (.c b)) τ1
    (fun j τ' => τ'.s y = b ^ j ∧ (∀ x : Fin 40, x ≠ y → x ≠ i → τ'.s x = τ1.s x) ∧ τ'.A = τ1.A)
    ⟨by simp [τ1, setS, Function.update_of_ne (Ne.symm hiy), Op.f],
      fun x h1 h2 => by simp [setS, Function.update_of_ne h2], rfl⟩
    (fun j τ' _ hτ => ⟨by
      simp only [HS.body, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS, Function.update_of_ne (Ne.symm hiy),
        Function.update_self, hτ.1, pow_succ],
      fun x h1 h2 => by
        simp only [HS.body, exec_op, setS, Function.update_of_ne h2, Function.update_of_ne h1]; exact hτ.2.1 x h1 h2,
      by simp [HS.body, setS, hτ.2.2]⟩)
  rw [hN] at hres
  refine ⟨hres.1, fun x h1 h2 => ?_, hres.2.2⟩
  show ((HS.loop i (.v e) (.op y .mul (.v y) (.c b))).exec τ1).s x = τ.s x
  rw [hres.2.1 x h1 h2]; simp [τ1, setS, Function.update_of_ne h1]

theorem powB_safe {O L : ℕ} (hO1 : 1 ≤ O) (b : ℤ) (hb : 1 ≤ b) (hbO : b < O) {e y i : Fin 40} (hey : e ≠ y)
    (hei : e ≠ i) (hiy : i ≠ y) (τ : St 40 6) (hg : Good O L τ) (N : ℕ) (he : τ.s e = N) (hN : b ^ N < O)
    (hNO : N < O) : (powB b e y i).Safe O L τ := by
  have hb0 : 0 ≤ b := by omega
  refine safe_seqG hO1 hg (safe_opG hg y .add (Arg.ok_c (by simp; omega)) (Arg.ok_c (by simp; omega))
    (by simp [Op.f]; omega) (fun h => absurd h not_divmod_add)) fun g1 => ?_
  set τ1 := (HS.op y .add (.c 1) (.c 0) : HS 40 6).exec τ with hτ1
  have h1e : τ1.s e = N := by simp [τ1, setS, Function.update_of_ne hey, he]
  have hN' : ((Arg.v e : Arg 40).eval (setS τ1 i 0).s).toNat = N := by
    simp [setS, Function.update_of_ne hei, h1e]
  refine safe_loopG hO1 i (.v e) _ τ1 g1 (fun j τ' => τ'.s y = b ^ j ∧ τ'.s i = j)
    ⟨by simp [τ1, setS, Function.update_of_ne (Ne.symm hiy), Op.f], by simp⟩
    (fun j τ' _ hτ => ⟨by
      simp only [HS.body, exec_op, Arg.eval_v, Arg.eval_c, Op.f, setS, Function.update_of_ne (Ne.symm hiy),
        Function.update_self, hτ.1, pow_succ],
      by simp [HS.body, setS, Function.update_of_ne hiy, hτ.2]⟩) ?_ (fun j τ' hj hτ hgτ => ?_)
  · rw [show ((Arg.v e : Arg 40).eval (setS τ1 i 0).s) = (N : ℤ) by simp [setS, Function.update_of_ne hei, h1e]]
    exact abs_natCast_lt hNO
  · rw [hN'] at hj
    refine ⟨safe_opG hgτ y .mul trivial (Arg.ok_c (by rw [abs_of_nonneg hb0]; exact hbO)) ?_
      (fun h => absurd h not_divmod_mul), ?_⟩
    · simp only [Arg.eval_v, Arg.eval_c, Op.f, hτ.1]
      rw [← pow_succ, abs_of_nonneg (pow_nonneg hb0 _)]
      exact (pow_le_pow_right₀ hb hj).trans_lt hN
    · simp only [exec_op, setS, Function.update_of_ne hiy, hτ.2]
      rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl]
      exact abs_natCast_lt (by omega)

theorem powB_steps (L : ℕ) (b : ℤ) {e y i : Fin 40} (hey : e ≠ y) (hei : e ≠ i) (τ : St 40 6) (N : ℕ)
    (he : τ.s e = N) : (powB b e y i).steps L τ ≤ 100 + N * 92 := by
  set τ1 := (HS.op y .add (.c 1) (.c 0) : HS 40 6).exec τ with hτ1
  have h1e : τ1.s e = N := by simp [τ1, setS, Function.update_of_ne hey, he]
  have hN' : ((Arg.v e : Arg 40).eval (setS τ1 i 0).s).toNat = N := by
    simp [setS, Function.update_of_ne hei, h1e]
  have := steps_loop_le L i (.v e) (.op y .mul (.v y) (.c b)) τ1 (fun _ _ => True) trivial
    (fun _ _ _ _ => trivial) 80 (fun _ _ _ _ => by simp [HS.steps])
  rw [hN'] at this
  show 80 + HS.steps L (HS.loop i (.v e) (.op y .mul (.v y) (.c b))) τ1 ≤ _
  omega

/-! ### Sizes -/

/-- `y := size x` (doubling `pw`, flag `f`, counter `i`). -/
def sizeB (x y pw f i : Fin 40) : HS 40 6 :=
  .seq (.op y .add (.c 0) (.c 0)) (.seq (.op pw .add (.c 1) (.c 0))
    (.loop i (.v x) (.seq (.op f .lt (.v x) (.v pw)) (.ite (.v f) .skip
      (.seq (.op y .add (.v y) (.c 1)) (.op pw .mul (.v pw) (.c 2)))))))

section Size
variable {x y pw f i : Fin 40} (hxy : x ≠ y) (hxpw : x ≠ pw) (hxf : x ≠ f) (hxi : x ≠ i) (hypw : y ≠ pw)
  (hyf : y ≠ f) (hyi : y ≠ i) (hpwf : pw ≠ f) (hpwi : pw ≠ i) (hfi : f ≠ i)
include hxy hxpw hxf hxi hypw hyf hyi hpwf hpwi hfi

/-- The body of the size loop. -/
def sizeBody (x y pw f : Fin 40) : HS 40 6 :=
  .seq (.op f .lt (.v x) (.v pw)) (.ite (.v f) .skip (.seq (.op y .add (.v y) (.c 1)) (.op pw .mul (.v pw) (.c 2))))

omit hxi hyi hpwi hfi in
theorem sizeBody_exec (X j : ℕ) (τ : St 40 6) (hx : τ.s x = X) (hy : τ.s y = min j (Nat.size X))
    (hpw : τ.s pw = ((2 ^ min j (Nat.size X) : ℕ) : ℤ)) :
    ((sizeBody x y pw f).exec τ).s y = min (j + 1) (Nat.size X) ∧
      ((sizeBody x y pw f).exec τ).s pw = ((2 ^ min (j + 1) (Nat.size X) : ℕ) : ℤ) ∧
      (∀ z : Fin 40, z ≠ y → z ≠ pw → z ≠ f → ((sizeBody x y pw f).exec τ).s z = τ.s z) ∧
      ((sizeBody x y pw f).exec τ).A = τ.A := by
  set τ1 := (HS.op f .lt (.v x) (.v pw) : HS 40 6).exec τ with hτ1
  have a1 : τ1.s y = min j (Nat.size X) := by simp [τ1, setS, Function.update_of_ne hyf, hy]
  have a2 : τ1.s pw = ((2 ^ min j (Nat.size X) : ℕ) : ℤ) := by simp [τ1, setS, Function.update_of_ne hpwf, hpw]
  by_cases hj : j < Nat.size X
  · have h2 : 2 ^ j ≤ X := Nat.lt_size.1 hj
    have hm : min j (Nat.size X) = j := min_eq_left hj.le
    have hm1 : min (j + 1) (Nat.size X) = j + 1 := min_eq_left hj
    have hf : τ1.s f = 0 := by
      simp only [τ1, exec_op, Arg.eval_v, Op.f, setS_s_self, hx, hpw, hm]
      rw [if_neg (by exact_mod_cast Nat.not_lt.2 h2)]
    have e : (sizeBody x y pw f).exec τ =
        (HS.seq (.op y .add (.v y) (.c 1)) (.op pw .mul (.v pw) (.c 2)) : HS 40 6).exec τ1 := by
      show (HS.ite (.v f) .skip _).exec τ1 = _
      rw [exec_ite, if_neg (by simp [hf])]
    rw [e]
    simp only [exec_seq, exec_op, Arg.eval_v, Arg.eval_c, Op.f]
    refine ⟨?_, ?_, fun z h1 h2 h3 => ?_, rfl⟩
    · simp [setS, Function.update_of_ne hypw, a1, hm, hm1]
    · simp [setS, Function.update_of_ne (Ne.symm hypw), a2, hm, hm1, pow_succ]
    · simp [setS, Function.update_of_ne h1, Function.update_of_ne h2, τ1, Function.update_of_ne h3]
  · have hm : min j (Nat.size X) = Nat.size X := min_eq_right (by omega)
    have hm1 : min (j + 1) (Nat.size X) = Nat.size X := min_eq_right (by omega)
    have hf : τ1.s f = 1 := by
      simp only [τ1, exec_op, Arg.eval_v, Op.f, setS_s_self, hx, hpw, hm]
      rw [if_pos (by exact_mod_cast Nat.lt_size_self X)]
    have e : (sizeBody x y pw f).exec τ = τ1 := by
      show (HS.ite (.v f) .skip _).exec τ1 = _
      rw [exec_ite, if_pos (by simp [hf])]; rfl
    rw [e, a1, a2, hm, hm1]
    refine ⟨rfl, rfl, fun z h1 h2 h3 => ?_, rfl⟩
    simp [τ1, setS, Function.update_of_ne h3]

theorem sizeB_exec (X : ℕ) (τ : St 40 6) (hx : τ.s x = X) :
    ((sizeB x y pw f i).exec τ).s y = Nat.size X ∧
      (∀ z : Fin 40, z ≠ y → z ≠ pw → z ≠ f → z ≠ i → ((sizeB x y pw f i).exec τ).s z = τ.s z) ∧
      ((sizeB x y pw f i).exec τ).A = τ.A := by
  set τ1 := (HS.op pw .add (.c 1) (.c 0) : HS 40 6).exec ((HS.op y .add (.c 0) (.c 0) : HS 40 6).exec τ) with hτ1
  have h1x : τ1.s x = X := by simp [τ1, setS, Function.update_of_ne hxy, Function.update_of_ne hxpw, hx]
  have hN : ((Arg.v x : Arg 40).eval (setS τ1 i 0).s).toNat = X := by
    simp [setS, Function.update_of_ne hxi, h1x]
  have hres := loop_result i (.v x) (sizeBody x y pw f) τ1
    (fun j τ' => τ'.s x = X ∧ τ'.s y = min j (Nat.size X) ∧ τ'.s pw = ((2 ^ min j (Nat.size X) : ℕ) : ℤ) ∧
      (∀ z : Fin 40, z ≠ y → z ≠ pw → z ≠ f → z ≠ i → τ'.s z = τ1.s z) ∧ τ'.A = τ1.A)
    ⟨by simp [setS, Function.update_of_ne hxi, h1x], by simp [τ1, setS, Function.update_of_ne hyi,
      Function.update_of_ne hypw, Op.f], by simp [τ1, setS, Function.update_of_ne hpwi, Op.f],
      fun z h1 h2 h3 h4 => by simp [setS, Function.update_of_ne h4], rfl⟩
    (fun j τ' _ hτ => by
      obtain ⟨g1, g2, g3, g4⟩ := sizeBody_exec hxy hxpw hxf hypw hyf hpwf X j τ' hτ.1 hτ.2.1 hτ.2.2.1
      refine ⟨?_, ?_, ?_, fun z h1 h2 h3 h4 => ?_, ?_⟩
      · simp only [HS.body, setS, Function.update_of_ne hxi]
        rw [(sizeBody_exec hxy hxpw hxf hypw hyf hpwf X j τ' hτ.1 hτ.2.1 hτ.2.2.1).2.2.1 x hxy hxpw hxf, hτ.1]
      · simp only [HS.body, setS, Function.update_of_ne hyi]; exact g1
      · simp only [HS.body, setS, Function.update_of_ne hpwi]; exact g2
      · simp only [HS.body, setS, Function.update_of_ne h4]; rw [g3 z h1 h2 h3]; exact hτ.2.2.2.1 z h1 h2 h3 h4
      · simp only [HS.body, setS_A]; rw [g4]; exact hτ.2.2.2.2)
  rw [hN] at hres
  obtain ⟨-, r2, -, r4, r5⟩ := hres
  refine ⟨?_, fun z h1 h2 h3 h4 => ?_, ?_⟩
  · show ((HS.loop i (.v x) (sizeBody x y pw f)).exec τ1).s y = _
    rw [r2, min_eq_right (Nat.size_le.2 Nat.lt_two_pow_self)]
  · show ((HS.loop i (.v x) (sizeBody x y pw f)).exec τ1).s z = _
    rw [r4 z h1 h2 h3 h4]; simp [τ1, setS, Function.update_of_ne h1, Function.update_of_ne h2]
  · show ((HS.loop i (.v x) (sizeBody x y pw f)).exec τ1).A = _
    rw [r5]; rfl

end Size


/-! ### The parameter program -/

/-- `8 size m, 12 L₀ = size m + c₀, 13 a = size L₀`. -/
def par1 (c₀ : ℕ) : HS 40 6 := .seq (sizeB 0 8 9 10 11) (.seq (.op 12 .add (.v 8) (.c c₀)) (sizeB 12 13 9 10 11))

/-- `15 X = 2^{a+2}, 16 p = j + m + 6, 17 Q, 2 N, 3 W`. -/
def par2 : HS 40 6 :=
  .seq (.op 14 .add (.v 13) (.c 2)) (.seq (powB 2 14 15 11) (.seq (.op 16 .add (.v 37) (.v 0))
    (.seq (.op 16 .add (.v 16) (.c 6)) (.seq (.op 17 .mul (.c 2) (.v 16)) (.seq (.op 18 .mul (.c 24) (.v 15))
      (.seq (.op 17 .add (.v 17) (.v 18)) (.seq (.op 17 .add (.v 17) (.c 256)) (.seq (.op 2 .mul (.c 8) (.v 15))
        (.seq (.op 2 .add (.v 2) (.v 17)) (.seq (.op 2 .add (.v 2) (.c 16)) (.seq (.op 3 .add (.v 17) (.v 13))
          (.op 3 .add (.v 3) (.c 1)))))))))))))

/-- `4 2^W, 1 2^Q, 6 L_q = 2^{Q+a}`. -/
def par3 : HS 40 6 :=
  .seq (powB 2 3 4 11) (.seq (powB 2 17 1 11) (.seq (.op 19 .add (.v 17) (.v 13)) (powB 2 19 6 11)))

/-- `7 T = (p + 2^a + 4)(4 · 3^{2^{a+1}+2}) + 1`. -/
def par4 : HS 40 6 :=
  .seq (powB 2 13 20 11) (.seq (.op 21 .add (.v 16) (.v 20)) (.seq (.op 21 .add (.v 21) (.c 4))
    (.seq (.op 22 .add (.v 13) (.c 1)) (.seq (powB 2 22 23 11) (.seq (.op 23 .add (.v 23) (.c 2))
      (.seq (powB 3 23 22 11) (.seq (.op 22 .mul (.c 4) (.v 22)) (.seq (.op 7 .mul (.v 21) (.v 22))
        (.op 7 .add (.v 7) (.c 1))))))))))

/-- `27 2^{j+1}`. -/
def par5 : HS 40 6 := .seq (.op 18 .add (.v 37) (.c 1)) (powB 2 18 27 11)

/-- **The parameters.** -/
def parP (c₀ : ℕ) : HS 40 6 := .seq (par1 c₀) (.seq par2 (.seq par3 (.seq par4 par5)))

theorem par1_exec (c₀ m : ℕ) (τ : St 40 6) (h0 : τ.s 0 = m) :
    ((par1 c₀).exec τ).s 12 = bL0 c₀ m ∧ ((par1 c₀).exec τ).s 13 = bA c₀ m := by
  obtain ⟨a8, af, aA⟩ := sizeB_exec (x := 0) (y := 8) (pw := 9) (f := 10) (i := 11) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m τ h0
  set τ1 := (sizeB 0 8 9 10 11).exec τ with hτ1
  set τ2 := (HS.op 12 .add (.v 8) (.c c₀) : HS 40 6).exec τ1 with hτ2
  have b12 : τ2.s 12 = bL0 c₀ m := by simp [τ2, setS, Op.f, a8, bL0]
  obtain ⟨c13, cf, -⟩ := sizeB_exec (x := 12) (y := 13) (pw := 9) (f := 10) (i := 11) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ τ2 b12
  refine ⟨?_, c13⟩
  show ((sizeB 12 13 9 10 11).exec τ2).s 12 = _
  rw [cf 12 (by decide) (by decide) (by decide) (by decide), b12]

theorem par2_exec (c₀ m j : ℕ) (τ : St 40 6) (h0 : τ.s 0 = m) (h37 : τ.s 37 = j) (h13 : τ.s 13 = bA c₀ m) :
    (par2.exec τ).s 16 = cbP m j ∧ (par2.exec τ).s 17 = bQ c₀ m (cbP m j) ∧
      (par2.exec τ).s 2 = bN c₀ m (cbP m j) ∧ (par2.exec τ).s 3 = (bP c₀ m (cbP m j)).W ∧
      (par2.exec τ).s 13 = bA c₀ m := by
  set τ1 := (HS.op 14 .add (.v 13) (.c 2) : HS 40 6).exec τ with hτ1
  have a14 : τ1.s 14 = bA c₀ m + 2 := by simp [τ1, setS, Op.f, h13]
  obtain ⟨b15, bf, -⟩ := powB_exec 2 (e := 14) (y := 15) (i := 11) (by decide) (by decide) (by decide) τ1 _ a14
  set τ2 := (powB 2 14 15 11).exec τ1 with hτ2
  have g0 : τ2.s 0 = m := by rw [bf 0 (by decide) (by decide)]; simp [τ1, setS, Function.update_apply, h0]
  have g37 : τ2.s 37 = j := by rw [bf 37 (by decide) (by decide)]; simp [τ1, setS, Function.update_apply, h37]
  have g13 : τ2.s 13 = bA c₀ m := by rw [bf 13 (by decide) (by decide)]; simp [τ1, setS, Function.update_apply, h13]
  have g15 : τ2.s 15 = bX c₀ m := by rw [b15]; simp [bX]
  have e : par2.exec τ = (HS.seq (.op 16 .add (.v 37) (.v 0))
    (.seq (.op 16 .add (.v 16) (.c 6)) (.seq (.op 17 .mul (.c 2) (.v 16)) (.seq (.op 18 .mul (.c 24) (.v 15))
      (.seq (.op 17 .add (.v 17) (.v 18)) (.seq (.op 17 .add (.v 17) (.c 256)) (.seq (.op 2 .mul (.c 8) (.v 15))
        (.seq (.op 2 .add (.v 2) (.v 17)) (.seq (.op 2 .add (.v 2) (.c 16)) (.seq (.op 3 .add (.v 17) (.v 13))
          (.op 3 .add (.v 3) (.c 1))))))))))) : HS 40 6).exec τ2 := rfl
  rw [e]
  simp only [exec_seq, exec_op, Arg.eval_v, Arg.eval_c, Op.f]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [setS, Function.update_apply, g0, g37, g13, g15, cbP, bQ, bN, bP] <;> ring

theorem par3_exec (c₀ m p : ℕ) (τ : St 40 6) (h3 : τ.s 3 = (bP c₀ m p).W) (h17 : τ.s 17 = bQ c₀ m p)
    (h13 : τ.s 13 = bA c₀ m) :
    (par3.exec τ).s 4 = 2 ^ (bP c₀ m p).W ∧ (par3.exec τ).s 1 = 2 ^ (bP c₀ m p).Q ∧
      (par3.exec τ).s 6 = (bP c₀ m p).Lq := by
  obtain ⟨a4, af, -⟩ := powB_exec 2 (e := 3) (y := 4) (i := 11) (by decide) (by decide) (by decide) τ _ h3
  set τ1 := (powB 2 3 4 11).exec τ with hτ1
  have a17 : τ1.s 17 = bQ c₀ m p := by rw [af 17 (by decide) (by decide), h17]
  have a13 : τ1.s 13 = bA c₀ m := by rw [af 13 (by decide) (by decide), h13]
  obtain ⟨b1, bf, -⟩ := powB_exec 2 (e := 17) (y := 1) (i := 11) (by decide) (by decide) (by decide) τ1 _ a17
  set τ2 := (powB 2 17 1 11).exec τ1 with hτ2
  have c4 : τ2.s 4 = 2 ^ (bP c₀ m p).W := by rw [bf 4 (by decide) (by decide), a4]
  have c17 : τ2.s 17 = bQ c₀ m p := by rw [bf 17 (by decide) (by decide), a17]
  have c13 : τ2.s 13 = bA c₀ m := by rw [bf 13 (by decide) (by decide), a13]
  set τ3 := (HS.op 19 .add (.v 17) (.v 13) : HS 40 6).exec τ2 with hτ3
  have d19 : τ3.s 19 = bQ c₀ m p + bA c₀ m := by simp [τ3, setS, Op.f, c17, c13]
  obtain ⟨e6, ef, -⟩ := powB_exec 2 (e := 19) (y := 6) (i := 11) (by decide) (by decide) (by decide) τ3 _ d19
  refine ⟨?_, ?_, ?_⟩
  · show ((powB 2 19 6 11).exec τ3).s 4 = _
    rw [ef 4 (by decide) (by decide)]; simp [τ3, setS, Function.update_apply, c4]
  · show ((powB 2 19 6 11).exec τ3).s 1 = _
    rw [ef 1 (by decide) (by decide)]; simp [τ3, setS, Function.update_apply, b1, bP]
  · show ((powB 2 19 6 11).exec τ3).s 6 = _
    rw [e6]; simp [bP]

theorem par4_exec (c₀ m p : ℕ) (τ : St 40 6) (h13 : τ.s 13 = bA c₀ m) (h16 : τ.s 16 = p) :
    (par4.exec τ).s 7 = bT c₀ m p + 1 := by
  obtain ⟨a20, af, -⟩ := powB_exec 2 (e := 13) (y := 20) (i := 11) (by decide) (by decide) (by decide) τ _ h13
  set τ1 := (powB 2 13 20 11).exec τ with hτ1
  have a16 : τ1.s 16 = p := by rw [af 16 (by decide) (by decide), h16]
  have a13 : τ1.s 13 = bA c₀ m := by rw [af 13 (by decide) (by decide), h13]
  set τ2 := (HS.op 22 .add (.v 13) (.c 1) : HS 40 6).exec ((HS.op 21 .add (.v 21) (.c 4) : HS 40 6).exec
    ((HS.op 21 .add (.v 16) (.v 20) : HS 40 6).exec τ1)) with hτ2
  have b22 : τ2.s 22 = bA c₀ m + 1 := by simp [τ2, setS, Op.f, a13]
  have b21 : τ2.s 21 = p + 2 ^ bA c₀ m + 4 := by
    simp [τ2, setS, Function.update_apply, Op.f, a16, a20]
  obtain ⟨c23, cf, -⟩ := powB_exec 2 (e := 22) (y := 23) (i := 11) (by decide) (by decide) (by decide) τ2 _ b22
  set τ3 := (powB 2 22 23 11).exec τ2 with hτ3
  have c21 : τ3.s 21 = p + 2 ^ bA c₀ m + 4 := by rw [cf 21 (by decide) (by decide), b21]
  set τ4 := (HS.op 23 .add (.v 23) (.c 2) : HS 40 6).exec τ3 with hτ4
  have d23 : τ4.s 23 = 2 ^ (bA c₀ m + 1) + 2 := by simp [τ4, setS, Op.f, c23]
  have d21 : τ4.s 21 = p + 2 ^ bA c₀ m + 4 := by simp [τ4, setS, Function.update_apply, c21]
  obtain ⟨e22, ef, -⟩ := powB_exec 3 (e := 23) (y := 22) (i := 11) (by decide) (by decide) (by decide) τ4 _ d23
  set τ5 := (powB 3 23 22 11).exec τ4 with hτ5
  have e21 : τ5.s 21 = p + 2 ^ bA c₀ m + 4 := by rw [ef 21 (by decide) (by decide), d21]
  show ((HS.op 7 .add (.v 7) (.c 1) : HS 40 6).exec ((HS.op 7 .mul (.v 21) (.v 22) : HS 40 6).exec
    ((HS.op 22 .mul (.c 4) (.v 22) : HS 40 6).exec τ5))).s 7 = _
  simp only [exec_op, Arg.eval_v, Arg.eval_c, Op.f]
  simp [setS, Function.update_apply, e21, e22, bT]

theorem par5_exec (j : ℕ) (τ : St 40 6) (h37 : τ.s 37 = j) : (par5.exec τ).s 27 = 2 ^ (j + 1) := by
  set τ1 := (HS.op 18 .add (.v 37) (.c 1) : HS 40 6).exec τ with hτ1
  have a18 : τ1.s 18 = j + 1 := by simp [τ1, setS, Op.f, h37]
  obtain ⟨b27, -, -⟩ := powB_exec 2 (e := 18) (y := 27) (i := 11) (by decide) (by decide) (by decide) τ1 _ a18
  show ((powB 2 18 27 11).exec τ1).s 27 = _
  rw [b27]


/-- The outputs of the parameter program. -/
structure ParOut (c₀ m j : ℕ) (τ : St 40 6) : Prop where
  h0 : τ.s 0 = m
  hQ : τ.s 1 = 2 ^ (bP c₀ m (cbP m j)).Q
  hN : τ.s 2 = (bP c₀ m (cbP m j)).N
  hW : τ.s 3 = (bP c₀ m (cbP m j)).W
  hH : τ.s 4 = 2 ^ (bP c₀ m (cbP m j)).W
  hL : τ.s 6 = (bP c₀ m (cbP m j)).Lq
  hT : τ.s 7 = bT c₀ m (cbP m j) + 1
  hJ : τ.s 27 = 2 ^ (j + 1)

theorem parP_exec (c₀ m j : ℕ) (τ : St 40 6) (h0 : τ.s 0 = m) (h37 : τ.s 37 = j) :
    ParOut c₀ m j ((parP c₀).exec τ) ∧ ((parP c₀).exec τ).A = τ.A ∧
      ∀ x : Fin 40, x ∈ ({0, 24, 25, 26, 37} : Finset (Fin 40)) → ((parP c₀).exec τ).s x = τ.s x := by
  have hw : ∀ x, (parP c₀).wS x = (parP 0).wS x := fun x => rfl
  have hwA : ∀ B, (parP c₀).wA B = (parP 0).wA B := fun B => rfl
  have hfr : ∀ x : Fin 40, x ∈ ({0, 24, 25, 26, 37} : Finset (Fin 40)) → ((parP c₀).exec τ).s x = τ.s x :=
    fun x hx => exec_s_frame x (parP c₀) τ (by rw [hw]; fin_cases hx <;> decide)
  have hA : ((parP c₀).exec τ).A = τ.A := funext fun B => exec_A_frame B (parP c₀) τ (by
    rw [hwA]; fin_cases B <;> decide)
  refine ⟨?_, hA, hfr⟩
  obtain ⟨a12, a13⟩ := par1_exec c₀ m τ h0
  set τ1 := (par1 c₀).exec τ with hτ1
  have hw1 : ∀ x, (par1 c₀).wS x = (par1 0).wS x := fun x => rfl
  have a0 : τ1.s 0 = m := by rw [exec_s_frame 0 (par1 c₀) τ (by rw [hw1]; decide), h0]
  have a37 : τ1.s 37 = j := by rw [exec_s_frame 37 (par1 c₀) τ (by rw [hw1]; decide), h37]
  obtain ⟨b16, b17, b2, b3, b13⟩ := par2_exec c₀ m j τ1 a0 a37 a13
  set τ2 := par2.exec τ1 with hτ2
  obtain ⟨c4, c1, c6⟩ := par3_exec c₀ m (cbP m j) τ2 b3 b17 b13
  set τ3 := par3.exec τ2 with hτ3
  have c13 : τ3.s 13 = bA c₀ m := by rw [exec_s_frame 13 par3 τ2 (by decide), b13]
  have c16 : τ3.s 16 = cbP m j := by rw [exec_s_frame 16 par3 τ2 (by decide), b16]
  have d7 := par4_exec c₀ m (cbP m j) τ3 c13 c16
  set τ4 := par4.exec τ3 with hτ4
  have d37 : τ4.s 37 = j := by
    rw [exec_s_frame 37 par4 τ3 (by decide), exec_s_frame 37 par3 τ2 (by decide),
      exec_s_frame 37 par2 τ1 (by decide), a37]
  have e27 := par5_exec j τ4 d37
  have e : (parP c₀).exec τ = par5.exec τ4 := rfl
  rw [e]
  have f5 : ∀ x : Fin 40, x ∈ ({0, 1, 2, 3, 4, 6, 7} : Finset (Fin 40)) → (par5.exec τ4).s x = τ4.s x :=
    fun x hx => exec_s_frame x par5 τ4 (by fin_cases hx <;> decide)
  have f4 : ∀ x : Fin 40, x ∈ ({0, 1, 2, 3, 4, 6} : Finset (Fin 40)) → τ4.s x = τ3.s x :=
    fun x hx => exec_s_frame x par4 τ3 (by fin_cases hx <;> decide)
  have f3 : ∀ x : Fin 40, x ∈ ({0, 2, 3} : Finset (Fin 40)) → τ3.s x = τ2.s x :=
    fun x hx => exec_s_frame x par3 τ2 (by fin_cases hx <;> decide)
  have f2 : τ2.s 0 = τ1.s 0 := exec_s_frame 0 par2 τ1 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, e27⟩
  · rw [f5 0 (by decide), f4 0 (by decide), f3 0 (by decide), f2, a0]
  · rw [f5 1 (by decide), f4 1 (by decide), c1]
  · rw [f5 2 (by decide), f4 2 (by decide), f3 2 (by decide), b2]; rfl
  · rw [f5 3 (by decide), f4 3 (by decide), f3 3 (by decide), b3]
  · rw [f5 4 (by decide), f4 4 (by decide), c4]
  · rw [f5 6 (by decide), f4 6 (by decide), c6]
  · rw [f5 7 (by decide), d7]


/-! ### Safety and operation counts -/

section SizeSafe
variable {x y pw f i : Fin 40} (hxy : x ≠ y) (hxpw : x ≠ pw) (hxf : x ≠ f) (hxi : x ≠ i) (hypw : y ≠ pw)
  (hyf : y ≠ f) (hyi : y ≠ i) (hpwf : pw ≠ f) (hpwi : pw ≠ i) (hfi : f ≠ i)
include hxy hxpw hxf hxi hypw hyf hyi hpwf hpwi hfi

theorem sizeB_safe {O L : ℕ} (hO3 : 2 < O) (X : ℕ) (hX : 2 * X + 2 < O) (τ : St 40 6) (hg : Good O L τ)
    (hx : τ.s x = X) : (sizeB x y pw f i).Safe O L τ := by
  have hO1 : 1 ≤ O := by omega
  refine safe_seqG hO1 hg (safe_opG hg y .add (Arg.ok_c (by simp; omega)) (Arg.ok_c (by simp; omega))
    (by simp [Op.f]; omega) (fun h => absurd h not_divmod_add)) fun g1 => ?_
  refine safe_seqG hO1 g1 (safe_opG g1 pw .add (Arg.ok_c (by simp; omega)) (Arg.ok_c (by simp; omega))
    (by simp [Op.f]; omega) (fun h => absurd h not_divmod_add)) fun g2 => ?_
  set τ1 := (HS.op pw .add (.c 1) (.c 0) : HS 40 6).exec ((HS.op y .add (.c 0) (.c 0) : HS 40 6).exec τ) with hτ1
  have h1x : τ1.s x = X := by simp [τ1, setS, Function.update_of_ne hxy, Function.update_of_ne hxpw, hx]
  have hN : ((Arg.v x : Arg 40).eval (setS τ1 i 0).s).toNat = X := by
    simp [setS, Function.update_of_ne hxi, h1x]
  let P : ℕ → St 40 6 → Prop := fun j τ' => τ'.s x = X ∧ τ'.s y = min j (Nat.size X) ∧
    τ'.s pw = ((2 ^ min j (Nat.size X) : ℕ) : ℤ) ∧ τ'.s i = j
  refine safe_loopG hO1 i (.v x) (sizeBody x y pw f) τ1 g2 P
    ⟨by simp [setS, Function.update_of_ne hxi, h1x], by simp [τ1, setS, Function.update_of_ne hyi,
      Function.update_of_ne hypw, Op.f], by simp [τ1, setS, Function.update_of_ne hpwi, Op.f], by simp⟩
    (fun j τ' _ hτ => by
      obtain ⟨g1, g2, g3, -⟩ := sizeBody_exec hxy hxpw hxf hypw hyf hpwf X j τ' hτ.1 hτ.2.1 hτ.2.2.1
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [HS.body, setS, Function.update_of_ne hxi]; rw [g3 x hxy hxpw hxf, hτ.1]
      · simp only [HS.body, setS, Function.update_of_ne hyi]; exact g1
      · simp only [HS.body, setS, Function.update_of_ne hpwi]; exact g2
      · simp only [HS.body, setS_s_self]
        rw [g3 i (Ne.symm hyi) (Ne.symm hpwi) (Ne.symm hfi), hτ.2.2.2]; push_cast; rfl)
    (by rw [show ((Arg.v x : Arg 40).eval (setS τ1 i 0).s) = (X : ℤ) by
          simp [setS, Function.update_of_ne hxi, h1x]]; exact abs_natCast_lt (by omega)) (fun j τ' hj hτ hgτ => ?_)
  rw [hN] at hj
  obtain ⟨hx', hy', hpw', hi'⟩ := hτ
  refine ⟨?_, ?_⟩
  · refine safe_seqG hO1 hgτ (safe_opG hgτ f .lt trivial trivial (abs_ite_lt (by omega) _)
      (fun h => absurd h not_divmod_lt)) fun g3 => ?_
    set τ3 := (HS.op f .lt (.v x) (.v pw) : HS 40 6).exec τ' with hτ3
    have a3 : τ3.s f = if (X : ℤ) < ((2 ^ min j (Nat.size X) : ℕ) : ℤ) then 1 else 0 := by
      simp only [τ3, exec_op, Arg.eval_v, Op.f, setS_s_self, hx', hpw']
    refine safe_iteG g3 trivial ?_
    split_ifs with hc
    · trivial
    · have hle : 2 ^ min j (Nat.size X) ≤ X := by
        by_contra hlt
        apply hc
        rw [Arg.eval_v, a3, if_pos (by exact_mod_cast (Nat.not_le.1 hlt))]; norm_num
      have hlts : min j (Nat.size X) < Nat.size X := Nat.lt_size.2 hle
      have hsz : Nat.size X ≤ X := Nat.size_le.2 Nat.lt_two_pow_self
      have b_y : τ3.s y = min j (Nat.size X) := by simp [τ3, setS, Function.update_of_ne hyf, hy']
      have b_pw : τ3.s pw = ((2 ^ min j (Nat.size X) : ℕ) : ℤ) := by
        simp [τ3, setS, Function.update_of_ne hpwf, hpw']
      refine safe_seqG hO1 g3 (safe_opG g3 y .add trivial (Arg.ok_c (by simp; omega)) ?_
        (fun h => absurd h not_divmod_add)) fun g4 => ?_
      · simp only [Arg.eval_v, Arg.eval_c, Op.f, b_y]
        rw [show ((min j (Nat.size X) : ℕ) : ℤ) + 1 = ((min j (Nat.size X) + 1 : ℕ) : ℤ) by push_cast; rfl]
        exact abs_natCast_lt (by omega)
      refine safe_opG g4 pw .mul trivial (Arg.ok_c (by simp; omega)) ?_ (fun h => absurd h not_divmod_mul)
      simp only [Arg.eval_v, Arg.eval_c, Op.f]
      rw [show (HS.op y .add (.v y) (.c 1) : HS 40 6).exec τ3 = setS τ3 y (τ3.s y + 1) from rfl,
        setS_s_ne _ (Ne.symm hypw), b_pw]
      rw [show (((2 ^ min j (Nat.size X) : ℕ) : ℤ) * 2) = ((2 ^ min j (Nat.size X) * 2 : ℕ) : ℤ) by push_cast; ring]
      exact abs_natCast_lt (by omega)
  · rw [show (sizeBody x y pw f).exec τ' = (sizeBody x y pw f).exec τ' from rfl]
    have hfr := (sizeBody_exec hxy hxpw hxf hypw hyf hpwf X j τ' hx' hy' hpw').2.2.1 i (Ne.symm hyi)
      (Ne.symm hpwi) (Ne.symm hfi)
    rw [hfr, hi']
    rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl]
    exact abs_natCast_lt (by omega)

end SizeSafe

theorem sizeB_steps (L : ℕ) {x y pw f i : Fin 40} (hxy : x ≠ y) (hxpw : x ≠ pw) (hxi : x ≠ i) (τ : St 40 6)
    (X : ℕ) (hx : τ.s x = X) : (sizeB x y pw f i).steps L τ ≤ 180 + X * 282 := by
  set τ1 := (HS.op pw .add (.c 1) (.c 0) : HS 40 6).exec ((HS.op y .add (.c 0) (.c 0) : HS 40 6).exec τ) with hτ1
  have h1x : τ1.s x = X := by simp [τ1, setS, Function.update_of_ne hxy, Function.update_of_ne hxpw, hx]
  have hN : ((Arg.v x : Arg 40).eval (setS τ1 i 0).s).toNat = X := by
    simp [setS, Function.update_of_ne hxi, h1x]
  have := steps_loop_le L i (.v x) (sizeBody x y pw f) τ1 (fun _ _ => True) trivial (fun _ _ _ _ => trivial) 270
    (fun _ _ _ _ => by simp only [sizeBody, HS.steps]; split_ifs <;> omega)
  rw [hN] at this
  show 80 + (80 + HS.steps L (HS.loop i (.v x) (sizeBody x y pw f)) τ1) ≤ _
  omega


/-- Side conditions of the parameter program. -/
structure ParOK (c₀ m j O : ℕ) : Prop where
  h1 : 2 * m + 2 < O
  h2 : 2 * bL0 c₀ m + 2 < O
  hN : bN c₀ m (cbP m j) + (bP c₀ m (cbP m j)).W < O
  hW : 2 ^ (bP c₀ m (cbP m j)).W < O
  hT : bT c₀ m (cbP m j) + 1 < O
  hJ : 2 ^ (j + 1) < O
  hc : 300 < O

/-- A natural-valued operation result below `O`. -/
theorem abs_nat_lt {O : ℕ} {z : ℤ} {v : ℕ} (hz : z = v) (hv : v < O) : |z| < O := by
  rw [hz]; exact abs_natCast_lt hv

theorem par1_safe {c₀ m j O L : ℕ} (B : ParOK c₀ m j O) (τ : St 40 6) (hg : Good O L τ) (h0 : τ.s 0 = m) :
    (par1 c₀).Safe O L τ := by
  have hc := B.hc
  have hO1 : 1 ≤ O := by omega
  refine safe_seqG hO1 hg (sizeB_safe (x := 0) (y := 8) (pw := 9) (f := 10) (i := 11) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) m
    B.h1 τ hg h0) fun g1 => ?_
  obtain ⟨a8, -, -⟩ := sizeB_exec (x := 0) (y := 8) (pw := 9) (f := 10) (i := 11) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m τ h0
  have h2 := B.h2
  refine safe_seqG hO1 g1 (safe_opG g1 12 .add trivial (Arg.ok_c (by
    rw [abs_of_nonneg (by positivity)]; unfold bL0 at h2; exact_mod_cast (by omega : c₀ < O)))
    (abs_nat_lt (v := bL0 c₀ m) (by simp [Op.f, a8, bL0]) (by omega)) (fun h => absurd h not_divmod_add))
    fun g2 => ?_
  refine sizeB_safe (x := 12) (y := 13) (pw := 9) (f := 10) (i := 11) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
    (bL0 c₀ m) h2 _ g2 ?_
  simp [setS, Op.f, a8, bL0]

theorem bA_lt_bX (c₀ m : ℕ) : bA c₀ m + 2 < bX c₀ m := Nat.lt_two_pow_self

theorem par2_safe {c₀ m j O L : ℕ} (B : ParOK c₀ m j O) (τ : St 40 6) (hg : Good O L τ) (h0 : τ.s 0 = m)
    (h37 : τ.s 37 = j) (h13 : τ.s 13 = bA c₀ m) : par2.Safe O L τ := by
  have hc := B.hc
  have hO1 : 1 ≤ O := by omega
  have hN := B.hN
  have hAX := bA_lt_bX c₀ m
  set p := cbP m j with hp
  have hbQ : bQ c₀ m p = 2 * p + 24 * bX c₀ m + 256 := rfl
  have hbN : bN c₀ m p = 8 * bX c₀ m + bQ c₀ m p + 16 := rfl
  have hW : (bP c₀ m p).W = bQ c₀ m p + bA c₀ m + 1 := rfl
  have hpj : p = j + m + 6 := rfl
  have hXO : bX c₀ m < O := by rw [hbN] at hN; omega
  unfold par2
  refine safe_seqG hO1 hg (safe_opG hg 14 .add trivial (Arg.ok_c (by simp; omega))
    (abs_nat_lt (v := bA c₀ m + 2) (by simp [Op.f, h13]) (by omega)) (fun h => absurd h not_divmod_add))
    fun g1 => ?_
  set τ1 := (HS.op 14 .add (.v 13) (.c 2) : HS 40 6).exec τ with hτ1
  have a14 : τ1.s 14 = bA c₀ m + 2 := by simp [τ1, setS, Op.f, h13]
  refine safe_seqG hO1 g1 (powB_safe hO1 2 (by norm_num) (by omega) (e := 14) (y := 15) (i := 11) (by decide)
    (by decide) (by decide) τ1 g1 (bA c₀ m + 2) a14
    (by rw [show (2 : ℤ) ^ (bA c₀ m + 2) = ((bX c₀ m : ℕ) : ℤ) by simp [bX]]; exact_mod_cast hXO)
    (by omega)) fun g2 => ?_
  obtain ⟨b15, bf, -⟩ := powB_exec 2 (e := 14) (y := 15) (i := 11) (by decide) (by decide) (by decide) τ1 _ a14
  set τ2 := (powB 2 14 15 11).exec τ1 with hτ2
  have g0 : τ2.s 0 = m := by rw [bf 0 (by decide) (by decide)]; simp [τ1, setS, Function.update_apply, h0]
  have g37 : τ2.s 37 = j := by rw [bf 37 (by decide) (by decide)]; simp [τ1, setS, Function.update_apply, h37]
  have g13 : τ2.s 13 = bA c₀ m := by rw [bf 13 (by decide) (by decide)]; simp [τ1, setS, Function.update_apply, h13]
  have g15 : τ2.s 15 = bX c₀ m := by rw [b15]; simp [bX]
  -- the arithmetic
  refine safe_seqG hO1 g2 (safe_opG g2 16 .add trivial trivial
    (abs_nat_lt (v := j + m) (by simp [Op.f, g37, g0]) (by omega)) (fun h => absurd h not_divmod_add)) fun g3 => ?_
  set τ3 := (HS.op 16 .add (.v 37) (.v 0) : HS 40 6).exec τ2 with hτ3
  have c16 : τ3.s 16 = j + m := by simp [τ3, setS, Op.f, g37, g0]
  refine safe_seqG hO1 g3 (safe_opG g3 16 .add trivial (Arg.ok_c (by simp; omega))
    (abs_nat_lt (v := p) (by simp [Op.f, c16, hpj]) (by omega)) (fun h => absurd h not_divmod_add)) fun g4 => ?_
  set τ4 := (HS.op 16 .add (.v 16) (.c 6) : HS 40 6).exec τ3 with hτ4
  have d16 : τ4.s 16 = p := by simp [τ4, setS, Op.f, c16, hpj]
  refine safe_seqG hO1 g4 (safe_opG g4 17 .mul (Arg.ok_c (by simp; omega)) trivial
    (abs_nat_lt (v := 2 * p) (by simp [Op.f, d16]) (by omega)) (fun h => absurd h not_divmod_mul)) fun g5 => ?_
  set τ5 := (HS.op 17 .mul (.c 2) (.v 16) : HS 40 6).exec τ4 with hτ5
  have e17 : τ5.s 17 = 2 * p := by simp [τ5, setS, Op.f, d16]
  have e15 : τ5.s 15 = bX c₀ m := by simp [τ5, τ4, τ3, setS, Function.update_apply, g15]
  refine safe_seqG hO1 g5 (safe_opG g5 18 .mul (Arg.ok_c (by simp; omega)) trivial
    (abs_nat_lt (v := 24 * bX c₀ m) (by simp [Op.f, e15]) (by omega)) (fun h => absurd h not_divmod_mul))
    fun g6 => ?_
  set τ6 := (HS.op 18 .mul (.c 24) (.v 15) : HS 40 6).exec τ5 with hτ6
  have f17 : τ6.s 17 = 2 * p := by simp [τ6, setS, Function.update_apply, e17]
  have f18 : τ6.s 18 = 24 * bX c₀ m := by simp [τ6, setS, Op.f, e15]
  refine safe_seqG hO1 g6 (safe_opG g6 17 .add trivial trivial
    (abs_nat_lt (v := 2 * p + 24 * bX c₀ m) (by simp [Op.f, f17, f18]) (by omega))
    (fun h => absurd h not_divmod_add)) fun g7 => ?_
  set τ7 := (HS.op 17 .add (.v 17) (.v 18) : HS 40 6).exec τ6 with hτ7
  have h17' : τ7.s 17 = 2 * p + 24 * bX c₀ m := by simp [τ7, setS, Op.f, f17, f18]
  refine safe_seqG hO1 g7 (safe_opG g7 17 .add trivial (Arg.ok_c (by simp; omega))
    (abs_nat_lt (v := bQ c₀ m p) (by simp [Op.f, h17', hbQ]) (by omega)) (fun h => absurd h not_divmod_add))
    fun g8 => ?_
  set τ8 := (HS.op 17 .add (.v 17) (.c 256) : HS 40 6).exec τ7 with hτ8
  have i17 : τ8.s 17 = bQ c₀ m p := by simp [τ8, setS, Op.f, h17', hbQ]
  have i15 : τ8.s 15 = bX c₀ m := by simp [τ8, τ7, τ6, setS, Function.update_apply, e15]
  refine safe_seqG hO1 g8 (safe_opG g8 2 .mul (Arg.ok_c (by simp; omega)) trivial
    (abs_nat_lt (v := 8 * bX c₀ m) (by simp [Op.f, i15]) (by omega)) (fun h => absurd h not_divmod_mul))
    fun g9 => ?_
  set τ9 := (HS.op 2 .mul (.c 8) (.v 15) : HS 40 6).exec τ8 with hτ9
  have j2 : τ9.s 2 = 8 * bX c₀ m := by simp [τ9, setS, Op.f, i15]
  have j17 : τ9.s 17 = bQ c₀ m p := by simp [τ9, setS, Function.update_apply, i17]
  refine safe_seqG hO1 g9 (safe_opG g9 2 .add trivial trivial
    (abs_nat_lt (v := 8 * bX c₀ m + bQ c₀ m p) (by simp [Op.f, j2, j17]) (by omega))
    (fun h => absurd h not_divmod_add)) fun g10 => ?_
  set τ10 := (HS.op 2 .add (.v 2) (.v 17) : HS 40 6).exec τ9 with hτ10
  have k2 : τ10.s 2 = 8 * bX c₀ m + bQ c₀ m p := by simp [τ10, setS, Op.f, j2, j17]
  refine safe_seqG hO1 g10 (safe_opG g10 2 .add trivial (Arg.ok_c (by simp; omega))
    (abs_nat_lt (v := bN c₀ m p) (by simp [Op.f, k2, hbN]) (by omega)) (fun h => absurd h not_divmod_add))
    fun g11 => ?_
  set τ11 := (HS.op 2 .add (.v 2) (.c 16) : HS 40 6).exec τ10 with hτ11
  have l17 : τ11.s 17 = bQ c₀ m p := by simp [τ11, τ10, setS, Function.update_apply, j17]
  have l13 : τ11.s 13 = bA c₀ m := by
    simp [τ11, τ10, τ9, τ8, τ7, τ6, τ5, τ4, τ3, setS, Function.update_apply, g13]
  refine safe_seqG hO1 g11 (safe_opG g11 3 .add trivial trivial
    (abs_nat_lt (v := bQ c₀ m p + bA c₀ m) (by simp [Op.f, l17, l13]) (by omega))
    (fun h => absurd h not_divmod_add)) fun g12 => ?_
  set τ12 := (HS.op 3 .add (.v 17) (.v 13) : HS 40 6).exec τ11 with hτ12
  have m3 : τ12.s 3 = bQ c₀ m p + bA c₀ m := by simp [τ12, setS, Op.f, l17, l13]
  exact safe_opG g12 3 .add trivial (Arg.ok_c (by simp; omega))
    (abs_nat_lt (v := bQ c₀ m p + bA c₀ m + 1) (by simp [Op.f, m3]) (by omega)) (fun h => absurd h not_divmod_add)


theorem par3_safe {c₀ m j O L : ℕ} (B : ParOK c₀ m j O) (τ : St 40 6) (hg : Good O L τ)
    (h3 : τ.s 3 = (bP c₀ m (cbP m j)).W) (h17 : τ.s 17 = bQ c₀ m (cbP m j)) (h13 : τ.s 13 = bA c₀ m) :
    par3.Safe O L τ := by
  have hc := B.hc
  have hO1 : 1 ≤ O := by omega
  have hN := B.hN
  have hWO := B.hW
  set p := cbP m j with hp
  have hW : (bP c₀ m p).W = bQ c₀ m p + bA c₀ m + 1 := rfl
  have hWW : (bP c₀ m p).W < 2 ^ (bP c₀ m p).W := Nat.lt_two_pow_self
  have h2W : ∀ k ≤ (bP c₀ m p).W, (2 : ℤ) ^ k < O := fun k hk => by
    have : 2 ^ k ≤ 2 ^ (bP c₀ m p).W := Nat.pow_le_pow_right (by norm_num) hk
    exact_mod_cast this.trans_lt hWO
  refine safe_seqG hO1 hg (powB_safe hO1 2 (by norm_num) (by omega) (e := 3) (y := 4) (i := 11) (by decide)
    (by decide) (by decide) τ hg ((bP c₀ m p).W) h3 (h2W _ le_rfl) (by omega)) fun g1 => ?_
  obtain ⟨-, af, -⟩ := powB_exec 2 (e := 3) (y := 4) (i := 11) (by decide) (by decide) (by decide) τ _ h3
  set τ1 := (powB 2 3 4 11).exec τ with hτ1
  have a17 : τ1.s 17 = bQ c₀ m p := by rw [af 17 (by decide) (by decide), h17]
  have a13 : τ1.s 13 = bA c₀ m := by rw [af 13 (by decide) (by decide), h13]
  refine safe_seqG hO1 g1 (powB_safe hO1 2 (by norm_num) (by omega) (e := 17) (y := 1) (i := 11) (by decide)
    (by decide) (by decide) τ1 g1 (bQ c₀ m p) a17 (h2W _ (by omega)) (by omega)) fun g2 => ?_
  obtain ⟨-, bf, -⟩ := powB_exec 2 (e := 17) (y := 1) (i := 11) (by decide) (by decide) (by decide) τ1 _ a17
  set τ2 := (powB 2 17 1 11).exec τ1 with hτ2
  have c17 : τ2.s 17 = bQ c₀ m p := by rw [bf 17 (by decide) (by decide), a17]
  have c13 : τ2.s 13 = bA c₀ m := by rw [bf 13 (by decide) (by decide), a13]
  refine safe_seqG hO1 g2 (safe_opG g2 19 .add trivial trivial
    (abs_nat_lt (v := bQ c₀ m p + bA c₀ m) (by simp [Op.f, c17, c13]) (by omega))
    (fun h => absurd h not_divmod_add)) fun g3 => ?_
  set τ3 := (HS.op 19 .add (.v 17) (.v 13) : HS 40 6).exec τ2 with hτ3
  have d19 : τ3.s 19 = bQ c₀ m p + bA c₀ m := by simp [τ3, setS, Op.f, c17, c13]
  exact powB_safe hO1 2 (by norm_num) (by omega) (e := 19) (y := 6) (i := 11) (by decide)
    (by decide) (by decide) τ3 g3 (bQ c₀ m p + bA c₀ m) d19 (h2W _ (by omega)) (by omega)

theorem par4_safe {c₀ m j O L : ℕ} (B : ParOK c₀ m j O) (τ : St 40 6) (hg : Good O L τ)
    (h13 : τ.s 13 = bA c₀ m) (h16 : τ.s 16 = cbP m j) : par4.Safe O L τ := by
  have hc := B.hc
  have hO1 : 1 ≤ O := by omega
  have hTO := B.hT
  set p := cbP m j with hp
  set a := bA c₀ m with ha
  set E := 2 ^ (a + 1) + 2 with hE
  have hbT : bT c₀ m p = (p + 2 ^ a + 4) * (4 * 3 ^ E) := rfl
  have h3 : 1 ≤ 3 ^ E := Nat.one_le_pow _ _ (by norm_num)
  have hE3 : E < 3 ^ E := Nat.lt_pow_self (by norm_num)
  have hf1 : p + 2 ^ a + 4 ≤ bT c₀ m p := by
    rw [hbT]; exact Nat.le_mul_of_pos_right (p + 2 ^ a + 4) (by positivity : 0 < 4 * 3 ^ E)
  have hf2 : 4 * 3 ^ E ≤ bT c₀ m p := by
    rw [hbT]; exact Nat.le_mul_of_pos_left (4 * 3 ^ E) (by positivity : 0 < p + 2 ^ a + 4)
  have ha1 : a + 1 < 2 ^ (a + 1) := Nat.lt_two_pow_self
  have ha0 : a < 2 ^ a := Nat.lt_two_pow_self
  refine safe_seqG hO1 hg (powB_safe hO1 2 (by norm_num) (by omega) (e := 13) (y := 20) (i := 11) (by decide)
    (by decide) (by decide) τ hg a h13 (by exact_mod_cast (by omega : 2 ^ a < O)) (by omega)) fun g1 => ?_
  obtain ⟨a20, af, -⟩ := powB_exec 2 (e := 13) (y := 20) (i := 11) (by decide) (by decide) (by decide) τ _ h13
  set τ1 := (powB 2 13 20 11).exec τ with hτ1
  have a16 : τ1.s 16 = p := by rw [af 16 (by decide) (by decide), h16]
  have a13 : τ1.s 13 = a := by rw [af 13 (by decide) (by decide), h13]
  have a20' : τ1.s 20 = ((2 ^ a : ℕ) : ℤ) := by rw [a20]; push_cast; rfl
  refine safe_seqG hO1 g1 (safe_opG g1 21 .add trivial trivial
    (abs_nat_lt (v := p + 2 ^ a) (by simp [Op.f, a16, a20']) (by omega)) (fun h => absurd h not_divmod_add))
    fun g2 => ?_
  set τ2 := (HS.op 21 .add (.v 16) (.v 20) : HS 40 6).exec τ1 with hτ2
  have b21 : τ2.s 21 = p + 2 ^ a := by simp [τ2, setS, Op.f, a16, a20']
  refine safe_seqG hO1 g2 (safe_opG g2 21 .add trivial (Arg.ok_c (by simp; omega))
    (abs_nat_lt (v := p + 2 ^ a + 4) (by simp [Op.f, b21]) (by omega)) (fun h => absurd h not_divmod_add))
    fun g3 => ?_
  set τ3 := (HS.op 21 .add (.v 21) (.c 4) : HS 40 6).exec τ2 with hτ3
  have c13 : τ3.s 13 = a := by simp [τ3, τ2, setS, Function.update_apply, a13]
  have c21 : τ3.s 21 = p + 2 ^ a + 4 := by simp [τ3, setS, Op.f, b21]
  refine safe_seqG hO1 g3 (safe_opG g3 22 .add trivial (Arg.ok_c (by simp; omega))
    (abs_nat_lt (v := a + 1) (by simp [Op.f, c13]) (by omega)) (fun h => absurd h not_divmod_add)) fun g4 => ?_
  set τ4 := (HS.op 22 .add (.v 13) (.c 1) : HS 40 6).exec τ3 with hτ4
  have d22 : τ4.s 22 = a + 1 := by simp [τ4, setS, Op.f, c13]
  have d21 : τ4.s 21 = p + 2 ^ a + 4 := by simp [τ4, setS, Function.update_apply, c21]
  refine safe_seqG hO1 g4 (powB_safe hO1 2 (by norm_num) (by omega) (e := 22) (y := 23) (i := 11) (by decide)
    (by decide) (by decide) τ4 g4 (a + 1) d22 (by exact_mod_cast (by omega : 2 ^ (a + 1) < O)) (by omega))
    fun g5 => ?_
  obtain ⟨e23, ef, -⟩ := powB_exec 2 (e := 22) (y := 23) (i := 11) (by decide) (by decide) (by decide) τ4 _ d22
  set τ5 := (powB 2 22 23 11).exec τ4 with hτ5
  have e21 : τ5.s 21 = p + 2 ^ a + 4 := by rw [ef 21 (by decide) (by decide), d21]
  have e23' : τ5.s 23 = ((2 ^ (a + 1) : ℕ) : ℤ) := by rw [e23]; push_cast; rfl
  refine safe_seqG hO1 g5 (safe_opG g5 23 .add trivial (Arg.ok_c (by simp; omega))
    (abs_nat_lt (v := E) (by simp [Op.f, e23', hE]) (by omega)) (fun h => absurd h not_divmod_add)) fun g6 => ?_
  set τ6 := (HS.op 23 .add (.v 23) (.c 2) : HS 40 6).exec τ5 with hτ6
  have f23 : τ6.s 23 = E := by simp [τ6, setS, Op.f, e23', hE]
  have f21 : τ6.s 21 = p + 2 ^ a + 4 := by simp [τ6, setS, Function.update_apply, e21]
  refine safe_seqG hO1 g6 (powB_safe hO1 3 (by norm_num) (by omega) (e := 23) (y := 22) (i := 11) (by decide)
    (by decide) (by decide) τ6 g6 E f23 (by exact_mod_cast (by omega : 3 ^ E < O)) (by omega)) fun g7 => ?_
  obtain ⟨g22, gf, -⟩ := powB_exec 3 (e := 23) (y := 22) (i := 11) (by decide) (by decide) (by decide) τ6 _ f23
  set τ7 := (powB 3 23 22 11).exec τ6 with hτ7
  have h21 : τ7.s 21 = p + 2 ^ a + 4 := by rw [gf 21 (by decide) (by decide), f21]
  have h22' : τ7.s 22 = ((3 ^ E : ℕ) : ℤ) := by rw [g22]; push_cast; rfl
  refine safe_seqG hO1 g7 (safe_opG g7 22 .mul (Arg.ok_c (by simp; omega)) trivial
    (abs_nat_lt (v := 4 * 3 ^ E) (by simp [Op.f, h22']) (by omega)) (fun h => absurd h not_divmod_mul))
    fun g8 => ?_
  set τ8 := (HS.op 22 .mul (.c 4) (.v 22) : HS 40 6).exec τ7 with hτ8
  have i22 : τ8.s 22 = 4 * 3 ^ E := by simp [τ8, setS, Op.f, h22']
  have i21 : τ8.s 21 = p + 2 ^ a + 4 := by simp [τ8, setS, Function.update_apply, h21]
  refine safe_seqG hO1 g8 (safe_opG g8 7 .mul trivial trivial
    (abs_nat_lt (v := bT c₀ m p) (by simp [Op.f, i21, i22, hbT]) (by omega)) (fun h => absurd h not_divmod_mul))
    fun g9 => ?_
  set τ9 := (HS.op 7 .mul (.v 21) (.v 22) : HS 40 6).exec τ8 with hτ9
  have j7 : τ9.s 7 = bT c₀ m p := by simp [τ9, setS, Op.f, i21, i22, hbT]
  exact safe_opG g9 7 .add trivial (Arg.ok_c (by simp; omega))
    (abs_nat_lt (v := bT c₀ m p + 1) (by simp [Op.f, j7]) hTO) (fun h => absurd h not_divmod_add)

theorem par5_safe {c₀ m j O L : ℕ} (B : ParOK c₀ m j O) (τ : St 40 6) (hg : Good O L τ) (h37 : τ.s 37 = j) :
    par5.Safe O L τ := by
  have hc := B.hc
  have hO1 : 1 ≤ O := by omega
  have hJ := B.hJ
  have hj1 : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
  refine safe_seqG hO1 hg (safe_opG hg 18 .add trivial (Arg.ok_c (by simp; omega))
    (abs_nat_lt (v := j + 1) (by simp [Op.f, h37]) (by omega)) (fun h => absurd h not_divmod_add)) fun g1 => ?_
  set τ1 := (HS.op 18 .add (.v 37) (.c 1) : HS 40 6).exec τ with hτ1
  have a18 : τ1.s 18 = j + 1 := by simp [τ1, setS, Op.f, h37]
  exact powB_safe hO1 2 (by norm_num) (by omega) (e := 18) (y := 27) (i := 11) (by decide)
    (by decide) (by decide) τ1 g1 (j + 1) a18 (by exact_mod_cast hJ) (by omega)

theorem parP_safe {c₀ m j O L : ℕ} (B : ParOK c₀ m j O) (τ : St 40 6) (hg : Good O L τ) (h0 : τ.s 0 = m)
    (h37 : τ.s 37 = j) : (parP c₀).Safe O L τ := by
  have hO1 : 1 ≤ O := by have := B.hc; omega
  refine safe_seqG hO1 hg (par1_safe B τ hg h0) fun g1 => ?_
  obtain ⟨a12, a13⟩ := par1_exec c₀ m τ h0
  set τ1 := (par1 c₀).exec τ with hτ1
  have hw1 : ∀ x, (par1 c₀).wS x = (par1 0).wS x := fun x => rfl
  have a0 : τ1.s 0 = m := by rw [exec_s_frame 0 (par1 c₀) τ (by rw [hw1]; decide), h0]
  have a37 : τ1.s 37 = j := by rw [exec_s_frame 37 (par1 c₀) τ (by rw [hw1]; decide), h37]
  refine safe_seqG hO1 g1 (par2_safe B τ1 g1 a0 a37 a13) fun g2 => ?_
  obtain ⟨b16, b17, b2, b3, b13⟩ := par2_exec c₀ m j τ1 a0 a37 a13
  set τ2 := par2.exec τ1 with hτ2
  refine safe_seqG hO1 g2 (par3_safe B τ2 g2 b3 b17 b13) fun g3 => ?_
  set τ3 := par3.exec τ2 with hτ3
  have c13 : τ3.s 13 = bA c₀ m := by rw [exec_s_frame 13 par3 τ2 (by decide), b13]
  have c16 : τ3.s 16 = cbP m j := by rw [exec_s_frame 16 par3 τ2 (by decide), b16]
  refine safe_seqG hO1 g3 (par4_safe B τ3 g3 c13 c16) fun g4 => ?_
  set τ4 := par4.exec τ3 with hτ4
  have d37 : τ4.s 37 = j := by
    rw [exec_s_frame 37 par4 τ3 (by decide), exec_s_frame 37 par3 τ2 (by decide),
      exec_s_frame 37 par2 τ1 (by decide), a37]
  exact par5_safe B τ4 g4 d37


/-- The operation count of the parameter program. -/
def parS (c₀ m j : ℕ) : ℕ :=
  (440 + m * 282 + bL0 c₀ m * 282) + (1060 + (bA c₀ m + 2) * 92) +
    (380 + ((bP c₀ m (cbP m j)).W + bQ c₀ m (cbP m j) + (bQ c₀ m (cbP m j) + bA c₀ m)) * 92) +
    (860 + (bA c₀ m + (bA c₀ m + 1) + (2 ^ (bA c₀ m + 1) + 2)) * 92) + (180 + (j + 1) * 92)

set_option maxHeartbeats 1000000 in
theorem parP_steps (L c₀ m j : ℕ) (τ : St 40 6) (h0 : τ.s 0 = m) (h37 : τ.s 37 = j) :
    (parP c₀).steps L τ ≤ parS c₀ m j := by
  -- par1
  have s1a := sizeB_steps L (x := 0) (y := 8) (pw := 9) (f := 10) (i := 11) (by decide) (by decide) (by decide) τ m h0
  obtain ⟨a8, -, -⟩ := sizeB_exec (x := 0) (y := 8) (pw := 9) (f := 10) (i := 11) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) m τ h0
  set σ1 := (sizeB 0 8 9 10 11).exec τ with hσ1
  set σ2 := (HS.op 12 .add (.v 8) (.c c₀) : HS 40 6).exec σ1 with hσ2
  have b12 : σ2.s 12 = bL0 c₀ m := by simp [σ2, setS, Op.f, a8, bL0]
  have s1b := sizeB_steps L (x := 12) (y := 13) (pw := 9) (f := 10) (i := 11) (by decide) (by decide) (by decide)
    σ2 _ b12
  have p1 : (par1 c₀).steps L τ ≤ 440 + m * 282 + bL0 c₀ m * 282 := by
    show (sizeB 0 8 9 10 11).steps L τ + (80 + (sizeB 12 13 9 10 11).steps L σ2) ≤ _
    omega
  obtain ⟨a12, a13⟩ := par1_exec c₀ m τ h0
  set τ1 := (par1 c₀).exec τ with hτ1
  have hw1 : ∀ x, (par1 c₀).wS x = (par1 0).wS x := fun x => rfl
  have a0 : τ1.s 0 = m := by rw [exec_s_frame 0 (par1 c₀) τ (by rw [hw1]; decide), h0]
  have a37 : τ1.s 37 = j := by rw [exec_s_frame 37 (par1 c₀) τ (by rw [hw1]; decide), h37]
  -- par2
  set ρ1 := (HS.op 14 .add (.v 13) (.c 2) : HS 40 6).exec τ1 with hρ1
  have r14 : ρ1.s 14 = bA c₀ m + 2 := by simp [ρ1, setS, Op.f, a13]
  have s2a := powB_steps L 2 (e := 14) (y := 15) (i := 11) (by decide) (by decide) ρ1 _ r14
  have p2 : par2.steps L τ1 ≤ 1060 + (bA c₀ m + 2) * 92 := by
    show 80 + ((powB 2 14 15 11).steps L ρ1 + (80 + (80 + (80 + (80 + (80 + (80 + (80 + (80 + (80 + (80 +
      80))))))))))) ≤ _
    linarith
  obtain ⟨b16, b17, b2, b3, b13⟩ := par2_exec c₀ m j τ1 a0 a37 a13
  set τ2 := par2.exec τ1 with hτ2
  -- par3
  have s3a := powB_steps L 2 (e := 3) (y := 4) (i := 11) (by decide) (by decide) τ2 _ b3
  obtain ⟨-, af, -⟩ := powB_exec 2 (e := 3) (y := 4) (i := 11) (by decide) (by decide) (by decide) τ2 _ b3
  set ρ2 := (powB 2 3 4 11).exec τ2 with hρ2
  have r17 : ρ2.s 17 = bQ c₀ m (cbP m j) := by rw [af 17 (by decide) (by decide), b17]
  have r13 : ρ2.s 13 = bA c₀ m := by rw [af 13 (by decide) (by decide), b13]
  have s3b := powB_steps L 2 (e := 17) (y := 1) (i := 11) (by decide) (by decide) ρ2 _ r17
  obtain ⟨-, bf, -⟩ := powB_exec 2 (e := 17) (y := 1) (i := 11) (by decide) (by decide) (by decide) ρ2 _ r17
  set ρ3 := (powB 2 17 1 11).exec ρ2 with hρ3
  set ρ4 := (HS.op 19 .add (.v 17) (.v 13) : HS 40 6).exec ρ3 with hρ4
  have r19 : ρ4.s 19 = bQ c₀ m (cbP m j) + bA c₀ m := by
    simp [ρ4, setS, Op.f, bf 17 (by decide) (by decide), bf 13 (by decide) (by decide), r17, r13]
  have s3c := powB_steps L 2 (e := 19) (y := 6) (i := 11) (by decide) (by decide) ρ4 _ r19
  have p3 : par3.steps L τ2 ≤
      380 + ((bP c₀ m (cbP m j)).W + bQ c₀ m (cbP m j) + (bQ c₀ m (cbP m j) + bA c₀ m)) * 92 := by
    show (powB 2 3 4 11).steps L τ2 + ((powB 2 17 1 11).steps L ρ2 + (80 + (powB 2 19 6 11).steps L ρ4)) ≤ _
    linarith
  set τ3 := par3.exec τ2 with hτ3
  have c13 : τ3.s 13 = bA c₀ m := by rw [exec_s_frame 13 par3 τ2 (by decide), b13]
  have c16 : τ3.s 16 = cbP m j := by rw [exec_s_frame 16 par3 τ2 (by decide), b16]
  -- par4
  have s4a := powB_steps L 2 (e := 13) (y := 20) (i := 11) (by decide) (by decide) τ3 _ c13
  obtain ⟨-, gf, -⟩ := powB_exec 2 (e := 13) (y := 20) (i := 11) (by decide) (by decide) (by decide) τ3 _ c13
  set ρ5 := (powB 2 13 20 11).exec τ3 with hρ5
  set ρ6 := (HS.op 22 .add (.v 13) (.c 1) : HS 40 6).exec ((HS.op 21 .add (.v 21) (.c 4) : HS 40 6).exec
    ((HS.op 21 .add (.v 16) (.v 20) : HS 40 6).exec ρ5)) with hρ6
  have r22 : ρ6.s 22 = bA c₀ m + 1 := by simp [ρ6, setS, Op.f, gf 13 (by decide) (by decide), c13]
  have s4b := powB_steps L 2 (e := 22) (y := 23) (i := 11) (by decide) (by decide) ρ6 _ r22
  obtain ⟨e23, -, -⟩ := powB_exec 2 (e := 22) (y := 23) (i := 11) (by decide) (by decide) (by decide) ρ6 _ r22
  set ρ7 := (HS.op 23 .add (.v 23) (.c 2) : HS 40 6).exec ((powB 2 22 23 11).exec ρ6) with hρ7
  have r23 : ρ7.s 23 = 2 ^ (bA c₀ m + 1) + 2 := by simp [ρ7, setS, Op.f, e23]
  have s4c := powB_steps L 3 (e := 23) (y := 22) (i := 11) (by decide) (by decide) ρ7 _ r23
  have p4 : par4.steps L τ3 ≤ 860 + (bA c₀ m + (bA c₀ m + 1) + (2 ^ (bA c₀ m + 1) + 2)) * 92 := by
    show (powB 2 13 20 11).steps L τ3 + (80 + (80 + (80 + ((powB 2 22 23 11).steps L ρ6 + (80 +
      ((powB 3 23 22 11).steps L ρ7 + (80 + (80 + 80)))))))) ≤ _
    linarith
  set τ4 := par4.exec τ3 with hτ4
  have d37 : τ4.s 37 = j := by
    rw [exec_s_frame 37 par4 τ3 (by decide), exec_s_frame 37 par3 τ2 (by decide),
      exec_s_frame 37 par2 τ1 (by decide), a37]
  -- par5
  set ρ8 := (HS.op 18 .add (.v 37) (.c 1) : HS 40 6).exec τ4 with hρ8
  have r18 : ρ8.s 18 = j + 1 := by simp [ρ8, setS, Op.f, d37]
  have s5 := powB_steps L 2 (e := 18) (y := 27) (i := 11) (by decide) (by decide) ρ8 _ r18
  have p5 : par5.steps L τ4 ≤ 180 + (j + 1) * 92 := by
    show 80 + (powB 2 18 27 11).steps L ρ8 ≤ _
    linarith
  show (par1 c₀).steps L τ + (par2.steps L τ1 + (par3.steps L τ2 + (par4.steps L τ3 + par5.steps L τ4))) ≤ _
  unfold parS
  linarith

/-- **The parameter program as a triple.** -/
theorem parP_HT {c₀ m j O L : ℕ} (B : ParOK c₀ m j O) :
    HT O L (fun τ => τ.s 0 = m ∧ τ.s 37 = j) (parP c₀)
      (fun τ' => ParOut c₀ m j τ') (parS c₀ m j) :=
  HT.of (fun τ hg h => parP_safe B τ hg h.1 h.2) (fun τ h => (parP_exec c₀ m j τ h.1 h.2).1)
    (fun τ h => parP_steps L c₀ m j τ h.1 h.2)


end HL

end RM

end RegularSampling
