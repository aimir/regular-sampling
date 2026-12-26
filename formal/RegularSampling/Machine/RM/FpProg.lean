/-
  Certified numerics on the machine: the whole `F_p` program (layout `HS 96 24`).

  `fpProg`: the first stage (`fpPre40`, lifted from `HS 40 6` by `fL`, `gL`), the weights, the working precision, the
  logistic values, the Laplacian, the bordering, the moments, the cumulants, `p + 10` (`58`), the exponential,
  `det · (2π)^m`, `M̃`, the root's round count (`75`) and the final fraction. `fpProg_HT`: from the node's input and
  `p` it writes `Fn` (`69`) and `Fd` (`66`), the values of the machine chain of `FpIn` (`I.w`, `I.a`, `I.D`, `I.mu`,
  `I.NE`, ...), under the size hypotheses `FpOK`. Frames by write sets (`Dep`, `HT.keepD`).
-/
import RegularSampling.Machine.RM.FpFin

namespace RegularSampling

namespace RM

namespace HL

open Num Finset IM.CumAux

/-! ### Frames by write sets -/

/-- `R` depends only on the variables in `W` and the arrays in `WA`. -/
def Dep (W WA : Finset ℕ) (R : St 96 24 → Prop) : Prop :=
  ∀ σ τ, R σ → (∀ x : Fin 96, x.val ∈ W → τ.s x = σ.s x) → (∀ B : Fin 24, B.val ∈ WA → τ.A B = σ.A B) → R τ

theorem Dep.and {W₁ W₂ A₁ A₂ : Finset ℕ} {R₁ R₂ : St 96 24 → Prop} (h₁ : Dep W₁ A₁ R₁) (h₂ : Dep W₂ A₂ R₂) :
    Dep (W₁ ∪ W₂) (A₁ ∪ A₂) (fun σ => R₁ σ ∧ R₂ σ) := fun σ τ h hs hA =>
  ⟨h₁ σ τ h.1 (fun x hx => hs x (mem_union_left _ hx)) (fun B hB => hA B (mem_union_left _ hB)),
    h₂ σ τ h.2 (fun x hx => hs x (mem_union_right _ hx)) (fun B hB => hA B (mem_union_right _ hB))⟩

theorem Dep.vstable {W WA : Finset ℕ} {R : St 96 24 → Prop} (h : Dep W WA R) {w : Finset ℕ}
    (hW : ∀ x ∈ W, x < 76 ∧ x ∉ w) : VStable w R :=
  fun σ τ hR hs hA => h σ τ hR (fun x hx => hs x (hW _ hx).1 (hW _ hx).2) (fun B _ => hA B)

theorem Dep.cum {W WA : Finset ℕ} {R : St 96 24 → Prop} (h : Dep W WA R) (hW : ∀ x ∈ W, x < 46 ∨ (49 < x ∧ x < 76))
    (hA : 19 ∉ WA) : CumStable R :=
  fun σ τ hR hs hA' => h σ τ hR (fun x hx => hs x (hW _ hx)) (fun B hB => hA' B (fun e => hA (by subst e; exact hB)))

theorem Dep.expo {W WA : Finset ℕ} {R : St 96 24 → Prop} (h : Dep W WA R) (hW : ∀ x ∈ W, x < 66) : ExpoStable R :=
  fun σ τ hR hs hA => h σ τ hR (fun x hx => hs x (hW _ hx)) (fun B _ => hA B)

theorem Dep.asg {W WA : Finset ℕ} {R : St 96 24 → Prop} (h : Dep W WA R) (x : Fin 96)
    (hW : ∀ y ∈ W, y < 76 ∧ y ≠ x.val) :
    ∀ σ τ, R σ → (∀ y : Fin 96, y.val < 76 → y ≠ x → τ.s y = σ.s y) → τ.A = σ.A → R τ :=
  fun σ τ hR hs hA => h σ τ hR (fun y hy => hs y (hW _ hy).1 (fun e => (hW _ hy).2 (by rw [e])))
    (fun B _ => congrFun hA B)

/-- **The frame rule by write sets.** -/
theorem HT.keepD {O L : ℕ} {P Q : St 96 24 → Prop} {s : HS 96 24} {S : ℕ} (h : HT O L P s Q S) {W WA : Finset ℕ}
    {R : St 96 24 → Prop} (hR : Dep W WA R) {Ws WAs : Finset ℕ} (ws : ∀ x : Fin 96, x.val ∉ Ws → s.wS x = false)
    (wa : ∀ B : Fin 24, B.val ∉ WAs → s.wA B = false) (hd : ∀ v ∈ W, v ∉ Ws) (hda : ∀ v ∈ WA, v ∉ WAs) :
    HT O L (fun σ => P σ ∧ R σ) s (fun σ => Q σ ∧ R σ) S :=
  h.frame fun σ hσ => hR σ _ hσ (fun x hx => exec_s_frame x s σ (ws x (hd _ hx)))
    (fun B hB => exec_A_frame B s σ (wa B (hda _ hB)))

/-! ### Write sets -/

theorem wtsP_ws : ∀ x : Fin 96, x.val ∉ ({42, 44, 45, 46, 47, 48, 49} : Finset ℕ) → wtsP.wS x = false := by decide
theorem wtsP_wa : ∀ B : Fin 24, B.val ∉ ({6} : Finset ℕ) → wtsP.wA B = false := by decide
theorem precP_ws : ∀ x : Fin 96, x.val ∉ ({40, 41, 52} : Finset ℕ) → precP.wS x = false := by decide
theorem precP_wa : ∀ B : Fin 24, B.val ∉ (∅ : Finset ℕ) → precP.wA B = false := by decide
theorem alP_ws : ∀ x : Fin 96, x.val ∉ ({50, 51, 56, 57, 58, 59, 60} : Finset ℕ) → alP.wS x = false := by decide
theorem alP_wa : ∀ B : Fin 24, B.val ∉ ({7} : Finset ℕ) → alP.wA B = false := by decide
theorem niP_ws : ∀ x : Fin 96, x.val ∉ ({50, 51, 52, 58, 60, 61, 62, 63, 64, 65, 66} : Finset ℕ) →
    niP.wS x = false := by decide
theorem niP_wa : ∀ B : Fin 24, B.val ∉ ({8} : Finset ℕ) → niP.wA B = false := by decide
theorem bordP_ws : ∀ x : Fin 96, x.val ∉ ({43, 53, 54, 55, 67, 68, 69, 70, 71, 72, 73, 74, 75} : Finset ℕ) →
    bordP.wS x = false := by decide
theorem bordP_wa : ∀ B : Fin 24, B.val ∉ ({9, 10, 11, 12} : Finset ℕ) → bordP.wA B = false := by decide

theorem momP_ws (ℓ₀ r₀ : ℕ) : ∀ x : Fin 96,
    x.val ∉ ({44, 45, 46, 47, 56, 57, 59, 60, 61, 62, 63} ∪ Ico 76 96 : Finset ℕ) → (momP ℓ₀ r₀).wS x = false := by
  intro x; rw [show (momP ℓ₀ r₀).wS x = (momP 0 0).wS x from rfl]; revert x; decide

theorem momP_wa (ℓ₀ r₀ : ℕ) : ∀ B : Fin 24, B.val ∉ ({13, 14, 15, 16, 17, 18} : Finset ℕ) →
    (momP ℓ₀ r₀).wA B = false := by
  intro B; rw [show (momP ℓ₀ r₀).wA B = (momP 0 0).wA B from rfl]; revert B; decide

/-! ### The lift of the first stage -/

/-- The variables of `HS 40 6` inside `HS 96 24`. -/
def fL : Fin 40 → Fin 96 := fun x => Fin.castLE (by norm_num) x
/-- The arrays of `HS 40 6` inside `HS 96 24`. -/
def gL : Fin 6 → Fin 24 := fun B => Fin.castLE (by norm_num) B

theorem fL_inj : Function.Injective fL := fun x y h => Fin.castLE_injective _ h
theorem gL_inj : Function.Injective gL := fun x y h => Fin.castLE_injective _ h

/-! ### The inputs and the machine chain -/

/-- The inputs of the `F_p` program: the constants, the node, the precision and the formula's orders. -/
structure FpIn where
  c₀ : ℕ
  c₁ : ℕ
  p₀ : ℕ
  n : ℕ
  d : ℕ
  E : ℕ
  A : ℕ
  u : ℕ
  p : ℕ
  ℓ₀ : ℕ
  r₀ : ℕ

namespace FpIn

variable (I : FpIn)

/-- The number of residual vertices. -/
def m : ℕ := mOf I.E I.n
/-- The β* precision. -/
def j' : ℕ := fpJ I.c₁ I.p₀ I.m I.p
/-- The β* parameters. -/
def P : BP := coinP I.c₀ I.E I.n I.j'
/-- The β* rounds. -/
def T : ℕ := coinT I.c₀ I.E I.n I.j'
/-- The residual degrees. -/
def y (i : ℕ) : ℕ := if h : i < I.m then yOf I.n I.d I.E I.A ⟨i, h⟩ else 0
/-- The β* iterate. -/
def ub (i : ℕ) : ℕ := if h : i < I.m then iterT I.P (yOf I.n I.d I.E I.A) I.T ⟨i, h⟩ else 0
/-- The weights. -/
def w (i : ℕ) : ℕ := expFix I.P.Q (I.ub i) I.P.N
/-- The weights' denominator. -/
def bW : ℕ := expFix I.P.Q I.P.Lq I.P.N
/-- The working precision. -/
def Pp : ℕ := I.j' + I.m + 6
/-- The logistic values. -/
def a (j k : ℕ) : ℕ := aLN I.Pp I.bW I.w j k
/-- The scaled Laplacian. -/
def Nm (j k : ℕ) : ℤ := niN I.Pp I.m I.a j k
/-- The determinant. -/
def D : ℤ := (Border.bord I.Nm I.m).1
/-- The adjugate. -/
def Ad : ℕ → ℕ → ℤ := (Border.bord I.Nm I.m).2
/-- The moments. -/
def mu (s : ℕ) : ℤ := numMuM I.m I.ℓ₀ s I.Ad I.D I.Pp I.a
/-- The exponent's numerator. -/
def NE : ℤ := ∑ r ∈ Icc 1 I.r₀, cumZ I.mu r * denM I.D I.ℓ₀ ^ (I.r₀ - r) * (I.r₀.descFactorial (I.r₀ - r) : ℤ)
/-- The exponent's denominator. -/
def DE : ℤ := denE I.D I.ℓ₀ I.r₀
/-- `p + 10`. -/
def P0 : ℕ := I.p + 10
/-- `e^{expo}`, numerator and denominator. -/
def En : ℕ := eEn I.NE I.DE I.P0
def Ed : ℕ := eEd I.NE I.DE I.P0
/-- `det · (2π)^m`, numerator and denominator. -/
def Vn : ℕ := (I.D * (2 * pnZ I.Pp) ^ I.m).toNat
def Vd : ℕ := (4 ^ I.Pp * pdN I.Pp) ^ I.m
/-- `M̃`, numerator and denominator. -/
def Mn : ℕ := mnN I.m I.w I.y I.bW
def Md : ℕ := mdN I.m I.w I.y I.bW
/-- The round count of the square root. -/
def Bc : ℕ := I.m * (2 * I.Pp * I.Pp + 30 * I.Pp + I.m + 2) + (I.P0 + 1)
/-- **The output fraction.** -/
def Fn : ℕ := 2 * I.Mn * I.En * (I.Vd * 2 ^ I.P0)
def Fd : ℕ := I.Md * I.Ed * Nat.sqrt (I.Vn * I.Vd * 4 ^ I.P0)

theorem y_lt {i : ℕ} (h : i < I.m) : I.y i = yOf I.n I.d I.E I.A ⟨i, h⟩ := dif_pos h
theorem ub_lt {i : ℕ} (h : i < I.m) : I.ub i = iterT I.P (yOf I.n I.d I.E I.A) I.T ⟨i, h⟩ := dif_pos h

end FpIn

/-! ### The program -/

/-- `j' − p₀ m − c₁ + 10 = p + 10`. -/
def p0E (c₁ p₀ : ℕ) : E := qa (qs (qs (qv 37) (qm (qc p₀) (qv 0))) (qc c₁)) (qc 10)

/-- `m (2 P'² + 30 P' + m + 2) + (P₀ + 1)`. -/
def bcE : E := qa (qm (qv 0) (qa (qa (qa (qm (qm (qc 2) (qv 40)) (qv 40)) (qm (qc 30) (qv 40))) (qv 0)) (qc 2)))
  (qa (qv 58) (qc 1))

/-- **The `F_p` program.** -/
def fpProg (c₀ c₁ p₀ ℓ₀ r₀ : ℕ) : HS 96 24 :=
  .seq ((fpPre40 c₀ c₁ p₀).rename fL gL) (.seq wtsP (.seq precP (.seq alP (.seq niP (.seq bordP
    (.seq (momP ℓ₀ r₀) (.seq (cumP ℓ₀ r₀) (.seq (asgP 58 76 (p0E c₁ p₀)) (.seq expoP (.seq piP (.seq mtilP
      (.seq (asgP 75 76 bcE) finP))))))))))))

theorem p0_chk (c₁ p₀ : ℕ) : (p0E c₁ p₀).gv 76 = true ∧ (p0E c₁ p₀).lc 0 = true ∧ 76 + (p0E c₁ p₀).dep ≤ 96 ∧
    (p0E c₁ p₀).ni = true ∧ bcE.gv 76 = true ∧ bcE.lc 0 = true ∧ 76 + bcE.dep ≤ 96 ∧ bcE.ni = true := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl⟩ <;> simp [p0E, bcE, qc, qv, qa, qs, qm, Ex.dep]

/-- The value-size exponents of the blocks: moments, cumulants, the two small assignments, the exponential, `π`,
`M̃` and the final fraction. -/
structure FpMu where
  M : ℕ
  C : ℕ
  A : ℕ
  E : ℕ
  P : ℕ
  T : ℕ
  F : ℕ

/-- **The size hypotheses of the `F_p` program**, stage by stage. -/
structure FpOK (I : FpIn) (O L K : ℕ) (μ : FpMu) (Zw Ew Bd : ℕ) (Bn : ℤ) : Prop where
  pre : PreOK I.c₀ I.c₁ I.p₀ I.n I.d I.E I.A I.u I.p O L
  hu : ∀ i < I.m, I.ub i ≤ Zw
  hLq : I.P.Lq ≤ Zw
  hN1 : 1 ≤ I.P.N
  hBw : expB I.P.Q Zw I.P.N < O
  hmO : I.m + 1 < O
  hmL : I.m ≤ L
  hPO : 2 ^ I.Pp < O
  hw : ∀ i < I.m, I.w i ≤ Ew
  hbW : I.bW ≤ Ew
  hb1 : 1 ≤ I.bW
  hBa : 2 ^ I.Pp * (Ew * Ew) + 2 * (Ew * Ew) + I.m * I.m < O
  hmmL : I.m * I.m ≤ L
  ni : NiOK I.m I.Pp O L I.a
  bo : BordOK I.m O L I.Nm Bn
  mom : MomB I.ℓ₀ I.r₀ I.m I.Pp I.D I.a I.Ad Bd L K μ.M
  momO : MomO I.ℓ₀ I.r₀ K μ.M O
  cum : CumB I.ℓ₀ I.r₀ I.mu I.D L K μ.C
  cumO : CumO I.ℓ₀ I.r₀ K μ.C O
  hμC1 : 1 ≤ μ.C
  hμ1 : 1 ≤ μ.A
  hKμ : K ≤ 2 ^ μ.A
  hp0 : I.j' + I.p₀ + I.c₁ + I.m + 10 ≤ 2 ^ μ.A
  hp0O : (2 : ℤ) ^ (μ.A * (p0E I.c₁ I.p₀).WA K) < O
  expo : ExpoB I.NE I.DE I.P0 K μ.E
  expoO : ExpoO I.NE I.DE I.P0 K μ.E O
  pi : PiB I.Pp I.m I.D K μ.P
  piO : PiO K μ.P O
  mt : MtB I.m I.w I.y I.bW K μ.T L
  mtO : MtO K μ.T O
  hbc : I.m + I.Pp + I.P0 + 30 ≤ 2 ^ μ.A
  hbcO : (2 : ℤ) ^ (μ.A * bcE.WA K) < O
  fin : FinB I.Mn I.Md I.En I.Ed I.Vn I.Vd I.P0 I.Bc K μ.F
  finO : FinO K μ.F O
  hVn : 0 ≤ I.D * (2 * pnZ I.Pp) ^ I.m

/-- The operation count of the `F_p` program. -/
def fpS (I : FpIn) (K L : ℕ) : ℕ :=
  preS I.c₀ I.c₁ I.p₀ I.n I.E I.p L + (wtsS I.m I.P.N L + ((280 + I.Pp * 92) + (alS I.m L + (niS I.m L +
    ((80 + (20 + I.m * (bstepS I.m I.m L + 12))) + ((momPreS I.ℓ₀ I.r₀ K L + momLS I.ℓ₀ I.r₀ I.m K L) +
      (cumS I.ℓ₀ I.r₀ K L + (((p0E I.c₁ I.p₀).cb K L + 80) + (expoS I.NE I.DE I.P0 K L + (piS K L +
        (mtS K L + ((bcE.cb K L + 80) + finS I.Bc K L))))))))))))

/-! ### The facts carried between the stages -/

namespace FpIn

variable (I : FpIn)

/-- The node: `m`, `j'`, the degrees. -/
def C0 (σ : St 96 24) : Prop := σ.s 0 = I.m ∧ σ.s 37 = I.j' ∧ ∀ i < I.m, σ.A 0 i = I.y i
/-- The weights. -/
def CW (σ : St 96 24) : Prop := σ.s 42 = I.bW ∧ ∀ i < I.m, σ.A 6 i = I.w i
/-- The working precision. -/
def CP (σ : St 96 24) : Prop := σ.s 40 = I.Pp
/-- The logistic values. -/
def CA (σ : St 96 24) : Prop := ∀ j < I.m, ∀ k < I.m, σ.A 7 (j * I.m + k) = I.a j k
/-- The determinant. -/
def CD (σ : St 96 24) : Prop := σ.s 43 = I.D
/-- The moments. -/
def CM (σ : St 96 24) : Prop := ∀ s ≤ I.r₀, σ.A 13 s = I.mu s
/-- The exponent. -/
def CE (σ : St 96 24) : Prop := σ.s 48 = I.NE ∧ σ.s 49 = I.DE
/-- `P₀`. -/
def C58 (σ : St 96 24) : Prop := σ.s 58 = I.P0
/-- The exponential. -/
def CX (σ : St 96 24) : Prop := σ.s 67 = I.En ∧ σ.s 68 = I.Ed
/-- `det · (2π)^m`. -/
def CV (σ : St 96 24) : Prop := σ.s 72 = I.D * (2 * pnZ I.Pp) ^ I.m ∧ σ.s 73 = I.Vd
/-- `M̃`. -/
def CT (σ : St 96 24) : Prop := σ.s 64 = I.Mn ∧ σ.s 65 = I.Md
/-- The round count. -/
def CB (σ : St 96 24) : Prop := σ.s 75 = I.Bc

theorem dC0 : Dep {0, 37} {0} I.C0 := fun σ τ h hs hA =>
  ⟨(hs 0 (by decide)).trans h.1, (hs 37 (by decide)).trans h.2.1,
    fun i hi => by rw [hA 0 (by decide)]; exact h.2.2 i hi⟩
theorem dCW : Dep {42} {6} I.CW := fun σ τ h hs hA =>
  ⟨(hs 42 (by decide)).trans h.1, fun i hi => by rw [hA 6 (by decide)]; exact h.2 i hi⟩
theorem dCP : Dep {40} ∅ I.CP := fun σ τ h hs _ => (hs 40 (by decide)).trans h
theorem dCA : Dep ∅ {7} I.CA := fun σ τ h _ hA j hj k hk => by rw [hA 7 (by decide)]; exact h j hj k hk
theorem dCD : Dep {43} ∅ I.CD := fun σ τ h hs _ => (hs 43 (by decide)).trans h
theorem dCM : Dep ∅ {13} I.CM := fun σ τ h _ hA s hs => by rw [hA 13 (by decide)]; exact h s hs
theorem dCE : Dep {48, 49} ∅ I.CE := fun σ τ h hs _ => ⟨(hs 48 (by decide)).trans h.1, (hs 49 (by decide)).trans h.2⟩
theorem dC58 : Dep {58} ∅ I.C58 := fun σ τ h hs _ => (hs 58 (by decide)).trans h
theorem dCX : Dep {67, 68} ∅ I.CX := fun σ τ h hs _ => ⟨(hs 67 (by decide)).trans h.1, (hs 68 (by decide)).trans h.2⟩
theorem dCV : Dep {72, 73} ∅ I.CV := fun σ τ h hs _ => ⟨(hs 72 (by decide)).trans h.1, (hs 73 (by decide)).trans h.2⟩
theorem dCT : Dep {64, 65} ∅ I.CT := fun σ τ h hs _ => ⟨(hs 64 (by decide)).trans h.1, (hs 65 (by decide)).trans h.2⟩
theorem dCB : Dep {75} ∅ I.CB := fun σ τ h hs _ => (hs 75 (by decide)).trans h

end FpIn

/-- **The `F_p` program as a triple**: from the node's input and `p`, the fraction `Fn/Fd` into `69`/`66`. -/
theorem fpProg_HT {I : FpIn} {O L K : ℕ} {μ : FpMu} {Zw Ew Bd : ℕ} {Bn : ℤ} (hO1 : 1 ≤ O)
    (H : FpOK I O L K μ Zw Ew Bd Bn) :
    HT O L (fun τ => PIn I.n I.d I.E I.A I.u (pull fL gL τ) ∧ τ.s 37 = I.p) (fpProg I.c₀ I.c₁ I.p₀ I.ℓ₀ I.r₀)
      (fun τ => (I.C0 τ ∧ I.CW τ) ∧ τ.s 69 = (I.Fn : ℤ) ∧ τ.s 66 = (I.Fd : ℤ)) (fpS I K L) := by
  obtain ⟨pg, pl, pd, pn, bg, bl, bd, bn⟩ := p0_chk I.c₁ I.p₀
  -- the first stage
  have t0 : HT O L (fun τ => PIn I.n I.d I.E I.A I.u (pull fL gL τ) ∧ τ.s 37 = I.p)
      ((fpPre40 I.c₀ I.c₁ I.p₀).rename fL gL)
      (fun τ => (τ.s 0 = I.m ∧ τ.s 1 = 2 ^ I.P.Q ∧ τ.s 2 = I.P.N ∧ τ.s 6 = I.P.Lq ∧
        ∀ i < I.m, τ.A 1 i = I.ub i) ∧ I.C0 τ) (preS I.c₀ I.c₁ I.p₀ I.n I.E I.p L) :=
    ((fpPre40_HT H.pre).rename fL_inj gL_inj (R := fun _ => True) (fun _ _ _ => trivial)).conseq
      (fun τ h => ⟨h, trivial⟩)
      (fun τ ⟨h, _⟩ => ⟨⟨h.hm, h.hQ, h.hN, h.hL, fun i hi => by rw [I.ub_lt hi]; exact h.hu i hi⟩,
        h.hm, h.hJ, fun i hi => by rw [I.y_lt hi]; exact h.hy i hi⟩) le_rfl
  -- the weights
  have t1 := (wtsP_HT (L := L) hO1 H.hu H.hLq H.hN1 H.hBw H.hmO H.hmL).keepD I.dC0 wtsP_ws wtsP_wa
    (by decide) (by decide)
  -- the working precision
  have t2 := (precP_HT (L := L) hO1 (m := I.m) (j' := I.j') H.hPO).keepD (I.dC0.and I.dCW) precP_ws precP_wa
    (by decide) (by decide)
  -- the logistic values
  have t3 := (alP_HT (L := L) hO1 H.hw H.hbW H.hb1 H.hBa H.hmmL).keepD (I.dC0.and I.dCP) alP_ws alP_wa
    (by decide) (by decide)
  -- the Laplacian
  have t4 := (niP_HT (L := L) hO1 H.ni).keepD ((I.dC0.and I.dCW).and I.dCP) niP_ws niP_wa (by decide) (by decide)
  -- the bordering
  have t5 := (bordP_HT (L := L) hO1 H.bo).keepD (((I.dC0.and I.dCW).and I.dCP).and I.dCA) bordP_ws bordP_wa
    (by decide) (by decide)
  -- the moments
  have t6 := (momP_HT hO1 H.mom H.momO).keepD (I.dC0.and I.dCW) (momP_ws I.ℓ₀ I.r₀) (momP_wa I.ℓ₀ I.r₀)
    (by decide) (by decide)
  -- the cumulants
  have hD7 := (((I.dC0.and I.dCW).and I.dCP).and I.dCD).and I.dCM
  have t7 := cumP_HT hO1 H.cum H.cumO H.hμC1 (hD7.cum (by decide) (by decide)) (fun σ h => h.1.2) (fun σ h => h.2)
  -- `P₀ = p + 10`
  have hD8 := hD7.and I.dCE
  have l1 : ∀ v : ℕ, v ≤ I.j' + I.p₀ + I.c₁ + I.m + 10 → |(v : ℤ)| ≤ 2 ^ μ.A := fun v hv => leaf_nat (le_trans hv H.hp0)
  have t8 : HT O L (fun σ => ((((((I.C0 σ ∧ I.CW σ) ∧ I.CP σ) ∧ I.CD σ) ∧ I.CM σ) ∧ I.CE σ)))
      (asgP 58 76 (p0E I.c₁ I.p₀))
      (fun σ => ((((((I.C0 σ ∧ I.CW σ) ∧ I.CP σ) ∧ I.CD σ) ∧ I.CM σ) ∧ I.CE σ)) ∧ σ.s 58 = (I.P0 : ℤ))
      ((p0E I.c₁ I.p₀).cb K L + 80) :=
    asg_HT hO1 76 K 76 58 (p0E I.c₁ I.p₀) _ _ _ pg pl le_rfl pd
      (fun σ h => by
        obtain ⟨⟨⟨⟨⟨⟨h0, h37, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := id h
        have sd : (p0E I.c₁ I.p₀).Sd L K μ.A [] σ := by
          simp only [p0E, Sd_qa, Sd_qs, Sd_qm, Sd_qc, Sd_qv, h0, h37]
          exact ⟨⟨⟨l1 _ (by omega), l1 _ (by omega), l1 _ (by omega)⟩, l1 _ (by omega)⟩,
            by simpa using l1 10 (by omega)⟩
        refine ⟨Ex.ok_of_sdW pn H.hμ1 (Ex.envB0 μ.A) H.hKμ sd (Ex.envZ0 μ.A) H.hp0O, ?_, h⟩
        simp only [p0E, ev_qa, ev_qs, ev_qm, ev_qc, ev_qv, h0, h37, FpIn.P0, FpIn.j', fpJ]
        push_cast; ring)
      (hD8.asg 58 (by decide))
  -- the exponential
  have hD9 := hD8.and I.dC58
  have t9 := expoP_HT (L := L) hO1 H.expo H.expoO (hD9.expo (by decide)) (fun σ h => ⟨h.1.2.1, h.1.2.2, h.2⟩)
  -- `det · (2π)^m`
  have hD10 := hD9.and I.dCX
  have t10 := piP_HT (L := L) hO1 H.pi H.piO (hD10.vstable (by decide)) (fun σ h => by
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, -, -⟩, -⟩, h40⟩, h43⟩, -⟩, -⟩, -⟩, -⟩ := h
    exact ⟨h0, h40, h43⟩)
  -- `M̃`
  have hD11 := hD10.and I.dCV
  have t11 := mtilP_HT (L := L) hO1 H.mt H.mtO (hD11.vstable (by decide)) (fun σ h => by
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, -, hy⟩, h42, hw⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
    exact ⟨h0, h42, hw, hy⟩)
  -- the round count
  have hD12 := hD11.and I.dCT
  have l2 : ∀ v : ℕ, v ≤ I.m + I.Pp + I.P0 + 30 → |(v : ℤ)| ≤ 2 ^ μ.A := fun v hv => leaf_nat (le_trans hv H.hbc)
  have t12 : HT O L (fun σ => (((((((((I.C0 σ ∧ I.CW σ) ∧ I.CP σ) ∧ I.CD σ) ∧ I.CM σ) ∧ I.CE σ) ∧ I.C58 σ) ∧
        I.CX σ) ∧ I.CV σ) ∧ I.CT σ)) (asgP 75 76 bcE)
      (fun σ => (((((((((I.C0 σ ∧ I.CW σ) ∧ I.CP σ) ∧ I.CD σ) ∧ I.CM σ) ∧ I.CE σ) ∧ I.C58 σ) ∧
        I.CX σ) ∧ I.CV σ) ∧ I.CT σ) ∧ σ.s 75 = (I.Bc : ℤ)) (bcE.cb K L + 80) :=
    asg_HT hO1 76 K 76 75 bcE _ _ _ bg bl le_rfl bd
      (fun σ h => by
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, -, -⟩, -⟩, h40⟩, -⟩, -⟩, -⟩, h58⟩, -⟩, -⟩, -⟩ := id h
        have h40 : σ.s 40 = I.Pp := h40
        have h58 : σ.s 58 = I.P0 := h58
        have sd : bcE.Sd L K μ.A [] σ := by
          simp only [bcE, Sd_qa, Sd_qm, Sd_qc, Sd_qv, h0, h40, h58]
          have a2 : |(2 : ℤ)| ≤ 2 ^ μ.A := by simpa using l2 2 (by omega)
          have a30 : |(30 : ℤ)| ≤ 2 ^ μ.A := by simpa using l2 30 (by omega)
          have a1 : |(1 : ℤ)| ≤ 2 ^ μ.A := by simpa using l2 1 (by omega)
          have am : |(I.m : ℤ)| ≤ 2 ^ μ.A := l2 _ (by omega)
          have aP : |(I.Pp : ℤ)| ≤ 2 ^ μ.A := l2 _ (by omega)
          have a0 : |(I.P0 : ℤ)| ≤ 2 ^ μ.A := l2 _ (by omega)
          exact ⟨⟨am, ⟨⟨⟨⟨⟨a2, aP⟩, aP⟩, ⟨a30, aP⟩⟩, am⟩, a2⟩⟩, a0, a1⟩
        refine ⟨Ex.ok_of_sdW bn H.hμ1 (Ex.envB0 μ.A) H.hKμ sd (Ex.envZ0 μ.A) H.hbcO, ?_, h⟩
        simp only [bcE, ev_qa, ev_qm, ev_qc, ev_qv, h0, h40, h58, FpIn.Bc]
        push_cast; ring)
      (hD12.asg 75 (by decide))
  -- the final fraction
  have hD13 := hD12.and I.dCB
  have t13 := finP_HT (L := L) hO1 H.fin H.finO (hD13.vstable (by decide)) (fun σ h => by
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, h58⟩, ⟨h67, h68⟩⟩, ⟨h72, h73⟩⟩, ⟨h64, h65⟩⟩, h75⟩ := h
    refine ⟨h64, h65, h67, h68, ?_, h73, h58, h75⟩
    rw [h72]; exact (Int.toNat_of_nonneg H.hVn).symm)
  -- the chain
  have c13 := t13.post (Q' := fun τ => (I.C0 τ ∧ I.CW τ) ∧ τ.s 69 = (I.Fn : ℤ) ∧ τ.s 66 = (I.Fd : ℤ))
    fun σ h => by obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc0, hcw⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, h69, h66⟩ := h; exact ⟨⟨hc0, hcw⟩, h69, h66⟩
  have c12 := HT.seq hO1 t12 (c13.pre fun σ h => h)
  have c11 := HT.seq hO1 t11 (c12.pre fun σ h => h)
  have c10 := HT.seq hO1 t10 (c11.pre fun σ h => h)
  have c9 := HT.seq hO1 t9 (c10.pre fun σ h => h)
  have c8 := HT.seq hO1 t8 (c9.pre fun σ h => h)
  have c7 := HT.seq hO1 t7 (c8.pre fun σ h => ⟨h.1.1, h.1.2, h.2⟩)
  have c6 := HT.seq hO1 t6 (c7.pre fun σ ⟨⟨⟨hc, _⟩, h13⟩, hc0, hcw⟩ =>
    ⟨⟨⟨⟨hc0, hcw⟩, hc.hQ⟩, hc.hD⟩, fun s hs => h13 s (by omega)⟩)
  have c5 := HT.seq hO1 t5 (c6.pre fun σ ⟨⟨h0, _, h43, _, h9⟩, ⟨⟨hc0, hcw⟩, hP⟩, ha⟩ =>
    ⟨⟨h0, hP, h43, ha, h9⟩, hc0, hcw⟩)
  have c4 := HT.seq hO1 t4 (c5.pre fun σ ⟨⟨hni, h8⟩, hc⟩ => ⟨⟨hni.1, h8⟩, hc, hni.2.2⟩)
  have c3 := HT.seq hO1 t3 (c4.pre fun σ ⟨⟨hal, ha⟩, h0, hP⟩ =>
    ⟨⟨hal.1, hal.2.1, ha⟩, ⟨h0, hal.2.2.1, hal.2.2.2⟩, hP⟩)
  have c2 := HT.seq hO1 t2 (c3.pre fun σ ⟨⟨h40, h41⟩, h0, hw⟩ =>
    ⟨⟨h0.1, h41, hw.1, hw.2⟩, h0, by show σ.s 40 = I.Pp; rw [h40]; simp [FpIn.Pp]⟩)
  have c1 := HT.seq hO1 t1 (c2.pre fun σ ⟨⟨h6, h42⟩, h0⟩ => ⟨⟨h0.1, h0.2.1⟩, h0, h42, h6⟩)
  exact HT.seq hO1 t0 (c1.pre fun σ h => h)

end HL

end RM

end RegularSampling
