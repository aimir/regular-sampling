/-
  M5, formula nodes: the base coins of SAR-BF on the machine (`CoinSpec`), assembled from three parts.

  The coin machine runs on `7 + ab` registers, `ab = 64 + (2 + X)`: the coin registers of `apxCoinRS`, the
  proposal's block, the output and flag registers, and `X` scratch registers. On the child `c = expose u S`:
  * `tyL` writes `1` into the scratch register `tR` iff `c` is an FB-fallback node (`TySpec`);
  * at FB-fallback children, `fbRS` runs FB once on `c` and writes its success into `sR` (`FbSpec`), and on
    success the machine coin `apxCoinRS apxF` decides with bias `1/(c_FB q(S) U(v) B̃)`;
  * at the other children, the machine coin `apxCoinRS apxG` decides with bias `U(c)/(q(S) U(v) B̃)`;
  the approximation programs `apxG`, `apxF` meet `ApxSpec`. `outL` copies the result into the output register.
-/
import RegularSampling.Full.FormLeaf
import RegularSampling.Machine.RM.RSApprox

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-! ### Layout -/

section Layout

variable (X : ℕ)

/-- The data region of the coin. -/
abbrev abC : ℕ := 64 + (2 + X)

/-- The coin's state: coin registers, the proposal's block with `S`, then `z` (output, flag, scratch). -/
def cst (n d E A u : ℕ) (S : ℕ) (z : Fin (2 + X) → ℕ) : Fin (7 + abC X) → ℕ :=
  Fin.append (cr 0 0 0 0 0 0 0) (Fin.append (Function.update (propB n d E A u 0) 7 S) z)

/-- The data part of the coin's state. -/
def cdat (n d E A u : ℕ) (S : ℕ) (z : Fin (2 + X) → ℕ) : Fin (abC X) → ℕ :=
  Fin.append (Function.update (propB n d E A u 0) 7 S) z

variable (hX : 2 ≤ X)

/-- Scratch registers of the coin's state. -/
def zS (x : Fin X) : Fin (2 + X) := Fin.natAdd 2 x

/-- The type flag and the success flag (`cTR`, `cSR`). -/
def cTR : Fin (2 + X) := zS X ⟨0, by omega⟩
def cSR : Fin (2 + X) := zS X ⟨1, by omega⟩

/-- The output register. -/
def oZ : Fin (2 + X) := Fin.castAdd X 0

/-- A register of the `z` part in the coin's state. -/
def zR (i : Fin (2 + X)) : Fin (7 + abC X) := Fin.natAdd 7 (Fin.natAdd 64 i)

end Layout

/-- The `z` parts the coin starts from: output and scratch registers zero (the flag arbitrary). -/
def ZOk (X : ℕ) (z : Fin (2 + X) → ℕ) : Prop := z (oZ X) = 0 ∧ (∀ x, z (zS X x) = 0) ∧ ∀ i, z i ≤ 1

/-! ### The parts' specifications -/

/-- The node and proposal outcome at which a coin is tossed. -/
structure CoinAt (Θ : FullParams) (n d : ℕ) (v : RegNode n) (h : v.residual.Nonempty) (S : Finset (Fin n)) :
    Prop where
  h2 : 2 * d ≤ n - 1
  hne : (regAdj n d).Nonempty
  hvis : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v
  hform : (Θ.nodeType d v).isFormula = true
  hU : 0 < Θ.U n d v
  hS : (proposal d v (RegNode.exposed (Θ.rule d) v h)).dist S ≠ 0

/-- The child of the coin. -/
def cChild (Θ : FullParams) {n : ℕ} (d : ℕ) (v : RegNode n) (h : v.residual.Nonempty) (S : Finset (Fin n)) :
    RegNode n :=
  v.expose (RegNode.exposed (Θ.rule d) v h) S

/-- **The type flag**: `1` iff the child is an FB-fallback node, in polynomially many steps and bits. -/
def TySpec (Θ : FullParams) (X : ℕ) (hX : 2 ≤ X) (tyL : LS (7 + abC X)) (P : Polynomial ℕ) : Prop :=
  ∀ n d (v : RegNode n) (h : v.residual.Nonempty) S, CoinAt Θ n d v h S → ∀ z, ZOk X z →
    LS.Run tyL (cst X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S) z)
      (cst X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S)
        (Function.update z (cTR X hX) (if Θ.nodeType d (cChild Θ d v h S) = .fbFallback then 1 else 0)))
      (P.eval n) (P.eval n)

/-- **One FB run at an FB-fallback child**, its success in `sR`. -/
def FbSpec (Θ : FullParams) (X : ℕ) (hX : 2 ≤ X) (fbRS : RS (7 + abC X)) (Ec Cc : ℕ) : Prop :=
  ∀ k e', Ec ≤ e' → ∃ (KF : Polynomial ℕ) (cF : ℕ), cF ≤ Cc ∧ ∀ n d (v : RegNode n) (h : v.residual.Nonempty) S,
    CoinAt Θ n d v h S → Θ.nodeType d (cChild Θ d v h S) = .fbFallback → ∀ z, ZOk X z → ∀ b,
    Impl (fbRS.den k b (cst X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S)
        (Function.update z (cTR X hX) 1)))
      (resDS d (cChild Θ d v h S)).fbGraph
      (fun o => cst X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S)
        (Function.update (Function.update z (cTR X hX) 1) (cSR X hX) o.isSome.toNat))
      (((KF.eval n : ℕ) : ℝ≥0∞) * (((b + 1) ^ cF : ℕ) : ℝ≥0∞)) e'

/-- An approximation program for the machine coin of bias `x` and size `c` on the data `σ`
(the hypotheses of `apxCoinRS_realCoin`). -/
def ApxFor {X : ℕ} (apx : RS (7 + abC X)) (σ : Fin (abC X) → ℕ) (x : ℝ) (c k b : ℕ) (Ka : ℝ≥0∞) (e : ℕ) : Prop :=
  ∃ A : ℕ → ℤ, (∀ j, |(A j : ℝ) - 2 ^ j * x| ≤ 1) ∧ (∀ j, Nat.size (A j).natAbs ≤ c + j + 1) ∧
    ∀ j u, u < 2 ^ j → Impl (apx.den k b (apE σ (j, u))) (Rand.work c (c + j)) (fun _ => apA σ A j u) Ka e

/-- **The approximation programs** of the two machine coins. -/
def ApxSpec (Θ : FullParams) (X : ℕ) (hX : 2 ≤ X) (apxG apxF : RS (7 + abC X)) (Ec Cc : ℕ) : Prop :=
  ∀ k e', Ec ≤ e' → ∃ (KA : Polynomial ℕ) (ca : ℕ), ca ≤ Cc ∧ ∀ n d (v : RegNode n) (h : v.residual.Nonempty) S,
    CoinAt Θ n d v h S → ∀ z, ZOk X z → ∀ b,
    (Θ.nodeType d (cChild Θ d v h S) ≠ .fbFallback →
      ApxFor apxG (cdat X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S)
          (Function.update z (cTR X hX) 0))
        (Θ.Ureal d (cChild Θ d v h S) /
          (qp d v (RegNode.exposed (Θ.rule d) v h) S * Θ.Ureal d v * Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h)))
        (Θ.coinSize d (cChild Θ d v h S)) k b (((KA.eval n : ℕ) : ℝ≥0∞) * (((b + 1) ^ ca : ℕ) : ℝ≥0∞)) e') ∧
    (Θ.nodeType d (cChild Θ d v h S) = .fbFallback → (resDS d (cChild Θ d v h S)).graphs.Nonempty →
      ApxFor apxF (cdat X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S)
          (Function.update (Function.update z (cTR X hX) 1) (cSR X hX) 0))
        (1 / ((resDS d (cChild Θ d v h S)).cFB * qp d v (RegNode.exposed (Θ.rule d) v h) S * Θ.Ureal d v *
          Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h)))
        (formulaWork v) k b (((KA.eval n : ℕ) : ℝ≥0∞) * (((b + 1) ^ ca : ℕ) : ℝ≥0∞)) e')

/-! ### The machine -/

section Machine

variable (X : ℕ) (hX : 2 ≤ X)

/-- Output: `oZ := r`, then clear `r` and the type flag. -/
def cOutL : LS (7 + abC X) :=
  .seq (.assign (zR X (oZ X)) (.var (Fin.castAdd (abC X) 3))) (.seq (.assign (Fin.castAdd (abC X) 3) (.const 0))
    (.assign (zR X (cTR X hX)) (.const 0)))

/-- Clear the success flag. -/
def clrS : LS (7 + abC X) := .assign (zR X (cSR X hX)) (.const 0)

/-- The FB-fallback branch: one FB run, then on success the machine coin. -/
def fbBr (fbRS apxF : RS (7 + abC X)) : RS (7 + abC X) :=
  .seq fbRS (.ite (.var (zR X (cSR X hX))) (.seq (.det (clrS X hX)) (apxCoinRS apxF)) (.det (clrS X hX)))

/-- **The coin machine** on the coin's layout. -/
def cRS0 (tyL : LS (7 + abC X)) (fbRS apxG apxF : RS (7 + abC X)) : RS (7 + abC X) :=
  .seq (.det tyL) (.seq (.ite (.var (zR X (cTR X hX))) (fbBr X hX fbRS apxF) (apxCoinRS apxG)) (.det (cOutL X hX)))

theorem abC_eq : 7 + abC X = ABr X := by simp only [abC, ABr]; omega

/-- **The coin machine** on the formula part's layout. -/
def cRS (tyL : LS (7 + abC X)) (fbRS apxG apxF : RS (7 + abC X)) : RS (ABr X) :=
  (cRS0 X hX tyL fbRS apxG apxF).rename (Fin.cast (abC_eq X))

end Machine

/-! ### The branches -/

section Branches

variable {X : ℕ} (hX : 2 ≤ X)

/-- The test's cost of an `ite` on a variable. -/
theorem cTest_le {a : ℕ} (k b : ℕ) (i : Fin a) (σ : Fin a → ℕ) :
    condC k b (.var i) σ + 2 * opc k (bitsE b (.var i) σ) ≤ 5 * opc k (max b (max 1 (msz σ))) := by
  have hmb : (RM.LE.var i : RM.LE a).mb σ ≤ msz σ := by
    simp only [RM.LE.mb]; exact Nat.zero_le _
  have hb : bitsE b (.var i) σ ≤ max b (max 1 (msz σ)) := by
    unfold bitsE; omega
  have := opc_mono' (k := k) hb
  unfold condC
  simp only [RM.LE.steps]
  omega

/-- **The generic branch**: the machine coin with an approximation program. -/
theorem gen_impl (apx : RS (7 + abC X)) (σ : Fin (abC X) → ℕ) (x : ℝ) (c k b : ℕ) (Ka : ℝ≥0∞) {e : ℕ}
    (he : 53 ≤ e) (hc : 1 ≤ c) (h : ApxFor apx σ x c k b Ka e) :
    Impl ((apxCoinRS apx).den k b (Fin.append (cr 0 0 0 0 0 0 0) σ)) (realCoin x c) (apOut σ)
      (KAp Ka k b (msz σ) * (8 * (TE e : ℝ≥0∞) + 1)) e := by
  obtain ⟨A, hA, hsz, hapx⟩ := h
  refine (apxCoinRS_realCoin k b apx σ x A c hc Ka he hA hsz hapx).mono ?_
  gcongr
  exact tsum_le_TE e

/-- The data index of a `z` register. -/
def zD {X : ℕ} (i : Fin (2 + X)) : Fin (abC X) := Fin.natAdd 64 i

theorem zR_eq {X : ℕ} (i : Fin (2 + X)) : zR X i = Fin.natAdd 7 (zD i) := rfl

theorem clrS_run {X : ℕ} (hX : 2 ≤ X) (σ : Fin (abC X) → ℕ) (h0 : σ (zD (cSR X hX)) = 0) (t : ℕ) {W : ℕ}
    (hW : msz (Fin.append (cr 0 0 0 0 0 0 0) (Function.update σ (zD (cSR X hX)) t)) ≤ W) :
    LS.Run (clrS X hX) (Fin.append (cr 0 0 0 0 0 0 0) (Function.update σ (zD (cSR X hX)) t))
      (Fin.append (cr 0 0 0 0 0 0 0) σ) 3 W := by
  refine (LS.Run.assign _ _ hW).congr_out ?_
  simp only [clrS, zR_eq, RM.LE.eval, update_append_natAdd, Function.update_idem]
  rw [Function.update_eq_self_iff.2 h0.symm]

/-- **The FB-fallback branch.** -/
theorem fb_impl {X : ℕ} (hX : 2 ≤ X) (fbRS apx : RS (7 + abC X)) {β : Type} (q : Rand (Option β))
    (σ : Fin (abC X) → ℕ) (h0 : σ (zD (cSR X hX)) = 0) (x : ℝ) (c k b : ℕ) (KF Ka : ℝ≥0∞) {e : ℕ} (he : 53 ≤ e)
    (hc : 1 ≤ c) (M : ℕ) (hM : ∀ t ≤ 1, msz (Fin.append (cr 0 0 0 0 0 0 0) (Function.update σ (zD (cSR X hX)) t)) ≤ M)
    (hfb : Impl (fbRS.den k b (Fin.append (cr 0 0 0 0 0 0 0) σ)) q
      (fun o => Fin.append (cr 0 0 0 0 0 0 0) (Function.update σ (zD (cSR X hX)) o.isSome.toNat)) KF e)
    (hapx : (∃ o, q.dist o ≠ 0 ∧ o.isSome = true) → ApxFor apx σ x c k b Ka e) :
    Impl ((fbBr X hX fbRS apx).den k b (Fin.append (cr 0 0 0 0 0 0 0) σ))
      (q.bind fun o => if o.isSome then realCoin x c else Rand.pure false) (apOut σ)
      (KF + ((KAp Ka k b (msz σ) * (8 * (TE e : ℝ≥0∞) + 1) +
        (detK k b 3 M (clrS X hX).mc (clrS X hX).nnm : ℝ≥0∞)) + (5 * opc k (max b (max 1 M)) : ℕ))) e := by
  refine Impl.bind hfb fun o hq => ?_
  show Impl ((RS.ite (.var (zR X (cSR X hX))) (.seq (.det (clrS X hX)) (apxCoinRS apx)) (.det (clrS X hX))).den k b
    (Fin.append (cr 0 0 0 0 0 0 0) (Function.update σ (zD (cSR X hX)) o.isSome.toNat)))
    (if o.isSome then realCoin x c else Rand.pure false) (apOut σ) _ e
  have hT := cTest_le k b (zR X (cSR X hX))
    (Fin.append (cr 0 0 0 0 0 0 0) (Function.update σ (zD (cSR X hX)) o.isSome.toNat))
  have hT' : condC k b (.var (zR X (cSR X hX)))
      (Fin.append (cr 0 0 0 0 0 0 0) (Function.update σ (zD (cSR X hX)) o.isSome.toNat)) +
      2 * opc k (bitsE b (.var (zR X (cSR X hX)))
        (Fin.append (cr 0 0 0 0 0 0 0) (Function.update σ (zD (cSR X hX)) o.isSome.toNat))) ≤
      5 * opc k (max b (max 1 M)) :=
    hT.trans (Nat.mul_le_mul_left _ (opc_mono' (by
      have := hM o.isSome.toNat (by cases o.isSome <;> simp); omega)))
  have hrun := clrS_run hX σ h0 o.isSome.toNat (hM _ (by cases o.isSome <;> simp))
  cases ho : o.isSome
  · -- failure: clear the flag, result `false`
    rw [ho] at hrun hT'
    have hev : (RM.LE.var (zR X (cSR X hX)) : RM.LE (7 + abC X)).eval
        (Fin.append (cr 0 0 0 0 0 0 0) (Function.update σ (zD (cSR X hX)) (false.toNat))) = 0 := by
      simp [RM.LE.eval, zR_eq]
    simp only [Bool.false_eq_true, if_false]
    have hd := Impl.det_run (e := e) hrun (clrS X hX).mc le_rfl (hM 0 (by omega)) k b (x := false) (F := apOut σ)
      (by simp [apOut])
    refine (Impl.ite_neg hev hd (le_refl _)).mono ?_
    have h1 : ((condC k b (.var (zR X (cSR X hX)))
        (Fin.append (cr 0 0 0 0 0 0 0) (Function.update σ (zD (cSR X hX)) (false.toNat))) +
        2 * opc k (bitsE b (.var (zR X (cSR X hX)))
          (Fin.append (cr 0 0 0 0 0 0 0) (Function.update σ (zD (cSR X hX)) (false.toNat)))) : ℕ) : ℝ≥0∞) ≤
        ((5 * opc k (max b (max 1 M)) : ℕ) : ℝ≥0∞) := by exact_mod_cast hT'
    calc _ ≤ (detK k b 3 M (clrS X hX).mc (clrS X hX).nnm : ℝ≥0∞) + ((5 * opc k (max b (max 1 M)) : ℕ) : ℝ≥0∞) :=
          add_le_add le_rfl h1
      _ ≤ _ := by
          gcongr
          exact le_add_self
  · -- success: clear the flag, then the machine coin
    rw [ho] at hrun hT'
    have hev : (RM.LE.var (zR X (cSR X hX)) : RM.LE (7 + abC X)).eval
        (Fin.append (cr 0 0 0 0 0 0 0) (Function.update σ (zD (cSR X hX)) (true.toNat))) ≠ 0 := by
      simp [RM.LE.eval, zR_eq]
    simp only [if_true]
    have hg := gen_impl apx σ x c k b Ka he hc (hapx ⟨o, hq, ho⟩)
    have hseq := Impl.pt_bind (RS.det_point k b (clrS X hX) _) (RS.cost_det_run hrun (clrS X hX).mc le_rfl
      (hM 1 le_rfl) k b) (by rw [hrun.exec]; exact hg)
    refine (Impl.ite_pos (p := .seq (.det (clrS X hX)) (apxCoinRS apx)) (q := .det (clrS X hX)) hev hseq
      (le_refl _)).mono ?_
    have h1 : ((condC k b (.var (zR X (cSR X hX)))
        (Fin.append (cr 0 0 0 0 0 0 0) (Function.update σ (zD (cSR X hX)) (true.toNat))) +
        2 * opc k (bitsE b (.var (zR X (cSR X hX)))
          (Fin.append (cr 0 0 0 0 0 0 0) (Function.update σ (zD (cSR X hX)) (true.toNat)))) : ℕ) : ℝ≥0∞) ≤
        ((5 * opc k (max b (max 1 M)) : ℕ) : ℝ≥0∞) := by exact_mod_cast hT'
    exact add_le_add le_rfl h1

/-- The constant of the coin machine before renaming. -/
def cK0 {X : ℕ} (KF Ka : ℝ≥0∞) (k b e M Sty : ℕ) (tyL cl ou : LS (7 + abC X)) : ℝ≥0∞ :=
  KF + ((KAp Ka k b M * (8 * (TE e : ℝ≥0∞) + 1) + (detK k b 3 M cl.mc cl.nnm : ℝ≥0∞)) +
    ((5 * opc k (max b (max 1 M)) : ℕ) : ℝ≥0∞)) + ((5 * opc k (max b (max 1 M)) : ℕ) : ℝ≥0∞) +
    (detK k b 9 M ou.mc ou.nnm : ℝ≥0∞) + (detK k b Sty M tyL.mc tyL.nnm : ℝ≥0∞)

theorem cst_eq (X n d E A u S : ℕ) (z : Fin (2 + X) → ℕ) :
    cst X n d E A u S z = Fin.append (cr 0 0 0 0 0 0 0) (cdat X n d E A u S z) := rfl

theorem cdat_upd (X n d E A u S : ℕ) (z : Fin (2 + X) → ℕ) (i : Fin (2 + X)) (t : ℕ) :
    cdat X n d E A u S (Function.update z i t) = Function.update (cdat X n d E A u S z) (zD i) t := by
  unfold cdat zD; rw [update_append_natAdd]

theorem cTR_ne_cSR {X : ℕ} (hX : 2 ≤ X) : cTR X hX ≠ cSR X hX := by
  simp [cTR, cSR, zS]

theorem oZ_ne_zS {X : ℕ} (x : Fin X) : oZ X ≠ zS X x := by
  simp [oZ, zS, Fin.ext_iff]; omega

/-- The output block's run. -/
theorem cOutL_run {X : ℕ} (hX : 2 ≤ X) (n d E A u S : ℕ) (z : Fin (2 + X) → ℕ) (hz : ZOk X z) (t : ℕ) (B : ℕ)
    {W : ℕ} (hW : msz (Fin.append (cr 0 0 0 B 0 0 0) (cdat X n d E A u S (Function.update z (cTR X hX) t))) ≤ W) :
    LS.Run (cOutL X hX) (Fin.append (cr 0 0 0 B 0 0 0) (cdat X n d E A u S (Function.update z (cTR X hX) t)))
      (cst X n d E A u S (Function.update z (oZ X) B)) 9 W := by
  obtain ⟨hz0, hzs, -⟩ := hz
  have r1 := LS.Run.assign (zR X (oZ X)) (.var (Fin.castAdd (abC X) 3)) hW
  have hB : Nat.size B ≤ W := by
    have := size_le_msz (Fin.append (cr 0 0 0 B 0 0 0) (cdat X n d E A u S (Function.update z (cTR X hX) t)))
      (Fin.castAdd (abC X) 3)
    simp only [Fin.append_left, cr_3] at this
    exact this.trans hW
  have hW1 := (RM.msz_update_le _ (zR X (oZ X)) _).trans (max_le hW (by simpa [RM.LE.eval] using hB))
  have r2 := LS.Run.assign (Fin.castAdd (abC X) 3) (.const 0) hW1
  have hW2 := (RM.msz_update_le _ (Fin.castAdd (abC X) 3) 0).trans (max_le hW1 (by simp))
  have r3 := LS.Run.assign (zR X (cTR X hX)) (.const 0) hW2
  refine ((r1.seq (r2.seq r3)).mono (by simp [RM.LE.steps]) le_rfl).congr_out ?_
  have hcT : z (cTR X hX) = 0 := hzs _
  simp only [RM.LE.eval, Fin.append_left, cr_3, zR_eq, update_append_castAdd, update_append_natAdd, cr_u3, cst_eq]
  congr 1
  rw [cdat_upd, cdat_upd]
  funext j
  simp only [Function.update_apply]
  have hne : zD (oZ X) ≠ zD (cTR X hX) := by
    intro h; have := congrArg Fin.val h; simp [zD, oZ, cTR, zS] at this
  have hcd : cdat X n d E A u S z (zD (cTR X hX)) = 0 := by
    unfold cdat zD; simp only [Fin.append_right]; exact hcT
  by_cases h1 : j = zD (cTR X hX)
  · subst h1
    rw [if_pos rfl, if_neg hne.symm, hcd]
  · rw [if_neg h1]
    by_cases h2 : j = zD (oZ X)
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2, if_neg h1]

theorem msz_right_le {a b : ℕ} (r : Fin a → ℕ) (σ : Fin b → ℕ) : msz σ ≤ msz (Fin.append r σ) :=
  RM.msz_le_of _ _ fun i => by simpa using size_le_msz (Fin.append r σ) (Fin.natAdd a i)

/-- The bias of the generic coin. -/
noncomputable def xG (Θ : FullParams) {n : ℕ} (d : ℕ) (v : RegNode n) (h : v.residual.Nonempty)
    (S : Finset (Fin n)) : ℝ :=
  Θ.Ureal d (cChild Θ d v h S) /
    (qp d v (RegNode.exposed (Θ.rule d) v h) S * Θ.Ureal d v * Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h))

/-- The bias of the FB-fallback coin. -/
noncomputable def xF (Θ : FullParams) {n : ℕ} (d : ℕ) (v : RegNode n) (h : v.residual.Nonempty)
    (S : Finset (Fin n)) : ℝ :=
  1 / ((resDS d (cChild Θ d v h S)).cFB * qp d v (RegNode.exposed (Θ.rule d) v h) S * Θ.Ureal d v *
    Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h))

theorem coinFor_eq (Θ : FullParams) {n : ℕ} (d : ℕ) (v : RegNode n) (h : v.residual.Nonempty)
    (S : Finset (Fin n)) :
    Θ.coinFor d v (RegNode.exposed (Θ.rule d) v h) S =
      if Θ.nodeType d (cChild Θ d v h S) = .fbFallback then
        (resDS d (cChild Θ d v h S)).fbGraph.bind fun o =>
          if o.isSome then realCoin (xF Θ d v h S) (formulaWork v) else Rand.pure false
      else realCoin (xG Θ d v h S) (Θ.coinSize d (cChild Θ d v h S)) := rfl

theorem eval_flag {X : ℕ} (i : Fin (2 + X)) (n d E A u S : ℕ) (z : Fin (2 + X) → ℕ) (t : ℕ) :
    (RM.LE.var (zR X i) : RM.LE (7 + abC X)).eval (cst X n d E A u S (Function.update z i t)) = t := by
  simp [RM.LE.eval, zR_eq, cst_eq, cdat, zD]

/-- **The coin machine on its layout.** -/
theorem cRS0_impl (Θ : FullParams) {X : ℕ} (hX : 2 ≤ X) (tyL : LS (7 + abC X)) (fbRS apxG apxF : RS (7 + abC X))
    {n d : ℕ} (v : RegNode n) (h : v.residual.Nonempty) (S : Finset (Fin n)) (z : Fin (2 + X) → ℕ) (hz : ZOk X z)
    (k b : ℕ) {e : ℕ} (he : 53 ≤ e) (M Sty : ℕ) (KF Ka : ℝ≥0∞)
    (hM : ∀ (r : Fin 7 → ℕ) (z' : Fin (2 + X) → ℕ), (∀ i, r i ≤ 1) → (∀ i, z' i ≤ 1) →
      msz (Fin.append r (cdat X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S) z')) ≤ M)
    (hty : LS.Run tyL (cst X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S) z)
      (cst X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S)
        (Function.update z (cTR X hX) (if Θ.nodeType d (cChild Θ d v h S) = .fbFallback then 1 else 0))) Sty M)
    (hfb : Θ.nodeType d (cChild Θ d v h S) = .fbFallback →
      Impl (fbRS.den k b (cst X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S)
          (Function.update z (cTR X hX) 1)))
        (resDS d (cChild Θ d v h S)).fbGraph
        (fun o => cst X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S)
          (Function.update (Function.update z (cTR X hX) 1) (cSR X hX) o.isSome.toNat)) KF e)
    (hG : Θ.nodeType d (cChild Θ d v h S) ≠ .fbFallback →
      ApxFor apxG (cdat X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S)
        (Function.update z (cTR X hX) 0)) (xG Θ d v h S) (Θ.coinSize d (cChild Θ d v h S)) k b Ka e)
    (hF : Θ.nodeType d (cChild Θ d v h S) = .fbFallback → (resDS d (cChild Θ d v h S)).graphs.Nonempty →
      ApxFor apxF (cdat X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S)
        (Function.update (Function.update z (cTR X hX) 1) (cSR X hX) 0)) (xF Θ d v h S) (formulaWork v) k b Ka e)
    (hcG : 1 ≤ Θ.coinSize d (cChild Θ d v h S)) :
    Impl ((cRS0 X hX tyL fbRS apxG apxF).den k b
        (cst X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S) z))
      (Θ.coinFor d v (RegNode.exposed (Θ.rule d) v h) S)
      (fun B => cst X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S)
        (Function.update z (oZ X) B.toNat))
      (cK0 KF Ka k b e M Sty tyL (clrS X hX) (cOutL X hX)) e := by
  obtain ⟨hz0, hzs, hz1⟩ := hz
  set E := encE v.E
  set A := encA v.A
  set u := ((RegNode.exposed (Θ.rule d) v h : Fin n) : ℕ)
  set S' := encE S
  have hcr0 : ∀ i, cr 0 0 0 0 0 0 0 i ≤ 1 := fun i => by fin_cases i <;> simp
  have hcrB : ∀ (B : Bool) i, cr 0 0 0 B.toNat 0 0 0 i ≤ 1 := fun B i => by
    fin_cases i <;> simp [Bool.toNat_le]
  have hupd : ∀ (z' : Fin (2 + X) → ℕ) (i : Fin (2 + X)) (t : ℕ), (∀ j, z' j ≤ 1) → t ≤ 1 →
      ∀ j, Function.update z' i t j ≤ 1 := fun z' i t h1 ht j => by
    rw [Function.update_apply]; split_ifs
    · exact ht
    · exact h1 j
  have hσ0 : msz (cst X n d E A u S' z) ≤ M := hM _ _ hcr0 hz1
  have hcT : z (cTR X hX) = 0 := hzs _
  have hcS : z (cSR X hX) = 0 := hzs _
  set fl := if Θ.nodeType d (cChild Θ d v h S) = .fbFallback then 1 else 0 with hfl
  have hfl1 : fl ≤ 1 := by rw [hfl]; split_ifs <;> omega
  have hσ1 : msz (cst X n d E A u S' (Function.update z (cTR X hX) fl)) ≤ M :=
    hM _ _ hcr0 (hupd z (cTR X hX) fl hz1 hfl1)
  have h5 : ∀ t ≤ 1, ((condC k b (.var (zR X (cTR X hX))) (cst X n d E A u S' (Function.update z (cTR X hX) t)) +
      2 * opc k (bitsE b (.var (zR X (cTR X hX))) (cst X n d E A u S' (Function.update z (cTR X hX) t))) : ℕ) :
        ℝ≥0∞) ≤ ((5 * opc k (max b (max 1 M)) : ℕ) : ℝ≥0∞) := fun t ht => by
    have := cTest_le k b (zR X (cTR X hX)) (cst X n d E A u S' (Function.update z (cTR X hX) t))
    have h2 := hM _ _ hcr0 (hupd z (cTR X hX) t hz1 ht)
    exact_mod_cast this.trans (Nat.mul_le_mul_left _ (opc_mono' (by rw [cst_eq]; omega)))
  -- the type flag
  refine (Impl.pt_bind (RS.det_point k b tyL _) (RS.cost_det_run hty tyL.mc le_rfl hσ0 k b) ?_).mono le_rfl
  rw [hty.exec]
  show Impl (Rand.bind ((RS.ite (.var (zR X (cTR X hX))) (fbBr X hX fbRS apxF) (apxCoinRS apxG)).den k b
      (cst X n d E A u S' (Function.update z (cTR X hX) fl))) fun σ => (RS.det (cOutL X hX)).den k b σ) _ _ _ e
  rw [coinFor_eq]
  by_cases hfc : Θ.nodeType d (cChild Θ d v h S) = .fbFallback
  · -- FB-fallback child
    have hfl' : fl = 1 := by rw [hfl, if_pos hfc]
    rw [if_pos hfc]
    rw [hfl']
    set σF := cdat X n d E A u S' (Function.update (Function.update z (cTR X hX) 1) (cSR X hX) 0) with hσF
    have e1 : Function.update (Function.update z (cTR X hX) 1) (cSR X hX) 0 = Function.update z (cTR X hX) 1 := by
      rw [Function.update_eq_self_iff.2 (by rw [Function.update_of_ne (cTR_ne_cSR hX).symm]; exact hcS.symm)]
    have hst : cst X n d E A u S' (Function.update z (cTR X hX) 1) = Fin.append (cr 0 0 0 0 0 0 0) σF := by
      rw [hσF, e1, cst_eq]
    have hst' : ∀ t, cst X n d E A u S' (Function.update (Function.update z (cTR X hX) 1) (cSR X hX) t) =
        Fin.append (cr 0 0 0 0 0 0 0) (Function.update σF (zD (cSR X hX)) t) := fun t => by
      rw [hσF, cst_eq, ← cdat_upd, Function.update_idem]
    have hF0 : σF (zD (cSR X hX)) = 0 := by
      rw [hσF, cdat_upd, Function.update_self]
    have hMF : ∀ t ≤ 1, msz (Fin.append (cr 0 0 0 0 0 0 0) (Function.update σF (zD (cSR X hX)) t)) ≤ M :=
      fun t ht => by
        rw [hσF, ← cdat_upd, Function.update_idem]
        exact hM _ _ hcr0 (hupd _ _ t (hupd z (cTR X hX) 1 hz1 le_rfl) ht)
    have hfb' := hfb hfc
    rw [hst] at hfb'
    simp only [hst'] at hfb'
    have hbr := fb_impl hX fbRS apxF _ σF hF0 (xF Θ d v h S) (formulaWork v) k b KF Ka he
      (Nat.one_le_pow _ _ (by omega)) M hMF hfb' (fun ⟨o, hq, hs⟩ => hF hfc (by
        obtain ⟨H, rfl⟩ := Option.isSome_iff_exists.1 hs
        rw [DegSeq.fbGraph_dist] at hq
        split_ifs at hq with hH
        · exact ⟨H, hH⟩
        · exact absurd rfl hq))
    have hev : (RM.LE.var (zR X (cTR X hX)) : RM.LE (7 + abC X)).eval
        (cst X n d E A u S' (Function.update z (cTR X hX) 1)) ≠ 0 := by rw [eval_flag]; omega
    rw [← hst] at hbr
    have hite := Impl.ite_pos (p := fbBr X hX fbRS apxF) (q := apxCoinRS apxG) hev hbr (h5 1 le_rfl)
    have hrun : ∀ B : Bool, LS.Run (cOutL X hX) (apOut σF B)
        (cst X n d E A u S' (Function.update z (oZ X) B.toNat)) 9 M := fun B => by
      have := cOutL_run hX n d E A u S' z ⟨hz0, hzs, hz1⟩ 1 B.toNat (W := M) (by
        rw [← e1, ← hσF]; exact hM _ _ (hcrB B) (hupd _ (cSR X hX) 0 (hupd z (cTR X hX) 1 hz1 le_rfl) (by omega)))
      rw [← e1] at this
      exact this
    have hfin := Impl.then_det hite (cOutL X hX) (fun B _ => hrun B)
      (fun B _ => hM _ _ (hcrB B) (hupd _ (cSR X hX) 0 (hupd z (cTR X hX) 1 hz1 le_rfl) (by omega))) le_rfl k b
    refine hfin.mono ?_
    have hK := KAp_mono Ka k b ((msz_right_le (cr 0 0 0 0 0 0 0) σF).trans
      (hM _ _ hcr0 (hupd _ (cSR X hX) 0 (hupd z (cTR X hX) 1 hz1 le_rfl) (by omega))))
    gcongr
  · -- other children
    have hfl' : fl = 0 := by rw [hfl, if_neg hfc]
    rw [if_neg hfc, hfl']
    set σG := cdat X n d E A u S' (Function.update z (cTR X hX) 0) with hσG
    have hev : (RM.LE.var (zR X (cTR X hX)) : RM.LE (7 + abC X)).eval
        (cst X n d E A u S' (Function.update z (cTR X hX) 0)) = 0 := eval_flag _ _ _ _ _ _ _ _ _
    have hg := gen_impl apxG σG (xG Θ d v h S) (Θ.coinSize d (cChild Θ d v h S)) k b Ka he hcG (hG hfc)
    have hite := Impl.ite_neg (p := fbBr X hX fbRS apxF) (q := apxCoinRS apxG) hev hg (h5 0 (by omega))
    have hrun : ∀ B : Bool, LS.Run (cOutL X hX) (apOut σG B)
        (cst X n d E A u S' (Function.update z (oZ X) B.toNat)) 9 M := fun B =>
      cOutL_run hX n d E A u S' z ⟨hz0, hzs, hz1⟩ 0 B.toNat (hM _ _ (hcrB B) (hupd z (cTR X hX) 0 hz1 (by omega)))
    have hfin := Impl.then_det hite (cOutL X hX) (fun B _ => hrun B)
      (fun B _ => hM _ _ (hcrB B) (hupd z (cTR X hX) 0 hz1 (by omega))) le_rfl k b
    refine hfin.mono ?_
    have h2 : msz σG ≤ M := (msz_right_le (cr 0 0 0 0 0 0 0) σG).trans
      (hM _ _ hcr0 (hupd z (cTR X hX) 0 hz1 (by omega)))
    have hK := KAp_mono Ka k b h2
    calc _ ≤ KAp Ka k b M * (8 * (TE e : ℝ≥0∞) + 1) + ((5 * opc k (max b (max 1 M)) : ℕ) : ℝ≥0∞) +
          (detK k b 9 M (cOutL X hX).mc (cOutL X hX).nnm : ℝ≥0∞) := by gcongr
      _ ≤ _ := by
          gcongr
          calc KAp Ka k b M * (8 * (TE e : ℝ≥0∞) + 1)
              ≤ KAp Ka k b M * (8 * (TE e : ℝ≥0∞) + 1) + (detK k b 3 M (clrS X hX).mc (clrS X hX).nnm : ℝ≥0∞) :=
                le_self_add
            _ ≤ _ := le_self_add
            _ ≤ _ := le_add_self

end Branches

/-! ### Renaming onto the formula part's layout -/

section Cast

variable (X : ℕ)

theorem cast_inj : Function.Injective (Fin.cast (abC_eq X)) := Fin.cast_injective _

theorem mszOut_cast (τ : Fin (ABr X) → ℕ) : mszOut (Fin.cast (abC_eq X)) τ = 0 := by
  unfold mszOut
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ => ?_)
  rw [if_pos ⟨Fin.cast (abC_eq X).symm j, by ext; simp⟩]

theorem merge_cast (τ : Fin (ABr X) → ℕ) (σ : Fin (7 + abC X) → ℕ) :
    merge (Fin.cast (abC_eq X)) τ σ = σ ∘ Fin.cast (abC_eq X).symm := by
  funext j
  have hj : ∃ i, Fin.cast (abC_eq X) i = j := ⟨Fin.cast (abC_eq X).symm j, by ext; simp⟩
  simp only [merge, dif_pos hj, Function.comp_apply]
  congr 1
  apply cast_inj X
  rw [hj.choose_spec]; ext; simp

theorem pout_cast (n d E A u : ℕ) (S : Finset (Fin n)) (z : Fin (2 + X) → ℕ) :
    Fin.append (Pout n d E A u S) z ∘ Fin.cast (abC_eq X) = cst X n d E A u (encE S) z := by
  funext i
  simp only [Function.comp_apply, cst, Pout]
  rcases i with ⟨i, hi⟩
  by_cases h1 : i < 7
  · have e1 : (Fin.cast (abC_eq X) ⟨i, hi⟩ : Fin (ABr X)) = Fin.castAdd (2 + X) (Fin.castAdd 64 ⟨i, h1⟩) := by
      ext; simp
    have e2 : (⟨i, hi⟩ : Fin (7 + abC X)) = Fin.castAdd (abC X) ⟨i, h1⟩ := by ext; simp
    rw [e1, e2, Fin.append_left, Fin.append_left, Fin.append_left]
  · by_cases h2 : i < 71
    · have e1 : (Fin.cast (abC_eq X) ⟨i, hi⟩ : Fin (ABr X)) =
          Fin.castAdd (2 + X) (Fin.natAdd 7 (⟨i - 7, by omega⟩ : Fin 64)) := by ext; simp; omega
      have e2 : (⟨i, hi⟩ : Fin (7 + abC X)) = Fin.natAdd 7 (Fin.castAdd (2 + X) (⟨i - 7, by omega⟩ : Fin 64)) := by
        ext; simp; omega
      rw [e1, e2, Fin.append_left, Fin.append_right, Fin.append_right, Fin.append_left]
    · have e1 : (Fin.cast (abC_eq X) ⟨i, hi⟩ : Fin (ABr X)) = Fin.natAdd 71 ⟨i - 71, by simp [abC] at hi; omega⟩ := by
        ext; simp; omega
      have e2 : (⟨i, hi⟩ : Fin (7 + abC X)) = Fin.natAdd 7 (Fin.natAdd 64 ⟨i - 71, by simp [abC] at hi; omega⟩) := by
        ext; simp; omega
      rw [e1, e2, Fin.append_right, Fin.append_right, Fin.append_right]

theorem cst_cast (n d E A u : ℕ) (S : Finset (Fin n)) (z : Fin (2 + X) → ℕ) :
    cst X n d E A u (encE S) z ∘ Fin.cast (abC_eq X).symm = Fin.append (Pout n d E A u S) z := by
  rw [← pout_cast]
  funext j; simp

/-- **The coin machine on the formula part's layout.** -/
theorem cRS_impl (Θ : FullParams) {X : ℕ} (hX : 2 ≤ X) (tyL : LS (7 + abC X)) (fbRS apxG apxF : RS (7 + abC X))
    {n d : ℕ} (v : RegNode n) (h : v.residual.Nonempty) (S : Finset (Fin n)) (z : Fin (2 + X) → ℕ) (hz : ZOk X z)
    (k b : ℕ) {e : ℕ} (he : 53 ≤ e) (M Sty : ℕ) (KF Ka : ℝ≥0∞)
    (hM : ∀ (r : Fin 7 → ℕ) (z' : Fin (2 + X) → ℕ), (∀ i, r i ≤ 1) → (∀ i, z' i ≤ 1) →
      msz (Fin.append r (cdat X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S) z')) ≤ M)
    (hty : LS.Run tyL (cst X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S) z)
      (cst X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S)
        (Function.update z (cTR X hX) (if Θ.nodeType d (cChild Θ d v h S) = .fbFallback then 1 else 0))) Sty M)
    (hfb : Θ.nodeType d (cChild Θ d v h S) = .fbFallback →
      Impl (fbRS.den k b (cst X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S)
          (Function.update z (cTR X hX) 1)))
        (resDS d (cChild Θ d v h S)).fbGraph
        (fun o => cst X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S)
          (Function.update (Function.update z (cTR X hX) 1) (cSR X hX) o.isSome.toNat)) KF e)
    (hG : Θ.nodeType d (cChild Θ d v h S) ≠ .fbFallback →
      ApxFor apxG (cdat X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S)
        (Function.update z (cTR X hX) 0)) (xG Θ d v h S) (Θ.coinSize d (cChild Θ d v h S)) k b Ka e)
    (hF : Θ.nodeType d (cChild Θ d v h S) = .fbFallback → (resDS d (cChild Θ d v h S)).graphs.Nonempty →
      ApxFor apxF (cdat X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S)
        (Function.update (Function.update z (cTR X hX) 1) (cSR X hX) 0)) (xF Θ d v h S) (formulaWork v) k b Ka e)
    (hcG : 1 ≤ Θ.coinSize d (cChild Θ d v h S)) :
    Impl ((cRS X hX tyL fbRS apxG apxF).den k b
        (Fin.append (Pout n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) S) z))
      (Θ.coinFor d v (RegNode.exposed (Θ.rule d) v h) S)
      (fun B => Fin.append (Pout n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) S)
        (Function.update z (oZ X) B.toNat))
      (cK0 KF Ka k b e M Sty tyL (clrS X hX) (cOutL X hX)) e := by
  have h0 := cRS0_impl Θ hX tyL fbRS apxG apxF v h S z hz k b he M Sty KF Ka hM hty hfb hG hF hcG
  have hτ := pout_cast X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) S z
  have hb : max b (mszOut (Fin.cast (abC_eq X))
      (Fin.append (Pout n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) S) z)) = b := by
    rw [mszOut_cast]; simp
  have h1 := Impl.rename (cast_inj X) k b (cRS0 X hX tyL fbRS apxG apxF)
    (Fin.append (Pout n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) S) z)
    (q := Θ.coinFor d v (RegNode.exposed (Θ.rule d) v h) S)
    (F := fun B => cst X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S)
      (Function.update z (oZ X) B.toNat)) (by rw [hb, hτ]; exact h0)
  refine Impl.congr_F h1 fun B => ?_
  show merge _ _ _ = _
  rw [merge_cast, cst_cast]

end Cast

/-! ### Constants -/

section Const

variable {X : ℕ}

/-- The coin machine's constant in natural numbers. -/
def cK0N (KF Ka k b e M Sty : ℕ) (tyL cl ou : LS (7 + abC X)) : ℕ :=
  KF + ((2 * (Ka + 2 * KO k b M + 2 * opc k (max (max b M) 2)) + 40 * opc k (max (max b M) 12)) * (8 * TE e + 1) +
    detK k b 3 M cl.mc cl.nnm + 5 * opc k (max b (max 1 M))) + 5 * opc k (max b (max 1 M)) +
    detK k b 9 M ou.mc ou.nnm + detK k b Sty M tyL.mc tyL.nnm

theorem cK0_eq (KF Ka k b e M Sty : ℕ) (tyL cl ou : LS (7 + abC X)) :
    cK0 (KF : ℝ≥0∞) (Ka : ℝ≥0∞) k b e M Sty tyL cl ou = (cK0N KF Ka k b e M Sty tyL cl ou : ℝ≥0∞) := by
  unfold cK0 cK0N KAp
  push_cast
  ring

/-- A common bound of the blocks' bit widths. -/
def cMb (M : ℕ) (tyL cl ou : LS (7 + abC X)) : ℕ :=
  M + 13 + (tyL.nnm + cl.nnm + ou.nnm + 1) * (M + tyL.mc + cl.mc + ou.mc + 1)

/-- The `b`-free factor of the coin machine's constant. -/
def coinKN (KF Ka k e M Sty : ℕ) (tyL cl ou : LS (7 + abC X)) : ℕ :=
  KF + (2 * (Ka + 2 * (210 * 17 ^ 53 * KR k 0) * (cMb M tyL cl ou + 1) ^ 53 +
    2 * (opc k 0 * (cMb M tyL cl ou + 1) ^ 53)) + 40 * (opc k 0 * (cMb M tyL cl ou + 1) ^ 53)) * (8 * TE e + 1) +
    (22 + Sty) * (opc k 0 * (cMb M tyL cl ou + 1) ^ 53)

theorem cK0N_le (KF Ka k b e M Sty cF ca cc : ℕ) (tyL cl ou : LS (7 + abC X)) (hcF : cF ≤ cc) (hca : ca ≤ cc)
    (h53 : 53 ≤ cc) :
    cK0N (KF * (b + 1) ^ cF) (Ka * (b + 1) ^ ca) k b e M Sty tyL cl ou ≤
      coinKN KF Ka k e M Sty tyL cl ou * (b + 1) ^ cc := by
  set Q := (cMb M tyL cl ou + 1) ^ 53 with hQ
  set B := (b + 1) ^ cc with hB
  have hb1 : 1 ≤ b + 1 := by omega
  have bB : ∀ x ≤ cc, (b + 1) ^ x ≤ B := fun x hx => Nat.pow_le_pow_right hb1 hx
  have opcB : ∀ Y ≤ cMb M tyL cl ou, opc k (max b Y) ≤ opc k 0 * Q * B := fun Y hY => by
    have h1 := opc_maxb k b Y
    have h2 : (Y + 1) ^ 53 ≤ Q := Nat.pow_le_pow_left (by omega) _
    have h3 := bB 53 h53
    calc opc k (max b Y) ≤ opc k 0 * (Y + 1) ^ 53 * (b + 1) ^ 53 := h1
      _ ≤ opc k 0 * Q * B := by gcongr
  have hMc : M ≤ cMb M tyL cl ou := by unfold cMb; omega
  have hKO : KO k b M ≤ 210 * 17 ^ 53 * KR k 0 * Q * B := by
    have eKR : KR k (max b M) = KR k 0 * (max b M + 1) ^ 53 := by unfold KR; ring
    unfold KO
    rw [eKR]
    have h1 : (max b M + 1) ^ 53 ≤ Q * B := by
      have : max b M + 1 ≤ (cMb M tyL cl ou + 1) * (b + 1) := by
        rcases le_total b M with h | h
        · rw [max_eq_right h]; nlinarith [hMc]
        · rw [max_eq_left h]; nlinarith [hMc]
      calc (max b M + 1) ^ 53 ≤ ((cMb M tyL cl ou + 1) * (b + 1)) ^ 53 := Nat.pow_le_pow_left this _
        _ = Q * (b + 1) ^ 53 := by rw [mul_pow]
        _ ≤ Q * B := Nat.mul_le_mul_left _ (bB 53 h53)
    calc 210 * 17 ^ 53 * (KR k 0 * (max b M + 1) ^ 53) ≤ 210 * 17 ^ 53 * (KR k 0 * (Q * B)) := by gcongr
      _ = _ := by ring
  have o2 : opc k (max (max b M) 2) ≤ opc k 0 * Q * B := by
    rw [show max (max b M) 2 = max b (max M 2) by omega]; exact opcB _ (by unfold cMb; omega)
  have o12 : opc k (max (max b M) 12) ≤ opc k 0 * Q * B := by
    rw [show max (max b M) 12 = max b (max M 12) by omega]; exact opcB _ (by unfold cMb; omega)
  have o1 : opc k (max b (max 1 M)) ≤ opc k 0 * Q * B := opcB _ (by unfold cMb; omega)
  have d3 : detK k b 3 M cl.mc cl.nnm ≤ 3 * (opc k 0 * Q * B) := by
    unfold detK; exact Nat.mul_le_mul_left _ (opcB _ (by
      unfold cMb
      have : cl.nnm * (M + cl.mc + 1) ≤ (tyL.nnm + cl.nnm + ou.nnm + 1) * (M + tyL.mc + cl.mc + ou.mc + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega))
  have d9 : detK k b 9 M ou.mc ou.nnm ≤ 9 * (opc k 0 * Q * B) := by
    unfold detK; exact Nat.mul_le_mul_left _ (opcB _ (by
      unfold cMb
      have : ou.nnm * (M + ou.mc + 1) ≤ (tyL.nnm + cl.nnm + ou.nnm + 1) * (M + tyL.mc + cl.mc + ou.mc + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega))
  have dt : detK k b Sty M tyL.mc tyL.nnm ≤ Sty * (opc k 0 * Q * B) := by
    unfold detK; exact Nat.mul_le_mul_left _ (opcB _ (by
      unfold cMb
      have : tyL.nnm * (M + tyL.mc + 1) ≤ (tyL.nnm + cl.nnm + ou.nnm + 1) * (M + tyL.mc + cl.mc + ou.mc + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega))
  have kF : KF * (b + 1) ^ cF ≤ KF * B := Nat.mul_le_mul_left _ (bB cF hcF)
  have kA : Ka * (b + 1) ^ ca ≤ Ka * B := Nat.mul_le_mul_left _ (bB ca hca)
  unfold cK0N coinKN
  rw [← hQ]
  have inner : 2 * (Ka * (b + 1) ^ ca + 2 * KO k b M + 2 * opc k (max (max b M) 2)) +
      40 * opc k (max (max b M) 12) ≤
      (2 * (Ka + 2 * (210 * 17 ^ 53 * KR k 0) * Q + 2 * (opc k 0 * Q)) + 40 * (opc k 0 * Q)) * B := by
    have e : (2 * (Ka + 2 * (210 * 17 ^ 53 * KR k 0) * Q + 2 * (opc k 0 * Q)) + 40 * (opc k 0 * Q)) * B =
        2 * (Ka * B + 2 * (210 * 17 ^ 53 * KR k 0 * Q * B) + 2 * (opc k 0 * Q * B)) + 40 * (opc k 0 * Q * B) := by ring
    rw [e]; omega
  have inner' := Nat.mul_le_mul_right (8 * TE e + 1) inner
  calc _ ≤ KF * B + (2 * (Ka + 2 * (210 * 17 ^ 53 * KR k 0) * Q + 2 * (opc k 0 * Q)) + 40 * (opc k 0 * Q)) * B *
        (8 * TE e + 1) + 22 * (opc k 0 * Q * B) + Sty * (opc k 0 * Q * B) := by omega
    _ = _ := by ring

end Const

/-! ### The coin machine meets `CoinSpec` -/

theorem size_le_one {x : ℕ} (h : x ≤ 1) : Nat.size x ≤ 1 :=
  (Nat.size_le_size h).trans (by decide)

theorem msz_propB_le {n : ℕ} (d : ℕ) (E A : ℕ) (u : Fin n) (hd : d ≤ n) (hE : Nat.size E ≤ n * n + 1)
    (hA : Nat.size A ≤ n * n + 1) : msz (propB n d E A u 0) ≤ n * n + 3 := by
  have h := msz_PinF d E A u hd hE hA
  unfold Pin at h
  exact le_trans (by
    refine RM.msz_le_of _ _ fun i => ?_
    have := size_le_msz (Fin.append (cr 0 0 0 0 0 0 0) (propB n d E A u 0)) (Fin.natAdd 7 i)
    rwa [Fin.append_right] at this) h

theorem msz_cdat_le {X n : ℕ} (d : ℕ) (v : RegNode n) (u : Fin n) (S : Finset (Fin n)) (hd : d ≤ n)
    (r : Fin 7 → ℕ) (z' : Fin (2 + X) → ℕ) (hr : ∀ i, r i ≤ 1) (hz : ∀ i, z' i ≤ 1) :
    msz (Fin.append r (cdat X n d (encE v.E) (encA v.A) u (encE S) z')) ≤ n * n + 3 := by
  have hP := msz_propB_le d (encE v.E) (encA v.A) u hd (size_encE_le _) (size_encA_le _)
  have h1 : msz r ≤ n * n + 3 := RM.msz_le_of _ _ fun i => (size_le_one (hr i)).trans (by omega)
  have h2 : msz z' ≤ n * n + 3 := RM.msz_le_of _ _ fun i => (size_le_one (hz i)).trans (by omega)
  have h3 : msz (Function.update (propB n d (encE v.E) (encA v.A) u 0) 7 (encE S)) ≤ n * n + 3 :=
    (RM.msz_update_le _ _ _).trans (max_le hP (size_le_nn' (size_encE_le S)))
  exact (msz_append_le _ _).trans (max_le h1 ((msz_append_le _ _).trans (max_le h3 h2)))

theorem coinSize_pos (Θ : FullParams) {n : ℕ} (d : ℕ) (c : RegNode n) : 1 ≤ Θ.coinSize d c := by
  unfold coinSize baseWork formulaWork
  split
  all_goals exact Nat.one_le_iff_ne_zero.2 (by positivity)

theorem zOk_zero (X : ℕ) : ZOk X 0 := ⟨rfl, fun _ => rfl, fun _ => by simp⟩

theorem zOk_flag (X : ℕ) : ZOk X (Function.update 0 (Fin.castAdd X 1) 1) := by
  refine ⟨?_, fun x => ?_, fun i => ?_⟩
  · rw [Function.update_of_ne (by simp [oZ, Fin.ext_iff])]; rfl
  · rw [Function.update_of_ne (by simp [zS, Fin.ext_iff]; omega)]; rfl
  · rw [Function.update_apply]; split_ifs <;> simp

/-- **The coin machine from its three parts.** -/
theorem coin_part_of_specs (Θ : FullParams) {X : ℕ} (hX : 2 ≤ X) (tyL : LS (7 + abC X)) (P : Polynomial ℕ)
    (hty : TySpec Θ X hX tyL P) (fbRS : RS (7 + abC X)) (Ec Cc : ℕ) (hfb : FbSpec Θ X hX fbRS Ec Cc)
    (apxG apxF : RS (7 + abC X)) (hapx : ApxSpec Θ X hX apxG apxF Ec Cc) :
    CoinSpec Θ X (cRS X hX tyL fbRS apxG apxF) (max Ec 53) (max Cc 53) := by
  intro k e' he'
  obtain ⟨KF, cF, hcF, hF⟩ := hfb k e' (le_trans (le_max_left _ _) he')
  obtain ⟨KA, ca, hca, hA⟩ := hapx k e' (le_trans (le_max_left _ _) he')
  have he53 : 53 ≤ e' := le_trans (le_max_right _ _) he'
  have hpoly : PolyBdN (fun n => coinKN (KF.eval n) (KA.eval n) k e' (max (P.eval n) (n * n + 3)) (P.eval n) tyL
      (clrS X hX) (cOutL X hX)) := by
    have hk1 : PolyBdN (fun n => KF.eval n) := PolyBdN.poly KF PolyBdN.id
    have hk2 : PolyBdN (fun n => KA.eval n) := PolyBdN.poly KA PolyBdN.id
    have hps : PolyBdN (fun n => P.eval n) := PolyBdN.poly P PolyBdN.id
    unfold coinKN cMb
    repeat (first
      | with_reducible exact PolyBdN.const _
      | with_reducible exact hk1 | with_reducible exact hk2 | with_reducible exact hps
      | with_reducible exact PolyBdN.id
      | with_reducible apply PolyBdN.add
      | with_reducible apply PolyBdN.mul
      | with_reducible apply PolyBdN.pow
      | with_reducible apply PolyBdN.max)
  obtain ⟨C, p, hC⟩ := hpoly
  refine ⟨Polynomial.C C * (Polynomial.X + Polynomial.C 2) ^ p, max (max cF ca) 53, by omega, ?_⟩
  intro n d h2 hne v hvis hform hU h b S hS
  have hc : CoinAt Θ n d v h S := ⟨h2, hne, hvis, hform, hU, hS⟩
  have hd : d ≤ n := by omega
  have hev : (Polynomial.C C * (Polynomial.X + Polynomial.C 2) ^ p : Polynomial ℕ).eval n = C * (n + 2) ^ p := by
    simp
  have key : ∀ z, ZOk X z → Impl ((cRS X hX tyL fbRS apxG apxF).den k b
      (Fin.append (Pout n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) S) z))
      (Θ.coinFor d v (RegNode.exposed (Θ.rule d) v h) S)
      (fun B => Fin.append (Pout n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) S)
        (Function.update z (oZ X) B.toNat))
      ((((Polynomial.C C * (Polynomial.X + Polynomial.C 2) ^ p : Polynomial ℕ).eval n : ℕ) : ℝ≥0∞) *
        (((b + 1) ^ max (max cF ca) 53 : ℕ) : ℝ≥0∞)) e' := by
    intro z hz
    have hM : ∀ (r : Fin 7 → ℕ) (z' : Fin (2 + X) → ℕ), (∀ i, r i ≤ 1) → (∀ i, z' i ≤ 1) →
        msz (Fin.append r (cdat X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S) z')) ≤
          max (P.eval n) (n * n + 3) := fun r z' hr hz' =>
      (msz_cdat_le d v _ S hd r z' hr hz').trans (le_max_right _ _)
    have hrun := (hty n d v h S hc z hz).mono le_rfl (le_max_left (P.eval n) (n * n + 3))
    have hA' := hA n d v h S hc z hz b
    have h0 := cRS_impl Θ hX tyL fbRS apxG apxF v h S z hz k b he53 (max (P.eval n) (n * n + 3)) (P.eval n)
      (((KF.eval n : ℕ) : ℝ≥0∞) * (((b + 1) ^ cF : ℕ) : ℝ≥0∞))
      (((KA.eval n : ℕ) : ℝ≥0∞) * (((b + 1) ^ ca : ℕ) : ℝ≥0∞)) hM hrun
      (fun hf => hF n d v h S hc hf z hz b) hA'.1 hA'.2 (coinSize_pos Θ d _)
    refine h0.mono ?_
    rw [← Nat.cast_mul, ← Nat.cast_mul, cK0_eq, hev, ← Nat.cast_mul]
    exact_mod_cast (cK0N_le _ _ k b e' _ _ cF ca _ tyL (clrS X hX) (cOutL X hX) (by omega) (by omega)
      (by omega)).trans (Nat.mul_le_mul_right _ (hC n))
  exact ⟨key 0 (zOk_zero X), key _ (zOk_flag X)⟩

end

end FullParams

end RegularSampling
