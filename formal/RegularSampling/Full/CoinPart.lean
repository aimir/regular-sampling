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
    (Θ.nodeType d (cChild Θ d v h S) = .fbFallback →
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
    (hapx : ApxFor apx σ x c k b Ka e) :
    Impl ((fbBr X hX fbRS apx).den k b (Fin.append (cr 0 0 0 0 0 0 0) σ))
      (q.bind fun o => if o.isSome then realCoin x c else Rand.pure false) (apOut σ)
      (KF + ((KAp Ka k b (msz σ) * (8 * (TE e : ℝ≥0∞) + 1) +
        (detK k b 3 M (clrS X hX).mc (clrS X hX).nnm : ℝ≥0∞)) + (5 * opc k (max b (max 1 M)) : ℕ))) e := by
  refine Impl.bind hfb fun o _ => ?_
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
    have hg := gen_impl apx σ x c k b Ka he hc hapx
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

end Branches

end

end FullParams

end RegularSampling
