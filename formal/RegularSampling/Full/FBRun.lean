/-
  M5, switching samplers: one FB run on the FB part's registers.

  From the pre-run state (`preR`): copy `M, M + 1` into the pairing registers, draw a uniform pairing (`pairRS`), move
  it to the step registers, compute the stratum counts and test the initial condition (no loop, no multiplicity
  above 2, at most `J` doubles; `chkL`); if it holds, run the switching loop (`impl_inner`) and on success write the
  output (`outL`, a parameter here), otherwise return to the pre-run state.
-/
import RegularSampling.Full.FBRunBase

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-- Closing equalities of FB-part states. -/
macro "nbsimp" : tactic => `(tactic| ((try simp only [nb_TB, nb_QB, nb_AB, nb_PB, nb_SB, nb_uTB, nb_uQB, nb_uAB, nb_uPB,
  nb_uSB, eS_0, eS_1, eS_2, eS_3, eS_4, eS_5, eS_6, eS_7, eS_u0, eS_u1, eS_u2, eS_u3, eS_u4, eS_u5, eS_u6, eS_u7, dS_0, dS_1, dS_2, dS_3, dS_4, dS_5, dS_6, dS_7, dS_8, dS_9, dS_10, dS_11, dS_12, dS_13, dS_14, dS_15, dS_u0, dS_u1, dS_u2, dS_u3, dS_u4, dS_u5, dS_u6, dS_u7, dS_u8, dS_u9, dS_u10, dS_u11, dS_u12, dS_u13, dS_u14, dS_u15, ev_eval, ec_eval, emul_eval, eeqz_eval, ele_eval]) <;> (try usimp) <;> (try rfl)))

theorem msz_eS_le {V ty go cap mm q pw bt tm : ℕ} (h : ∀ v ∈ [ty, go, cap, mm, q, pw, bt, tm], v ≤ V) :
    msz (eS ty go cap mm q pw bt tm) ≤ Nat.size V := by
  apply msz_le_size_of_le
  intro k'
  fin_cases k' <;> simp only [eS] <;> exact h _ (by simp)

theorem msz_dS_le' {V m b pa r k p q i c j s bt t1 pw t2 x : ℕ}
    (h : ∀ v ∈ [m, b, pa, r, k, p, q, i, c, j, s, bt, t1, pw, t2, x], v ≤ V) :
    msz (dS m b pa r k p q i c j s bt t1 pw t2 x) ≤ Nat.size V := by
  apply msz_le_size_of_le
  intro k'
  fin_cases k' <;> simp only [dS] <;> exact h _ (by simp)

/-- Closing register bounds of small records. -/
macro "rtac" : tactic => `(tactic| ((first | apply msz_eS_le | apply msz_sS_le | apply msz_dS_le') <;>
  simp only [List.forall_mem_cons, and_true] <;> (repeat' apply And.intro) <;>
  (first | exact Nat.zero_le _ | assumption | omega | simp)))

/-- Closing register bounds of FB-part states. -/
macro "nbtac" : tactic => `(tactic| (refine msz_nb_le _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ <;> [assumption; rtac; rtac; rtac; utac]))

theorem LS.Run.assignTo {a : ℕ} (i : Fin a) (e : RM.LE a) {σ σ' : Fin a → ℕ} {S W : ℕ} (hW : msz σ ≤ W)
    (he : Function.update σ i (e.eval σ) = σ') (hs : e.steps + 2 ≤ S) : LS.Run (.assign i e) σ σ' S W :=
  ((LS.Run.assign i e hW).congr_out he).mono hs le_rfl

/-- The bound on register values of the FB part. -/
def VR (M n : ℕ) : ℕ := VU M n * VS n

theorem VU_le_VR (M n : ℕ) : VU M n ≤ VR M n := by
  unfold VR; have : 1 ≤ VS n := Nat.one_le_two_pow; nlinarith

theorem VS_le_VR (M n : ℕ) : VS n ≤ VR M n := by
  unfold VR; have : 1 ≤ VU M n := le_VU (by omega); nlinarith

section Run

variable {n : ℕ} (D : DegSeq n)

theorem capJ_le_VU : D.capJ ≤ VU D.M n := by
  have h1 := M2_le D
  have hdiv : (D.M2 ^ 2 + D.M ^ 2 - 1) / D.M ^ 2 ≤ D.M2 ^ 2 + D.M ^ 2 := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hlog : D.logm ≤ n + 1 := by
    unfold DegSeq.logm
    have := Nat.log_le_self 2 D.R.card
    have := D.R.card_le_univ
    simp only [Fintype.card_fin] at this
    omega
  have hsq : D.M2 ^ 2 ≤ (D.M * D.M) ^ 2 := Nat.pow_le_pow_left h1 2
  have hb : D.capJ ≤ (D.M * D.M) ^ 2 + D.M ^ 2 + n + 1 := by unfold DegSeq.capJ; omega
  refine hb.trans ?_
  have h4 : (D.M * D.M) ^ 2 + D.M ^ 2 + n + 1 ≤ (D.M + n + 8) ^ 5 := by
    have e1 : (D.M * D.M) ^ 2 ≤ (D.M + n + 8) ^ 4 := by
      rw [← pow_two, ← pow_mul]; exact Nat.pow_le_pow_left (by omega) 4
    have e2 : D.M ^ 2 ≤ (D.M + n + 8) ^ 4 := (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have e3 : n + 1 ≤ (D.M + n + 8) ^ 4 := (show n + 1 ≤ D.M + n + 8 by omega).trans (Nat.le_self_pow (by omega) _)
    have e4 : (D.M + n + 8) ^ 5 = (D.M + n + 8) ^ 4 * (D.M + n + 8) := pow_succ _ _
    nlinarith
  exact h4.trans (poly_le_VU _ _ (by norm_num))

/-- Bounds on the register values of the run's states. -/
theorem run_facts : D.M + n + 8 ≤ VR D.M n ∧ D.M ^ 4 ≤ VR D.M n ∧ OWD D ≤ VR D.M n ∧ D.M2 ≤ VR D.M n ∧
    D.maxDeg ≤ VR D.M n ∧ D.sumSq ≤ VR D.M n ∧ D.capJ ≤ VR D.M n ∧ dV D.M ≤ VR D.M n ∧ VU D.M n ≤ VR D.M n ∧
    (∀ π : D.Pairing, arr (D.M + 1) (D.pext π) D.M ≤ VR D.M n) ∧ n * n ≤ VR D.M n := by
  have hV := VU_le_VR D.M n
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  have hm : D.M + n + 8 ≤ VU D.M n := le_VU le_rfl
  have hm4 : D.M ^ 4 ≤ VU D.M n := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU D.M n (by norm_num))
  have how := (VT_le_VU D.M n).trans' (OWD_le D)
  have hdV : dV D.M ≤ VU D.M n := pow_le_VU (by omega) (by omega)
  have hnn : n * n ≤ VU D.M n := (sq_le_VT D.M n).trans (VT_le_VU D.M n)
  refine ⟨hm.trans hV, hm4.trans hV, how.trans hV, hm2.trans hV, hdl.trans hV, hsq.trans hV,
    (capJ_le_VU D).trans hV, hdV.trans hV, hV, fun π => ?_, hnn.trans hV⟩
  have hg1 : ∀ s < D.M, D.pext π s < D.M + 1 := fun s hs => by have := pext_lt' D π s hs; omega
  exact (arr_le_VU (nv := n) hg1).trans hV

/-- The step registers before a run: no pairing, the loop flag set. -/
def stE0 : Fin NU → ℕ := uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0)

/-- The extra registers during a run. -/
abbrev rX (tm : ℕ) : Fin 8 → ℕ := eS 0 1 D.capJ 0 0 0 0 (tm)

/-- **The pre-run state.** -/
def preR (t : Fin 14 → ℕ) : Fin NB → ℕ := nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE0 D)

/-- **A run's success state**, the output `h` in the output register. -/
def okSt (t : Fin 14 → ℕ) (h : ℕ) : Fin NB → ℕ :=
  nb (Function.update t 4 h) (eS 0 0 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D none)

end Run

/-! ### The programs -/

def cpIn : LS NB := .seq (.assign (PB 0) (ev (SB (L 0)))) (.assign (PB 1) (ev (SB (L 1))))

def cpOut : LS NB :=
  .seq (.assign (SB (L 2)) (ev (PB 2))) (.seq (.assign (PB 0) (ec 0)) (.seq (.assign (PB 1) (ec 0)) (.assign (PB 2) (ec 0))))

/-- The initial test: at most one point on a loop, no multiplicity above 2, at most `J` doubles. -/
def tstE : RM.LE NB := emul (ele (ev (SB (L 6))) (ec 1)) (emul (eeqz (ev (SB (L 7)))) (ele (ev (SB (L 8))) (ev (QB 2))))

def chkT : LS NB :=
  .seq (.assign (QB 7) tstE) (.seq (.assign (SB (L 6)) (ec 0)) (.seq (.assign (SB (L 7)) (ec 0)) (.assign (SB (L 8)) (ec 0))))

def chkL : LS NB := .seq ((stratL.rename L).rename SB) chkT

def clrT : LS NB := .assign (QB 7) (ec 0)
def failI : LS NB := .assign (SB (L 2)) (ec 0)
def failL : LS NB := .assign (SB (X 4)) (ec 1)

/-- After the initial test: the switching loop, then the output or a reset. -/
def innerRS (outL : LS NB) : RS NB :=
  .seq (.det clrT) (.seq ((RS.loop (ev (X 4)) stepRS).rename SB) (.ite (ev (SB (X 21))) (.det outL) (.det failL)))

/-- **One FB run.** -/
def runRS (outL : LS NB) : RS NB :=
  .seq (.det cpIn) (.seq (pairRS.rename PB) (.seq (.det cpOut) (.seq (.det chkL) (.ite (ev (QB 7)) (innerRS outL) (.det failI)))))

/-! ### Runs of the deterministic blocks -/

section Runs

variable {n : ℕ} (D : DegSeq n) (t : Fin 14 → ℕ) (ht : msz t ≤ Nat.size (VR D.M n))
include ht

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_cpIn : LS.Run cpIn (preR D t) (nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS D.M (D.M + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE0 D)) 20 (Nat.size (VR D.M n)) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  unfold preR stE0
  have c1 := LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (PB 0) (ev (SB (L 0))) (σ := nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac) (σ' := nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS D.M 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp) (by decide)
  have c2 := LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (PB 1) (ev (SB (L 1))) (σ := nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS D.M 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac) (σ' := nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS D.M (D.M + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp) (by decide)
  exact c1.seq c2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_cpOut (π : D.Pairing) : LS.Run cpOut (nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE0 D))
    (nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π)) 40 (Nat.size (VR D.M n)) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hpaπ := hpa π
  unfold stE0 stE
  have c1 := LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (SB (L 2)) (ev (PB 2)) (σ := nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac)
    (σ' := nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp) (by decide)
  have c2 := LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (PB 0) (ec 0) (σ := nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac)
    (σ' := nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp) (by decide)
  have c3 := LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (PB 1) (ec 0) (σ := nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac)
    (σ' := nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (arr (D.M + 1) (D.pext π) D.M) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp) (by decide)
  have c4 := LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (PB 2) (ec 0) (σ := nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (arr (D.M + 1) (D.pext π) D.M) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac)
    (σ' := nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp) (by decide)
  exact c1.seq (c2.seq (c3.seq (c4)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_chkT (π : D.Pairing) : LS.Run chkT (nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0)))
    (nb t (eS 0 1 D.capJ 0 0 0 0 ((decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ 1)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat))) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π)) 240 (Nat.size (VR D.M n)) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hpaπ := hpa π
  have hlc : LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.M := Nat.count_le _
  have hbad : BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ n * n := Nat.count_le _
  have hdbl : DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ n * n := Nat.count_le _
  have htst : (decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ 1)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat) ≤ 1 := by
    rcases Nat.lt_or_ge 1 ((decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ 1)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat)) with h | h
    · exfalso; revert h; generalize decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ 1) = b1; generalize decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0) = b2
      generalize decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ) = b3; cases b1 <;> cases b2 <;> cases b3 <;> decide
    · exact h
  unfold stE
  have c1 := LS.Run.assignTo (S := 60) (W := Nat.size (VR D.M n)) (QB 7) (tstE) (σ := nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac)
    (σ' := nb t (eS 0 1 D.capJ 0 0 0 0 ((decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ 1)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat))) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp; simp only [tstE, emul_eval, ele_eval, eeqz_eval, ev_eval, ec_eval, nb_SB, nb_QB, uS_L, tS_6, tS_7, tS_8, eS_2]) (by decide)
  have c2 := LS.Run.assignTo (S := 60) (W := Nat.size (VR D.M n)) (SB (L 6)) (ec 0) (σ := nb t (eS 0 1 D.capJ 0 0 0 0 ((decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ 1)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat))) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac)
    (σ' := nb t (eS 0 1 D.capJ 0 0 0 0 ((decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ 1)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat))) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp) (by decide)
  have c3 := LS.Run.assignTo (S := 60) (W := Nat.size (VR D.M n)) (SB (L 7)) (ec 0) (σ := nb t (eS 0 1 D.capJ 0 0 0 0 ((decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ 1)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat))) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac)
    (σ' := nb t (eS 0 1 D.capJ 0 0 0 0 ((decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ 1)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat))) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (0) (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp) (by decide)
  have c4 := LS.Run.assignTo (S := 60) (W := Nat.size (VR D.M n)) (SB (L 8)) (ec 0) (σ := nb t (eS 0 1 D.capJ 0 0 0 0 ((decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ 1)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat))) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (0) (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac)
    (σ' := nb t (eS 0 1 D.capJ 0 0 0 0 ((decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ 1)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat))) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp) (by decide)
  exact c1.seq (c2.seq (c3.seq (c4)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_chkL (π : D.Pairing) : LS.Run chkL (nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π))
    (nb t (eS 0 1 D.capJ 0 0 0 0 ((decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ 1)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat))) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π)) (1000 * (D.M + n + 1) ^ 4 + 240) (Nat.size (VR D.M n)) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hpaπ := hpa π
  have hVT : VT D.M n ≤ VR D.M n := (VT_le_VU D.M n).trans hVU
  have hpaT : arr (D.M + 1) (D.pext π) D.M ≤ VT D.M n := by
    have hg1 : ∀ s < D.M, D.pext π s < D.M + 1 := fun s hs => by have := pext_lt' D π s hs; omega
    exact arr_le_VT hg1
  have hs := ((run_stratL (m := D.M) (pa := arr (D.M + 1) (D.pext π) D.M) (ow := OWD D) (nv := n) hpaT (OWD_le D)).mono le_rfl
    (Nat.size_le_size hVT)).liftL (x := xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0) (by xtac)
  have hs' := hs.liftSB (t := t) (x := eS 0 1 D.capJ 0 0 0 0 (0)) (a := sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (p := dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) ht (by rtac) (by rtac) (by rtac)
  unfold stE
  exact hs'.seq (run_chkT D t ht π)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_clrT (π : D.Pairing) : LS.Run clrT (nb t (eS 0 1 D.capJ 0 0 0 0 (1)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π))
    (nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π)) 10 (Nat.size (VR D.M n)) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hpaπ := hpa π
  unfold stE
  exact LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (QB 7) (ec 0) (by nbtac) (by nbsimp) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_failI (π : D.Pairing) : LS.Run failI (nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π)) (preR D t) 10 (Nat.size (VR D.M n)) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hpaπ := hpa π
  unfold stE preR stE0
  exact LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (SB (L 2)) (ec 0) (by nbtac) (by nbsimp) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_failL : LS.Run failL (nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D none)) (preR D t) 10 (Nat.size (VR D.M n)) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  unfold stOut preR stE0
  exact LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (SB (X 4)) (ec 1) (by nbtac) (by nbsimp) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem msz_preR : msz (preR D t) ≤ Nat.size (VR D.M n) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  unfold preR stE0; nbtac

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem msz_sPa (π : D.Pairing) : msz (nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE0 D)) ≤ Nat.size (VR D.M n) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hpaπ := hpa π
  unfold stE0; nbtac

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem msz_sE (π : D.Pairing) (T : ℕ) (hT : T ≤ 1) : msz (nb t (eS 0 1 D.capJ 0 0 0 0 T) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π)) ≤ Nat.size (VR D.M n) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hpaπ := hpa π
  unfold stE; nbtac

end Runs

/-! ### One FB run -/

section Impl

variable {n : ℕ} (D : DegSeq n) (t : Fin 14 → ℕ)

theorem cpIn_mc : cpIn.mc ≤ 5 := by decide
theorem cpOut_mc : cpOut.mc ≤ 5 := by decide
theorem chkL_mc : chkL.mc ≤ 5 := by decide
theorem clrT_mc : clrT.mc ≤ 5 := by decide
theorem failI_mc : failI.mc ≤ 5 := by decide
theorem failL_mc : failL.mc ≤ 5 := by decide

theorem nb_off_SB {x : Fin 8 → ℕ} {a : Fin 24 → ℕ} {p : Fin 16 → ℕ} {s s' : Fin NU → ℕ} {j : Fin NB}
    (h : ∀ i, SB i ≠ j) : nb t x a p s j = nb t x a p s' j := by
  revert h
  refine nb_cases (fun j => (∀ i, SB i ≠ j) → nb t x a p s j = nb t x a p s' j) (fun i _ => ?_) (fun i _ => ?_)
    (fun i _ => ?_) (fun i _ => ?_) (fun i h => absurd rfl (h i)) j <;> simp

theorem mszOut_SB_nb (x : Fin 8 → ℕ) (a : Fin 24 → ℕ) (p : Fin 16 → ℕ) (s s' : Fin NU → ℕ) :
    mszOut SB (nb t x a p s) = mszOut SB (nb t x a p s') := by
  classical
  unfold mszOut
  congr 1
  funext j
  by_cases h : ∃ i, SB i = j
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, nb_off_SB t (fun i hi => h ⟨i, hi⟩)]

/-- The base widths of the renamed pairing and loop. -/
def bP (k b₀ : ℕ) : ℕ := max b₀ (mszOut PB (nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (D.M) (D.M + 1) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE0 D)))
def bS (k b₀ : ℕ) : ℕ := max b₀ (mszOut SB (nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE0 D)))

/-- The run's exits: back to the pre-run state, or the output `H π`. -/
def runOut (H : D.Pairing → ℕ) (o : Option D.Pairing) : Fin NB → ℕ := Option.elim o (preR D t) (fun π => okSt D t (H π))

/-- The cost bound of the switching loop and what follows it. -/
noncomputable def Kin (k b₀ e So Co nnO : ℕ) : ℝ≥0∞ :=
  (detK k b₀ 10 (Nat.size (VR D.M n)) 5 clrT.nnm : ℝ≥0∞) +
    (2 * ((Kloop k (bS D t k b₀) D.M n e : ℝ≥0∞) + Kloop k (bS D t k b₀) D.M n e + Kloop k (bS D t k b₀) D.M n e) +
      Kloop k (bS D t k b₀) D.M n e) * (2 + 1) +
    ((detK k b₀ So (Nat.size (VR D.M n)) Co nnO : ℝ≥0∞) + (detK k b₀ 10 (Nat.size (VR D.M n)) 5 failL.nnm : ℝ≥0∞) +
      (Kcond k b₀ (ev (SB (X 21)) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞))

/-- The cost bound of one run. -/
noncomputable def Krun (k b₀ e So Co nnO : ℕ) : ℝ≥0∞ :=
  (detK k b₀ 20 (Nat.size (VR D.M n)) 5 cpIn.nnm : ℝ≥0∞) + (KPair k (bP D t k b₀) D.M +
    ((detK k b₀ 40 (Nat.size (VR D.M n)) 5 cpOut.nnm : ℝ≥0∞) + ((detK k b₀ (1000 * (D.M + n + 1) ^ 4 + 240) (Nat.size (VR D.M n)) 5 chkL.nnm : ℝ≥0∞) +
      (Kin D t k b₀ e So Co nnO + (detK k b₀ 10 (Nat.size (VR D.M n)) 5 failI.nnm : ℝ≥0∞) +
        (Kcond k b₀ (ev (QB 7) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞)))))

theorem ev_mc' {a : ℕ} (i : Fin a) : (ev i : RM.LE a).mc ≤ 5 := by simp [ev, RM.LE.mc]

open Classical in
/-- The initial test computes FB's initial condition. -/
theorem tst_eq (π : D.Pairing) : (decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ 1)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat) = (D.fbSystem.initial (D.fbSystem.stratum π)).toNat := by
  have e1 : OWD D = arr (n + 1) D.ownN D.M := rfl
  rw [e1, LCo_eq, BADo_eq, DBLo_eq, DegSeq.fb_stratum_eq]
  by_cases h1 : D.loopC π ≤ 1 <;> by_cases h2 : D.badC π = 0 <;> by_cases h3 : D.dblC π ≤ D.capJ <;>
    simp [h1, h2, h3, DegSeq.fbSystem] <;> omega

variable (ht : msz t ≤ Nat.size (VR D.M n))
include ht

open Classical in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- After the initial test passed: the switching loop, then the output or a reset. -/
theorem impl_innerRS (outL : LS NB) (H : D.Pairing → ℕ) (So Co : ℕ) (hoc : outL.mc ≤ Co)
    (hout : ∀ π, LS.Run outL (nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D (some π))) (okSt D t (H π)) So (Nat.size (VR D.M n)))
    (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) (π : D.Pairing) (hI : fbInv D π) :
    Impl ((innerRS outL).den k b₀ (nb t (eS 0 1 D.capJ 0 0 0 0 (1)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π))) (Rand.iter π D.fbSystem.body)
      (runOut D t H) (Kin D t k b₀ e So Co outL.nnm) e := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hσo : ∀ o, msz (nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D o)) ≤ Nat.size (VR D.M n) := fun o =>
    msz_nb_le _ _ _ _ _ ht (by rtac) (by rtac) (by rtac) ((msz_stOut D o).trans (Nat.size_le_size hVU))
  -- the output or the reset
  have hpost : ∀ o : Option D.Pairing, Impl ((RS.ite (ev (SB (X 21))) (.det outL) (.det failL)).den k b₀
      (nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D o))) (Rand.pure o) (runOut D t H)
      ((detK k b₀ So (Nat.size (VR D.M n)) Co outL.nnm : ℝ≥0∞) + (detK k b₀ 10 (Nat.size (VR D.M n)) 5 failL.nnm : ℝ≥0∞) +
        (Kcond k b₀ (ev (SB (X 21)) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞)) e := by
    intro o
    have hc := cond_cost_le k b₀ (ev (SB (X 21)) : RM.LE NB) (ev_mc' _) (hσo o)
    rcases o with _ | π'
    · have hd := Impl.det_run (e := e) (run_failL D t ht) 5 failL_mc (hσo none) k b₀ (x := none) (F := runOut D t H) rfl
      refine (Impl.ite_neg (c := ev (SB (X 21))) (p := .det outL) (q := .det failL) (σ := nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D none))
        (by simp [stOut]) hd (K' := (Kcond k b₀ (ev (SB (X 21)) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞)) (by exact_mod_cast hc)).mono ?_
      gcongr; exact le_add_self
    · have hd := Impl.det_run (e := e) (hout π') Co hoc (hσo (some π')) k b₀ (x := some π') (F := runOut D t H) rfl
      refine (Impl.ite_pos (c := ev (SB (X 21))) (p := .det outL) (q := .det failL) (σ := nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D (some π')))
        (by simp [stOut]) hd (K' := (Kcond k b₀ (ev (SB (X 21)) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞)) (by exact_mod_cast hc)).mono ?_
      gcongr; exact le_self_add
  -- the loop
  have hloop0 := impl_inner D k (bS D t k b₀) he π hI
  have hloop := Impl.liftSB (t := t) (x := eS 0 1 D.capJ 0 0 0 0 (0)) (a := sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (p := dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (s := stE D π) k b₀
    (RS.loop (ev (X 4)) stepRS) (by
      rw [mszOut_SB_nb t _ _ _ (stE D π) (stE0 D)]
      exact hloop0)
  have hlp := Impl.bind hloop (k₂ := fun o => Rand.pure o) (fun o _ => hpost o)
  have hlp' := Impl.of_bind_pure (g := id) (show Impl _ (Rand.bind (Rand.iter π D.fbSystem.body) fun b => Rand.pure (id b)) _ _ _ from hlp)
  -- the clearing
  have hσ1 : msz (nb t (eS 0 1 D.capJ 0 0 0 0 (1)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π)) ≤ Nat.size (VR D.M n) := by
    have hpaπ := hpa π
    unfold stE; nbtac
  have hclr := run_clrT D t ht π
  have hpt := Impl.pt_bind (k := (RS.seq ((RS.loop (ev (X 4)) stepRS).rename SB) (RS.ite (ev (SB (X 21))) (.det outL) (.det failL))).den k b₀)
    (RS.det_point k b₀ clrT _) (RS.cost_det_run hclr 5 clrT_mc hσ1 k b₀) (by rw [hclr.exec]; exact hlp')
  refine (show Impl ((innerRS outL).den k b₀ _) _ _ _ _ from hpt).mono ?_
  unfold Kin
  rw [add_comm]
  exact (add_assoc _ _ _).symm.le


open Classical in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **One FB run on the machine.** -/
theorem impl_run (hM : Even D.M) (outL : LS NB) (H : D.Pairing → ℕ) (So Co : ℕ) (hoc : outL.mc ≤ Co)
    (hout : ∀ π, LS.Run outL (nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D (some π))) (okSt D t (H π)) So (Nat.size (VR D.M n)))
    (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) :
    Impl ((runRS outL).den k b₀ (preR D t)) D.fbSystem.run (runOut D t H) (Krun D t k b₀ e So Co outL.nnm) e := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hs : D.pairings.Nonempty := by
    have hcard := D.card_pairings hM
    have hNpos : 0 < PairDec.npair D.M := by
      obtain ⟨j, hj⟩ := hM; rw [show D.M = 2 * j by omega]
      clear hj
      induction j with
      | zero => simp [PairDec.npair]
      | succ j ih => rw [PairDec.npair_even_succ]; positivity
    exact Finset.card_pos.1 (by rw [hcard]; exact hNpos)
  rw [SwitchSystem.run_eq _ hs]
  -- after the pairing
  have hrest : ∀ π, (Rand.uniform D.pairings).dist π ≠ 0 →
      Impl ((RS.seq (.det cpOut) (.seq (.det chkL) (.ite (ev (QB 7)) (innerRS outL) (.det failI)))).den k b₀
        (nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE0 D)))
        (if D.fbSystem.initial (D.fbSystem.stratum π) then Rand.iter π D.fbSystem.body else Rand.pure none)
        (runOut D t H)
        ((Kin D t k b₀ e So Co outL.nnm + (detK k b₀ 10 (Nat.size (VR D.M n)) 5 failI.nnm : ℝ≥0∞) +
          (Kcond k b₀ (ev (QB 7) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞) +
          (detK k b₀ (1000 * (D.M + n + 1) ^ 4 + 240) (Nat.size (VR D.M n)) 5 chkL.nnm : ℝ≥0∞)) +
          (detK k b₀ 40 (Nat.size (VR D.M n)) 5 cpOut.nnm : ℝ≥0∞)) e := by
    intro π hπd
    have hπ : π ∈ D.pairings := by
      rw [uniform_dist _ hs] at hπd; by_contra h; exact hπd (by simp [h])
    have hpaπ := hpa π
    have hlc : LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.M := Nat.count_le _
    have hbad : BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ n * n := Nat.count_le _
    have hdbl : DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ n * n := Nat.count_le _
    have hσ1 := msz_sE D t ht π 0 (Nat.zero_le _)
    have hσ2 := msz_sPa D t ht π
    have htst := tst_eq D π
    have hchk := run_chkL D t ht π
    generalize hTd : (decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ 1)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat) = T at hchk htst
    have hT1 : T ≤ 1 := by rw [htst]; exact Bool.toNat_le _
    have hσT := msz_sE D t ht π T hT1
    have hc := cond_cost_le k b₀ (ev (QB 7) : RM.LE NB) (ev_mc' _) hσT
    have hite : Impl ((RS.ite (ev (QB 7)) (innerRS outL) (.det failI)).den k b₀ (nb t (eS 0 1 D.capJ 0 0 0 0 T) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π)))
        (if D.fbSystem.initial (D.fbSystem.stratum π) then Rand.iter π D.fbSystem.body else Rand.pure none)
        (runOut D t H) (Kin D t k b₀ e So Co outL.nnm + (detK k b₀ 10 (Nat.size (VR D.M n)) 5 failI.nnm : ℝ≥0∞) +
          (Kcond k b₀ (ev (QB 7) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞)) e := by
      by_cases hin : D.fbSystem.initial (D.fbSystem.stratum π) = true
      · rw [if_pos hin]
        have hI : fbInv D π := by
          refine ⟨hπ, ?_⟩
          rcases hst : D.fbSystem.stratum π with _ | J
          · rw [hst] at hin; simp [DegSeq.fbSystem] at hin
          · rw [hst] at hin; simp [DegSeq.fbSystem] at hin; exact ⟨J, hin, rfl⟩
        have hT : T = 1 := by rw [htst, hin]; rfl
        subst hT
        have hin' := impl_innerRS D t ht outL H So Co hoc hout k b₀ he π hI
        refine (Impl.ite_pos (c := ev (QB 7)) (p := innerRS outL) (q := .det failI)
          (σ := nb t (eS 0 1 D.capJ 0 0 0 0 1) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π))
          (by rw [ev_eval, nb_QB, eS_7]; decide) hin'
          (K' := (Kcond k b₀ (ev (QB 7) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞)) (by exact_mod_cast hc)).mono ?_
        gcongr; exact le_self_add
      · rw [if_neg hin]
        have hT : T = 0 := by rw [htst]; simp only [Bool.not_eq_true] at hin; rw [hin]; rfl
        subst hT
        have hσ0 := hσT
        have hd := Impl.det_run (e := e) (run_failI D t ht π) 5 failI_mc hσ0 k b₀ (x := none) (F := runOut D t H) rfl
        refine (Impl.ite_neg (c := ev (QB 7)) (p := innerRS outL) (q := .det failI)
          (σ := nb t (eS 0 1 D.capJ 0 0 0 0 0) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π))
          (by rw [ev_eval, nb_QB, eS_7]) hd
          (K' := (Kcond k b₀ (ev (QB 7) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞)) (by exact_mod_cast hc)).mono ?_
        gcongr; exact le_add_self
    have hpt1 := Impl.pt_bind (k := (RS.ite (ev (QB 7)) (innerRS outL) (.det failI)).den k b₀)
      (RS.det_point k b₀ chkL _) (RS.cost_det_run hchk 5 chkL_mc hσ1 k b₀) (by rw [hchk.exec]; exact hite)
    have hcp := run_cpOut D t ht π
    exact Impl.pt_bind (k := (RS.seq (.det chkL) (.ite (ev (QB 7)) (innerRS outL) (.det failI))).den k b₀)
      (RS.det_point k b₀ cpOut _) (RS.cost_det_run hcp 5 cpOut_mc hσ2 k b₀) (by rw [hcp.exec]; exact hpt1)
  -- the pairing
  have hpair := Impl.liftPB (t := t) (x := eS 0 1 D.capJ 0 0 0 0 (0)) (a := sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (p := dS (D.M) (D.M + 1) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (s := stE0 D) k b₀ pairRS
    (pair_impl D hM k (bP D t k b₀) he)
  have hb := Impl.bind hpair hrest
  have hσ3 := msz_preR D t ht
  have hci := run_cpIn D t ht
  have hpt := Impl.pt_bind (k := (RS.seq (pairRS.rename PB) (.seq (.det cpOut) (.seq (.det chkL)
      (.ite (ev (QB 7)) (innerRS outL) (.det failI))))).den k b₀)
    (RS.det_point k b₀ cpIn _) (RS.cost_det_run hci 5 cpIn_mc hσ3 k b₀) (by rw [hci.exec]; exact hb)
  refine (show Impl ((runRS outL).den k b₀ (preR D t)) _ _ _ _ from hpt).mono (le_of_eq ?_)
  unfold Krun
  ring


end Impl

end

end FullParams

end RegularSampling
