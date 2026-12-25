/-
  M5, switching samplers (FB′): one FB′ run on the FB part's registers, as for FB (`FBRun`), with the loop cap `L₀`
  in a cap register, FB′'s initial test (at most `L₀` loops, no multiplicity above 2, at most `J` doubles) and FB′'s
  switching loop. A failed run exits with the failure flag (`failSt`) instead of starting over.
-/
import RegularSampling.Full.FBpLoop
import RegularSampling.Full.FBRun

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

section Run

variable {n : ℕ} (D : DegSeq n)

theorem capL_le_VU : D.capL ≤ VU D.M n := by
  have h1 := M2_le D
  have hlog : D.logm ≤ n + 1 := by
    unfold DegSeq.logm
    have := Nat.log_le_self 2 D.R.card
    have := D.R.card_le_univ
    simp only [Fintype.card_fin] at this
    omega
  have hdiv : (2 * D.M2 + D.M - 2) / (D.M - 1) ≤ 2 * D.M2 + D.M := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hb : D.capL ≤ 2 * (D.M * D.M) + D.M + n + 1 := by unfold DegSeq.capL; omega
  refine hb.trans ?_
  have hs : D.M * D.M ≤ (D.M + n + 8) ^ 2 := by nlinarith
  have h3 : (D.M + n + 8) ^ 3 = (D.M + n + 8) ^ 2 * (D.M + n + 8) := pow_succ _ _
  have h4 : 1 ≤ (D.M + n + 8) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h5 : 2 * (D.M * D.M) + D.M + n + 1 ≤ (D.M + n + 8) ^ 3 := by nlinarith
  exact h5.trans (poly_le_VU _ _ (by norm_num))

theorem capL_le_VR : D.capL ≤ VR D.M n := (capL_le_VU D).trans (VU_le_VR D.M n)

/-- **The pre-run state.** -/
def preRP (t : Fin 14 → ℕ) : Fin NB → ℕ := nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE0 D)

/-- **A failed run's exit**: no pairing, the failure flag set. -/
def failSt (t : Fin 14 → ℕ) : Fin NB → ℕ := nb t (eS 0 0 D.capJ 0 0 0 1 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D none)

end Run

/-! ### The programs -/

/-- FB′'s initial test: at most `L₀` loops, no multiplicity above 2, at most `J` doubles. -/
def tstEP : RM.LE NB := emul (ele (ediv (ev (SB (L 6))) (ec 2)) (ev (QB 3))) (emul (eeqz (ev (SB (L 7)))) (ele (ev (SB (L 8))) (ev (QB 2))))

def chkTP : LS NB :=
  .seq (.assign (QB 7) tstEP) (.seq (.assign (SB (L 6)) (ec 0)) (.seq (.assign (SB (L 7)) (ec 0)) (.assign (SB (L 8)) (ec 0))))

def chkLP : LS NB := .seq ((stratL.rename L).rename SB) chkTP

/-- Fail after the switching loop: clear the loop and the cap registers, set the failure flag. -/
def failLP : LS NB := .seq (.assign (QB 1) (ec 0)) (.seq (.assign (QB 3) (ec 0)) (.assign (QB 6) (ec 1)))
/-- Fail the initial test. -/
def failIP : LS NB := .seq (.assign (SB (L 2)) (ec 0)) (.seq (.assign (SB (X 4)) (ec 0)) failLP)
/-- The output, after clearing the loop cap. -/
def outLP (outL : LS NB) : LS NB := .seq (.assign (QB 3) (ec 0)) outL

/-- After the initial test: the switching loop, then the output or a reset. -/
def innerRSP (outL : LS NB) : RS NB :=
  .seq (.det clrT) (.seq ((RS.loop (ev (X 4)) stepPRS).rename SB) (.ite (ev (SB (X 21))) (.det (outLP outL)) (.det failLP)))

/-- **One FB′ run.** -/
def runRSP (outL : LS NB) : RS NB :=
  .seq (.det cpIn) (.seq (pairRS.rename PB) (.seq (.det cpOut) (.seq (.det chkLP) (.ite (ev (QB 7)) (innerRSP outL) (.det failIP)))))

/-! ### Runs of the deterministic blocks -/

section Runs

variable {n : ℕ} (D : DegSeq n) (t : Fin 14 → ℕ) (ht : msz t ≤ Nat.size (VR D.M n))
include ht

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_cpInP : LS.Run cpIn (preRP D t) (nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS D.M (D.M + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE0 D)) 20 (Nat.size (VR D.M n)) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hcapL := capL_le_VR D
  unfold preRP stE0
  have c1 := LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (PB 0) (ev (SB (L 0))) (σ := nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac) (σ' := nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS D.M 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp) (by decide)
  have c2 := LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (PB 1) (ev (SB (L 1))) (σ := nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS D.M 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac) (σ' := nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS D.M (D.M + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp) (by decide)
  exact c1.seq c2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_cpOutP (π : D.Pairing) : LS.Run cpOut (nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE0 D))
    (nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π)) 40 (Nat.size (VR D.M n)) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hcapL := capL_le_VR D
  have hpaπ := hpa π
  unfold stE0 stE
  have c1 := LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (SB (L 2)) (ev (PB 2)) (σ := nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac)
    (σ' := nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp) (by decide)
  have c2 := LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (PB 0) (ec 0) (σ := nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac)
    (σ' := nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp) (by decide)
  have c3 := LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (PB 1) (ec 0) (σ := nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac)
    (σ' := nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (arr (D.M + 1) (D.pext π) D.M) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp) (by decide)
  have c4 := LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (PB 2) (ec 0) (σ := nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (arr (D.M + 1) (D.pext π) D.M) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac)
    (σ' := nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp) (by decide)
  exact c1.seq (c2.seq (c3.seq (c4)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_chkTP (π : D.Pairing) : LS.Run chkTP (nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0)))
    (nb t (eS 0 1 D.capJ D.capL 0 0 0 ((decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n / 2 ≤ D.capL)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat))) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π)) 240 (Nat.size (VR D.M n)) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hcapL := capL_le_VR D
  have hpaπ := hpa π
  have hlc : LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.M := Nat.count_le _
  have hbad : BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ n * n := Nat.count_le _
  have hdbl : DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ n * n := Nat.count_le _
  have htst : (decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n / 2 ≤ D.capL)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat) ≤ 1 := by
    rcases Nat.lt_or_ge 1 ((decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n / 2 ≤ D.capL)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat)) with h | h
    · exfalso; revert h; generalize decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n / 2 ≤ D.capL) = b1; generalize decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0) = b2
      generalize decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ) = b3; cases b1 <;> cases b2 <;> cases b3 <;> decide
    · exact h
  unfold stE
  have c1 := LS.Run.assignTo (S := 60) (W := Nat.size (VR D.M n)) (QB 7) (tstEP) (σ := nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac)
    (σ' := nb t (eS 0 1 D.capJ D.capL 0 0 0 ((decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n / 2 ≤ D.capL)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat))) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp; simp only [tstEP, emul_eval, ele_eval, eeqz_eval, ediv_eval, ev_eval, ec_eval, nb_SB, nb_QB, uS_L, tS_6, tS_7, tS_8, eS_2, eS_3]) (by decide)
  have c2 := LS.Run.assignTo (S := 60) (W := Nat.size (VR D.M n)) (SB (L 6)) (ec 0) (σ := nb t (eS 0 1 D.capJ D.capL 0 0 0 ((decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n / 2 ≤ D.capL)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat))) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac)
    (σ' := nb t (eS 0 1 D.capJ D.capL 0 0 0 ((decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n / 2 ≤ D.capL)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat))) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp) (by decide)
  have c3 := LS.Run.assignTo (S := 60) (W := Nat.size (VR D.M n)) (SB (L 7)) (ec 0) (σ := nb t (eS 0 1 D.capJ D.capL 0 0 0 ((decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n / 2 ≤ D.capL)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat))) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac)
    (σ' := nb t (eS 0 1 D.capJ D.capL 0 0 0 ((decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n / 2 ≤ D.capL)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat))) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (0) (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp) (by decide)
  have c4 := LS.Run.assignTo (S := 60) (W := Nat.size (VR D.M n)) (SB (L 8)) (ec 0) (σ := nb t (eS 0 1 D.capJ D.capL 0 0 0 ((decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n / 2 ≤ D.capL)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat))) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (0) (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac)
    (σ' := nb t (eS 0 1 D.capJ D.capL 0 0 0 ((decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n / 2 ≤ D.capL)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat))) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp) (by decide)
  exact c1.seq (c2.seq (c3.seq (c4)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_chkLP (π : D.Pairing) : LS.Run chkLP (nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π))
    (nb t (eS 0 1 D.capJ D.capL 0 0 0 ((decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n / 2 ≤ D.capL)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat))) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π)) (1000 * (D.M + n + 1) ^ 4 + 240) (Nat.size (VR D.M n)) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hcapL := capL_le_VR D
  have hpaπ := hpa π
  have hVT : VT D.M n ≤ VR D.M n := (VT_le_VU D.M n).trans hVU
  have hpaT : arr (D.M + 1) (D.pext π) D.M ≤ VT D.M n := by
    have hg1 : ∀ s < D.M, D.pext π s < D.M + 1 := fun s hs => by have := pext_lt' D π s hs; omega
    exact arr_le_VT hg1
  have hs := ((run_stratL (m := D.M) (pa := arr (D.M + 1) (D.pext π) D.M) (ow := OWD D) (nv := n) hpaT (OWD_le D)).mono le_rfl
    (Nat.size_le_size hVT)).liftL (x := xS (0) (D.M ^ 4) (0) (0) (1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0) (by xtac)
  have hs' := hs.liftSB (t := t) (x := eS 0 1 D.capJ D.capL 0 0 0 (0)) (a := sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (p := dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) ht (by rtac) (by rtac) (by rtac)
  unfold stE
  exact hs'.seq (run_chkTP D t ht π)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_clrTP (π : D.Pairing) : LS.Run clrT (nb t (eS 0 1 D.capJ D.capL 0 0 0 (1)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π))
    (nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π)) 10 (Nat.size (VR D.M n)) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hcapL := capL_le_VR D
  have hpaπ := hpa π
  unfold stE
  exact LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (QB 7) (ec 0) (by nbtac) (by nbsimp) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_failLP : LS.Run failLP (nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D none)) (failSt D t) 30 (Nat.size (VR D.M n)) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hcapL := capL_le_VR D
  have hso := (msz_stOut D none).trans (Nat.size_le_size hVU)
  have c1 := LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (QB 1) (ec 0) (σ := nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D none))
    (msz_nb_le _ _ _ _ _ ht (by rtac) (by rtac) (by rtac) hso) (σ' := nb t (eS 0 0 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D none))
    (by nbsimp) (by decide)
  have c2 := LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (QB 3) (ec 0) (σ := nb t (eS 0 0 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D none))
    (msz_nb_le _ _ _ _ _ ht (by rtac) (by rtac) (by rtac) hso) (σ' := nb t (eS 0 0 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D none))
    (by nbsimp) (by decide)
  have c3 := LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (QB 6) (ec 1) (σ := nb t (eS 0 0 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D none))
    (msz_nb_le _ _ _ _ _ ht (by rtac) (by rtac) (by rtac) hso) (σ' := nb t (eS 0 0 D.capJ 0 0 0 1 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D none))
    (by nbsimp) (by decide)
  exact c1.seq (c2.seq c3)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_failIP (π : D.Pairing) : LS.Run failIP (nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π)) (failSt D t) 50 (Nat.size (VR D.M n)) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hcapL := capL_le_VR D
  have hpaπ := hpa π
  have c1 : LS.Run (.assign (SB (L 2)) (ec 0)) (nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π)) (nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE0 D)) 10 (Nat.size (VR D.M n)) := by
    unfold stE stE0
    exact LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (SB (L 2)) (ec 0) (by nbtac) (by nbsimp) (by decide)
  have c2 : LS.Run (.assign (SB (X 4)) (ec 0)) (nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE0 D)) (nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D none)) 10 (Nat.size (VR D.M n)) := by
    unfold stE0 stOut
    exact LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (SB (X 4)) (ec 0) (by nbtac) (by nbsimp) (by decide)
  exact c1.seq (c2.seq (run_failLP D t ht))

/-- Clearing the loop cap before the output. -/
theorem run_q3 (π : D.Pairing) : LS.Run (.assign (QB 3) (ec 0)) (nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D (some π))) (nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D (some π))) 10 (Nat.size (VR D.M n)) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hcapL := capL_le_VR D
  have hso := (msz_stOut D (some π)).trans (Nat.size_le_size hVU)
  exact LS.Run.assignTo (S := 10) (W := Nat.size (VR D.M n)) (QB 3) (ec 0)
    (msz_nb_le _ _ _ _ _ ht (by rtac) (by rtac) (by rtac) hso) (by nbsimp) (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem msz_preRP : msz (preRP D t) ≤ Nat.size (VR D.M n) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hcapL := capL_le_VR D
  unfold preRP stE0; nbtac

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem msz_sPaP (π : D.Pairing) : msz (nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE0 D)) ≤ Nat.size (VR D.M n) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hcapL := capL_le_VR D
  have hpaπ := hpa π
  unfold stE0; nbtac

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem msz_sEP (π : D.Pairing) (T : ℕ) (hT : T ≤ 1) : msz (nb t (eS 0 1 D.capJ D.capL 0 0 0 T) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π)) ≤ Nat.size (VR D.M n) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hcapL := capL_le_VR D
  have hpaπ := hpa π
  unfold stE; nbtac

end Runs

/-! ### One FB run -/

section Impl

variable {n : ℕ} (D : DegSeq n) (t : Fin 14 → ℕ)

theorem chkLP_mc : chkLP.mc ≤ 5 := by decide
theorem failIP_mc : failIP.mc ≤ 5 := by decide
theorem failLP_mc : failLP.mc ≤ 5 := by decide

/-- The base widths of the renamed pairing and loop. -/
def bPP (k b₀ : ℕ) : ℕ := max b₀ (mszOut PB (nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (D.M) (D.M + 1) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE0 D)))
def bSP (k b₀ : ℕ) : ℕ := max b₀ (mszOut SB (nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE0 D)))

/-- The run's exits: back to the pre-run state, or the output `H π`. -/
def runOutP (H : D.Pairing → ℕ) (o : Option D.Pairing) : Fin NB → ℕ := Option.elim o (failSt D t) (fun π => okSt D t (H π))

/-- The cost bound of the switching loop and what follows it. -/
noncomputable def KinF (k b₀ e So Co nnO : ℕ) : ℝ≥0∞ :=
  (detK k b₀ 10 (Nat.size (VR D.M n)) 5 clrT.nnm : ℝ≥0∞) +
    (2 * ((KloopP k (bSP D t k b₀) D.M n e : ℝ≥0∞) + KloopP k (bSP D t k b₀) D.M n e + KloopP k (bSP D t k b₀) D.M n e) +
      KloopP k (bSP D t k b₀) D.M n e) * (2 + 1) +
    ((detK k b₀ (10 + So) (Nat.size (VR D.M n)) Co nnO : ℝ≥0∞) + (detK k b₀ 30 (Nat.size (VR D.M n)) 5 failLP.nnm : ℝ≥0∞) +
      (Kcond k b₀ (ev (SB (X 21)) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞))

/-- The cost bound of one run. -/
noncomputable def KrunP (k b₀ e So Co nnO : ℕ) : ℝ≥0∞ :=
  (detK k b₀ 20 (Nat.size (VR D.M n)) 5 cpIn.nnm : ℝ≥0∞) + (KPair k (bPP D t k b₀) D.M +
    ((detK k b₀ 40 (Nat.size (VR D.M n)) 5 cpOut.nnm : ℝ≥0∞) + ((detK k b₀ (1000 * (D.M + n + 1) ^ 4 + 240) (Nat.size (VR D.M n)) 5 chkLP.nnm : ℝ≥0∞) +
      (KinF D t k b₀ e So Co nnO + (detK k b₀ 50 (Nat.size (VR D.M n)) 5 failIP.nnm : ℝ≥0∞) +
        (Kcond k b₀ (ev (QB 7) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞)))))

open Classical in
/-- The initial test computes FB's initial condition. -/
theorem tstP_eq (π : D.Pairing) : (decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n / 2 ≤ D.capL)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat) = (D.fbpSystem.initial (D.fbpSystem.stratum π)).toNat := by
  have e1 : OWD D = arr (n + 1) D.ownN D.M := rfl
  rw [e1]
  by_cases h2 : BADo D.M (arr (D.M + 1) (D.pext π) D.M) (arr (n + 1) D.ownN D.M) n = 0
  · have hst := (fbp_strat_iff D π _ _).1 ⟨rfl, h2, rfl⟩
    rw [hst]
    show _ = (decide (_ ≤ D.capL ∧ _ ≤ D.capJ)).toNat
    by_cases h1 : LCo D.M (arr (D.M + 1) (D.pext π) D.M) (arr (n + 1) D.ownN D.M) n / 2 ≤ D.capL <;>
      by_cases h3 : DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (arr (n + 1) D.ownN D.M) n ≤ D.capJ <;> simp [h1, h2, h3]
  · have hst : D.fbpSystem.stratum π = none := by
      rcases h : D.fbpSystem.stratum π with _ | ⟨l, j⟩
      · rfl
      · exact absurd ((fbp_strat_iff D π l j).2 h).2.1 h2
    rw [hst]
    show _ = (false : Bool).toNat
    simp [h2]

variable (ht : msz t ≤ Nat.size (VR D.M n))
include ht

open Classical in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- After the initial test passed: the switching loop, then the output or a reset. -/
theorem impl_innerRSP (outL : LS NB) (H : D.Pairing → ℕ) (So Co : ℕ) (hoc : (outLP outL).mc ≤ Co)
    (hout : ∀ π, LS.Run outL (nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D (some π))) (okSt D t (H π)) So (Nat.size (VR D.M n)))
    (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) (π : D.Pairing) (hI : fbpInv D π) :
    Impl ((innerRSP outL).den k b₀ (nb t (eS 0 1 D.capJ D.capL 0 0 0 (1)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π))) (Rand.iter π D.fbpSystem.body)
      (runOutP D t H) (KinF D t k b₀ e So Co (outLP outL).nnm) e := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hcapL := capL_le_VR D
  have hσo : ∀ o, msz (nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D o)) ≤ Nat.size (VR D.M n) := fun o =>
    msz_nb_le _ _ _ _ _ ht (by rtac) (by rtac) (by rtac) ((msz_stOut D o).trans (Nat.size_le_size hVU))
  -- the output or the reset
  have hpost : ∀ o : Option D.Pairing, Impl ((RS.ite (ev (SB (X 21))) (.det (outLP outL)) (.det failLP)).den k b₀
      (nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D o))) (Rand.pure o) (runOutP D t H)
      ((detK k b₀ (10 + So) (Nat.size (VR D.M n)) Co (outLP outL).nnm : ℝ≥0∞) + (detK k b₀ 30 (Nat.size (VR D.M n)) 5 failLP.nnm : ℝ≥0∞) +
        (Kcond k b₀ (ev (SB (X 21)) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞)) e := by
    intro o
    have hc := cond_cost_le k b₀ (ev (SB (X 21)) : RM.LE NB) (ev_mc' _) (hσo o)
    rcases o with _ | π'
    · have hd := Impl.det_run (e := e) (run_failLP D t ht) 5 failLP_mc (hσo none) k b₀ (x := none) (F := runOutP D t H) rfl
      refine (Impl.ite_neg (c := ev (SB (X 21))) (p := .det (outLP outL)) (q := .det failLP) (σ := nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D none))
        (by simp [stOut]) hd (K' := (Kcond k b₀ (ev (SB (X 21)) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞)) (by exact_mod_cast hc)).mono ?_
      gcongr; exact le_add_self
    · have hd := Impl.det_run (e := e) ((run_q3 D t ht π').seq (hout π')) Co hoc (hσo (some π')) k b₀ (x := some π') (F := runOutP D t H) rfl
      refine (Impl.ite_pos (c := ev (SB (X 21))) (p := .det (outLP outL)) (q := .det failLP) (σ := nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D (some π')))
        (by simp [stOut]) hd (K' := (Kcond k b₀ (ev (SB (X 21)) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞)) (by exact_mod_cast hc)).mono ?_
      gcongr; exact le_self_add
  -- the loop
  have hloop0 := impl_innerP D k (bSP D t k b₀) he π hI
  have hloop := Impl.liftSB (t := t) (x := eS 0 1 D.capJ D.capL 0 0 0 (0)) (a := sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (p := dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (s := stE D π) k b₀
    (RS.loop (ev (X 4)) stepPRS) (by
      rw [mszOut_SB_nb t _ _ _ (stE D π) (stE0 D)]
      exact hloop0)
  have hlp := Impl.bind hloop (k₂ := fun o => Rand.pure o) (fun o _ => hpost o)
  have hlp' := Impl.of_bind_pure (g := id) (show Impl _ (Rand.bind (Rand.iter π D.fbpSystem.body) fun b => Rand.pure (id b)) _ _ _ from hlp)
  -- the clearing
  have hσ1 : msz (nb t (eS 0 1 D.capJ D.capL 0 0 0 (1)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π)) ≤ Nat.size (VR D.M n) := by
    have hpaπ := hpa π
    unfold stE; nbtac
  have hclr := run_clrTP D t ht π
  have hpt := Impl.pt_bind (k := (RS.seq ((RS.loop (ev (X 4)) stepPRS).rename SB) (RS.ite (ev (SB (X 21))) (.det (outLP outL)) (.det failLP))).den k b₀)
    (RS.det_point k b₀ clrT _) (RS.cost_det_run hclr 5 clrT_mc hσ1 k b₀) (by rw [hclr.exec]; exact hlp')
  refine (show Impl ((innerRSP outL).den k b₀ _) _ _ _ _ from hpt).mono ?_
  unfold KinF
  rw [add_comm]
  exact (add_assoc _ _ _).symm.le


open Classical in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **One FB run on the machine.** -/
theorem impl_runP (hM : Even D.M) (outL : LS NB) (H : D.Pairing → ℕ) (So Co : ℕ) (hoc : (outLP outL).mc ≤ Co)
    (hout : ∀ π, LS.Run outL (nb t (eS 0 1 D.capJ 0 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D (some π))) (okSt D t (H π)) So (Nat.size (VR D.M n)))
    (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) :
    Impl ((runRSP outL).den k b₀ (preRP D t)) D.fbpSystem.run (runOutP D t H) (KrunP D t k b₀ e So Co (outLP outL).nnm) e := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hcapL := capL_le_VR D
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
      Impl ((RS.seq (.det cpOut) (.seq (.det chkLP) (.ite (ev (QB 7)) (innerRSP outL) (.det failIP)))).den k b₀
        (nb t (eS 0 1 D.capJ D.capL 0 0 0 (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE0 D)))
        (if D.fbpSystem.initial (D.fbpSystem.stratum π) then Rand.iter π D.fbpSystem.body else Rand.pure none)
        (runOutP D t H)
        ((KinF D t k b₀ e So Co (outLP outL).nnm + (detK k b₀ 50 (Nat.size (VR D.M n)) 5 failIP.nnm : ℝ≥0∞) +
          (Kcond k b₀ (ev (QB 7) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞) +
          (detK k b₀ (1000 * (D.M + n + 1) ^ 4 + 240) (Nat.size (VR D.M n)) 5 chkLP.nnm : ℝ≥0∞)) +
          (detK k b₀ 40 (Nat.size (VR D.M n)) 5 cpOut.nnm : ℝ≥0∞)) e := by
    intro π hπd
    have hπ : π ∈ D.pairings := by
      rw [uniform_dist _ hs] at hπd; by_contra h; exact hπd (by simp [h])
    have hpaπ := hpa π
    have hlc : LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.M := Nat.count_le _
    have hbad : BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ n * n := Nat.count_le _
    have hdbl : DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ n * n := Nat.count_le _
    have hσ1 := msz_sEP D t ht π 0 (Nat.zero_le _)
    have hσ2 := msz_sPaP D t ht π
    have htst := tstP_eq D π
    have hchk := run_chkLP D t ht π
    generalize hTd : (decide (LCo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n / 2 ≤ D.capL)).toNat * ((decide (BADo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n = 0)).toNat * (decide (DBLo D.M (arr (D.M + 1) (D.pext π) D.M) (OWD D) n ≤ D.capJ)).toNat) = T at hchk htst
    have hT1 : T ≤ 1 := by rw [htst]; exact Bool.toNat_le _
    have hσT := msz_sEP D t ht π T hT1
    have hc := cond_cost_le k b₀ (ev (QB 7) : RM.LE NB) (ev_mc' _) hσT
    have hite : Impl ((RS.ite (ev (QB 7)) (innerRSP outL) (.det failIP)).den k b₀ (nb t (eS 0 1 D.capJ D.capL 0 0 0 T) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π)))
        (if D.fbpSystem.initial (D.fbpSystem.stratum π) then Rand.iter π D.fbpSystem.body else Rand.pure none)
        (runOutP D t H) (KinF D t k b₀ e So Co (outLP outL).nnm + (detK k b₀ 50 (Nat.size (VR D.M n)) 5 failIP.nnm : ℝ≥0∞) +
          (Kcond k b₀ (ev (QB 7) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞)) e := by
      by_cases hin : D.fbpSystem.initial (D.fbpSystem.stratum π) = true
      · rw [if_pos hin]
        have hI : fbpInv D π := by
          refine ⟨hπ, ?_⟩
          rcases hst : D.fbpSystem.stratum π with _ | ⟨l, j⟩
          · rw [hst] at hin
            have h0 : D.fbpSystem.initial none = false := rfl
            rw [h0] at hin; exact absurd hin (by simp)
          · rw [hst] at hin
            have hin' : decide (l ≤ D.capL ∧ j ≤ D.capJ) = true := hin
            simp only [decide_eq_true_eq] at hin'
            exact mem_fbp_strata D hin'.1 hin'.2
        have hT : T = 1 := by rw [htst, hin]; rfl
        subst hT
        have hin' := impl_innerRSP D t ht outL H So Co hoc hout k b₀ he π hI
        refine (Impl.ite_pos (c := ev (QB 7)) (p := innerRSP outL) (q := .det failIP)
          (σ := nb t (eS 0 1 D.capJ D.capL 0 0 0 1) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π))
          (by rw [ev_eval, nb_QB, eS_7]; decide) hin'
          (K' := (Kcond k b₀ (ev (QB 7) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞)) (by exact_mod_cast hc)).mono ?_
        gcongr; exact le_self_add
      · rw [if_neg hin]
        have hT : T = 0 := by rw [htst]; simp only [Bool.not_eq_true] at hin; rw [hin]; rfl
        subst hT
        have hσ0 := hσT
        have hd := Impl.det_run (e := e) (run_failIP D t ht π) 5 failIP_mc hσ0 k b₀ (x := none) (F := runOutP D t H) rfl
        refine (Impl.ite_neg (c := ev (QB 7)) (p := innerRSP outL) (q := .det failIP)
          (σ := nb t (eS 0 1 D.capJ D.capL 0 0 0 0) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (stE D π))
          (by rw [ev_eval, nb_QB, eS_7]) hd
          (K' := (Kcond k b₀ (ev (QB 7) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞)) (by exact_mod_cast hc)).mono ?_
        gcongr; exact le_add_self
    have hpt1 := Impl.pt_bind (k := (RS.ite (ev (QB 7)) (innerRSP outL) (.det failIP)).den k b₀)
      (RS.det_point k b₀ chkLP _) (RS.cost_det_run hchk 5 chkLP_mc hσ1 k b₀) (by rw [hchk.exec]; exact hite)
    have hcp := run_cpOutP D t ht π
    exact Impl.pt_bind (k := (RS.seq (.det chkLP) (.ite (ev (QB 7)) (innerRSP outL) (.det failIP))).den k b₀)
      (RS.det_point k b₀ cpOut _) (RS.cost_det_run hcp 5 cpOut_mc hσ2 k b₀) (by rw [hcp.exec]; exact hpt1)
  -- the pairing
  have hpair := Impl.liftPB (t := t) (x := eS 0 1 D.capJ D.capL 0 0 0 (0)) (a := sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (p := dS (D.M) (D.M + 1) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0) (s := stE0 D) k b₀ pairRS
    (pair_impl D hM k (bPP D t k b₀) he)
  have hb := Impl.bind hpair hrest
  have hσ3 := msz_preRP D t ht
  have hci := run_cpInP D t ht
  have hpt := Impl.pt_bind (k := (RS.seq (pairRS.rename PB) (.seq (.det cpOut) (.seq (.det chkLP)
      (.ite (ev (QB 7)) (innerRSP outL) (.det failIP))))).den k b₀)
    (RS.det_point k b₀ cpIn _) (RS.cost_det_run hci 5 cpIn_mc hσ3 k b₀) (by rw [hci.exec]; exact hb)
  refine (show Impl ((runRSP outL).den k b₀ (preRP D t)) _ _ _ _ from hpt).mono (le_of_eq ?_)
  unfold KrunP
  ring


end Impl

end

end FullParams

end RegularSampling
