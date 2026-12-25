/-
  M5, switching samplers (FB′): the hand-off part — the setup (FB's setup, then the loop cap `L₀`), one FB′ run
  writing `fill(graphOf π)` on success or the failure flag otherwise, and FB's clearing into the node's exit state.
-/
import RegularSampling.Full.FBpRun
import RegularSampling.Full.FBPart

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-! ### A positive output probability needs pairings -/

section Sigma

open Classical in
/-- With no states, no stratum is ever visited. -/
theorem sigma_zero_of_card {X ζ τ : Type} (S : SwitchSystem X ζ τ) (h : S.states.card = 0) (t' : τ) :
    S.sigma t' = 0 := by
  induction hk : S.rankBound - S.rank t' using Nat.strong_induction_on generalizing t' with
  | _ k ih =>
    rw [SwitchSystem.sigma]
    simp only [h, Nat.cast_zero, div_zero, ite_self, zero_add]
    refine Finset.sum_eq_zero fun t _ => ?_
    have ht := t.2
    simp only [Finset.mem_filter] at ht
    have hle : S.rank t.1 ≤ S.rankBound := Finset.le_sup ht.1
    rw [ih (S.rankBound - S.rank t.1) (by omega) t.1 rfl, zero_mul, zero_div]

/-- **FB′ outputs with positive probability only for an even number of points.** -/
theorem even_M_of_cFBp {n : ℕ} (D : DegSeq n) (h : D.cFBp ≠ 0) : Even D.M := by
  by_contra hM
  apply h
  have hc : D.fbpSystem.states.card = 0 := by
    show D.pairings.card = 0
    rw [D.pairings_eq_empty hM, Finset.card_empty]
  unfold DegSeq.cFBp
  rw [sigma_zero_of_card _ hc, zero_mul]

end Sigma

/-! ### The setup -/

/-- The loop cap `L₀ = ⌈4λ₁⌉ + log m` from the stored data: `(2M₂ + M − 2)/(M − 1) + (J − (M₂² + M² − 1)/M²)`. -/
def capLE : RM.LE NB :=
  eadd (ediv (esub (eadd (emul (ec 2) (ev (SB (X 32)))) (ev (SB (L 0)))) (ec 2)) (esub (ev (SB (L 0))) (ec 1)))
    (esub (ev (QB 2)) (ediv (esub (eadd (emul (ev (SB (X 32))) (ev (SB (X 32)))) (emul (ev (SB (L 0))) (ev (SB (L 0)))))
      (ec 1)) (emul (ev (SB (L 0))) (ev (SB (L 0))))))

/-- **The hand-off setup**: FB's setup, then the loop cap. -/
def setupNP : LS NB := .seq setupN (.assign (QB 3) capLE)

theorem setupNP_mc : setupNP.mc ≤ 5 := by decide

theorem capL_formula {n : ℕ} (D : DegSeq n) :
    (2 * D.M2 + D.M - 2) / (D.M - 1) + (D.capJ - (D.M2 * D.M2 + D.M * D.M - 1) / (D.M * D.M)) = D.capL := by
  have h : D.capJ = (D.M2 * D.M2 + D.M * D.M - 1) / (D.M * D.M) + D.logm := by
    unfold DegSeq.capJ; rw [pow_two, pow_two]
  rw [h, Nat.add_sub_cancel_left]
  rfl

section Setup

variable {n : ℕ} (v : RegNode n) (d c : ℕ) (hdn : d ≤ n) (hc : c ≤ 1)
include hdn hc

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem run_setupNP : LS.Run setupNP (clsNB v d c) (preRP (resDS d v) (tN v d c)) (300 * (n + 1) * (n + 1) + 2900 + 100)
    (Nat.size (VR (resDS d v).M n)) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts (resDS d v)
  have hcapL := capL_le_VR (resDS d v)
  have ht := msz_tN (resDS d v) v d c hdn hc
  have h1 := run_setupN v d c hdn hc
  have hv : capLE.eval (preR (resDS d v) (tN v d c)) = (resDS d v).capL := by
    rw [← capL_formula]
    unfold capLE preR stE0
    nbsimp
  have h2 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (QB 3) capLE
    (σ := preR (resDS d v) (tN v d c)) (σ' := preRP (resDS d v) (tN v d c)) (msz_preR (resDS d v) (tN v d c) ht)
    (by rw [hv]; unfold preR preRP; nbsimp) (by decide)
  exact h1.seq h2

end Setup

/-- The classified state of a hand-off node (type code 3). -/
def clsNBh {n : ℕ} (v : RegNode n) (d c : ℕ) : Fin NB → ℕ :=
  nb (tN v d c) (eS 3 0 0 0 0 0 0 0) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) uZ

/-- The hand-off setup from the classified state. -/
def setupNH : LS NB := .seq (.assign (QB 0) (ec 2)) setupNP

theorem setupNH_mc : setupNH.mc ≤ 5 := by decide

section SetupH

variable {n : ℕ} (v : RegNode n) (d c : ℕ) (hdn : d ≤ n) (hc : c ≤ 1)
include hdn hc

theorem msz_clsNBh : msz (clsNBh v d c) ≤ Nat.size (VR (resDS d v).M n) := by
  have ht := msz_tN (resDS d v) v d c hdn hc
  obtain ⟨hm, -⟩ := run_facts (resDS d v)
  unfold clsNBh
  refine msz_nb_le _ _ _ _ _ ht ?_ (by rtac') (by rtac') (by utac')
  apply msz_eS_le; simp only [List.forall_mem_cons]
  refine ⟨by omega, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, by simp⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem run_setupNH : LS.Run setupNH (clsNBh v d c) (preRP (resDS d v) (tN v d c))
    (10 + (300 * (n + 1) * (n + 1) + 2900 + 100)) (Nat.size (VR (resDS d v).M n)) := by
  have h1 := LS.Run.assignTo (S := 10) (W := Nat.size (VR (resDS d v).M n)) (QB 0) (ec 2)
    (σ := clsNBh v d c) (σ' := clsNB v d c) (msz_clsNBh v d c hdn hc) (by unfold clsNBh clsNB; nbsimp) (by decide)
  exact h1.seq (run_setupNP v d c hdn hc)

end SetupH

/-! ### The part -/

/-- **The hand-off part**: setup, one FB′ run, clearing. -/
def hoPart : RS NB := .seq (.det setupNH) (.seq (runRSP outL) (.det finalClr))

section PartImpl

variable {n : ℕ} (v : RegNode n) (d c : ℕ)

/-- The hand-off part's cost bound. -/
noncomputable def KpartP (k b₀ e : ℕ) : ℝ≥0∞ :=
  KrunP (resDS d v) (tN v d c) k b₀ e
      (2000 + n * (1000 + n * (1000 + (resDS d v).M * (36 * (resDS d v).M + 200) + 6) + 6)) 5 (outLP outL).nnm +
    (detK k b₀ 1500 (Nat.size (VR (resDS d v).M n)) 5 finalClr.nnm : ℝ≥0∞) +
    (detK k b₀ (10 + (300 * (n + 1) * (n + 1) + 2900 + 100)) (Nat.size (VR (resDS d v).M n)) 5 setupNH.nnm : ℝ≥0∞)

theorem outLP_mc : (outLP outL).mc ≤ 5 := by decide

variable (hdn : d ≤ n) (hc : c ≤ 1)
include hdn hc

set_option maxHeartbeats 4000000 in
/-- **The hand-off part implements one FB′ run**, from the classified state. -/
theorem impl_hoNB (hM : Even (resDS d v).M) (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) :
    Impl (hoPart.den k b₀ (clsNBh v d c))
      (Rand.bind (Rand.map (Option.map v.fill) (resDS d v).fbpGraph) fun o =>
        Rand.pure (Sum.inr o : RegNode n ⊕ Option (Fin n → Fin n → Bool)))
      (Sum.elim (nodeNB (n := n) d c) (exitNB d c)) (KpartP v d c k b₀ e) e := by
  have ht := msz_tN (resDS d v) v d c hdn hc
  have hr := impl_runP (resDS d v) (tN v d c) ht hM outL (fun π => encA (v.fill ((resDS d v).graphOf π))) _ 5 outLP_mc
    (fun π => (run_outL (resDS d v) v π d c hdn hc).congr_out (by simp only [okSt, tN, topR_u4])) k b₀ he
  have h1 : Impl ((runRSP outL).den k b₀ (preRP (resDS d v) (tN v d c))) (resDS d v).fbpGraph
      (fun o => Option.elim o (failSt (resDS d v) (tN v d c)) (fun G => okSt (resDS d v) (tN v d c) (encA (v.fill G))))
      (KrunP (resDS d v) (tN v d c) k b₀ e
        (2000 + n * (1000 + n * (1000 + (resDS d v).M * (36 * (resDS d v).M + 200) + 6) + 6)) 5 (outLP outL).nnm) e := by
    refine Impl.to_bind_pure (g := Option.map (resDS d v).graphOf) (Impl.congr_F hr ?_)
    intro o; rcases o with _ | π <;> rfl
  have h2 : Impl ((runRSP outL).den k b₀ (preRP (resDS d v) (tN v d c)))
      (Rand.map (Option.map v.fill) (resDS d v).fbpGraph) (outEx (resDS d v) v d c)
      (KrunP (resDS d v) (tN v d c) k b₀ e
        (2000 + n * (1000 + n * (1000 + (resDS d v).M * (36 * (resDS d v).M + 200) + 6) + 6)) 5 (outLP outL).nnm) e := by
    refine Impl.to_bind_pure (g := Option.map v.fill) (Impl.congr_F h1 ?_)
    intro o; rcases o with _ | G <;> rfl
  have hb := Impl.bind h2 (k₁ := (RS.det finalClr).den k b₀)
    (k₂ := fun o => Rand.pure (Sum.inr o : RegNode n ⊕ Option (Fin n → Fin n → Bool)))
    (G' := Sum.elim (nodeNB (n := n) d c) (exitNB d c))
    (fun o _ => Impl.det_run (e := e) (finalClr_outEx (resDS d v) v d c hdn hc o) 5 finalClr_mc
      (msz_outEx (resDS d v) v d c hdn hc o) k b₀ (x := Sum.inr o) rfl)
  have hs := run_setupNH v d c hdn hc
  have hσ := msz_clsNBh v d c hdn hc
  have hpt := Impl.pt_bind (k := (RS.seq (runRSP outL) (.det finalClr)).den k b₀)
    (RS.det_point k b₀ setupNH _) (RS.cost_det_run hs 5 setupNH_mc hσ k b₀) (by rw [hs.exec]; exact hb)
  exact hpt

end PartImpl

end

end FullParams

end RegularSampling
