/-
  M5, switching samplers: FB until success on the machine.

  The outer loop repeats one FB run (`impl_run`, with the output program `outL`) until it succeeds; it implements
  `Rand.loop` of the run mapped to filled graphs (`impl_outer`).
-/
import RegularSampling.Full.FBOut

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-! ### Facts -/

theorem DegSeq.even_M_of_graphs {n : ℕ} (D : DegSeq n) (h : D.graphs.Nonempty) : Even D.M := by
  by_contra hM
  obtain ⟨H, hH⟩ := h
  have := D.card_final_graphOf H hH
  rw [D.pairings_eq_empty hM] at this
  simp only [Finset.filter_empty, Finset.card_empty] at this
  exact (Finset.prod_ne_zero_iff.2 fun j _ => Nat.factorial_ne_zero _) this.symm

theorem cost_iter_ge {σ α : Type} (e : ℕ) (s : σ) (f : σ → Rand (σ ⊕ α)) : (f s).cost e ≤ (Rand.iter s f).cost e := by
  rw [cost_iter]
  refine le_trans ?_ (le_iSup _ 1)
  simp [iterCostAux]

theorem cost_bind_ge {α β : Type} (e : ℕ) (p : Rand α) (k : α → Rand β) : p.cost e ≤ (Rand.bind p k).cost e := by
  rw [cost_bind]; exact le_self_add

theorem one_le_cost_uniform {α : Type} (e : ℕ) (s : Finset α) : 1 ≤ (Rand.uniform s).cost e := by
  unfold Rand.uniform Rand.loop
  refine le_trans ?_ (cost_iter_ge e () _)
  refine le_trans ?_ (cost_bind_ge e _ _)
  refine le_trans ?_ (cost_bind_ge e _ _)
  rw [cost_work]
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)

theorem one_le_cost_run {n : ℕ} (D : DegSeq n) (hs : D.pairings.Nonempty) (e : ℕ) : 1 ≤ D.fbSystem.run.cost e := by
  rw [SwitchSystem.run_eq _ hs]
  exact (one_le_cost_uniform e _).trans (cost_bind_ge e _ _)

theorem Impl.congr_F {α β : Type} {e : ℕ} {p : Rand α} {q : Rand β} {F F' : β → α} {K : ℝ≥0∞} (h : Impl p q F K e)
    (hF : ∀ b, F b = F' b) : Impl p q F' K e := by
  have : F = F' := funext hF
  rwa [this] at h

/-- The body of `Rand.loop`. -/
def loopB {α : Type} (p : Rand (Option α)) (_ : Unit) : Rand (Unit ⊕ α) :=
  Rand.bind p fun o => Rand.pure (match o with | none => .inl () | some a => .inr a)

theorem loop_eq {α : Type} (p : Rand (Option α)) : Rand.loop p = Rand.iter () (loopB p) := rfl

/-! ### The outer loop -/

section Outer

variable {n : ℕ} (D : DegSeq n) (v : RegNode n) (d c : ℕ)

/-- The state with the node's registers. -/
abbrev tN : Fin 14 → ℕ := topR n d (encE v.E) (encA v.A) 0 1 1 c 0 0 0 0 0 0

/-- The outer loop's exits: the output graph, or (never reached) no graph. -/
def outEx : Option (Fin n → Fin n → Bool) → Fin NB → ℕ
  | some H => okSt D (tN v d c) (encA H)
  | none => nb (tN v d c) (eS 0 0 D.capJ 0 0 0 1 0) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
      (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D none)

/-- Reading back the output. -/
def dOutEx (σ : Fin NB → ℕ) : Option (Fin n → Fin n → Bool) := if σ (QB 6) = 1 then none else some (decA n (σ (TB 4)))

theorem dOutEx_outEx (o : Option (Fin n → Fin n → Bool)) : dOutEx (outEx D v d c o) = o := by
  rcases o with _ | H
  · simp [dOutEx, outEx]
  · simp [dOutEx, outEx, okSt, decA_encA]

/-- The abstract run mapped to filled graphs. -/
def pAbs : Rand (Option (Option (Fin n → Fin n → Bool))) :=
  Rand.map (fun o => o.map v.fill |>.map some) D.fbGraph

/-- The outer loop's cost bound. -/
noncomputable def Kouter (k b₀ e : ℕ) : ℝ≥0∞ :=
  2 * (Krun D (tN v d c) k b₀ e (2000 + n * (1000 + n * (1000 + D.M * (36 * D.M + 200) + 6) + 6)) 5 outL.nnm +
    (Kcond k b₀ (ev (QB 1) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞) +
    (Kcond k b₀ (ev (QB 1) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞) +
    (Kcond k b₀ (ev (QB 1) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞)) +
    (Kcond k b₀ (ev (QB 1) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞)

theorem outL_mc : outL.mc ≤ 5 := by decide

variable (hdn : d ≤ n) (hc : c ≤ 1)
include hdn hc

theorem msz_tN : msz (tN v d c) ≤ Nat.size (VR D.M n) := by
  have hVS := VS_le_VR D.M n
  have hS : ∀ {k : ℕ}, k ≤ n * n → 2 ^ k ≤ VR D.M n := fun hk =>
    ((Nat.pow_le_pow_right (by norm_num) hk).trans (le_VS le_rfl (by nlinarith [cube_ge n]))).trans hVS
  obtain ⟨hm, -⟩ := run_facts D
  have hE1 : encE v.E ≤ VR D.M n := (encE_lt v.E).le.trans ((Nat.pow_le_pow_right (by norm_num) (by nlinarith)).trans (hS le_rfl))
  have hA1 : encA v.A ≤ VR D.M n := (encA_lt v.A).le.trans (hS le_rfl)
  have hn1 : n ≤ VR D.M n := by omega
  have hd1 : d ≤ VR D.M n := by omega
  have hc1 : c ≤ VR D.M n := by omega
  unfold tN; rtac'

theorem msz_outEx (o : Option (Fin n → Fin n → Bool)) : msz (outEx D v d c o) ≤ Nat.size (VR D.M n) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have ht := msz_tN D v d c hdn hc
  have hso := (msz_stOut D none).trans (Nat.size_le_size hVU)
  rcases o with _ | H
  · exact msz_nb_le _ _ _ _ _ ht (by rtac') (by rtac') (by rtac') hso
  · have hVS := VS_le_VR D.M n
    have hS : encA H ≤ VR D.M n :=
      ((encA_lt H).le.trans (le_VS le_rfl (by nlinarith [cube_ge n]))).trans hVS
    refine msz_nb_le _ _ _ _ _ ?_ (by rtac') (by rtac') (by rtac') hso
    have hE1 : encE v.E ≤ VR D.M n := (encE_lt v.E).le.trans ((Nat.pow_le_pow_right (by norm_num) (by nlinarith)).trans
      (((Nat.pow_le_pow_right (by norm_num) (le_refl (n * n))).trans (le_VS le_rfl (by nlinarith [cube_ge n]))).trans hVS))
    have hA1 : encA v.A ≤ VR D.M n :=
      ((encA_lt v.A).le.trans (le_VS le_rfl (by nlinarith [cube_ge n]))).trans hVS
    have hn1 : n ≤ VR D.M n := by omega
    have hd1 : d ≤ VR D.M n := by omega
    have hc1 : c ≤ VR D.M n := by omega
    simp only [tN, topR_u4]
    rtac'

open Classical in
set_option maxHeartbeats 4000000 in
/-- **The outer loop implements `Rand.loop` of FB runs.** -/
theorem impl_outer (hM : Even D.M) (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) :
    Impl ((RS.loop (ev (QB 1)) (runRS outL)).den k b₀ (preR D (tN v d c))) (Rand.loop (pAbs D v)) (outEx D v d c)
      (Kouter D v d c k b₀ e) e := by
  have hs : D.pairings.Nonempty := by
    by_contra h
    have hcard := D.card_pairings hM
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.card_empty] at hcard
    have hNpos : 0 < PairDec.npair D.M := by
      obtain ⟨j, hj⟩ := hM; rw [show D.M = 2 * j by omega]
      clear hj
      induction j with
      | zero => simp [PairDec.npair]
      | succ j ih => rw [PairDec.npair_even_succ]; positivity
    omega
  have ht := msz_tN D v d c hdn hc
  have hr := impl_run D (tN v d c) ht hM outL (fun π => encA (v.fill (D.graphOf π))) _ 5 outL_mc
    (fun π => (run_outL D v π d c hdn hc).congr_out (by simp only [okSt, tN, topR_u4])) k b₀ he
  -- the run as graphs, then as the loop's body
  have h1 : Impl ((runRS outL).den k b₀ (preR D (tN v d c))) D.fbGraph
      (fun o => Option.elim o (preR D (tN v d c)) (fun G => okSt D (tN v d c) (encA (v.fill G)))) (Krun D (tN v d c) k b₀ e (2000 + n * (1000 + n * (1000 + D.M * (36 * D.M + 200) + 6) + 6)) 5 outL.nnm) e := by
    refine Impl.to_bind_pure (g := Option.map D.graphOf) (Impl.congr_F hr ?_)
    intro o; rcases o with _ | π <;> rfl
  have h2 : Impl ((runRS outL).den k b₀ (preR D (tN v d c))) (pAbs D v)
      (fun o => Option.elim o (preR D (tN v d c)) (outEx D v d c)) (Krun D (tN v d c) k b₀ e (2000 + n * (1000 + n * (1000 + D.M * (36 * D.M + 200) + 6) + 6)) 5 outL.nnm) e := by
    refine Impl.to_bind_pure (g := fun o => o.map v.fill |>.map some) (Impl.congr_F h1 ?_)
    intro o; rcases o with _ | G <;> rfl
  have h3 : Impl ((runRS outL).den k b₀ (preR D (tN v d c))) (loopB (pAbs D v) ())
      (Sum.elim (fun _ => preR D (tN v d c)) (outEx D v d c)) (Krun D (tN v d c) k b₀ e (2000 + n * (1000 + n * (1000 + D.M * (36 * D.M + 200) + 6) + 6)) 5 outL.nnm) e := by
    refine Impl.to_bind_pure (Impl.congr_F h2 ?_)
    intro o; rcases o with _ | a <;> rfl
  have hpre := msz_preR D (tN v d c) ht
  have hcnd : ∀ σ : Fin NB → ℕ, msz σ ≤ Nat.size (VR D.M n) →
      condC k b₀ (ev (QB 1)) σ + 2 * opc k (bitsE b₀ (ev (QB 1)) σ) ≤ Kcond k b₀ (ev (QB 1) : RM.LE NB) (Nat.size (VR D.M n)) :=
    fun σ h => cond_cost_le k b₀ _ (ev_mc' _) h
  have hF : ∀ x : Unit ⊕ Option (Fin n → Fin n → Bool), msz (Sum.elim (fun _ => preR D (tN v d c)) (outEx D v d c) x) ≤
      Nat.size (VR D.M n) := by
    rintro (u | o)
    · exact hpre
    · exact msz_outEx D v d c hdn hc o
  have hstep := Impl.cond_tail h3 (condC k b₀ (ev (QB 1)))
    (K₀ := (Kcond k b₀ (ev (QB 1) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞))
    (fun x => by exact_mod_cast (Nat.le_add_right _ _).trans (hcnd _ (hF x)))
  have hcost : 1 ≤ (loopB (pAbs D v) ()).cost e := by
    refine le_trans ?_ (cost_bind_ge e _ _)
    refine le_trans ?_ (cost_bind_ge e _ _)
    refine le_trans ?_ (cost_bind_ge e _ _)
    exact one_le_cost_run D hs e
  have hiter := RS.impl_loop_inv (e := e) k b₀ (ev (QB 1)) (runRS outL) (loopB (pAbs D v)) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun _ => preR D (tN v d c)) (outEx D v d c) (fun _ => ()) (fun _ _ => rfl)
    dOutEx (dOutEx_outEx D v d c)
    (fun _ => by simp [preR])
    (fun o => by rcases o with _ | H <;> simp [outEx, okSt])
    _ (Kcond k b₀ (ev (QB 1) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞)
    (Kcond k b₀ (ev (QB 1) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞)
    (fun _ _ => hstep)
    (fun _ _ => by
      have := hcnd _ hpre
      calc (2 * opc k (bitsE b₀ (ev (QB 1)) (preR D (tN v d c))) : ℝ≥0∞)
          = ((2 * opc k (bitsE b₀ (ev (QB 1)) (preR D (tN v d c))) : ℕ) : ℝ≥0∞) := by push_cast; ring
        _ ≤ (Kcond k b₀ (ev (QB 1) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞) * 1 := by
            rw [mul_one]; exact_mod_cast (Nat.le_add_left _ _).trans this
        _ ≤ _ := by gcongr; exact le_add_self)
    (fun o => by
      have := hcnd _ (msz_outEx D v d c hdn hc o)
      calc (2 * opc k (bitsE b₀ (ev (QB 1)) (outEx D v d c o)) : ℝ≥0∞)
          = ((2 * opc k (bitsE b₀ (ev (QB 1)) (outEx D v d c o)) : ℕ) : ℝ≥0∞) := by push_cast; ring
        _ ≤ _ := by exact_mod_cast (Nat.le_add_left _ _).trans this)
    (fun _ _ => hcost) () trivial
  have hw : (condC k b₀ (ev (QB 1)) (preR D (tN v d c)) : ℝ≥0∞) ≤
      (Kcond k b₀ (ev (QB 1) : RM.LE NB) (Nat.size (VR D.M n)) : ℝ≥0∞) := by
    exact_mod_cast (Nat.le_add_right _ _).trans (hcnd _ hpre)
  rw [loop_eq]
  exact Impl.work_left _ hiter hw

end Outer

/-! ### Setup and clearing -/

section Setup

variable {n : ℕ} (v : RegNode n) (d c : ℕ)

/-- The zero step registers. -/
abbrev uZ : Fin NU → ℕ := uS (tS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)

/-- The classified state of an FB-fallback node, on the FB part's registers. -/
def clsNB : Fin NB → ℕ := nb (tN v d c) (eS 2 0 0 0 0 0 0 0) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) uZ

/-- **The setup**: the node's degree data into the step registers, the cap into the extra registers. -/
def setupN : LS NB := .seq (.assign (AB 0) (ev (TB 0))) (.seq (.assign (AB 1) (ev (TB 1))) (.seq (.assign (AB 2) (ev (TB 2))) (.seq (.assign (AB 3) (ev (TB 3))) (.seq (.assign (QB 0) (ec 0)) (.seq (setupL.rename AB) (.seq (.assign (SB (L 0)) (ev (AB 14))) (.seq (.assign (SB (L 1)) (eadd (ev (AB 14)) (ec 1))) (.seq (.assign (SB (L 3)) (ev (AB 12))) (.seq (.assign (SB (L 4)) (ev (AB 13))) (.seq (.assign (SB (L 5)) (ev (AB 0))) (.seq (.assign (SB (X 1)) (emul (emul (ev (AB 14)) (ev (AB 14))) (emul (ev (AB 14)) (ev (AB 14))))) (.seq (.assign (SB (X 4)) (ec 1)) (.seq (.assign (SB (X 32)) (ev (AB 18))) (.seq (.assign (SB (X 33)) (ev (AB 19))) (.seq (.assign (SB (X 34)) (ev (AB 20))) (.seq (.assign (QB 2) (ev (AB 22))) (.seq (.assign (QB 1) (ec 1)) (.seq (.assign (AB 0) (ec 0)) (.seq (.assign (AB 1) (ec 0)) (.seq (.assign (AB 2) (ec 0)) (.seq (.assign (AB 3) (ec 0)) (.seq (.assign (AB 12) (ec 0)) (.seq (.assign (AB 13) (ec 0)) (.seq (.assign (AB 14) (ec 0)) (.seq (.assign (AB 18) (ec 0)) (.seq (.assign (AB 19) (ec 0)) (.seq (.assign (AB 20) (ec 0)) (.seq (.assign (AB 21) (ec 0)) ((.assign (AB 22) (ec 0)))))))))))))))))))))))))))))))

variable (hdn : d ≤ n) (hc : c ≤ 1)
include hdn hc

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem run_setupN : LS.Run setupN (clsNB v d c) (preR (resDS d v) (tN v d c)) (300 * (n + 1) * (n + 1) + 2900)
    (Nat.size (VR (resDS d v).M n)) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts (resDS d v)
  have ht := msz_tN (resDS d v) v d c hdn hc
  have hVS := VS_le_VR (resDS d v).M n
  have hVSR : VS n ≤ VR (resDS d v).M n := hVS
  have hS : ∀ {k : ℕ}, k ≤ n * n → 2 ^ k ≤ VR (resDS d v).M n := fun hk =>
    ((Nat.pow_le_pow_right (by norm_num) hk).trans (le_VS le_rfl (by nlinarith [cube_ge n]))).trans hVS
  have hE1 : encE v.E ≤ VR (resDS d v).M n := (encE_lt v.E).le.trans ((Nat.pow_le_pow_right (by norm_num) (by nlinarith)).trans (hS le_rfl))
  have hA1 : encA v.A ≤ VR (resDS d v).M n := (encA_lt v.A).le.trans (hS le_rfl)
  have hn1 : n ≤ VR (resDS d v).M n := by omega
  have hn2 : n + 1 ≤ VR (resDS d v).M n := by omega
  have hd1 : d ≤ VR (resDS d v).M n := by omega
  have hM1 : (resDS d v).M ≤ VR (resDS d v).M n := by omega
  have hM2' : (resDS d v).M + 1 ≤ VR (resDS d v).M n := by omega
  have hM4' : (resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M) ≤ VR (resDS d v).M n := by
    rw [show (resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M) = (resDS d v).M ^ 4 by ring]; exact hm4
  have hown : arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M ≤ VR (resDS d v).M n := how
  have hR : (resDS d v).R.card ≤ VR (resDS d v).M n := by
    have := (resDS d v).R.card_le_univ; simp only [Fintype.card_fin] at this; omega
  unfold clsNB
  have c1 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (AB 0) (ev (TB 0)) (σ := nb (tN v d c) (eS (2) (0) (0) (0) (0) (0) (0) (0)) (sS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (2) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c2 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (AB 1) (ev (TB 1)) (σ := nb (tN v d c) (eS (2) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (2) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c3 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (AB 2) (ev (TB 2)) (σ := nb (tN v d c) (eS (2) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (2) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c4 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (AB 3) (ev (TB 3)) (σ := nb (tN v d c) (eS (2) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (2) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c5 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (QB 0) (ec 0) (σ := nb (tN v d c) (eS (2) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c6 := (((run_setupL (sbnd_node d v hdn)).mono le_rfl (Nat.size_le_size hVSR)).congr_out (sOut_node d v)).liftAB
    (t := tN v d c) (x := eS (0) (0) (0) (0) (0) (0) (0) (0)) (p := dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (s := uS (tS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0))) ht (by rtac') (by rtac') (by utac')
  have c7 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (SB (L 0)) (ev (AB 14)) (σ := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c8 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (SB (L 1)) (eadd (ev (AB 14)) (ec 1)) (σ := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c9 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (SB (L 3)) (ev (AB 12)) (σ := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c10 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (SB (L 4)) (ev (AB 13)) (σ := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c11 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (SB (L 5)) (ev (AB 0)) (σ := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c12 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (SB (X 1)) (emul (emul (ev (AB 14)) (ev (AB 14))) (emul (ev (AB 14)) (ev (AB 14)))) (σ := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c13 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (SB (X 4)) (ec 1) (σ := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c14 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (SB (X 32)) (ev (AB 18)) (σ := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c15 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (SB (X 33)) (ev (AB 19)) (σ := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c16 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (SB (X 34)) (ev (AB 20)) (σ := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c17 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (QB 2) (ev (AB 22)) (σ := nb (tN v d c) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (0) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c18 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (QB 1) (ec 1) (σ := nb (tN v d c) (eS (0) (0) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c19 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (AB 0) (ec 0) (σ := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (n) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c20 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (AB 1) (ec 0) (σ := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (d) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (0) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c21 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (AB 2) (ec 0) (σ := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (0) (encE v.E) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (0) (0) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c22 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (AB 3) (ec 0) (σ := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (0) (0) (encA v.A) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c23 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (AB 12) (ec 0) (σ := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c24 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (AB 13) (ec 0) (σ := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (n + 1) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c25 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (AB 14) (ec 0) (σ := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c26 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (AB 18) (ec 0) (σ := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c27 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (AB 19) (ec 0) (σ := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).maxDeg) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c28 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (AB 20) (ec 0) (σ := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).sumSq) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c29 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (AB 21) (ec 0) (σ := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).R.card) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c30 := LS.Run.assignTo (S := 100) (W := Nat.size (VR (resDS d v).M n)) (AB 22) (ec 0) (σ := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).capJ) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (tN v d c) (eS (0) (1) ((resDS d v).capJ) (0) (0) (0) (0) (0)) (sS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS ((resDS d v).M) ((resDS d v).M + 1) (0) (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) ((resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M)) (0) (0) (1) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) ((resDS d v).M2) ((resDS d v).maxDeg) ((resDS d v).sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  refine (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9.seq (c10.seq (c11.seq (c12.seq (c13.seq (c14.seq (c15.seq (c16.seq (c17.seq (c18.seq (c19.seq (c20.seq (c21.seq (c22.seq (c23.seq (c24.seq (c25.seq (c26.seq (c27.seq (c28.seq (c29.seq (c30)))))))))))))))))))))))))))))).congr_out ?_ |>.mono (by omega) le_rfl
  unfold preR stE0 OWD
  rw [show (resDS d v).M ^ 4 = (resDS d v).M * (resDS d v).M * ((resDS d v).M * (resDS d v).M) by ring]
  rfl

end Setup

/-! ### Clearing and the whole part -/

section Part

/-- **The final clearing**: the node's sets, the flags and the degree data; the rejection flag from the extras. -/
def finalClr : LS NB := .seq (.assign (TB 2) (ec 0)) (.seq (.assign (TB 3) (ec 0)) (.seq (.assign (TB 5) (ec 0)) (.seq (.assign (TB 6) (ev (QB 6))) (.seq (.assign (QB 6) (ec 0)) (.seq (.assign (QB 2) (ec 0)) (.seq (.assign (SB (L 0)) (ec 0)) (.seq (.assign (SB (L 1)) (ec 0)) (.seq (.assign (SB (L 3)) (ec 0)) (.seq (.assign (SB (L 4)) (ec 0)) (.seq (.assign (SB (L 5)) (ec 0)) (.seq (.assign (SB (X 1)) (ec 0)) (.seq (.assign (SB (X 32)) (ec 0)) (.seq (.assign (SB (X 33)) (ec 0)) ((.assign (SB (X 34)) (ec 0))))))))))))))))

theorem finalClr_mc : finalClr.mc ≤ 5 := by decide
theorem setupN_mc : setupN.mc ≤ 5 := by decide

variable {n : ℕ} (D : DegSeq n) (v : RegNode n) (d c : ℕ)

/-- The node states and the exits, on the FB part's registers. -/
def nodeNB (v' : RegNode n) : Fin NB → ℕ :=
  nb (topR n d (encE v'.E) (encA v'.A) 0 1 1 c 0 0 0 0 0 0) (eS 0 0 0 0 0 0 0 0) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) uZ

def exitNB : Option (Fin n → Fin n → Bool) → Fin NB → ℕ
  | some H => nb (topR n d 0 0 (encA H) 0 0 c 0 0 0 0 0 0) (eS 0 0 0 0 0 0 0 0) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) uZ
  | none => nb (topR n d 0 0 0 0 1 c 0 0 0 0 0 0) (eS 0 0 0 0 0 0 0 0) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) uZ

variable (hdn : d ≤ n) (hc : c ≤ 1)
include hdn hc

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
theorem run_finalClr {ov fv : ℕ} (hov : ov ≤ VR D.M n) (hfv : fv ≤ 1) :
    LS.Run finalClr (nb (topR (n) (d) (encE v.E) (encA v.A) (ov) (1) (1) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (D.capJ) (0) (0) (0) (fv) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D none)) (nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uZ)) 1500 (Nat.size (VR D.M n)) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hVS := VS_le_VR D.M n
  have hS : ∀ {k : ℕ}, k ≤ n * n → 2 ^ k ≤ VR D.M n := fun hk =>
    ((Nat.pow_le_pow_right (by norm_num) hk).trans (le_VS le_rfl (by nlinarith [cube_ge n]))).trans hVS
  have hE1 : encE v.E ≤ VR D.M n := (encE_lt v.E).le.trans ((Nat.pow_le_pow_right (by norm_num) (by nlinarith)).trans (hS le_rfl))
  have hA1 : encA v.A ≤ VR D.M n := (encA_lt v.A).le.trans (hS le_rfl)
  have hn1 : n ≤ VR D.M n := by omega
  have hd1 : d ≤ VR D.M n := by omega
  have hc1 : c ≤ VR D.M n := by omega
  have hfv1 : fv ≤ VR D.M n := by omega
  unfold stOut
  have c1 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (TB 2) (ec 0) (σ := nb (topR (n) (d) (encE v.E) (encA v.A) (ov) (1) (1) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (D.capJ) (0) (0) (0) (fv) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (topR (n) (d) (0) (encA v.A) (ov) (1) (1) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (D.capJ) (0) (0) (0) (fv) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c2 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (TB 3) (ec 0) (σ := nb (topR (n) (d) (0) (encA v.A) (ov) (1) (1) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (D.capJ) (0) (0) (0) (fv) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (topR (n) (d) (0) (0) (ov) (1) (1) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (D.capJ) (0) (0) (0) (fv) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c3 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (TB 5) (ec 0) (σ := nb (topR (n) (d) (0) (0) (ov) (1) (1) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (D.capJ) (0) (0) (0) (fv) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (topR (n) (d) (0) (0) (ov) (0) (1) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (D.capJ) (0) (0) (0) (fv) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c4 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (TB 6) (ev (QB 6)) (σ := nb (topR (n) (d) (0) (0) (ov) (0) (1) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (D.capJ) (0) (0) (0) (fv) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (D.capJ) (0) (0) (0) (fv) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c5 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (QB 6) (ec 0) (σ := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (D.capJ) (0) (0) (0) (fv) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (D.capJ) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c6 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (QB 2) (ec 0) (σ := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (D.capJ) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c7 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (SB (L 0)) (ec 0) (σ := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c8 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (SB (L 1)) (ec 0) (σ := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (D.M + 1) (0) (OWD D) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (OWD D) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c9 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (SB (L 3)) (ec 0) (σ := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (OWD D) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c10 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (SB (L 4)) (ec 0) (σ := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (n + 1) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c11 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (SB (L 5)) (ec 0) (σ := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (n) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c12 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (SB (X 1)) (ec 0) (σ := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (D.M ^ 4) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c13 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (SB (X 32)) (ec 0) (σ := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.M2) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c14 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (SB (X 33)) (ec 0) (σ := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.maxDeg) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  have c15 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (SB (X 34)) (ec 0) (σ := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (D.sumSq) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbtac')
    (σ' := nb (topR (n) (d) (0) (0) (ov) (0) (fv) (c) (0) (0) (0) (0) (0) (0)) (eS (0) (0) (0) (0) (0) (0) (0) (0)) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)) (xS (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) (0)))) (by nbsimp') (by decide)
  exact c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9.seq (c10.seq (c11.seq (c12.seq (c13.seq (c14.seq (c15))))))))))))))

theorem finalClr_outEx (o : Option (Fin n → Fin n → Bool)) :
    LS.Run finalClr (outEx D v d c o) (exitNB d c o) 1500 (Nat.size (VR D.M n)) := by
  have hVS := VS_le_VR D.M n
  rcases o with _ | H
  · exact run_finalClr D v d c hdn hc (Nat.zero_le _) le_rfl
  · have hH : encA H ≤ VR D.M n := ((encA_lt H).le.trans (le_VS le_rfl (by nlinarith [cube_ge n]))).trans hVS
    have := run_finalClr D v d c hdn hc hH (Nat.zero_le 1)
    simp only [outEx, okSt, tN, topR_u4]
    exact this

end Part

/-- **The FB-fallback part** on its registers. -/
def fbPart : RS NB := .seq (.det setupN) (.seq (RS.loop (ev (QB 1)) (runRS outL)) (.det finalClr))

section PartImpl

variable {n : ℕ} (v : RegNode n) (d c : ℕ)

/-- The FB part's cost bound. -/
noncomputable def Kpart (k b₀ e : ℕ) : ℝ≥0∞ :=
  Kouter (resDS d v) v d c k b₀ e + (detK k b₀ 1500 (Nat.size (VR (resDS d v).M n)) 5 finalClr.nnm : ℝ≥0∞) +
    (detK k b₀ (300 * (n + 1) * (n + 1) + 2900) (Nat.size (VR (resDS d v).M n)) 5 setupN.nnm : ℝ≥0∞)

variable (hdn : d ≤ n) (hc : c ≤ 1)
include hdn hc

set_option maxHeartbeats 4000000 in
/-- **The FB-fallback part implements FB until success**, from the classified state. -/
theorem impl_fbNB (hgr : (resDS d v).graphs.Nonempty) (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) :
    Impl (fbPart.den k b₀ (clsNB v d c))
      (Rand.bind (Rand.loop (pAbs (resDS d v) v)) fun o => Rand.pure (Sum.inr o : RegNode n ⊕ Option (Fin n → Fin n → Bool)))
      (Sum.elim (nodeNB (n := n) d c) (exitNB d c)) (Kpart v d c k b₀ e) e := by
  have hM := DegSeq.even_M_of_graphs (resDS d v) hgr
  have hout := impl_outer (resDS d v) v d c hdn hc hM k b₀ he
  have hb := Impl.bind hout (k₁ := (RS.det finalClr).den k b₀)
    (k₂ := fun o => Rand.pure (Sum.inr o : RegNode n ⊕ Option (Fin n → Fin n → Bool)))
    (G' := Sum.elim (nodeNB (n := n) d c) (exitNB d c))
    (fun o _ => Impl.det_run (e := e) (finalClr_outEx (resDS d v) v d c hdn hc o) 5 finalClr_mc
      (msz_outEx (resDS d v) v d c hdn hc o) k b₀ (x := Sum.inr o) rfl)
  have hs := run_setupN v d c hdn hc
  have hσ : msz (clsNB v d c) ≤ Nat.size (VR (resDS d v).M n) := by
    have ht := msz_tN (resDS d v) v d c hdn hc
    obtain ⟨hm, -⟩ := run_facts (resDS d v)
    unfold clsNB
    refine msz_nb_le _ _ _ _ _ ht ?_ (by rtac') (by rtac') (by utac')
    apply msz_eS_le; simp only [List.forall_mem_cons]
    refine ⟨by omega, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, by simp⟩
  have hpt := Impl.pt_bind (k := (RS.seq (RS.loop (ev (QB 1)) (runRS outL)) (.det finalClr)).den k b₀)
    (RS.det_point k b₀ setupN _) (RS.cost_det_run hs 5 setupN_mc hσ k b₀) (by rw [hs.exec]; exact hb)
  exact hpt

end PartImpl

end

end FullParams

end RegularSampling
