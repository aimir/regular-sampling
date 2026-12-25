/-
  M5, switching samplers (FB′): the hand-off part's cost bound is polynomial in `n`, and the **hand-off leaf**: the
  hand-off part, embedded in the node layout, implements one attempt step at hand-off nodes (one FB′ run).
-/
import RegularSampling.Full.FBpPart
import RegularSampling.Full.FBLeaf

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-! ### The cost bound with parameters -/

def KinFN (k e n M bS : ℕ) : ℕ :=
  detK k 0 10 (Nat.size (VR M n)) 5 clrT.nnm +
    (2 * (KloopP k bS M n e + KloopP k bS M n e + KloopP k bS M n e) + KloopP k bS M n e) * (2 + 1) +
    (detK k 0 (10 + (2000 + n * (1000 + n * (1000 + M * (36 * M + 200) + 6) + 6))) (Nat.size (VR M n)) 5
        (outLP outL).nnm +
      detK k 0 30 (Nat.size (VR M n)) 5 failLP.nnm + Kcond k 0 (ev (SB (X 21)) : RM.LE NB) (Nat.size (VR M n)))

def KrunPN (k e n M bP bS : ℕ) : ℕ :=
  detK k 0 20 (Nat.size (VR M n)) 5 cpIn.nnm + (KPairN k bP M +
    (detK k 0 40 (Nat.size (VR M n)) 5 cpOut.nnm + (detK k 0 (1000 * (M + n + 1) ^ 4 + 240) (Nat.size (VR M n)) 5 chkLP.nnm +
      (KinFN k e n M bS + detK k 0 50 (Nat.size (VR M n)) 5 failIP.nnm + Kcond k 0 (ev (QB 7) : RM.LE NB) (Nat.size (VR M n))))))

def KpartPN (k e n M bP bS : ℕ) : ℕ :=
  KrunPN k e n M bP bS + detK k 0 1500 (Nat.size (VR M n)) 5 finalClr.nnm +
    detK k 0 (10 + (300 * (n + 1) * (n + 1) + 2900 + 100)) (Nat.size (VR M n)) 5 setupNH.nnm

theorem KpartP_eq {n : ℕ} (v : RegNode n) (d c k e : ℕ) :
    KpartP v d c k 0 e = (KpartPN k e n (resDS d v).M (bPP (resDS d v) (tN v d c) k 0) (bSP (resDS d v) (tN v d c) k 0) :
      ℝ≥0∞) := by
  unfold KpartP KrunP KinF KPair KpartPN KrunPN KinFN KPairN
  push_cast
  ring

theorem KloopP_mono {k b b' M M' n e : ℕ} (hb : b ≤ b') (hM : M ≤ M') : KloopP k b M n e ≤ KloopP k b' M' n e := by
  unfold KloopP KstepP KstepL KslotL KfwdL KvalidL KinvL KrepL Kstep Kunif Kslot Kfwd Kvalid Kinv Kdec Krep
  gcongr

theorem KpartPN_mono {k e n M M' bP bP' bS bS' : ℕ} (hM : M ≤ M') (hP : bP ≤ bP') (hS : bS ≤ bS') :
    KpartPN k e n M bP bS ≤ KpartPN k e n M' bP' bS' := by
  have hL := KloopP_mono (k := k) (n := n) (e := e) hS hM
  unfold KpartPN KrunPN KinFN KPairN
  gcongr

theorem KpartPN_poly (k e : ℕ) :
    PolyBdN (fun n => KpartPN k e n (n * n) (Nat.size (VR (n * n) n)) (Nat.size (VR (n * n) n))) := by
  simp only [KpartPN, KrunPN, KinFN, KPairN, KloopP, KstepP, KstepL, KslotL, KfwdL, KvalidL, KinvL, KrepL, Kstep, Kunif,
    Kslot, Kfwd, Kvalid, Kinv, Kdec, Krep, detK, Kcond, KR]
  pbtac

/-- **The hand-off part's cost bound is polynomial in `n`.** -/
theorem KpartP_poly (k e : ℕ) : ∃ K : Polynomial ℕ, ∀ (n d c : ℕ) (v : RegNode n), d ≤ n → c ≤ 1 →
    KpartP v d c k 0 e ≤ ((K.eval n : ℕ) : ℝ≥0∞) := by
  obtain ⟨C, p, h⟩ := KpartPN_poly k e
  refine ⟨Polynomial.C C * (Polynomial.X + Polynomial.C 2) ^ p, fun n d c v hdn hc => ?_⟩
  rw [KpartP_eq]
  have hM := (PathBound.resDS_size hdn v).1
  have hB : ∀ b ≤ Nat.size (VR (resDS d v).M n), b ≤ Nat.size (VR (n * n) n) :=
    fun b hb => hb.trans (size_le (VR_le n hM))
  have ht := msz_tN (resDS d v) v d c hdn hc
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts (resDS d v)
  have hcapL := capL_le_VR (resDS d v)
  have hbP : bPP (resDS d v) (tN v d c) k 0 ≤ Nat.size (VR (resDS d v).M n) := by
    unfold bPP
    refine max_le (Nat.zero_le _) ((mszOut_le_msz _).trans ?_)
    have hM1 : (resDS d v).M ≤ VR (resDS d v).M n := by omega
    have hM2 : (resDS d v).M + 1 ≤ VR (resDS d v).M n := by omega
    unfold stE0
    exact msz_nb_le _ _ _ _ _ ht (by rtac') (by rtac') (by rtac') (by utac')
  have hbS : bSP (resDS d v) (tN v d c) k 0 ≤ Nat.size (VR (resDS d v).M n) := by
    unfold bSP
    exact max_le (Nat.zero_le _) ((mszOut_le_msz _).trans (msz_preRP (resDS d v) (tN v d c) ht))
  have hmono := KpartPN_mono (k := k) (e := e) (n := n) hM (hB _ hbP) (hB _ hbS)
  calc (KpartPN k e n (resDS d v).M (bPP (resDS d v) (tN v d c) k 0) (bSP (resDS d v) (tN v d c) k 0) : ℝ≥0∞)
      ≤ (KpartPN k e n (n * n) (Nat.size (VR (n * n) n)) (Nat.size (VR (n * n) n)) : ℝ≥0∞) := Nat.cast_le.2 hmono
    _ ≤ ((C * (n + 2) ^ p : ℕ) : ℝ≥0∞) := Nat.cast_le.2 (h n)
    _ = _ := by simp

/-! ### The leaf -/

section States

variable {n : ℕ} (w : ℕ) (d c : ℕ)

theorem eS_three : eS 3 0 0 0 0 0 0 0 = Function.update (0 : Fin 8 → ℕ) 0 3 := by funext j; fin_cases j <;> rfl

theorem nb_three (t : Fin 14 → ℕ) :
    nb t (eS 3 0 0 0 0 0 0 0) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) uZ =
      (Fin.append t (Function.update (0 : Fin 118 → ℕ) 0 3) : Fin (14 + 118) → ℕ) := by
  unfold nb
  rw [eS_three, sS_zero, dS_zero, uZ_zero, append_zero, append_zero, ← ap_uL, append_zero]
  rfl

theorem clsSt_eq_h (Θ : FullParams) (v : RegNode n) (h : Θ.nodeType d v = .handoff) :
    clsSt w Θ n d c v = ext w (clsNBh v d c) := by
  unfold clsSt clsNBh nodeSt topSt
  rw [h, nb_three, ext_append, extY_single]
  show Function.update (Fin.append _ 0) (Fin.natAdd 14 0) 3 = _
  rw [ap_uR]

end States

section Leaf

variable (Θ : FullParams)

theorem attemptBody_ho {n d : ℕ} {v : RegNode n} (h : Θ.nodeType d v = .handoff) :
    attemptBody (Θ.programs n d) v =
      Rand.bind (Rand.map (Option.map v.fill) (resDS d v).fbpGraph) fun o => Rand.pure (Sum.inr o) := by
  have ht : (Θ.programs n d).isTerminal v = true := by simp [programs, h, NodeType.isFormula]
  unfold attemptBody
  rw [if_pos ht]
  show Rand.bind (Θ.termProg d v) _ = _
  have : Θ.termProg d v = Rand.map (Option.map v.fill) (resDS d v).fbpGraph := by
    unfold termProg; rw [h]
  rw [this]

/-- **The hand-off leaf.** -/
theorem handoff_leaf_proof (e : ℕ) (he : 60 ≤ e) :
    ∃ w₀, ∀ w ≥ w₀, ∃ R : RS (14 + (w + 1)), ∀ k, ∃ K : Polynomial ℕ,
      PartSpec w Θ e R (fun t => t = .handoff) k K := by
  refine ⟨117, fun w hw => ⟨hoPart.rename (emb w hw), fun k => ?_⟩⟩
  obtain ⟨K, hK⟩ := KpartP_poly k e
  refine ⟨K, ?_⟩
  intro n d hd _ c hc v _ hU hsel
  have hdn : d ≤ n := by omega
  have hM : Even (resDS d v).M := by
    have hU' : 0 < Θ.Ureal d v := by
      unfold FullParams.U at hU; exact ENNReal.ofReal_pos.1 hU
    unfold Ureal at hU'; rw [hsel] at hU'
    refine even_M_of_cFBp _ fun h0 => ?_
    have hU2 : (0 : ℝ) < if (resDS d v).cFBp = 0 then 0 else 1 / ((resDS d v).cFBp : ℝ) := hU'
    rw [if_pos h0] at hU2
    exact lt_irrefl _ hU2
  have h0 := impl_hoNB v d c hdn hc hM k 0 (by omega : 54 ≤ e)
  have h1 := Impl.rename (emb_inj w hw) k 0 hoPart (ext w (clsNBh v d c)) (q := _)
    (F := Sum.elim (nodeNB (n := n) d c) (exitNB d c)) (by rw [mszOut_emb, ext_comp]; exact h0)
  rw [clsSt_eq_h w d c Θ v hsel, attemptBody_ho Θ hsel]
  refine (Impl.congr_F h1 fun x => ?_).mono (hK n d c v hdn hc)
  rcases x with v' | o
  · simp only [Sum.elim_inl, merge_emb, nodeSt_eq w d c v']
  · simp only [Sum.elim_inr, merge_emb, exitSt_eq w d c o]

end Leaf

end

end FullParams

end RegularSampling
