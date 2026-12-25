/-
  M5, switching samplers: the FB part's cost bound is polynomial in `n`.

  `KpartN` is the cost bound with the number of points `M` and the two base widths as parameters; it is monotone in
  them (`KpartN_mono`), the actual values are at most `n²` and `size (VR (n²) n)`, and at those values it is bounded
  by a polynomial (`PolyBdN` closure, with `opc` a polynomial and the register sizes polynomial).
-/
import RegularSampling.Full.FBPart
import RegularSampling.Full.ClsCost
import RegularSampling.Full.PathBound
import RegularSampling.Analysis.PolyBd
import RegularSampling.Full.OpcPoly

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-! ### Monotonicity of the building blocks -/

@[gcongr] theorem detK_le {k b b' S S' W W' C nn : ℕ} (hb : b ≤ b') (hS : S ≤ S') (hW : W ≤ W') :
    detK k b S W C nn ≤ detK k b' S' W' C nn := by
  unfold detK
  exact Nat.mul_le_mul hS (opc_mono' (by gcongr))

@[gcongr] theorem Kcond_le {k b b' a : ℕ} {c : RM.LE a} {W W' : ℕ} (hb : b ≤ b') (hW : W ≤ W') :
    Kcond k b c W ≤ Kcond k b' c W' := by
  unfold Kcond
  exact Nat.mul_le_mul_left _ (opc_mono' (by gcongr))

@[gcongr] theorem KR_le {k b b' : ℕ} (h : b ≤ b') : KR k b ≤ KR k b' := KR_mono k h

@[gcongr] theorem size_le {x y : ℕ} (h : x ≤ y) : Nat.size x ≤ Nat.size y := Nat.size_le_size h

@[gcongr] theorem VU_le {M M' : ℕ} (n : ℕ) (h : M ≤ M') : VU M n ≤ VU M' n :=
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

@[gcongr] theorem VR_le {M M' : ℕ} (n : ℕ) (h : M ≤ M') : VR M n ≤ VR M' n := by
  unfold VR; exact Nat.mul_le_mul_right _ (VU_le n h)

@[gcongr] theorem dV_le {M M' : ℕ} (h : M ≤ M') : dV M ≤ dV M' :=
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

/-! ### The cost bound with parameters -/

def KPairN (k b M : ℕ) : ℕ :=
  detK k b (500 * (M + 1) ^ 3) (Nat.size (dV M)) 2 decodeL.nnm +
    detK k b 3 (Nat.size (dV M)) 2 (LS.assign (15 : Fin 16) (ec 0)).nnm +
    24 * KR k (max b (Nat.size (dV M))) * (4 + 1) +
    detK k b (20 * M + 30) (Nat.size (dV M)) 2 nL.nnm

def KinN (k e n M bS : ℕ) : ℕ :=
  detK k 0 10 (Nat.size (VR M n)) 5 clrT.nnm +
    (2 * (Kloop k bS M n e + Kloop k bS M n e + Kloop k bS M n e) + Kloop k bS M n e) * (2 + 1) +
    (detK k 0 (2000 + n * (1000 + n * (1000 + M * (36 * M + 200) + 6) + 6)) (Nat.size (VR M n)) 5 outL.nnm +
      detK k 0 10 (Nat.size (VR M n)) 5 failL.nnm + Kcond k 0 (ev (SB (X 21)) : RM.LE NB) (Nat.size (VR M n)))

def KrunN (k e n M bP bS : ℕ) : ℕ :=
  detK k 0 20 (Nat.size (VR M n)) 5 cpIn.nnm + (KPairN k bP M +
    (detK k 0 40 (Nat.size (VR M n)) 5 cpOut.nnm + (detK k 0 (1000 * (M + n + 1) ^ 4 + 240) (Nat.size (VR M n)) 5 chkL.nnm +
      (KinN k e n M bS + detK k 0 10 (Nat.size (VR M n)) 5 failI.nnm + Kcond k 0 (ev (QB 7) : RM.LE NB) (Nat.size (VR M n))))))

def KpartN (k e n M bP bS : ℕ) : ℕ :=
  2 * (KrunN k e n M bP bS + Kcond k 0 (ev (QB 1) : RM.LE NB) (Nat.size (VR M n)) +
    Kcond k 0 (ev (QB 1) : RM.LE NB) (Nat.size (VR M n)) + Kcond k 0 (ev (QB 1) : RM.LE NB) (Nat.size (VR M n))) +
    Kcond k 0 (ev (QB 1) : RM.LE NB) (Nat.size (VR M n)) +
    detK k 0 1500 (Nat.size (VR M n)) 5 finalClr.nnm + detK k 0 (300 * (n + 1) * (n + 1) + 2900) (Nat.size (VR M n)) 5 setupN.nnm

theorem Kpart_eq {n : ℕ} (v : RegNode n) (d c k e : ℕ) :
    Kpart v d c k 0 e = (KpartN k e n (resDS d v).M (bP (resDS d v) (tN v d c) k 0) (bS (resDS d v) (tN v d c) k 0) : ℝ≥0∞) := by
  unfold Kpart Kouter Krun Kin KPair KpartN KrunN KinN KPairN
  push_cast
  ring

theorem Kloop_mono {k b b' M M' n e : ℕ} (hb : b ≤ b') (hM : M ≤ M') : Kloop k b M n e ≤ Kloop k b' M' n e := by
  unfold Kloop Kstep Kunif Kslot Kfwd Kvalid Kinv Kdec Krep
  gcongr

theorem KpartN_mono {k e n M M' bP bP' bS bS' : ℕ} (hM : M ≤ M') (hP : bP ≤ bP') (hS : bS ≤ bS') :
    KpartN k e n M bP bS ≤ KpartN k e n M' bP' bS' := by
  have hL := Kloop_mono (k := k) (n := n) (e := e) hS hM
  unfold KpartN KrunN KinN KPairN
  gcongr

/-! ### Polynomial bounds -/

theorem _root_.RegularSampling.PolyBdN.poly (P : Polynomial ℕ) {f : ℕ → ℕ} (hf : PolyBdN f) : PolyBdN (fun n => P.eval (f n)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial m c => simpa only [Polynomial.eval_monomial] using (PolyBdN.const c).mul (hf.pow m)

theorem _root_.RegularSampling.PolyBdN.opc (k : ℕ) {f : ℕ → ℕ} (hf : PolyBdN f) : PolyBdN (fun n => RM.opc k (f n)) := by
  simpa only [opcP_eval] using PolyBdN.poly (opcP k) hf

theorem _root_.RegularSampling.PolyBdN.max {f g : ℕ → ℕ} (hf : PolyBdN f) (hg : PolyBdN g) :
    PolyBdN (fun n => Max.max (f n) (g n)) :=
  PolyBdN.mono (hf.add hg) fun n => by omega

theorem PB_sizeVU : PolyBdN (fun n => Nat.size (VU (n * n) n)) := by
  refine PolyBdN.mono (((PolyBdN.id.mul PolyBdN.id).add (PolyBdN.id.add (PolyBdN.const 8))).pow 2) fun n => ?_
  unfold VU
  set x := n * n + n + 8
  have hx : x = (x - 1) + 1 := by omega
  calc Nat.size (x ^ x) = Nat.size (x ^ ((x - 1) + 1)) := by rw [← hx]
    _ ≤ ((x - 1) + 1) * Nat.size x := szPow x (x - 1)
    _ ≤ x * x := by rw [← hx]; exact Nat.mul_le_mul_left _ (szSelf x)
    _ = (n * n + (n + 8)) ^ 2 := by simp only [x]; ring

theorem PB_sizeVR : PolyBdN (fun n => Nat.size (VR (n * n) n)) := by
  refine PolyBdN.mono (PB_sizeVU.add ((PolyBdN.const 5).mul ((PolyBdN.id.add (PolyBdN.const 2)).pow 3) |>.add
    (PolyBdN.const 1))) fun n => ?_
  unfold VR
  have := szMul (VU (n * n) n) (VS n)
  rw [size_VS] at this
  exact this

theorem PB_sizedV : PolyBdN (fun n => Nat.size (dV (n * n))) := by
  refine PolyBdN.mono ((PolyBdN.id.mul PolyBdN.id |>.add (PolyBdN.const 1)).pow 2) fun n => ?_
  unfold dV
  calc Nat.size ((n * n + 1) ^ (n * n + 1)) ≤ (n * n + 1) * Nat.size (n * n + 1) := szPow _ _
    _ ≤ (n * n + 1) * (n * n + 1) := Nat.mul_le_mul_left _ (szSelf _)
    _ = (n * n + 1) ^ 2 := by ring

/-- Closing polynomial bounds. -/
macro "pbtac" : tactic => `(tactic| repeat (first
  | with_reducible exact PolyBdN.const _
  | with_reducible exact PolyBdN.id
  | with_reducible exact PB_sizeVU | with_reducible exact PB_sizeVR | with_reducible exact PB_sizedV
  | with_reducible apply PolyBdN.add
  | with_reducible apply PolyBdN.mul
  | with_reducible apply PolyBdN.pow
  | with_reducible apply PolyBdN.max
  | with_reducible apply PolyBdN.opc))

theorem KpartN_poly (k e : ℕ) :
    PolyBdN (fun n => KpartN k e n (n * n) (Nat.size (VR (n * n) n)) (Nat.size (VR (n * n) n))) := by
  simp only [KpartN, KrunN, KinN, KPairN, Kloop, Kstep, Kunif, Kslot, Kfwd, Kvalid, Kinv, Kdec, Krep, detK, Kcond, KR]
  pbtac

/-- **The FB part's cost bound is polynomial in `n`.** -/
theorem Kpart_poly (k e : ℕ) : ∃ K : Polynomial ℕ, ∀ (n d c : ℕ) (v : RegNode n), d ≤ n → c ≤ 1 →
    Kpart v d c k 0 e ≤ ((K.eval n : ℕ) : ℝ≥0∞) := by
  obtain ⟨C, p, h⟩ := KpartN_poly k e
  refine ⟨Polynomial.C C * (Polynomial.X + Polynomial.C 2) ^ p, fun n d c v hdn hc => ?_⟩
  rw [Kpart_eq]
  have hM := (PathBound.resDS_size hdn v).1
  have hB : ∀ b ≤ Nat.size (VR (resDS d v).M n), b ≤ Nat.size (VR (n * n) n) :=
    fun b hb => hb.trans (size_le (VR_le n hM))
  have ht := msz_tN (resDS d v) v d c hdn hc
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts (resDS d v)
  have hbP : bP (resDS d v) (tN v d c) k 0 ≤ Nat.size (VR (resDS d v).M n) := by
    unfold bP
    refine max_le (Nat.zero_le _) ((mszOut_le_msz _).trans ?_)
    have hM1 : (resDS d v).M ≤ VR (resDS d v).M n := by omega
    have hM2 : (resDS d v).M + 1 ≤ VR (resDS d v).M n := by omega
    unfold stE0
    exact msz_nb_le _ _ _ _ _ ht (by rtac') (by rtac') (by rtac') (by utac')
  have hbS : bS (resDS d v) (tN v d c) k 0 ≤ Nat.size (VR (resDS d v).M n) := by
    unfold bS
    exact max_le (Nat.zero_le _) ((mszOut_le_msz _).trans (msz_preR (resDS d v) (tN v d c) ht))
  have hmono := KpartN_mono (k := k) (e := e) (n := n) hM (hB _ hbP) (hB _ hbS)
  calc (KpartN k e n (resDS d v).M (bP (resDS d v) (tN v d c) k 0) (bS (resDS d v) (tN v d c) k 0) : ℝ≥0∞)
      ≤ (KpartN k e n (n * n) (Nat.size (VR (n * n) n)) (Nat.size (VR (n * n) n)) : ℝ≥0∞) := Nat.cast_le.2 hmono
    _ ≤ ((C * (n + 2) ^ p : ℕ) : ℝ≥0∞) := Nat.cast_le.2 (h n)
    _ = _ := by simp

end

end FullParams

end RegularSampling
