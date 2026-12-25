/-
  M5, switching samplers: the end of FB's step — the coin `b̲ / b` (the renamed `bernRS`) and the decision to continue
  with the re-paired pairing or fail.
-/
import RegularSampling.Full.FBStepImpl

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

theorem phCont_mc : phCont.mc ≤ 5 := by decide
theorem phFailC_mc : phFailC.mc ≤ 5 := by decide
theorem phDec_mc : phDec.mc ≤ 5 := by decide

variable {n : ℕ} (D : DegSeq n)

/-- The state before the coin. -/
def stCoin (π' : D.Pairing) (J BL BC : ℕ) : Fin NU → ℕ :=
  uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π') D.M) (OWD D) (n + 1) n 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (D.M ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BL BC 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) BL BC 0 0 0 0 0 0 0)

/-- The state after the coin. -/
def stCoinB (π' : D.Pairing) (J BL BC c : ℕ) : Fin NU → ℕ :=
  uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π') D.M) (OWD D) (n + 1) n 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS J (D.M ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 BL BC 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) BL BC 0 c 0 0 0 0 0)

theorem bernIn_stCoin (π' : D.Pairing) (J BL BC : ℕ) : bernIn BL BC = stCoin D π' J BL BC ∘ kmap := by
  rw [comp_kmap]; unfold stCoin bernIn; usimp

theorem merge_stCoin (π' : D.Pairing) (J BL BC : ℕ) (c : Bool) :
    merge kmap (stCoin D π' J BL BC) (bernOut BL BC c) = stCoinB D π' J BL BC c.toNat := by
  unfold bernOut stCoin stCoinB; rw [merge_kmap]; usimp

/-- The decision's cost. -/
def Kdec (k b₀ M n : ℕ) : ℕ := detK k b₀ (10000 + 20) (Nat.size (VU M n)) 5 phDec.nnm

section Runs
variable (π' : D.Pairing) (J BL BC : ℕ)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem run_phDec (c : Bool) (hJ : J ≤ VU D.M n) (hBLV : BL ≤ VU D.M n) (hBCV : BC ≤ VU D.M n) :
    LS.Run phDec (stCoinB D π' J BL BC c.toNat) (Sum.elim (stE D) (stOut D) (if c then Sum.inl π' else Sum.inr none))
      (10000 + 20) (Nat.size (VU D.M n)) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  have how := OWD_le D
  have hg := pext_lt' D π'
  cases c
  · have h := run_phFailC (m := D.M) (ow := OWD D) (nv := n) (m2 := D.M2) (dl := D.maxDeg) (sq := D.sumSq) (J := J)
      (BL := BL) (BC := BC) (D.pext π') hg how hm2 hdl hsq hJ hBLV hBCV
    exact (LS.Run.ite_neg (c := ev (X 38)) (s := phCont) (by rfl) h h.reach.1).mono (by simp [ev, RM.LE.steps]) le_rfl
  · have h := run_phCont (m := D.M) (ow := OWD D) (nv := n) (m2 := D.M2) (dl := D.maxDeg) (sq := D.sumSq) (J := J)
      (BL := BL) (BC := BC) (D.pext π') hg how hm2 hdl hsq hJ hBLV hBCV
    exact (LS.Run.ite_pos (c := ev (X 38)) (t := phFailC) (by usimp; omega) h h.reach.1).mono (by simp [ev, RM.LE.steps]) le_rfl

theorem msz_stCoinB (c : ℕ) (hc : c ≤ 1) (hJ : J ≤ VU D.M n) (hBLV : BL ≤ VU D.M n) (hBCV : BC ≤ VU D.M n) :
    msz (stCoinB D π' J BL BC c) ≤ Nat.size (VU D.M n) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  have hm : D.M + n + 8 ≤ VU D.M n := le_VU le_rfl
  have hm4 : D.M ^ 4 ≤ VU D.M n := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU D.M n (by norm_num))
  have how' := (VT_le_VU D.M n).trans' (OWD_le D)
  have hg1 : ∀ s < D.M, D.pext π' s < D.M + 1 := fun s hs => by have := pext_lt' D π' s hs; omega
  have hPV := arr_le_VU (nv := n) hg1
  unfold stCoinB
  utac

/-- **The coin and the decision.** -/
theorem impl_dec (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) (hBC : 0 < BC) (hBL : BL ≤ BC) (hJ : J ≤ VU D.M n)
    (hBLV : BL ≤ VU D.M n) (hBCV : BC ≤ VU D.M n) :
    Impl ((RS.seq (bernRS.rename kmap) (.det phDec)).den k b₀ (stCoin D π' J BL BC))
      (Rand.bind (Rand.bernoulli ((BL : ℚ) / BC)) fun c => Rand.pure (if c then Sum.inl π' else Sum.inr none))
      (Sum.elim (stE D) (stOut D))
      (24 * KR k (max b₀ (mszOut kmap (stCoin D π' J BL BC))) * (4 * ((Nat.size BC + 1 : ℕ) : ℝ≥0∞) ^ e + 1) +
        Kdec k b₀ D.M n) e := by
  have hb := bernRS_bernoulli k (max b₀ (mszOut kmap (stCoin D π' J BL BC))) BL BC ((BL : ℚ) / BC) hBC hBL rfl
    (Nat.size BC + 1) (by nlinarith [Nat.zero_le (bitSize ((BL : ℚ) / BC))]) he
  rw [bernIn_stCoin D π' J BL BC] at hb
  have hr := Impl.rename kmap_inj k b₀ bernRS (stCoin D π' J BL BC) hb
  show Impl (Rand.bind ((bernRS.rename kmap).den k b₀ (stCoin D π' J BL BC)) ((RS.det phDec).den k b₀)) _ _ _ _
  refine Impl.bind hr (fun c _ => ?_)
  rw [merge_stCoin]
  exact Impl.det_run (run_phDec D π' J BL BC c hJ hBLV hBCV) 5 phDec_mc
    (msz_stCoinB D π' J BL BC c.toNat (Bool.toNat_le c) hJ hBLV hBCV) k b₀ rfl

end Runs

end

end FullParams

end RegularSampling
