/-
  M5, switching samplers: a uniform pairing on the machine.

  `pairRS` computes `N = npair M = (M − 1)!!`, draws a uniform index `r < N` (the uniform index `unifRS`, placed in the
  decoding's registers), and decodes it (`decodeL`). `pair_impl`: it implements `Rand.uniform D.pairings`, leaving the
  pairing as the packed array `arr (M + 1) (D.pext π) M`.
-/
import RegularSampling.Full.FBDecode
import RegularSampling.Machine.RM.RSUnif
import RegularSampling.Full.ClsLeaf

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp PairDec RegularSampling.Rand

noncomputable section

/-! ### Deterministic blocks from runs -/

theorem RS.det_point {a : ℕ} (k b₀ : ℕ) (s : LS a) (σ : Fin a → ℕ) (G : (Fin a → ℕ) → ℝ≥0∞) :
    ∑' σ', ((RS.det s).den k b₀ σ).dist σ' * G σ' = G (s.exec σ) := by
  rw [RS.den, tsum_work, tsum_rpure]

/-- The cost bound of a deterministic block from a run. -/
def detK (k b₀ S W C nn : ℕ) : ℕ := S * opc k (max b₀ (max 1 (nn * (W + C + 1) + W)))

theorem RS.cost_det_run {a : ℕ} {s : LS a} {σ σ' : Fin a → ℕ} {S W : ℕ} (h : LS.Run s σ σ' S W) (C : ℕ)
    (hc : s.mc ≤ C) (hσ : msz σ ≤ W) (k b₀ : ℕ) :
    ((RS.det s).den k b₀ σ).cost 0 ≤ (detK k b₀ S W C s.nnm : ℝ≥0∞) := by
  rw [RS.cost_det]
  have hmb := LS.mb_le_reach C W s σ hc h.reach
  have hb : bitsS b₀ s σ ≤ max b₀ (max 1 (s.nnm * (W + C + 1) + W)) := by
    simp only [bitsS]; omega
  exact_mod_cast Nat.mul_le_mul h.steps (opc_mono' hb)

/-- A deterministic block implements a point mass, from a run. -/
theorem Impl.det_run {a : ℕ} {α : Type} {e : ℕ} {s : LS a} {σ σ' : Fin a → ℕ} {S W : ℕ} (h : LS.Run s σ σ' S W)
    (C : ℕ) (hc : s.mc ≤ C) (hσ : msz σ ≤ W) (k b₀ : ℕ) {x : α} {F : α → Fin a → ℕ} (hx : F x = σ') :
    Impl ((RS.det s).den k b₀ σ) (Rand.pure x) F (detK k b₀ S W C s.nnm) e :=
  RS.impl_det_pure k b₀ s σ (by rw [hx, h.exec]) (by
    have := RS.cost_det_run h C hc hσ k b₀
    rw [RS.cost_det] at this; exact_mod_cast this)

/-! ### `N = npair M` -/

/-- `x := x · K; K := K − 2`. -/
def nBody : LS 16 := .seq (.assign 15 (emul (ev 15) (ev 4))) (.assign 4 (esub (ev 4) (ec 2)))

/-- `x := (M − 1)(M − 3) ⋯` (`M / 2` factors). -/
def nL : LS 16 :=
  .seq (.assign 15 (ec 1)) (.seq (.assign 4 (esub (ev 0) (ec 1))) (.seq (.rep (ediv (ev 0) (ec 2)) nBody)
    (.assign 4 (ec 0))))

def oddProd (M k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (M - 1 - 2 * i)

theorem npair_eq_oddProd : ∀ m, npair (2 * m) = oddProd (2 * m) m
  | 0 => by simp [npair, oddProd]
  | m + 1 => by
    rw [npair_even_succ, npair_eq_oddProd m, oddProd, oddProd, Finset.prod_range_succ']
    simp only [mul_zero, Nat.sub_zero]
    rw [mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by simp at hi; omega

theorem oddProd_le (M k : ℕ) : oddProd M k ≤ M ^ k := by
  unfold oddProd
  calc ∏ i ∈ Finset.range k, (M - 1 - 2 * i) ≤ ∏ _i ∈ Finset.range k, M :=
        Finset.prod_le_prod' fun i _ => by omega
    _ = M ^ k := by simp

theorem oddProd_le_dV {M k : ℕ} (hk : k ≤ M + 1) : oddProd M k ≤ dV M :=
  (oddProd_le M k).trans ((Nat.pow_le_pow_left (by omega) k).trans (pow_le_dV hk))

theorem run_nL (M : ℕ) (hM : Even M) :
    LS.Run nL (dS M (M + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
      (dS M (M + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 (npair M)) (20 * M + 30) (Nat.size (dV M)) := by
  have hW1 := one_le_size_dV M
  have hMV : M + 1 ≤ dV M := le_dV le_rfl
  have s1 := LS.Run.assign (W := Nat.size (dV M)) 15 (ec 1) (σ := dS M (M + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
    (msz_dS_le (by dvtac))
  simp only [ec_eval, dS_u15] at s1
  have s2 := LS.Run.assign (W := Nat.size (dV M)) 4 (esub (ev 0) (ec 1))
    (σ := dS M (M + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 1) (msz_dS_le (by dvtac))
  simp only [esub_eval, ev_eval, ec_eval, dS_0, dS_u4] at s2
  have s3 := LS.Run.rep (n := ediv (ev 0) (ec 2)) (s := nBody)
    (σ := dS M (M + 1) 0 0 (M - 1) 0 0 0 0 0 0 0 0 0 0 1) (N := M / 2) (S := 14) (W := Nat.size (dV M))
    (fun k => dS M (M + 1) 0 0 (M - 1 - 2 * k) 0 0 0 0 0 0 0 0 0 0 (oddProd M k)) (by simp [oddProd]) (by simp)
    (fun k hk => by
      have h1 := oddProd_le_dV (M := M) (k := k) (by omega)
      have h2 := oddProd_le_dV (M := M) (k := k + 1) (by omega)
      have a1 := LS.Run.assign (W := Nat.size (dV M)) 15 (emul (ev 15) (ev 4))
        (σ := dS M (M + 1) 0 0 (M - 1 - 2 * k) 0 0 0 0 0 0 0 0 0 0 (oddProd M k)) (msz_dS_le (by dvtac))
      simp only [emul_eval, ev_eval, dS_15, dS_4, dS_u15] at a1
      rw [show oddProd M k * (M - 1 - 2 * k) = oddProd M (k + 1) by rw [oddProd, oddProd, Finset.prod_range_succ]]
        at a1
      have a2 := LS.Run.assign (W := Nat.size (dV M)) 4 (esub (ev 4) (ec 2))
        (σ := dS M (M + 1) 0 0 (M - 1 - 2 * k) 0 0 0 0 0 0 0 0 0 0 (oddProd M (k + 1))) (msz_dS_le (by dvtac))
      simp only [esub_eval, ev_eval, ec_eval, dS_4, dS_u4] at a2
      rw [show M - 1 - 2 * k - 2 = M - 1 - 2 * (k + 1) by omega] at a2
      refine (a1.seq a2).mono ?_ le_rfl
      simp [emul, esub, ev, ec, RM.LE.steps])
    (msz_dS_le (by dvtac))
  have hN : oddProd M (M / 2) = npair M := by
    obtain ⟨j, hj⟩ := hM
    rw [show M = 2 * j by omega, show 2 * j / 2 = j by omega, npair_eq_oddProd]
  rw [hN] at s3
  have hNV : npair M ≤ dV M := hN ▸ oddProd_le_dV (by omega)
  have s4 := LS.Run.assign (W := Nat.size (dV M)) 4 (ec 0)
    (σ := dS M (M + 1) 0 0 (M - 1 - 2 * (M / 2)) 0 0 0 0 0 0 0 0 0 0 (npair M)) (msz_dS_le (by dvtac))
  simp only [ec_eval, dS_u4] at s4
  refine (s1.seq (s2.seq (s3.seq s4))).mono ?_ le_rfl
  simp only [ec, ev, esub, ediv, RM.LE.steps]
  omega

/-! ### The uniform index in the decoding's registers -/

/-- The uniform index's registers among the decoding's: `D ↦ x`, the result `↦ r`, scratch on `p … bt`. -/
def uF : Fin 9 → Fin 16 := ![5, 15, 6, 3, 7, 8, 9, 10, 11]

theorem uF_inj : Function.Injective uF := by decide

theorem dS_comp_uF (M N : ℕ) :
    dS M (M + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 N ∘ uF = bernIn 0 N := by
  funext j; fin_cases j <;> rfl

theorem merge_uF (M N r : ℕ) :
    merge uF (dS M (M + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 N) (unifOut N r) =
      dS M (M + 1) 0 r 0 0 0 0 0 0 0 0 0 0 0 N := by
  refine merge_eq_of uF_inj _ _ _ (fun i => ?_) (fun j hj => ?_)
  · fin_cases i <;> rfl
  · fin_cases j <;> first | rfl | (exfalso; exact hj _ (by decide)) | skip
    all_goals (exfalso; revert hj; decide)

/-- **A uniform pairing on the machine.** -/
def pairRS : RS 16 := .seq (.det nL) (.seq (unifRS.rename uF) (.seq (.det (.assign 15 (ec 0))) (.det decodeL)))

theorem nL_mc : nL.mc ≤ 2 := by decide
theorem decodeL_mc : decodeL.mc ≤ 2 := by decide

theorem mszOut_uF_le (M N : ℕ) (hN : N ≤ dV M) :
    mszOut uF (dS M (M + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 N) ≤ Nat.size (dV M) :=
  (mszOut_le_msz _).trans (msz_dS_le (by have := le_dV (M := M) (t := M + 1) le_rfl; dvtac))

/-- The overhead of the uniform pairing. -/
def KPair (k b₀ M : ℕ) : ℝ≥0∞ :=
  ((detK k b₀ (500 * (M + 1) ^ 3) (Nat.size (dV M)) 2 decodeL.nnm : ℕ) : ℝ≥0∞) +
    ((detK k b₀ 3 (Nat.size (dV M)) 2 (LS.assign (15 : Fin 16) (ec 0)).nnm : ℕ) : ℝ≥0∞) +
    24 * (KR k (max b₀ (Nat.size (dV M))) : ℝ≥0∞) * (4 + 1) +
    ((detK k b₀ (20 * M + 30) (Nat.size (dV M)) 2 nL.nnm : ℕ) : ℝ≥0∞)

theorem KR_mono (k : ℕ) {b b' : ℕ} (h : b ≤ b') : KR k b ≤ KR k b' := by
  unfold KR; gcongr

/-- **The uniform pairing implements `Rand.uniform D.pairings`.** -/
theorem pair_impl {n : ℕ} (D : DegSeq n) (hM : Even D.M) (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) :
    Impl (pairRS.den k b₀ (dS D.M (D.M + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (Rand.uniform D.pairings)
      (fun π => dS D.M (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) 0 0 0 0 0 0 0 0 0 0 0 0 0) (KPair k b₀ D.M) e := by
  classical
  set M := D.M with hMdef
  have hW1 := one_le_size_dV M
  have hMV : M + 1 ≤ dV M := le_dV le_rfl
  have hcard : D.pairings.card = npair M := D.card_pairings hM
  have hNpos : 0 < npair M := by
    obtain ⟨j, hj⟩ := hM; rw [show M = 2 * j by omega]
    clear hj
    induction j with
    | zero => simp [npair]
    | succ j ih => rw [npair_even_succ]; positivity
  have hs : D.pairings.Nonempty := Finset.card_pos.1 (by rw [hcard]; exact hNpos)
  have hNV : npair M ≤ dV M := (npair_le M).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hrun1 := run_nL M hM
  -- the uniform index
  set σ₁ := dS M (M + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 (npair M) with hσ₁
  have hu0 := unifRS_uniform k (max b₀ (mszOut uF σ₁)) D.pairings hs D.pidx (fun π hπ => D.pidx_lt_card hM hπ)
    (D.pidx_injOn hM) he
  rw [hcard, ← dS_comp_uF M (npair M)] at hu0
  have hu := Impl.rename uF_inj k b₀ unifRS σ₁ hu0
  simp only [hσ₁, merge_uF] at hu
  -- the decoding, for each pairing in the support
  have hk : ∀ π, (Rand.uniform D.pairings).dist π ≠ 0 →
      Impl ((RS.seq (.det (.assign 15 (ec 0))) (.det decodeL)).den k b₀ (dS M (M + 1) 0 (D.pidx π) 0 0 0 0 0 0 0 0 0
        0 0 (npair M))) (Rand.pure (id π))
        (fun π => dS M (M + 1) (arr (M + 1) (D.pext π) M) 0 0 0 0 0 0 0 0 0 0 0 0 0)
        (((detK k b₀ (500 * (M + 1) ^ 3) (Nat.size (dV M)) 2 decodeL.nnm : ℕ) : ℝ≥0∞) +
          ((detK k b₀ 3 (Nat.size (dV M)) 2 (LS.assign (15 : Fin 16) (ec 0)).nnm : ℕ) : ℝ≥0∞)) e := by
    intro π hπ
    have hmem : π ∈ D.pairings := by
      rw [uniform_dist _ hs] at hπ; by_contra h; exact hπ (by simp [h])
    obtain ⟨hlt, hdec⟩ := D.pidx_spec hM hmem
    have hrV : D.pidx π ≤ dV M := hlt.le.trans hNV
    have hc1 := LS.Run.assign (W := Nat.size (dV M)) 15 (ec 0)
      (σ := dS M (M + 1) 0 (D.pidx π) 0 0 0 0 0 0 0 0 0 0 0 (npair M)) (msz_dS_le (by dvtac))
    simp only [ec_eval, dS_u15] at hc1
    have h2 := Impl.det_run (e := e) (run_decodeL M (D.pidx π) 0 hM hlt (by omega)) 2 decodeL_mc
      (msz_dS_le (by dvtac)) k b₀ (x := id π)
      (F := fun π => dS M (M + 1) (arr (M + 1) (D.pext π) M) 0 0 0 0 0 0 0 0 0 0 0 0 0)
      (by rw [show dec (M / 2) id (Finset.range M) (D.pidx π) = D.pext π from hdec]; rfl)
    have hpt := RS.det_point k b₀ (LS.assign (15 : Fin 16) (ec 0))
      (dS M (M + 1) 0 (D.pidx π) 0 0 0 0 0 0 0 0 0 0 0 (npair M))
    rw [hc1.exec] at hpt
    show Impl (Rand.bind ((RS.det (LS.assign (15 : Fin 16) (ec 0))).den k b₀
      (dS M (M + 1) 0 (D.pidx π) 0 0 0 0 0 0 0 0 0 0 0 (npair M))) ((RS.det decodeL).den k b₀)) _ _ _ _
    exact Impl.pt_bind (k := (RS.det decodeL).den k b₀) hpt
      (RS.cost_det_run hc1 2 (by decide) (msz_dS_le (by dvtac)) k b₀) h2
  have hb := Impl.bind hu (k₁ := (RS.seq (.det (.assign 15 (ec 0))) (.det decodeL)).den k b₀)
    (k₂ := fun π => Rand.pure (id π)) hk
  have hb' := Impl.of_bind_pure hb
  have hall := Impl.pt_bind (k := (RS.seq (unifRS.rename uF) (.seq (.det (.assign 15 (ec 0))) (.det decodeL))).den k b₀)
    (RS.det_point k b₀ nL (dS M (M + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
    (RS.cost_det_run hrun1 2 nL_mc (msz_dS_le (by dvtac)) k b₀) (by rw [hrun1.exec]; exact hb')
  have hK : (KR k (max b₀ (mszOut uF σ₁)) : ℝ≥0∞) ≤ KR k (max b₀ (Nat.size (dV M))) := by
    exact_mod_cast KR_mono k (max_le_max le_rfl (mszOut_uF_le M (npair M) hNV))
  refine hall.mono ?_
  calc _ ≤ 24 * (KR k (max b₀ (Nat.size (dV M))) : ℝ≥0∞) * (4 + 1) +
        (((detK k b₀ (500 * (M + 1) ^ 3) (Nat.size (dV M)) 2 decodeL.nnm : ℕ) : ℝ≥0∞) +
          ((detK k b₀ 3 (Nat.size (dV M)) 2 (LS.assign (15 : Fin 16) (ec 0)).nnm : ℕ) : ℝ≥0∞)) +
        ((detK k b₀ (20 * M + 30) (Nat.size (dV M)) 2 nL.nnm : ℕ) : ℝ≥0∞) := by gcongr
    _ = KPair k b₀ M := by unfold KPair; ring

end

end FullParams

end RegularSampling
