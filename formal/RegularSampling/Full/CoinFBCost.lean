/-
  M5, formula nodes: the cost of the coin machine's FB run, polynomial in `n` times `(b + 1)^53` (`coin_fb_proof`).

  The FB part's cost bounds depend on the ambient bit bound `b` only through `opc k (max b _)` and `KR k (max b _)`,
  each at most a polynomial in the other argument times `(b + 1)^53` (`opc_maxb`). `PB2` collects such bounds.
-/
import RegularSampling.Full.CoinFB
import RegularSampling.Full.PropCost

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-! ### Bounds polynomial in `n` times `(b + 1)^53` -/

/-- `f n b ≤ g n · (b + 1)^53` with `g` polynomially bounded. -/
def PB2 (f : ℕ → ℕ → ℕ) : Prop := ∃ g : ℕ → ℕ, PolyBdN g ∧ ∀ n b, f n b ≤ g n * (b + 1) ^ 53

theorem PB2.ofN {h : ℕ → ℕ} (hh : PolyBdN h) : PB2 (fun n _ => h n) :=
  ⟨h, hh, fun n b => Nat.le_mul_of_pos_right _ (by positivity)⟩

theorem PB2.add {f g : ℕ → ℕ → ℕ} (hf : PB2 f) (hg : PB2 g) : PB2 (fun n b => f n b + g n b) := by
  obtain ⟨F, hF, hf⟩ := hf
  obtain ⟨G, hG, hg⟩ := hg
  exact ⟨fun n => F n + G n, hF.add hG, fun n b => by rw [add_mul]; exact add_le_add (hf n b) (hg n b)⟩

theorem PB2.mulN {h : ℕ → ℕ} {f : ℕ → ℕ → ℕ} (hh : PolyBdN h) (hf : PB2 f) : PB2 (fun n b => h n * f n b) := by
  obtain ⟨F, hF, hf⟩ := hf
  exact ⟨fun n => h n * F n, hh.mul hF, fun n b => by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (hf n b)⟩

theorem PB2.mulN' {h : ℕ → ℕ} {f : ℕ → ℕ → ℕ} (hf : PB2 f) (hh : PolyBdN h) : PB2 (fun n b => f n b * h n) := by
  obtain ⟨F, hF, hf⟩ := hf
  refine ⟨fun n => F n * h n, hF.mul hh, fun n b => ?_⟩
  calc f n b * h n ≤ F n * (b + 1) ^ 53 * h n := Nat.mul_le_mul_right _ (hf n b)
    _ = F n * h n * (b + 1) ^ 53 := by ring

theorem PB2.opc (k : ℕ) {g h : ℕ → ℕ} (hg : PolyBdN g) (hh : PolyBdN h) :
    PB2 (fun n b => RM.opc k (max (max b (g n)) (h n))) := by
  refine ⟨fun n => RM.opc k 0 * (g n + h n + 1) ^ 53, (PolyBdN.const _).mul ((hg.add hh |>.add (PolyBdN.const 1)).pow 53),
    fun n b => ?_⟩
  calc RM.opc k (max (max b (g n)) (h n)) ≤ RM.opc k (max b (g n + h n)) := opc_mono' (by omega)
    _ ≤ _ := opc_maxb k b _

theorem PB2.opc' (k : ℕ) {h : ℕ → ℕ} (hh : PolyBdN h) : PB2 (fun n b => RM.opc k (max b (h n))) := by
  refine ⟨fun n => RM.opc k 0 * (h n + 1) ^ 53, (PolyBdN.const _).mul ((hh.add (PolyBdN.const 1)).pow 53),
    fun n b => opc_maxb k b _⟩

theorem KR_maxb (k b Y : ℕ) : KR k (max b Y) ≤ KR k 0 * (Y + 1) ^ 53 * (b + 1) ^ 53 := by
  have h2 : max b Y + 1 ≤ (Y + 1) * (b + 1) := by
    rcases le_total b Y with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have e : ∀ x, KR k x = KR k 0 * (x + 1) ^ 53 := fun x => by unfold KR; ring
  rw [e (max b Y), mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)

theorem PB2.kr (k : ℕ) {g h : ℕ → ℕ} (hg : PolyBdN g) (hh : PolyBdN h) :
    PB2 (fun n b => KR k (max (max b (g n)) (h n))) := by
  refine ⟨fun n => KR k 0 * (g n + h n + 1) ^ 53,
    (PolyBdN.const _).mul ((hg.add hh |>.add (PolyBdN.const 1)).pow 53), fun n b => ?_⟩
  calc KR k (max (max b (g n)) (h n)) ≤ KR k (max b (g n + h n)) := KR_mono k (by omega)
    _ ≤ _ := KR_maxb k b _

/-- Closing `PB2` bounds. -/
macro "pb2tac" : tactic => `(tactic| repeat (first
  | with_reducible exact PolyBdN.const _
  | with_reducible exact PolyBdN.id
  | with_reducible exact PB_sizeVU | with_reducible exact PB_sizeVR | with_reducible exact PB_sizedV
  | with_reducible apply PolyBdN.add
  | with_reducible apply PolyBdN.mul
  | with_reducible apply PolyBdN.pow
  | with_reducible apply PolyBdN.max
  | with_reducible apply PolyBdN.opc
  | with_reducible apply PB2.ofN
  | with_reducible apply PB2.add
  | with_reducible apply PB2.mulN
  | with_reducible apply PB2.mulN'
  | with_reducible apply PB2.opc
  | with_reducible apply PB2.opc'
  | with_reducible apply PB2.kr))

/-! ### The FB core's cost with a bit bound -/

def KinB (k e n M b bS : ℕ) : ℕ :=
  detK k b 10 (Nat.size (VR M n)) 5 clrT.nnm +
    (2 * (Kloop k bS M n e + Kloop k bS M n e + Kloop k bS M n e) + Kloop k bS M n e) * (2 + 1) +
    (detK k b (2000 + n * (1000 + n * (1000 + M * (36 * M + 200) + 6) + 6)) (Nat.size (VR M n)) 5 outL.nnm +
      detK k b 10 (Nat.size (VR M n)) 5 failL.nnm + Kcond k b (ev (SB (X 21)) : RM.LE NB) (Nat.size (VR M n)))

def KcoreN (k e n M b bP bS : ℕ) : ℕ :=
  (detK k b 20 (Nat.size (VR M n)) 5 cpIn.nnm + (KPairN k bP M +
    (detK k b 40 (Nat.size (VR M n)) 5 cpOut.nnm + (detK k b (1000 * (M + n + 1) ^ 4 + 240) (Nat.size (VR M n)) 5
      chkL.nnm + (KinB k e n M b bS + detK k b 10 (Nat.size (VR M n)) 5 failI.nnm +
        Kcond k b (ev (QB 7) : RM.LE NB) (Nat.size (VR M n))))))) +
  detK k b (300 * (n + 1) * (n + 1) + 2900) (Nat.size (VR M n)) 5 setupN.nnm

theorem Kcore_eq {n : ℕ} (d : ℕ) (c : RegNode n) (k b₀ e : ℕ) :
    Kcore d c k b₀ e = (KcoreN k e n (resDS d c).M b₀ (bP (resDS d c) (tN c d 0) k b₀)
      (bS (resDS d c) (tN c d 0) k b₀) : ℝ≥0∞) := by
  unfold Kcore Krun Kin KPair KcoreN KinB KPairN
  push_cast
  ring

theorem KcoreN_mono {k e n M M' b b' bP bP' bS bS' : ℕ} (hM : M ≤ M') (hb : b ≤ b') (hP : bP ≤ bP')
    (hS : bS ≤ bS') : KcoreN k e n M b bP bS ≤ KcoreN k e n M' b' bP' bS' := by
  have hL := Kloop_mono (k := k) (n := n) (e := e) hS hM
  unfold KcoreN KinB KPairN
  gcongr

/-- The bit bound of the coin's other registers and the FB part's. -/
def Wc (n : ℕ) : ℕ := Nat.size (VR (n * n) n) + n * n + 3

theorem KcoreN_PB2 (k e : ℕ) :
    PB2 (fun n b => KcoreN k e n (n * n) (max b (Wc n)) (max b (Wc n)) (max b (Wc n))) := by
  simp only [KcoreN, KinB, KPairN, Kloop, Kstep, Kunif, Kslot, Kfwd, Kvalid, Kinv, Kdec, Krep, detK, Kcond, Wc]
  pb2tac

/-! ### The leaf -/

theorem bP_le' {n : ℕ} (d : ℕ) (c : RegNode n) (hd : d ≤ n) (k b₀ : ℕ) :
    bP (resDS d c) (tN c d 0) k b₀ ≤ max b₀ (Nat.size (VR (resDS d c).M n)) := by
  have ht := msz_tN (resDS d c) c d 0 hd (by omega)
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts (resDS d c)
  unfold bP
  refine max_le_max le_rfl ((mszOut_le_msz _).trans ?_)
  have hM1 : (resDS d c).M ≤ VR (resDS d c).M n := by omega
  have hM2 : (resDS d c).M + 1 ≤ VR (resDS d c).M n := by omega
  unfold stE0
  exact msz_nb_le _ _ _ _ _ ht (by rtac') (by rtac') (by rtac') (by utac')

theorem bS_le' {n : ℕ} (d : ℕ) (c : RegNode n) (hd : d ≤ n) (k b₀ : ℕ) :
    bS (resDS d c) (tN c d 0) k b₀ ≤ max b₀ (Nat.size (VR (resDS d c).M n)) := by
  have ht := msz_tN (resDS d c) c d 0 hd (by omega)
  unfold bS
  exact max_le_max le_rfl ((mszOut_le_msz _).trans (msz_preR (resDS d c) (tN c d 0) ht))

open Polynomial in
/-- **The FB run's leaf.** -/
theorem coin_fb_proof (Θ : FullParams) (hex : Θ.ExactAll) :
    ∃ X₀, ∀ X ≥ X₀, ∀ hX : 2 ≤ X, ∃ fbRS : RS (7 + abC X), FbSpec Θ X hX fbRS coinE coinC := by
  refine ⟨48 + 117, fun X hX hX2 => ⟨fbRSc X hX, ?_⟩⟩
  intro k e' he'
  have he : 54 ≤ e' := le_trans (by decide) he'
  obtain ⟨G, hG, hle⟩ : PB2 (fun n b => KcoreN k e' n (n * n) (max b (Wc n)) (max b (Wc n)) (max b (Wc n)) +
      detK k b 500 (Wfb n (n * n)) (postFB X hX).mc (postFB X hX).nnm +
      detK k b (10000 * (n + 1) ^ 3 + 3) (Wfb n (n * n)) (preFB X hX).mc (preFB X hX).nnm) := by
    refine PB2.add (PB2.add (KcoreN_PB2 k e') ?_) ?_ <;> simp only [detK, Wfb] <;> pb2tac
  obtain ⟨C, p, hC⟩ := hG
  refine ⟨Polynomial.C C * (Polynomial.X + Polynomial.C 2) ^ p, 53, by decide, ?_⟩
  intro n d v h S hc _ z hz b
  have hd : d ≤ n := by have := hc.h2; omega
  have hM := even_M_child Θ hex v h S hc
  have hI := fbRSc_impl X hX hX2 v (RegNode.exposed (Θ.rule d) v h) S hd hM z hz k b he
  refine Impl.mono hI ?_
  rw [Kcore_eq]
  set c := v.expose (RegNode.exposed (Θ.rule d) v h) S
  set τ0 := cst X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S)
    (Function.update z (cTR X hX2) 1)
  have hMc := (PathBound.resDS_size hd c).1
  have hVR : Nat.size (VR (resDS d c).M n) ≤ Nat.size (VR (n * n) n) := size_le (VR_le n hMc)
  have hz1 : ∀ i, Function.update z (cTR X hX2) 1 i ≤ 1 := fun i => by
    rw [Function.update_apply]; split_ifs
    · exact le_rfl
    · exact hz.2.2 i
  have hm0 : msz τ0 ≤ n * n + 3 := by
    simp only [τ0]; rw [cst_eq]
    exact msz_cdat_le d v _ S hd _ _ (fun i => by fin_cases i <;> simp [cr]) hz1
  have hb0 : max b (mszOut (fbB X hX) τ0) ≤ max b (Wc n) :=
    max_le_max le_rfl (((mszOut_le_msz _).trans hm0).trans (by unfold Wc; omega))
  have hbW : ∀ x, x ≤ max b (mszOut (fbB X hX) τ0) → max x (Nat.size (VR (resDS d c).M n)) ≤ max b (Wc n) :=
    fun x hx => max_le (hx.trans hb0) (le_max_of_le_right (hVR.trans (by unfold Wc; omega)))
  have k1 := KcoreN_mono (k := k) (e := e') (n := n) hMc hb0
    (hbW _ (le_refl _) |> (bP_le' d c hd k _).trans) (hbW _ (le_refl _) |> (bS_le' d c hd k _).trans)
  have hWf : Wfb n (resDS d c).M ≤ Wfb n (n * n) := by unfold Wfb; omega
  have k2 : detK k b 500 (Wfb n (resDS d c).M) (postFB X hX).mc (postFB X hX).nnm ≤
      detK k b 500 (Wfb n (n * n)) (postFB X hX).mc (postFB X hX).nnm := detK_le le_rfl le_rfl hWf
  have k3 : detK k b (chS n + 3) (Wfb n (resDS d c).M) (preFB X hX).mc (preFB X hX).nnm ≤
      detK k b (10000 * (n + 1) ^ 3 + 3) (Wfb n (n * n)) (preFB X hX).mc (preFB X hX).nnm :=
    detK_le le_rfl (by have := chS_le n; omega) hWf
  have hev : (Polynomial.C C * (Polynomial.X + Polynomial.C 2) ^ p : Polynomial ℕ).eval n = C * (n + 2) ^ p := by
    simp
  rw [hev, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_mul]
  refine Nat.cast_le.2 ?_
  calc _ ≤ KcoreN k e' n (n * n) (max b (Wc n)) (max b (Wc n)) (max b (Wc n)) +
        detK k b 500 (Wfb n (n * n)) (postFB X hX).mc (postFB X hX).nnm +
        detK k b (10000 * (n + 1) ^ 3 + 3) (Wfb n (n * n)) (preFB X hX).mc (preFB X hX).nnm := by
        gcongr
    _ ≤ G n * (b + 1) ^ 53 := hle n b
    _ ≤ C * (n + 2) ^ p * (b + 1) ^ 53 := Nat.mul_le_mul_right _ (hC n)

end

end FullParams

end RegularSampling
