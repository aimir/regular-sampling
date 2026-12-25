/-
  M5, formula nodes: one FB run at an FB-fallback child, inside the coin machine (`FbSpec`).

  On the coin's scratch registers, `chL` builds the child's node state; with its type code `2` this is the FB part's
  classified state (`clsNB`). The FB part's setup and one run (`runRS`, `impl_run`) are renamed onto that block;
  then the success flag `1 − [loop flag]` is written into `sR` and the block is cleared.

  The child's residual degree sum is even (`even_M_child`): exposing `u` with a neighbourhood `S` of the proposal's
  support removes `2 |S|` points.
-/
import RegularSampling.Full.CoinTy
import RegularSampling.Full.FBCostPoly
import RegularSampling.Full.NodeCost
import RegularSampling.Full.NodeBound
import RegularSampling.Full.FBLeaf

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-! ### The child's parity -/

theorem even_M_child (Θ : FullParams) (hex : Θ.ExactAll) {n d : ℕ} (v : RegNode n) (h : v.residual.Nonempty)
    (S : Finset (Fin n)) (hc : CoinAt Θ n d v h S) : Even (resDS d (cChild Θ d v h S)).M := by
  classical
  have hv := Θ.visitable_consistent d hc.hvis
  obtain ⟨hiff, -⟩ := Θ.formula_conds d v hc.hform (hex n d hc.h2 hc.hne v hc.hvis)
  have hU' : 0 < Θ.Ureal d v := by
    have := hc.hU; unfold FullParams.U at this; exact ENNReal.ofReal_pos.1 this
  have hcard : 0 < (v.completions d).card := hiff.2 hU'
  have hMv : Even (resDS d v).M :=
    DegSeq.even_M_of_graphs _ (NodeBound.graphs_nonempty hv (Finset.card_pos.1 hcard))
  unfold cChild
  set u := RegNode.exposed (Θ.rule d) v h with hu
  have hcover := (RegNode.completions_partition d (Θ.rule d) v h).2
  have hch : RegNode.children d (Θ.rule d) v = (v.nbhds d u).image (v.expose u) := by
    unfold RegNode.children; rw [dif_pos h]
  have hnb : (v.nbhds d u).Nonempty := by
    obtain ⟨G, hG⟩ := Finset.card_pos.1 hcard
    rw [hcover, hch] at hG
    obtain ⟨c, hc', -⟩ := Finset.mem_biUnion.1 hG
    obtain ⟨S, hS, -⟩ := Finset.mem_image.1 hc'
    exact ⟨S, hS⟩
  have hk : v.resDeg d u ≤ (v.cands d u).card := Finset.powersetCard_nonempty.1 hnb
  have hSn : S ∈ v.nbhds d u := by
    by_contra hS'
    apply hc.hS
    rw [proposal_dist d v u hk, NodeCost.qp_eq_zero d v hS', ENNReal.ofReal_zero]
  have huR : u ∈ v.residual := RegNode.exposed_mem (Θ.rule d) v h
  obtain ⟨hSc, hScard⟩ := Finset.mem_powersetCard.1 hSn
  have hSR : S ⊆ v.residual.erase u := hSc.trans (Finset.filter_subset _ _)
  have key : ((resDS d (v.expose u S)).M : ℚ) + 2 * (v.resDeg d u) = (resDS d v).M := by
    rw [DegSeq.M_eq_sum, DegSeq.M_eq_sum]
    push_cast
    show ∑ j ∈ (v.expose u S).residual, ((v.expose u S).resDeg d j : ℚ) + 2 * (v.resDeg d u : ℚ) =
      ∑ j ∈ v.residual, (v.resDeg d j : ℚ)
    rw [RegNode.residual_expose huR, Finset.sum_congr rfl (fun j hj => RegNode.resDeg_expose huR
      (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj) hSc), Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ huR]
    have hb : ∑ j ∈ v.residual.erase u, (if j ∈ S then (1 : ℚ) else 0) = S.card := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hSR]
    rw [hb, hScard]
    ring
  have key' : (resDS d (v.expose u S)).M + 2 * v.resDeg d u = (resDS d v).M := by exact_mod_cast key
  rw [← key'] at hMv
  exact (Nat.even_add.1 hMv).2 (even_two_mul _)

/-! ### The program -/

theorem msz_nodeSt_le {n : ℕ} (w d c : ℕ) (v : RegNode n) (hd : d ≤ n) (hc : c ≤ 1) :
    msz (nodeSt (w + 1) n d c v) ≤ n * n + 3 := by
  have sE : Nat.size (encE v.E) ≤ n * n + 3 := size_le_nn' (size_encE_le _)
  have sA : Nat.size (encA v.A) ≤ n * n + 3 := size_le_nn' (size_encA_le _)
  have sn : Nat.size n ≤ n * n + 3 := size_le_nn le_rfl
  have sd : Nat.size d ≤ n * n + 3 := size_le_nn hd
  have sc : Nat.size c ≤ n * n + 3 := (Nat.size_le_size hc).trans (by rw [Nat.size_one]; omega)
  have s1 : Nat.size 1 ≤ n * n + 3 := by rw [Nat.size_one]; omega
  refine (msz_append_le _ _).trans (max_le (RM.msz_le_of _ _ fun i => ?_) (by rw [msz_zero_fn]; omega))
  fin_cases i <;> simp <;> first | assumption | omega

section Prog

variable (X : ℕ) (hw : 48 + 117 ≤ X)

/-- The FB part's registers on the block. -/
abbrev fbB : Fin NB → Fin (7 + abC X) := blkC X 117 hw

/-- The child's classified state. -/
def preFB : LS (7 + abC X) := .seq (chL X 117 hw) (.assign (blkC X 117 hw (tyR 117)) (.const 2))

/-- Setup and one run. -/
def coreFB : RS NB := .seq (.det setupN) (runRS outL)

/-- The success flag, then clearing the block. -/
def postFB : LS (7 + abC X) :=
  .seq (.assign (zR X (cSR X (by omega))) (.bin .sub (.const 1) (.var (fbB X hw (QB 1)))))
    (HL.ldAll (fbB X hw) (fun _ => ec 0) (List.finRange NB))

/-- **One FB run at the child.** -/
def fbRSc : RS (7 + abC X) := .seq (.det (preFB X hw)) (.seq (coreFB.rename (fbB X hw)) (.det (postFB X hw)))

theorem preFB_run {n : ℕ} (d : ℕ) (v : RegNode n) (u : Fin n) (S : Finset (Fin n)) (hd : d ≤ n)
    (z : Fin (2 + X) → ℕ) (hz1 : ∀ i, z i ≤ 1) (hz2 : ∀ x : Fin X, 2 ≤ x.val → z (zS X x) = 0) {W : ℕ}
    (hW1 : (n * n + 1 + 2) * (n + 1) + 1 ≤ W) (hW2 : (n + 2 + 2) * (1 + 1) + 1 ≤ W) :
    LS.Run (preFB X hw) (cst X n d (encE v.E) (encA v.A) u (encE S) z)
      (merge (fbB X hw) (cst X n d (encE v.E) (encA v.A) u (encE S) z) (clsNB (v.expose u S) d 0))
      (chS n + 3) W := by
  have nnW : n * n + 3 ≤ W := le_trans (by nlinarith) hW1
  have r1 := chL_run X 117 hw d v u S hd z hz1 hz2 hW1 hW2
  have hm0 : msz (cst X n d (encE v.E) (encA v.A) u (encE S) z) ≤ n * n + 3 := by
    rw [cst_eq]
    exact msz_cdat_le d v u S hd _ z (fun i => by fin_cases i <;> simp [cr]) hz1
  have hm : msz (merge (blkC X 117 hw) (cst X n d (encE v.E) (encA v.A) u (encE S) z)
      (nodeSt (117 + 1) n d 0 (v.expose u S))) ≤ W :=
    (msz_merge_le (blkC_inj X 117 hw) _ _).trans
      (max_le ((msz_nodeSt_le 117 d 0 _ hd (by omega)).trans nnW) (hm0.trans nnW))
  have r2 := run_assign_blk (blkC_inj X 117 hw) _ _ (tyR 117) (.const 2) (x := 2) rfl hm
  refine (r1.seq r2).congr_out ?_
  show merge (blkC X 117 hw) _ _ = merge (blkC X 117 hw) _ _
  congr 1
  unfold nodeSt topSt tyR
  rw [update_append_natAdd]
  exact (nb_two _).symm

end Prog

/-! ### Setup and one run on the FB part's registers -/

/-- The run's exits on the FB part's registers. -/
def fbOut {n : ℕ} (d : ℕ) (c : RegNode n) (o : Option (Fin n → Fin n → Bool)) : Fin NB → ℕ :=
  Option.elim o (preR (resDS d c) (tN c d 0)) (fun G => okSt (resDS d c) (tN c d 0) (encA (c.fill G)))

/-- The core's cost bound. -/
noncomputable def Kcore {n : ℕ} (d : ℕ) (c : RegNode n) (k b₀ e : ℕ) : ℝ≥0∞ :=
  Krun (resDS d c) (tN c d 0) k b₀ e
      (2000 + n * (1000 + n * (1000 + (resDS d c).M * (36 * (resDS d c).M + 200) + 6) + 6)) 5 outL.nnm +
    (detK k b₀ (300 * (n + 1) * (n + 1) + 2900) (Nat.size (VR (resDS d c).M n)) 5 setupN.nnm : ℝ≥0∞)

theorem msz_clsNB {n : ℕ} (d : ℕ) (c : RegNode n) (hd : d ≤ n) :
    msz (clsNB c d 0) ≤ Nat.size (VR (resDS d c).M n) := by
  have ht := msz_tN (resDS d c) c d 0 hd (by omega)
  obtain ⟨hm, -⟩ := run_facts (resDS d c)
  unfold clsNB
  refine msz_nb_le _ _ _ _ _ ht ?_ (by rtac') (by rtac') (by utac')
  apply msz_eS_le; simp only [List.forall_mem_cons]
  refine ⟨by omega, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, by simp⟩

theorem msz_fbOut {n : ℕ} (d : ℕ) (c : RegNode n) (hd : d ≤ n) (o : Option (Fin n → Fin n → Bool)) :
    msz (fbOut d c o) ≤ Nat.size (VR (resDS d c).M n) := by
  rcases o with _ | G
  · exact msz_preR (resDS d c) (tN c d 0) (msz_tN (resDS d c) c d 0 hd (by omega))
  · exact msz_outEx (resDS d c) c d 0 hd (by omega) (some (c.fill G))

theorem coreFB_impl {n : ℕ} (d : ℕ) (c : RegNode n) (hd : d ≤ n) (hM : Even (resDS d c).M) (k b₀ : ℕ) {e : ℕ}
    (he : 54 ≤ e) :
    Impl (coreFB.den k b₀ (clsNB c d 0)) (resDS d c).fbGraph (fbOut d c) (Kcore d c k b₀ e) e := by
  have ht := msz_tN (resDS d c) c d 0 hd (by omega)
  have hr := impl_run (resDS d c) (tN c d 0) ht hM outL (fun π => encA (c.fill ((resDS d c).graphOf π))) _ 5 outL_mc
    (fun π => (run_outL (resDS d c) c π d 0 hd (by omega)).congr_out (by simp only [okSt, tN, topR_u4])) k b₀ he
  have h1 : Impl ((runRS outL).den k b₀ (preR (resDS d c) (tN c d 0))) (resDS d c).fbGraph (fbOut d c)
      (Krun (resDS d c) (tN c d 0) k b₀ e
        (2000 + n * (1000 + n * (1000 + (resDS d c).M * (36 * (resDS d c).M + 200) + 6) + 6)) 5 outL.nnm) e := by
    refine Impl.to_bind_pure (g := Option.map (resDS d c).graphOf) (Impl.congr_F hr ?_)
    intro o; rcases o with _ | π <;> rfl
  have hs := run_setupN c d 0 hd (by omega)
  exact Impl.pt_bind (k := (runRS outL).den k b₀) (RS.det_point k b₀ setupN _)
    (RS.cost_det_run hs 5 setupN_mc (msz_clsNB d c hd) k b₀) (by rw [hs.exec]; exact h1)

/-! ### One FB run at the child, on the coin's registers -/

/-- The bit bound on the coin's registers during the FB run. -/
def Wfb (n M : ℕ) : ℕ := Nat.size (VR M n) + (n * n + 3) * (n + 1) + 2 * n + 10

theorem postFB_run (X : ℕ) (hw : 48 + 117 ≤ X) (hX : 2 ≤ X) (τ0 : Fin (7 + abC X) → ℕ)
    (hb0 : τ0 ∘ fbB X hw = 0) (R : Fin NB → ℕ) (x : ℕ) (hx : 1 - R (QB 1) = x) {W : ℕ}
    (hW : msz (merge (fbB X hw) τ0 R) ≤ W) (hW' : msz (merge (fbB X hw) (Function.update τ0 (zR X (cSR X hX)) x) R) ≤ W) :
    LS.Run (postFB X hw) (merge (fbB X hw) τ0 R) (Function.update τ0 (zR X (cSR X hX)) x) 500 W := by
  have hinj : Function.Injective (fbB X hw) := blkC_inj X 117 hw
  have hout : ∀ i, fbB X hw i ≠ zR X (cSR X hX) := fun i hi => by
    have := congrArg Fin.val hi
    simp only [fbB, blkC_val] at this
    simp [zR, cSR, zS] at this; omega
  have r1 := LS.Run.assign (zR X (cSR X hX)) (.bin .sub (.const 1) (.var (fbB X hw (QB 1)))) hW
  have e1 : (RM.LE.bin .sub (.const 1) (.var (fbB X hw (QB 1)))).eval (merge (fbB X hw) τ0 R) = x := by
    show 1 - merge (fbB X hw) τ0 R (fbB X hw (QB 1)) = x
    rw [merge_apply hinj]; exact hx
  rw [e1, update_merge_out _ _ hout] at r1
  have r2 := HL.ldAll_run (emb := fbB X hw) (fun _ => ec 0) (0 : Fin NB → ℕ)
    (merge (fbB X hw) (Function.update τ0 (zR X (cSR X hX)) x) R) (fun _ _ _ => rfl) (c := 3)
    (fun _ => le_rfl) (fun _ => by simp) hW' (List.finRange NB)
  rw [HL.updL_finRange hinj, merge_merge] at r2
  have hT : Function.update τ0 (zR X (cSR X hX)) x ∘ fbB X hw = 0 := by
    funext i
    simp only [Function.comp, Function.update_of_ne (hout i)]
    exact congrFun hb0 i
  have e2 : merge (fbB X hw) (Function.update τ0 (zR X (cSR X hX)) x) 0 = Function.update τ0 (zR X (cSR X hX)) x := by
    have := merge_self hinj (Function.update τ0 (zR X (cSR X hX)) x)
    rwa [hT] at this
  rw [e2] at r2
  refine ((r1.seq r2).mono ?_ le_rfl)
  simp only [RM.LE.steps, List.length_finRange]
  norm_num

theorem fbRSc_impl (X : ℕ) (hw : 48 + 117 ≤ X) (hX : 2 ≤ X) {n d : ℕ} (v : RegNode n) (u : Fin n)
    (S : Finset (Fin n)) (hd : d ≤ n) (hM : Even (resDS d (v.expose u S)).M) (z : Fin (2 + X) → ℕ) (hz : ZOk X z)
    (k b : ℕ) {e : ℕ} (he : 54 ≤ e) :
    Impl ((fbRSc X hw).den k b (cst X n d (encE v.E) (encA v.A) u (encE S) (Function.update z (cTR X hX) 1)))
      (resDS d (v.expose u S)).fbGraph
      (fun o => cst X n d (encE v.E) (encA v.A) u (encE S)
        (Function.update (Function.update z (cTR X hX) 1) (cSR X hX) o.isSome.toNat))
      ((Kcore d (v.expose u S) k (max b (mszOut (fbB X hw) (cst X n d (encE v.E) (encA v.A) u (encE S)
          (Function.update z (cTR X hX) 1)))) e +
        (detK k b 500 (Wfb n (resDS d (v.expose u S)).M) (postFB X hw).mc (postFB X hw).nnm : ℝ≥0∞)) +
        (detK k b (chS n + 3) (Wfb n (resDS d (v.expose u S)).M) (preFB X hw).mc (preFB X hw).nnm : ℝ≥0∞)) e := by
  have hinj : Function.Injective (fbB X hw) := blkC_inj X 117 hw
  have hz1 : ∀ i, Function.update z (cTR X hX) 1 i ≤ 1 := fun i => by
    rw [Function.update_apply]; split_ifs
    · exact le_rfl
    · exact hz.2.2 i
  have hz2 : ∀ x : Fin X, 2 ≤ x.val → Function.update z (cTR X hX) 1 (zS X x) = 0 := fun x hx => by
    rw [Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp [cTR, zS] at this; omega)]
    exact hz.2.1 x
  have hVW : Nat.size (VR (resDS d (v.expose u S)).M n) ≤ Wfb n (resDS d (v.expose u S)).M := by
    unfold Wfb; omega
  have hW1 : (n * n + 1 + 2) * (n + 1) + 1 ≤ Wfb n (resDS d (v.expose u S)).M := by
    unfold Wfb; nlinarith [Nat.zero_le (Nat.size (VR (resDS d (v.expose u S)).M n))]
  have hW2 : (n + 2 + 2) * (1 + 1) + 1 ≤ Wfb n (resDS d (v.expose u S)).M := by
    unfold Wfb; nlinarith [Nat.zero_le (Nat.size (VR (resDS d (v.expose u S)).M n))]
  have nnW : n * n + 3 ≤ Wfb n (resDS d (v.expose u S)).M := le_trans (by nlinarith) hW1
  have r0 := preFB_run X hw d v u S hd _ hz1 hz2 hW1 hW2
  have hm0 : msz (cst X n d (encE v.E) (encA v.A) u (encE S) (Function.update z (cTR X hX) 1)) ≤ n * n + 3 := by
    rw [cst_eq]
    exact msz_cdat_le d v u S hd _ _ (fun i => by fin_cases i <;> simp [cr]) hz1
  have vsc : ∀ x : Fin X, 2 ≤ x.val →
      cst X n d (encE v.E) (encA v.A) u (encE S) (Function.update z (cTR X hX) 1) (scC X x) = 0 := fun x hx => by
    simp only [cst, scC, zR, Fin.append_right]; exact hz2 x hx
  have hfin : ∀ x : ℕ, Function.update (cst X n d (encE v.E) (encA v.A) u (encE S) (Function.update z (cTR X hX) 1))
      (zR X (cSR X hX)) x =
      cst X n d (encE v.E) (encA v.A) u (encE S) (Function.update (Function.update z (cTR X hX) 1) (cSR X hX) x) := by
    intro x
    rw [cst_eq, cst_eq, cdat_upd X n d _ _ _ _ (Function.update z (cTR X hX) 1) (cSR X hX) x]
    exact update_append_natAdd _ _ _ _
  generalize cst X n d (encE v.E) (encA v.A) u (encE S) (Function.update z (cTR X hX) 1) = τ0 at r0 hm0 vsc hfin ⊢
  have hb0 : τ0 ∘ fbB X hw = 0 := funext fun i => vsc ⟨2 + i.val, by have : i.val < 132 := i.isLt; omega⟩
    (Nat.le_add_right _ _)
  have hcore := coreFB_impl d (v.expose u S) hd hM k (max b (mszOut (fbB X hw) τ0)) he
  have h2 := Impl.rename hinj k b coreFB (merge (fbB X hw) τ0 (clsNB (v.expose u S) d 0))
    (by rw [mszOut_merge, merge_comp hinj]; exact hcore)
  have hmR : ∀ (T : Fin (7 + abC X) → ℕ), msz T ≤ n * n + 3 → ∀ o,
      msz (merge (fbB X hw) T (fbOut d (v.expose u S) o)) ≤ Wfb n (resDS d (v.expose u S)).M := fun T hT o =>
    (msz_merge_le hinj _ _).trans (max_le ((msz_fbOut d _ hd o).trans hVW) (hT.trans nnW))
  have h3 := Impl.then_det (Impl.congr_F h2 fun o => merge_merge _ _ _) (postFB X hw) (S := 500)
    (F' := fun o => Function.update τ0 (zR X (cSR X hX)) o.isSome.toNat)
    (fun o _ => postFB_run X hw hX τ0 hb0 _ _ (by rcases o with _ | G <;> simp [fbOut, preR, okSt])
      (hmR τ0 hm0 o) (hmR _ ((RM.msz_update_le _ _ _).trans (max_le hm0 (by
        rcases o with _ | G <;> simp <;> omega))) o))
    (fun o _ => hmR τ0 hm0 o) le_rfl k b
  have hσ0 : msz τ0 ≤ Wfb n (resDS d (v.expose u S)).M := hm0.trans nnW
  have h4 := Impl.pt_bind (k := fun σ => (RS.seq (coreFB.rename (fbB X hw)) (.det (postFB X hw))).den k b σ)
    (RS.det_point k b (preFB X hw) τ0) (RS.cost_det_run r0 _ le_rfl hσ0 k b) (by rw [r0.exec]; exact h3)
  exact Impl.congr_F h4 fun o => hfin _

end

end FullParams

end RegularSampling
