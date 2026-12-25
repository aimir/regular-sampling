/-
  The proposal on the machine: the node's data as the HL programs read them.

  * positions and residual vertices: `mOf_enc`, `resR_enc`, `ep_eq_emb` (the position map is the increasing
    enumeration of the residual set), `yOf_enc` (the degrees read are the residual sequence);
  * the candidates: `clF_map` (the candidate positions, read as vertices, are the sorted candidate list);
  * the coin values: `coinVal_spec`, the coin value of `cbProg` is within `1` of `2^j` times the bias of the
    conditional-Bernoulli step with weights `e^{β*}`.
-/
import RegularSampling.Full.BaseGlue
import RegularSampling.Full.CondBern
import RegularSampling.Full.CbLoopRS
import RegularSampling.Machine.RM.HLCoin

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp BaseNode

noncomputable section

variable {n : ℕ} (v : RegNode n) (d : ℕ)

/-! ### Positions -/

theorem mOf_enc : HL.mOf (encE v.E) n = v.m := by
  unfold HL.mOf; rw [resL_enc, List.length_map, length_posL]

theorem resR_enc (a : Fin v.m) : HL.resR (encE v.E) n a = (ep v a : ℕ) := by
  unfold HL.resR
  have ha : (a : ℕ) < (posL v).length := by rw [length_posL]; exact a.2
  rw [resL_enc, List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map]
  rfl

theorem posL_pairwise : (posL v).Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _

theorem ep_strictMono : StrictMono (ep v) := fun a b hab => by
  unfold ep
  exact List.pairwise_iff_getElem.1 (posL_pairwise v) _ _ _ _ (by simpa using hab)

theorem ep_mem (a : Fin v.m) : ep v a ∈ v.residual := by
  simp [RegNode.residual, ep_notE]

/-- **The position map is the increasing enumeration of the residual set.** -/
theorem ep_eq_emb (a : Fin v.m) : ep v a = v.residual.orderEmbOfFin rfl a :=
  congrFun (Finset.orderEmbOfFin_unique rfl (ep_mem v) (ep_strictMono v)) a

theorem rdY_enc (j : Fin n) : rdY n d (encE v.E) (encA v.A) j = v.resDeg d j := by
  unfold rdY RegNode.resDeg; rw [rdC_enc]

/-- **The degrees read are the residual sequence.** -/
theorem yOf_enc (p : Fin (HL.mOf (encE v.E) n)) :
    HL.yOf n d (encE v.E) (encA v.A) p = resSeq d v (p.cast (mOf_enc v)) := by
  unfold HL.yOf
  rw [show (p : ℕ) = ((p.cast (mOf_enc v) : Fin v.m) : ℕ) from rfl, resR_enc, rdY_enc, ep_eq_emb]
  rfl

/-! ### Transport along `m = m'` -/

theorem betaStar_cast {m m' : ℕ} (h : m = m') {y : Fin m → ℕ} {y' : Fin m' → ℕ} (hy : ∀ p, y p = y' (p.cast h))
    (p : Fin m) : IM.betaStar y p = IM.betaStar y' (p.cast h) := by
  subst h
  have : y = y' := funext fun p => by simpa using hy p
  subst this; rfl

theorem tame_cast {m m' : ℕ} (h : m = m') {y : Fin m → ℕ} {y' : Fin m' → ℕ} (hy : ∀ p, y p = y' (p.cast h))
    {C : ℝ} (ht : IM.Tame C y') : IM.Tame C y := by
  subst h
  have : y = y' := funext fun p => by simpa using hy p
  subst this; exact ht

/-! ### The candidates -/

/-- The candidates in increasing order, as a filter of the residual vertices. -/
theorem cands_sort (u : Fin n) :
    (posL v).filter (fun j => decide (j ≠ u ∧ 0 < v.resDeg d j)) = (v.cands d u).sort (· ≤ ·) := by
  refine ((posL_pairwise v).filter _).eq_of_mem_iff (Finset.sortedLT_sort _).pairwise fun j => ?_
  simp [List.mem_filter, mem_posL, RegNode.cands, RegNode.residual, Finset.mem_sort]
  tauto

theorem map_resR_range (E n : ℕ) : (List.range (resL E n).length).map (HL.resR E n) = resL E n := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  unfold HL.resR
  rw [List.getD_eq_getElem _ _ h2]

theorem clL_map (u : Fin n) :
    (HL.clL n d (encE v.E) (encA v.A) u).map (HL.resR (encE v.E) n) =
      ((v.cands d u).sort (· ≤ ·)).map Fin.val := by
  have h1 : (HL.clL n d (encE v.E) (encA v.A) u).map (HL.resR (encE v.E) n) =
      (resL (encE v.E) n).filter (fun i => decide (i ≠ (u : ℕ) ∧ 0 < rdY n d (encE v.E) (encA v.A) i)) := by
    conv_rhs => rw [← map_resR_range (encE v.E) n]
    rw [List.filter_map]
    rfl
  rw [h1, resL_enc, List.filter_map, ← cands_sort]
  congr 2
  funext j
  simp only [Function.comp, rdY_enc, ne_eq, Fin.val_inj]

/-- The vertex at a position read by the HL programs. -/
def pv (p : Fin (HL.mOf (encE v.E) n)) : Fin n := ep v (p.cast (mOf_enc v))

theorem pv_val (p : Fin (HL.mOf (encE v.E) n)) : (pv v p : ℕ) = HL.resR (encE v.E) n p := by
  unfold pv; rw [← resR_enc]; rfl

/-- **The candidate positions, read as vertices, are the sorted candidates.** -/
theorem clF_map (u : Fin n) : (HL.clF n d (encE v.E) (encA v.A) u).map (pv v) = (v.cands d u).sort (· ≤ ·) := by
  apply List.map_injective_iff.2 Fin.val_injective
  rw [List.map_map, ← clL_map]
  have : (Fin.val ∘ pv v) = fun p : Fin (HL.mOf (encE v.E) n) => HL.resR (encE v.E) n p := funext (pv_val v)
  rw [this]
  unfold HL.clF
  rw [List.map_pmap, List.pmap_eq_map]

theorem clF_length_enc (u : Fin n) : (HL.clF n d (encE v.E) (encA v.A) u).length = (v.cands d u).card := by
  rw [← List.length_map (f := pv v), clF_map, Finset.length_sort]

/-! ### The coin values -/

theorem cbX_map {α β : Type} [DecidableEq α] [DecidableEq β] (x : β → ℝ) (f : α → β) (a : α) (rest : List α)
    (k : ℕ) : cbX x (f a) (rest.map f) k = Num.cbias (x ∘ f) a (rest : Multiset α) k := by
  unfold cbX Num.cbias
  rw [List.map_map, List.map_cons, List.map_map, Multiset.map_cons, Multiset.map_coe]
  rfl

theorem weight_pv (p : Fin (HL.mOf (encE v.E) n)) :
    weight d v (pv v p) = Real.exp (IM.betaStar (HL.yOf n d (encE v.E) (encA v.A)) p) := by
  unfold weight pv
  have key : betaAt d v (ep v (p.cast (mOf_enc v))) = IM.betaStar (resSeq d v) (p.cast (mOf_enc v)) := by
    rw [ep_eq_emb]; exact CBAux.betaAt_iso _
  rw [key, betaStar_cast (mOf_enc v) (yOf_enc v d)]

/-- **The coin values of `cbProg`**: within `1` of `2^j` times the conditional-Bernoulli bias with weights
`e^{β*}`, at the `t`-th candidate with `k` to choose. -/
theorem coinVal_spec {C : ℝ} (ht : IM.Tame C (resSeq d v)) (hm : 3 ≤ v.m) {c₀ : ℕ} (hC : C + 2 ≤ c₀)
    (u : Fin n) (t k j : ℕ) {a : Fin n} {rest : List (Fin n)}
    (hdrop : ((v.cands d u).sort (· ≤ ·)).drop t = a :: rest) (hk1 : 1 ≤ k) (hk : k ≤ rest.length + 1)
    (hkm : k ≤ v.m) (htl : t < (HL.clF n d (encE v.E) (encA v.A) u).length) :
    |(HL.coinVal c₀ n d (encE v.E) (encA v.A) u t k j htl : ℝ) - 2 ^ j * cbX (weight d v) a rest k| ≤ 1 := by
  set cl := HL.clF n d (encE v.E) (encA v.A) u with hcl
  have hmap : cl.map (pv v) = (v.cands d u).sort (· ≤ ·) := clF_map v d u
  have hdc : cl.drop t = cl[t] :: cl.drop (t + 1) := List.drop_eq_getElem_cons htl
  rw [← hmap, ← List.map_drop, hdc, List.map_cons, List.cons.injEq] at hdrop
  obtain ⟨ha, hrest⟩ := hdrop
  subst ha hrest
  rw [cbX_map, show weight d v ∘ pv v = fun p => Real.exp (IM.betaStar (HL.yOf n d (encE v.E) (encA v.A)) p) from
    funext (weight_pv v d)]
  have hm' : 3 ≤ HL.mOf (encE v.E) n := by rw [mOf_enc]; exact hm
  have hkm' : k ≤ HL.mOf (encE v.E) n := by rw [mOf_enc]; exact hkm
  rw [List.length_map] at hk
  exact Num.cbA_spec hm' (tame_cast (mOf_enc v) (yOf_enc v d) ht) hC j cl[t] (cl.drop (t + 1)) k hk1 hk hkm'

end

end FullParams

end RegularSampling
