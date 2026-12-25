/-
  Lemma BASE on the machine: the node's data in the machine's registers.

  * the setup's residual vertices are the node's positions (`resL_enc`, `setM_enc`, `setP_enc`), and its degree
    array is `yN`, the residual degrees at the positions (`yN_ep`);
  * the table entry at the code of the degrees' histogram is the number of completions (`count_enc`);
  * the unranking's output, added to the decided entries, is the encoding of the completion whose index was drawn
    (`out_enc`).
-/
import RegularSampling.Full.BaseIO
import RegularSampling.Full.BaseNode

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp BaseCount BaseNode

noncomputable section

variable {n : ℕ} (v : RegNode n) (d : ℕ)

/-! ### The setup's arrays -/

theorem resL_enc : resL (encE v.E) n = (posL v).map Fin.val := by
  unfold resL posL
  rw [← List.map_coe_finRange_eq_range, List.filter_map]
  congr 2
  funext j
  simp only [Function.comp, encE_bit]
  by_cases h : j ∈ v.E <;> simp [h]

theorem setM_enc : setM (encE v.E) n = v.m := by
  unfold setM; rw [resL_enc, List.length_map, length_posL]

theorem setP_enc : setP (n + 1) (encE v.E) n = arr (n + 1) (posN v) v.m := by
  unfold setP; rw [setM_enc, resL_enc]; rfl

/-- The degree array: the residual degrees of the residual vertices, in increasing order. -/
def yN (l : ℕ) : ℕ := ((resL (encE v.E) n).map (rdY n d (encE v.E) (encA v.A))).getD l 0

theorem setY_enc : setY (n + 1) n d (encE v.E) (encA v.A) n = arr (n + 1) (yN v d) v.m := by
  unfold setY; rw [setM_enc]; rfl

theorem yN_ep (a : Fin v.m) : yN v d a = ypos v d a := by
  unfold yN
  have ha : (a : ℕ) < (posL v).length := by rw [length_posL]; exact a.2
  rw [resL_enc, List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map, List.getElem_map]
  unfold rdY ypos RegNode.resDeg
  have : (posL v)[(a : ℕ)] = ep v a := rfl
  rw [this, rdC_enc]

theorem yN_zero {i : ℕ} (hi : v.m ≤ i) : yN v d i = 0 := by
  unfold yN
  rw [List.getD_eq_default]
  simp [resL_enc, length_posL, hi]

theorem yN_le (l : ℕ) : yN v d l ≤ d := by
  unfold yN
  by_cases hl : l < ((resL (encE v.E) n).map (rdY n d (encE v.E) (encA v.A))).length
  · rw [List.getD_eq_getElem _ _ hl, List.getElem_map]; exact rdY_le _ _ _ _ _
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _

theorem posN_lt (hm : 0 < v.m) (l : ℕ) : posN v l < n := by
  unfold posN
  by_cases hl : l < ((posL v).map Fin.val).length
  · rw [List.getD_eq_getElem _ _ hl, List.getElem_map]; exact Fin.isLt _
  · rw [List.getD_eq_default _ _ (by omega)]
    have : v.m ≤ n := by rw [← length_posL]; exact (List.length_filter_le _ _).trans (by simp)
    omega

theorem m_le : v.m ≤ n := by rw [← length_posL]; exact (List.length_filter_le _ _).trans (by simp)

/-! ### The count -/

variable {v d}

theorem yN_fun : (fun i : Fin v.m => yN v d i) = ypos v d := funext fun a => yN_ep v d a

theorem hcnt_enc (hdn : d ≤ n) (u : ℕ) :
    hcnt (n + 1) (arr (n + 1) (yN v d) v.m) v.m u = hist (ypos v d) u := by
  rw [← yN_fun, hist_eq_sum]
  unfold hcnt
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  rw [dg_arr (fun t => Nat.lt_succ_of_le ((yN_le v d t).trans hdn)), if_pos hl]

theorem code_enc (hdn : d ≤ n) :
    code v.m (fun u => hcnt (n + 1) (arr (n + 1) (yN v d) v.m) v.m u) = code v.m (hist (ypos v d)) := by
  congr 1; funext u; exact hcnt_enc hdn u

theorem dlen_code {k : ℕ} (z : Fin k → ℕ) (hz : ∀ i, z i < k) : dlen k (code k (hist z)) = k := by
  show (decList k (2 * k) (code k (hist z)) 0).length = k
  rw [decList_canon k _ (by rw [tot_hist z hz]), length_canonList, tot_hist z hz]

theorem code_lt_four {k : ℕ} (z : Fin k → ℕ) (hz : ∀ i, z i < k) : code k (hist z) < 4 ^ k := by
  have := code_lt k (hist z)
  rwa [tot_hist z hz, ← two_mul, pow_mul] at this

/-- **The table's entries** at codes of length at most `km` are the counts. -/
theorem tab_tval {km BT q4 : ℕ} (hBT : BT = 2 ^ (km * km + 1)) (c' : ℕ) (hc : c' < q4) (hl : dlen km c' ≤ km) :
    arr BT (tabF km (km + 1) 0) q4 / BT ^ c' % BT = tval km c' := by
  rw [tab_get hBT (Or.inr rfl) le_rfl hc]
  unfold tabF
  rw [if_pos (Or.inl (by omega))]

/-- **The count read from the table** is the number of completions. -/
theorem count_enc (hv : v.Consistent d) (hne : (v.completions d).Nonempty) (hdn : d ≤ n) :
    arr (2 ^ (v.m * v.m + 1)) (tabF v.m (v.m + 1) 0) (4 ^ v.m) / (2 ^ (v.m * v.m + 1)) ^
        code v.m (fun u => hcnt (n + 1) (arr (n + 1) (yN v d) v.m) v.m u) % 2 ^ (v.m * v.m + 1) =
      (v.completions d).card := by
  have hz := ypos_lt hv hne
  rw [code_enc hdn, tab_tval rfl _ (code_lt_four _ hz) (by rw [dlen_code _ hz]), tval_code _ hz le_rfl,
    card_completions hv]

theorem gcN_enc (hv : v.Consistent d) : gcN v.m (yN v d) = (v.completions d).card := by
  unfold gcN; rw [yN_fun, card_completions hv]

/-! ### The output -/

variable (Θ)

/-- **The output** is the encoding of the completion. -/
theorem out_enc (Θ : FullParams) (hvis : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v)
    {G : Fin n → Fin n → Bool} (hG : G ∈ v.completions d) :
    encA v.A + uH v.m (yN v d) (bidx v d G) (posN v) n v.m = encA G := by
  have hv := Θ.visitable_consistent d hvis
  rw [uH_final, yN_fun, ← encA_liftH, ← encA_fill v (Θ.visitable_offE d hvis), fill_unrank_bidx hv hG]

end

end FullParams

end RegularSampling
