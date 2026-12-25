/-
  Lemma BASE at a node: the completions of a node are the graphs on its residual vertices with the residual degrees,
  relabelled to positions `0, …, m − 1` in increasing vertex order (`ep`). A completion `G` is read at the positions
  (`toPos`), a position graph `H` is placed back on the vertices (`liftH`) and filled with the decided entries.

  * `card_completions`: the number of completions is the count `gc m y` of the position degrees `y` (`ypos`);
  * `bidx`: completions are indexed by the ranks of their position graphs, a bijection onto `[0, N)`, and unranking
    the index gives the completion back (`fill_unrank_bidx`);
  * at visitable nodes the undecided entries are `false` (`visitable_offE`), so the encoding of a filled position
    graph is the node's `encA A` plus the encoding of the lifted graph (`encA_fill`), which is a sum over the position
    graph's edges (`encA_liftH`, in the form `encOff` of `BaseDecode`).
-/
import RegularSampling.Graph.BaseDecode
import RegularSampling.Full.Exact
import RegularSampling.Machine.RM.NodeData

namespace RegularSampling

namespace BaseNode

open Finset BaseCount RM.Comp

variable {n : ℕ} (v : RegNode n) (d : ℕ)

/-- The residual vertices in increasing order. -/
def posL : List (Fin n) := (List.finRange n).filter fun j => j ∉ v.E

theorem posL_nodup : (posL v).Nodup := (List.nodup_finRange n).filter _

theorem mem_posL {j : Fin n} : j ∈ posL v ↔ j ∉ v.E := by simp [posL, List.mem_filter, List.mem_finRange]

theorem length_posL : (posL v).length = v.m := by
  unfold RegNode.m RegNode.residual
  rw [← List.toFinset_card_of_nodup (posL_nodup v)]
  congr 1
  ext j
  simp [mem_posL]

/-- The vertex at a position. -/
def ep (a : Fin v.m) : Fin n := (posL v).get (a.cast (length_posL v).symm)

theorem ep_inj : Function.Injective (ep v) := fun a b h => by
  have := ((posL_nodup v).get_inj_iff).1 h
  exact Fin.ext (by simpa using congrArg Fin.val this)

theorem ep_notE (a : Fin v.m) : ep v a ∉ v.E := (mem_posL v).1 (List.get_mem _ _)

theorem ep_surj {j : Fin n} (hj : j ∉ v.E) : ∃ a, ep v a = j := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 ((mem_posL v).2 hj)
  exact ⟨i.cast (length_posL v), by rw [← hi]; rfl⟩

/-- The position degrees. -/
def ypos (a : Fin v.m) : ℕ := v.resDeg d (ep v a)

/-- A graph read at the positions. -/
def toPos (G : Fin n → Fin n → Bool) : Fin v.m → Fin v.m → Bool := fun a b => G (ep v a) (ep v b)

open Classical in
/-- A position graph placed on the vertices. -/
noncomputable def liftH (H : Fin v.m → Fin v.m → Bool) : Fin n → Fin n → Bool :=
  fun x z => decide (∃ a b, ep v a = x ∧ ep v b = z ∧ H a b = true)

theorem liftH_ep (H : Fin v.m → Fin v.m → Bool) (a b : Fin v.m) : liftH v H (ep v a) (ep v b) = H a b := by
  unfold liftH
  by_cases h : H a b = true
  · rw [h]; exact decide_eq_true ⟨a, b, rfl, rfl, h⟩
  · rw [Bool.not_eq_true] at h
    rw [h]
    refine decide_eq_false ?_
    rintro ⟨a', b', ha, hb, h'⟩
    rw [ep_inj v ha, ep_inj v hb, h] at h'
    exact Bool.false_ne_true h'

theorem liftH_out (H : Fin v.m → Fin v.m → Bool) {x z : Fin n} (h : x ∈ v.E ∨ z ∈ v.E) : liftH v H x z = false := by
  unfold liftH
  refine decide_eq_false ?_
  rintro ⟨a, b, rfl, rfl, -⟩
  rcases h with h | h
  · exact ep_notE v a h
  · exact ep_notE v b h

theorem toPos_liftH (H : Fin v.m → Fin v.m → Bool) : toPos v (liftH v H) = H := by
  funext a b; exact liftH_ep v H a b

theorem toPos_fill (H : Fin n → Fin n → Bool) : toPos v (v.fill H) = toPos v H := by
  funext a b
  unfold toPos RegNode.fill
  rw [if_neg (by simp [ep_notE])]

theorem mem_DSG {H : Fin n → Fin n → Bool} : H ∈ DegSeqGraphs v.residual (v.resDeg d) ↔
    (∀ i j, H i j = H j i) ∧ (∀ i, H i i = false) ∧ (∀ i j, i ∈ v.E → H i j = false) ∧
      ∀ i, i ∉ v.E → (univ.filter fun j => H i j = true).card = v.resDeg d i := by
  simp [DegSeqGraphs, RegNode.residual]

/-- The row of a vertex in a lifted graph is the image of the position row. -/
theorem row_liftH (H : Fin v.m → Fin v.m → Bool) (a : Fin v.m) :
    (univ.filter fun z => liftH v H (ep v a) z = true) = (univ.filter fun b => H a b = true).map ⟨ep v, ep_inj v⟩ := by
  ext z
  simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro h
    by_cases hz : z ∈ v.E
    · rw [liftH_out v H (Or.inr hz)] at h; exact absurd h Bool.false_ne_true
    · obtain ⟨b, rfl⟩ := ep_surj v hz
      exact ⟨b, by rwa [liftH_ep] at h, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    rwa [liftH_ep]

theorem liftH_mem {H : Fin v.m → Fin v.m → Bool} (hH : H ∈ graphsOf v.m (ypos v d)) :
    liftH v H ∈ DegSeqGraphs v.residual (v.resDeg d) := by
  obtain ⟨hs, hl, hdeg⟩ := mem_graphsOf.1 hH
  refine (mem_DSG v d).2 ⟨fun x z => ?_, fun x => ?_, fun x z hx => liftH_out v H (Or.inl hx), fun x hx => ?_⟩
  · by_cases hx : x ∈ v.E
    · rw [liftH_out v H (Or.inl hx), liftH_out v H (Or.inr hx)]
    by_cases hz : z ∈ v.E
    · rw [liftH_out v H (Or.inr hz), liftH_out v H (Or.inl hz)]
    obtain ⟨a, rfl⟩ := ep_surj v hx
    obtain ⟨b, rfl⟩ := ep_surj v hz
    rw [liftH_ep, liftH_ep, hs]
  · by_cases hx : x ∈ v.E
    · exact liftH_out v H (Or.inl hx)
    obtain ⟨a, rfl⟩ := ep_surj v hx
    rw [liftH_ep, hl]
  · obtain ⟨a, rfl⟩ := ep_surj v hx
    rw [row_liftH, card_map, hdeg]; rfl

theorem toPos_mem {H : Fin n → Fin n → Bool} (hH : H ∈ DegSeqGraphs v.residual (v.resDeg d)) :
    toPos v H ∈ graphsOf v.m (ypos v d) := by
  obtain ⟨hs, hl, hz, hdeg⟩ := (mem_DSG v d).1 hH
  refine mem_graphsOf.2 ⟨fun a b => hs _ _, fun a => hl _, fun a => ?_⟩
  have hrow : (univ.filter fun z => H (ep v a) z = true) =
      (univ.filter fun b => H (ep v a) (ep v b) = true).map ⟨ep v, ep_inj v⟩ := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro h
      by_cases hzE : z ∈ v.E
      · rw [hs, hz z _ hzE] at h; exact absurd h Bool.false_ne_true
      · obtain ⟨b, rfl⟩ := ep_surj v hzE
        exact ⟨b, h, rfl⟩
    · rintro ⟨b, hb, rfl⟩; exact hb
  have := hdeg (ep v a) (ep_notE v a)
  rw [hrow, card_map] at this
  exact this

theorem liftH_toPos {H : Fin n → Fin n → Bool} (hH : H ∈ DegSeqGraphs v.residual (v.resDeg d)) :
    liftH v (toPos v H) = H := by
  obtain ⟨hs, -, hz, -⟩ := (mem_DSG v d).1 hH
  funext x z
  by_cases hx : x ∈ v.E
  · rw [liftH_out v _ (Or.inl hx), hz x z hx]
  by_cases hzE : z ∈ v.E
  · rw [liftH_out v _ (Or.inr hzE), hs, hz z x hzE]
  obtain ⟨a, rfl⟩ := ep_surj v hx
  obtain ⟨b, rfl⟩ := ep_surj v hzE
  rw [liftH_ep]; rfl

/-! ### Completions -/

variable {v d}

theorem toPos_compl (hv : v.Consistent d) {G : Fin n → Fin n → Bool} (hG : G ∈ v.completions d) :
    toPos v G ∈ graphsOf v.m (ypos v d) ∧ v.fill (liftH v (toPos v G)) = G := by
  rw [(completions_eq_fill d v hv).1] at hG
  obtain ⟨H, hH, rfl⟩ := mem_image.1 hG
  rw [toPos_fill]
  exact ⟨toPos_mem v d hH, by rw [liftH_toPos v d hH]⟩

theorem fill_mem (hv : v.Consistent d) {H : Fin v.m → Fin v.m → Bool} (hH : H ∈ graphsOf v.m (ypos v d)) :
    v.fill (liftH v H) ∈ v.completions d := by
  rw [(completions_eq_fill d v hv).1]
  exact mem_image_of_mem _ (liftH_mem v d hH)

/-- **The number of completions** is the count of the position degrees. -/
theorem card_completions (hv : v.Consistent d) : (v.completions d).card = gc v.m (ypos v d) := by
  rw [gc_eq_card]
  refine card_nbij' (toPos v) (fun H => v.fill (liftH v H)) (fun G hG => (toPos_compl hv hG).1)
    (fun H hH => fill_mem hv hH) (fun G hG => (toPos_compl hv hG).2) (fun H hH => ?_)
  show toPos v (v.fill (liftH v H)) = H
  rw [toPos_fill, toPos_liftH]

/-- The index of a completion: the rank of its position graph. -/
noncomputable def bidx (v : RegNode n) (d : ℕ) (G : Fin n → Fin n → Bool) : ℕ := rank v.m (ypos v d) (toPos v G)

theorem bidx_lt (hv : v.Consistent d) {G : Fin n → Fin n → Bool} (hG : G ∈ v.completions d) :
    bidx v d G < (v.completions d).card := by
  rw [card_completions hv]; exact (rank_spec (toPos_compl hv hG).1).1

theorem fill_unrank_bidx (hv : v.Consistent d) {G : Fin n → Fin n → Bool} (hG : G ∈ v.completions d) :
    v.fill (liftH v (unrank v.m (ypos v d) (bidx v d G))) = G := by
  unfold bidx
  rw [(rank_spec (toPos_compl hv hG).1).2, (toPos_compl hv hG).2]

theorem bidx_inj (hv : v.Consistent d) : Set.InjOn (bidx v d) (v.completions d : Set _) := by
  intro G₁ h₁ G₂ h₂ h
  rw [← fill_unrank_bidx hv h₁, ← fill_unrank_bidx hv h₂, h]

theorem ypos_lt (hv : v.Consistent d) (hne : (v.completions d).Nonempty) (a : Fin v.m) : ypos v d a < v.m := by
  obtain ⟨G, hG⟩ := hne
  obtain ⟨hH, -⟩ := toPos_compl hv hG
  obtain ⟨-, hl, hdeg⟩ := mem_graphsOf.1 hH
  rw [← hdeg a]
  calc (univ.filter fun b => toPos v G a b = true).card ≤ (univ.erase a).card := by
        refine card_le_card fun b hb => ?_
        rw [mem_filter] at hb
        refine mem_erase.2 ⟨fun hba => ?_, mem_univ _⟩
        rw [hba, hl] at hb; exact Bool.false_ne_true hb.2
    _ < v.m := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; have := a.2; omega

/-! ### Encodings -/

variable (v)

/-- `encA` as a double sum. -/
theorem encA_eq (X : Fin n → Fin n → Bool) :
    encA X = ∑ i : Fin n, ∑ j : Fin n, (X i j).toNat * 2 ^ ((i : ℕ) * n + j) := by
  unfold encA
  rw [← Fin.sum_univ_eq_sum_range (fun t => (if h : t < n * n then X ⟨t / n, Nat.div_lt_of_lt_mul h⟩
    ⟨t % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h))⟩ else false).toNat * 2 ^ t) (n * n),
    ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun t => ?_
  rw [finProdFinEquiv_symm_apply, dif_pos t.2]
  simp only [Fin.coe_divNat, Fin.coe_modNat]
  congr 2
  exact (Nat.div_add_mod' (t : ℕ) n).symm

/-- The vertex positions as a function on `ℕ`. -/
def posN (i : ℕ) : ℕ := ((posL v).map Fin.val).getD i 0

theorem posN_ep (a : Fin v.m) : posN v a = ep v a := by
  unfold posN ep
  have ha : (a : ℕ) < (posL v).length := by rw [length_posL]; exact a.2
  rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map]
  rfl

theorem sum_ep (F : Fin n → ℕ) (hF : ∀ x, x ∈ v.E → F x = 0) : ∑ x, F x = ∑ a : Fin v.m, F (ep v a) := by
  rw [← Finset.sum_image (s := univ) (g := ep v) (fun a _ b _ h => ep_inj v h)]
  symm
  refine Finset.sum_subset (subset_univ _) fun x _ hx => hF x ?_
  by_contra hE
  obtain ⟨a, rfl⟩ := ep_surj v hE
  exact hx (mem_image_of_mem _ (mem_univ a))

/-- **The encoding of a lifted graph** is the sum over its position edges. -/
theorem encA_liftH (H : Fin v.m → Fin v.m → Bool) : encA (liftH v H) = encOff (posN v) n 0 H := by
  rw [encA_eq]
  unfold encOff
  rw [sum_ep v _ fun x hx => Finset.sum_eq_zero fun z _ => by rw [liftH_out v H (Or.inl hx)]; simp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_ep v _ fun z hz => by rw [liftH_out v H (Or.inr hz)]; simp]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [liftH_ep, zero_add, zero_add, posN_ep, posN_ep]

/-- **The encoding of a filled graph** when the undecided entries are `false`. -/
theorem encA_fill (hoff : ∀ i j, i ∉ v.E → j ∉ v.E → v.A i j = false) (H : Fin v.m → Fin v.m → Bool) :
    encA (v.fill (liftH v H)) = encA v.A + encA (liftH v H) := by
  rw [encA_eq, encA_eq, encA_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold RegNode.fill
  split_ifs with h
  · rw [liftH_out v H h]; simp
  · simp only [not_or] at h
    rw [hoff i j h.1 h.2]; simp

end BaseNode

namespace FullParams

variable (Θ : FullParams) {n : ℕ} (d : ℕ)

/-- **At visitable nodes the undecided entries are `false`.** -/
theorem visitable_offE {v : RegNode n} (h : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v) :
    ∀ i j, i ∉ v.E → j ∉ v.E → v.A i j = false := by
  induction h with
  | root => intro i j _ _; rfl
  | @child w c _ _ hc ih =>
    intro i j hi hj
    change c ∈ RegNode.children d (Θ.rule d) w at hc
    unfold RegNode.children at hc
    split_ifs at hc with hne
    · obtain ⟨S, -, rfl⟩ := Finset.mem_image.1 hc
      simp only [RegNode.expose, Finset.mem_insert, not_or] at hi hj ⊢
      rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto)]
      exact ih i j hi.2 hj.2
    · simp at hc

end FullParams

end RegularSampling
