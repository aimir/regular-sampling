/-
  M5, switching samplers: the setup's values at a node are those of the residual degree sequence `resDS d v`
  (owners, number of points, `M₂`, the largest degree, `Σ [y]₂²`, `|R|` and the cap `J`).
-/
import RegularSampling.Full.FBSetup
import RegularSampling.Full.Algorithm

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp

noncomputable section

/-! ### Sums over the residual set as sums over `range n` -/

theorem inRN_val {n : ℕ} (D : DegSeq n) (i : Fin n) : D.inRN i = decide (i ∈ D.R) := by
  simp [DegSeq.inRN, i.2]

theorem yN_val {n : ℕ} (D : DegSeq n) (i : Fin n) : D.yN i = D.y i := by simp [DegSeq.yN, i.2]

theorem sum_R_eq {n : ℕ} (D : DegSeq n) (g : ℕ → ℕ) :
    ∑ j ∈ D.R, g (D.y j) = ∑ j ∈ Finset.range n, if D.inRN j then g (D.yN j) else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => if D.inRN j then g (D.yN j) else 0) n]
  simp only [inRN_val, yN_val, decide_eq_true_eq]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem card_R_eq {n : ℕ} (D : DegSeq n) : D.R.card = Nat.count (fun j => D.inRN j = true) n := by
  rw [Nat.count_eq_card_filter_range, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact sum_R_eq D (fun _ => 1)

theorem accDL_eq_sup (inR : ℕ → Bool) (y : ℕ → ℕ) : ∀ J, accDL inR y J = ((Finset.range J).filter fun j => inR j).sup y
  | 0 => by simp [accDL]
  | J + 1 => by
    rw [accDL, accDL_eq_sup inR y J, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.sup_insert, max_comm]
    · rfl

theorem maxDeg_eq {n : ℕ} (D : DegSeq n) : D.maxDeg = accDL D.inRN D.yN n := by
  rw [accDL_eq_sup, DegSeq.maxDeg]
  have hmap : D.R.map Fin.valEmbedding = (Finset.range n).filter fun j => D.inRN j := by
    ext j
    simp only [Finset.mem_map, Fin.valEmbedding_apply, Finset.mem_filter, Finset.mem_range, DegSeq.inRN,
      decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i.2, i.2, hi⟩
    · rintro ⟨h, h', hj'⟩; exact ⟨⟨j, h⟩, hj', rfl⟩
  rw [← hmap, Finset.sup_map]
  exact Finset.sup_congr rfl fun i _ => (yN_val D i).symm

theorem M2_eq {n : ℕ} (D : DegSeq n) : D.M2 = accM2 D.inRN D.yN n := sum_R_eq D (fun x => x * (x - 1))

theorem sumSq_eq {n : ℕ} (D : DegSeq n) : D.sumSq = accSQ D.inRN D.yN n := by
  rw [DegSeq.sumSq, accSQ]
  have := sum_R_eq D (fun x => x * (x - 1) * (x * (x - 1)))
  rw [← this]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem capJ_eq {n : ℕ} (D : DegSeq n) :
    D.capJ = capOf (accM2 D.inRN D.yN n) (ownL D.inRN D.yN n).length (Nat.count (fun j => D.inRN j = true) n) := by
  rw [DegSeq.capJ, DegSeq.logm, capOf, ← M2_eq, ← D.M_eq_length, ← card_R_eq, sq, sq]
  ring

/-! ### Agreement below `J` -/

theorem ownL_congr {inR inR' : ℕ → Bool} {y y' : ℕ → ℕ} {J : ℕ} (h1 : ∀ j < J, inR j = inR' j)
    (h2 : ∀ j < J, y j = y' j) : ownL inR y J = ownL inR' y' J := by
  unfold ownL
  refine List.flatMap_congr fun j hj => ?_
  rw [List.mem_range] at hj
  rw [h1 j hj, h2 j hj]

theorem accM2_congr {inR inR' : ℕ → Bool} {y y' : ℕ → ℕ} {J : ℕ} (h1 : ∀ j < J, inR j = inR' j)
    (h2 : ∀ j < J, y j = y' j) : accM2 inR y J = accM2 inR' y' J :=
  Finset.sum_congr rfl fun j hj => by rw [Finset.mem_range] at hj; rw [h1 j hj, h2 j hj]

theorem accSQ_congr {inR inR' : ℕ → Bool} {y y' : ℕ → ℕ} {J : ℕ} (h1 : ∀ j < J, inR j = inR' j)
    (h2 : ∀ j < J, y j = y' j) : accSQ inR y J = accSQ inR' y' J :=
  Finset.sum_congr rfl fun j hj => by rw [Finset.mem_range] at hj; rw [h1 j hj, h2 j hj]

theorem accDL_congr {inR inR' : ℕ → Bool} {y y' : ℕ → ℕ} : ∀ {J : ℕ}, (∀ j < J, inR j = inR' j) →
    (∀ j < J, y j = y' j) → accDL inR y J = accDL inR' y' J
  | 0, _, _ => rfl
  | J + 1, h1, h2 => by
    simp only [accDL]
    rw [h1 J (by omega), h2 J (by omega),
      accDL_congr (fun j hj => h1 j (by omega)) (fun j hj => h2 j (by omega))]

theorem count_congr' {p q : ℕ → Bool} : ∀ {J : ℕ}, (∀ j < J, p j = q j) →
    Nat.count (fun j => p j = true) J = Nat.count (fun j => q j = true) J
  | 0, _ => by simp
  | J + 1, h => by
    rw [Nat.count_succ, Nat.count_succ, count_congr' (fun j hj => h j (by omega)), h J (by omega)]

/-! ### At a node -/

theorem sInR_node {n : ℕ} (d : ℕ) (v : RegNode n) {j : ℕ} (hj : j < n) :
    sInR (encE v.E) j = (resDS d v).inRN j := by
  have := encE_bit v.E ⟨j, hj⟩
  simp only at this
  simp only [sInR, this, DegSeq.inRN, resDS, RegNode.residual, Finset.mem_sdiff, Finset.mem_univ, true_and, hj,
    exists_true_left]
  by_cases h : (⟨j, hj⟩ : Fin n) ∈ v.E <;> simp [h]

theorem sY_node {n : ℕ} (d : ℕ) (v : RegNode n) {j : ℕ} (hj : j < n) :
    sY n d (encE v.E) (encA v.A) j = (resDS d v).yN j := by
  have := rdC_enc v ⟨j, hj⟩
  simp only at this
  simp only [sY, this, DegSeq.yN, hj, dif_pos, resDS]
  rfl

/-- The node's owner list. -/
theorem ownL_node {n : ℕ} (d : ℕ) (v : RegNode n) :
    ownL (sInR (encE v.E)) (sY n d (encE v.E) (encA v.A)) n = ownL (resDS d v).inRN (resDS d v).yN n :=
  ownL_congr (fun j hj => sInR_node d v hj) (fun j hj => sY_node d v hj)

/-- **The setup's output at a node**, in terms of the residual degree sequence. -/
theorem sOut_node {n : ℕ} (d : ℕ) (v : RegNode n) :
    sOut n d (encE v.E) (encA v.A) =
      sS n d (encE v.E) (encA v.A) 0 0 0 0 0 0 0 0
        (arr (n + 1) (ownF (ownL (resDS d v).inRN (resDS d v).yN n)) (resDS d v).M) (n + 1) (resDS d v).M 0 0 0
        (resDS d v).M2 (resDS d v).maxDeg (resDS d v).sumSq (resDS d v).R.card (resDS d v).capJ 0 := by
  have h1 : ∀ j < n, sInR (encE v.E) j = (resDS d v).inRN j := fun j hj => sInR_node d v hj
  have h2 : ∀ j < n, sY n d (encE v.E) (encA v.A) j = (resDS d v).yN j := fun j hj => sY_node d v hj
  rw [sOut, ownL_congr h1 h2, accM2_congr h1 h2, accSQ_congr h1 h2, accDL_congr h1 h2, count_congr' h1,
    ← DegSeq.M_eq_length, ← M2_eq, ← sumSq_eq, ← maxDeg_eq, ← card_R_eq, capJ_eq, ← M2_eq, ← DegSeq.M_eq_length,
    ← card_R_eq]

theorem sbnd_node {n : ℕ} (d : ℕ) (v : RegNode n) (hd : d ≤ n) : SBnd n d (encE v.E) (encA v.A) :=
  ⟨hd, encE_lt v.E, encA_lt v.A⟩

end

end FullParams

end RegularSampling
