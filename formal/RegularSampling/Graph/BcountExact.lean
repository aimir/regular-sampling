/-
  The exact inverse count of FB's d-switchings: `bcount t π′` (the number of d-switchings from stratum `t` landing on
  `π′`) equals the number of inverse tuples `(p₁, p₃, p₂, p₄)` at `π′` whose re-pairing `π` lies in stratum `t` and
  switches back to `π′` (`fb_bcount_eq`). The tuples range over `M⁴` points, so the count is computable in polynomial
  time.
-/
import RegularSampling.Graph.Inverse

namespace RegularSampling

namespace DegSeq

variable {n : ℕ} (D : DegSeq n)

/-- The re-pairing of an inverse tuple `(p₁, p₃, p₂, p₄)` at `π′`. -/
def dInvList (π' : D.Pairing) (q : D.DSlot) : List (Fin D.M × Fin D.M) :=
  [(q.1, q.2.2.1), (q.2.1, q.2.2.2), (π' q.1, π' q.2.2.1), (π' q.2.1, π' q.2.2.2)]

/-- The forward slot of an inverse tuple. -/
def dInvFwd (π' : D.Pairing) (q : D.DSlot) : D.DSlot := (q.1, q.2.1, π' q.1, π' q.2.1)

open Classical in
/-- An inverse tuple whose re-pairing lies in stratum `t` and switches back to `π′`. -/
def DInvOK (t : Option ℕ) (π' : D.Pairing) (q : D.DSlot) : Prop :=
  [q.1, q.2.2.1, q.2.1, q.2.2.2, π' q.1, π' q.2.2.1, π' q.2.1, π' q.2.2.2].Nodup ∧
    D.fbSystem.stratum (D.repair π' (D.dInvList π' q)) = t ∧ D.dInvFwd π' q ∈ D.dslots (D.repair π' (D.dInvList π' q)) ∧
    D.dmove (D.repair π' (D.dInvList π' q)) (D.dInvFwd π' q) = some π'

theorem pairPoints_dList (π' : D.Pairing) (q : D.DSlot) : pairPoints (D.dInvList π' q) =
    [q.1, q.2.2.1, q.2.1, q.2.2.2, π' q.1, π' q.2.2.1, π' q.2.1, π' q.2.2.2] := by
  simp [dInvList, pairPoints]

/-- A forward d-switching landing on `π′` is recovered from its inverse tuple. -/
theorem dfwd_spec {π π' : D.Pairing} (hπ : π ∈ D.pairings) {z : D.DSlot} (hz : z ∈ D.dslots π)
    (hmv : D.dmove π z = some π') :
    [z.1, π z.1, z.2.1, π z.2.1, π' z.1, π' (π z.1), π' z.2.1, π' (π z.2.1)].Nodup ∧
      D.repair π' (D.dInvList π' (z.1, z.2.1, π z.1, π z.2.1)) = π ∧ D.dInvFwd π' (z.1, z.2.1, π z.1, π z.2.1) = z := by
  classical
  obtain ⟨p1, p3, p5, p7⟩ := z
  have hinv := fun p => (mem_pairings.1 hπ p).1
  simp only [dslots, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  obtain ⟨h13, hu3, hv4, huv, -⟩ := hz
  unfold dmove at hmv
  split_ifs at hmv with hv
  have hπ' : π' = D.repair π [(p1, p5), (p3, p7), (π p1, π p5), (π p3, π p7)] := (Option.some.inj hmv).symm
  simp only [dvalid, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
  obtain ⟨⟨⟨n1, n2, n3, n4, n5⟩, ⟨n6, n7, n8, n9⟩, ⟨n10, n11, n12⟩, ⟨n13, n14⟩, n15, -⟩, -⟩ := hv
  have h24 : π p1 ≠ π p3 := fun e => h13 (by rw [← hinv p1, e, hinv])
  have hnd : (pairPoints [(p1, p5), (p3, p7), (π p1, π p5), (π p3, π p7)]).Nodup := by
    simp only [pairPoints, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    constructorm* _ ∧ _
    all_goals first | trivial | (intro e; grind)
  have r1 := repair_pair π _ hnd (p1, p5) (by simp)
  have r3 := repair_pair π _ hnd (p3, p7) (by simp)
  have r5 := repair_pair π _ hnd (π p1, π p5) (by simp)
  have r7 := repair_pair π _ hnd (π p3, π p7) (by simp)
  rw [← hπ'] at r1 r3 r5 r7
  simp only at r1 r3 r5 r7
  have hnd2 : [p1, π p1, p3, π p3, p5, π p5, p7, π p7].Nodup := by
    simp only [pairPoints, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true,
      and_true] at hnd ⊢
    constructorm* _ ∧ _
    all_goals first | trivial | (intro e; grind)
  refine ⟨by simp only [r1.1, r5.1, r3.1, r7.1]; exact hnd2, ?_, by simp only [dInvFwd, r1.1, r3.1]⟩
  refine repair_eq_of hπ _ (by rw [pairPoints_dList]; simp only [r1.1, r5.1, r3.1, r7.1]; exact hnd2) ?_ ?_
  · intro ab hab
    simp only [dInvList, r1.1, r5.1, r3.1, r7.1, List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl | rfl <;> simp [hinv]
  · intro p hp
    rw [pairPoints_dList] at hp
    simp only [r1.1, r5.1, r3.1, r7.1] at hp
    rw [hπ', repair_other]
    intro ab hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hab hp
    rcases hab with rfl | rfl | rfl | rfl <;> simp only <;> constructor <;> intro e <;> apply hp <;> simp [e]

open Classical in
/-- **The exact inverse count** of FB's d-switchings. -/
theorem fb_bcount_eq {π' : D.Pairing} (hπ' : π' ∈ D.pairings) (t : Option ℕ) :
    D.fbSystem.bcount t π' = ((Finset.univ : Finset D.DSlot).filter (D.DInvOK t π')).card := by
  have hinv' := fun p => (mem_pairings.1 hπ' p).1
  unfold SwitchSystem.bcount
  refine Finset.card_bij' (fun (a : Σ _ : D.Pairing, D.DSlot) _ => (a.2.1, a.2.2.1, a.1 a.2.1, a.1 a.2.2.1))
    (fun q _ => (⟨D.repair π' (D.dInvList π' q), D.dInvFwd π' q⟩ : Σ _ : D.Pairing, D.DSlot)) ?_ ?_ ?_ ?_
  · rintro ⟨π, z⟩ ha
    simp only [Finset.mem_filter, Finset.mem_sigma] at ha
    obtain ⟨⟨hπ, hz⟩, hst, hmv⟩ := ha
    change π ∈ D.pairings at hπ
    change z ∈ D.dslots π at hz
    change D.dmove π z = some π' at hmv
    obtain ⟨hnd, hrep, hfwd⟩ := D.dfwd_spec hπ hz hmv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, DInvOK]
    refine ⟨hnd, ?_⟩
    rw [hrep, hfwd]
    exact ⟨hst, hz, hmv⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, DInvOK] at hq
    obtain ⟨hnd, hst, hz, hmv⟩ := hq
    simp only [Finset.mem_filter, Finset.mem_sigma]
    refine ⟨⟨?_, hz⟩, hst, hmv⟩
    refine repair_mem_pairings hπ' _ (by rw [pairPoints_dList]; exact hnd) ?_
    intro p hp
    rw [pairPoints_dList] at hp ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hinv']
  · rintro ⟨π, z⟩ ha
    simp only [Finset.mem_filter, Finset.mem_sigma] at ha
    obtain ⟨⟨hπ, hz⟩, -, hmv⟩ := ha
    obtain ⟨-, hrep, hfwd⟩ := D.dfwd_spec hπ hz hmv
    simp only [hrep, hfwd]
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, DInvOK] at hq
    have hnd := hq.1
    rw [← pairPoints_dList] at hnd
    have r1 := repair_pair π' _ hnd (q.1, q.2.2.1) (by simp [dInvList])
    have r3 := repair_pair π' _ hnd (q.2.1, q.2.2.2) (by simp [dInvList])
    simp only [dInvFwd, r1.1, r3.1]

/-! ### FB′ -/

/-- The re-pairing of an inverse l-tuple `(p₁, p₂, p₄)` at `π′`. -/
def lInvList (π' : D.Pairing) (q : D.LSlot) : List (Fin D.M × Fin D.M) :=
  [(q.1, q.2.1), (π' q.1, q.2.2), (π' q.2.1, π' q.2.2)]

/-- The forward l-slot of an inverse tuple. -/
def lInvFwd (π' : D.Pairing) (q : D.LSlot) : D.LSlot := (q.1, π' q.1, π' q.2.1)

theorem pairPoints_lInvList (π' : D.Pairing) (q : D.LSlot) : pairPoints (D.lInvList π' q) =
    [q.1, q.2.1, π' q.1, q.2.2, π' q.2.1, π' q.2.2] := by
  simp [lInvList, pairPoints]

open Classical in
/-- An inverse l-tuple whose re-pairing (with loops) lies in stratum `t` and switches back to `π′`. -/
def LInvOK (t : Option (ℕ × ℕ)) (π' : D.Pairing) (q : D.LSlot) : Prop :=
  [q.1, q.2.1, π' q.1, q.2.2, π' q.2.1, π' q.2.2].Nodup ∧
    D.fbpSystem.stratum (D.repair π' (D.lInvList π' q)) = t ∧ 0 < D.loops (D.repair π' (D.lInvList π' q)) ∧
    D.lInvFwd π' q ∈ D.lslots (D.repair π' (D.lInvList π' q)) ∧
    D.lmove (D.repair π' (D.lInvList π' q)) (D.lInvFwd π' q) = some π'

open Classical in
/-- An inverse d-tuple whose loop-free re-pairing lies in FB′'s stratum `t` and switches back to `π′`. -/
def DInvOKp (t : Option (ℕ × ℕ)) (π' : D.Pairing) (q : D.DSlot) : Prop :=
  [q.1, q.2.2.1, q.2.1, q.2.2.2, π' q.1, π' q.2.2.1, π' q.2.1, π' q.2.2.2].Nodup ∧
    D.fbpSystem.stratum (D.repair π' (D.dInvList π' q)) = t ∧ D.loops (D.repair π' (D.dInvList π' q)) = 0 ∧
    D.dInvFwd π' q ∈ D.dslots (D.repair π' (D.dInvList π' q)) ∧
    D.dmove (D.repair π' (D.dInvList π' q)) (D.dInvFwd π' q) = some π'

/-- A forward l-switching landing on `π′` is recovered from its inverse tuple. -/
theorem lfwd_spec {π π' : D.Pairing} (hπ : π ∈ D.pairings) {z : D.LSlot} (hz : z ∈ D.lslots π)
    (hmv : D.lmove π z = some π') :
    [z.1, π z.1, π' z.1, π z.2.1, π' (π z.1), π' (π z.2.1)].Nodup ∧
      D.repair π' (D.lInvList π' (z.1, π z.1, π z.2.1)) = π ∧ D.lInvFwd π' (z.1, π z.1, π z.2.1) = z := by
  classical
  obtain ⟨p1, p3, p5⟩ := z
  have hinv := fun p => (mem_pairings.1 hπ p).1
  have hfix := fun p => (mem_pairings.1 hπ p).2
  simp only [lslots, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  unfold lmove at hmv
  split_ifs at hmv with hv
  have hπ' : π' = D.repair π [(p1, p3), (π p1, p5), (π p3, π p5)] := (Option.some.inj hmv).symm
  simp only [lvalid, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
  obtain ⟨⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10, -⟩, -⟩ := hv
  have h12 : p1 ≠ π p1 := fun e => hfix p1 e.symm
  have hnd : (pairPoints [(p1, p3), (π p1, p5), (π p3, π p5)]).Nodup := by
    simp only [pairPoints, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    constructorm* _ ∧ _
    all_goals first | trivial | (intro e; grind)
  have r1 := repair_pair π _ hnd (p1, p3) (by simp)
  have r2 := repair_pair π _ hnd (π p1, p5) (by simp)
  have r4 := repair_pair π _ hnd (π p3, π p5) (by simp)
  rw [← hπ'] at r1 r2 r4
  simp only at r1 r2 r4
  have hnd2 : [p1, π p1, p3, π p3, p5, π p5].Nodup := by
    simp only [pairPoints, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true,
      and_true] at hnd ⊢
    constructorm* _ ∧ _
    all_goals first | trivial | (intro e; grind)
  refine ⟨by simp only [r1.1, r2.1, r4.1]; exact hnd2, ?_, by simp only [lInvFwd, r1.1, r2.1]⟩
  refine repair_eq_of hπ _ (by rw [pairPoints_lInvList]; simp only [r1.1, r2.1, r4.1]; exact hnd2) ?_ ?_
  · intro ab hab
    simp only [lInvList, r1.1, r2.1, r4.1, List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl <;> simp [hinv]
  · intro p hp
    rw [pairPoints_lInvList] at hp
    simp only [r1.1, r2.1, r4.1] at hp
    rw [hπ', repair_other]
    intro ab hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hab hp
    rcases hab with rfl | rfl | rfl <;> simp only <;> constructor <;> intro e <;> apply hp <;> simp [e]

theorem fbp_inl_mem {π : D.Pairing} {z : D.LSlot} :
    (Sum.inl z : D.PSlot) ∈ D.fbpSystem.slots π ↔ 0 < D.loops π ∧ z ∈ D.lslots π := by
  simp only [fbpSystem]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem fbp_inr_mem {π : D.Pairing} {z : D.DSlot} :
    (Sum.inr z : D.PSlot) ∈ D.fbpSystem.slots π ↔ D.loops π = 0 ∧ z ∈ D.dslots π := by
  simp only [fbpSystem]
  split_ifs with h
  · simp; omega
  · simp; omega

open Classical in
/-- **The exact inverse count** of FB′'s switchings: inverse l-tuples (re-pairings with loops) plus inverse d-tuples
(loop-free re-pairings). -/
theorem fbp_bcount_eq {π' : D.Pairing} (hπ' : π' ∈ D.pairings) (t : Option (ℕ × ℕ)) :
    D.fbpSystem.bcount t π' = ((Finset.univ : Finset D.LSlot).filter (D.LInvOK t π')).card +
      ((Finset.univ : Finset D.DSlot).filter (D.DInvOKp t π')).card := by
  have hinv' := fun p => (mem_pairings.1 hπ' p).1
  let P : D.LSlot ⊕ D.DSlot → Prop := fun s => match s with
    | .inl q => D.LInvOK t π' q
    | .inr q => D.DInvOKp t π' q
  have hsplit : ((Finset.univ : Finset (D.LSlot ⊕ D.DSlot)).filter P) =
      ((Finset.univ : Finset D.LSlot).filter (D.LInvOK t π')).disjSum
        ((Finset.univ : Finset D.DSlot).filter (D.DInvOKp t π')) := by
    ext s; rcases s with q | q <;> simp [P]
  rw [← Finset.card_disjSum, ← hsplit]
  unfold SwitchSystem.bcount
  refine Finset.card_bij' (fun (a : Σ _ : D.Pairing, D.PSlot) _ => match a.2 with
      | .inl z => (Sum.inl (z.1, a.1 z.1, a.1 z.2.1) : D.LSlot ⊕ D.DSlot)
      | .inr z => Sum.inr (z.1, z.2.1, a.1 z.1, a.1 z.2.1))
    (fun s _ => match s with
      | .inl q => (⟨D.repair π' (D.lInvList π' q), Sum.inl (D.lInvFwd π' q)⟩ : Σ _ : D.Pairing, D.PSlot)
      | .inr q => ⟨D.repair π' (D.dInvList π' q), Sum.inr (D.dInvFwd π' q)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨π, s⟩ ha
    simp only [Finset.mem_filter, Finset.mem_sigma] at ha
    obtain ⟨⟨hπ, hs⟩, hst, hmv⟩ := ha
    change π ∈ D.pairings at hπ
    rcases s with z | z
    · rw [fbp_inl_mem] at hs
      change D.lmove π z = some π' at hmv
      obtain ⟨hnd, hrep, hfwd⟩ := D.lfwd_spec hπ hs.2 hmv
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      show D.LInvOK t π' _
      refine ⟨hnd, ?_⟩
      rw [hrep, hfwd]
      exact ⟨hst, hs.1, hs.2, hmv⟩
    · rw [fbp_inr_mem] at hs
      change D.dmove π z = some π' at hmv
      obtain ⟨hnd, hrep, hfwd⟩ := D.dfwd_spec hπ hs.2 hmv
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      show D.DInvOKp t π' _
      refine ⟨hnd, ?_⟩
      rw [hrep, hfwd]
      exact ⟨hst, hs.1, hs.2, hmv⟩
  · rintro (q | q) hq
    · have hq' : D.LInvOK t π' q := (Finset.mem_filter.1 hq).2
      obtain ⟨hnd, hst, hl, hz, hmv⟩ := hq'
      simp only [Finset.mem_filter, Finset.mem_sigma]
      refine ⟨⟨?_, D.fbp_inl_mem.2 ⟨hl, hz⟩⟩, hst, hmv⟩
      refine repair_mem_pairings hπ' _ (by rw [pairPoints_lInvList]; exact hnd) ?_
      intro p hp
      rw [pairPoints_lInvList] at hp ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hinv']
    · have hq' : D.DInvOKp t π' q := (Finset.mem_filter.1 hq).2
      obtain ⟨hnd, hst, hl, hz, hmv⟩ := hq'
      simp only [Finset.mem_filter, Finset.mem_sigma]
      refine ⟨⟨?_, D.fbp_inr_mem.2 ⟨hl, hz⟩⟩, hst, hmv⟩
      refine repair_mem_pairings hπ' _ (by rw [pairPoints_dList]; exact hnd) ?_
      intro p hp
      rw [pairPoints_dList] at hp ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hinv']
  · rintro ⟨π, s⟩ ha
    simp only [Finset.mem_filter, Finset.mem_sigma] at ha
    obtain ⟨⟨hπ, hs⟩, -, hmv⟩ := ha
    rcases s with z | z
    · obtain ⟨-, hrep, hfwd⟩ := D.lfwd_spec hπ (D.fbp_inl_mem.1 hs).2 hmv
      simp only [hrep, hfwd]
    · obtain ⟨-, hrep, hfwd⟩ := D.dfwd_spec hπ (D.fbp_inr_mem.1 hs).2 hmv
      simp only [hrep, hfwd]
  · rintro (q | q) hq
    · have hq' : D.LInvOK t π' q := (Finset.mem_filter.1 hq).2
      have hnd := hq'.1
      rw [← pairPoints_lInvList] at hnd
      have r1 := repair_pair π' _ hnd (q.1, q.2.1) (by simp [lInvList])
      have r2 := repair_pair π' _ hnd (π' q.1, q.2.2) (by simp [lInvList])
      simp only [lInvFwd, r1.1, r2.1, r1.2]
    · have hq' : D.DInvOKp t π' q := (Finset.mem_filter.1 hq).2
      have hnd := hq'.1
      rw [← pairPoints_dList] at hnd
      have r1 := repair_pair π' _ hnd (q.1, q.2.2.1) (by simp [dInvList])
      have r3 := repair_pair π' _ hnd (q.2.1, q.2.2.2) (by simp [dInvList])
      simp only [dInvFwd, r1.1, r3.1]

end DegSeq

end RegularSampling
