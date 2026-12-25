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

end DegSeq

end RegularSampling
