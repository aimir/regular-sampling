/-
  Counting for FB-SUCC′ (full_proof.md III.1): every forward switching landing on `π′` is recovered from an inverse
  tuple at `π′`, so `b(π′) ≤ M₂²` (d-switchings) and `b(π′) ≤ M₂ M` (l-switchings); and the forward counts of
  Lemmas FB-F and FB-L (forward), by crude counting of the invalid slots.
-/
import RegularSampling.Graph.Inverse

namespace RegularSampling

namespace DegSeq

variable {n : ℕ} {D : DegSeq n}

/-! ### Forward switchings are recovered from inverse tuples -/

/-- A valid d-switching, read backwards from its result `π′`. -/
theorem dmove_back {π : D.Pairing} (hπ : π ∈ D.pairings) {z : D.DSlot} (hz : z ∈ D.dslots π)
    (hv : D.dvalid π z) :
    let π' := D.repair π [(z.1, z.2.2.1), (z.2.1, z.2.2.2), (π z.1, π z.2.2.1), (π z.2.1, π z.2.2.2)]
    π' z.1 = z.2.2.1 ∧ π' z.2.1 = z.2.2.2 ∧
      π = D.repair π' [(z.1, π z.1), (z.2.1, π z.2.1), (z.2.2.1, π' (π z.1)), (z.2.2.2, π' (π z.2.1))] := by
  classical
  obtain ⟨p1, p3, p5, p7⟩ := z
  dsimp only
  simp only [dslots, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  obtain ⟨h13, hu3, hv4, huv, h2⟩ := hz
  simp only [dvalid] at hv
  obtain ⟨hnd, -⟩ := hv
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hinv := fun p => (mem_pairings.1 hπ p).1
  have i1 := hinv p1
  have i3 := hinv p3
  have i5 := hinv p5
  have i7 := hinv p7
  set l : List (Fin D.M × Fin D.M) := [(p1, p5), (p3, p7), (π p1, π p5), (π p3, π p7)] with hl_def
  have hpts : pairPoints l = [p1, p5, p3, p7, π p1, π p5, π p3, π p7] := by
    simp [l, pairPoints]
  have hnodup : (pairPoints l).Nodup := by
    rw [hpts]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    grind
  have r1 := repair_pair π l hnodup (p1, p5) (by simp [l])
  have r3 := repair_pair π l hnodup (p3, p7) (by simp [l])
  have r5 := repair_pair π l hnodup (π p1, π p5) (by simp [l])
  have r7 := repair_pair π l hnodup (π p3, π p7) (by simp [l])
  simp only at r1 r3 r5 r7
  refine ⟨r1.1, r3.1, ?_⟩
  rw [r5.1, r7.1]
  refine (repair_eq_of hπ _ ?_ ?_ ?_).symm
  · have : pairPoints [(p1, π p1), (p3, π p3), (p5, π p5), (p7, π p7)] =
        [p1, π p1, p3, π p3, p5, π p5, p7, π p7] := by simp [pairPoints]
    rw [this]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    grind
  · intro ab hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl | rfl <;> rfl
  · intro p hp
    have hp' : p ∉ pairPoints l := by
      rw [hpts]
      simp only [pairPoints, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      intro h
      apply hp
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact repair_other π l p fun ab hab =>
      ⟨fun h => hp' (mem_pairPoints.2 ⟨ab, hab, Or.inl h⟩), fun h => hp' (mem_pairPoints.2 ⟨ab, hab, Or.inr h⟩)⟩

open Classical in
/-- **At most `|dtuples| ≤ M₂²` d-switchings land on a pairing.** -/
theorem card_dback_le (π' : D.Pairing) :
    ((D.pairings.sigma D.dslots).filter fun p => D.dmove p.1 p.2 = some π').card ≤ (D.dtuples).card := by
  classical
  refine Finset.card_le_card_of_injOn (fun p => (p.2.1, p.2.2.1, p.1 p.2.1, p.1 p.2.2.1)) (fun p hp => ?_)
    (fun p hp q hq h => ?_)
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma] at hp
    obtain ⟨⟨hπ, hz⟩, -⟩ := hp
    have hz' := hz
    simp only [dslots, Finset.mem_filter, Finset.mem_univ, true_and] at hz'
    obtain ⟨h13, hu3, hv4, huv, -⟩ := hz'
    rw [Finset.mem_coe, mem_dtuples]
    refine ⟨hu3, h13, hv4, fun h => h13 ?_, huv⟩
    have := congrArg p.1 h
    rwa [(mem_pairings.1 hπ _).1, (mem_pairings.1 hπ _).1] at this
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma] at hp hq
    obtain ⟨⟨hπ, hz⟩, hm⟩ := hp
    obtain ⟨⟨hπ', hz'⟩, hm'⟩ := hq
    unfold dmove at hm hm'
    split_ifs at hm with hv
    split_ifs at hm' with hv'
    obtain ⟨a1, a3, a⟩ := dmove_back hπ hz hv
    obtain ⟨b1, b3, b⟩ := dmove_back hπ' hz' hv'
    have e := Option.some.inj hm
    have e' := Option.some.inj hm'
    rw [e] at a1 a3 a
    rw [e'] at b1 b3 b
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h3, h2, h4⟩ := h
    have hz5 : p.2.2.2.1 = q.2.2.2.1 := by rw [← a1, ← b1, h1]
    have hz7 : p.2.2.2.2 = q.2.2.2.2 := by rw [← a3, ← b3, h3]
    have hzeq : p.2 = q.2 := Prod.ext h1 (Prod.ext h3 (Prod.ext hz5 hz7))
    have hπeq : p.1 = q.1 := by
      rw [a, b, h2, h4, h1, h3, hz5, hz7]
    exact Sigma.ext hπeq (heq_of_eq hzeq)

/-- A valid l-switching, read backwards from its result `π′`. -/
theorem lmove_back {π : D.Pairing} (hπ : π ∈ D.pairings) {z : D.LSlot} (hz : z ∈ D.lslots π)
    (hv : D.lvalid π z) :
    let π' := D.repair π [(z.1, z.2.1), (π z.1, z.2.2), (π z.2.1, π z.2.2)]
    π' z.1 = z.2.1 ∧ π' (π z.1) = z.2.2 ∧
      π = D.repair π' [(z.1, π z.1), (z.2.1, π z.2.1), (z.2.2, π' (π z.2.1))] := by
  classical
  obtain ⟨p1, p3, p5⟩ := z
  dsimp only
  simp only [lslots, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  simp only [lvalid] at hv
  obtain ⟨hnd, -⟩ := hv
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hinv := fun p => (mem_pairings.1 hπ p).1
  have f1 := (mem_pairings.1 hπ p1).2
  have i1 := hinv p1
  have i3 := hinv p3
  have i5 := hinv p5
  set l : List (Fin D.M × Fin D.M) := [(p1, p3), (π p1, p5), (π p3, π p5)] with hl_def
  have hpts : pairPoints l = [p1, p3, π p1, p5, π p3, π p5] := by
    simp [l, pairPoints]
  have hnodup : (pairPoints l).Nodup := by
    rw [hpts]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    grind
  have r1 := repair_pair π l hnodup (p1, p3) (by simp [l])
  have r2 := repair_pair π l hnodup (π p1, p5) (by simp [l])
  have r3 := repair_pair π l hnodup (π p3, π p5) (by simp [l])
  simp only at r1 r2 r3
  refine ⟨r1.1, r2.1, ?_⟩
  rw [r3.1]
  refine (repair_eq_of hπ _ ?_ ?_ ?_).symm
  · have : pairPoints [(p1, π p1), (p3, π p3), (p5, π p5)] = [p1, π p1, p3, π p3, p5, π p5] := by
      simp [pairPoints]
    rw [this]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    grind
  · intro ab hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl | rfl <;> rfl
  · intro p hp
    have hp' : p ∉ pairPoints l := by
      rw [hpts]
      simp only [pairPoints, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      intro h
      apply hp
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact repair_other π l p fun ab hab =>
      ⟨fun h => hp' (mem_pairPoints.2 ⟨ab, hab, Or.inl h⟩), fun h => hp' (mem_pairPoints.2 ⟨ab, hab, Or.inr h⟩)⟩

open Classical in
/-- **At most `|ltuples| = M₂ M` l-switchings land on a pairing.** -/
theorem card_lback_le (π' : D.Pairing) :
    ((D.pairings.sigma D.lslots).filter fun p => D.lmove p.1 p.2 = some π').card ≤ (D.ltuples).card := by
  classical
  refine Finset.card_le_card_of_injOn (fun p => (p.2.1, p.1 p.2.1, p.1 p.2.2.1)) (fun p hp => ?_)
    (fun p hp q hq h => ?_)
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma] at hp
    obtain ⟨⟨hπ, hz⟩, -⟩ := hp
    simp only [lslots, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [Finset.mem_coe, mem_ltuples]
    exact ⟨hz, (mem_pairings.1 hπ _).2.symm⟩
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma] at hp hq
    obtain ⟨⟨hπ, hz⟩, hm⟩ := hp
    obtain ⟨⟨hπ', hz'⟩, hm'⟩ := hq
    unfold lmove at hm hm'
    split_ifs at hm with hv
    split_ifs at hm' with hv'
    obtain ⟨a1, a2, a⟩ := lmove_back hπ hz hv
    obtain ⟨b1, b2, b⟩ := lmove_back hπ' hz' hv'
    have e := Option.some.inj hm
    have e' := Option.some.inj hm'
    rw [e] at a1 a2 a
    rw [e'] at b1 b2 b
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h4⟩ := h
    have hz3 : p.2.2.1 = q.2.2.1 := by rw [← a1, ← b1, h1]
    have hz5 : p.2.2.2 = q.2.2.2 := by rw [← a2, ← b2, h2]
    have hzeq : p.2 = q.2 := Prod.ext h1 (Prod.ext hz3 hz5)
    have hπeq : p.1 = q.1 := by
      rw [a, b, h2, h4, h1, hz3, hz5]
    exact Sigma.ext hπeq (heq_of_eq hzeq)

/-! ### Lemma FB-F: valid d-slots -/

section FBF

variable {π : D.Pairing}

/-- The labelled doubles' second points: one per first point in a double. -/
noncomputable def dPartner (π : D.Pairing) (p : Fin D.M) : Finset (Fin D.M) := by
  classical exact if D.mult π (D.owner p) (D.owner (π p)) = 2 then
    Finset.univ.filter fun q => p ≠ q ∧ D.owner p = D.owner q ∧ D.owner (π p) = D.owner (π q) else ∅

theorem card_dPartner_le (p : Fin D.M) : (dPartner π p).card ≤ 1 := by
  classical
  unfold dPartner
  split_ifs with h
  · exact (card_partner_in_double π p h).le
  · simp

/-- A bad event on the further points of a d-slot: `4j · k_C · k_E`. -/
theorem card_dslots_bad (hπ : π ∈ D.pairings) (f : D.DSlot → D.DSlot)
    (hf1 : ∀ z, (f z).1 = z.1) (hf2 : ∀ z, (f z).2.1 = z.2.1) (hf : Set.InjOn f (D.dslots π : Set D.DSlot))
    (C : Fin D.M → Fin D.M → Finset (Fin D.M)) (E : Fin D.M → Fin D.M → Fin D.M → Finset (Fin D.M))
    {kC kE : ℕ} (hC : ∀ a b, (C a b).card ≤ kC) (hE : ∀ a b c, (E a b c).card ≤ kE)
    (P : D.DSlot → Prop) [DecidablePred P]
    (hS : ∀ z ∈ D.dslots π, P z → (f z).2.2.1 ∈ C z.1 z.2.1 ∧ (f z).2.2.2 ∈ E z.1 z.2.1 (f z).2.2.1) :
    ((D.dslots π).filter P).card ≤ 4 * D.doubles π * kC * kE := by
  classical
  have := card_le_chain ((D.dslots π).filter P) f (hf.mono fun x hx => (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1)
    (D.dblPoints π) (dPartner π) C E (fun a => card_dPartner_le a) hC hE (fun z hz => by
      rw [Finset.mem_filter] at hz
      obtain ⟨h1, h2⟩ := hS z hz.1 hz.2
      have hz' := hz.1
      simp only [dslots, Finset.mem_filter, Finset.mem_univ, true_and] at hz'
      obtain ⟨h13, hu3, hv4, huv, hd⟩ := hz'
      rw [hf1, hf2]
      refine ⟨?_, ?_, h1, h2⟩
      · simp only [dblPoints, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨huv, hd⟩
      · simp only [dPartner, hd, if_true, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h13, hu3, hv4⟩)
  rw [card_dblPoints hπ] at this
  simpa using this

theorem card_partners_union_le (hπ : π ∈ D.pairings) (u v : Fin n) :
    ((Finset.univ.filter fun x => D.owner (π x) = u) ∪ (Finset.univ.filter fun x => D.owner (π x) = v)).card ≤
      2 * D.maxDeg := by
  classical
  refine (Finset.card_union_le _ _).trans ?_
  have := card_partners_le hπ u
  have := card_partners_le hπ v
  omega

theorem card_pointsAt_union_le (u v : Fin n) : (D.pointsAt u ∪ D.pointsAt v).card ≤ 2 * D.maxDeg := by
  refine (Finset.card_union_le _ _).trans ?_
  have := D.card_pointsAt_le u
  have := D.card_pointsAt_le v
  omega

/-- A slot whose further points avoid the bad events is valid. -/
theorem dvalid_of (hπ : π ∈ D.pairings) (hl : D.loops π = 0) (hm : ∀ a b, D.mult π a b ≤ 2) {z : D.DSlot}
    (hz : z ∈ D.dslots π)
    (n1 : ¬(D.owner z.2.2.1 = D.owner z.1 ∨ D.owner z.2.2.1 = D.owner (π z.1)))
    (n2 : ¬(D.owner (π z.2.2.1) = D.owner z.1 ∨ D.owner (π z.2.2.1) = D.owner (π z.1)))
    (n3 : ¬(D.owner z.2.2.2 = D.owner z.1 ∨ D.owner z.2.2.2 = D.owner (π z.1)))
    (n4 : ¬(D.owner (π z.2.2.2) = D.owner z.1 ∨ D.owner (π z.2.2.2) = D.owner (π z.1)))
    (n5 : ¬(D.owner z.2.2.2 = D.owner z.2.2.1 ∨ D.owner z.2.2.2 = D.owner (π z.2.2.1) ∨ D.owner (π z.2.2.2) = D.owner z.2.2.1 ∨ D.owner (π z.2.2.2) = D.owner (π z.2.2.1)))
    (n6 : ¬(D.mult π (D.owner z.2.2.1) (D.owner (π z.2.2.1)) = 2))
    (n7 : ¬(D.mult π (D.owner z.2.2.2) (D.owner (π z.2.2.2)) = 2))
    (n8 : ¬(D.mult π (D.owner z.1) (D.owner z.2.2.1) ≠ 0))
    (n9 : ¬(D.mult π (D.owner (π z.1)) (D.owner (π z.2.2.1)) ≠ 0))
    (n10 : ¬(D.mult π (D.owner z.1) (D.owner z.2.2.2) ≠ 0))
    (n11 : ¬(D.mult π (D.owner (π z.1)) (D.owner (π z.2.2.2)) ≠ 0))
    : D.dvalid π z := by
  obtain ⟨p1, p3, p5, p7⟩ := z
  simp only [dslots, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  obtain ⟨-, -, -, huv, -⟩ := hz
  simp only [not_or, ne_eq, not_not] at n1 n2 n3 n4 n5 n8 n9 n10 n11
  simp only at n6 n7
  have hnl := owner_ne_partner hπ hl
  have m5 := mult_pos_self π p5
  have m7 := mult_pos_self π p7
  have k5 := hm (D.owner p5) (D.owner (π p5))
  have k7 := hm (D.owner p7) (D.owner (π p7))
  simp only [dvalid]
  refine ⟨?_, by omega, by omega, n8, n10, n9, n11⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true]
  exact ⟨⟨huv, fun h => n1.1 h.symm, fun h => n2.1 h.symm, fun h => n3.1 h.symm, fun h => n4.1 h.symm⟩,
    ⟨fun h => n1.2 h.symm, fun h => n2.2 h.symm, fun h => n3.2 h.symm, fun h => n4.2 h.symm⟩,
    ⟨hnl p5, fun h => n5.1 h.symm, fun h => n5.2.2.1 h.symm⟩, ⟨fun h => n5.2.1 h.symm, fun h => n5.2.2.2 h.symm⟩,
    hnl p7⟩

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Lemma FB-F**: at a loop-free pairing of multiplicity ≤ 2 with `j` doubles, at most `4jM(16Δ² + 8j)` of the
`4jM²` d-slots are invalid. -/
theorem fbF (hπ : π ∈ D.pairings) (hl : D.loops π = 0) (hm : ∀ a b, D.mult π a b ≤ 2) :
    4 * D.doubles π * D.M ^ 2 ≤
      ((D.dslots π).filter (D.dvalid π)).card + 4 * D.doubles π * D.M * (16 * D.maxDeg ^ 2 + 8 * D.doubles π) := by
  classical
  obtain ⟨B1, hB1⟩ : ∃ B, B = (D.dslots π).filter fun z => D.owner z.2.2.1 = D.owner z.1 ∨ D.owner z.2.2.1 = D.owner (π z.1) := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B, B = (D.dslots π).filter fun z => D.owner (π z.2.2.1) = D.owner z.1 ∨ D.owner (π z.2.2.1) = D.owner (π z.1) := ⟨_, rfl⟩
  obtain ⟨B3, hB3⟩ : ∃ B, B = (D.dslots π).filter fun z => D.owner z.2.2.2 = D.owner z.1 ∨ D.owner z.2.2.2 = D.owner (π z.1) := ⟨_, rfl⟩
  obtain ⟨B4, hB4⟩ : ∃ B, B = (D.dslots π).filter fun z => D.owner (π z.2.2.2) = D.owner z.1 ∨ D.owner (π z.2.2.2) = D.owner (π z.1) := ⟨_, rfl⟩
  obtain ⟨B5, hB5⟩ : ∃ B, B = (D.dslots π).filter fun z => D.owner z.2.2.2 = D.owner z.2.2.1 ∨ D.owner z.2.2.2 = D.owner (π z.2.2.1) ∨ D.owner (π z.2.2.2) = D.owner z.2.2.1 ∨ D.owner (π z.2.2.2) = D.owner (π z.2.2.1) := ⟨_, rfl⟩
  obtain ⟨B6, hB6⟩ : ∃ B, B = (D.dslots π).filter fun z => D.mult π (D.owner z.2.2.1) (D.owner (π z.2.2.1)) = 2 := ⟨_, rfl⟩
  obtain ⟨B7, hB7⟩ : ∃ B, B = (D.dslots π).filter fun z => D.mult π (D.owner z.2.2.2) (D.owner (π z.2.2.2)) = 2 := ⟨_, rfl⟩
  obtain ⟨B8, hB8⟩ : ∃ B, B = (D.dslots π).filter fun z => D.mult π (D.owner z.1) (D.owner z.2.2.1) ≠ 0 := ⟨_, rfl⟩
  obtain ⟨B9, hB9⟩ : ∃ B, B = (D.dslots π).filter fun z => D.mult π (D.owner (π z.1)) (D.owner (π z.2.2.1)) ≠ 0 := ⟨_, rfl⟩
  obtain ⟨B10, hB10⟩ : ∃ B, B = (D.dslots π).filter fun z => D.mult π (D.owner z.1) (D.owner z.2.2.2) ≠ 0 := ⟨_, rfl⟩
  obtain ⟨B11, hB11⟩ : ∃ B, B = (D.dslots π).filter fun z => D.mult π (D.owner (π z.1)) (D.owner (π z.2.2.2)) ≠ 0 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (D.dslots π).filter (D.dvalid π) := ⟨_, rfl⟩
  rw [← hG]
  have hcov : D.dslots π ⊆ (((((((((((G ∪ B1) ∪ B2) ∪ B3) ∪ B4) ∪ B5) ∪ B6) ∪ B7) ∪ B8) ∪ B9) ∪ B10) ∪ B11) := by
    intro z hz
    subst hG hB1 hB2 hB3 hB4 hB5 hB6 hB7 hB8 hB9 hB10 hB11
    simp only [Finset.mem_union, Finset.mem_filter, hz, true_and]
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩, n9⟩, n10⟩, n11⟩ := hc
    exact hg (dvalid_of hπ hl hm hz (by simpa using n1) (by simpa using n2) (by simpa using n3)
      (by simpa using n4) (by simpa using n5) n6 n7 (by simpa using n8) (by simpa using n9) (by simpa using n10)
      (by simpa using n11))
  have hcard := Finset.card_le_card hcov
  have u1 := Finset.card_union_le G B1
  have u2 := Finset.card_union_le (G ∪ B1) B2
  have u3 := Finset.card_union_le ((G ∪ B1) ∪ B2) B3
  have u4 := Finset.card_union_le (((G ∪ B1) ∪ B2) ∪ B3) B4
  have u5 := Finset.card_union_le ((((G ∪ B1) ∪ B2) ∪ B3) ∪ B4) B5
  have u6 := Finset.card_union_le (((((G ∪ B1) ∪ B2) ∪ B3) ∪ B4) ∪ B5) B6
  have u7 := Finset.card_union_le ((((((G ∪ B1) ∪ B2) ∪ B3) ∪ B4) ∪ B5) ∪ B6) B7
  have u8 := Finset.card_union_le (((((((G ∪ B1) ∪ B2) ∪ B3) ∪ B4) ∪ B5) ∪ B6) ∪ B7) B8
  have u9 := Finset.card_union_le ((((((((G ∪ B1) ∪ B2) ∪ B3) ∪ B4) ∪ B5) ∪ B6) ∪ B7) ∪ B8) B9
  have u10 := Finset.card_union_le (((((((((G ∪ B1) ∪ B2) ∪ B3) ∪ B4) ∪ B5) ∪ B6) ∪ B7) ∪ B8) ∪ B9) B10
  have u11 := Finset.card_union_le ((((((((((G ∪ B1) ∪ B2) ∪ B3) ∪ B4) ∪ B5) ∪ B6) ∪ B7) ∪ B8) ∪ B9) ∪ B10) B11
  have hswap : Set.InjOn (fun z : D.DSlot => (z.1, z.2.1, z.2.2.2, z.2.2.1)) (D.dslots π : Set D.DSlot) :=
    fun a _ b _ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.2 h.2.2.1))
  have hid : Set.InjOn (fun z : D.DSlot => z) (D.dslots π : Set D.DSlot) := fun a _ b _ h => h
  have hnb : ∀ a : Fin n, ((D.pointsAt a).biUnion fun q => D.pointsAt (D.owner (π q))).card ≤
      D.maxDeg * D.maxDeg := fun a => (card_pointsAt_biUnion_le _ _).trans (Nat.mul_le_mul_right _ (D.card_pointsAt_le _))
  have hnb' : ∀ a, ((D.pointsAt a).biUnion fun q => Finset.univ.filter fun x => D.owner (π x) = D.owner (π q)).card
      ≤ D.maxDeg * D.maxDeg := fun a => by
    refine Finset.card_biUnion_le.trans ?_
    calc _ ≤ ∑ _q ∈ D.pointsAt a, D.maxDeg := Finset.sum_le_sum fun q _ => card_partners_le hπ _
      _ ≤ D.maxDeg * D.maxDeg := by
        rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (D.card_pointsAt_le _)
  have b1 : B1.card ≤ 4 * D.doubles π * (2 * D.maxDeg) * D.M := by
    rw [hB1]
    refine card_dslots_bad hπ (fun z => z) (fun _ => rfl) (fun _ => rfl) hid
      (fun a _ => D.pointsAt (D.owner a) ∪ D.pointsAt (D.owner (π a))) (fun _ _ _ => Finset.univ)
      (fun _ _ => card_pointsAt_union_le _ _) (fun _ _ _ => by simp) _ fun z _ hP => ?_
    simpa [mem_pointsAt] using hP
  have b2 : B2.card ≤ 4 * D.doubles π * (2 * D.maxDeg) * D.M := by
    rw [hB2]
    refine card_dslots_bad hπ (fun z => z) (fun _ => rfl) (fun _ => rfl) hid
      (fun a _ => (Finset.univ.filter fun x => D.owner (π x) = D.owner a) ∪
        (Finset.univ.filter fun x => D.owner (π x) = D.owner (π a))) (fun _ _ _ => Finset.univ)
      (fun _ _ => card_partners_union_le hπ _ _) (fun _ _ _ => by simp) _ fun z _ hP => ?_
    simpa using hP
  have b3 : B3.card ≤ 4 * D.doubles π * (2 * D.maxDeg) * D.M := by
    rw [hB3]
    refine card_dslots_bad hπ (fun z : D.DSlot => (z.1, z.2.1, z.2.2.2, z.2.2.1)) (fun _ => rfl) (fun _ => rfl) hswap
      (fun a _ => D.pointsAt (D.owner a) ∪ D.pointsAt (D.owner (π a))) (fun _ _ _ => Finset.univ)
      (fun _ _ => card_pointsAt_union_le _ _) (fun _ _ _ => by simp) _ fun z _ hP => ?_
    simpa [mem_pointsAt] using hP
  have b4 : B4.card ≤ 4 * D.doubles π * (2 * D.maxDeg) * D.M := by
    rw [hB4]
    refine card_dslots_bad hπ (fun z : D.DSlot => (z.1, z.2.1, z.2.2.2, z.2.2.1)) (fun _ => rfl) (fun _ => rfl) hswap
      (fun a _ => (Finset.univ.filter fun x => D.owner (π x) = D.owner a) ∪
        (Finset.univ.filter fun x => D.owner (π x) = D.owner (π a))) (fun _ _ _ => Finset.univ)
      (fun _ _ => card_partners_union_le hπ _ _) (fun _ _ _ => by simp) _ fun z _ hP => ?_
    simpa using hP
  have b5 : B5.card ≤ 4 * D.doubles π * D.M * (4 * D.maxDeg) := by
    rw [hB5]
    refine card_dslots_bad hπ (fun z => z) (fun _ => rfl) (fun _ => rfl) hid (fun _ _ => Finset.univ)
      (fun _ _ c => (D.pointsAt (D.owner c) ∪ D.pointsAt (D.owner (π c))) ∪
        ((Finset.univ.filter fun x => D.owner (π x) = D.owner c) ∪
          (Finset.univ.filter fun x => D.owner (π x) = D.owner (π c))))
      (fun _ _ => by simp) (fun _ _ c => by
        refine (Finset.card_union_le _ _).trans ?_
        have := card_pointsAt_union_le (D := D) (D.owner c) (D.owner (π c))
        have := card_partners_union_le hπ (D.owner c) (D.owner (π c))
        omega) _ fun z _ hP => ?_
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_union, mem_pointsAt, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have b6 : B6.card ≤ 4 * D.doubles π * (4 * D.doubles π) * D.M := by
    rw [hB6]
    refine card_dslots_bad hπ (fun z => z) (fun _ => rfl) (fun _ => rfl) hid (fun _ _ => D.dblPoints π)
      (fun _ _ _ => Finset.univ) (fun _ _ => (card_dblPoints hπ).le) (fun _ _ _ => by simp) _ fun z _ hP => ?_
    simp only [dblPoints, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact ⟨owner_ne_partner hπ hl _, hP⟩
  have b7 : B7.card ≤ 4 * D.doubles π * (4 * D.doubles π) * D.M := by
    rw [hB7]
    refine card_dslots_bad hπ (fun z : D.DSlot => (z.1, z.2.1, z.2.2.2, z.2.2.1)) (fun _ => rfl) (fun _ => rfl) hswap (fun _ _ => D.dblPoints π)
      (fun _ _ _ => Finset.univ) (fun _ _ => (card_dblPoints hπ).le) (fun _ _ _ => by simp) _ fun z _ hP => ?_
    simp only [dblPoints, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact ⟨owner_ne_partner hπ hl _, hP⟩
  have b8 : B8.card ≤ 4 * D.doubles π * (D.maxDeg * D.maxDeg) * D.M := by
    rw [hB8]
    refine card_dslots_bad hπ (fun z => z) (fun _ => rfl) (fun _ => rfl) hid
      (fun a _ => (D.pointsAt (D.owner a)).biUnion fun q => D.pointsAt (D.owner (π q))) (fun _ _ _ => Finset.univ)
      (fun a _ => hnb _) (fun _ _ _ => by simp) _ fun z _ hP => ?_
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hP)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Finset.mem_biUnion, mem_pointsAt, Finset.mem_univ, and_true]
    exact ⟨q, hq.1, hq.2.symm⟩
  have b9 : B9.card ≤ 4 * D.doubles π * (D.maxDeg * D.maxDeg) * D.M := by
    rw [hB9]
    refine card_dslots_bad hπ (fun z => z) (fun _ => rfl) (fun _ => rfl) hid
      (fun a _ => (D.pointsAt (D.owner (π a))).biUnion fun q => Finset.univ.filter fun x => D.owner (π x) = D.owner (π q))
      (fun _ _ _ => Finset.univ) (fun a _ => hnb' _) (fun _ _ _ => by simp) _ fun z _ hP => ?_
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hP)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Finset.mem_biUnion, mem_pointsAt, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact ⟨q, hq.1, hq.2.symm⟩
  have b10 : B10.card ≤ 4 * D.doubles π * (D.maxDeg * D.maxDeg) * D.M := by
    rw [hB10]
    refine card_dslots_bad hπ (fun z : D.DSlot => (z.1, z.2.1, z.2.2.2, z.2.2.1)) (fun _ => rfl) (fun _ => rfl) hswap
      (fun a _ => (D.pointsAt (D.owner a)).biUnion fun q => D.pointsAt (D.owner (π q))) (fun _ _ _ => Finset.univ)
      (fun a _ => hnb _) (fun _ _ _ => by simp) _ fun z _ hP => ?_
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hP)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Finset.mem_biUnion, mem_pointsAt, Finset.mem_univ, and_true]
    exact ⟨q, hq.1, hq.2.symm⟩
  have b11 : B11.card ≤ 4 * D.doubles π * (D.maxDeg * D.maxDeg) * D.M := by
    rw [hB11]
    refine card_dslots_bad hπ (fun z : D.DSlot => (z.1, z.2.1, z.2.2.2, z.2.2.1)) (fun _ => rfl) (fun _ => rfl) hswap
      (fun a _ => (D.pointsAt (D.owner (π a))).biUnion fun q => Finset.univ.filter fun x => D.owner (π x) = D.owner (π q))
      (fun _ _ _ => Finset.univ) (fun a _ => hnb' _) (fun _ _ _ => by simp) _ fun z _ hP => ?_
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hP)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Finset.mem_biUnion, mem_pointsAt, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact ⟨q, hq.1, hq.2.symm⟩
  have hds := card_dslots hπ
  have hΔ : D.maxDeg ≤ D.maxDeg ^ 2 := by nlinarith
  have hsum : 4 * D.doubles π * D.M ^ 2 ≤ G.card + 4 * D.doubles π * D.M * (12 * D.maxDeg + 4 * (D.maxDeg * D.maxDeg) +
      8 * D.doubles π) := by
    have : 4 * D.doubles π * D.M * (12 * D.maxDeg + 4 * (D.maxDeg * D.maxDeg) + 8 * D.doubles π) =
        4 * (4 * D.doubles π * (2 * D.maxDeg) * D.M) + 4 * D.doubles π * D.M * (4 * D.maxDeg) +
        2 * (4 * D.doubles π * (4 * D.doubles π) * D.M) + 4 * (4 * D.doubles π * (D.maxDeg * D.maxDeg) * D.M) := by
      ring
    omega
  calc 4 * D.doubles π * D.M ^ 2 ≤ _ := hsum
    _ ≤ G.card + 4 * D.doubles π * D.M * (16 * D.maxDeg ^ 2 + 8 * D.doubles π) := by
      gcongr
      nlinarith

end FBF

/-! ### Lemma FB-L, forward: valid l-slots -/

section FLF

variable {π : D.Pairing}

/-- A bad event on the further points of an l-slot: `2ℓ · k_B · k_C`. -/
theorem card_lslots_bad (hπ : π ∈ D.pairings) (B : Fin D.M → Finset (Fin D.M))
    (C : Fin D.M → Fin D.M → Finset (Fin D.M)) {kB kC : ℕ} (hB : ∀ a, (B a).card ≤ kB)
    (hC : ∀ a b, (C a b).card ≤ kC) (P : D.LSlot → Prop) [DecidablePred P]
    (hS : ∀ z ∈ D.lslots π, P z → z.2.1 ∈ B z.1 ∧ z.2.2 ∈ C z.1 z.2.1) :
    ((D.lslots π).filter P).card ≤ 2 * D.loops π * kB * kC := by
  classical
  have := card_le_chain ((D.lslots π).filter P) (fun z => (z.1, z.2.1, z.2.2, ()))
    (fun a _ b _ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1))
    (D.loopPts π) B C (fun _ _ _ => Finset.univ) (kE := 1) hB hC (fun _ _ _ => by simp) (fun z hz => by
      rw [Finset.mem_filter] at hz
      obtain ⟨h1, h2⟩ := hS z hz.1 hz.2
      have hz' := hz.1
      simp only [lslots, Finset.mem_filter, Finset.mem_univ, true_and] at hz'
      simp only [loopPts, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact ⟨hz', h1, h2⟩)
  rw [card_loopPts hπ] at this
  simpa using this

/-- An l-slot whose further points avoid the bad events is valid. -/
theorem lvalid_of (hoff : ∀ u w, u ≠ w → D.mult π u w ≤ 2) {z : D.LSlot}
    (n1 : ¬(D.owner z.2.1 = D.owner z.1 ∨ D.owner (π z.2.1) = D.owner z.1))
    (n2 : ¬(D.owner z.2.2 = D.owner z.1 ∨ D.owner (π z.2.2) = D.owner z.1))
    (n3 : ¬(D.owner z.2.2 = D.owner z.2.1 ∨ D.owner z.2.2 = D.owner (π z.2.1) ∨ D.owner (π z.2.2) = D.owner z.2.1 ∨ D.owner (π z.2.2) = D.owner (π z.2.1)))
    (n4 : ¬(D.owner z.2.1 = D.owner (π z.2.1)))
    (n5 : ¬(D.owner z.2.1 ≠ D.owner (π z.2.1) ∧ D.mult π (D.owner z.2.1) (D.owner (π z.2.1)) = 2))
    (n6 : ¬(D.owner z.2.2 = D.owner (π z.2.2)))
    (n7 : ¬(D.owner z.2.2 ≠ D.owner (π z.2.2) ∧ D.mult π (D.owner z.2.2) (D.owner (π z.2.2)) = 2))
    (n8 : ¬(D.mult π (D.owner z.1) (D.owner z.2.1) ≠ 0))
    (n9 : ¬(D.mult π (D.owner z.1) (D.owner z.2.2) ≠ 0))
    (n10 : ¬(D.mult π (D.owner (π z.2.1)) (D.owner (π z.2.2)) ≠ 0))
    : D.lvalid π z := by
  obtain ⟨p1, p3, p5⟩ := z
  simp only [not_or, ne_eq, not_not, not_and] at n1 n2 n3 n4 n5 n6 n7 n8 n9 n10
  have m3 := mult_pos_self π p3
  have m5 := mult_pos_self π p5
  have k3 := hoff _ _ n4
  have k5 := hoff _ _ n6
  have e3 := n5 n4
  have e5 := n7 n6
  simp only [lvalid]
  refine ⟨?_, by omega, by omega, n8, n9, n10⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true]
  exact ⟨⟨fun h => n1.1 h.symm, fun h => n1.2 h.symm, fun h => n2.1 h.symm, fun h => n2.2 h.symm⟩,
    ⟨n4, fun h => n3.1 h.symm, fun h => n3.2.2.1 h.symm⟩, ⟨fun h => n3.2.1 h.symm, fun h => n3.2.2.2 h.symm⟩, n6⟩

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Lemma FB-L, forward**: at a pairing of FB′'s state space with `ℓ` loops and `j` doubles, at most
`2ℓM(3Δ² + 8Δ + 4ℓ + 8j)` of the `2ℓM²` l-slots are invalid. -/
theorem flF (hπ : π ∈ D.pairings) (hoff : ∀ u w, u ≠ w → D.mult π u w ≤ 2) :
    2 * D.loops π * D.M ^ 2 ≤ ((D.lslots π).filter (D.lvalid π)).card +
      2 * D.loops π * D.M * (3 * D.maxDeg ^ 2 + 8 * D.maxDeg + 4 * D.loops π + 8 * D.doubles π) := by
  classical
  obtain ⟨B1, hB1⟩ : ∃ B, B = (D.lslots π).filter fun z => D.owner z.2.1 = D.owner z.1 ∨ D.owner (π z.2.1) = D.owner z.1 := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B, B = (D.lslots π).filter fun z => D.owner z.2.2 = D.owner z.1 ∨ D.owner (π z.2.2) = D.owner z.1 := ⟨_, rfl⟩
  obtain ⟨B3, hB3⟩ : ∃ B, B = (D.lslots π).filter fun z => D.owner z.2.2 = D.owner z.2.1 ∨ D.owner z.2.2 = D.owner (π z.2.1) ∨ D.owner (π z.2.2) = D.owner z.2.1 ∨ D.owner (π z.2.2) = D.owner (π z.2.1) := ⟨_, rfl⟩
  obtain ⟨B4, hB4⟩ : ∃ B, B = (D.lslots π).filter fun z => D.owner z.2.1 = D.owner (π z.2.1) := ⟨_, rfl⟩
  obtain ⟨B5, hB5⟩ : ∃ B, B = (D.lslots π).filter fun z => D.owner z.2.1 ≠ D.owner (π z.2.1) ∧ D.mult π (D.owner z.2.1) (D.owner (π z.2.1)) = 2 := ⟨_, rfl⟩
  obtain ⟨B6, hB6⟩ : ∃ B, B = (D.lslots π).filter fun z => D.owner z.2.2 = D.owner (π z.2.2) := ⟨_, rfl⟩
  obtain ⟨B7, hB7⟩ : ∃ B, B = (D.lslots π).filter fun z => D.owner z.2.2 ≠ D.owner (π z.2.2) ∧ D.mult π (D.owner z.2.2) (D.owner (π z.2.2)) = 2 := ⟨_, rfl⟩
  obtain ⟨B8, hB8⟩ : ∃ B, B = (D.lslots π).filter fun z => D.mult π (D.owner z.1) (D.owner z.2.1) ≠ 0 := ⟨_, rfl⟩
  obtain ⟨B9, hB9⟩ : ∃ B, B = (D.lslots π).filter fun z => D.mult π (D.owner z.1) (D.owner z.2.2) ≠ 0 := ⟨_, rfl⟩
  obtain ⟨B10, hB10⟩ : ∃ B, B = (D.lslots π).filter fun z => D.mult π (D.owner (π z.2.1)) (D.owner (π z.2.2)) ≠ 0 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (D.lslots π).filter (D.lvalid π) := ⟨_, rfl⟩
  rw [← hG]
  have hcov : D.lslots π ⊆ ((((((((((G ∪ B1) ∪ B2) ∪ B3) ∪ B4) ∪ B5) ∪ B6) ∪ B7) ∪ B8) ∪ B9) ∪ B10) := by
    intro z hz
    subst hG hB1 hB2 hB3 hB4 hB5 hB6 hB7 hB8 hB9 hB10
    simp only [Finset.mem_union, Finset.mem_filter, hz, true_and]
    by_contra hc
    simp only [not_or] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩, n9⟩, n10⟩ := hc
    exact hg (lvalid_of hoff (by simpa using n1) (by simpa using n2) (by simpa using n3) n4 n5 n6 n7
      (by simpa using n8) (by simpa using n9) (by simpa using n10))
  have hcard := Finset.card_le_card hcov
  have u1 := Finset.card_union_le G B1
  have u2 := Finset.card_union_le (G ∪ B1) B2
  have u3 := Finset.card_union_le ((G ∪ B1) ∪ B2) B3
  have u4 := Finset.card_union_le (((G ∪ B1) ∪ B2) ∪ B3) B4
  have u5 := Finset.card_union_le ((((G ∪ B1) ∪ B2) ∪ B3) ∪ B4) B5
  have u6 := Finset.card_union_le (((((G ∪ B1) ∪ B2) ∪ B3) ∪ B4) ∪ B5) B6
  have u7 := Finset.card_union_le ((((((G ∪ B1) ∪ B2) ∪ B3) ∪ B4) ∪ B5) ∪ B6) B7
  have u8 := Finset.card_union_le (((((((G ∪ B1) ∪ B2) ∪ B3) ∪ B4) ∪ B5) ∪ B6) ∪ B7) B8
  have u9 := Finset.card_union_le ((((((((G ∪ B1) ∪ B2) ∪ B3) ∪ B4) ∪ B5) ∪ B6) ∪ B7) ∪ B8) B9
  have u10 := Finset.card_union_le (((((((((G ∪ B1) ∪ B2) ∪ B3) ∪ B4) ∪ B5) ∪ B6) ∪ B7) ∪ B8) ∪ B9) B10
  have hpu : ∀ a : Fin D.M, (D.pointsAt (D.owner a) ∪ Finset.univ.filter fun x => D.owner (π x) = D.owner a).card ≤
      2 * D.maxDeg := fun a => by
    refine (Finset.card_union_le _ _).trans ?_
    have := D.card_pointsAt_le (D.owner a)
    have := card_partners_le hπ (D.owner a)
    omega
  have hnb : ∀ a : Fin n, ((D.pointsAt a).biUnion fun q => D.pointsAt (D.owner (π q))).card ≤
      D.maxDeg * D.maxDeg := fun a => (card_pointsAt_biUnion_le _ _).trans (Nat.mul_le_mul_right _ (D.card_pointsAt_le _))
  have hnb' : ∀ a, ((D.pointsAt a).biUnion fun q => Finset.univ.filter fun x => D.owner (π x) = D.owner (π q)).card
      ≤ D.maxDeg * D.maxDeg := fun a => by
    refine Finset.card_biUnion_le.trans ?_
    calc _ ≤ ∑ _q ∈ D.pointsAt a, D.maxDeg := Finset.sum_le_sum fun q _ => card_partners_le hπ _
      _ ≤ D.maxDeg * D.maxDeg := by
        rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (D.card_pointsAt_le _)
  have b1 : B1.card ≤ 2 * D.loops π * (2 * D.maxDeg) * D.M := by
    rw [hB1]
    refine card_lslots_bad hπ (fun a => D.pointsAt (D.owner a) ∪ Finset.univ.filter fun x => D.owner (π x) = D.owner a)
      (fun _ _ => Finset.univ) hpu (fun _ _ => by simp) _ fun z _ hP => ?_
    simpa [mem_pointsAt] using hP
  have b2 : B2.card ≤ 2 * D.loops π * D.M * (2 * D.maxDeg) := by
    rw [hB2]
    refine card_lslots_bad hπ (fun _ => Finset.univ)
      (fun a _ => D.pointsAt (D.owner a) ∪ Finset.univ.filter fun x => D.owner (π x) = D.owner a)
      (fun _ => by simp) (fun a _ => hpu a) _ fun z _ hP => ?_
    simpa [mem_pointsAt] using hP
  have b3 : B3.card ≤ 2 * D.loops π * D.M * (4 * D.maxDeg) := by
    rw [hB3]
    refine card_lslots_bad hπ (fun _ => Finset.univ)
      (fun _ b => (D.pointsAt (D.owner b) ∪ Finset.univ.filter fun x => D.owner (π x) = D.owner b) ∪
        (D.pointsAt (D.owner (π b)) ∪ Finset.univ.filter fun x => D.owner (π x) = D.owner (π b)))
      (fun _ => by simp) (fun _ b => by
        refine (Finset.card_union_le _ _).trans ?_
        have := hpu b
        have h2 : (D.pointsAt (D.owner (π b)) ∪ Finset.univ.filter fun x => D.owner (π x) = D.owner (π b)).card ≤
            2 * D.maxDeg := by
          refine (Finset.card_union_le _ _).trans ?_
          have := D.card_pointsAt_le (D.owner (π b))
          have := card_partners_le hπ (D.owner (π b))
          omega
        omega) _ fun z _ hP => ?_
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_union, mem_pointsAt, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have b4 : B4.card ≤ 2 * D.loops π * (2 * D.loops π) * D.M := by
    rw [hB4]
    refine card_lslots_bad hπ (fun _ => D.loopPts π) (fun _ _ => Finset.univ) (fun _ => (card_loopPts hπ).le)
      (fun _ _ => by simp) _ fun z _ hP => ?_
    simpa [loopPts] using hP
  have b5 : B5.card ≤ 2 * D.loops π * (4 * D.doubles π) * D.M := by
    rw [hB5]
    refine card_lslots_bad hπ (fun _ => D.dblPoints π) (fun _ _ => Finset.univ) (fun _ => (card_dblPoints hπ).le)
      (fun _ _ => by simp) _ fun z _ hP => ?_
    simpa [dblPoints] using hP
  have b6 : B6.card ≤ 2 * D.loops π * D.M * (2 * D.loops π) := by
    rw [hB6]
    refine card_lslots_bad hπ (fun _ => Finset.univ) (fun _ _ => D.loopPts π) (fun _ => by simp)
      (fun _ _ => (card_loopPts hπ).le) _ fun z _ hP => ?_
    simpa [loopPts] using hP
  have b7 : B7.card ≤ 2 * D.loops π * D.M * (4 * D.doubles π) := by
    rw [hB7]
    refine card_lslots_bad hπ (fun _ => Finset.univ) (fun _ _ => D.dblPoints π) (fun _ => by simp)
      (fun _ _ => (card_dblPoints hπ).le) _ fun z _ hP => ?_
    simpa [dblPoints] using hP
  have b8 : B8.card ≤ 2 * D.loops π * (D.maxDeg * D.maxDeg) * D.M := by
    rw [hB8]
    refine card_lslots_bad hπ (fun a => (D.pointsAt (D.owner a)).biUnion fun q => D.pointsAt (D.owner (π q)))
      (fun _ _ => Finset.univ) (fun a => hnb _) (fun _ _ => by simp) _ fun z _ hP => ?_
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hP)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Finset.mem_biUnion, mem_pointsAt, Finset.mem_univ, and_true]
    exact ⟨q, hq.1, hq.2.symm⟩
  have b9 : B9.card ≤ 2 * D.loops π * D.M * (D.maxDeg * D.maxDeg) := by
    rw [hB9]
    refine card_lslots_bad hπ (fun _ => Finset.univ)
      (fun a _ => (D.pointsAt (D.owner a)).biUnion fun q => D.pointsAt (D.owner (π q)))
      (fun _ => by simp) (fun a _ => hnb _) _ fun z _ hP => ?_
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hP)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Finset.mem_biUnion, mem_pointsAt, Finset.mem_univ, true_and]
    exact ⟨q, hq.1, hq.2.symm⟩
  have b10 : B10.card ≤ 2 * D.loops π * D.M * (D.maxDeg * D.maxDeg) := by
    rw [hB10]
    refine card_lslots_bad hπ (fun _ => Finset.univ)
      (fun _ b => (D.pointsAt (D.owner (π b))).biUnion fun q => Finset.univ.filter fun x => D.owner (π x) = D.owner (π q))
      (fun _ => by simp) (fun _ _ => hnb' _) _ fun z _ hP => ?_
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hP)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Finset.mem_biUnion, mem_pointsAt, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨q, hq.1, hq.2.symm⟩
  have hls := card_lslots hπ
  have : 2 * D.loops π * D.M * (3 * D.maxDeg ^ 2 + 8 * D.maxDeg + 4 * D.loops π + 8 * D.doubles π) =
      2 * D.loops π * (2 * D.maxDeg) * D.M + 2 * D.loops π * D.M * (2 * D.maxDeg) +
      2 * D.loops π * D.M * (4 * D.maxDeg) + 2 * D.loops π * (2 * D.loops π) * D.M +
      2 * D.loops π * (4 * D.doubles π) * D.M + 2 * D.loops π * D.M * (2 * D.loops π) +
      2 * D.loops π * D.M * (4 * D.doubles π) + 2 * D.loops π * (D.maxDeg * D.maxDeg) * D.M +
      2 * D.loops π * D.M * (D.maxDeg * D.maxDeg) + 2 * D.loops π * D.M * (D.maxDeg * D.maxDeg) := by ring
  omega

end FLF

end DegSeq

end RegularSampling
