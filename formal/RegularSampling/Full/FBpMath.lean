/-
  M5, switching samplers (FB′): the l-switching tests compute `lslots`, `lvalid`, and the array writes the re-pairing.
-/
import RegularSampling.Full.FBpPred
import RegularSampling.Full.FBStepMath

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp

noncomputable section

section LTests

variable {n : ℕ} (D : DegSeq n) (π : D.Pairing)

open Classical in
/-- **The loop-point test is membership in `lslots`.** -/
theorem lslotV_eq (z : D.LSlot) :
    lslotV D.M (arr (D.M + 1) (D.pext π) D.M) (arr (n + 1) D.ownN D.M) n
      (rd (arr (n + 1) D.ownN D.M) (n + 1) z.1) (rd (arr (n + 1) D.ownN D.M) (n + 1) (D.pext π z.1)) =
      (decide (z ∈ D.lslots π)).toNat := by
  unfold lslotV
  rw [own_rd, own_rd_pext]
  simp [DegSeq.lslots, Fin.val_inj]

open Classical in
/-- **The l-validity test is `lvalid`.** -/
theorem lvalidV_eq (z : D.LSlot) :
    lvalidV D.M (arr (D.M + 1) (D.pext π) D.M) (arr (n + 1) D.ownN D.M) n
      (rd (arr (n + 1) D.ownN D.M) (n + 1) z.1) (rd (arr (n + 1) D.ownN D.M) (n + 1) z.2.1)
      (rd (arr (n + 1) D.ownN D.M) (n + 1) (D.pext π z.2.1)) (rd (arr (n + 1) D.ownN D.M) (n + 1) z.2.2)
      (rd (arr (n + 1) D.ownN D.M) (n + 1) (D.pext π z.2.2)) =
      (decide (D.lvalid π z)).toNat := by
  unfold lvalidV
  rw [own_rd, own_rd, own_rd, own_rd_pext, own_rd_pext, mcnt_owner, mcnt_owner, mcnt_owner, mcnt_owner, mcnt_owner]
  simp only [toNat_mul]
  congr 1
  simp only [DegSeq.lvalid, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, ne_eq, Fin.val_inj]
  exact decide_eq_decide.2 (by tauto)

end LTests

section LRepair

open DegSeq

variable {n : ℕ} (D : DegSeq n)

/-- The re-paired pairs of an l-switching at `z`. -/
def lList (π : D.Pairing) (z : D.LSlot) : List (Fin D.M × Fin D.M) :=
  [(z.1, z.2.1), (π z.1, z.2.2), (π z.2.1, π z.2.2)]

theorem pairPoints_lList (π : D.Pairing) (z : D.LSlot) : pairPoints (lList D π z) =
    [z.1, z.2.1, π z.1, z.2.2, π z.2.1, π z.2.2] := by
  simp [lList, pairPoints]

open Classical in
theorem lmove_eq (π : D.Pairing) (z : D.LSlot) :
    D.lmove π z = if D.lvalid π z then some (D.repair π (lList D π z)) else none := by
  unfold DegSeq.lmove lList; rfl

/-- **The array writes are the l-re-pairing** (with six distinct points). -/
theorem pext_repairL (π : D.Pairing) (z : D.LSlot) (hnd : (pairPoints (lList D π z)).Nodup) :
    ∀ t < D.M, D.pext (D.repair π (lList D π z)) t = repL (D.pext π) z.1 z.2.1 z.2.2 t := by
  intro t ht
  have hnd' := hnd
  rw [pairPoints_lList] at hnd'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at hnd'
  obtain ⟨⟨n1, n2, n3, n4, n5⟩, ⟨n6, n7, n8, n9⟩, ⟨n10, n11, n12⟩, ⟨n13, n14⟩, n15⟩ := hnd'
  have hv : ∀ {p q : Fin D.M}, p ≠ q → (p : ℕ) ≠ q := fun h e => h (Fin.ext e)
  have v1 := hv n1; have v2 := hv n2; have v3 := hv n3; have v4 := hv n4; have v5 := hv n5; have v6 := hv n6
  have v7 := hv n7; have v8 := hv n8; have v9 := hv n9; have v10 := hv n10; have v11 := hv n11; have v12 := hv n12
  have v13 := hv n13; have v14 := hv n14; have v15 := hv n15
  obtain ⟨p, rfl⟩ : ∃ p : Fin D.M, (p : ℕ) = t := ⟨⟨t, ht⟩, rfl⟩
  rw [D.pext_lt]
  simp only [repL, Function.update_apply, D.pext_lt]
  by_cases hmem : p ∈ pairPoints (lList D π z)
  · obtain ⟨ab, hab, h | h⟩ := mem_pairPoints.1 hmem
    · have r := (D.repair_pair π _ hnd ab hab).1
      simp only [lList, List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl | rfl <;> (simp only at h r; subst h; rw [r]; simp [*] <;> omega)
    · have r := (D.repair_pair π _ hnd ab hab).2
      simp only [lList, List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl | rfl <;> (simp only at h r; subst h; rw [r]; simp [*] <;> omega)
  · rw [D.repair_other π _ p (fun ab hab => ⟨fun e => hmem (mem_pairPoints.2 ⟨ab, hab, Or.inl e⟩),
      fun e => hmem (mem_pairPoints.2 ⟨ab, hab, Or.inr e⟩)⟩)]
    rw [pairPoints_lList] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hmem
    have w1 := hv m1; have w2 := hv m2; have w3 := hv m3; have w4 := hv m4; have w5 := hv m5; have w6 := hv m6
    simp [w1, w2, w3, w4, w5, w6]

/-- A valid l-slot moves six distinct points. -/
theorem nodup_of_lvalid {σ : D.Pairing} (hσ : σ ∈ D.pairings) {z : D.LSlot} (hz : z ∈ D.lslots σ)
    (hv : D.lvalid σ z) : (pairPoints (lList D σ z)).Nodup := by
  have hinv := fun p => (mem_pairings.1 hσ p).1
  have hfix := fun p => (mem_pairings.1 hσ p).2
  obtain ⟨p1, p2, p3⟩ := z
  simp only [lslots, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  simp only [lvalid, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
  obtain ⟨⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10, -⟩, -⟩ := hv
  rw [pairPoints_lList]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true,
    and_true]
  have f2 := hfix p2; have f3 := hfix p3; have f1 := hfix p1
  constructorm* _ ∧ _
  all_goals first | trivial | (intro e; grind)

end LRepair

end

end FullParams

end RegularSampling
