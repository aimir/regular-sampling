/-
  The inverse switchings (full_proof.md III.1, Lemmas FB-B and FB-L): every "good" inverse tuple at a pairing `π′`
  gives a forward switching landing on `π′`, and crude counting bounds the bad tuples. These give the lower bounds
  `b̲` on the inverse counts that FB and FB′ use for their f/b-rejection.
-/
import RegularSampling.Graph.Pairing

namespace RegularSampling

/-- **Chain counting**: if each element of `S` is coded injectively by a choice of `a ∈ A`, then `b ∈ B a`, then
`c ∈ C a b`, then `d ∈ E a b c`, then `|S| ≤ |A| · k_B · k_C · k_E`. -/
theorem card_le_chain {ι α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (S : Finset ι) (f : ι → α × β × γ × δ) (hf : Set.InjOn f S) (A : Finset α) (B : α → Finset β)
    (C : α → β → Finset γ) (E : α → β → γ → Finset δ) {kB kC kE : ℕ} (hB : ∀ a, (B a).card ≤ kB)
    (hC : ∀ a b, (C a b).card ≤ kC) (hE : ∀ a b c, (E a b c).card ≤ kE)
    (hS : ∀ t ∈ S, (f t).1 ∈ A ∧ (f t).2.1 ∈ B (f t).1 ∧ (f t).2.2.1 ∈ C (f t).1 (f t).2.1 ∧
      (f t).2.2.2 ∈ E (f t).1 (f t).2.1 (f t).2.2.1) :
    S.card ≤ A.card * kB * kC * kE := by
  classical
  let T := A.sigma fun a => (B a).sigma fun b => (C a b).sigma fun c => E a b c
  have h1 : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun t => ⟨(f t).1, (f t).2.1, (f t).2.2.1, (f t).2.2.2⟩) ?_ ?_
    · intro t ht
      obtain ⟨h1, h2, h3, h4⟩ := hS t ht
      simp only [T, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe]
      exact ⟨h1, h2, h3, h4⟩
    · intro t ht s hs h
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      exact hf ht hs (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))
  refine h1.trans ?_
  simp only [T, Finset.card_sigma]
  calc ∑ a ∈ A, ∑ b ∈ B a, ∑ c ∈ C a b, (E a b c).card
      ≤ ∑ a ∈ A, ∑ b ∈ B a, ∑ c ∈ C a b, kE :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => hE a b c
    _ ≤ ∑ a ∈ A, ∑ b ∈ B a, kC * kE := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (hC a b)
    _ ≤ ∑ a ∈ A, kB * (kC * kE) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (hB a)
    _ = A.card * kB * kC * kE := by rw [Finset.sum_const, smul_eq_mul]; ring

namespace DegSeq

variable {n : ℕ} {D : DegSeq n}

/-- A repair that re-pairs points exactly as `τ` does, on top of a map agreeing with `τ` elsewhere, gives `τ`. -/
theorem repair_eq_of {σ τ : D.Pairing} (hτ : τ ∈ D.pairings) (l : List (Fin D.M × Fin D.M))
    (hnd : (pairPoints l).Nodup) (hpair : ∀ ab ∈ l, τ ab.1 = ab.2) (hoff : ∀ p ∉ pairPoints l, σ p = τ p) :
    D.repair σ l = τ := by
  funext p
  by_cases hp : p ∈ pairPoints l
  · obtain ⟨ab, hab, h | h⟩ := mem_pairPoints.1 hp
    · subst h; rw [(repair_pair σ l hnd ab hab).1, hpair ab hab]
    · subst h
      rw [(repair_pair σ l hnd ab hab).2, ← hpair ab hab, (mem_pairings.1 hτ ab.1).1]
  · rw [repair_other σ l p fun ab hab =>
      ⟨fun h => hp (mem_pairPoints.2 ⟨ab, hab, Or.inl h⟩), fun h => hp (mem_pairPoints.2 ⟨ab, hab, Or.inr h⟩)⟩]
    exact hoff p hp

set_option linter.unusedSimpArgs false in
/-- **The inverse d-switching** (III.1, FB-B): a good inverse tuple `(p₁, p₃, p₂, p₄)` at `π′` (two points at `u`,
two at `v`, six distinct vertices, `uv` absent, `uw₁, uw₃, vw₂, vw₄` single, `w₁w₂, w₃w₄` absent) gives a pairing `π`
with one more double and a valid d-slot of `π` whose switching lands on `π′`. -/
theorem dinv_spec {π' : D.Pairing} (hπ' : π' ∈ D.pairings) (hl : D.loops π' = 0) (hm : ∀ a b, D.mult π' a b ≤ 2)
    {p1 p3 p2 p4 : Fin D.M} (h13 : p1 ≠ p3) (h24 : p2 ≠ p4) (hu3 : D.owner p1 = D.owner p3)
    (hv4 : D.owner p2 = D.owner p4)
    (hnd : [D.owner p1, D.owner p2, D.owner (π' p1), D.owner (π' p2), D.owner (π' p3), D.owner (π' p4)].Nodup)
    (huv : D.mult π' (D.owner p1) (D.owner p2) = 0)
    (h15 : D.mult π' (D.owner p1) (D.owner (π' p1)) = 1) (h17 : D.mult π' (D.owner p1) (D.owner (π' p3)) = 1)
    (h26 : D.mult π' (D.owner p2) (D.owner (π' p2)) = 1) (h48 : D.mult π' (D.owner p2) (D.owner (π' p4)) = 1)
    (h56 : D.mult π' (D.owner (π' p1)) (D.owner (π' p2)) = 0)
    (h78 : D.mult π' (D.owner (π' p3)) (D.owner (π' p4)) = 0) :
    let π := D.repair π' [(p1, p2), (p3, p4), (π' p1, π' p2), (π' p3, π' p4)]
    π p1 = p2 ∧ π p3 = p4 ∧ π ∈ D.pairings ∧ (∀ a, D.mult π a a = 0) ∧ (∀ a b, D.mult π a b ≤ 2) ∧ D.doubles π' + 1 = D.doubles π ∧
      (p1, p3, π' p1, π' p3) ∈ D.dslots π ∧ D.dvalid π (p1, p3, π' p1, π' p3) ∧
      D.dmove π (p1, p3, π' p1, π' p3) = some π' := by
  classical
  dsimp only
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hinv := fun p => (mem_pairings.1 hπ' p).1
  have i1 := hinv p1
  have i2 := hinv p2
  have i3 := hinv p3
  have i4 := hinv p4
  set l : List (Fin D.M × Fin D.M) := [(p1, p2), (p3, p4), (π' p1, π' p2), (π' p3, π' p4)] with hl_def
  have hpts : pairPoints l = [p1, p2, p3, p4, π' p1, π' p2, π' p3, π' p4] := by
    simp [l, pairPoints]
  have hnodup : (pairPoints l).Nodup := by
    rw [hpts]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    grind
  have hcl : ∀ p ∈ pairPoints l, π' p ∈ pairPoints l := by
    rw [hpts]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [i1, i2, i3, i4]
  have hπ : D.repair π' l ∈ D.pairings := repair_mem_pairings hπ' l hnodup hcl
  have r1 := repair_pair π' l hnodup (p1, p2) (by simp [l])
  have r3 := repair_pair π' l hnodup (p3, p4) (by simp [l])
  have r5 := repair_pair π' l hnodup (π' p1, π' p2) (by simp [l])
  have r7 := repair_pair π' l hnodup (π' p3, π' p4) (by simp [l])
  simp only at r1 r3 r5 r7
  refine ⟨r1.1, r3.1, ?_⟩
  -- the forward switching from `π` lands back on `π′`
  have hback : D.repair (D.repair π' l) [(p1, π' p1), (p3, π' p3), (D.repair π' l p1, D.repair π' l (π' p1)),
      (D.repair π' l p3, D.repair π' l (π' p3))] = π' := by
    rw [r1.1, r3.1, r5.1, r7.1]
    refine repair_eq_of hπ' _ ?_ ?_ ?_
    · have : pairPoints [(p1, π' p1), (p3, π' p3), (p2, π' p2), (p4, π' p4)] =
          [p1, π' p1, p3, π' p3, p2, π' p2, p4, π' p4] := by simp [pairPoints]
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
      exact repair_other π' l p fun ab hab =>
        ⟨fun h => hp' (mem_pairPoints.2 ⟨ab, hab, Or.inl h⟩), fun h => hp' (mem_pairPoints.2 ⟨ab, hab, Or.inr h⟩)⟩
  have key := fun a b => mult_repair (σ := π') l hnodup a b
  rw [hpts] at key
  simp only [l, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.append_nil, i1, i2, i3, i4, ← hu3, ← hv4] at key
  have hm0 := mult_self_eq_zero hπ' hl
  have hsym := mult_symm hπ'
  have h51 : D.mult π' (D.owner (π' p1)) (D.owner p1) = 1 := by rw [hsym]; exact h15
  have h71 : D.mult π' (D.owner (π' p3)) (D.owner p1) = 1 := by rw [hsym]; exact h17
  have h62 : D.mult π' (D.owner (π' p2)) (D.owner p2) = 1 := by rw [hsym]; exact h26
  have h84 : D.mult π' (D.owner (π' p4)) (D.owner p2) = 1 := by rw [hsym]; exact h48
  have h65 : D.mult π' (D.owner (π' p2)) (D.owner (π' p1)) = 0 := by rw [hsym]; exact h56
  have h87 : D.mult π' (D.owner (π' p4)) (D.owner (π' p3)) = 0 := by rw [hsym]; exact h78
  have hvu : D.mult π' (D.owner p2) (D.owner p1) = 0 := by rw [hsym]; exact huv
  -- the slot and its validity, before abstracting the vertices
  have hslot : (p1, p3, π' p1, π' p3) ∈ D.dslots (D.repair π' l) ↔ D.mult (D.repair π' l) (D.owner p1) (D.owner p2) = 2 := by
    simp only [dslots, Finset.mem_filter, Finset.mem_univ, true_and, r1.1, r3.1, ← hv4]
    exact ⟨fun h => h.2.2.2, fun h => ⟨h13, hu3, hnd.1.1, h⟩⟩
  have hvalid : D.dvalid (D.repair π' l) (p1, p3, π' p1, π' p3) ↔
      D.mult (D.repair π' l) (D.owner (π' p1)) (D.owner (π' p2)) = 1 ∧
      D.mult (D.repair π' l) (D.owner (π' p3)) (D.owner (π' p4)) = 1 ∧
      D.mult (D.repair π' l) (D.owner p1) (D.owner (π' p1)) = 0 ∧
      D.mult (D.repair π' l) (D.owner p1) (D.owner (π' p3)) = 0 ∧
      D.mult (D.repair π' l) (D.owner p2) (D.owner (π' p2)) = 0 ∧
      D.mult (D.repair π' l) (D.owner p2) (D.owner (π' p4)) = 0 := by
    simp only [dvalid, r1.1, r5.1, r7.1]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h
      refine ⟨?_, h⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact hnd
  have hmv : D.dmove (D.repair π' l) (p1, p3, π' p1, π' p3) = some π' ↔
      D.dvalid (D.repair π' l) (p1, p3, π' p1, π' p3) := by
    unfold dmove
    constructor
    · intro h; split_ifs at h with hv; exact hv
    · intro hv; rw [if_pos hv]; exact congrArg some hback
  rw [hmv, hvalid, hslot]
  clear hslot hvalid hmv hback r1 r3 r5 r7
  generalize D.repair π' l = π at *
  generalize D.owner p1 = u at *
  generalize D.owner p2 = v at *
  generalize D.owner (π' p1) = w5 at *
  generalize D.owner (π' p2) = w6 at *
  generalize D.owner (π' p3) = w7 at *
  generalize D.owner (π' p4) = w8 at *
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, e1, -⟩ := hnd
  have hcase : ∀ a b, (((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧ D.mult π a b = 2 ∧ D.mult π' a b = 0) ∨
      (D.mult π a b = 1 ∧ D.mult π' a b = 0 ∧ a ≠ b) ∨ (D.mult π a b = 0 ∧ D.mult π' a b = 1) ∨
      (D.mult π a b = D.mult π' a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u))) := by
    intro a b
    have k := key a b
    by_cases hA : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    · left
      refine ⟨hA, ?_⟩
      rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [List.count_cons, a1, a2, a3, a4, a5, b1, b2, b3, b4, c1, c2, c3, d1, d2, e1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm a5, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm b4, Ne.symm c1, Ne.symm c2, Ne.symm c3, Ne.symm d1, Ne.symm d2, Ne.symm e1] at k <;> exact ⟨by omega, by omega⟩
    by_cases hB : (a = w5 ∧ b = w6) ∨ (a = w6 ∧ b = w5) ∨ (a = w7 ∧ b = w8) ∨ (a = w8 ∧ b = w7)
    · right; left
      rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [List.count_cons, a1, a2, a3, a4, a5, b1, b2, b3, b4, c1, c2, c3, d1, d2, e1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm a5, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm b4, Ne.symm c1, Ne.symm c2, Ne.symm c3, Ne.symm d1, Ne.symm d2, Ne.symm e1] at k <;> exact ⟨by omega, by omega, by simp [a1, a2, a3, a4, a5, b1, b2, b3, b4, c1, c2, c3, d1, d2, e1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm a5, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm b4, Ne.symm c1, Ne.symm c2, Ne.symm c3, Ne.symm d1, Ne.symm d2, Ne.symm e1]⟩
    by_cases hC : (a = u ∧ b = w5) ∨ (a = w5 ∧ b = u) ∨ (a = u ∧ b = w7) ∨ (a = w7 ∧ b = u) ∨
        (a = v ∧ b = w6) ∨ (a = w6 ∧ b = v) ∨ (a = v ∧ b = w8) ∨ (a = w8 ∧ b = v)
    · right; right; left
      rcases hC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ <;> simp [List.count_cons, a1, a2, a3, a4, a5, b1, b2, b3, b4, c1, c2, c3, d1, d2, e1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm a5, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm b4, Ne.symm c1, Ne.symm c2, Ne.symm c3, Ne.symm d1, Ne.symm d2, Ne.symm e1] at k <;> exact ⟨by omega, by omega⟩
    right; right; right
    refine ⟨?_, hA⟩
    have ho : List.count (a, b) [(u, w5), (v, w6), (u, w7), (v, w8), (w5, u), (w6, v), (w7, u), (w8, v)] = 0 := by
      refine List.count_eq_zero.2 ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        apply hC <;> simp
    have hn : List.count (a, b) [(u, v), (v, u), (u, v), (v, u), (w5, w6), (w6, w5), (w7, w8), (w8, w7)] = 0 := by
      refine List.count_eq_zero.2 ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        first | (apply hA; simp; done) | (apply hB; simp; done)
    rw [ho, hn] at k
    omega
  have huv2 : D.mult π u v = 2 := by have k := key u v; simp [List.count_cons, a1, a2, a3, a4, a5, b1, b2, b3, b4, c1, c2, c3, d1, d2, e1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm a5, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm b4, Ne.symm c1, Ne.symm c2, Ne.symm c3, Ne.symm d1, Ne.symm d2, Ne.symm e1] at k; omega
  have f1 : D.mult π w5 w6 = 1 := by have k := key w5 w6; simp [List.count_cons, a1, a2, a3, a4, a5, b1, b2, b3, b4, c1, c2, c3, d1, d2, e1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm a5, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm b4, Ne.symm c1, Ne.symm c2, Ne.symm c3, Ne.symm d1, Ne.symm d2, Ne.symm e1] at k; omega
  have f2 : D.mult π w7 w8 = 1 := by have k := key w7 w8; simp [List.count_cons, a1, a2, a3, a4, a5, b1, b2, b3, b4, c1, c2, c3, d1, d2, e1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm a5, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm b4, Ne.symm c1, Ne.symm c2, Ne.symm c3, Ne.symm d1, Ne.symm d2, Ne.symm e1] at k; omega
  have f3 : D.mult π u w5 = 0 := by have k := key u w5; simp [List.count_cons, a1, a2, a3, a4, a5, b1, b2, b3, b4, c1, c2, c3, d1, d2, e1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm a5, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm b4, Ne.symm c1, Ne.symm c2, Ne.symm c3, Ne.symm d1, Ne.symm d2, Ne.symm e1] at k; omega
  have f4 : D.mult π u w7 = 0 := by have k := key u w7; simp [List.count_cons, a1, a2, a3, a4, a5, b1, b2, b3, b4, c1, c2, c3, d1, d2, e1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm a5, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm b4, Ne.symm c1, Ne.symm c2, Ne.symm c3, Ne.symm d1, Ne.symm d2, Ne.symm e1] at k; omega
  have f5 : D.mult π v w6 = 0 := by have k := key v w6; simp [List.count_cons, a1, a2, a3, a4, a5, b1, b2, b3, b4, c1, c2, c3, d1, d2, e1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm a5, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm b4, Ne.symm c1, Ne.symm c2, Ne.symm c3, Ne.symm d1, Ne.symm d2, Ne.symm e1] at k; omega
  have f6 : D.mult π v w8 = 0 := by have k := key v w8; simp [List.count_cons, a1, a2, a3, a4, a5, b1, b2, b3, b4, c1, c2, c3, d1, d2, e1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm a5, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm b4, Ne.symm c1, Ne.symm c2, Ne.symm c3, Ne.symm d1, Ne.symm d2, Ne.symm e1] at k; omega
  refine ⟨hπ, fun a => ?_, fun a b => ?_, ?_, huv2, ⟨f1, f2, f3, f4, f5, f6⟩, ⟨f1, f2, f3, f4, f5, f6⟩⟩
  · rcases hcase a a with ⟨hA, -, -⟩ | ⟨-, -, hne⟩ | ⟨h0, -⟩ | ⟨heq, -⟩
    · rcases hA with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact absurd h a1
      · exact absurd h.symm a1
    · exact absurd rfl hne
    · exact h0
    · rw [heq]; exact hm0 a
  · rcases hcase a b with ⟨-, h2, -⟩ | ⟨h1, -, -⟩ | ⟨h0, -⟩ | ⟨heq, -⟩
    · omega
    · omega
    · omega
    · rw [heq]; exact hm a b
  · refine doubles_succ hπ a1 huv2 fun a b => ?_
    rcases hcase a b with ⟨hA, h2, h0⟩ | ⟨h1, h0, -⟩ | ⟨h0, h1⟩ | ⟨heq, hA⟩
    · rw [h0]; simp only [OfNat.zero_ne_ofNat, false_iff, not_and, not_not]; exact fun _ => hA
    · rw [h0, h1]; simp
    · rw [h0, h1]; simp
    · rw [heq]; exact ⟨fun h => ⟨h, hA⟩, fun h => h.1⟩


open Classical in
variable (D) in
/-- Inverse d-tuples `(p₁, p₃, p₂, p₄)`: distinct points `p₁, p₃` at a vertex `u` and distinct `p₂, p₄` at `v ≠ u`. -/
noncomputable def dtuples : Finset D.DSlot :=
  Finset.univ.filter fun t => D.owner t.1 = D.owner t.2.1 ∧ t.1 ≠ t.2.1 ∧ D.owner t.2.2.1 = D.owner t.2.2.2 ∧
    t.2.2.1 ≠ t.2.2.2 ∧ D.owner t.1 ≠ D.owner t.2.2.1

/-- Ordered pairs of distinct points at `u`: `[y_u]₂`. -/
theorem card_offDiag_pointsAt (u : Fin n) :
    (D.pointsAt u).offDiag.card = if u ∈ D.R then D.y u * (D.y u - 1) else 0 := by
  rw [Finset.offDiag_card, D.card_pointsAt]
  split_ifs
  · rw [Nat.mul_sub_one]
  · rfl

theorem sum_offDiag_pointsAt : ∑ u, (D.pointsAt u).offDiag.card = D.M2 := by
  classical
  simp_rw [card_offDiag_pointsAt]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rfl

theorem sum_sq_offDiag_pointsAt : ∑ u, (D.pointsAt u).offDiag.card ^ 2 = D.sumSq := by
  classical
  simp_rw [card_offDiag_pointsAt]
  have : ∀ u : Fin n, (if u ∈ D.R then D.y u * (D.y u - 1) else 0) ^ 2 =
      if u ∈ D.R then (D.y u * (D.y u - 1)) ^ 2 else 0 := fun u => by split_ifs <;> simp
  simp_rw [this]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rfl

theorem _root_.RegularSampling.sum_ne_add_sum_sq {n : ℕ} (c : Fin n → ℕ) :
    (∑ uv : Fin n × Fin n, if uv.1 ≠ uv.2 then c uv.1 * c uv.2 else 0) + ∑ u, c u ^ 2 = (∑ u, c u) ^ 2 := by
  rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have : ∀ v, c u * c v = (if u ≠ v then c u * c v else 0) + (if u = v then c u * c v else 0) := fun v => by
    by_cases h : u = v <;> simp [h]
  rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp [sq]

/-- **The number of inverse d-tuples**: `Σ_{u ≠ v} [y_u]₂[y_v]₂ = M₂² − Σ_u [y_u]₂²`. -/
theorem card_dtuples : (D.dtuples).card + D.sumSq = D.M2 ^ 2 := by
  classical
  set c : Fin n → ℕ := fun u => (D.pointsAt u).offDiag.card with hc
  have hfib : ∀ uv : Fin n × Fin n, ((D.dtuples).filter fun t => (D.owner t.1, D.owner t.2.2.1) = uv).card =
      if uv.1 ≠ uv.2 then c uv.1 * c uv.2 else 0 := by
    rintro ⟨u, v⟩
    split_ifs with huv
    · have : ((D.dtuples).filter fun t => (D.owner t.1, D.owner t.2.2.1) = (u, v)) =
          ((D.pointsAt u).offDiag ×ˢ (D.pointsAt v).offDiag).map (Equiv.prodAssoc _ _ _).toEmbedding := by
        ext ⟨a, b, c', d⟩
        simp only [dtuples, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_map,
          Finset.mem_product, Finset.mem_offDiag, mem_pointsAt, Equiv.coe_toEmbedding, Prod.exists,
          Equiv.prodAssoc_apply]
        constructor
        · rintro ⟨⟨h1, h2, h3, h4, -⟩, rfl, rfl⟩
          exact ⟨a, b, c', d, ⟨⟨rfl, h1.symm, h2⟩, rfl, h3.symm, h4⟩, rfl, rfl, rfl, rfl⟩
        · rintro ⟨a', b', c'', d', ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, rfl, rfl, rfl, rfl⟩
          exact ⟨⟨h1.trans h2.symm, h3, h4.trans h5.symm, h6, by rw [h1, h4]; exact huv⟩, h1, h4⟩
      rw [this, Finset.card_map, Finset.card_product]
    · simp only [not_not] at huv
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t ht h
      simp only [dtuples, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [Prod.mk.injEq] at h
      exact ht.2.2.2.2 (h.1.trans (huv.trans h.2.symm))
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t => (D.owner t.1, D.owner t.2.2.1)) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  simp_rw [hfib]
  rw [← sum_offDiag_pointsAt, ← sum_sq_offDiag_pointsAt]
  exact sum_ne_add_sum_sq c

/-! ### Small counting facts -/

/-- Points whose partner lies at `w`: as many as points at `w`. -/
theorem card_partners_le {π : D.Pairing} (hπ : π ∈ D.pairings) (w : Fin n) :
    (Finset.univ.filter fun x => D.owner (π x) = w).card ≤ D.maxDeg := by
  classical
  refine le_trans ?_ (D.card_pointsAt_le w)
  refine Finset.card_le_card_of_injOn π (fun x hx => ?_) (fun x _ y _ h => ?_)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
    simpa [mem_pointsAt] using hx
  · have := congrArg π h
    rwa [(mem_pairings.1 hπ x).1, (mem_pairings.1 hπ y).1] at this

theorem card_pointsAt_biUnion_le (s : Finset (Fin D.M)) (g : Fin D.M → Fin n) :
    (s.biUnion fun q => D.pointsAt (g q)).card ≤ s.card * D.maxDeg := by
  classical
  refine Finset.card_biUnion_le.trans ?_
  rw [← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun q _ => D.card_pointsAt_le _

open Classical in
variable (D) in
/-- Ordered pairs of distinct points at a common vertex: `M₂` of them. -/
noncomputable def ptPairs : Finset (Fin D.M × Fin D.M) :=
  Finset.univ.filter fun ab => D.owner ab.1 = D.owner ab.2 ∧ ab.1 ≠ ab.2

theorem card_ptPairs : (D.ptPairs).card = D.M2 := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun ab => D.owner ab.1) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _), ← sum_offDiag_pointsAt]
  refine Finset.sum_congr rfl fun u _ => congrArg Finset.card ?_
  ext ⟨a, b⟩
  simp only [ptPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag, mem_pointsAt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, h1.symm.trans h3, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1.trans h2.symm, h3⟩, h1⟩

theorem mult_pos_self (π : D.Pairing) (p : Fin D.M) : 0 < D.mult π (D.owner p) (D.owner (π p)) := by
  classical
  exact Finset.card_pos.2 ⟨p, by simp⟩

theorem two_le_mult (π : D.Pairing) {p q : Fin D.M} (hpq : p ≠ q) (ho : D.owner p = D.owner q)
    (hw : D.owner (π p) = D.owner (π q)) : 2 ≤ D.mult π (D.owner p) (D.owner (π p)) := by
  classical
  unfold mult
  rw [← Finset.card_pair hpq]
  refine Finset.card_le_card fun r hr => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl <;> simp [ho, hw]

theorem owner_ne_partner {π : D.Pairing} (hπ : π ∈ D.pairings) (hl : D.loops π = 0) (p : Fin D.M) :
    D.owner p ≠ D.owner (π p) := by
  intro h
  have := mult_pos_self π p
  rw [← h, mult_self_eq_zero hπ hl] at this
  exact lt_irrefl _ this

open Classical in
variable (D) in
/-- Points whose pair lies in a double. -/
noncomputable def dblPoints (π : D.Pairing) : Finset (Fin D.M) :=
  Finset.univ.filter fun p => D.owner p ≠ D.owner (π p) ∧ D.mult π (D.owner p) (D.owner (π p)) = 2

theorem card_dblPoints {π : D.Pairing} (hπ : π ∈ D.pairings) : (D.dblPoints π).card = 4 * D.doubles π := by
  classical
  rw [← card_double_points hπ]
  unfold dblPoints
  congr 1

/-! ### The bad inverse d-tuples (Lemma FB-B) -/

section BadD

variable {π' : D.Pairing}

theorem mem_dtuples {t : D.DSlot} : t ∈ D.dtuples ↔ D.owner t.1 = D.owner t.2.1 ∧ t.1 ≠ t.2.1 ∧
    D.owner t.2.2.1 = D.owner t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧ D.owner t.1 ≠ D.owner t.2.2.1 := by
  classical
  simp [dtuples]

/-- (d) `u, v` adjacent: the oriented pair `u → v`, then `p₁, p₃, p₂, p₄`. -/
theorem card_badD_uv :
    ((D.dtuples).filter fun t => D.mult π' (D.owner t.1) (D.owner t.2.2.1) ≠ 0).card ≤ D.M * D.maxDeg ^ 4 := by
  classical
  let Sq : Fin D.M → Finset D.DSlot := fun q => Finset.univ.filter fun t => D.owner t.1 = D.owner q ∧
    D.owner t.2.1 = D.owner q ∧ D.owner t.2.2.1 = D.owner (π' q) ∧ D.owner t.2.2.2 = D.owner (π' q)
  have hsub : ((D.dtuples).filter fun t => D.mult π' (D.owner t.1) (D.owner t.2.2.1) ≠ 0) ⊆
      Finset.univ.biUnion Sq := by
    intro t ht
    rw [Finset.mem_filter, mem_dtuples] at ht
    obtain ⟨⟨h13, -, h24, -, -⟩, hm⟩ := ht
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hm)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Sq, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨q, hq.1.symm, h13.symm.trans hq.1.symm, hq.2.symm, h24.symm.trans hq.2.symm⟩
  have hSq : ∀ q, (Sq q).card ≤ D.maxDeg ^ 4 := fun q => by
    have := card_le_chain (Sq q) id (fun _ _ _ _ h => h) (D.pointsAt (D.owner q)) (fun _ => D.pointsAt (D.owner q))
      (fun _ _ => D.pointsAt (D.owner (π' q))) (fun _ _ _ => D.pointsAt (D.owner (π' q)))
      (fun _ => D.card_pointsAt_le _) (fun _ _ => D.card_pointsAt_le _) (fun _ _ _ => D.card_pointsAt_le _)
      (fun t ht => by
        simp only [Sq, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp only [id, mem_pointsAt]
        exact ht)
    calc (Sq q).card ≤ (D.pointsAt (D.owner q)).card * D.maxDeg * D.maxDeg * D.maxDeg := this
      _ ≤ D.maxDeg * D.maxDeg * D.maxDeg * D.maxDeg := by gcongr; exact D.card_pointsAt_le _
      _ = D.maxDeg ^ 4 := by ring
  calc _ ≤ (Finset.univ.biUnion Sq).card := Finset.card_le_card hsub
    _ ≤ ∑ q, (Sq q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q : Fin D.M, D.maxDeg ^ 4 := Finset.sum_le_sum fun q _ => hSq q
    _ = D.M * D.maxDeg ^ 4 := by simp

/-- `w(π′p) = w(π′q)` for `p` among the first and `q` among the second two points: `p`, its partner, `q` (via the
partners at `w(π′p)`), and the fourth point. -/
theorem card_badD_ww (hπ' : π' ∈ D.pairings) (f : D.DSlot → D.DSlot) (hf : Set.InjOn f (D.dtuples : Set D.DSlot))
    (P : D.DSlot → Prop) [DecidablePred P]
    (hS : ∀ t ∈ D.dtuples, P t → D.owner (f t).2.1 = D.owner (f t).1 ∧
      D.owner (π' (f t).2.2.1) = D.owner (π' (f t).1) ∧ D.owner (f t).2.2.2 = D.owner (f t).2.2.1) :
    ((D.dtuples).filter P).card ≤ D.M * D.maxDeg ^ 3 := by
  classical
  have := card_le_chain ((D.dtuples).filter P) f (hf.mono fun x hx => (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1)
    Finset.univ (fun a => D.pointsAt (D.owner a)) (fun a _ => Finset.univ.filter fun x => D.owner (π' x) = D.owner (π' a))
    (fun _ _ c => D.pointsAt (D.owner c))
    (fun _ => D.card_pointsAt_le _) (fun _ _ => card_partners_le hπ' _) (fun _ _ _ => D.card_pointsAt_le _)
    (fun t ht => by
      rw [Finset.mem_filter] at ht
      obtain ⟨h1, h2, h3⟩ := hS t ht.1 ht.2
      simp only [Finset.mem_univ, mem_pointsAt, Finset.mem_filter, true_and]
      exact ⟨h1, h2, h3⟩)
  rw [Finset.card_univ, Fintype.card_fin] at this
  calc _ ≤ D.M * D.maxDeg * D.maxDeg * D.maxDeg := this
    _ = D.M * D.maxDeg ^ 3 := by ring

/-- A created edge in a double: the oriented double pair, the other point at its vertex, then an ordered pair at a
common vertex. -/
theorem card_badD_dbl (hπ' : π' ∈ D.pairings) (hl : D.loops π' = 0) (f : D.DSlot → D.DSlot)
    (hf : Set.InjOn f (D.dtuples : Set D.DSlot)) (P : D.DSlot → Prop) [DecidablePred P]
    (hS : ∀ t ∈ D.dtuples, P t → D.mult π' (D.owner (f t).1) (D.owner (π' (f t).1)) = 2 ∧
      D.owner (f t).2.1 = D.owner (f t).1 ∧ (f t).2.2 ∈ D.ptPairs) :
    ((D.dtuples).filter P).card ≤ 4 * D.doubles π' * D.maxDeg * D.M2 := by
  classical
  have := card_le_chain ((D.dtuples).filter P) (fun t => ((f t).1, (f t).2.1, (f t).2.2, ()))
    (fun t ht s hs h => hf (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 hs).1 (by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1)))
    (D.dblPoints π') (fun a => D.pointsAt (D.owner a)) (fun _ _ => D.ptPairs) (fun _ _ _ => Finset.univ)
    (kE := 1) (fun _ => D.card_pointsAt_le _) (fun _ _ => le_of_eq card_ptPairs) (fun _ _ _ => by simp)
    (fun t ht => by
      rw [Finset.mem_filter] at ht
      obtain ⟨h1, h2, h3⟩ := hS t ht.1 ht.2
      simp only [dblPoints, Finset.mem_filter, Finset.mem_univ, true_and, mem_pointsAt, and_true]
      exact ⟨⟨owner_ne_partner hπ' hl _, h1⟩, h2, h3⟩)
  rw [card_dblPoints hπ'] at this
  simpa using this

/-- `w₁w₂` adjacent: `p₁`, the partner `π′p₂` of `p₂` (at a vertex adjacent to `w₁`), then `p₃` and `p₄`. -/
theorem card_badD_ww_adj (f : D.DSlot → D.DSlot)
    (hf : Set.InjOn f (D.dtuples : Set D.DSlot)) (P : D.DSlot → Prop) [DecidablePred P]
    (hS : ∀ t ∈ D.dtuples, P t → (∃ q, D.owner q = D.owner (π' (f t).1) ∧ D.owner (π' q) = D.owner (f t).2.1) ∧
      D.owner (f t).2.2.1 = D.owner (f t).1 ∧ D.owner (f t).2.2.2 = D.owner (π' (f t).2.1)) :
    ((D.dtuples).filter P).card ≤ D.M * D.maxDeg ^ 4 := by
  classical
  have := card_le_chain ((D.dtuples).filter P) f (hf.mono fun x hx => (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1)
    Finset.univ (fun a => (D.pointsAt (D.owner (π' a))).biUnion fun q => D.pointsAt (D.owner (π' q)))
    (fun a _ => D.pointsAt (D.owner a)) (fun _ b _ => D.pointsAt (D.owner (π' b)))
    (kB := D.maxDeg * D.maxDeg)
    (fun a => (card_pointsAt_biUnion_le _ _).trans (Nat.mul_le_mul_right _ (D.card_pointsAt_le _)))
    (fun _ _ => D.card_pointsAt_le _) (fun _ _ _ => D.card_pointsAt_le _)
    (fun t ht => by
      rw [Finset.mem_filter] at ht
      obtain ⟨⟨q, hq1, hq2⟩, h2, h3⟩ := hS t ht.1 ht.2
      simp only [Finset.mem_univ, mem_pointsAt, Finset.mem_biUnion, true_and]
      exact ⟨⟨q, hq1, hq2.symm⟩, h2, h3⟩)
  rw [Finset.card_univ, Fintype.card_fin] at this
  calc _ ≤ D.M * (D.maxDeg * D.maxDeg) * D.maxDeg * D.maxDeg := this
    _ = D.M * D.maxDeg ^ 4 := by ring

variable (D) in
/-- The good inverse d-tuples `(p₁, p₃, p₂, p₄)` at `π′`: the hypotheses of `dinv_spec`. -/
def DGood (π' : D.Pairing) (t : D.DSlot) : Prop :=
  [D.owner t.1, D.owner t.2.2.1, D.owner (π' t.1), D.owner (π' t.2.2.1), D.owner (π' t.2.1),
      D.owner (π' t.2.2.2)].Nodup ∧
    D.mult π' (D.owner t.1) (D.owner t.2.2.1) = 0 ∧
    D.mult π' (D.owner t.1) (D.owner (π' t.1)) = 1 ∧ D.mult π' (D.owner t.1) (D.owner (π' t.2.1)) = 1 ∧
    D.mult π' (D.owner t.2.2.1) (D.owner (π' t.2.2.1)) = 1 ∧
    D.mult π' (D.owner t.2.2.1) (D.owner (π' t.2.2.2)) = 1 ∧
    D.mult π' (D.owner (π' t.1)) (D.owner (π' t.2.2.1)) = 0 ∧
    D.mult π' (D.owner (π' t.2.1)) (D.owner (π' t.2.2.2)) = 0

/-- A tuple avoiding the eleven bad events is good. -/
theorem dgood_of (hπ' : π' ∈ D.pairings) (hl : D.loops π' = 0) (hm : ∀ a b, D.mult π' a b ≤ 2)
    {t : D.DSlot} (ht : t ∈ D.dtuples)
    (n1 : D.mult π' (D.owner t.1) (D.owner t.2.2.1) = 0)
    (n2 : D.owner (π' t.1) ≠ D.owner (π' t.2.2.1)) (n3 : D.owner (π' t.1) ≠ D.owner (π' t.2.2.2))
    (n4 : D.owner (π' t.2.1) ≠ D.owner (π' t.2.2.1)) (n5 : D.owner (π' t.2.1) ≠ D.owner (π' t.2.2.2))
    (n6 : D.mult π' (D.owner t.1) (D.owner (π' t.1)) ≠ 2) (n7 : D.mult π' (D.owner t.2.1) (D.owner (π' t.2.1)) ≠ 2)
    (n8 : D.mult π' (D.owner t.2.2.1) (D.owner (π' t.2.2.1)) ≠ 2)
    (n9 : D.mult π' (D.owner t.2.2.2) (D.owner (π' t.2.2.2)) ≠ 2)
    (n10 : D.mult π' (D.owner (π' t.1)) (D.owner (π' t.2.2.1)) = 0)
    (n11 : D.mult π' (D.owner (π' t.2.1)) (D.owner (π' t.2.2.2)) = 0) : D.DGood π' t := by
  obtain ⟨p1, p3, p2, p4⟩ := t
  rw [mem_dtuples] at ht
  obtain ⟨h13, hne13, h24, hne24, huv⟩ := ht
  simp only at n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 h13 hne13 h24 hne24 huv
  dsimp only [DGood]
  have hsym := mult_symm hπ'
  have hz : ∀ p, D.mult π' (D.owner p) (D.owner (π' p)) ≠ 0 := fun p => (mult_pos_self π' p).ne'
  have hnl := owner_ne_partner hπ' hl
  have m1 := mult_pos_self π' p1
  have m3 := mult_pos_self π' p3
  have m2 := mult_pos_self π' p2
  have m4 := mult_pos_self π' p4
  have k1 := hm (D.owner p1) (D.owner (π' p1))
  have k3 := hm (D.owner p3) (D.owner (π' p3))
  have k2 := hm (D.owner p2) (D.owner (π' p2))
  have k4 := hm (D.owner p4) (D.owner (π' p4))
  refine ⟨?_, n1, by omega, by rw [h13]; omega, by omega, by rw [h24]; omega, n10, n11⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true]
  refine ⟨⟨huv, hnl p1, fun h => ?_, h13 ▸ hnl p3, fun h => ?_⟩, ⟨fun h => ?_, hnl p2, fun h => ?_, h24 ▸ hnl p4⟩,
    ⟨n2, fun h => ?_, n3⟩, ⟨fun h => n4 h.symm, fun h => ?_⟩, n5⟩
  · apply hz p2; rw [← h, hsym]; exact n1
  · apply hz p4; rw [← h, ← h24, hsym]; exact n1
  · apply hz p1; rw [← h]; exact n1
  · apply hz p3; rw [← h, ← h13]; exact n1
  · have := two_le_mult π' hne13 h13 h; omega
  · have := two_le_mult π' hne24 h24 h; omega

open Classical in
/-- **Lemma FB-B** (counting, III.1): at a loop-free pairing `π′` of multiplicity ≤ 2, at least `b̲_D(j′)` inverse
d-tuples are good. -/
theorem bloD_le_card_dgood (hπ' : π' ∈ D.pairings) (hl : D.loops π' = 0) (hm : ∀ a b, D.mult π' a b ≤ 2) :
    D.bloD (D.doubles π') ≤ ((D.dtuples).filter (D.DGood π')).card := by
  classical
  have hinv := fun p => (mem_pairings.1 hπ' p).1
  obtain ⟨B1, hB1⟩ : ∃ B, B = (D.dtuples).filter fun t => D.mult π' (D.owner t.1) (D.owner t.2.2.1) ≠ 0 := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B, B = (D.dtuples).filter fun t => D.owner (π' t.1) = D.owner (π' t.2.2.1) := ⟨_, rfl⟩
  obtain ⟨B3, hB3⟩ : ∃ B, B = (D.dtuples).filter fun t => D.owner (π' t.1) = D.owner (π' t.2.2.2) := ⟨_, rfl⟩
  obtain ⟨B4, hB4⟩ : ∃ B, B = (D.dtuples).filter fun t => D.owner (π' t.2.1) = D.owner (π' t.2.2.1) := ⟨_, rfl⟩
  obtain ⟨B5, hB5⟩ : ∃ B, B = (D.dtuples).filter fun t => D.owner (π' t.2.1) = D.owner (π' t.2.2.2) := ⟨_, rfl⟩
  obtain ⟨B6, hB6⟩ : ∃ B, B = (D.dtuples).filter fun t => D.mult π' (D.owner t.1) (D.owner (π' t.1)) = 2 := ⟨_, rfl⟩
  obtain ⟨B7, hB7⟩ : ∃ B, B = (D.dtuples).filter fun t => D.mult π' (D.owner t.2.1) (D.owner (π' t.2.1)) = 2 := ⟨_, rfl⟩
  obtain ⟨B8, hB8⟩ : ∃ B, B = (D.dtuples).filter fun t => D.mult π' (D.owner t.2.2.1) (D.owner (π' t.2.2.1)) = 2 := ⟨_, rfl⟩
  obtain ⟨B9, hB9⟩ : ∃ B, B = (D.dtuples).filter fun t => D.mult π' (D.owner t.2.2.2) (D.owner (π' t.2.2.2)) = 2 := ⟨_, rfl⟩
  obtain ⟨B10, hB10⟩ : ∃ B, B = (D.dtuples).filter fun t => D.mult π' (D.owner (π' t.1)) (D.owner (π' t.2.2.1)) ≠ 0 := ⟨_, rfl⟩
  obtain ⟨B11, hB11⟩ : ∃ B, B = (D.dtuples).filter fun t => D.mult π' (D.owner (π' t.2.1)) (D.owner (π' t.2.2.2)) ≠ 0 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (D.dtuples).filter (D.DGood π') := ⟨_, rfl⟩
  rw [← hG]
  have hcov : D.dtuples ⊆ (((((((((((G ∪ B1) ∪ B2) ∪ B3) ∪ B4) ∪ B5) ∪ B6) ∪ B7) ∪ B8) ∪ B9) ∪ B10) ∪ B11) := by
    intro t ht
    subst hG hB1 hB2 hB3 hB4 hB5 hB6 hB7 hB8 hB9 hB10 hB11
    simp only [Finset.mem_union, Finset.mem_filter, ht, true_and]
    by_contra hc
    simp only [not_or, not_not, ne_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩, n9⟩, n10⟩, n11⟩ := hc
    exact hg (dgood_of hπ' hl hm ht n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11)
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
  have b1 : B1.card ≤ D.M * D.maxDeg ^ 4 := by rw [hB1]; exact card_badD_uv
  have b2 : B2.card ≤ D.M * D.maxDeg ^ 3 := by
    rw [hB2]
    refine card_badD_ww hπ' id (fun _ _ _ _ h => h) _ fun t ht hP => ?_
    rw [mem_dtuples] at ht
    exact ⟨ht.1.symm, hP.symm, ht.2.2.1.symm⟩
  have b3 : B3.card ≤ D.M * D.maxDeg ^ 3 := by
    rw [hB3]
    refine card_badD_ww hπ' (fun t => (t.1, t.2.1, t.2.2.2, t.2.2.1))
      (fun a _ b _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.2 h.2.2.1)))
      _ fun t ht hP => ?_
    rw [mem_dtuples] at ht
    exact ⟨ht.1.symm, hP.symm, ht.2.2.1⟩
  have b4 : B4.card ≤ D.M * D.maxDeg ^ 3 := by
    rw [hB4]
    refine card_badD_ww hπ' (fun t => (t.2.1, t.1, t.2.2.1, t.2.2.2))
      (fun a _ b _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 (Prod.ext h.2.2.1 h.2.2.2)))
      _ fun t ht hP => ?_
    rw [mem_dtuples] at ht
    exact ⟨ht.1, hP.symm, ht.2.2.1.symm⟩
  have b5 : B5.card ≤ D.M * D.maxDeg ^ 3 := by
    rw [hB5]
    refine card_badD_ww hπ' (fun t => (t.2.1, t.1, t.2.2.2, t.2.2.1))
      (fun a _ b _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 (Prod.ext h.2.2.2 h.2.2.1)))
      _ fun t ht hP => ?_
    rw [mem_dtuples] at ht
    exact ⟨ht.1, hP.symm, ht.2.2.1⟩
  have b6 : B6.card ≤ 4 * D.doubles π' * D.maxDeg * D.M2 := by
    rw [hB6]
    refine card_badD_dbl hπ' hl id (fun _ _ _ _ h => h) _ fun t ht hP => ?_
    rw [mem_dtuples] at ht
    refine ⟨hP, ht.1.symm, ?_⟩
    simp only [ptPairs, Finset.mem_filter, Finset.mem_univ, true_and, id]
    exact ⟨ht.2.2.1, ht.2.2.2.1⟩
  have b7 : B7.card ≤ 4 * D.doubles π' * D.maxDeg * D.M2 := by
    rw [hB7]
    refine card_badD_dbl hπ' hl (fun t => (t.2.1, t.1, t.2.2.1, t.2.2.2))
      (fun a _ b _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 (Prod.ext h.2.2.1 h.2.2.2)))
      _ fun t ht hP => ?_
    rw [mem_dtuples] at ht
    refine ⟨hP, ht.1, ?_⟩
    simp only [ptPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨ht.2.2.1, ht.2.2.2.1⟩
  have b8 : B8.card ≤ 4 * D.doubles π' * D.maxDeg * D.M2 := by
    rw [hB8]
    refine card_badD_dbl hπ' hl (fun t => (t.2.2.1, t.2.2.2, t.1, t.2.1))
      (fun a _ b _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.2.1 (Prod.ext h.2.2.2 (Prod.ext h.1 h.2.1)))
      _ fun t ht hP => ?_
    rw [mem_dtuples] at ht
    refine ⟨hP, ht.2.2.1.symm, ?_⟩
    simp only [ptPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨ht.1, ht.2.1⟩
  have b9 : B9.card ≤ 4 * D.doubles π' * D.maxDeg * D.M2 := by
    rw [hB9]
    refine card_badD_dbl hπ' hl (fun t => (t.2.2.2, t.2.2.1, t.1, t.2.1))
      (fun a _ b _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.2.1 (Prod.ext h.2.2.2 (Prod.ext h.2.1 h.1)))
      _ fun t ht hP => ?_
    rw [mem_dtuples] at ht
    refine ⟨hP, ht.2.2.1, ?_⟩
    simp only [ptPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨ht.1, ht.2.1⟩
  have b10 : B10.card ≤ D.M * D.maxDeg ^ 4 := by
    rw [hB10]
    refine card_badD_ww_adj (π' := π') (fun t => (t.1, π' t.2.2.1, t.2.1, t.2.2.2))
      (fun a _ b _ h => by
        simp only [Prod.mk.injEq] at h
        have h2 := congrArg π' h.2.1
        rw [hinv, hinv] at h2
        exact Prod.ext h.1 (Prod.ext h.2.2.1 (Prod.ext h2 h.2.2.2)))
      _ fun t ht hP => ?_
    rw [mem_dtuples] at ht
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hP)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨⟨q, hq.1, hq.2⟩, ht.1.symm, ?_⟩
    simp only [hinv]
    exact ht.2.2.1.symm
  have b11 : B11.card ≤ D.M * D.maxDeg ^ 4 := by
    rw [hB11]
    refine card_badD_ww_adj (π' := π') (fun t => (t.2.1, π' t.2.2.2, t.1, t.2.2.1))
      (fun a _ b _ h => by
        simp only [Prod.mk.injEq] at h
        have h2 := congrArg π' h.2.1
        rw [hinv, hinv] at h2
        exact Prod.ext h.2.2.1 (Prod.ext h.1 (Prod.ext h.2.2.2 h2)))
      _ fun t ht hP => ?_
    rw [mem_dtuples] at ht
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hP)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨⟨q, hq.1, hq.2⟩, ht.1, ?_⟩
    simp only [hinv]
    exact ht.2.2.1
  have hdt := card_dtuples (D := D)
  have hsum : (D.dtuples).card + D.sumSq ≤ G.card + 3 * (D.M * D.maxDeg ^ 4) + 4 * (D.M * D.maxDeg ^ 3) +
      4 * (4 * D.doubles π' * D.maxDeg * D.M2) + D.sumSq := by omega
  unfold bloD
  rw [Int.toNat_le]
  have e1 : ((D.M2 ^ 2 : ℕ) : ℤ) ≤ ((G.card + 3 * (D.M * D.maxDeg ^ 4) + 4 * (D.M * D.maxDeg ^ 3) +
      4 * (4 * D.doubles π' * D.maxDeg * D.M2) + D.sumSq : ℕ) : ℤ) := by exact_mod_cast hdt ▸ hsum
  push_cast at e1
  have hpos : (0 : ℤ) ≤ D.doubles π' * D.maxDeg * D.M2 := by positivity
  linarith

open Classical in
/-- **Good inverse d-tuples inject into the forward switchings landing on `π′`.** -/
theorem card_dgood_le {ζ : Type} [DecidableEq ζ] (hπ' : π' ∈ D.pairings) (hl : D.loops π' = 0)
    (hm : ∀ a b, D.mult π' a b ≤ 2) (ι : D.DSlot → ζ) (hι : Function.Injective ι)
    (T : Finset (Σ _ : D.Pairing, ζ))
    (hT : ∀ π z, π ∈ D.pairings → D.loops π = 0 → (∀ a b, D.mult π a b ≤ 2) → D.doubles π = D.doubles π' + 1 →
      z ∈ D.dslots π → D.dmove π z = some π' → (⟨π, ι z⟩ : Σ _ : D.Pairing, ζ) ∈ T) :
    ((D.dtuples).filter (D.DGood π')).card ≤ T.card := by
  classical
  refine Finset.card_le_card_of_injOn (fun t => ⟨D.repair π' [(t.1, t.2.2.1), (t.2.1, t.2.2.2),
    (π' t.1, π' t.2.2.1), (π' t.2.1, π' t.2.2.2)], ι (t.1, t.2.1, π' t.1, π' t.2.1)⟩) ?_ ?_
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter, mem_dtuples] at ht
    obtain ⟨⟨h13, hne13, h24, hne24, -⟩, hnd, huv, h15, h17, h26, h48, h56, h78⟩ := ht
    obtain ⟨-, -, hπ, hd0, hm2, hdd, hz, -, hmv⟩ :=
      dinv_spec hπ' hl hm hne13 hne24 h13 h24 hnd huv h15 h17 h26 h48 h56 h78
    exact hT _ _ hπ (loops_eq_zero_of hd0) hm2 hdd.symm hz hmv
  · intro t ht s hs h
    rw [Finset.mem_coe, Finset.mem_filter, mem_dtuples] at ht hs
    obtain ⟨⟨h13, hne13, h24, hne24, -⟩, hnd, huv, h15, h17, h26, h48, h56, h78⟩ := ht
    obtain ⟨⟨h13', hne13', h24', hne24', -⟩, hnd', huv', h15', h17', h26', h48', h56', h78'⟩ := hs
    obtain ⟨r1, r3, -⟩ := dinv_spec hπ' hl hm hne13 hne24 h13 h24 hnd huv h15 h17 h26 h48 h56 h78
    obtain ⟨r1', r3', -⟩ := dinv_spec hπ' hl hm hne13' hne24' h13' h24' hnd' huv' h15' h17' h26' h48' h56' h78'
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨hπeq, hz⟩ := h
    have hz' := hι hz
    simp only [Prod.mk.injEq] at hz'
    obtain ⟨e1, e3, -, -⟩ := hz'
    rw [hπeq, e1] at r1
    rw [hπeq, e3] at r3
    exact Prod.ext e1 (Prod.ext e3 (Prod.ext (r1.symm.trans r1') (r3.symm.trans r3')))

end BadD

variable (D) in
/-- **Lemma FB-B** (III.1): `b̲_D(j′)` is a lower bound on the number of d-switchings landing on a pairing with
`j′` doubles. -/
theorem fb_blo : ∀ x' ∈ D.fbSystem.states, D.fbSystem.stratum x' ∈ D.fbSystem.strata →
    ∀ t ∈ D.fbSystem.strata, D.fbSystem.final t = false →
      D.fbSystem.blo t (D.fbSystem.stratum x') ≤ D.fbSystem.bcount t x' := by
  classical
  intro π' hπ' hin t ht _
  change π' ∈ D.pairings at hπ'
  have hst : D.loops π' = 0 ∧ ∀ u w, D.mult π' u w ≤ 2 := by
    by_contra hc
    simp [fbSystem, hc] at hin
  have hsπ : D.fbSystem.stratum π' = some (D.doubles π') := by simp [fbSystem, hst]
  rw [hsπ]
  obtain ⟨j, -, rfl⟩ : ∃ j, j ≤ D.capJ ∧ t = some j := by
    simp only [fbSystem, Finset.mem_image, Finset.mem_range] at ht
    obtain ⟨j, hj, rfl⟩ := ht
    exact ⟨j, by omega, rfl⟩
  show (if D.doubles π' + 1 = j then D.bloD (D.doubles π') else 0) ≤ _
  split_ifs with hj
  · subst hj
    refine (bloD_le_card_dgood hπ' hst.1 hst.2).trans ?_
    refine card_dgood_le hπ' hst.1 hst.2 id Function.injective_id _ fun π z hπ hl0 hm hdd hz hmv => ?_
    simp only [Finset.mem_filter, Finset.mem_sigma, id]
    refine ⟨⟨hπ, hz⟩, ?_, hmv⟩
    simp [fbSystem, hl0, hm, hdd]
  · exact Nat.zero_le _

set_option linter.unusedSimpArgs false in
/-- **The inverse l-switching** (III.1, FB-L): a good inverse tuple `(p₁, p₂, p₄)` at `π′` (two points at a loop-free
vertex `v`, an oriented pair `(p₄, p₆)`, five distinct vertices, `vw₃, vw₅, w₄w₆` single, `w₃w₄, w₅w₆` absent) gives a
pairing `π` with one more loop and a valid l-slot of `π` whose switching lands on `π′`. -/
theorem linv_spec {π' : D.Pairing} (hπ' : π' ∈ D.pairings) (hdiag : ∀ u, D.mult π' u u ≤ 2)
    (hoff : ∀ u w, u ≠ w → D.mult π' u w ≤ 2) {p1 p2 p4 : Fin D.M} (h12 : p1 ≠ p2)
    (hv2 : D.owner p1 = D.owner p2)
    (hnd : [D.owner p1, D.owner (π' p1), D.owner p4, D.owner (π' p2), D.owner (π' p4)].Nodup)
    (hvv : D.mult π' (D.owner p1) (D.owner p1) = 0)
    (h13 : D.mult π' (D.owner p1) (D.owner (π' p1)) = 1) (h15 : D.mult π' (D.owner p1) (D.owner (π' p2)) = 1)
    (h46 : D.mult π' (D.owner p4) (D.owner (π' p4)) = 1)
    (h34 : D.mult π' (D.owner (π' p1)) (D.owner p4) = 0) (h56 : D.mult π' (D.owner (π' p2)) (D.owner (π' p4)) = 0) :
    let π := D.repair π' [(p1, p2), (π' p1, p4), (π' p2, π' p4)]
    π p1 = p2 ∧ π (π' p1) = p4 ∧ π ∈ D.pairings ∧ (∀ u, D.mult π u u ≤ 2) ∧ (∀ u w, u ≠ w → D.mult π u w ≤ 2) ∧
      D.loops π = D.loops π' + 1 ∧ D.doubles π = D.doubles π' ∧
      (p1, π' p1, π' p2) ∈ D.lslots π ∧ D.lmove π (p1, π' p1, π' p2) = some π' := by
  classical
  dsimp only
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hinv := fun p => (mem_pairings.1 hπ' p).1
  have i1 := hinv p1
  have i2 := hinv p2
  have i4 := hinv p4
  set l : List (Fin D.M × Fin D.M) := [(p1, p2), (π' p1, p4), (π' p2, π' p4)] with hl_def
  have hpts : pairPoints l = [p1, p2, π' p1, p4, π' p2, π' p4] := by
    simp [l, pairPoints]
  have hnodup : (pairPoints l).Nodup := by
    rw [hpts]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    grind
  have hcl : ∀ p ∈ pairPoints l, π' p ∈ pairPoints l := by
    rw [hpts]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [i1, i2, i4]
  have hπ : D.repair π' l ∈ D.pairings := repair_mem_pairings hπ' l hnodup hcl
  have r1 := repair_pair π' l hnodup (p1, p2) (by simp [l])
  have r3 := repair_pair π' l hnodup (π' p1, p4) (by simp [l])
  have r5 := repair_pair π' l hnodup (π' p2, π' p4) (by simp [l])
  simp only at r1 r3 r5
  refine ⟨r1.1, r3.1, hπ, ?_⟩
  have hback : D.repair (D.repair π' l) [(p1, π' p1), (D.repair π' l p1, π' p2),
      (D.repair π' l (π' p1), D.repair π' l (π' p2))] = π' := by
    rw [r1.1, r3.1, r5.1]
    refine repair_eq_of hπ' _ ?_ ?_ ?_
    · have : pairPoints [(p1, π' p1), (p2, π' p2), (p4, π' p4)] = [p1, π' p1, p2, π' p2, p4, π' p4] := by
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
      exact repair_other π' l p fun ab hab =>
        ⟨fun h => hp' (mem_pairPoints.2 ⟨ab, hab, Or.inl h⟩), fun h => hp' (mem_pairPoints.2 ⟨ab, hab, Or.inr h⟩)⟩
  have key := fun a b => mult_repair (σ := π') l hnodup a b
  rw [hpts] at key
  simp only [l, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.append_nil, i1, i2, i4, ← hv2] at key
  have hsym := mult_symm hπ'
  have h31 : D.mult π' (D.owner (π' p1)) (D.owner p1) = 1 := by rw [hsym]; exact h13
  have h51 : D.mult π' (D.owner (π' p2)) (D.owner p1) = 1 := by rw [hsym]; exact h15
  have h64 : D.mult π' (D.owner (π' p4)) (D.owner p4) = 1 := by rw [hsym]; exact h46
  have h43 : D.mult π' (D.owner p4) (D.owner (π' p1)) = 0 := by rw [hsym]; exact h34
  have h65 : D.mult π' (D.owner (π' p4)) (D.owner (π' p2)) = 0 := by rw [hsym]; exact h56
  have hslot : (p1, π' p1, π' p2) ∈ D.lslots (D.repair π' l) := by
    simp only [lslots, Finset.mem_filter, Finset.mem_univ, true_and, r1.1]
    exact hv2
  have hvalid : D.lvalid (D.repair π' l) (p1, π' p1, π' p2) ↔
      D.mult (D.repair π' l) (D.owner (π' p1)) (D.owner p4) = 1 ∧
      D.mult (D.repair π' l) (D.owner (π' p2)) (D.owner (π' p4)) = 1 ∧
      D.mult (D.repair π' l) (D.owner p1) (D.owner (π' p1)) = 0 ∧
      D.mult (D.repair π' l) (D.owner p1) (D.owner (π' p2)) = 0 ∧
      D.mult (D.repair π' l) (D.owner p4) (D.owner (π' p4)) = 0 := by
    simp only [lvalid, r3.1, r5.1]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h
      refine ⟨?_, h⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact hnd
  have hmv : D.lmove (D.repair π' l) (p1, π' p1, π' p2) = some π' ↔ D.lvalid (D.repair π' l) (p1, π' p1, π' p2) := by
    unfold lmove
    constructor
    · intro h; split_ifs at h with hv; exact hv
    · intro hv; rw [if_pos hv]; exact congrArg some hback
  rw [hmv, hvalid]
  clear hvalid hmv hback r1 r3 r5
  generalize D.repair π' l = π at *
  generalize D.owner p1 = v at *
  generalize D.owner (π' p1) = w3 at *
  generalize D.owner p4 = w4 at *
  generalize D.owner (π' p2) = w5 at *
  generalize D.owner (π' p4) = w6 at *
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2⟩, d1, -⟩ := hnd
  have hcase : ∀ a b, (a = v ∧ b = v ∧ D.mult π a b = 2) ∨ (D.mult π a b = 1 ∧ D.mult π' a b = 0 ∧ a ≠ b) ∨
      (D.mult π a b = 0 ∧ D.mult π' a b = 1 ∧ a ≠ b) ∨
      (D.mult π a b = D.mult π' a b ∧ ¬(a = v ∧ b = v)) := by
    intro a b
    have k := key a b
    by_cases hA : a = v ∧ b = v
    · left
      obtain ⟨rfl, rfl⟩ := hA
      refine ⟨rfl, rfl, ?_⟩
      simp [List.count_cons, a1, a2, a3, a4, b1, b2, b3, c1, c2, d1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm c1, Ne.symm c2, Ne.symm d1] at k
      omega
    by_cases hB : (a = w3 ∧ b = w4) ∨ (a = w4 ∧ b = w3) ∨ (a = w5 ∧ b = w6) ∨ (a = w6 ∧ b = w5)
    · right; left
      rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [List.count_cons, a1, a2, a3, a4, b1, b2, b3, c1, c2, d1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm c1, Ne.symm c2, Ne.symm d1] at k <;> exact ⟨by omega, by omega, by simp [a1, a2, a3, a4, b1, b2, b3, c1, c2, d1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm c1, Ne.symm c2, Ne.symm d1]⟩
    by_cases hC : (a = v ∧ b = w3) ∨ (a = w3 ∧ b = v) ∨ (a = v ∧ b = w5) ∨ (a = w5 ∧ b = v) ∨
        (a = w4 ∧ b = w6) ∨ (a = w6 ∧ b = w4)
    · right; right; left
      rcases hC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [List.count_cons, a1, a2, a3, a4, b1, b2, b3, c1, c2, d1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm c1, Ne.symm c2, Ne.symm d1] at k <;> exact ⟨by omega, by omega, by simp [a1, a2, a3, a4, b1, b2, b3, c1, c2, d1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm c1, Ne.symm c2, Ne.symm d1]⟩
    right; right; right
    refine ⟨?_, hA⟩
    have ho : List.count (a, b) [(v, w3), (v, w5), (w3, v), (w4, w6), (w5, v), (w6, w4)] = 0 := by
      refine List.count_eq_zero.2 ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        apply hC <;> simp
    have hn : List.count (a, b) [(v, v), (v, v), (w3, w4), (w4, w3), (w5, w6), (w6, w5)] = 0 := by
      refine List.count_eq_zero.2 ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        first | exact hA ⟨rfl, rfl⟩ | (apply hB; simp; done)
    rw [ho, hn] at k
    omega
  have hdg : ∀ u, u ≠ v → D.mult π u u = D.mult π' u u := fun u hu => by
    rcases hcase u u with ⟨h, -, -⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨h, -⟩
    · exact absurd h hu
    · exact absurd rfl h
    · exact absurd rfl h
    · exact h
  have hvv' : D.mult π v v = 2 := by
    rcases hcase v v with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
    · exact h
    · exact absurd rfl h
    · exact absurd rfl h
    · exact absurd ⟨rfl, rfl⟩ h
  have f1 : D.mult π w3 w4 = 1 := by have k := key w3 w4; simp [List.count_cons, a1, a2, a3, a4, b1, b2, b3, c1, c2, d1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm c1, Ne.symm c2, Ne.symm d1] at k; omega
  have f2 : D.mult π w5 w6 = 1 := by have k := key w5 w6; simp [List.count_cons, a1, a2, a3, a4, b1, b2, b3, c1, c2, d1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm c1, Ne.symm c2, Ne.symm d1] at k; omega
  have f3 : D.mult π v w3 = 0 := by have k := key v w3; simp [List.count_cons, a1, a2, a3, a4, b1, b2, b3, c1, c2, d1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm c1, Ne.symm c2, Ne.symm d1] at k; omega
  have f4 : D.mult π v w5 = 0 := by have k := key v w5; simp [List.count_cons, a1, a2, a3, a4, b1, b2, b3, c1, c2, d1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm c1, Ne.symm c2, Ne.symm d1] at k; omega
  have f5 : D.mult π w4 w6 = 0 := by have k := key w4 w6; simp [List.count_cons, a1, a2, a3, a4, b1, b2, b3, c1, c2, d1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm c1, Ne.symm c2, Ne.symm d1] at k; omega
  refine ⟨fun u => ?_, fun u w huw => ?_, ?_, ?_, hslot, f1, f2, f3, f4, f5⟩
  · by_cases hu : u = v
    · rw [hu, hvv']
    · rw [hdg u hu]; exact hdiag u
  · rcases hcase u w with ⟨rfl, rfl, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -⟩
    · exact absurd rfl huw
    · omega
    · omega
    · rw [h]; exact hoff u w huw
  · unfold loops
    rw [card_loopPoints, card_loopPoints,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      ← Finset.add_sum_erase _ (fun u => D.mult π' u u) (Finset.mem_univ v),
      Finset.sum_congr rfl fun u hu => hdg u (Finset.ne_of_mem_erase hu), hvv', hvv]
    omega
  · unfold doubles
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
    intro hab
    rcases hcase a b with ⟨rfl, rfl, -⟩ | ⟨h1, h0, -⟩ | ⟨h0, h1, -⟩ | ⟨h, -⟩
    · exact absurd hab (lt_irrefl _)
    · rw [h1, h0]; simp
    · rw [h1, h0]; simp
    · rw [h]

/-! ### Counting inverse l-tuples (Lemma FB-L) -/

open Classical in
variable (D) in
/-- Inverse l-tuples `(p₁, p₂, p₄)`: distinct points `p₁, p₂` at a common vertex `v`, and any point `p₄`. -/
noncomputable def ltuples : Finset D.LSlot :=
  Finset.univ.filter fun t => D.owner t.1 = D.owner t.2.1 ∧ t.1 ≠ t.2.1

theorem mem_ltuples {t : D.LSlot} : t ∈ D.ltuples ↔ D.owner t.1 = D.owner t.2.1 ∧ t.1 ≠ t.2.1 := by
  classical
  simp [ltuples]

theorem card_ltuples : (D.ltuples).card = D.M2 * D.M := by
  classical
  have : D.ltuples = (D.ptPairs ×ˢ (Finset.univ : Finset (Fin D.M))).map (Equiv.prodAssoc _ _ _).toEmbedding := by
    ext ⟨a, b, c⟩
    simp [ltuples, ptPairs]
  rw [this, Finset.card_map, Finset.card_product, card_ptPairs, Finset.card_univ, Fintype.card_fin]

open Classical in
variable (D) in
/-- Loop points. -/
noncomputable def loopPts (π : D.Pairing) : Finset (Fin D.M) := Finset.univ.filter fun p => D.owner p = D.owner (π p)

theorem card_loopPts {π : D.Pairing} (hπ : π ∈ D.pairings) : (D.loopPts π).card = 2 * D.loops π := by
  classical
  have he := even_loopPoints hπ
  unfold loops loopPts
  obtain ⟨k, hk⟩ := he
  convert (show (Finset.univ.filter fun p => D.owner p = D.owner (π p)).card = 2 * (k + k) / 2 by omega) using 1
  · rw [hk]; omega

open Classical in
/-- At most `ℓ` vertices carry a loop. -/
theorem card_loopVerts_le {π : D.Pairing} (hπ : π ∈ D.pairings) :
    (Finset.univ.filter fun v : Fin n => D.mult π v v ≠ 0).card ≤ D.loops π := by
  classical
  have hsum : ∑ v, D.mult π v v = 2 * D.loops π := by
    rw [← card_loopPoints]
    have := card_loopPts hπ
    unfold loopPts at this
    convert this using 2
  have h2 : ∀ v ∈ Finset.univ.filter (fun v : Fin n => D.mult π v v ≠ 0), 2 ≤ D.mult π v v := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hv)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hinv := (mem_pairings.1 hπ p).1
    have := two_le_mult π (mem_pairings.1 hπ p).2.symm (hp.1.trans hp.2.symm) (by rw [hinv]; exact hp.2.trans hp.1.symm)
    rw [hp.1, hp.2] at this
    exact this
  have := Finset.card_nsmul_le_sum _ _ 2 h2
  have h3 : ∑ v ∈ Finset.univ.filter (fun v : Fin n => D.mult π v v ≠ 0), D.mult π v v ≤ ∑ v, D.mult π v v :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [smul_eq_mul] at this
  omega

section BadL

variable {π' : D.Pairing}

variable (D) in
/-- The good inverse l-tuples `(p₁, p₂, p₄)` at `π′`: the hypotheses of `linv_spec`. -/
def LGood (π' : D.Pairing) (t : D.LSlot) : Prop :=
  [D.owner t.1, D.owner (π' t.1), D.owner t.2.2, D.owner (π' t.2.1), D.owner (π' t.2.2)].Nodup ∧
    D.mult π' (D.owner t.1) (D.owner t.1) = 0 ∧
    D.mult π' (D.owner t.1) (D.owner (π' t.1)) = 1 ∧ D.mult π' (D.owner t.1) (D.owner (π' t.2.1)) = 1 ∧
    D.mult π' (D.owner t.2.2) (D.owner (π' t.2.2)) = 1 ∧
    D.mult π' (D.owner (π' t.1)) (D.owner t.2.2) = 0 ∧ D.mult π' (D.owner (π' t.2.1)) (D.owner (π' t.2.2)) = 0

/-- A tuple avoiding the thirteen bad events is good. -/
theorem lgood_of (hoff : ∀ u w, u ≠ w → D.mult π' u w ≤ 2)
    {t : D.LSlot} (ht : t ∈ D.ltuples)
    (n1 : D.mult π' (D.owner t.1) (D.owner t.1) = 0)
    (n2 : ¬(D.owner t.1 ≠ D.owner (π' t.1) ∧ D.mult π' (D.owner t.1) (D.owner (π' t.1)) = 2))
    (n3 : ¬(D.owner t.2.1 ≠ D.owner (π' t.2.1) ∧ D.mult π' (D.owner t.2.1) (D.owner (π' t.2.1)) = 2))
    (n4 : D.owner t.2.2 ≠ D.owner t.1) (n5 : D.owner t.2.2 ≠ D.owner (π' t.1))
    (n6 : D.owner t.2.2 ≠ D.owner (π' t.2.1)) (n7 : D.owner (π' t.2.2) ≠ D.owner t.1)
    (n8 : D.owner (π' t.2.2) ≠ D.owner (π' t.1)) (n9 : D.owner (π' t.2.2) ≠ D.owner (π' t.2.1))
    (n10 : D.owner t.2.2 ≠ D.owner (π' t.2.2))
    (n11 : ¬(D.owner t.2.2 ≠ D.owner (π' t.2.2) ∧ D.mult π' (D.owner t.2.2) (D.owner (π' t.2.2)) = 2))
    (n12 : D.mult π' (D.owner (π' t.1)) (D.owner t.2.2) = 0)
    (n13 : D.mult π' (D.owner (π' t.2.1)) (D.owner (π' t.2.2)) = 0) : D.LGood π' t := by
  obtain ⟨p1, p2, p4⟩ := t
  rw [mem_ltuples] at ht
  obtain ⟨h12, hne12⟩ := ht
  simp only at n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 h12 hne12
  dsimp only [LGood]
  have hz : ∀ p, D.mult π' (D.owner p) (D.owner (π' p)) ≠ 0 := fun p => (mult_pos_self π' p).ne'
  have v3 : D.owner p1 ≠ D.owner (π' p1) := fun h => hz p1 (by rw [← h]; exact n1)
  have v5 : D.owner p1 ≠ D.owner (π' p2) := fun h => hz p2 (by rw [← h, ← h12]; exact n1)
  have m1 := mult_pos_self π' p1
  have m2 := mult_pos_self π' p2
  have m4 := mult_pos_self π' p4
  have k1 := hoff _ _ v3
  have k2 := hoff _ _ (h12 ▸ v5 : D.owner p2 ≠ D.owner (π' p2))
  have k4 := hoff _ _ n10
  have e1 : D.mult π' (D.owner p1) (D.owner (π' p1)) ≠ 2 := fun h => n2 ⟨v3, h⟩
  have e2 : D.mult π' (D.owner p2) (D.owner (π' p2)) ≠ 2 := fun h => n3 ⟨h12 ▸ v5, h⟩
  have e4 : D.mult π' (D.owner p4) (D.owner (π' p4)) ≠ 2 := fun h => n11 ⟨n10, h⟩
  refine ⟨?_, n1, by omega, by rw [h12]; omega, by omega, n12, n13⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true]
  refine ⟨⟨v3, fun h => n4 h.symm, v5, fun h => n7 h.symm⟩, ⟨fun h => n5 h.symm, fun h => ?_, fun h => n8 h.symm⟩,
    ⟨n6, n10⟩, fun h => n9 h.symm⟩
  have := two_le_mult π' hne12 h12 h
  omega

/-- `p₁` (or `p₂`) at a vertex in a bad class `A₀`-coded way: `|A₀| · Δ · M`. -/
theorem card_badL_first (A0 : Finset (Fin D.M)) (g : D.LSlot → Fin D.M × Fin D.M)
    (hg : ∀ t ∈ D.ltuples, ∀ s ∈ D.ltuples, g t = g s → t.2.2 = s.2.2 → t = s)
    (P : D.LSlot → Prop) [DecidablePred P]
    (hS : ∀ t ∈ D.ltuples, P t → (g t).1 ∈ A0 ∧ D.owner (g t).2 = D.owner (g t).1) :
    ((D.ltuples).filter P).card ≤ A0.card * D.maxDeg * D.M := by
  classical
  have := card_le_chain ((D.ltuples).filter P) (fun t => ((g t).1, (g t).2, t.2.2, ()))
    (fun t ht s hs h => by
      simp only [Prod.mk.injEq] at h
      exact hg t (Finset.mem_filter.1 ht).1 s (Finset.mem_filter.1 hs).1 (Prod.ext h.1 h.2.1) h.2.2.1)
    A0 (fun a => D.pointsAt (D.owner a)) (fun _ _ => Finset.univ) (fun _ _ _ => Finset.univ) (kC := D.M) (kE := 1)
    (fun _ => D.card_pointsAt_le _) (fun _ _ => by simp) (fun _ _ _ => by simp)
    (fun t ht => by
      rw [Finset.mem_filter] at ht
      obtain ⟨h1, h2⟩ := hS t ht.1 ht.2
      simp only [mem_pointsAt, Finset.mem_univ, and_true]
      exact ⟨h1, h2⟩)
  simpa using this

/-- `p₄` in a set of size `≤ k` determined by `(p₁, p₂)`: `M₂ · k`. -/
theorem card_badL_pair (X : Fin D.M × Fin D.M → Finset (Fin D.M)) {k : ℕ} (hX : ∀ ab, (X ab).card ≤ k)
    (P : D.LSlot → Prop) [DecidablePred P] (hS : ∀ t ∈ D.ltuples, P t → t.2.2 ∈ X (t.1, t.2.1)) :
    ((D.ltuples).filter P).card ≤ D.M2 * k := by
  classical
  have := card_le_chain ((D.ltuples).filter P) (fun t => ((t.1, t.2.1), t.2.2, (), ()))
    (fun t _ s _ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2.1))
    D.ptPairs X (fun _ _ => Finset.univ) (fun _ _ _ => Finset.univ) (kC := 1) (kE := 1)
    hX (fun _ _ => by simp) (fun _ _ _ => by simp)
    (fun t ht => by
      rw [Finset.mem_filter] at ht
      have h1 := hS t ht.1 ht.2
      have h2 := mem_ltuples.1 ht.1
      simp only [ptPairs, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact ⟨h2, h1⟩)
  rw [card_ptPairs] at this
  simpa using this

open Classical in
/-- **Lemma FB-L** (counting, III.1): at a pairing `π′` of FB′'s state space with `ℓ′` loops and `j` doubles, at least
`b̲_L(ℓ′, j)` inverse l-tuples are good. -/
theorem bloL_le_card_lgood (hπ' : π' ∈ D.pairings) (hoff : ∀ u w, u ≠ w → D.mult π' u w ≤ 2) :
    D.bloL (D.loops π') (D.doubles π') ≤ ((D.ltuples).filter (D.LGood π')).card := by
  classical
  obtain ⟨B1, hB1⟩ : ∃ B, B = (D.ltuples).filter fun t => D.mult π' (D.owner t.1) (D.owner t.1) ≠ 0 := ⟨_, rfl⟩
  obtain ⟨B2, hB2⟩ : ∃ B, B = (D.ltuples).filter fun t => D.owner t.1 ≠ D.owner (π' t.1) ∧ D.mult π' (D.owner t.1) (D.owner (π' t.1)) = 2 := ⟨_, rfl⟩
  obtain ⟨B3, hB3⟩ : ∃ B, B = (D.ltuples).filter fun t => D.owner t.2.1 ≠ D.owner (π' t.2.1) ∧ D.mult π' (D.owner t.2.1) (D.owner (π' t.2.1)) = 2 := ⟨_, rfl⟩
  obtain ⟨B4, hB4⟩ : ∃ B, B = (D.ltuples).filter fun t => D.owner t.2.2 = D.owner t.1 := ⟨_, rfl⟩
  obtain ⟨B5, hB5⟩ : ∃ B, B = (D.ltuples).filter fun t => D.owner t.2.2 = D.owner (π' t.1) := ⟨_, rfl⟩
  obtain ⟨B6, hB6⟩ : ∃ B, B = (D.ltuples).filter fun t => D.owner t.2.2 = D.owner (π' t.2.1) := ⟨_, rfl⟩
  obtain ⟨B7, hB7⟩ : ∃ B, B = (D.ltuples).filter fun t => D.owner (π' t.2.2) = D.owner t.1 := ⟨_, rfl⟩
  obtain ⟨B8, hB8⟩ : ∃ B, B = (D.ltuples).filter fun t => D.owner (π' t.2.2) = D.owner (π' t.1) := ⟨_, rfl⟩
  obtain ⟨B9, hB9⟩ : ∃ B, B = (D.ltuples).filter fun t => D.owner (π' t.2.2) = D.owner (π' t.2.1) := ⟨_, rfl⟩
  obtain ⟨B10, hB10⟩ : ∃ B, B = (D.ltuples).filter fun t => D.owner t.2.2 = D.owner (π' t.2.2) := ⟨_, rfl⟩
  obtain ⟨B11, hB11⟩ : ∃ B, B = (D.ltuples).filter fun t => D.owner t.2.2 ≠ D.owner (π' t.2.2) ∧ D.mult π' (D.owner t.2.2) (D.owner (π' t.2.2)) = 2 := ⟨_, rfl⟩
  obtain ⟨B12, hB12⟩ : ∃ B, B = (D.ltuples).filter fun t => D.mult π' (D.owner (π' t.1)) (D.owner t.2.2) ≠ 0 := ⟨_, rfl⟩
  obtain ⟨B13, hB13⟩ : ∃ B, B = (D.ltuples).filter fun t => D.mult π' (D.owner (π' t.2.1)) (D.owner (π' t.2.2)) ≠ 0 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (D.ltuples).filter (D.LGood π') := ⟨_, rfl⟩
  rw [← hG]
  have hcov : D.ltuples ⊆ (((((((((((((G ∪ B1) ∪ B2) ∪ B3) ∪ B4) ∪ B5) ∪ B6) ∪ B7) ∪ B8) ∪ B9) ∪ B10) ∪ B11) ∪ B12) ∪ B13) := by
    intro t ht
    subst hG hB1 hB2 hB3 hB4 hB5 hB6 hB7 hB8 hB9 hB10 hB11 hB12 hB13
    simp only [Finset.mem_union, Finset.mem_filter, ht, true_and]
    by_contra hc
    simp only [not_or, ne_eq, not_not] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩, n9⟩, n10⟩, n11⟩, n12⟩, n13⟩ := hc
    exact hg (lgood_of hoff ht n1 (by simpa using n2) (by simpa using n3) n4 n5 n6 n7 n8 n9 n10
      (by simpa using n11) n12 n13)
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
  have u12 := Finset.card_union_le (((((((((((G ∪ B1) ∪ B2) ∪ B3) ∪ B4) ∪ B5) ∪ B6) ∪ B7) ∪ B8) ∪ B9) ∪ B10) ∪ B11) B12
  have u13 := Finset.card_union_le ((((((((((((G ∪ B1) ∪ B2) ∪ B3) ∪ B4) ∪ B5) ∪ B6) ∪ B7) ∪ B8) ∪ B9) ∪ B10) ∪ B11) ∪ B12) B13
  have hinv := fun p => (mem_pairings.1 hπ' p).1
  have b1 : B1.card ≤ D.loops π' * D.maxDeg * D.maxDeg * D.M := by
    rw [hB1]
    have := card_le_chain ((D.ltuples).filter fun t => D.mult π' (D.owner t.1) (D.owner t.1) ≠ 0)
      (fun t => (D.owner t.1, t.1, t.2.1, t.2.2)) (fun t _ s _ h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))
      (Finset.univ.filter fun v : Fin n => D.mult π' v v ≠ 0) (fun v => D.pointsAt v) (fun v _ => D.pointsAt v)
      (fun _ _ _ => Finset.univ) (kE := D.M) (fun _ => D.card_pointsAt_le _) (fun _ _ => D.card_pointsAt_le _)
      (fun _ _ _ => by simp)
      (fun t ht => by
        rw [Finset.mem_filter, mem_ltuples] at ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_pointsAt, and_true]
        exact ⟨ht.2, ht.1.1.symm⟩)
    calc _ ≤ _ := this
      _ ≤ D.loops π' * D.maxDeg * D.maxDeg * D.M := by gcongr; exact card_loopVerts_le hπ'
  have b2 : B2.card ≤ 4 * D.doubles π' * D.maxDeg * D.M := by
    rw [hB2, ← card_dblPoints hπ']
    refine card_badL_first _ (fun t => (t.1, t.2.1)) (fun t _ s _ h h' => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2 h')) _ fun t ht hP => ?_
    rw [mem_ltuples] at ht
    simp only [dblPoints, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hP, ht.1.symm⟩
  have b3 : B3.card ≤ 4 * D.doubles π' * D.maxDeg * D.M := by
    rw [hB3, ← card_dblPoints hπ']
    refine card_badL_first _ (fun t => (t.2.1, t.1)) (fun t _ s _ h h' => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 (Prod.ext h.1 h')) _ fun t ht hP => ?_
    rw [mem_ltuples] at ht
    simp only [dblPoints, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hP, ht.1⟩
  have b4 : B4.card ≤ D.M2 * D.maxDeg := by
    rw [hB4]
    exact card_badL_pair (fun ab => D.pointsAt (D.owner ab.1)) (fun _ => D.card_pointsAt_le _) _
      fun t _ hP => (D.mem_pointsAt).2 hP
  have b5 : B5.card ≤ D.M2 * D.maxDeg := by
    rw [hB5]
    exact card_badL_pair (fun ab => D.pointsAt (D.owner (π' ab.1))) (fun _ => D.card_pointsAt_le _) _
      fun t _ hP => (D.mem_pointsAt).2 hP
  have b6 : B6.card ≤ D.M2 * D.maxDeg := by
    rw [hB6]
    exact card_badL_pair (fun ab => D.pointsAt (D.owner (π' ab.2))) (fun _ => D.card_pointsAt_le _) _
      fun t _ hP => (D.mem_pointsAt).2 hP
  have b7 : B7.card ≤ D.M2 * D.maxDeg := by
    rw [hB7]
    exact card_badL_pair (fun ab => Finset.univ.filter fun x => D.owner (π' x) = D.owner ab.1)
      (fun _ => card_partners_le hπ' _) _ fun t _ hP => by simpa using hP
  have b8 : B8.card ≤ D.M2 * D.maxDeg := by
    rw [hB8]
    exact card_badL_pair (fun ab => Finset.univ.filter fun x => D.owner (π' x) = D.owner (π' ab.1))
      (fun _ => card_partners_le hπ' _) _ fun t _ hP => by simpa using hP
  have b9 : B9.card ≤ D.M2 * D.maxDeg := by
    rw [hB9]
    exact card_badL_pair (fun ab => Finset.univ.filter fun x => D.owner (π' x) = D.owner (π' ab.2))
      (fun _ => card_partners_le hπ' _) _ fun t _ hP => by simpa using hP
  have b10 : B10.card ≤ D.M2 * (2 * D.loops π') := by
    rw [hB10, ← card_loopPts hπ']
    exact card_badL_pair (fun _ => D.loopPts π') (fun _ => le_rfl) _ fun t _ hP => by simpa [loopPts] using hP
  have b11 : B11.card ≤ D.M2 * (4 * D.doubles π') := by
    rw [hB11, ← card_dblPoints hπ']
    exact card_badL_pair (fun _ => D.dblPoints π') (fun _ => le_rfl) _ fun t _ hP => by simpa [dblPoints] using hP
  have b12 : B12.card ≤ D.M2 * (D.maxDeg * D.maxDeg) := by
    rw [hB12]
    refine card_badL_pair (fun ab => (D.pointsAt (D.owner (π' ab.1))).biUnion fun q => D.pointsAt (D.owner (π' q)))
      (fun _ => (card_pointsAt_biUnion_le _ _).trans (Nat.mul_le_mul_right _ (D.card_pointsAt_le _))) _
      fun t _ hP => ?_
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hP)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Finset.mem_biUnion, mem_pointsAt]
    exact ⟨q, hq.1, hq.2.symm⟩
  have b13 : B13.card ≤ D.M2 * (D.maxDeg * D.maxDeg) := by
    rw [hB13]
    refine card_badL_pair (fun ab => (D.pointsAt (D.owner (π' ab.2))).biUnion fun q =>
        Finset.univ.filter fun x => D.owner (π' x) = D.owner (π' q))
      (fun ab => Finset.card_biUnion_le.trans ?_) _ fun t _ hP => ?_
    · calc ∑ q ∈ D.pointsAt (D.owner (π' ab.2)), (Finset.univ.filter fun x => D.owner (π' x) = D.owner (π' q)).card
          ≤ ∑ _q ∈ D.pointsAt (D.owner (π' ab.2)), D.maxDeg := Finset.sum_le_sum fun q _ => card_partners_le hπ' _
        _ ≤ D.maxDeg * D.maxDeg := by
          rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (D.card_pointsAt_le _)
    · obtain ⟨q, hq⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hP)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [Finset.mem_biUnion, mem_pointsAt, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨q, hq.1, hq.2.symm⟩
  have hlt := card_ltuples (D := D)
  have hsum : D.M2 * D.M ≤ G.card + D.loops π' * D.maxDeg * D.maxDeg * D.M +
      2 * (4 * D.doubles π' * D.maxDeg * D.M) + 6 * (D.M2 * D.maxDeg) + D.M2 * (2 * D.loops π') +
      D.M2 * (4 * D.doubles π') + 2 * (D.M2 * (D.maxDeg * D.maxDeg)) := by omega
  unfold bloL
  rw [Int.toNat_le]
  have e1 : ((D.M2 * D.M : ℕ) : ℤ) ≤ ((G.card + D.loops π' * D.maxDeg * D.maxDeg * D.M +
      2 * (4 * D.doubles π' * D.maxDeg * D.M) + 6 * (D.M2 * D.maxDeg) + D.M2 * (2 * D.loops π') +
      D.M2 * (4 * D.doubles π') + 2 * (D.M2 * (D.maxDeg * D.maxDeg)) : ℕ) : ℤ) := by exact_mod_cast hsum
  push_cast at e1
  have hpos : (0 : ℤ) ≤ D.doubles π' * D.M := by positivity
  nlinarith

open Classical in
/-- **Good inverse l-tuples inject into the forward l-switchings landing on `π′`.** -/
theorem card_lgood_le (hπ' : π' ∈ D.pairings) (hdiag : ∀ u, D.mult π' u u ≤ 2)
    (hoff : ∀ u w, u ≠ w → D.mult π' u w ≤ 2) (T : Finset (Σ _ : D.Pairing, D.PSlot))
    (hT : ∀ π z, π ∈ D.pairings → (∀ u, D.mult π u u ≤ 2) → (∀ u w, u ≠ w → D.mult π u w ≤ 2) →
      D.loops π = D.loops π' + 1 → D.doubles π = D.doubles π' → z ∈ D.lslots π → D.lmove π z = some π' →
      (⟨π, Sum.inl z⟩ : Σ _ : D.Pairing, D.PSlot) ∈ T) :
    ((D.ltuples).filter (D.LGood π')).card ≤ T.card := by
  classical
  refine Finset.card_le_card_of_injOn (fun t => ⟨D.repair π' [(t.1, t.2.1), (π' t.1, t.2.2), (π' t.2.1, π' t.2.2)],
    Sum.inl (t.1, π' t.1, π' t.2.1)⟩) ?_ ?_
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter, mem_ltuples] at ht
    obtain ⟨⟨h12, hne12⟩, hnd, hvv, h13, h15, h46, h34, h56⟩ := ht
    obtain ⟨-, -, hπ, hd, ho, hl, hdd, hz, hmv⟩ :=
      linv_spec hπ' hdiag hoff hne12 h12 hnd hvv h13 h15 h46 h34 h56
    exact hT _ _ hπ hd ho hl hdd hz hmv
  · intro t ht s hs h
    rw [Finset.mem_coe, Finset.mem_filter, mem_ltuples] at ht hs
    obtain ⟨⟨h12, hne12⟩, hnd, hvv, h13, h15, h46, h34, h56⟩ := ht
    obtain ⟨⟨h12', hne12'⟩, hnd', hvv', h13', h15', h46', h34', h56'⟩ := hs
    obtain ⟨r1, r3, -⟩ := linv_spec hπ' hdiag hoff hne12 h12 hnd hvv h13 h15 h46 h34 h56
    obtain ⟨r1', r3', -⟩ := linv_spec hπ' hdiag hoff hne12' h12' hnd' hvv' h13' h15' h46' h34' h56'
    simp only [Sigma.mk.injEq, heq_eq_eq, Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨hπeq, e1, e3, -⟩ := h
    rw [hπeq, e1] at r1
    rw [hπeq, e3] at r3
    exact Prod.ext e1 (Prod.ext (r1.symm.trans r1') (r3.symm.trans r3'))

end BadL

variable (D) in
/-- **Lemmas FB-L and FB-B** (III.1) for FB′'s inverse counts. -/
theorem fbp_blo : ∀ x' ∈ D.fbpSystem.states, D.fbpSystem.stratum x' ∈ D.fbpSystem.strata →
    ∀ t ∈ D.fbpSystem.strata, D.fbpSystem.final t = false →
      D.fbpSystem.blo t (D.fbpSystem.stratum x') ≤ D.fbpSystem.bcount t x' := by
  classical
  intro π' hπ' hin t ht _
  change π' ∈ D.pairings at hπ'
  have hst : (∀ u, D.mult π' u u ≤ 2) ∧ (∀ u w, u ≠ w → D.mult π' u w ≤ 2) := by
    by_contra hc
    simp [fbpSystem, hc] at hin
  have hsπ : D.fbpSystem.stratum π' = some (D.loops π', D.doubles π') := by
    simp only [fbpSystem]; rw [if_pos hst]
  rw [hsπ]
  obtain ⟨l, j, rfl⟩ : ∃ l j, t = some (l, j) := by
    simp only [fbpSystem, Finset.mem_image] at ht
    obtain ⟨⟨l, j⟩, -, rfl⟩ := ht
    exact ⟨l, j, rfl⟩
  show (if 0 < l ∧ D.loops π' + 1 = l ∧ D.doubles π' = j then D.bloL (D.loops π') j
    else if l = 0 ∧ D.loops π' = 0 ∧ D.doubles π' + 1 = j then D.bloD (D.doubles π') else 0) ≤ _
  split_ifs with hL hD
  · obtain ⟨hl0, rfl, rfl⟩ := hL
    refine (bloL_le_card_lgood hπ' hst.2).trans ?_
    refine card_lgood_le hπ' hst.1 hst.2 _ fun π z hπ hd ho hl hdd hz hmv => ?_
    simp only [Finset.mem_filter, Finset.mem_sigma]
    refine ⟨⟨hπ, ?_⟩, ?_, hmv⟩
    · show Sum.inl z ∈ (if 0 < D.loops π then (D.lslots π).map Function.Embedding.inl
        else (D.dslots π).map Function.Embedding.inr)
      rw [if_pos (by omega)]
      exact Finset.mem_map_of_mem _ hz
    · have : D.fbpSystem.stratum π = some (D.loops π, D.doubles π) := by
        simp only [fbpSystem]; rw [if_pos ⟨hd, ho⟩]
      rw [this, hl, hdd]
  · obtain ⟨rfl, hl0, rfl⟩ := hD
    have hm : ∀ a b, D.mult π' a b ≤ 2 := fun a b => by
      by_cases hab : a = b
      · subst hab; exact hst.1 a
      · exact hst.2 a b hab
    refine (bloD_le_card_dgood hπ' hl0 hm).trans ?_
    refine card_dgood_le hπ' hl0 hm Sum.inr Sum.inr_injective _ fun π z hπ hl1 hm1 hdd hz hmv => ?_
    simp only [Finset.mem_filter, Finset.mem_sigma]
    refine ⟨⟨hπ, ?_⟩, ?_, hmv⟩
    · show Sum.inr z ∈ (if 0 < D.loops π then (D.lslots π).map Function.Embedding.inl
        else (D.dslots π).map Function.Embedding.inr)
      rw [if_neg (by omega)]
      exact Finset.mem_map_of_mem _ hz
    · have : D.fbpSystem.stratum π = some (D.loops π, D.doubles π) := by
        simp only [fbpSystem]; rw [if_pos ⟨fun u => hm1 u u, fun u w _ => hm1 u w⟩]
      rw [this, hl1, hdd]
  · exact Nat.zero_le _

end DegSeq

end RegularSampling
