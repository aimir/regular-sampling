/-
  Canonical events of the uniform pairing and their negative dependency ([LS] Theorem 3, Lu–Székely,
  arXiv:0905.3983, for perfect matchings). The canonical event of a partial matching `F` is "the pairing contains
  every pair of `F`". Two partial matchings conflict when some point has different partners in them. For a canonical
  event and any family of canonical events none of which conflicts with it,
  `Pr(A_F ∧ ⋀ Ā_G) ≤ Pr(A_F) Pr(⋀ Ā_G)`.
  The proof adds the pairs of `F` one at a time. Every pairing containing `F₀` arises in exactly `M − 2|F₀| − 1` ways
  from a pairing containing `F₀` and `ab`: keep it, or re-pair `a` with `r` and `b` with the old partner of `r`.
  The re-pairing never creates a pair conflicting with `ab`, so it maps pairings avoiding the family to pairings
  avoiding it.
-/
import RegularSampling.Graph.Inverse
import RegularSampling.Prob.LocalLemma

namespace RegularSampling

namespace DegSeq

variable {n : ℕ} {D : DegSeq n}

open Classical in
variable (D) in
/-- The canonical event of a partial matching `F`: the pairing contains every pair of `F`. -/
noncomputable def canon (F : List (Fin D.M × Fin D.M)) : Finset D.Pairing :=
  D.pairings.filter fun π => ∀ ab ∈ F, π ab.1 = ab.2

/-- Two point pairs are compatible: a shared point has the same partner in both. -/
def PairCompat {m : ℕ} (ab cd : Fin m × Fin m) : Prop :=
  (ab.1 = cd.1 → ab.2 = cd.2) ∧ (ab.1 = cd.2 → ab.2 = cd.1) ∧ (ab.2 = cd.1 → ab.1 = cd.2) ∧
    (ab.2 = cd.2 → ab.1 = cd.1)

/-- Two partial matchings are compatible (do not conflict). -/
def Compat {m : ℕ} (F G : List (Fin m × Fin m)) : Prop := ∀ ab ∈ F, ∀ cd ∈ G, PairCompat ab cd

theorem mem_canon {F : List (Fin D.M × Fin D.M)} {π : D.Pairing} :
    π ∈ D.canon F ↔ π ∈ D.pairings ∧ ∀ ab ∈ F, π ab.1 = ab.2 := by
  classical
  simp [canon]

theorem canon_subset (F : List (Fin D.M × Fin D.M)) : D.canon F ⊆ D.pairings := by
  classical
  exact Finset.filter_subset _ _

theorem canon_nil : D.canon [] = D.pairings := by
  classical
  ext π; simp [canon]

/-- A pairing containing `F` maps the points outside `F` to points outside `F`. -/
theorem apply_not_mem_pairPoints {F : List (Fin D.M × Fin D.M)} {π : D.Pairing} (hπ : π ∈ D.canon F)
    {x : Fin D.M} (hx : x ∉ pairPoints F) : π x ∉ pairPoints F := by
  rw [mem_canon] at hπ
  have hinv := fun p => (mem_pairings.1 hπ.1 p).1
  intro h
  obtain ⟨ab, hab, h1 | h1⟩ := mem_pairPoints.1 h
  · have : x = ab.2 := by rw [← hinv x, ← h1, hπ.2 ab hab]
    exact hx (mem_pairPoints.2 ⟨ab, hab, Or.inr this.symm⟩)
  · have : x = ab.1 := by rw [← hinv x, ← h1, ← hπ.2 ab hab, hinv]
    exact hx (mem_pairPoints.2 ⟨ab, hab, Or.inl this.symm⟩)

section Step

variable {F₀ : List (Fin D.M × Fin D.M)} {a b : Fin D.M}

/-- Re-pair `a` with `r` (and `b` with the old partner of `r`), or keep the pairing if `r = b`. -/
noncomputable def lift (a b : Fin D.M) (τ : D.Pairing) (r : Fin D.M) : D.Pairing :=
  by classical exact if r = b then τ else D.repair τ [(a, r), (b, τ r)]

open Classical in
/-- The admissible new partners of `a`: points outside `F₀`, other than `a`. -/
noncomputable def partnersOut (F₀ : List (Fin D.M × Fin D.M)) (a : Fin D.M) : Finset (Fin D.M) :=
  Finset.univ.filter fun r => r ∉ pairPoints F₀ ∧ r ≠ a

theorem mem_partnersOut {r : Fin D.M} : r ∈ partnersOut F₀ a ↔ r ∉ pairPoints F₀ ∧ r ≠ a := by
  classical
  simp [partnersOut]

variable (hnd : (pairPoints ((a, b) :: F₀)).Nodup)
include hnd

theorem hnd_parts : a ≠ b ∧ a ∉ pairPoints F₀ ∧ b ∉ pairPoints F₀ ∧ (pairPoints F₀).Nodup := by
  have : pairPoints ((a, b) :: F₀) = a :: b :: pairPoints F₀ := by simp [pairPoints]
  rw [this] at hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  exact ⟨hnd.1.1, hnd.1.2, hnd.2.1, hnd.2.2⟩

/-- The four re-paired points are distinct. -/
theorem lift_points {τ : D.Pairing} (hτ : τ ∈ D.canon ((a, b) :: F₀)) {r : Fin D.M} (hr : r ∈ partnersOut F₀ a)
    (hrb : r ≠ b) : (pairPoints [(a, r), (b, τ r)]).Nodup ∧
      (∀ p ∈ pairPoints [(a, r), (b, τ r)], τ p ∈ pairPoints [(a, r), (b, τ r)]) := by
  obtain ⟨hab, -, -, -⟩ := hnd_parts hnd
  rw [mem_partnersOut] at hr
  rw [mem_canon] at hτ
  have hinv := fun p => (mem_pairings.1 hτ.1 p).1
  have hfix := fun p => (mem_pairings.1 hτ.1 p).2
  have hta : τ a = b := hτ.2 (a, b) (by simp)
  have htb : τ b = a := by rw [← hta, hinv]
  have hpts : pairPoints [(a, r), (b, τ r)] = [a, r, b, τ r] := by simp [pairPoints]
  rw [hpts]
  refine ⟨?_, ?_⟩
  · have h1 : τ r ≠ a := fun h => hrb (by rw [← hinv r, h, hta])
    have h2 : τ r ≠ b := fun h => hr.2 (by rw [← hinv r, h, htb])
    have h3 := hfix r
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true]
    exact ⟨⟨hr.2.symm, hab, h1.symm⟩, ⟨hrb, h3.symm⟩, h2.symm⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl
    · right; right; left; exact hta
    · right; right; right; rfl
    · left; exact htb
    · right; left; exact hinv r

theorem lift_mem {τ : D.Pairing} (hτ : τ ∈ D.canon ((a, b) :: F₀)) {r : Fin D.M} (hr : r ∈ partnersOut F₀ a) :
    lift a b τ r ∈ D.canon F₀ := by
  classical
  unfold lift
  split_ifs with hrb
  · rw [mem_canon] at hτ ⊢
    exact ⟨hτ.1, fun ab hab => hτ.2 ab (List.mem_cons_of_mem _ hab)⟩
  obtain ⟨-, haF, hbF, -⟩ := hnd_parts hnd
  obtain ⟨hl, hcl⟩ := lift_points hnd hτ hr hrb
  have hτ' := hτ
  rw [mem_canon] at hτ ⊢
  refine ⟨repair_mem_pairings hτ.1 _ hl hcl, fun ab hab => ?_⟩
  rw [mem_partnersOut] at hr
  have hτrF : τ r ∉ pairPoints F₀ := apply_not_mem_pairPoints
    (by rw [mem_canon]; exact ⟨hτ.1, fun cd hcd => hτ.2 cd (List.mem_cons_of_mem _ hcd)⟩) hr.1
  have hout : ∀ p ∈ pairPoints F₀, ∀ cd ∈ [(a, r), (b, τ r)], cd.1 ≠ p ∧ cd.2 ≠ p := by
    intro p hp cd hcd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcd
    rcases hcd with rfl | rfl
    · exact ⟨fun h => haF ((show a = p from h) ▸ hp), fun h => hr.1 ((show r = p from h) ▸ hp)⟩
    · exact ⟨fun h => hbF ((show b = p from h) ▸ hp), fun h => hτrF ((show τ r = p from h) ▸ hp)⟩
  have h1 : ab.1 ∈ pairPoints F₀ := mem_pairPoints.2 ⟨ab, hab, Or.inl rfl⟩
  rw [repair_other τ _ ab.1 (hout ab.1 h1)]
  exact hτ.2 ab (List.mem_cons_of_mem _ hab)

theorem lift_apply_a {τ : D.Pairing} (hτ : τ ∈ D.canon ((a, b) :: F₀)) {r : Fin D.M}
    (hr : r ∈ partnersOut F₀ a) : lift a b τ r a = r := by
  classical
  unfold lift
  split_ifs with hrb
  · rw [hrb]; exact (mem_canon.1 hτ).2 (a, b) (by simp)
  · obtain ⟨hl, -⟩ := lift_points hnd hτ hr hrb
    exact (repair_pair τ _ hl (a, r) (by simp)).1

/-- The pairing is recovered from its lift. -/
theorem lift_recover {τ : D.Pairing} (hτ : τ ∈ D.canon ((a, b) :: F₀)) {r : Fin D.M}
    (hr : r ∈ partnersOut F₀ a) (hrb : r ≠ b) :
    τ = D.repair (lift a b τ r) [(a, b), (r, lift a b τ r b)] := by
  classical
  obtain ⟨hl, hcl⟩ := lift_points hnd hτ hr hrb
  have hlift : lift a b τ r = D.repair τ [(a, r), (b, τ r)] := by unfold lift; rw [if_neg hrb]
  rw [hlift, (repair_pair τ _ hl (b, τ r) (by simp)).1]
  have hτ' := mem_canon.1 hτ
  have hta : τ a = b := hτ'.2 (a, b) (by simp)
  refine (repair_eq_of hτ'.1 _ ?_ ?_ ?_).symm
  · have : pairPoints [(a, b), (r, τ r)] = [a, b, r, τ r] := by simp [pairPoints]
    have h2 : pairPoints [(a, r), (b, τ r)] = [a, r, b, τ r] := by simp [pairPoints]
    rw [h2] at hl
    rw [this]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at hl ⊢
    tauto
  · intro cd hcd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcd
    rcases hcd with rfl | rfl
    · exact hta
    · rfl
  · intro p hp
    apply repair_other
    intro cd hcd
    simp only [pairPoints, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcd
    rcases hcd with rfl | rfl
    · exact ⟨fun h => hp.1 h.symm, fun h => hp.2.2.1 h.symm⟩
    · exact ⟨fun h => hp.2.1 h.symm, fun h => hp.2.2.2 h.symm⟩

/-- Every pairing containing `F₀` is a lift. -/
theorem exists_lift {π : D.Pairing} (hπ : π ∈ D.canon F₀) :
    ∃ τ ∈ D.canon ((a, b) :: F₀), ∃ r ∈ partnersOut F₀ a, lift a b τ r = π := by
  classical
  obtain ⟨hab, haF, hbF, -⟩ := hnd_parts hnd
  have hπ' := mem_canon.1 hπ
  have hinv := fun p => (mem_pairings.1 hπ'.1 p).1
  have hfix := fun p => (mem_pairings.1 hπ'.1 p).2
  have hraF : π a ∉ pairPoints F₀ := apply_not_mem_pairPoints hπ haF
  have hrb' : π b ∉ pairPoints F₀ := apply_not_mem_pairPoints hπ hbF
  have hr : π a ∈ partnersOut F₀ a := mem_partnersOut.2 ⟨hraF, hfix a⟩
  by_cases hrb : π a = b
  · refine ⟨π, ?_, b, hrb ▸ hr, ?_⟩
    · rw [mem_canon]
      refine ⟨hπ'.1, fun cd hcd => ?_⟩
      simp only [List.mem_cons] at hcd
      rcases hcd with rfl | hcd
      · exact hrb
      · exact hπ'.2 cd hcd
    · unfold lift; rw [if_pos rfl]
  -- re-pair `a` with `b` and `π a` with `π b`
  set l : List (Fin D.M × Fin D.M) := [(a, b), (π a, π b)] with hl_def
  have hpts : pairPoints l = [a, b, π a, π b] := by simp [l, pairPoints]
  have hnl : (pairPoints l).Nodup := by
    rw [hpts]
    have h1 : π b ≠ a := fun h => hrb (by rw [← h, hinv])
    have h2 : π b ≠ π a := fun h => hab (by rw [← hinv a, ← h, hinv])
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true]
    exact ⟨⟨hab, (hfix a).symm, h1.symm⟩, ⟨fun h => hrb h.symm, (hfix b).symm⟩, h2.symm⟩
  have hcll : ∀ p ∈ pairPoints l, π p ∈ pairPoints l := by
    rw [hpts]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl
    · right; right; left; rfl
    · right; right; right; rfl
    · left; exact hinv a
    · right; left; exact hinv b
  have hτ : D.repair π l ∈ D.canon ((a, b) :: F₀) := by
    rw [mem_canon]
    refine ⟨repair_mem_pairings hπ'.1 l hnl hcll, fun cd hcd => ?_⟩
    simp only [List.mem_cons] at hcd
    rcases hcd with rfl | hcd
    · exact (repair_pair π l hnl (a, b) (by simp [l])).1
    · have h1 : cd.1 ∈ pairPoints F₀ := mem_pairPoints.2 ⟨cd, hcd, Or.inl rfl⟩
      rw [repair_other π l cd.1 fun ef hef => by
        simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hef
        rcases hef with rfl | rfl
        · exact ⟨fun h => haF ((show a = cd.1 from h) ▸ h1), fun h => hbF ((show b = cd.1 from h) ▸ h1)⟩
        · exact ⟨fun h => hraF ((show π a = cd.1 from h) ▸ h1), fun h => hrb' ((show π b = cd.1 from h) ▸ h1)⟩]
      exact hπ'.2 cd hcd
  refine ⟨D.repair π l, hτ, π a, hr, ?_⟩
  have h5 := (repair_pair π l hnl (π a, π b) (by simp [l])).1
  unfold lift
  rw [if_neg hrb, h5]
  refine repair_eq_of hπ'.1 _ ?_ ?_ ?_
  · have : pairPoints [(a, π a), (b, π b)] = [a, π a, b, π b] := by simp [pairPoints]
    rw [this]
    rw [hpts] at hnl
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at hnl ⊢
    tauto
  · intro cd hcd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcd
    rcases hcd with rfl | rfl <;> rfl
  · intro p hp
    apply repair_other
    intro cd hcd
    simp only [pairPoints, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at hp
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hcd
    rcases hcd with rfl | rfl
    · exact ⟨fun h => hp.1 h.symm, fun h => hp.2.2.1 h.symm⟩
    · exact ⟨fun h => hp.2.1 h.symm, fun h => hp.2.2.2 h.symm⟩

theorem lift_injOn {τ₁ τ₂ : D.Pairing} (h₁ : τ₁ ∈ D.canon ((a, b) :: F₀)) (h₂ : τ₂ ∈ D.canon ((a, b) :: F₀))
    {r₁ r₂ : Fin D.M} (hr₁ : r₁ ∈ partnersOut F₀ a) (hr₂ : r₂ ∈ partnersOut F₀ a)
    (h : lift a b τ₁ r₁ = lift a b τ₂ r₂) : τ₁ = τ₂ ∧ r₁ = r₂ := by
  classical
  have hr : r₁ = r₂ := by
    rw [← lift_apply_a hnd h₁ hr₁, ← lift_apply_a hnd h₂ hr₂, h]
  subst hr
  refine ⟨?_, rfl⟩
  by_cases hrb : r₁ = b
  · unfold lift at h
    rwa [if_pos hrb, if_pos hrb] at h
  · rw [lift_recover hnd h₁ hr₁ hrb, lift_recover hnd h₂ hr₂ hrb, h]

/-- **Each pairing containing `F₀` comes from `M − 2|F₀| − 1` lifts.** -/
theorem card_canon_eq_mul : (D.canon F₀).card = (D.canon ((a, b) :: F₀)).card * (partnersOut F₀ a).card := by
  classical
  rw [← Finset.card_product]
  refine (Finset.card_bij (fun p _ => lift a b p.1 p.2) (fun p hp => ?_) (fun p hp q hq h => ?_)
    (fun π hπ => ?_)).symm
  · rw [Finset.mem_product] at hp
    exact lift_mem hnd hp.1 hp.2
  · rw [Finset.mem_product] at hp hq
    obtain ⟨h1, h2⟩ := lift_injOn hnd hp.1 hq.1 hp.2 hq.2 h
    exact Prod.ext h1 h2
  · obtain ⟨τ, hτ, r, hr, h⟩ := exists_lift hnd hπ
    exact ⟨(τ, r), Finset.mem_product.2 ⟨hτ, hr⟩, h⟩

/-- Lifts of a pairing avoiding canonical events compatible with `ab` still avoid them. -/
theorem lift_not_mem {G : List (Fin D.M × Fin D.M)} (hG : Compat [(a, b)] G) {τ : D.Pairing}
    (hτ : τ ∈ D.canon ((a, b) :: F₀)) (hτG : τ ∉ D.canon G) {r : Fin D.M} (hr : r ∈ partnersOut F₀ a) :
    lift a b τ r ∉ D.canon G := by
  classical
  intro hl
  by_cases hrb : r = b
  · unfold lift at hl; rw [if_pos hrb] at hl; exact hτG hl
  obtain ⟨hnl, -⟩ := lift_points hnd hτ hr hrb
  have hlift : lift a b τ r = D.repair τ [(a, r), (b, τ r)] := by unfold lift; rw [if_neg hrb]
  rw [hlift] at hl
  have hτ' := mem_canon.1 hτ
  have hinv := fun p => (mem_pairings.1 hτ'.1 p).1
  have hta : τ a = b := hτ'.2 (a, b) (by simp)
  have hra : τ r ≠ a := fun h => hrb (by rw [← hinv r, h, hta])
  have hc := fun cd (hcd : cd ∈ G) => hG (a, b) (by simp) cd hcd
  rw [mem_canon] at hl
  apply hτG
  rw [mem_canon]
  refine ⟨hτ'.1, fun cd hcd => ?_⟩
  have hπ := hl.2 cd hcd
  obtain ⟨c1, c2, c3, c4⟩ := hc cd hcd
  simp only at c1 c2 c3 c4
  have r1 := repair_pair τ _ hnl (a, r) (by simp)
  have r2 := repair_pair τ _ hnl (b, τ r) (by simp)
  simp only at r1 r2
  by_cases h1 : cd.1 = a
  · rw [h1, r1.1] at hπ; exact (Ne.symm hrb ((c1 h1.symm).trans hπ.symm)).elim
  by_cases h2 : cd.1 = r
  · rw [h2, r1.2] at hπ; exact (hrb ((c2 hπ).trans h2).symm).elim
  by_cases h3 : cd.1 = b
  · rw [h3, r2.1] at hπ; exact (hra (hπ.trans (c3 h3.symm).symm)).elim
  by_cases h4 : cd.1 = τ r
  · rw [h4, r2.2] at hπ; exact (hra ((c4 hπ).trans h4).symm).elim
  rw [repair_other τ _ cd.1 fun ef hef => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hef
    rcases hef with rfl | rfl
    · exact ⟨fun h => h1 h.symm, fun h => h2 h.symm⟩
    · exact ⟨fun h => h3 h.symm, fun h => h4 h.symm⟩] at hπ
  exact hπ

end Step

theorem length_pairPoints {m : ℕ} : ∀ l : List (Fin m × Fin m), (pairPoints l).length = 2 * l.length
  | [] => by simp [pairPoints]
  | x :: xs => by
    have := length_pairPoints xs
    simp only [pairPoints, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at this ⊢
    omega

theorem card_partnersOut {F₀ : List (Fin D.M × Fin D.M)} {a : Fin D.M} (haF : a ∉ pairPoints F₀)
    (hnd : (pairPoints F₀).Nodup) : (partnersOut F₀ a).card = D.M - (2 * F₀.length + 1) := by
  classical
  have h : partnersOut F₀ a = Finset.univ \ insert a (pairPoints F₀).toFinset := by
    ext r
    simp only [partnersOut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_insert,
      List.mem_toFinset, not_or]
    tauto
  have hlen : (pairPoints F₀).length = 2 * F₀.length := length_pairPoints F₀
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_insert_of_notMem (by simpa using haF), List.toFinset_card_of_nodup hnd, hlen]

/-- **Probability of a canonical event**: `|A_F| · Π_{i < |F|} (M − 2i − 1) = |pairings|`. -/
theorem card_canon_mul : ∀ F : List (Fin D.M × Fin D.M), (pairPoints F).Nodup →
    (D.canon F).card * ∏ i ∈ Finset.range F.length, (D.M - (2 * i + 1)) = D.pairings.card
  | [], _ => by simp [canon_nil]
  | (a, b) :: F₀, hnd => by
    obtain ⟨-, haF, -, hnd₀⟩ := hnd_parts hnd
    have ih := card_canon_mul F₀ hnd₀
    rw [card_canon_eq_mul hnd, card_partnersOut haF hnd₀] at ih
    rw [List.length_cons, Finset.prod_range_succ, ← ih]
    ring

/-- **[LS] Theorem 3 for pairings**: canonical events are negatively dependent on the canonical events that do not
conflict with them. -/
theorem canon_lop {ι : Type*} [DecidableEq ι] (G : ι → List (Fin D.M × Fin D.M)) :
    ∀ F : List (Fin D.M × Fin D.M), (pairPoints F).Nodup → ∀ S : Finset ι, (∀ s ∈ S, Compat F (G s)) →
      (D.canon F ∩ LLL.avoid D.pairings (fun s => D.canon (G s)) S).card * D.pairings.card ≤
        (D.canon F).card * (LLL.avoid D.pairings (fun s => D.canon (G s)) S).card
  | [], _, S, _ => by
    classical
    rw [canon_nil, Finset.inter_eq_right.2 (LLL.avoid_subset S), mul_comm]
  | (a, b) :: F₀, hnd, S, hS => by
    classical
    obtain ⟨-, -, -, hnd₀⟩ := hnd_parts hnd
    have hS₀ : ∀ s ∈ S, Compat F₀ (G s) := fun s hs ab hab cd hcd => hS s hs ab (List.mem_cons_of_mem _ hab) cd hcd
    have ih := canon_lop G F₀ hnd₀ S hS₀
    set av := LLL.avoid D.pairings (fun s => D.canon (G s)) S
    set W := D.canon F₀
    set W' := D.canon ((a, b) :: F₀)
    set c := (partnersOut F₀ a).card
    have hW : W.card = W'.card * c := card_canon_eq_mul hnd
    -- lifts of avoiding pairings avoid
    have hWav : (W' ∩ av).card * c ≤ (W ∩ av).card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun p => lift a b p.1 p.2) (fun p hp => ?_) (fun p hp q hq h => ?_)
      · rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe, Finset.mem_inter] at hp
        rw [Finset.mem_coe, Finset.mem_inter]
        refine ⟨lift_mem hnd hp.1.1 hp.2, ?_⟩
        have hav := hp.1.2
        simp only [av, LLL.avoid, Finset.mem_filter] at hav ⊢
        refine ⟨canon_subset F₀ (lift_mem hnd hp.1.1 hp.2), fun s hs => ?_⟩
        exact lift_not_mem hnd (fun ab hab cd hcd => hS s hs ab (by simp at hab; simp [hab]) cd hcd)
          hp.1.1 (hav.2 s hs) hp.2
      · rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe, Finset.mem_inter] at hp hq
        obtain ⟨h1, h2⟩ := lift_injOn hnd hp.1.1 hq.1.1 hp.2 hq.2 h
        exact Prod.ext h1 h2
    have hW'W : W' ⊆ W := by
      intro π hπ
      rw [mem_canon] at hπ ⊢
      exact ⟨hπ.1, fun ab hab => hπ.2 ab (List.mem_cons_of_mem _ hab)⟩
    rcases Nat.eq_zero_or_pos W'.card with h0 | hpos
    · have : (W' ∩ av).card = 0 :=
        Nat.le_zero.1 ((Finset.card_le_card Finset.inter_subset_left).trans h0.le)
      rw [this, zero_mul]; exact Nat.zero_le _
    have hc : 0 < c := by
      have := Finset.card_le_card hW'W
      rw [hW] at this
      rcases Nat.eq_zero_or_pos c with hc0 | hc0
      · rw [hc0, mul_zero] at this; omega
      · exact hc0
    have key : (W' ∩ av).card * D.pairings.card * (W'.card * c) ≤ W'.card * av.card * (W'.card * c) := by
      calc (W' ∩ av).card * D.pairings.card * (W'.card * c)
          = ((W' ∩ av).card * c) * D.pairings.card * W'.card := by ring
        _ ≤ (W ∩ av).card * D.pairings.card * W'.card := by gcongr
        _ ≤ W.card * av.card * W'.card := by gcongr
        _ = W'.card * av.card * (W'.card * c) := by rw [hW]; ring
    exact Nat.le_of_mul_le_mul_right key (Nat.mul_pos hpos hc)

end DegSeq

end RegularSampling
