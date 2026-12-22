/-
  Combinatorics of the configuration model for the switching samplers (full_proof.md III.1): points at a vertex,
  multiplicities, simple pairings and their graphs, the switchings' slot counts and moves, and the inverse-count
  lower bounds of Lemmas FB-B and FB-L. These give the hypotheses of Lemma CPROB for FB and FB′.
-/
import RegularSampling.Graph.Switchings

namespace RegularSampling

open scoped ENNReal

namespace DegSeq

variable {n : ℕ} (D : DegSeq n)

theorem _root_.RegularSampling.card_filter_get_eq {α : Type} [DecidableEq α] (l : List α) (a : α) :
    (Finset.univ.filter fun i : Fin l.length => l.get i = a).card = l.count a := by
  rw [Finset.card_filter]
  induction l with
  | nil => simp
  | cons b l ih =>
    erw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, List.length_cons, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ] at ih ⊢
    rw [ih, List.count_cons]
    by_cases h : b = a <;> simp [h]; omega

/-! ### Points and multiplicities -/

theorem count_ownerList (u : Fin n) : D.ownerList.count u = if u ∈ D.R then D.y u else 0 := by
  classical
  unfold ownerList
  rw [List.count_flatMap, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
  show (∑ j ∈ D.R, List.count u (List.replicate (D.y j) j)) = _
  simp_rw [List.count_replicate]
  split_ifs with hu
  · rw [Finset.sum_eq_single u (fun j _ hj => by simp [hj]) (fun h => absurd hu h)]; simp
  · exact Finset.sum_eq_zero fun j hj => by
      have : j ≠ u := fun h => hu (h ▸ hj)
      simp [this]

open Classical in
/-- The points at vertex `u`. -/
noncomputable def pointsAt (u : Fin n) : Finset (Fin D.M) := Finset.univ.filter fun p => D.owner p = u

theorem mem_pointsAt {u : Fin n} {p : Fin D.M} : p ∈ D.pointsAt u ↔ D.owner p = u := by
  simp [pointsAt]

theorem card_pointsAt (u : Fin n) : (D.pointsAt u).card = if u ∈ D.R then D.y u else 0 := by
  classical
  rw [← count_ownerList, ← card_filter_get_eq]
  unfold pointsAt owner
  congr 1

theorem card_pointsAt_le (u : Fin n) : (D.pointsAt u).card ≤ D.maxDeg := by
  rw [card_pointsAt]
  split_ifs with hu
  · exact Finset.le_sup (f := D.y) hu
  · exact Nat.zero_le _

theorem card_pointsAt_of_not_mem {u : Fin n} (hu : u ∉ D.R) : (D.pointsAt u).card = 0 := by
  rw [card_pointsAt, if_neg hu]

theorem owner_mem_R (p : Fin D.M) : D.owner p ∈ D.R := by
  by_contra h
  have := D.card_pointsAt_of_not_mem h
  rw [Finset.card_eq_zero] at this
  have hp : p ∈ D.pointsAt (D.owner p) := D.mem_pointsAt.2 rfl
  rw [this] at hp; simp at hp

variable {D}

/-- A pairing: a fixed-point-free involution. -/
theorem mem_pairings {π : D.Pairing} : π ∈ D.pairings ↔ ∀ p, π (π p) = p ∧ π p ≠ p := by
  simp [pairings]

theorem mult_eq_card (π : D.Pairing) (u v : Fin n) :
    D.mult π u v = ((D.pointsAt u).filter fun p => D.owner (π p) = v).card := by
  classical
  unfold mult pointsAt; rw [Finset.filter_filter]

/-- Multiplicities are symmetric (the pairing maps the points of `u` paired into `v` onto those of `v` paired into
`u`). -/
theorem mult_symm {π : D.Pairing} (hπ : π ∈ D.pairings) (u v : Fin n) : D.mult π u v = D.mult π v u := by
  classical
  have hinv := fun p => (mem_pairings.1 hπ p).1
  unfold mult
  refine Finset.card_bij (fun p _ => π p) (fun p hp => ?_) (fun p _ q _ h => ?_) (fun q hq => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [hinv]; exact ⟨hp.2, hp.1⟩
  · have := congrArg π h; rwa [hinv, hinv] at this
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨π q, by rw [hinv]; exact ⟨hq.2, hq.1⟩, hinv q⟩

theorem mult_le_card (π : D.Pairing) (u v : Fin n) : D.mult π u v ≤ (D.pointsAt u).card := by
  rw [mult_eq_card]; exact Finset.card_filter_le _ _

/-- The row sum of the multiplicities at `u` is the number of points at `u`. -/
theorem sum_mult (π : D.Pairing) (u : Fin n) : ∑ v, D.mult π u v = (D.pointsAt u).card := by
  classical
  simp_rw [mult_eq_card]
  exact (Finset.card_eq_sum_card_fiberwise (f := fun p => D.owner (π p)) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)).symm

/-- A fixed-point-free involution of a finite set has an even number of points. -/
theorem even_card_of_involution (S : Finset (Fin D.M)) (π : D.Pairing) (hinv : ∀ p, π (π p) = p)
    (hfix : ∀ p, π p ≠ p) (hS : ∀ p ∈ S, π p ∈ S) : Even S.card := by
  classical
  have hsplit : S.card = (S.filter fun p => p < π p).card + (S.filter fun p => ¬ p < π p).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have heq : (S.filter fun p => ¬ p < π p).card = (S.filter fun p => p < π p).card := by
    refine Finset.card_bij (fun p _ => π p) (fun p hp => ?_) (fun p _ q _ h => ?_) (fun q hq => ?_)
    · simp only [Finset.mem_filter, not_lt] at hp ⊢
      refine ⟨hS p hp.1, ?_⟩
      rw [hinv]; exact lt_of_le_of_ne hp.2 (hfix p)
    · have := congrArg π h; rwa [hinv, hinv] at this
    · simp only [Finset.mem_filter] at hq ⊢
      refine ⟨π q, ⟨hS q hq.1, ?_⟩, hinv q⟩
      rw [hinv, not_lt]; exact hq.2.le
  rw [hsplit, heq]; exact ⟨_, rfl⟩

/-- The loop points: an even number, `Σ_u mult(u, u)`. -/
theorem card_loopPoints (π : D.Pairing) :
    (Finset.univ.filter fun p => D.owner p = D.owner (π p)).card = ∑ u, D.mult π u u := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := D.owner) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold mult; congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1 ▸ h2 ▸ rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩

theorem even_loopPoints {π : D.Pairing} (hπ : π ∈ D.pairings) :
    Even (Finset.univ.filter fun p => D.owner p = D.owner (π p)).card := by
  classical
  refine even_card_of_involution _ π (fun p => (mem_pairings.1 hπ p).1) (fun p => (mem_pairings.1 hπ p).2)
    (fun p hp => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  rw [(mem_pairings.1 hπ p).1]; exact hp.symm

/-- No loop pairs means no loop points at all. -/
theorem mult_self_eq_zero {π : D.Pairing} (hπ : π ∈ D.pairings) (hl : D.loops π = 0) (u : Fin n) :
    D.mult π u u = 0 := by
  classical
  have he := even_loopPoints hπ
  have hl' : (Finset.univ.filter fun p => D.owner p = D.owner (π p)).card = 0 := by
    unfold loops at hl
    obtain ⟨k, hk⟩ := he
    omega
  rw [card_loopPoints] at hl'
  exact (Finset.sum_eq_zero_iff.1 hl') u (Finset.mem_univ _)

/-- No doubles means no pair of vertices joined twice. -/
theorem mult_ne_two {π : D.Pairing} (hπ : π ∈ D.pairings) (hd : D.doubles π = 0) {u v : Fin n} (huv : u ≠ v) :
    D.mult π u v ≠ 2 := by
  classical
  intro h2
  unfold doubles at hd
  rw [Finset.card_eq_zero] at hd
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · have : (u, v) ∈ Finset.univ.filter fun uv : Fin n × Fin n => uv.1 < uv.2 ∧ D.mult π uv.1 uv.2 = 2 := by
      simp [hlt, h2]
    rw [hd] at this; simp at this
  · have : (v, u) ∈ Finset.univ.filter fun uv : Fin n × Fin n => uv.1 < uv.2 ∧ D.mult π uv.1 uv.2 = 2 := by
      simp [hgt, mult_symm hπ, h2]
    rw [hd] at this; simp at this

/-- In FB's final stratum a pairing is simple: no loops, and multiplicity at most 1. -/
theorem simple_of_final {π : D.Pairing} (hπ : π ∈ D.pairings) (hs : D.fbSystem.stratum π = some 0) :
    (∀ u, D.mult π u u = 0) ∧ ∀ u v, D.mult π u v ≤ 1 := by
  classical
  simp only [fbSystem] at hs
  split_ifs at hs with h
  · have hd : D.doubles π = 0 := Option.some.inj hs
    have hm0 := mult_self_eq_zero hπ h.1
    refine ⟨hm0, fun u v => ?_⟩
    by_cases huv : u = v
    · rw [huv, hm0]; exact Nat.zero_le _
    · have h2 := h.2 u v
      have hne := mult_ne_two hπ hd huv
      omega

/-- The ordered pairs of vertices joined by a double: twice the number of doubles. -/
theorem card_double_pairs {π : D.Pairing} (hπ : π ∈ D.pairings) :
    (Finset.univ.filter fun uv : Fin n × Fin n => uv.1 ≠ uv.2 ∧ D.mult π uv.1 uv.2 = 2).card = 2 * D.doubles π := by
  classical
  have hsplit : (Finset.univ.filter fun uv : Fin n × Fin n => uv.1 ≠ uv.2 ∧ D.mult π uv.1 uv.2 = 2) =
      (Finset.univ.filter fun uv : Fin n × Fin n => uv.1 < uv.2 ∧ D.mult π uv.1 uv.2 = 2) ∪
      (Finset.univ.filter fun uv : Fin n × Fin n => uv.2 < uv.1 ∧ D.mult π uv.1 uv.2 = 2) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne h1 with h | h
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h, h2⟩ | ⟨h, h2⟩)
      · exact ⟨h.ne, h2⟩
      · exact ⟨h.ne', h2⟩
  rw [hsplit, Finset.card_union_of_disjoint]
  · have hswap : (Finset.univ.filter fun uv : Fin n × Fin n => uv.2 < uv.1 ∧ D.mult π uv.1 uv.2 = 2).card =
        D.doubles π := by
      unfold doubles
      refine Finset.card_bij (fun uv _ => (uv.2, uv.1)) (fun uv huv => ?_) (fun a _ b _ h => ?_) (fun uv huv => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
        exact ⟨huv.1, by rw [mult_symm hπ]; exact huv.2⟩
      · simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
        exact ⟨(uv.2, uv.1), by simp [huv.1, mult_symm hπ, huv.2], rfl⟩
    rw [hswap]; unfold doubles; ring
  · exact Finset.disjoint_filter.2 fun uv _ h1 h2 => lt_asymm h1.1 h2.1

/-- The points whose pair lies in a double: `2 · 2 · j`. -/
theorem card_double_points {π : D.Pairing} (hπ : π ∈ D.pairings) :
    (Finset.univ.filter fun p => D.owner p ≠ D.owner (π p) ∧ D.mult π (D.owner p) (D.owner (π p)) = 2).card =
      4 * D.doubles π := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => (D.owner p, D.owner (π p))) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  have hfib : ∀ uv : Fin n × Fin n, ((Finset.univ.filter fun p => D.owner p ≠ D.owner (π p) ∧
      D.mult π (D.owner p) (D.owner (π p)) = 2).filter fun p => (D.owner p, D.owner (π p)) = uv).card =
      if uv.1 ≠ uv.2 ∧ D.mult π uv.1 uv.2 = 2 then 2 else 0 := by
    rintro ⟨u, v⟩
    rw [Finset.filter_filter]
    split_ifs with h
    · simp only at h
      obtain ⟨hne, h2⟩ := h
      have hc : ((Finset.univ.filter fun p => (D.owner p ≠ D.owner (π p) ∧
          D.mult π (D.owner p) (D.owner (π p)) = 2) ∧ (D.owner p, D.owner (π p)) = (u, v))).card = D.mult π u v := by
        unfold mult; congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨-, h1, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h3⟩; rw [h1, h3]; exact ⟨⟨hne, h2⟩, rfl, rfl⟩
      rw [hc, h2]
    · rw [Finset.card_eq_zero]; ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.notMem_empty, iff_false]
      rintro ⟨h', h1, h2⟩; rw [h1, h2] at h'; exact h h'
  simp_rw [hfib]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, card_double_pairs hπ]; ring

/-- For a point `p₁` in a double, there is exactly one other point `p₃` at the same vertex whose pair joins the same
two vertices. -/
theorem card_partner_in_double (π : D.Pairing) (p : Fin D.M)
    (h2 : D.mult π (D.owner p) (D.owner (π p)) = 2) :
    (Finset.univ.filter fun q => p ≠ q ∧ D.owner p = D.owner q ∧ D.owner (π p) = D.owner (π q)).card = 1 := by
  classical
  have hset : (Finset.univ.filter fun q => p ≠ q ∧ D.owner p = D.owner q ∧ D.owner (π p) = D.owner (π q)) =
      (Finset.univ.filter fun q => D.owner q = D.owner p ∧ D.owner (π q) = D.owner (π p)).erase p := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨Ne.symm h1, h2.symm, h3.symm⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨Ne.symm h1, h2.symm, h3.symm⟩
  rw [hset, Finset.card_erase_of_mem (by simp)]
  have : (Finset.univ.filter fun q => D.owner q = D.owner p ∧ D.owner (π q) = D.owner (π p)).card = 2 := h2
  omega

/-! ### Re-pairing points -/

/-- The points of a list of point pairs. -/
def pairPoints {m : ℕ} (l : List (Fin m × Fin m)) : List (Fin m) := l.flatMap fun ab => [ab.1, ab.2]

theorem repair_other (π : D.Pairing) (l : List (Fin D.M × Fin D.M)) (p : Fin D.M)
    (hp : ∀ ab ∈ l, ab.1 ≠ p ∧ ab.2 ≠ p) : D.repair π l p = π p := by
  unfold repair
  have : l.find? (fun ab => decide (ab.1 = p ∨ ab.2 = p)) = none := by
    rw [List.find?_eq_none]
    intro ab hab
    simp [(hp ab hab).1, (hp ab hab).2]
  rw [this]

theorem repair_pair (π : D.Pairing) : ∀ (l : List (Fin D.M × Fin D.M)), (pairPoints l).Nodup →
    ∀ ab ∈ l, D.repair π l ab.1 = ab.2 ∧ D.repair π l ab.2 = ab.1
  | [], _, ab, hab => by simp at hab
  | (c, d) :: rest, hnd, ab, hab => by
    simp only [pairPoints, List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, not_or] at hnd
    obtain ⟨⟨hcd, hcr⟩, hdr, hrest⟩ := hnd
    rcases List.mem_cons.1 hab with rfl | hab'
    · unfold repair
      simp [hcd, Ne.symm hcd]
    · have h1 : ab.1 ∈ pairPoints rest := List.mem_flatMap.2 ⟨ab, hab', by simp⟩
      have h2 : ab.2 ∈ pairPoints rest := List.mem_flatMap.2 ⟨ab, hab', by simp⟩
      have ih := repair_pair π rest hrest ab hab'
      have hc1 : c ≠ ab.1 := fun h => hcr (h ▸ h1)
      have hd1 : d ≠ ab.1 := fun h => hdr (h ▸ h1)
      have hc2 : c ≠ ab.2 := fun h => hcr (h ▸ h2)
      have hd2 : d ≠ ab.2 := fun h => hdr (h ▸ h2)
      unfold repair at ih ⊢
      simp only [List.find?_cons, hc1, hd1, hc2, hd2, false_or, decide_false] at ih ⊢
      exact ih

/-- **Local change of multiplicities**: if `σ'` agrees with `σ` off `L`, the multiplicities differ by the oriented
pairs of `L`. -/
theorem mult_add_local (σ σ' : D.Pairing) (L : Finset (Fin D.M)) (h : ∀ p ∉ L, σ' p = σ p) (a b : Fin n) :
    D.mult σ' a b + (L.filter fun p => D.owner p = a ∧ D.owner (σ p) = b).card =
      D.mult σ a b + (L.filter fun p => D.owner p = a ∧ D.owner (σ' p) = b).card := by
  classical
  have hsplit : ∀ τ : D.Pairing, D.mult τ a b = (L.filter fun p => D.owner p = a ∧ D.owner (τ p) = b).card +
      ((Finset.univ \ L).filter fun p => D.owner p = a ∧ D.owner (τ p) = b).card := by
    intro τ
    unfold mult
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff)]
    congr 1; ext p; by_cases hp : p ∈ L <;> simp [hp]
  have hout : ((Finset.univ \ L).filter fun p => D.owner p = a ∧ D.owner (σ' p) = b) =
      ((Finset.univ \ L).filter fun p => D.owner p = a ∧ D.owner (σ p) = b) :=
    Finset.filter_congr fun p hp => by rw [h p (Finset.mem_sdiff.1 hp).2]
  rw [hsplit σ', hsplit σ, hout]; ring

theorem mem_pairPoints {m : ℕ} {l : List (Fin m × Fin m)} {p : Fin m} :
    p ∈ pairPoints l ↔ ∃ ab ∈ l, ab.1 = p ∨ ab.2 = p := by
  simp only [pairPoints, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨ab, hab, h | h⟩ <;> exact ⟨ab, hab, by tauto⟩
  · rintro ⟨ab, hab, h | h⟩ <;> exact ⟨ab, hab, by tauto⟩

/-- **Repairs stay pairings**: re-pairing a set of distinct points that is closed under the pairing. -/
theorem repair_mem_pairings {σ : D.Pairing} (hσ : σ ∈ D.pairings) (l : List (Fin D.M × Fin D.M))
    (hnd : (pairPoints l).Nodup) (hcl : ∀ p ∈ pairPoints l, σ p ∈ pairPoints l) :
    D.repair σ l ∈ D.pairings := by
  have hinv := fun p => (mem_pairings.1 hσ p).1
  have hfix := fun p => (mem_pairings.1 hσ p).2
  -- the two points of a listed pair differ
  have hne : ∀ ab ∈ l, ab.1 ≠ ab.2 := by
    intro ab hab heq
    have : ([ab.1, ab.2] : List (Fin D.M)).Nodup :=
      (List.nodup_flatMap.1 hnd).1 ab hab
    simp [heq] at this
  refine mem_pairings.2 fun p => ?_
  by_cases hp : p ∈ pairPoints l
  · obtain ⟨ab, hab, h | h⟩ := mem_pairPoints.1 hp
    · subst h
      obtain ⟨h1, h2⟩ := repair_pair σ l hnd ab hab
      rw [h1, h2]; exact ⟨rfl, (hne ab hab).symm⟩
    · subst h
      obtain ⟨h1, h2⟩ := repair_pair σ l hnd ab hab
      rw [h2, h1]; exact ⟨rfl, hne ab hab⟩
  · have hoff : ∀ q, q ∉ pairPoints l → ∀ ab ∈ l, ab.1 ≠ q ∧ ab.2 ≠ q := fun q hq ab hab =>
      ⟨fun h => hq (mem_pairPoints.2 ⟨ab, hab, Or.inl h⟩), fun h => hq (mem_pairPoints.2 ⟨ab, hab, Or.inr h⟩)⟩
    have hσp : σ p ∉ pairPoints l := fun h => hp (by rw [← hinv p]; exact hcl _ h)
    rw [repair_other σ l p (hoff p hp), repair_other σ l (σ p) (hoff _ hσp)]
    exact ⟨hinv p, hfix p⟩

/-- Counting over a duplicate-free list of points. -/
theorem card_filter_toFinset {m : ℕ} (ps : List (Fin m)) (hps : ps.Nodup) (Q : Fin m → Prop) [DecidablePred Q] :
    (ps.toFinset.filter Q).card = ps.countP (fun p => decide (Q p)) := by
  have : ps.toFinset.filter Q = (ps.filter fun p => decide (Q p)).toFinset := by ext; simp
  rw [this, List.toFinset_card_of_nodup (hps.filter _), List.countP_eq_length_filter]

/-- **Multiplicity change of a repair**, as counts in the lists of old and new oriented vertex pairs. -/
theorem mult_repair {σ : D.Pairing} (l : List (Fin D.M × Fin D.M)) (hnd : (pairPoints l).Nodup) (a b : Fin n) :
    D.mult (D.repair σ l) a b +
        ((pairPoints l).map fun p => (D.owner p, D.owner (σ p))).count (a, b) =
      D.mult σ a b + (l.flatMap fun ab => [(D.owner ab.1, D.owner ab.2), (D.owner ab.2, D.owner ab.1)]).count (a, b) := by
  classical
  have hoff : ∀ q, q ∉ (pairPoints l).toFinset → D.repair σ l q = σ q := by
    intro q hq
    rw [List.mem_toFinset] at hq
    exact repair_other σ l q fun ab hab =>
      ⟨fun h => hq (mem_pairPoints.2 ⟨ab, hab, Or.inl h⟩), fun h => hq (mem_pairPoints.2 ⟨ab, hab, Or.inr h⟩)⟩
  have h := mult_add_local σ (D.repair σ l) (pairPoints l).toFinset hoff a b
  rw [card_filter_toFinset _ hnd, card_filter_toFinset _ hnd] at h
  have hold : (pairPoints l).countP (fun p => decide (D.owner p = a ∧ D.owner (σ p) = b)) =
      ((pairPoints l).map fun p => (D.owner p, D.owner (σ p))).count (a, b) := by
    rw [List.count, List.countP_map]; congr 1
  have hnew : (pairPoints l).countP (fun p => decide (D.owner p = a ∧ D.owner (D.repair σ l p) = b)) =
      (l.flatMap fun ab => [(D.owner ab.1, D.owner ab.2), (D.owner ab.2, D.owner ab.1)]).count (a, b) := by
    have : ((pairPoints l).map fun p => (D.owner p, D.owner (D.repair σ l p))) =
        l.flatMap fun ab => [(D.owner ab.1, D.owner ab.2), (D.owner ab.2, D.owner ab.1)] := by
      unfold pairPoints
      rw [List.map_flatMap]
      refine List.flatMap_congr fun ab hab => ?_
      obtain ⟨h1, h2⟩ := repair_pair σ l hnd ab hab
      simp [h1, h2]
    rw [← this, List.count, List.countP_map]; congr 1
  rw [hold, hnew] at h
  omega

theorem loops_eq_zero_of {π : D.Pairing} (h : ∀ u, D.mult π u u = 0) : D.loops π = 0 := by
  classical
  unfold loops
  rw [card_loopPoints, Finset.sum_eq_zero fun u _ => h u, Nat.zero_div]

set_option linter.unusedSimpArgs false in
/-- **The d-switching** (III.1) on a loop-free pairing of multiplicity ≤ 2 gives a loop-free pairing of multiplicity
≤ 2, in which exactly the double `{u, v}` has been removed. -/
theorem dmove_spec {π : D.Pairing} (hπ : π ∈ D.pairings) (hl : D.loops π = 0) (hm : ∀ a b, D.mult π a b ≤ 2)
    {z : D.DSlot} (hz : z ∈ D.dslots π) (hv : D.dvalid π z) :
    let π' := D.repair π [(z.1, z.2.2.1), (z.2.1, z.2.2.2), (π z.1, π z.2.2.1), (π z.2.1, π z.2.2.2)]
    π' ∈ D.pairings ∧ (∀ a, D.mult π' a a = 0) ∧ (∀ a b, D.mult π' a b ≤ 2) ∧
      ∀ a b, (D.mult π' a b = 2 ↔ D.mult π a b = 2 ∧
        ¬((a = D.owner z.1 ∧ b = D.owner (π z.1)) ∨ (a = D.owner (π z.1) ∧ b = D.owner z.1))) := by
  classical
  obtain ⟨p1, p3, p5, p7⟩ := z
  dsimp only
  simp only [dslots, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  obtain ⟨h13, hu3, hv4, huv, h2⟩ := hz
  simp only [dvalid] at hv
  obtain ⟨hnd, h56, h78, h15, h17, h26, h48⟩ := hv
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
  have hcl : ∀ p ∈ pairPoints l, π p ∈ pairPoints l := by
    rw [hpts]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [i1, i3, i5, i7]
  have hπ' : D.repair π l ∈ D.pairings := repair_mem_pairings hπ l hnodup hcl
  have key := fun a b => mult_repair (σ := π) l hnodup a b
  rw [hpts] at key
  simp only [l, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.append_nil, i1, i3, i5, i7, ← hu3, ← hv4] at key
  have hm0 := mult_self_eq_zero hπ hl
  have hsym := mult_symm hπ
  have h65 : D.mult π (D.owner (π p5)) (D.owner p5) = 1 := by rw [hsym]; exact h56
  have h87 : D.mult π (D.owner (π p7)) (D.owner p7) = 1 := by rw [hsym]; exact h78
  have h51 : D.mult π (D.owner p5) (D.owner p1) = 0 := by rw [hsym]; exact h15
  have h71 : D.mult π (D.owner p7) (D.owner p1) = 0 := by rw [hsym]; exact h17
  have h62 : D.mult π (D.owner (π p5)) (D.owner (π p1)) = 0 := by rw [hsym]; exact h26
  have h84 : D.mult π (D.owner (π p7)) (D.owner (π p1)) = 0 := by rw [hsym]; exact h48
  have h2' : D.mult π (D.owner (π p1)) (D.owner p1) = 2 := by rw [hsym]; exact h2
  generalize D.repair π l = π' at *
  generalize D.owner p1 = u at *
  generalize D.owner (π p1) = v at *
  generalize D.owner p5 = w5 at *
  generalize D.owner (π p5) = w6 at *
  generalize D.owner p7 = w7 at *
  generalize D.owner (π p7) = w8 at *
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩, e1, -⟩ := hnd
  have hcase : ∀ a b, (D.mult π' a b = 0 ∧ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) ∨
      (D.mult π' a b = 0 ∧ D.mult π a b = 1) ∨ (D.mult π' a b = 1 ∧ D.mult π a b = 0 ∧ a ≠ b) ∨
      (D.mult π' a b = D.mult π a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u))) := by
    intro a b
    have k := key a b
    by_cases hA : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    · left
      refine ⟨?_, hA⟩
      rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [List.count_cons, a1, a2, a3, a4, a5, b1, b2, b3, b4, c1, c2, c3, d1, d2, e1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm a5, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm b4, Ne.symm c1, Ne.symm c2, Ne.symm c3, Ne.symm d1, Ne.symm d2, Ne.symm e1] at k <;> omega
    by_cases hB : (a = w5 ∧ b = w6) ∨ (a = w6 ∧ b = w5) ∨ (a = w7 ∧ b = w8) ∨ (a = w8 ∧ b = w7)
    · right; left
      rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [List.count_cons, a1, a2, a3, a4, a5, b1, b2, b3, b4, c1, c2, c3, d1, d2, e1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm a5, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm b4, Ne.symm c1, Ne.symm c2, Ne.symm c3, Ne.symm d1, Ne.symm d2, Ne.symm e1] at k <;> exact ⟨by omega, by omega⟩
    by_cases hC : (a = u ∧ b = w5) ∨ (a = w5 ∧ b = u) ∨ (a = u ∧ b = w7) ∨ (a = w7 ∧ b = u) ∨
        (a = v ∧ b = w6) ∨ (a = w6 ∧ b = v) ∨ (a = v ∧ b = w8) ∨ (a = w8 ∧ b = v)
    · right; right; left
      rcases hC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ <;> simp [List.count_cons, a1, a2, a3, a4, a5, b1, b2, b3, b4, c1, c2, c3, d1, d2, e1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm a5, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm b4, Ne.symm c1, Ne.symm c2, Ne.symm c3, Ne.symm d1, Ne.symm d2, Ne.symm e1] at k <;> exact ⟨by omega, by omega, by simp [a1, a2, a3, a4, a5, b1, b2, b3, b4, c1, c2, c3, d1, d2, e1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm a5, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm b4, Ne.symm c1, Ne.symm c2, Ne.symm c3, Ne.symm d1, Ne.symm d2, Ne.symm e1]⟩
    right; right; right
    refine ⟨?_, hA⟩
    have ho : List.count (a, b) [(u, v), (w5, w6), (u, v), (w7, w8), (v, u), (w6, w5), (v, u), (w8, w7)] = 0 := by
      refine List.count_eq_zero.2 ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        first | (apply hA; simp; done) | (apply hB; simp; done)
    have hn : List.count (a, b) [(u, w5), (w5, u), (u, w7), (w7, u), (v, w6), (w6, v), (v, w8), (w8, v)] = 0 := by
      refine List.count_eq_zero.2 ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        first | (apply hA; simp; done) | (apply hB; simp; done) | (apply hC; simp; done)
    rw [ho, hn] at k
    omega
  refine ⟨hπ', fun a => ?_, fun a b => ?_, fun a b => ?_⟩
  · rcases hcase a a with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, -, hne⟩ | ⟨heq, -⟩
    · exact h0
    · exact h0
    · exact absurd rfl hne
    · rw [heq]; exact hm0 a
  · rcases hcase a b with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h1, -, -⟩ | ⟨heq, -⟩
    · omega
    · omega
    · omega
    · rw [heq]; exact hm a b
  · rcases hcase a b with ⟨h0, hA⟩ | ⟨h0, h1⟩ | ⟨h1, h0, -⟩ | ⟨heq, hA⟩
    · rw [h0]; simp only [OfNat.zero_ne_ofNat, false_iff, not_and, not_not]; exact fun _ => hA
    · rw [h0, h1]; simp
    · rw [h1, h0]; simp
    · rw [heq]; exact ⟨fun h => ⟨h, hA⟩, fun h => h.1⟩

/-- Removing exactly one double. -/
theorem doubles_succ {π π' : D.Pairing} (hπ : π ∈ D.pairings) {u v : Fin n} (huv : u ≠ v)
    (h2 : D.mult π u v = 2)
    (hiff : ∀ a b, D.mult π' a b = 2 ↔ D.mult π a b = 2 ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u))) :
    D.doubles π' + 1 = D.doubles π := by
  classical
  -- the double `{u, v}` in increasing order
  obtain ⟨a₀, b₀, hab₀, h2₀, hiff₀⟩ : ∃ a₀ b₀ : Fin n, a₀ < b₀ ∧ D.mult π a₀ b₀ = 2 ∧
      ∀ a b, D.mult π' a b = 2 ↔ D.mult π a b = 2 ∧ ¬((a = a₀ ∧ b = b₀) ∨ (a = b₀ ∧ b = a₀)) := by
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact ⟨u, v, hlt, h2, hiff⟩
    · refine ⟨v, u, hgt, by rw [mult_symm hπ]; exact h2, fun a b => ?_⟩
      rw [hiff]; tauto
  unfold doubles
  have hS : Finset.univ.filter (fun uv : Fin n × Fin n => uv.1 < uv.2 ∧ D.mult π uv.1 uv.2 = 2) =
      insert (a₀, b₀) (Finset.univ.filter fun uv : Fin n × Fin n => uv.1 < uv.2 ∧ D.mult π' uv.1 uv.2 = 2) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.mk.injEq, hiff₀]
    constructor
    · rintro ⟨hab, h⟩
      by_cases he : a = a₀ ∧ b = b₀
      · exact Or.inl he
      · right
        refine ⟨hab, h, ?_⟩
        rintro (h' | ⟨rfl, rfl⟩)
        · exact he h'
        · exact absurd (hab.trans hab₀) (lt_irrefl _)
    · rintro (⟨rfl, rfl⟩ | ⟨hab, h, -⟩)
      · exact ⟨hab₀, h2₀⟩
      · exact ⟨hab, h⟩
  rw [hS, Finset.card_insert_of_notMem]
  simp [hiff₀]

set_option linter.unusedSimpArgs false in
/-- **The l-switching** (III.1) removes the loop at `v` and changes no other multiplicity beyond `≤ 1`. -/
theorem lmove_spec {π : D.Pairing} (hπ : π ∈ D.pairings) {z : D.LSlot} (hz : z ∈ D.lslots π) (hv : D.lvalid π z) :
    let π' := D.repair π [(z.1, z.2.1), (π z.1, z.2.2), (π z.2.1, π z.2.2)]
    π' ∈ D.pairings ∧ D.mult π' (D.owner z.1) (D.owner z.1) + 2 = D.mult π (D.owner z.1) (D.owner z.1) ∧
      (∀ a, a ≠ D.owner z.1 → D.mult π' a a = D.mult π a a) ∧
      ∀ a b, a ≠ b → ((D.mult π' a b ≤ 1 ∧ D.mult π a b ≤ 1) ∨ D.mult π' a b = D.mult π a b) := by
  classical
  obtain ⟨p1, p3, p5⟩ := z
  dsimp only
  simp only [lslots, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  simp only [lvalid] at hv
  obtain ⟨hnd, h34, h56, h13, h15, h46⟩ := hv
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hinv := fun p => (mem_pairings.1 hπ p).1
  have hfix := fun p => (mem_pairings.1 hπ p).2
  have i1 := hinv p1
  have i3 := hinv p3
  have i5 := hinv p5
  have f1 := hfix p1
  set l : List (Fin D.M × Fin D.M) := [(p1, p3), (π p1, p5), (π p3, π p5)] with hl_def
  have hpts : pairPoints l = [p1, p3, π p1, p5, π p3, π p5] := by
    simp [l, pairPoints]
  have hnodup : (pairPoints l).Nodup := by
    rw [hpts]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    grind
  have hcl : ∀ p ∈ pairPoints l, π p ∈ pairPoints l := by
    rw [hpts]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [i1, i3, i5]
  have hπ' : D.repair π l ∈ D.pairings := repair_mem_pairings hπ l hnodup hcl
  have key := fun a b => mult_repair (σ := π) l hnodup a b
  rw [hpts] at key
  simp only [l, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.append_nil, i1, i3, i5, ← hz] at key
  have hsym := mult_symm hπ
  have h43 : D.mult π (D.owner (π p3)) (D.owner p3) = 1 := by rw [hsym]; exact h34
  have h65 : D.mult π (D.owner (π p5)) (D.owner p5) = 1 := by rw [hsym]; exact h56
  have h31 : D.mult π (D.owner p3) (D.owner p1) = 0 := by rw [hsym]; exact h13
  have h51 : D.mult π (D.owner p5) (D.owner p1) = 0 := by rw [hsym]; exact h15
  have h64 : D.mult π (D.owner (π p5)) (D.owner (π p3)) = 0 := by rw [hsym]; exact h46
  generalize D.repair π l = π' at *
  generalize D.owner p1 = v at *
  generalize D.owner p3 = w3 at *
  generalize D.owner (π p3) = w4 at *
  generalize D.owner p5 = w5 at *
  generalize D.owner (π p5) = w6 at *
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2⟩, d1, -⟩ := hnd
  refine ⟨hπ', ?_, fun a ha => ?_, fun a b hab => ?_⟩
  · have k := key v v
    simp [List.count_cons, a1, a2, a3, a4, b1, b2, b3, c1, c2, d1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm c1, Ne.symm c2, Ne.symm d1] at k
    omega
  · have k := key a a
    have ho : List.count (a, a) [(v, w3), (w3, v), (v, w5), (w5, v), (w4, w6), (w6, w4)] = 0 := by
      refine List.count_eq_zero.2 ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> simp_all
    have hn : List.count (a, a) [(v, v), (w3, w4), (v, v), (w5, w6), (w4, w3), (w6, w5)] = 0 := by
      refine List.count_eq_zero.2 ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> simp_all
    rw [ho, hn] at k
    omega
  · have k := key a b
    by_cases hB : (a = w3 ∧ b = w4) ∨ (a = w4 ∧ b = w3) ∨ (a = w5 ∧ b = w6) ∨ (a = w6 ∧ b = w5)
    · left
      rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [List.count_cons, a1, a2, a3, a4, b1, b2, b3, c1, c2, d1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm c1, Ne.symm c2, Ne.symm d1] at k <;> exact ⟨by omega, by omega⟩
    by_cases hC : (a = v ∧ b = w3) ∨ (a = w3 ∧ b = v) ∨ (a = v ∧ b = w5) ∨ (a = w5 ∧ b = v) ∨
        (a = w4 ∧ b = w6) ∨ (a = w6 ∧ b = w4)
    · left
      rcases hC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [List.count_cons, a1, a2, a3, a4, b1, b2, b3, c1, c2, d1, Ne.symm a1, Ne.symm a2, Ne.symm a3, Ne.symm a4, Ne.symm b1, Ne.symm b2, Ne.symm b3, Ne.symm c1, Ne.symm c2, Ne.symm d1] at k <;> exact ⟨by omega, by omega⟩
    right
    have ho : List.count (a, b) [(v, w3), (w3, v), (v, w5), (w5, v), (w4, w6), (w6, w4)] = 0 := by
      refine List.count_eq_zero.2 ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        apply hC <;> simp
    have hn : List.count (a, b) [(v, v), (w3, w4), (v, v), (w5, w6), (w4, w3), (w6, w5)] = 0 := by
      refine List.count_eq_zero.2 ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        first | exact hab rfl | (apply hB; simp; done)
    rw [ho, hn] at k
    omega


variable (D)

/-! ### The hypotheses of Lemma CPROB for FB and FB′ -/

theorem fb_init : ∀ t, D.fbSystem.initial t = true → t ∈ D.fbSystem.strata := by
  intro t ht
  cases t with
  | none => simp [fbSystem] at ht
  | some j =>
    simp only [fbSystem, decide_eq_true_eq] at ht
    simpa [fbSystem] using ht

theorem fbp_init : ∀ t, D.fbpSystem.initial t = true → t ∈ D.fbpSystem.strata := by
  intro t ht
  rcases t with _ | ⟨l, j⟩
  · simp [fbpSystem] at ht
  · simp only [fbpSystem, decide_eq_true_eq] at ht
    simpa [fbpSystem] using ht

variable {D} in
/-- **d-slot count**: `4jM²` (the labelled doubles, then two free oriented pairs). -/
theorem card_dslots {π : D.Pairing} (hπ : π ∈ D.pairings) : (D.dslots π).card = 4 * D.doubles π * D.M ^ 2 := by
  classical
  -- the slot condition only involves `(p₁, p₃)`
  set Q : Fin D.M → Prop := fun p => D.owner p ≠ D.owner (π p) ∧ D.mult π (D.owner p) (D.owner (π p)) = 2
  set P : Fin D.M × Fin D.M → Prop := fun ab => ab.1 ≠ ab.2 ∧ D.owner ab.1 = D.owner ab.2 ∧
    D.owner (π ab.1) = D.owner (π ab.2) ∧ Q ab.1
  have hprod : D.dslots π = ((Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin D.M × Fin D.M))).map
      (Equiv.prodAssoc _ _ _).toEmbedding := by
    ext ⟨a, b, c, d⟩
    simp [dslots, P, Q, Equiv.prodAssoc]
  have hP : (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.card_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hq : Q a
    · rw [if_pos hq]
      conv_rhs => rw [← card_partner_in_double π a hq.2, Finset.card_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [P]
      by_cases hb : a ≠ b ∧ D.owner a = D.owner b ∧ D.owner (π a) = D.owner (π b)
      · rw [if_pos ⟨hb.1, hb.2.1, hb.2.2, hq⟩, if_pos hb]
      · rw [if_neg (fun h => hb ⟨h.1, h.2.1, h.2.2.1⟩), if_neg hb]
    · rw [if_neg hq]
      exact Finset.sum_eq_zero fun b _ => if_neg (fun h => hq h.2.2.2)
  have hcount : (D.dslots π).card = (Finset.univ.filter Q).card * D.M ^ 2 := by
    rw [hprod, Finset.card_map, Finset.card_product, hP, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      pow_two]
  rw [hcount, card_double_points hπ]

variable {D} in
/-- **l-slot count**: `2ℓM²` (the oriented loops, then two free oriented pairs). -/
theorem card_lslots {π : D.Pairing} (hπ : π ∈ D.pairings) : (D.lslots π).card = 2 * D.loops π * D.M ^ 2 := by
  classical
  have hprod : D.lslots π = ((Finset.univ.filter fun p => D.owner p = D.owner (π p)) ×ˢ
      (Finset.univ : Finset (Fin D.M × Fin D.M))) := by
    ext ⟨a, b, c⟩; simp [lslots]
  have hloops : (Finset.univ.filter fun p => D.owner p = D.owner (π p)).card = 2 * D.loops π := by
    obtain ⟨k, hk⟩ := even_loopPoints hπ
    unfold loops; omega
  rw [hprod, Finset.card_product, hloops, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, pow_two]

/-- **Slot counts of FB** (III.1): a pairing with `j ≥ 1` doubles (no loops, multiplicity ≤ 2) has `4jM²` d-slots. -/
theorem fb_slots : ∀ x ∈ D.fbSystem.states, D.fbSystem.stratum x ∈ D.fbSystem.strata →
    D.fbSystem.final (D.fbSystem.stratum x) = false →
    (D.fbSystem.slots x).card = D.fbSystem.fbar (D.fbSystem.stratum x) := by
  classical
  intro π hπ hin _
  have hst : D.fbSystem.stratum π = some (D.doubles π) := by
    simp only [fbSystem] at hin ⊢
    split_ifs at hin ⊢ with hc
    · rfl
    · simp at hin
  show (D.dslots π).card = D.fbSystem.fbar (D.fbSystem.stratum π)
  rw [card_dslots hπ, hst]
  simp [fbSystem]

/-- **d-switchings move down one stratum** (III.1). -/
theorem fb_move : ∀ x ∈ D.fbSystem.states, D.fbSystem.stratum x ∈ D.fbSystem.strata →
    D.fbSystem.final (D.fbSystem.stratum x) = false →
    ∀ z ∈ D.fbSystem.slots x, ∀ x', D.fbSystem.move x z = some x' →
      x' ∈ D.fbSystem.states ∧ D.fbSystem.stratum x' ∈ D.fbSystem.strata ∧
        D.fbSystem.rank (D.fbSystem.stratum x') < D.fbSystem.rank (D.fbSystem.stratum x) := by
  classical
  intro π hπ hin hnf z hz π' hmove
  change π ∈ D.pairings at hπ
  change z ∈ D.dslots π at hz
  change D.dmove π z = some π' at hmove
  have hst : D.loops π = 0 ∧ ∀ u w, D.mult π u w ≤ 2 := by
    by_contra hc
    simp [fbSystem, hc] at hin
  have hsπ : D.fbSystem.stratum π = some (D.doubles π) := by simp [fbSystem, hst]
  rw [hsπ] at hin hnf ⊢
  have hJ : D.doubles π ≤ D.capJ := by
    simp [fbSystem] at hin; omega
  have hd0 : D.doubles π ≠ 0 := by simpa [fbSystem] using hnf
  unfold dmove at hmove
  split_ifs at hmove with hv
  obtain rfl := Option.some.inj hmove
  obtain ⟨hπ', hm0', hm', hiff⟩ := dmove_spec hπ hst.1 hst.2 hz hv
  have hz' := hz
  simp only [dslots, Finset.mem_filter, Finset.mem_univ, true_and] at hz'
  have hdd := doubles_succ hπ hz'.2.2.2.1 hz'.2.2.2.2 hiff
  have hsπ' : D.fbSystem.stratum (D.repair π [(z.1, z.2.2.1), (z.2.1, z.2.2.2), (π z.1, π z.2.2.1),
      (π z.2.1, π z.2.2.2)]) = some (D.doubles (D.repair π [(z.1, z.2.2.1), (z.2.1, z.2.2.2), (π z.1, π z.2.2.1),
      (π z.2.1, π z.2.2.2)])) := by
    simp [fbSystem, loops_eq_zero_of hm0', hm']
  refine ⟨hπ', ?_, ?_⟩
  · rw [hsπ']; simp [fbSystem]; omega
  · rw [hsπ']; simp [fbSystem]; omega

/-- **Lemma FB-B** (III.1): `b̲_D(j′)` is a lower bound on the number of d-switchings landing on a pairing with `j′`
doubles. -/
theorem fb_blo : ∀ x' ∈ D.fbSystem.states, D.fbSystem.stratum x' ∈ D.fbSystem.strata →
    ∀ t ∈ D.fbSystem.strata, D.fbSystem.final t = false →
      D.fbSystem.blo t (D.fbSystem.stratum x') ≤ D.fbSystem.bcount t x' := by
  sorry

/-- **Slot counts of FB′** (III.1): `2ℓM²` l-slots while there are loops, then `4jM²` d-slots. -/
theorem fbp_slots : ∀ x ∈ D.fbpSystem.states, D.fbpSystem.stratum x ∈ D.fbpSystem.strata →
    D.fbpSystem.final (D.fbpSystem.stratum x) = false →
    (D.fbpSystem.slots x).card = D.fbpSystem.fbar (D.fbpSystem.stratum x) := by
  classical
  intro π hπ hin _
  have hst : D.fbpSystem.stratum π = some (D.loops π, D.doubles π) := by
    simp only [fbpSystem] at hin ⊢
    split_ifs at hin ⊢ with hc
    · rfl
    · simp at hin
  show (if 0 < D.loops π then (D.lslots π).map Function.Embedding.inl
    else (D.dslots π).map Function.Embedding.inr).card = D.fbpSystem.fbar (D.fbpSystem.stratum π)
  rw [hst]
  by_cases hl : 0 < D.loops π
  · simp [fbpSystem, hl, card_lslots hπ]
  · simp [fbpSystem, hl, card_dslots hπ]

/-- **l- and d-switchings move down one stratum** (III.1). -/
theorem fbp_move : ∀ x ∈ D.fbpSystem.states, D.fbpSystem.stratum x ∈ D.fbpSystem.strata →
    D.fbpSystem.final (D.fbpSystem.stratum x) = false →
    ∀ z ∈ D.fbpSystem.slots x, ∀ x', D.fbpSystem.move x z = some x' →
      x' ∈ D.fbpSystem.states ∧ D.fbpSystem.stratum x' ∈ D.fbpSystem.strata ∧
        D.fbpSystem.rank (D.fbpSystem.stratum x') < D.fbpSystem.rank (D.fbpSystem.stratum x) := by
  classical
  intro π hπ hin hnf z hz π' hmove
  change π ∈ D.pairings at hπ
  have hst : (∀ u, D.mult π u u ≤ 2) ∧ (∀ u w, u ≠ w → D.mult π u w ≤ 2) := by
    by_contra hc
    simp [fbpSystem, hc] at hin
  have hsπ : D.fbpSystem.stratum π = some (D.loops π, D.doubles π) := by
    simp only [fbpSystem]; rw [if_pos hst]
  rw [hsπ] at hin hnf ⊢
  have hLJ : D.loops π ≤ D.capL ∧ D.doubles π ≤ D.capJ := by
    simp [fbpSystem] at hin; omega
  change z ∈ (if 0 < D.loops π then (D.lslots π).map Function.Embedding.inl
    else (D.dslots π).map Function.Embedding.inr) at hz
  by_cases hl : 0 < D.loops π
  · rw [if_pos hl] at hz
    obtain ⟨z', hz', rfl⟩ := Finset.mem_map.1 hz
    change D.lmove π z' = some π' at hmove
    unfold lmove at hmove
    split_ifs at hmove with hv
    obtain rfl := Option.some.inj hmove
    obtain ⟨hπ', hvv, hdiag, hoff⟩ := lmove_spec hπ hz' hv
    generalize D.repair π _ = π' at hπ' hvv hdiag hoff ⊢
    have hst' : (∀ u, D.mult π' u u ≤ 2) ∧ (∀ u w, u ≠ w → D.mult π' u w ≤ 2) := by
      refine ⟨fun u => ?_, fun u w huw => ?_⟩
      · by_cases hu : u = D.owner z'.1
        · subst hu; have := hst.1 (D.owner z'.1); omega
        · rw [hdiag u hu]; exact hst.1 u
      · rcases hoff u w huw with h | h
        · omega
        · rw [h]; exact hst.2 u w huw
    have hloops : D.loops π' + 1 = D.loops π := by
      unfold loops
      rw [card_loopPoints, card_loopPoints,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (D.owner z'.1)),
        ← Finset.add_sum_erase _ (fun u => D.mult π u u) (Finset.mem_univ (D.owner z'.1)),
        Finset.sum_congr rfl fun u hu => hdiag u (Finset.ne_of_mem_erase hu), ← hvv]
      omega
    have hdoub : D.doubles π' = D.doubles π := by
      unfold doubles
      congr 1
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
      intro hab
      rcases hoff a b (ne_of_lt hab) with h | h
      · constructor <;> intro h' <;> omega
      · rw [h]
    have hsπ' : D.fbpSystem.stratum π' = some (D.loops π', D.doubles π') := by
      simp only [fbpSystem]; rw [if_pos hst']
    refine ⟨hπ', ?_, ?_⟩
    · rw [hsπ']; simp [fbpSystem]; omega
    · rw [hsπ']; simp [fbpSystem]; omega
  · rw [if_neg hl] at hz
    have hl0 : D.loops π = 0 := by omega
    obtain ⟨z', hz', rfl⟩ := Finset.mem_map.1 hz
    change D.dmove π z' = some π' at hmove
    unfold dmove at hmove
    split_ifs at hmove with hv
    obtain rfl := Option.some.inj hmove
    have hm : ∀ a b, D.mult π a b ≤ 2 := fun a b => by
      by_cases hab : a = b
      · subst hab; exact hst.1 a
      · exact hst.2 a b hab
    obtain ⟨hπ', hm0', hm', hiff⟩ := dmove_spec hπ hl0 hm hz' hv
    have hz'' := hz'
    simp only [dslots, Finset.mem_filter, Finset.mem_univ, true_and] at hz''
    have hdd := doubles_succ hπ hz''.2.2.2.1 hz''.2.2.2.2 hiff
    generalize D.repair π _ = π' at hπ' hm0' hm' hiff hdd ⊢
    have hsπ' : D.fbpSystem.stratum π' = some (D.loops π', D.doubles π') := by
      simp only [fbpSystem]; rw [if_pos ⟨fun u => hm' u u, fun u w _ => hm' u w⟩]
    rw [loops_eq_zero_of hm0'] at hsπ'
    refine ⟨hπ', ?_, ?_⟩
    · rw [hsπ']; simp [fbpSystem]; omega
    · rw [hsπ']; simp [fbpSystem]; omega

/-- **Lemmas FB-L and FB-B** (III.1) for FB′'s inverse counts. -/
theorem fbp_blo : ∀ x' ∈ D.fbpSystem.states, D.fbpSystem.stratum x' ∈ D.fbpSystem.strata →
    ∀ t ∈ D.fbpSystem.strata, D.fbpSystem.final t = false →
      D.fbpSystem.blo t (D.fbpSystem.stratum x') ≤ D.fbpSystem.bcount t x' := by
  sorry

/-! ### Simple pairings and graphs -/

/-- A pairing in FB's final stratum (no loops, no multiple pairs) gives a simple graph with degrees `y`. -/
theorem final_graphOf_mem : ∀ π ∈ D.pairings, D.fbSystem.stratum π = some 0 → D.graphOf π ∈ D.graphs := by
  classical
  intro π hπ hs
  obtain ⟨hm0, hm1⟩ := simple_of_final hπ hs
  simp only [graphs, DegSeqGraphs, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun i j => ?_, fun i => by simp [graphOf], fun i j hi => ?_, fun i hi => ?_⟩
  · simp only [graphOf, ne_comm, mult_symm hπ i j]
  · have : D.mult π i j = 0 := Nat.le_zero.1 ((mult_le_card π i j).trans (D.card_pointsAt_of_not_mem hi).le)
    simp [graphOf, this]
  · -- the degree of `i` is the row sum of its 0/1 multiplicities
    have hrow := sum_mult π i
    rw [card_pointsAt, if_pos hi] at hrow
    rw [← hrow, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [graphOf, hm0]
    · have h1 := hm1 i j
      interval_cases hm : D.mult π i j <;> simp [graphOf, hij, hm]

section SimpleCount

variable {D}

/-! ### Counting the pairings of a simple graph -/

section LocalBijections

variable (D) in
/-- The points at `u`, as a type. -/
abbrev Pt (u : Fin n) := {p : Fin D.M // D.owner p = u}

/-- The neighbours of `u` in `H`, as a type. -/
abbrev Nb (H : Fin n → Fin n → Bool) (u : Fin n) := {v : Fin n // H u v = true}

variable {H : Fin n → Fin n → Bool}

/-- The neighbour that a family of local bijections assigns to a point. -/
def nbOf (σ : ∀ u, D.Pt u ≃ Nb H u) (p : Fin D.M) : Fin n := (σ (D.owner p) ⟨p, rfl⟩).1

theorem nbOf_eq (σ : ∀ u, D.Pt u ≃ Nb H u) {u : Fin n} (p : D.Pt u) : nbOf σ p.1 = (σ u p).1 := by
  obtain ⟨p, rfl⟩ := p; rfl

theorem nbOf_adj (σ : ∀ u, D.Pt u ≃ Nb H u) (p : Fin D.M) : H (D.owner p) (nbOf σ p) = true :=
  (σ (D.owner p) ⟨p, rfl⟩).2

theorem nbOf_inj (σ : ∀ u, D.Pt u ≃ Nb H u) {p q : Fin D.M} (ho : D.owner p = D.owner q)
    (hf : nbOf σ p = nbOf σ q) : p = q := by
  have h1 := nbOf_eq σ (⟨p, ho⟩ : D.Pt (D.owner q))
  have h2 := nbOf_eq σ (⟨q, rfl⟩ : D.Pt (D.owner q))
  have : σ (D.owner q) ⟨p, ho⟩ = σ (D.owner q) ⟨q, rfl⟩ := Subtype.ext (by rw [← h1, ← h2]; exact hf)
  exact congrArg Subtype.val ((σ (D.owner q)).injective this)

/-- The pairing of a family of local bijections: `p` at `u` is paired with the point at `σ_u(p)` that is sent to `u`. -/
def ofLocal (hsym : ∀ u v, H u v = H v u) (σ : ∀ u, D.Pt u ≃ Nb H u) : D.Pairing := fun p =>
  ((σ (nbOf σ p)).symm ⟨D.owner p, by rw [hsym]; exact nbOf_adj σ p⟩).1

theorem owner_ofLocal (hsym : ∀ u v, H u v = H v u) (σ : ∀ u, D.Pt u ≃ Nb H u) (p : Fin D.M) :
    D.owner (ofLocal hsym σ p) = nbOf σ p :=
  ((σ (nbOf σ p)).symm _).2

theorem nbOf_ofLocal (hsym : ∀ u v, H u v = H v u) (σ : ∀ u, D.Pt u ≃ Nb H u) (p : Fin D.M) :
    nbOf σ (ofLocal hsym σ p) = D.owner p := by
  have := nbOf_eq σ ((σ (nbOf σ p)).symm ⟨D.owner p, by rw [hsym]; exact nbOf_adj σ p⟩)
  rw [Equiv.apply_symm_apply] at this
  exact this

variable (hsym : ∀ u v, H u v = H v u) (hirr : ∀ u, H u u = false) (σ : ∀ u, D.Pt u ≃ Nb H u)
include hsym

include hirr in
theorem ofLocal_mem : ofLocal hsym σ ∈ D.pairings := by
  refine mem_pairings.2 fun p => ⟨?_, fun h => ?_⟩
  · refine nbOf_inj σ ?_ ?_
    · rw [owner_ofLocal, nbOf_ofLocal]
    · rw [nbOf_ofLocal, owner_ofLocal]
  · have h1 := owner_ofLocal hsym σ p
    have h2 := nbOf_adj σ p
    rw [h] at h1
    rw [← h1, hirr] at h2
    exact Bool.false_ne_true h2

theorem mult_ofLocal (a b : Fin n) :
    D.mult (ofLocal hsym σ) a b = if H a b = true then 1 else 0 := by
  classical
  unfold mult
  simp only [owner_ofLocal]
  split_ifs with hab
  · rw [Finset.card_eq_one]
    refine ⟨((σ a).symm ⟨b, hab⟩).1, ?_⟩
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hf⟩
      refine nbOf_inj σ ?_ ?_
      · rw [hq]; exact ((σ a).symm ⟨b, hab⟩).2.symm
      · rw [hf, nbOf_eq σ ((σ a).symm ⟨b, hab⟩), Equiv.apply_symm_apply]
    · rintro rfl
      refine ⟨((σ a).symm ⟨b, hab⟩).2, ?_⟩
      rw [nbOf_eq σ ((σ a).symm ⟨b, hab⟩), Equiv.apply_symm_apply]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro q - ⟨hq, hf⟩
    have := nbOf_adj σ q
    rw [hq, hf] at this
    exact hab this

include hirr in
theorem stratum_ofLocal : D.fbSystem.stratum (ofLocal hsym σ) = some 0 := by
  classical
  have hm : ∀ a b, D.mult (ofLocal hsym σ) a b ≤ 1 := fun a b => by
    rw [mult_ofLocal hsym]; split_ifs <;> omega
  have hl : D.loops (ofLocal hsym σ) = 0 :=
    loops_eq_zero_of fun u => by rw [mult_ofLocal hsym, hirr]; simp
  have hd : D.doubles (ofLocal hsym σ) = 0 := by
    unfold doubles
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ - ⟨-, h⟩
    have := hm a b
    simp only at h
    omega
  simp only [fbSystem]
  rw [if_pos ⟨hl, fun a b => (hm a b).trans (by norm_num)⟩, hd]

include hirr in
theorem graphOf_ofLocal : D.graphOf (ofLocal hsym σ) = H := by
  classical
  funext a b
  unfold graphOf
  rw [mult_ofLocal hsym]
  by_cases hab : H a b = true
  · have hne : a ≠ b := by rintro rfl; rw [hirr] at hab; exact Bool.false_ne_true hab
    simp [hab, hne]
  · simp [hab]

omit hsym in
/-- In a simple pairing with graph `H`, each point is paired towards a neighbour. -/
theorem adj_of_simple {π : D.Pairing} (hπ : π ∈ D.pairings) (hs : D.fbSystem.stratum π = some 0)
    (hH : D.graphOf π = H) (p : Fin D.M) : H (D.owner p) (D.owner (π p)) = true := by
  classical
  obtain ⟨hm0, -⟩ := simple_of_final hπ hs
  rw [← hH]
  unfold graphOf
  have hpos : 0 < D.mult π (D.owner p) (D.owner (π p)) := Finset.card_pos.2 ⟨p, by simp⟩
  refine decide_eq_true ⟨fun h => ?_, hpos⟩
  rw [h, hm0] at hpos
  exact lt_irrefl _ hpos

omit hsym in
/-- In a simple pairing, the points at one vertex are paired towards distinct vertices. -/
theorem inj_of_simple {π : D.Pairing} (hπ : π ∈ D.pairings) (hs : D.fbSystem.stratum π = some 0)
    {p q : Fin D.M} (ho : D.owner p = D.owner q) (hw : D.owner (π p) = D.owner (π q)) : p = q := by
  classical
  by_contra hne
  obtain ⟨-, hm1⟩ := simple_of_final hπ hs
  have h2 : 2 ≤ D.mult π (D.owner p) (D.owner (π p)) := by
    unfold mult
    rw [← Finset.card_pair hne]
    refine Finset.card_le_card fun r hr => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp [ho, hw]
  have := hm1 (D.owner p) (D.owner (π p))
  omega

omit hsym in
theorem surj_of_simple {π : D.Pairing} (hH : D.graphOf π = H) {u v : Fin n} (huv : H u v = true) :
    ∃ p, D.owner p = u ∧ D.owner (π p) = v := by
  classical
  rw [← hH] at huv
  unfold graphOf at huv
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (of_decide_eq_true huv).2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact ⟨p, hp⟩

omit hsym in
/-- The local bijections of a simple pairing with graph `H`. -/
noncomputable def toLocal {π : D.Pairing} (hπ : π ∈ D.pairings) (hs : D.fbSystem.stratum π = some 0)
    (hH : D.graphOf π = H) : ∀ u, D.Pt u ≃ Nb H u := fun u =>
  Equiv.ofBijective (fun p => ⟨D.owner (π p.1), by have := adj_of_simple hπ hs hH p.1; rwa [p.2] at this⟩)
    ⟨fun p q h => Subtype.ext (inj_of_simple hπ hs (p.2.trans q.2.symm) (congrArg Subtype.val h)),
      fun v => by
        obtain ⟨p, hp, hv⟩ := surj_of_simple hH v.2
        exact ⟨⟨p, hp⟩, Subtype.ext hv⟩⟩

omit hsym in
theorem nbOf_toLocal {π : D.Pairing} (hπ : π ∈ D.pairings) (hs : D.fbSystem.stratum π = some 0)
    (hH : D.graphOf π = H) (p : Fin D.M) : nbOf (toLocal hπ hs hH) p = D.owner (π p) := rfl

end LocalBijections

section
variable {H : Fin n → Fin n → Bool}

/-- **Simple pairings with graph `H` ≃ families of local bijections** (points at `u` → neighbours of `u`). -/
noncomputable def simpleEquiv (hsym : ∀ u v, H u v = H v u) (hirr : ∀ u, H u u = false) :
    {π // π ∈ D.pairings.filter fun π => D.fbSystem.stratum π = some 0 ∧ D.graphOf π = H} ≃
      (∀ u, D.Pt u ≃ Nb H u) where
  toFun π := toLocal (Finset.mem_filter.1 π.2).1 (Finset.mem_filter.1 π.2).2.1 (Finset.mem_filter.1 π.2).2.2
  invFun σ := ⟨ofLocal hsym σ, Finset.mem_filter.2 ⟨ofLocal_mem hsym hirr σ, stratum_ofLocal hsym hirr σ,
    graphOf_ofLocal hsym hirr σ⟩⟩
  left_inv π := by
    obtain ⟨π, hmem⟩ := π
    obtain ⟨hπ, hs, hH⟩ := Finset.mem_filter.1 hmem
    refine Subtype.ext (funext fun p => ?_)
    have hinv := (mem_pairings.1 hπ p).1
    refine inj_of_simple hπ hs ?_ ?_
    · show D.owner (ofLocal hsym (toLocal hπ hs hH) p) = D.owner (π p)
      rw [owner_ofLocal, nbOf_toLocal]
    · show D.owner (π (ofLocal hsym (toLocal hπ hs hH) p)) = D.owner (π (π p))
      rw [← nbOf_toLocal hπ hs hH, nbOf_ofLocal, hinv]
  right_inv σ := by
    funext u
    refine Equiv.ext fun p => Subtype.ext ?_
    show D.owner (ofLocal hsym σ p.1) = (σ u p).1
    rw [owner_ofLocal, nbOf_eq]

end

theorem card_Pt (u : Fin n) : Fintype.card (D.Pt u) = (D.pointsAt u).card := by
  rw [Fintype.card_subtype]
  congr 1

end SimpleCount

/-- **Each simple graph comes from `Π y_j!` pairings** (the points at each vertex can be matched to its neighbours in
`y_j!` ways). -/
theorem card_final_graphOf : ∀ H ∈ D.graphs,
    (D.pairings.filter fun π => D.fbSystem.stratum π = some 0 ∧ D.graphOf π = H).card = ∏ j ∈ D.R, (D.y j).factorial := by
  classical
  intro H hH
  simp only [graphs, DegSeqGraphs, Finset.mem_filter, Finset.mem_univ, true_and] at hH
  obtain ⟨hsym, hirr, hout, hdeg⟩ := hH
  rw [← Fintype.card_coe, Fintype.card_congr (simpleEquiv hsym hirr), Fintype.card_pi]
  have hcard : ∀ u, Fintype.card (D.Pt u) = Fintype.card (Nb H u) := fun u => by
    rw [card_Pt, D.card_pointsAt, Fintype.card_subtype]
    by_cases hu : u ∈ D.R
    · rw [if_pos hu, hdeg u hu]
    · have h2 : (Finset.univ.filter fun v => H u v = true) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun v _ => by rw [hout u v hu]; exact Bool.false_ne_true
      rw [if_neg hu, h2, Finset.card_empty]
  have hfac : ∀ u, Fintype.card (D.Pt u ≃ Nb H u) = if u ∈ D.R then (D.y u).factorial else 1 := fun u => by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (hcard u)), card_Pt, D.card_pointsAt]
    split_ifs <;> rfl
  rw [Finset.prod_congr rfl fun u _ => hfac u, Finset.prod_ite_mem, Finset.univ_inter]

/-- FB and FB′ have the same final pairings (the simple ones). -/
theorem fbp_final_iff : ∀ π ∈ D.pairings, D.fbpSystem.stratum π = some (0, 0) ↔ D.fbSystem.stratum π = some 0 := by
  classical
  intro π hπ
  simp only [fbpSystem, fbSystem]
  constructor
  · intro h
    split_ifs at h with h1
    obtain ⟨hl, hd⟩ := Prod.mk.inj (Option.some.inj h)
    have hall : ∀ u w, D.mult π u w ≤ 2 := fun u w => by
      by_cases huw : u = w
      · rw [huw]; exact h1.1 w
      · exact h1.2 u w huw
    rw [if_pos ⟨hl, hall⟩, hd]
  · intro h
    split_ifs at h with h1
    have hd : D.doubles π = 0 := Option.some.inj h
    rw [if_pos ⟨fun u => h1.2 u u, fun u w _ => h1.2 u w⟩, h1.1, hd]

end DegSeq

end RegularSampling
