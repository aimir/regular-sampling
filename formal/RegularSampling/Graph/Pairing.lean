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
  sorry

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
  sorry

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

/-- **Each simple graph comes from `Π y_j!` pairings** (the points at each vertex can be matched to its neighbours in
`y_j!` ways). -/
theorem card_final_graphOf : ∀ H ∈ D.graphs,
    (D.pairings.filter fun π => D.fbSystem.stratum π = some 0 ∧ D.graphOf π = H).card = ∏ j ∈ D.R, (D.y j).factorial := by
  sorry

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
