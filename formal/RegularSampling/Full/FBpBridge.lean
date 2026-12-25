/-
  M5, switching samplers (FB′): FB′'s law against the machine.
  * FB′'s stratum from the stratum counts (`fbp_strat_iff`);
  * uniform choices over an embedded slot set (`bind_uniform_map`): the same law and cost as over the set itself;
  * on a loop-free pairing FB′'s switching body has FB's law and cost (`fbp_body_loopfree`), so FB's step program
    serves FB′'s d-phase.
-/
import RegularSampling.Full.FBpScan
import RegularSampling.Full.FBStepFull

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-! ### Laws and costs -/

section Same

variable {α β γ : Type}

/-- Two programs with the same law and the same cost at every size exponent. -/
def RSame (r₁ r₂ : Rand γ) : Prop := (∀ y, r₁.dist y = r₂.dist y) ∧ ∀ e, r₁.cost e = r₂.cost e

theorem RSame.refl (r : Rand γ) : RSame r r := ⟨fun _ => rfl, fun _ => rfl⟩

theorem RSame.trans {r₁ r₂ r₃ : Rand γ} (h₁ : RSame r₁ r₂) (h₂ : RSame r₂ r₃) : RSame r₁ r₃ :=
  ⟨fun y => (h₁.1 y).trans (h₂.1 y), fun e => (h₁.2 e).trans (h₂.2 e)⟩

theorem RSame.bind {p : Rand α} {k₁ k₂ : α → Rand γ} (h : ∀ a, p.dist a ≠ 0 → RSame (k₁ a) (k₂ a)) :
    RSame (Rand.bind p k₁) (Rand.bind p k₂) := by
  refine ⟨fun y => ?_, fun e => ?_⟩
  · rw [dist_bind, dist_bind]
    refine tsum_congr fun a => ?_
    by_cases ha : p.dist a = 0
    · rw [ha, zero_mul, zero_mul]
    · rw [(h a ha).1 y]
  · rw [cost_bind, cost_bind]
    congr 1
    refine tsum_congr fun a => ?_
    by_cases ha : p.dist a = 0
    · rw [ha, zero_mul, zero_mul]
    · rw [(h a ha).2 e]

theorem Impl.congr_q {α β : Type} {e : ℕ} {p : Rand α} {q q' : Rand β} {F : β → α} {K : ℝ≥0∞}
    (h : Impl p q F K e) (hs : RSame q q') : Impl p q' F K e := by
  refine ⟨fun G => ?_, ?_⟩
  · rw [h.1 G]; simp_rw [hs.1]
  · rw [← hs.2 e]; exact h.2

/-- The uniform sampler's cost depends only on the size of the set. -/
theorem uniform_cost_congr (s : Finset α) (t : Finset β) (h : s.card = t.card) (e : ℕ) :
    (Rand.uniform s).cost e = (Rand.uniform t).cost e := by
  classical
  unfold Rand.uniform
  rw [Rand.cost_loop, Rand.cost_loop, Rand.cost_bind_work, Rand.cost_bind_work, Rand.cost_bits_map,
    Rand.cost_bits_map, Rand.dist_bind_work, Rand.dist_bind_work, Rand.dist_bits_map, Rand.dist_bits_map]
  have h1 : ∀ {δ : Type} (u : Finset δ), ((Finset.range (2 ^ (Nat.log2 u.card + 1))).filter fun x =>
      (if h : x < u.card then some (u.equivFin.symm ⟨x, h⟩).1 else none) = none).card =
      2 ^ (Nat.log2 u.card + 1) - u.card := fun u => by
    rw [← Rand.card_range_filter_not_lt]; congr 1; ext x; simp
  rw [h1, h1, h]

theorem uniform_map_tsum [DecidableEq α] [DecidableEq β] (s : Finset α) (f : α ↪ β) (hs : s.Nonempty)
    (G : β → ℝ≥0∞) :
    ∑' b, (Rand.uniform (s.map f)).dist b * G b = ∑' a, (Rand.uniform s).dist a * G (f a) := by
  have hs' : (s.map f).Nonempty := hs.map
  simp_rw [uniform_dist _ hs', uniform_dist _ hs, Finset.card_map]
  rw [tsum_eq_sum (s := s.map f) (fun b hb => by simp only [if_neg hb, zero_mul]),
    tsum_eq_sum (s := s) (fun a ha => by simp only [if_neg ha, zero_mul]), Finset.sum_map]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [if_pos (Finset.mem_map_of_mem f ha), if_pos ha]

/-- **A uniform choice over an embedded set** has the law and cost of the choice over the set. -/
theorem bind_uniform_map [DecidableEq α] [DecidableEq β] (s : Finset α) (f : α ↪ β) (hs : s.Nonempty)
    (k : β → Rand γ) :
    RSame (Rand.bind (Rand.uniform (s.map f)) k) (Rand.bind (Rand.uniform s) fun a => k (f a)) := by
  refine ⟨fun y => ?_, fun e => ?_⟩
  · rw [dist_bind, dist_bind]; exact uniform_map_tsum s f hs fun b => (k b).dist y
  · rw [cost_bind, cost_bind, uniform_cost_congr _ s (Finset.card_map f) e]
    congr 1; exact uniform_map_tsum s f hs fun b => (k b).cost e

end Same

/-! ### FB′'s strata -/

section Strata

variable {n : ℕ} (D : DegSeq n)

theorem mult_le_two_split (π : D.Pairing) :
    ((∀ u, D.mult π u u ≤ 2) ∧ (∀ u w, u ≠ w → D.mult π u w ≤ 2)) ↔ ∀ u w, D.mult π u w ≤ 2 := by
  constructor
  · rintro ⟨h1, h2⟩ u w
    by_cases h : u = w
    · subst h; exact h1 u
    · exact h2 u w h
  · intro h; exact ⟨fun u => h u u, fun u w _ => h u w⟩

/-- FB′'s stratum from the stratum counts. -/
theorem fbp_strat_iff (σ : D.Pairing) (L J : ℕ) :
    (LCo D.M (arr (D.M + 1) (D.pext σ) D.M) (arr (n + 1) D.ownN D.M) n / 2 = L ∧
      BADo D.M (arr (D.M + 1) (D.pext σ) D.M) (arr (n + 1) D.ownN D.M) n = 0 ∧
      DBLo D.M (arr (D.M + 1) (D.pext σ) D.M) (arr (n + 1) D.ownN D.M) n = J) ↔
      D.fbpSystem.stratum σ = some (L, J) := by
  rw [LCo_eq D σ, BADo_eq D σ, DBLo_eq D σ, DegSeq.fbp_stratum_iff, mult_le_two_split, DegSeq.mult_le_two_iff,
    DegSeq.loops_eq, DegSeq.doubles_eq]
  tauto

theorem fb_stratum_def (π : D.Pairing) :
    D.fbSystem.stratum π = if D.loops π = 0 ∧ ∀ u w, D.mult π u w ≤ 2 then some (D.doubles π) else none := rfl

/-- FB's stratum `j` is FB′'s stratum `(0, j)`. -/
theorem fb_fbp_stratum (σ : D.Pairing) (J : ℕ) :
    D.fbSystem.stratum σ = some J ↔ D.fbpSystem.stratum σ = some (0, J) := by
  rw [DegSeq.fbp_stratum_iff, mult_le_two_split, fb_stratum_def]
  split_ifs with h
  · simp only [Option.some.injEq]; tauto
  · simp only [reduceCtorEq, false_iff]; tauto

theorem loops_of_fbp {σ : D.Pairing} {l j : ℕ} (h : D.fbpSystem.stratum σ = some (l, j)) : D.loops σ = l :=
  (DegSeq.fbp_stratum_iff.1 h).2.1

/-- FB′'s `b̲` out of a loop-free stratum is FB's. -/
theorem fbp_blo_loopfree (J : ℕ) (x' : D.Pairing) :
    D.fbpSystem.blo (some (0, J)) (D.fbpSystem.stratum x') = D.fbSystem.blo (some J) (D.fbSystem.stratum x') := by
  rcases h : D.fbSystem.stratum x' with _ | j'
  · rcases h' : D.fbpSystem.stratum x' with _ | ⟨l', j'⟩
    · rfl
    · have hl : l' ≠ 0 := by
        rintro rfl
        rw [← fb_fbp_stratum] at h'
        rw [h] at h'; exact absurd h' (by simp)
      show (if 0 < 0 ∧ l' + 1 = 0 ∧ j' = J then D.bloL l' J else if 0 = 0 ∧ l' = 0 ∧ j' + 1 = J then D.bloD j' else 0) = 0
      simp [hl]
  · rw [(fb_fbp_stratum D x' j').1 h]
    show (if 0 < 0 ∧ 0 + 1 = 0 ∧ j' = J then D.bloL 0 J else if 0 = 0 ∧ 0 = 0 ∧ j' + 1 = J then D.bloD j' else 0) =
      (if j' + 1 = J then D.bloD j' else 0)
    simp

open Classical in
/-- FB′'s `b` into a loop-free stratum is FB's. -/
theorem fbp_bcount_loopfree {π' : D.Pairing} (hπ' : π' ∈ D.pairings) (J : ℕ) :
    D.fbpSystem.bcount (some (0, J)) π' = D.fbSystem.bcount (some J) π' := by
  rw [DegSeq.fbp_bcount_eq D hπ', DegSeq.fb_bcount_eq D hπ']
  have h0 : ((Finset.univ : Finset D.LSlot).filter (D.LInvOK (some (0, J)) π')).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro q - ⟨-, hst, hl, -⟩
    rw [loops_of_fbp D hst] at hl; exact lt_irrefl 0 hl
  rw [h0, zero_add]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, DegSeq.DInvOKp, DegSeq.DInvOK]
  rw [fb_fbp_stratum]
  constructor
  · rintro ⟨h1, h2, -, h4, h5⟩; exact ⟨h1, h2, h4, h5⟩
  · rintro ⟨h1, h2, h4, h5⟩; exact ⟨h1, h2, loops_of_fbp D h2, h4, h5⟩

/-- **On a loop-free pairing FB′'s switching body is FB's** (same law, same cost). -/
theorem fbp_body_loopfree {π : D.Pairing} (hπ : π ∈ D.pairings) {J : ℕ} (hst : D.fbSystem.stratum π = some J) :
    RSame (D.fbpSystem.body π) (D.fbSystem.body π) := by
  classical
  have hst' : D.fbpSystem.stratum π = some (0, J) := (fb_fbp_stratum D π J).1 hst
  have hsl : D.fbpSystem.slots π = (D.dslots π).map Function.Embedding.inr := DegSeq.fbp_slots_d hst'
  unfold SwitchSystem.body
  have hsl' : D.fbSystem.slots π = D.dslots π := rfl
  rw [hst', hst, hsl, hsl']
  have hfin : D.fbpSystem.final (some (0, J)) = D.fbSystem.final (some J) := by
    show decide ((some (0, J) : Option (ℕ × ℕ)) = some (0, 0)) = decide ((some J : Option ℕ) = some 0)
    simp
  rw [hfin]
  by_cases hF : D.fbSystem.final (some J) = true
  · rw [if_pos hF, if_pos hF]; exact RSame.refl _
  · rw [if_neg hF, if_neg hF]
    by_cases hN : (D.dslots π).Nonempty
    · rw [if_pos (Finset.map_nonempty.2 hN), if_pos hN]
      refine RSame.bind fun _ _ => ?_
      refine (bind_uniform_map _ _ hN _).trans (RSame.bind fun a ha => ?_)
      have haS : a ∈ D.dslots π := by
        rw [uniform_dist _ hN] at ha; by_contra h; exact ha (by simp [h])
      have hmv : D.fbpSystem.move π (Function.Embedding.inr a) = D.fbSystem.move π a := rfl
      rw [hmv]
      rcases hm : D.fbSystem.move π a with _ | x'
      · exact RSame.refl _
      · have hx' : x' ∈ D.pairings := by
          have hm' : D.dmove π a = some x' := hm
          unfold DegSeq.dmove at hm'
          split_ifs at hm' with hval
          obtain rfl := Option.some.inj hm'
          exact repair_dList_mem D hπ (nodup_of_valid D hπ haS hval)
        dsimp only
        rw [fbp_blo_loopfree, fbp_bcount_loopfree D hx']
        exact RSame.refl _
    · rw [if_neg (by rwa [Finset.map_nonempty]), if_neg hN]; exact RSame.refl _

end Strata

/-! ### l-slot codes -/

section LCodes

variable {n : ℕ} (D : DegSeq n)

theorem M_pos_of_lslot (z : D.LSlot) : 0 < D.M := by have := z.1.2; omega

/-- The code of an l-slot (fourth digit zero). -/
def encL (z : D.LSlot) : ℕ := enc4 D.M z.1 z.2.1 z.2.2 0

theorem encL_lt (z : D.LSlot) : encL D z < D.M ^ 4 := enc4_lt z.1.2 z.2.1.2 z.2.2.2 (M_pos_of_lslot D z)

theorem dec_encL (z : D.LSlot) : dA D.M (encL D z) = z.1 ∧ dB D.M (encL D z) = z.2.1 ∧ dC D.M (encL D z) = z.2.2 ∧
    dD D.M (encL D z) = 0 := dec_enc4 z.1.2 z.2.1.2 z.2.2.2 (M_pos_of_lslot D z)

theorem encL_inj : Function.Injective (encL D) := by
  intro z z' h
  obtain ⟨a1, a2, a3, -⟩ := dec_encL D z
  obtain ⟨b1, b2, b3, -⟩ := dec_encL D z'
  rw [h] at a1 a2 a3
  exact Prod.ext (Fin.ext (a1.symm.trans b1)) (Prod.ext (Fin.ext (a2.symm.trans b2)) (Fin.ext (a3.symm.trans b3)))

/-- The l-slot of a code. -/
def decLS {t : ℕ} (ht : t < D.M ^ 4) : D.LSlot :=
  (⟨dA D.M t, (digits_lt ht).1⟩, ⟨dB D.M t, (digits_lt ht).2.1⟩, ⟨dC D.M t, (digits_lt ht).2.2.1⟩)

theorem encL_decLS {t : ℕ} (ht : t < D.M ^ 4) (h0 : dD D.M t = 0) : encL D (decLS D ht) = t := by
  have h := enc4_dec ht
  rw [h0] at h
  exact h

/-- **Counting l-codes** is counting l-slots. -/
theorem count_codesL (P : D.LSlot → Prop) [DecidablePred P] (pr : ℕ → Bool) (hpr : ∀ z, pr (encL D z) = decide (P z))
    (h0 : ∀ t < D.M ^ 4, dD D.M t ≠ 0 → pr t = false) :
    Nat.count (fun t => pr t = true) (D.M ^ 4) = (Finset.univ.filter P).card := by
  rw [Nat.count_eq_card_filter_range]
  symm
  refine Finset.card_bij (fun z _ => encL D z) (fun z hz => ?_) (fun z _ z' _ h => encL_inj D h) (fun t ht => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨encL_lt D z, by rw [hpr]; simpa using hz⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at ht
    have hd : dD D.M t = 0 := by
      by_contra h
      have := h0 t ht.1 h
      rw [this] at ht
      exact absurd ht.2 (by simp)
    refine ⟨decLS D ht.1, ?_, encL_decLS D ht.1 hd⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := ht.2
    rw [← encL_decLS D ht.1 hd, hpr] at this
    simpa using this

/-- **Selecting** the code of an l-slot by its rank. -/
theorem scSel_countL (pr : ℕ → Bool) (z : D.LSlot) (hz : pr (encL D z) = true) :
    scSel pr (Nat.count (fun t => pr t = true) (encL D z)) (D.M ^ 4) = encL D z := by
  unfold scSel
  rw [if_pos (Nat.count_strict_mono hz (encL_lt D z)), Nat.nth_count hz]

theorem lslotPr_zero (m : ℕ) (f : ℕ → ℕ) (ow nv t : ℕ) (h : dD m t ≠ 0) : lslotPr m f ow nv t = false := by
  unfold lslotPr lslotC
  simp [h]

theorem lslotPr_encL (π : D.Pairing) (z : D.LSlot) :
    lslotPr D.M (D.pext π) (OWD D) n (encL D z) = decide (z ∈ D.lslots π) := by
  classical
  obtain ⟨e1, -, -, e4⟩ := dec_encL D z
  unfold lslotPr lslotC OWD
  rw [e1, e4, lslotV_eq D π z]
  cases decide (z ∈ D.lslots π) <;> simp

open Classical in
/-- **The l-slot scan counts the l-slots.** -/
theorem card_lslots_eq_count (π : D.Pairing) :
    (D.lslots π).card = Nat.count (fun t => lslotPr D.M (D.pext π) (OWD D) n t = true) (D.M ^ 4) := by
  rw [count_codesL D (· ∈ D.lslots π) _ (fun z => lslotPr_encL D π z)
    (fun t _ h => lslotPr_zero D.M (D.pext π) (OWD D) n t h)]
  congr 1; ext z; simp

end LCodes

/-! ### The inverse l-test -/

section LInv

variable {n : ℕ} (D : DegSeq n)

theorem repL_congr {M : ℕ} {f₁ f₂ : ℕ → ℕ} (h : ∀ s < M, f₁ s = f₂ s) {a b c : ℕ} (ha : a < M) (hb : b < M)
    (hc : c < M) : ∀ t < M, repL f₁ a b c t = repL f₂ a b c t := by
  intro t ht
  simp only [repL, Function.update_apply, h a ha, h b hb, h c hc, h t ht]

theorem nd6V_one_iff (σ : D.Pairing) (q : D.LSlot) :
    nd6V q.1 q.2.1 (σ q.1) q.2.2 (σ q.2.1) (σ q.2.2) = 1 ↔ [q.1, q.2.1, σ q.1, q.2.2, σ q.2.1, σ q.2.2].Nodup := by
  unfold nd6V
  simp only [toNat_mul, Bool.toNat_eq_one, decide_eq_true_eq, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, ne_eq, Fin.val_inj]
  tauto

open Classical in
/-- **The inverse l-test is `LInvOK`** (into a stratum with loops). -/
theorem linvC_one_iff {π' : D.Pairing} (hπ' : π' ∈ D.pairings) {L : ℕ} (hL : 0 < L) (J : ℕ) (q : D.LSlot) :
    linvC D.M (D.pext π') (OWD D) n L J (encL D q) = 1 ↔ D.LInvOK (some (L, J)) π' q := by
  obtain ⟨e1, e2, e3, e4⟩ := dec_encL D q
  unfold linvC linvW eqMulL lvalidMul lslotMul stratMulP OWD
  rw [e1, e2, e3, e4]
  simp only [decide_true, Bool.toNat_true, mul_one, nat_mul_eq_one, Bool.toNat_eq_one, decide_eq_true_eq, D.pext_lt]
  rw [nd6V_one_iff D π' q]
  have hL' : D.lInvList π' q = lList D π' q := rfl
  unfold DegSeq.LInvOK
  rw [hL']
  have hpp : [q.1, q.2.1, π' q.1, q.2.2, π' q.2.1, π' q.2.2] = DegSeq.pairPoints (lList D π' q) :=
    (pairPoints_lList D π' q).symm
  rw [hpp]
  by_cases hnd : (DegSeq.pairPoints (lList D π' q)).Nodup
  · set σ := D.repair π' (lList D π' q) with hσ
    have hσp : σ ∈ D.pairings := D.repair_mem_pairings hπ' _ hnd (by
      intro p hp
      have hinv := fun p => (DegSeq.mem_pairings.1 hπ' p).1
      rw [pairPoints_lList] at hp ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hinv])
    have hg := pext_repairL D π' q hnd
    have hga : ∀ p : Fin D.M, repL (D.pext π') q.1 q.2.1 q.2.2 p = σ p := fun p => by
      rw [← hg p p.2, D.pext_lt]
    rw [show arr (D.M + 1) (repL (D.pext π') q.1 q.2.1 q.2.2) D.M = arr (D.M + 1) (D.pext σ) D.M from
      arr_congr fun t ht => (hg t ht).symm]
    simp only [hga]
    have hfwd : D.lInvFwd π' q = (q.1, π' q.1, π' q.2.1) := rfl
    rw [hfwd]
    have hslot := lslotV_eq D σ (q.1, π' q.1, π' q.2.1)
    simp only [D.pext_lt] at hslot
    have hval := lvalidV_eq D σ (q.1, π' q.1, π' q.2.1)
    simp only [D.pext_lt] at hval
    rw [hslot, hval]
    simp only [Bool.toNat_eq_one, decide_eq_true_eq]
    have hS := fbp_strat_iff D σ L J
    have hdm : D.lmove σ (q.1, π' q.1, π' q.2.1) = some π' ↔
        D.lvalid σ (q.1, π' q.1, π' q.2.1) ∧ D.repair σ (lList D σ (q.1, π' q.1, π' q.2.1)) = π' := by
      rw [lmove_eq]
      split_ifs with h <;> simp [h]
    have harr2 : arr (D.M + 1) (repL (repL (D.pext π') q.1 q.2.1 q.2.2) q.1 (π' q.1) (π' q.2.1)) D.M =
        arr (D.M + 1) (repL (D.pext σ) q.1 (π' q.1) (π' q.2.1)) D.M :=
      arr_congr (repL_congr (fun s hs => (hg s hs).symm) q.1.2 (π' q.1).2 (π' q.2.1).2)
    rw [harr2]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      have hst := hS.1 ⟨h1, h2, h3⟩
      refine ⟨h0, hst, (by rw [loops_of_fbp D hst]; exact hL), h4, hdm.2 ⟨h5, ?_⟩⟩
      have hr := pext_repairL D σ _ (nodup_of_lvalid D hσp h4 h5)
      simp only at hr
      apply arr_pext_inj D
      rw [arr_congr hr]; exact h6
    · rintro ⟨h0, hst, -, h4, hmv⟩
      obtain ⟨h1, h2, h3⟩ := hS.2 hst
      obtain ⟨h5, hrep⟩ := hdm.1 hmv
      have hr := pext_repairL D σ _ (nodup_of_lvalid D hσp h4 h5)
      simp only at hr
      refine ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, ?_⟩
      rw [← arr_congr hr, hrep]
  · simp only [hnd, false_and, iff_false]

theorem linvPr_zero (m : ℕ) (f : ℕ → ℕ) (ow nv L J t : ℕ) (h : dD m t ≠ 0) : linvPr m f ow nv L J t = false := by
  unfold linvPr linvC
  simp [h]

open Classical in
/-- **The inverse l-scan counts FB′'s `b`** into a stratum with loops. -/
theorem bcount_eq_countL {π' : D.Pairing} (hπ' : π' ∈ D.pairings) {L : ℕ} (hL : 0 < L) (J : ℕ) :
    D.fbpSystem.bcount (some (L, J)) π' =
      Nat.count (fun t => linvPr D.M (D.pext π') (OWD D) n L J t = true) (D.M ^ 4) := by
  rw [DegSeq.fbp_bcount_eq D hπ']
  have h0 : ((Finset.univ : Finset D.DSlot).filter (D.DInvOKp (some (L, J)) π')).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro q - ⟨-, hst, hl, -⟩
    rw [loops_of_fbp D hst] at hl; omega
  rw [h0, add_zero, count_codesL D (D.LInvOK (some (L, J)) π') _ (fun z => ?_)
    (fun t _ h => linvPr_zero D.M (D.pext π') (OWD D) n L J t h)]
  unfold linvPr
  exact decide_eq_decide.2 (linvC_one_iff D hπ' hL J z)

end LInv

end

end FullParams

end RegularSampling
