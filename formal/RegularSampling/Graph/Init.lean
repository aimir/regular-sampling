/-
  Lemma FB-INIT (full_proof.md III.2): the local lemma ([LS] Theorem 1, `Prob/LocalLemma.lean`) applied to the
  canonical events of the uniform pairing ([LS] Theorem 3, `Graph/Canonical.lean`), with weights `x_G = 2 Pr(A_G)`.
-/
import RegularSampling.Graph.Success
import RegularSampling.Graph.Canonical

namespace RegularSampling

/-- Weierstrass' product inequality: `Π (1 − x_i) ≥ 1 − Σ x_i` for `x_i ∈ [0, 1]`. -/
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1) : 1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hp0 : 0 ≤ ∏ i ∈ s, (1 - x i) := Finset.prod_nonneg fun i hi => by
      linarith [h1 i (Finset.mem_insert_of_mem hi)]
    have hp1 : ∏ i ∈ s, (1 - x i) ≤ 1 := Finset.prod_le_one₀ (fun i hi => by
      linarith [h1 i (Finset.mem_insert_of_mem hi)]) fun i hi => by linarith [h0 i (Finset.mem_insert_of_mem hi)]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- `e^{−2x} ≤ 1 − x` for `0 ≤ x ≤ 1/2`. -/
theorem exp_neg_two_mul_le_one_sub {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-(2 * x)) ≤ 1 - x := by
  have he := Real.add_one_le_exp (2 * x)
  have hpos : 0 < Real.exp (2 * x) := Real.exp_pos _
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ hpos]
  nlinarith

/-- `Π (1 − x_i) ≥ e^{−2 Σ x_i}` for `x_i ∈ [0, 1/2]`. -/
theorem exp_le_prod_one_sub {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1 / 2) : Real.exp (-(2 * ∑ i ∈ s, x i)) ≤ ∏ i ∈ s, (1 - x i) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i hi => exp_neg_two_mul_le_one_sub (h0 i hi) (h1 i hi)

namespace DegSeq

variable {n : ℕ} {D : DegSeq n}

/-- The weight `x_G = 2 Pr(A_G) = 2 / Π_{i < |G|} (M − 2i − 1)` of a canonical event. -/
noncomputable def xw (D : DegSeq n) (G : List (Fin D.M × Fin D.M)) : ℝ :=
  2 / ∏ i ∈ Finset.range G.length, ((D.M - (2 * i + 1) : ℕ) : ℝ)

theorem xw_nonneg (G : List (Fin D.M × Fin D.M)) : 0 ≤ D.xw G := by
  unfold xw; positivity

/-- `|A_G| = (x_G / 2) N`. -/
theorem card_canon_eq_xw {G : List (Fin D.M × Fin D.M)} (hG : (pairPoints G).Nodup) :
    ((D.canon G).card : ℝ) ≤ D.xw G / 2 * D.pairings.card := by
  have h := card_canon_mul G hG
  have h' : ((D.canon G).card : ℝ) * ∏ i ∈ Finset.range G.length, ((D.M - (2 * i + 1) : ℕ) : ℝ) =
      D.pairings.card := by exact_mod_cast h
  unfold xw
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ ∏ i ∈ Finset.range G.length, ((D.M - (2 * i + 1) : ℕ) : ℝ) by
    positivity) with hp | hp
  · rw [← hp, mul_zero] at h'
    have hle : ((D.canon G).card : ℝ) ≤ D.pairings.card := by exact_mod_cast Finset.card_le_card (canon_subset G)
    rw [← h'] at hle ⊢
    rw [mul_zero]
    exact hle
  · rw [← h']
    field_simp
    rfl

open Classical in
/-- **The local lemma for canonical events of the pairing.** If every event's conflict sum is at most `1/2` and
every weight is at most `1/2`, then (a) `|avoid I| ≥ e^{−2 Σ x} N`, and (b) for every canonical event `A_G`,
`|A_G ∩ avoid I| (1 − Σ_{conflicting} x) N ≤ |A_G| |avoid I|`. -/
theorem canon_lll (I : Finset (List (Fin D.M × Fin D.M))) (hnd : ∀ G ∈ I, (pairPoints G).Nodup)
    (hx : ∀ G ∈ I, D.xw G ≤ 1 / 2)
    (hconf : ∀ G ∈ I, ∑ H ∈ I.filter (fun H => ¬ Compat G H), D.xw H ≤ 1 / 2) :
    Real.exp (-(2 * ∑ G ∈ I, D.xw G)) * D.pairings.card ≤
        (LLL.avoid D.pairings (fun G => D.canon G) I).card ∧
      ∀ B : List (Fin D.M × Fin D.M), (pairPoints B).Nodup →
        ((D.canon B ∩ LLL.avoid D.pairings (fun G => D.canon G) I).card : ℝ) *
            (1 - ∑ H ∈ I.filter (fun H => ¬ Compat B H), D.xw H) * D.pairings.card ≤
          (D.canon B).card * (LLL.avoid D.pairings (fun G => D.canon G) I).card := by
  classical
  have hinter : ∀ G, D.pairings ∩ D.canon G = D.canon G := fun G =>
    Finset.inter_eq_right.2 (canon_subset G)
  have hyp : LLL.Hyp D.pairings (fun G => D.canon G) I (fun G H => ¬ Compat G H) D.xw := by
    refine ⟨fun G _ => xw_nonneg G, fun G hG => (hx G hG).trans (by norm_num), ?_, ?_⟩
    · intro G hG S hS hSc
      have := canon_lop (D := D) (fun H => H) G (hnd G hG) S (fun H hH => by simpa using hSc H hH)
      rw [hinter]
      exact_mod_cast this
    · intro G hG
      rw [hinter]
      have hprod : (1 : ℝ) / 2 ≤ ∏ H ∈ I.filter (fun H => ¬ Compat G H), (1 - D.xw H) := by
        have := one_sub_sum_le_prod (I.filter (fun H => ¬ Compat G H)) D.xw (fun H _ => xw_nonneg H)
          (fun H hH => (hx H (Finset.mem_filter.1 hH).1).trans (by norm_num))
        linarith [hconf G hG]
      have hc := card_canon_eq_xw (D := D) (hnd G hG)
      have hx0 := xw_nonneg (D := D) G
      calc ((D.canon G).card : ℝ) ≤ D.xw G / 2 * D.pairings.card := hc
        _ = D.xw G * (1 / 2) * D.pairings.card := by ring
        _ ≤ D.xw G * (∏ H ∈ I.filter (fun H => ¬ Compat G H), (1 - D.xw H)) * D.pairings.card := by gcongr
  refine ⟨?_, fun B hB => ?_⟩
  · have h1 := LLL.card_avoid_ge hyp (S := I) subset_rfl
    have h2 := exp_le_prod_one_sub I D.xw (fun G _ => xw_nonneg G) hx
    calc Real.exp (-(2 * ∑ G ∈ I, D.xw G)) * D.pairings.card ≤ (∏ i ∈ I, (1 - D.xw i)) * D.pairings.card := by
          gcongr
      _ ≤ _ := h1
  · have h := LLL.card_inter_avoid_le hyp (D.canon B) (fun H => ¬ Compat B H) (fun S _ hS => by
      have := canon_lop (D := D) (fun H => H) B hB S (fun H hH => by simpa using hS H hH)
      rw [hinter]
      exact_mod_cast this)
    rw [hinter] at h
    have hprod := one_sub_sum_le_prod (I.filter (fun H => ¬ Compat B H)) D.xw (fun H _ => xw_nonneg H)
      (fun H hH => (hx H (Finset.mem_filter.1 hH).1).trans (by norm_num))
    calc ((D.canon B ∩ LLL.avoid D.pairings (fun G => D.canon G) I).card : ℝ) *
          (1 - ∑ H ∈ I.filter (fun H => ¬ Compat B H), D.xw H) * D.pairings.card
        ≤ ((D.canon B ∩ LLL.avoid D.pairings (fun G => D.canon G) I).card : ℝ) *
          (∏ H ∈ I.filter (fun H => ¬ Compat B H), (1 - D.xw H)) * D.pairings.card := by gcongr
      _ ≤ _ := h

/-! ### Conflicts share a point -/

theorem _root_.RegularSampling.sum_biUnion_le' {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hi : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith

theorem exists_shared_point_of_not_compat {m : ℕ} {G H : List (Fin m × Fin m)} (h : ¬ Compat G H) :
    ∃ p ∈ pairPoints G, p ∈ pairPoints H := by
  by_contra hno
  apply h
  intro ab hab cd hcd
  have h1 : ab.1 ∈ pairPoints G := mem_pairPoints.2 ⟨ab, hab, Or.inl rfl⟩
  have h2 : ab.2 ∈ pairPoints G := mem_pairPoints.2 ⟨ab, hab, Or.inr rfl⟩
  have k1 : cd.1 ∈ pairPoints H := mem_pairPoints.2 ⟨cd, hcd, Or.inl rfl⟩
  have k2 : cd.2 ∈ pairPoints H := mem_pairPoints.2 ⟨cd, hcd, Or.inr rfl⟩
  exact ⟨fun e => absurd ⟨ab.1, h1, e ▸ k1⟩ hno, fun e => absurd ⟨ab.1, h1, e ▸ k2⟩ hno,
    fun e => absurd ⟨ab.2, h2, e ▸ k1⟩ hno, fun e => absurd ⟨ab.2, h2, e ▸ k2⟩ hno⟩

open Classical in
/-- The conflict sum of `G` is at most the sum, over the points of `G`, of the weights of the events through it. -/
theorem conflict_sum_le (I : Finset (List (Fin D.M × Fin D.M))) (G : List (Fin D.M × Fin D.M)) :
    ∑ H ∈ I.filter (fun H => ¬ Compat G H), D.xw H ≤
      ∑ p ∈ (pairPoints G).toFinset, ∑ H ∈ I.filter (fun H => p ∈ pairPoints H), D.xw H := by
  classical
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (f := D.xw) (t := (pairPoints G).toFinset.biUnion
    fun p => I.filter fun H => p ∈ pairPoints H) ?_ fun H _ _ => xw_nonneg H) ?_
  · intro H hH
    rw [Finset.mem_filter] at hH
    obtain ⟨p, hp, hpH⟩ := exists_shared_point_of_not_compat hH.2
    exact Finset.mem_biUnion.2 ⟨p, List.mem_toFinset.2 hp, Finset.mem_filter.2 ⟨hH.1, hpH⟩⟩
  · exact sum_biUnion_le' _ _ _ fun H => xw_nonneg H

/-! ### The weights of short events -/

theorem xw_eq_of_length {G : List (Fin D.M × Fin D.M)} {k : ℕ} (h : G.length = k) :
    D.xw G = 2 / ∏ i ∈ Finset.range k, ((D.M - (2 * i + 1) : ℕ) : ℝ) := by
  unfold xw; rw [h]

theorem half_le_sub {M : ℕ} {c : ℕ} (hM : 2 * c ≤ M) : (M : ℝ) / 2 ≤ ((M - c : ℕ) : ℝ) := by
  rw [Nat.cast_sub (by omega)]
  have : (2 * c : ℝ) ≤ M := by exact_mod_cast hM
  linarith

/-- For `M ≥ 10`, an event with `k ≤ 3` pairs has weight at most `2 (2/M)^k`. -/
theorem xw_le (hM : 10 ≤ D.M) {G : List (Fin D.M × Fin D.M)} (hk : G.length ≤ 3) :
    D.xw G ≤ 2 * (2 / D.M) ^ G.length := by
  unfold xw
  have hMpos : (0 : ℝ) < D.M := by exact_mod_cast (show 0 < D.M by omega)
  have hprod : ((D.M : ℝ) / 2) ^ G.length ≤ ∏ i ∈ Finset.range G.length, ((D.M - (2 * i + 1) : ℕ) : ℝ) := by
    rw [← Finset.card_range G.length, ← Finset.prod_const, Finset.card_range]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i hi => half_le_sub (by
      rw [Finset.mem_range] at hi; omega)
  have hpos : (0 : ℝ) < ((D.M : ℝ) / 2) ^ G.length := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hpos hprod)]
  calc (2 : ℝ) = 2 * (2 / D.M) ^ G.length * ((D.M : ℝ) / 2) ^ G.length := by
        rw [mul_assoc, ← mul_pow]; field_simp; simp
    _ ≤ _ := by gcongr

/-! ### The event families -/

section Families

variable (D)

open Classical in
/-- Ordered triples of distinct points at a common vertex. -/
noncomputable def T3 : Finset (Fin D.M × Fin D.M × Fin D.M) :=
  Finset.univ.filter fun t => D.owner t.2.1 = D.owner t.1 ∧ D.owner t.2.2 = D.owner t.1 ∧ t.1 ≠ t.2.1 ∧
    t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

/-- The three pairs of a triple edge. -/
def tripleList (P Q : Fin D.M × Fin D.M × Fin D.M) : List (Fin D.M × Fin D.M) :=
  [(P.1, Q.1), (P.2.1, Q.2.1), (P.2.2, Q.2.2)]

open Classical in
/-- Triple edges: three pairs joining two distinct vertices. -/
noncomputable def tripleEv : Finset (List (Fin D.M × Fin D.M)) :=
  ((D.T3 ×ˢ D.T3).filter fun PQ => D.owner PQ.1.1 ≠ D.owner PQ.2.1).image fun PQ => D.tripleList PQ.1 PQ.2

open Classical in
/-- Loop pairs. -/
noncomputable def loopEv : Finset (List (Fin D.M × Fin D.M)) := D.ptPairs.image fun ab => [ab]

open Classical in
/-- Ordered quadruples of distinct points at a common vertex. -/
noncomputable def D4 : Finset D.DSlot :=
  Finset.univ.filter fun t => D.owner t.2.1 = D.owner t.1 ∧ D.owner t.2.2.1 = D.owner t.1 ∧
    D.owner t.2.2.2 = D.owner t.1 ∧ [t.1, t.2.1, t.2.2.1, t.2.2.2].Nodup

open Classical in
/-- Double loops: two loop pairs at the same vertex. -/
noncomputable def dloopEv : Finset (List (Fin D.M × Fin D.M)) :=
  D.D4.image fun t => [(t.1, t.2.1), (t.2.2.1, t.2.2.2)]

end Families

theorem mem_T3 {t : Fin D.M × Fin D.M × Fin D.M} : t ∈ D.T3 ↔ D.owner t.2.1 = D.owner t.1 ∧
    D.owner t.2.2 = D.owner t.1 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  classical
  simp [T3]

theorem mem_D4 {t : D.DSlot} : t ∈ D.D4 ↔ D.owner t.2.1 = D.owner t.1 ∧ D.owner t.2.2.1 = D.owner t.1 ∧
    D.owner t.2.2.2 = D.owner t.1 ∧ [t.1, t.2.1, t.2.2.1, t.2.2.2].Nodup := by
  classical
  simp [D4]

/-- `|T3| ≤ M Δ²`. -/
theorem card_T3_le : (D.T3).card ≤ D.M * D.maxDeg ^ 2 := by
  classical
  have := card_le_chain (D.T3) (fun t => (t.1, t.2.1, t.2.2, ())) (fun a _ b _ h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1))
    Finset.univ (fun a => D.pointsAt (D.owner a)) (fun a _ => D.pointsAt (D.owner a))
    (fun _ _ _ => Finset.univ) (kE := 1) (fun _ => D.card_pointsAt_le _) (fun _ _ => D.card_pointsAt_le _)
    (fun _ _ _ => by simp) (fun t ht => by
      rw [mem_T3] at ht
      simp only [Finset.mem_univ, mem_pointsAt, and_true, true_and]
      exact ⟨ht.1, ht.2.1⟩)
  rw [Finset.card_univ, Fintype.card_fin] at this
  calc _ ≤ _ := this
    _ = D.M * D.maxDeg ^ 2 := by ring

/-- `|D4| ≤ M Δ³`. -/
theorem card_D4_le : (D.D4).card ≤ D.M * D.maxDeg ^ 3 := by
  classical
  have := card_le_chain (D.D4) (fun t => t) (fun a _ b _ h => h)
    Finset.univ (fun a => D.pointsAt (D.owner a)) (fun a _ => D.pointsAt (D.owner a))
    (fun a _ _ => D.pointsAt (D.owner a)) (fun _ => D.card_pointsAt_le _) (fun _ _ => D.card_pointsAt_le _)
    (fun _ _ _ => D.card_pointsAt_le _) (fun t ht => by
      rw [mem_D4] at ht
      simp only [Finset.mem_univ, mem_pointsAt, true_and]
      exact ⟨ht.1, ht.2.1, ht.2.2.1⟩)
  rw [Finset.card_univ, Fintype.card_fin] at this
  calc _ ≤ _ := this
    _ = D.M * D.maxDeg ^ 3 := by ring

open Classical in
/-- At most `2Δ` loop pairs through a point. -/
theorem card_ptPairs_through_le (p : Fin D.M) :
    (D.ptPairs.filter fun ab => ab.1 = p ∨ ab.2 = p).card ≤ 2 * D.maxDeg := by
  classical
  have h1 : (D.ptPairs.filter fun ab => ab.1 = p).card ≤ D.maxDeg := by
    refine (Finset.card_le_card_of_injOn (fun ab => ab.2) (t := D.pointsAt (D.owner p)) (fun ab hab => ?_)
      (fun a ha b hb h => ?_)).trans (D.card_pointsAt_le _)
    · simp only [Finset.coe_filter, ptPairs, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hab
      rw [Finset.mem_coe, mem_pointsAt, ← hab.2, hab.1.1]
    · simp only [Finset.coe_filter, ptPairs, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
      exact Prod.ext (ha.2.trans hb.2.symm) h
  have h2 : (D.ptPairs.filter fun ab => ab.2 = p).card ≤ D.maxDeg := by
    refine (Finset.card_le_card_of_injOn (fun ab => ab.1) (t := D.pointsAt (D.owner p)) (fun ab hab => ?_)
      (fun a ha b hb h => ?_)).trans (D.card_pointsAt_le _)
    · simp only [Finset.coe_filter, ptPairs, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hab
      rw [Finset.mem_coe, mem_pointsAt, ← hab.2, hab.1.1]
    · simp only [Finset.coe_filter, ptPairs, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
      exact Prod.ext h (ha.2.trans hb.2.symm)
  rw [Finset.filter_or]
  exact (Finset.card_union_le _ _).trans (by omega)

open Classical in
/-- At most `3Δ²` point triples through a point. -/
theorem card_T3_through_le (p : Fin D.M) :
    (D.T3.filter fun t => t.1 = p ∨ t.2.1 = p ∨ t.2.2 = p).card ≤ 3 * D.maxDeg ^ 2 := by
  classical
  have hsq : ∀ (f : Fin D.M × Fin D.M × Fin D.M → Fin D.M × Fin D.M) (P : Fin D.M × Fin D.M × Fin D.M → Prop)
      [DecidablePred P], Set.InjOn f (D.T3.filter P : Set _) →
      (∀ t ∈ D.T3, P t → (f t).1 ∈ D.pointsAt (D.owner p) ∧ (f t).2 ∈ D.pointsAt (D.owner p)) →
      (D.T3.filter P).card ≤ D.maxDeg ^ 2 := by
    intro f P _ hf hmem
    have := Finset.card_le_card_of_injOn f (t := D.pointsAt (D.owner p) ×ˢ D.pointsAt (D.owner p))
      (fun t ht => by
        rw [Finset.coe_filter, Set.mem_setOf_eq] at ht
        obtain ⟨h1, h2⟩ := hmem t ht.1 ht.2
        exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨h1, h2⟩)) hf
    rw [Finset.card_product] at this
    calc _ ≤ _ := this
      _ ≤ D.maxDeg * D.maxDeg := Nat.mul_le_mul (D.card_pointsAt_le _) (D.card_pointsAt_le _)
      _ = D.maxDeg ^ 2 := by ring
  have a1 := hsq (fun t => (t.2.1, t.2.2)) (fun t => t.1 = p) (fun a ha b hb h => by
      rw [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (ha.2.trans hb.2.symm) (Prod.ext h.1 h.2)) (fun t ht hP => by
      rw [mem_T3] at ht
      simp only [mem_pointsAt, ← hP]
      exact ⟨ht.1, ht.2.1⟩)
  have a2 := hsq (fun t => (t.1, t.2.2)) (fun t => t.2.1 = p) (fun a ha b hb h => by
      rw [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext (ha.2.trans hb.2.symm) h.2)) (fun t ht hP => by
      rw [mem_T3] at ht
      simp only [mem_pointsAt, ← hP, ht.1]
      exact ⟨trivial, ht.2.1⟩)
  have a3 := hsq (fun t => (t.1, t.2.1)) (fun t => t.2.2 = p) (fun a ha b hb h => by
      rw [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2 (ha.2.trans hb.2.symm))) (fun t ht hP => by
      rw [mem_T3] at ht
      simp only [mem_pointsAt, ← hP, ht.2.1]
      exact ⟨trivial, ht.1⟩)
  rw [Finset.filter_or, Finset.filter_or]
  refine (Finset.card_union_le _ _).trans ?_
  have := Finset.card_union_le (D.T3.filter fun t => t.2.1 = p) (D.T3.filter fun t => t.2.2 = p)
  omega

open Classical in
/-- At most `4Δ³` point quadruples through a point. -/
theorem card_D4_through_le (p : Fin D.M) :
    (D.D4.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2.1 ∨ p = t.2.2.2).card ≤ 4 * D.maxDeg ^ 3 := by
  classical
  have hcube : ∀ (f : D.DSlot → Fin D.M × Fin D.M × Fin D.M) (P : D.DSlot → Prop) [DecidablePred P],
      Set.InjOn f (D.D4.filter P : Set _) →
      (∀ t ∈ D.D4, P t → (f t).1 ∈ D.pointsAt (D.owner p) ∧ (f t).2.1 ∈ D.pointsAt (D.owner p) ∧
        (f t).2.2 ∈ D.pointsAt (D.owner p)) →
      (D.D4.filter P).card ≤ D.maxDeg ^ 3 := by
    intro f P _ hf hmem
    have := Finset.card_le_card_of_injOn f
      (t := D.pointsAt (D.owner p) ×ˢ D.pointsAt (D.owner p) ×ˢ D.pointsAt (D.owner p))
      (fun t ht => by
        rw [Finset.coe_filter, Set.mem_setOf_eq] at ht
        obtain ⟨h1, h2, h3⟩ := hmem t ht.1 ht.2
        exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨h1, Finset.mem_product.2 ⟨h2, h3⟩⟩)) hf
    rw [Finset.card_product, Finset.card_product] at this
    calc _ ≤ _ := this
      _ ≤ D.maxDeg * (D.maxDeg * D.maxDeg) :=
        Nat.mul_le_mul (D.card_pointsAt_le _) (Nat.mul_le_mul (D.card_pointsAt_le _) (D.card_pointsAt_le _))
      _ = D.maxDeg ^ 3 := by ring
  have hown : ∀ t ∈ D.D4, ∀ q, (q = t.1 ∨ q = t.2.1 ∨ q = t.2.2.1 ∨ q = t.2.2.2) → D.owner q = D.owner t.1 := by
    intro t ht q hq
    rw [mem_D4] at ht
    rcases hq with rfl | rfl | rfl | rfl
    · rfl
    · exact ht.1
    · exact ht.2.1
    · exact ht.2.2.1
  have hmem : ∀ t ∈ D.D4, ∀ q, (q = t.1 ∨ q = t.2.1 ∨ q = t.2.2.1 ∨ q = t.2.2.2) →
      ∀ r, (r = t.1 ∨ r = t.2.1 ∨ r = t.2.2.1 ∨ r = t.2.2.2) → r ∈ D.pointsAt (D.owner q) := by
    intro t ht q hq r hr
    rw [mem_pointsAt, hown t ht q hq, hown t ht r hr]
  have a1 := hcube (fun t => (t.2.1, t.2.2.1, t.2.2.2)) (fun t => p = t.1) (fun a ha b hb h => by
      rw [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (ha.2.symm.trans hb.2) (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))) (fun t ht hP => by
      exact ⟨hmem t ht p (Or.inl hP) _ (by tauto), hmem t ht p (Or.inl hP) _ (by tauto),
        hmem t ht p (Or.inl hP) _ (by tauto)⟩)
  have a2 := hcube (fun t => (t.1, t.2.2.1, t.2.2.2)) (fun t => p = t.2.1) (fun a ha b hb h => by
      rw [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext (ha.2.symm.trans hb.2) (Prod.ext h.2.1 h.2.2))) (fun t ht hP => by
      exact ⟨hmem t ht p (Or.inr (Or.inl hP)) _ (by tauto), hmem t ht p (Or.inr (Or.inl hP)) _ (by tauto),
        hmem t ht p (Or.inr (Or.inl hP)) _ (by tauto)⟩)
  have a3 := hcube (fun t => (t.1, t.2.1, t.2.2.2)) (fun t => p = t.2.2.1) (fun a ha b hb h => by
      rw [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext (ha.2.symm.trans hb.2) h.2.2))) (fun t ht hP => by
      exact ⟨hmem t ht p (Or.inr (Or.inr (Or.inl hP))) _ (by tauto),
        hmem t ht p (Or.inr (Or.inr (Or.inl hP))) _ (by tauto), hmem t ht p (Or.inr (Or.inr (Or.inl hP))) _ (by tauto)⟩)
  have a4 := hcube (fun t => (t.1, t.2.1, t.2.2.1)) (fun t => p = t.2.2.2) (fun a ha b hb h => by
      rw [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2 (ha.2.symm.trans hb.2)))) (fun t ht hP => by
      exact ⟨hmem t ht p (Or.inr (Or.inr (Or.inr hP))) _ (by tauto),
        hmem t ht p (Or.inr (Or.inr (Or.inr hP))) _ (by tauto), hmem t ht p (Or.inr (Or.inr (Or.inr hP))) _ (by tauto)⟩)
  rw [Finset.filter_or, Finset.filter_or, Finset.filter_or]
  have u1 := Finset.card_union_le (D.D4.filter fun t => p = t.1)
    ((D.D4.filter fun t => p = t.2.1) ∪ ((D.D4.filter fun t => p = t.2.2.1) ∪ (D.D4.filter fun t => p = t.2.2.2)))
  have u2 := Finset.card_union_le (D.D4.filter fun t => p = t.2.1)
    ((D.D4.filter fun t => p = t.2.2.1) ∪ (D.D4.filter fun t => p = t.2.2.2))
  have u3 := Finset.card_union_le (D.D4.filter fun t => p = t.2.2.1) (D.D4.filter fun t => p = t.2.2.2)
  omega

/-! ### Properties of the event lists -/

theorem loopEv_spec {G : List (Fin D.M × Fin D.M)} (hG : G ∈ D.loopEv) :
    (pairPoints G).Nodup ∧ G.length = 1 := by
  classical
  simp only [loopEv, Finset.mem_image] at hG
  obtain ⟨ab, hab, rfl⟩ := hG
  simp only [ptPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab
  simp [pairPoints, hab.2]

theorem tripleEv_spec {G : List (Fin D.M × Fin D.M)} (hG : G ∈ D.tripleEv) :
    (pairPoints G).Nodup ∧ G.length = 3 := by
  classical
  simp only [tripleEv, Finset.mem_image, Finset.mem_filter, Finset.mem_product] at hG
  obtain ⟨⟨P, Q⟩, ⟨⟨hP, hQ⟩, hPQ⟩, rfl⟩ := hG
  rw [mem_T3] at hP hQ
  simp only at hP hQ hPQ
  refine ⟨?_, rfl⟩
  have hpts : pairPoints (D.tripleList P Q) = [P.1, Q.1, P.2.1, Q.2.1, P.2.2, Q.2.2] := by
    simp [tripleList, pairPoints]
  rw [hpts]
  have hne : ∀ x y : Fin D.M, D.owner x = D.owner P.1 → D.owner y = D.owner Q.1 → x ≠ y := fun x y hx hy h =>
    hPQ (by rw [← hx, ← hy, h])
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true]
  exact ⟨⟨hne _ _ rfl rfl, hP.2.2.1, hne _ _ rfl hQ.1, hP.2.2.2.1, hne _ _ rfl hQ.2.1⟩,
    ⟨fun h => hne _ _ hP.1 rfl h.symm, hQ.2.2.1, fun h => hne _ _ hP.2.1 rfl h.symm, hQ.2.2.2.1⟩,
    ⟨hne _ _ hP.1 hQ.1, hP.2.2.2.2, hne _ _ hP.1 hQ.2.1⟩, ⟨fun h => hne _ _ hP.2.1 hQ.1 h.symm, hQ.2.2.2.2⟩,
    hne _ _ hP.2.1 hQ.2.1⟩

theorem dloopEv_spec {G : List (Fin D.M × Fin D.M)} (hG : G ∈ D.dloopEv) :
    (pairPoints G).Nodup ∧ G.length = 2 := by
  classical
  simp only [dloopEv, Finset.mem_image] at hG
  obtain ⟨t, ht, rfl⟩ := hG
  rw [mem_D4] at ht
  refine ⟨?_, rfl⟩
  have : pairPoints [(t.1, t.2.1), (t.2.2.1, t.2.2.2)] = [t.1, t.2.1, t.2.2.1, t.2.2.2] := by simp [pairPoints]
  rw [this]
  exact ht.2.2.2

/-! ### Weight sums -/

theorem sum_xw_le_card {S : Finset (List (Fin D.M × Fin D.M))} {c : ℝ} (h : ∀ H ∈ S, D.xw H ≤ c) :
    ∑ H ∈ S, D.xw H ≤ S.card * c := by
  calc ∑ H ∈ S, D.xw H ≤ ∑ _H ∈ S, c := Finset.sum_le_sum h
    _ = S.card * c := by rw [Finset.sum_const, nsmul_eq_mul]

theorem xw_of_length (hM : 10 ≤ D.M) {G : List (Fin D.M × Fin D.M)} {k : ℕ} (hk : G.length = k) (hk3 : k ≤ 3) :
    D.xw G ≤ 2 * (2 / D.M) ^ k := hk ▸ xw_le hM (hk ▸ hk3)

open Classical in
theorem sum_loopEv_through (hM : 10 ≤ D.M) (p : Fin D.M) :
    ∑ H ∈ D.loopEv.filter (fun H => p ∈ pairPoints H), D.xw H ≤ 2 * D.maxDeg * (2 * (2 / D.M) ^ 1) := by
  classical
  refine (sum_xw_le_card fun H hH => xw_of_length hM (loopEv_spec (Finset.mem_filter.1 hH).1).2 (by norm_num)).trans ?_
  gcongr
  have hc : (D.loopEv.filter fun H => p ∈ pairPoints H).card ≤ 2 * D.maxDeg := by
    unfold loopEv
    rw [Finset.filter_image]
    refine Finset.card_image_le.trans (le_trans (Finset.card_le_card fun ab hab => ?_) (card_ptPairs_through_le p))
    simp only [Finset.mem_filter, Function.comp, pairPoints, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hab ⊢
    exact ⟨hab.1, hab.2.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm⟩
  exact_mod_cast hc

open Classical in
theorem sum_tripleEv_through (hM : 10 ≤ D.M) (p : Fin D.M) :
    ∑ H ∈ D.tripleEv.filter (fun H => p ∈ pairPoints H), D.xw H ≤
      (2 * (3 * D.maxDeg ^ 2 * (D.M * D.maxDeg ^ 2)) : ℕ) * (2 * (2 / D.M) ^ 3) := by
  classical
  refine (sum_xw_le_card fun H hH => xw_of_length hM (tripleEv_spec (Finset.mem_filter.1 hH).1).2 le_rfl).trans ?_
  gcongr
  have hc : (D.tripleEv.filter fun H => p ∈ pairPoints H).card ≤ 2 * (3 * D.maxDeg ^ 2 * (D.M * D.maxDeg ^ 2)) := by
    unfold tripleEv
    rw [Finset.filter_image]
    refine Finset.card_image_le.trans ?_
    have hsub : ((D.T3 ×ˢ D.T3).filter (fun PQ => D.owner PQ.1.1 ≠ D.owner PQ.2.1)).filter
        (fun PQ => p ∈ pairPoints (D.tripleList PQ.1 PQ.2)) ⊆
        ((D.T3.filter fun t => t.1 = p ∨ t.2.1 = p ∨ t.2.2 = p) ×ˢ D.T3) ∪
          (D.T3 ×ˢ (D.T3.filter fun t => t.1 = p ∨ t.2.1 = p ∨ t.2.2 = p)) := by
      intro PQ hPQ
      simp only [Finset.mem_filter, Finset.mem_product, Function.comp, tripleList, pairPoints, List.flatMap_cons,
        List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hPQ
      simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter]
      obtain ⟨⟨⟨hP, hQ⟩, -⟩, h⟩ := hPQ
      rcases h with h | h | h | h | h | h
      · exact Or.inl ⟨⟨hP, Or.inl h.symm⟩, hQ⟩
      · exact Or.inr ⟨hP, hQ, Or.inl h.symm⟩
      · exact Or.inl ⟨⟨hP, Or.inr (Or.inl h.symm)⟩, hQ⟩
      · exact Or.inr ⟨hP, hQ, Or.inr (Or.inl h.symm)⟩
      · exact Or.inl ⟨⟨hP, Or.inr (Or.inr h.symm)⟩, hQ⟩
      · exact Or.inr ⟨hP, hQ, Or.inr (Or.inr h.symm)⟩
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_product, Finset.card_product]
    have h1 := card_T3_through_le (D := D) p
    have h2 := card_T3_le (D := D)
    have : (D.T3.filter fun t => t.1 = p ∨ t.2.1 = p ∨ t.2.2 = p).card * D.T3.card ≤
        3 * D.maxDeg ^ 2 * (D.M * D.maxDeg ^ 2) := Nat.mul_le_mul h1 h2
    have : D.T3.card * (D.T3.filter fun t => t.1 = p ∨ t.2.1 = p ∨ t.2.2 = p).card ≤
        3 * D.maxDeg ^ 2 * (D.M * D.maxDeg ^ 2) := by rw [mul_comm]; exact Nat.mul_le_mul h1 h2
    omega
  exact_mod_cast hc

open Classical in
theorem sum_dloopEv_through (hM : 10 ≤ D.M) (p : Fin D.M) :
    ∑ H ∈ D.dloopEv.filter (fun H => p ∈ pairPoints H), D.xw H ≤ 4 * D.maxDeg ^ 3 * (2 * (2 / D.M) ^ 2) := by
  classical
  refine (sum_xw_le_card fun H hH => xw_of_length hM (dloopEv_spec (Finset.mem_filter.1 hH).1).2 (by norm_num)).trans ?_
  gcongr
  have hc : (D.dloopEv.filter fun H => p ∈ pairPoints H).card ≤ 4 * D.maxDeg ^ 3 := by
    unfold dloopEv
    rw [Finset.filter_image]
    refine Finset.card_image_le.trans (le_trans (Finset.card_le_card fun t ht => ?_) (card_D4_through_le p))
    simp only [Finset.mem_filter, Function.comp, pairPoints, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ht ⊢
    exact ht
  exact_mod_cast hc

theorem sum_loopEv_le (hM : 10 ≤ D.M) : ∑ H ∈ D.loopEv, D.xw H ≤ D.M2 * (2 * (2 / D.M) ^ 1) := by
  classical
  refine (sum_xw_le_card fun H hH => xw_of_length hM (loopEv_spec hH).2 (by norm_num)).trans ?_
  gcongr
  have : D.loopEv.card ≤ D.M2 := Finset.card_image_le.trans (le_of_eq card_ptPairs)
  exact_mod_cast this

theorem sum_tripleEv_le (hM : 10 ≤ D.M) :
    ∑ H ∈ D.tripleEv, D.xw H ≤ ((D.M * D.maxDeg ^ 2) ^ 2 : ℕ) * (2 * (2 / D.M) ^ 3) := by
  classical
  refine (sum_xw_le_card fun H hH => xw_of_length hM (tripleEv_spec hH).2 le_rfl).trans ?_
  gcongr
  have : D.tripleEv.card ≤ (D.M * D.maxDeg ^ 2) ^ 2 := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    rw [Finset.card_product, sq]
    exact Nat.mul_le_mul card_T3_le card_T3_le
  exact_mod_cast this

theorem sum_dloopEv_le (hM : 10 ≤ D.M) :
    ∑ H ∈ D.dloopEv, D.xw H ≤ (D.M * D.maxDeg ^ 3 : ℕ) * (2 * (2 / D.M) ^ 2) := by
  classical
  refine (sum_xw_le_card fun H hH => xw_of_length hM (dloopEv_spec hH).2 (by norm_num)).trans ?_
  gcongr
  have : D.dloopEv.card ≤ D.M * D.maxDeg ^ 3 := Finset.card_image_le.trans card_D4_le
  exact_mod_cast this

/-! ### Avoiding the bad events -/

theorem not_mem_canon_of_avoid {I : Finset (List (Fin D.M × Fin D.M))} {π : D.Pairing}
    (hπ : π ∈ LLL.avoid D.pairings (fun G => D.canon G) I) {G : List (Fin D.M × Fin D.M)} (hG : G ∈ I) :
    π ∉ D.canon G := by
  classical
  simp only [LLL.avoid, Finset.mem_filter] at hπ
  exact hπ.2 G hG

theorem pairings_of_avoid {I : Finset (List (Fin D.M × Fin D.M))} {π : D.Pairing}
    (hπ : π ∈ LLL.avoid D.pairings (fun G => D.canon G) I) : π ∈ D.pairings := LLL.avoid_subset I hπ

/-- Avoiding the triple edges bounds every non-loop multiplicity by `2`. -/
theorem mult_le_two_of_avoid {I : Finset (List (Fin D.M × Fin D.M))} (hI : D.tripleEv ⊆ I) {π : D.Pairing}
    (hπ : π ∈ LLL.avoid D.pairings (fun G => D.canon G) I) {u w : Fin n} (huw : u ≠ w) : D.mult π u w ≤ 2 := by
  classical
  have hp := pairings_of_avoid hπ
  have hinj : ∀ x y, π x = π y → x = y := fun x y h => by
    rw [← (mem_pairings.1 hp x).1, h, (mem_pairings.1 hp y).1]
  by_contra hc
  push Not at hc
  have hc2 : 2 < (Finset.univ.filter fun p => D.owner p = u ∧ D.owner (π p) = w).card := hc
  obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 hc2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc'
  have hP : (a, b, c) ∈ D.T3 := mem_T3.2 ⟨hb.1.trans ha.1.symm, hc'.1.trans ha.1.symm, hab, hac, hbc⟩
  have hQ : (π a, π b, π c) ∈ D.T3 := mem_T3.2 ⟨hb.2.trans ha.2.symm, hc'.2.trans ha.2.symm,
    fun h => hab (hinj _ _ h), fun h => hac (hinj _ _ h), fun h => hbc (hinj _ _ h)⟩
  have hG : D.tripleList (a, b, c) (π a, π b, π c) ∈ D.tripleEv := by
    simp only [tripleEv, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    exact ⟨((a, b, c), (π a, π b, π c)), ⟨⟨hP, hQ⟩, by simp only; rw [ha.1, ha.2]; exact huw⟩, rfl⟩
  apply not_mem_canon_of_avoid hπ (hI hG)
  rw [mem_canon]
  refine ⟨hp, fun ab hab' => ?_⟩
  simp only [tripleList, List.mem_cons, List.not_mem_nil, or_false] at hab'
  rcases hab' with rfl | rfl | rfl <;> rfl

/-- **FB's initial event**: avoiding loops and triple edges means no loops and multiplicity ≤ 2. -/
theorem fb_of_avoid {π : D.Pairing} (hπ : π ∈ LLL.avoid D.pairings (fun G => D.canon G) (D.loopEv ∪ D.tripleEv)) :
    D.loops π = 0 ∧ ∀ u w, D.mult π u w ≤ 2 := by
  classical
  have hp := pairings_of_avoid hπ
  have hl : D.loops π = 0 := by
    have h := card_loopPts hp
    have : D.loopPts π = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hpl
      simp only [loopPts, Finset.mem_filter, Finset.mem_univ, true_and] at hpl
      have hab : (p, π p) ∈ D.ptPairs := by
        simp only [ptPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hpl, (mem_pairings.1 hp p).2.symm⟩
      apply not_mem_canon_of_avoid hπ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hab))
      rw [mem_canon]
      exact ⟨hp, fun ab hab' => by simp only [List.mem_singleton] at hab'; rw [hab']⟩
    rw [this, Finset.card_empty] at h
    omega
  refine ⟨hl, fun u w => ?_⟩
  by_cases huw : u = w
  · rw [huw, mult_self_eq_zero hp hl]; omega
  · exact mult_le_two_of_avoid Finset.subset_union_right hπ huw

/-- **FB′'s initial event**: avoiding double loops and triple edges means at most one loop per vertex and non-loop
multiplicity ≤ 2. -/
theorem fbp_of_avoid {π : D.Pairing}
    (hπ : π ∈ LLL.avoid D.pairings (fun G => D.canon G) (D.dloopEv ∪ D.tripleEv)) :
    (∀ u, D.mult π u u ≤ 2) ∧ ∀ u w, u ≠ w → D.mult π u w ≤ 2 := by
  classical
  have hp := pairings_of_avoid hπ
  have hinv := fun x => (mem_pairings.1 hp x).1
  have hfix := fun x => (mem_pairings.1 hp x).2
  refine ⟨fun u => ?_, fun u w huw => mult_le_two_of_avoid Finset.subset_union_right hπ huw⟩
  by_contra hc
  push Not at hc
  set S := Finset.univ.filter fun p => D.owner p = u ∧ D.owner (π p) = u with hS
  have hSc : 2 < S.card := hc
  obtain ⟨a, ha⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  have hSa : ∀ x ∈ S, π x ∈ S := fun x hx => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hinv]; exact ⟨hx.2, hx.1⟩
  obtain ⟨c, hc', hca⟩ : ∃ c ∈ S, c ≠ a ∧ c ≠ π a := by
    by_contra hno
    push Not at hno
    have : S ⊆ {a, π a} := fun x hx => by
      by_cases h : x = a
      · simp [h]
      · simp [hno x hx h]
    have := (Finset.card_le_card this).trans Finset.card_le_two
    omega
  have hca' : π c ≠ a := fun h => hca.2 (by rw [← h, hinv])
  have hca'' : π c ≠ π a := fun h => hca.1 (by rw [← hinv c, h, hinv])
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hc'
  have ht : (a, π a, c, π c) ∈ D.D4 := by
    rw [mem_D4]
    refine ⟨ha.2.trans ha.1.symm, hc'.1.trans ha.1.symm, hc'.2.trans ha.1.symm, ?_⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
      not_false_eq_true]
    exact ⟨⟨(hfix a).symm, hca.1.symm, hca'.symm⟩, ⟨hca.2.symm, hca''.symm⟩, (hfix c).symm⟩
  apply not_mem_canon_of_avoid hπ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))
  rw [mem_canon]
  refine ⟨hp, fun ab hab' => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hab'
  rcases hab' with rfl | rfl <;> rfl

/-! ### Counting doubles and loops by canonical events -/

/-- The two pairs of a double `(p₁, p₃, p₂, p₄)`: `p₁p₂` and `p₃p₄`. -/
def dList (t : D.DSlot) : List (Fin D.M × Fin D.M) := [(t.1, t.2.2.1), (t.2.1, t.2.2.2)]

theorem dList_nodup {t : D.DSlot} (ht : t ∈ D.dtuples) : (pairPoints (D.dList t)).Nodup ∧ (D.dList t).length = 2 := by
  rw [mem_dtuples] at ht
  obtain ⟨h13, hne13, h24, hne24, huv⟩ := ht
  refine ⟨?_, rfl⟩
  have : pairPoints (D.dList t) = [t.1, t.2.2.1, t.2.1, t.2.2.2] := by simp [dList, pairPoints]
  rw [this]
  have hne : ∀ x y : Fin D.M, D.owner x = D.owner t.1 → D.owner y = D.owner t.2.2.1 → x ≠ y := fun x y hx hy h =>
    huv (by rw [← hx, ← hy, h])
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true]
  exact ⟨⟨hne _ _ rfl rfl, hne13, hne _ _ rfl h24.symm⟩, ⟨fun h => hne _ _ h13.symm rfl h.symm,
    fun h => hne24 h⟩, hne _ _ h13.symm h24.symm⟩

open Classical in
/-- **`4 j` doubled events contain a pairing with `j` doubles** (non-loop multiplicity ≤ 2). -/
theorem card_double_events {π : D.Pairing} (hπ : π ∈ D.pairings) (hoff : ∀ u w, u ≠ w → D.mult π u w ≤ 2) :
    (D.dtuples.filter fun t => π ∈ D.canon (D.dList t)).card = 4 * D.doubles π := by
  classical
  have hinv := fun x => (mem_pairings.1 hπ x).1
  set Pset := (Finset.univ : Finset (Fin D.M × Fin D.M)).filter fun ab => ab.1 ≠ ab.2 ∧
    D.owner ab.1 = D.owner ab.2 ∧ D.owner (π ab.1) = D.owner (π ab.2) ∧ D.owner ab.1 ≠ D.owner (π ab.1)
  have h1 : (D.dtuples.filter fun t => π ∈ D.canon (D.dList t)).card = Pset.card := by
    refine Finset.card_bij (fun t _ => (t.1, t.2.1)) (fun t ht => ?_) (fun a ha b hb h => ?_) (fun ab hab => ?_)
    · rw [Finset.mem_filter, mem_dtuples, mem_canon] at ht
      obtain ⟨⟨h13, hne13, h24, -, huv⟩, -, hc⟩ := ht
      have e1 := hc (t.1, t.2.2.1) (by simp [dList])
      have e3 := hc (t.2.1, t.2.2.2) (by simp [dList])
      simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only at e1 e3
      rw [e1, e3]
      exact ⟨hne13, h13, h24, huv⟩
    · rw [Finset.mem_filter, mem_canon] at ha hb
      have a1 := ha.2.2 (a.1, a.2.2.1) (by simp [dList])
      have a3 := ha.2.2 (a.2.1, a.2.2.2) (by simp [dList])
      have b1 := hb.2.2 (b.1, b.2.2.1) (by simp [dList])
      have b3 := hb.2.2 (b.2.1, b.2.2.2) (by simp [dList])
      simp only [Prod.mk.injEq] at h
      simp only at a1 a3 b1 b3
      exact Prod.ext h.1 (Prod.ext h.2 (Prod.ext (by rw [← a1, ← b1, h.1]) (by rw [← a3, ← b3, h.2])))
    · simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      refine ⟨(ab.1, ab.2, π ab.1, π ab.2), ?_, rfl⟩
      rw [Finset.mem_filter, mem_dtuples, mem_canon]
      refine ⟨⟨hab.2.1, hab.1, hab.2.2.1, fun h => hab.1 (by simp only at h; rw [← hinv ab.1, h, hinv]),
        hab.2.2.2⟩, hπ, ?_⟩
      intro cd hcd
      simp only [dList, List.mem_cons, List.not_mem_nil, or_false] at hcd
      rcases hcd with rfl | rfl <;> rfl
  rw [h1, ← card_double_points hπ]
  -- `|Pset| = |{a : a in a double}|`: each such `a` has exactly one partner `b`
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.card_filter]
  dsimp only
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hq : D.owner a ≠ D.owner (π a) ∧ D.mult π (D.owner a) (D.owner (π a)) = 2
  · rw [if_pos hq]
    have e : (∑ b, if a ≠ b ∧ D.owner a = D.owner b ∧ D.owner (π a) = D.owner (π b) ∧
        D.owner a ≠ D.owner (π a) then 1 else 0) =
        ∑ b, if a ≠ b ∧ D.owner a = D.owner b ∧ D.owner (π a) = D.owner (π b) then 1 else 0 :=
      Finset.sum_congr rfl fun b _ => by
        by_cases hb : a ≠ b ∧ D.owner a = D.owner b ∧ D.owner (π a) = D.owner (π b)
        · rw [if_pos ⟨hb.1, hb.2.1, hb.2.2, hq.1⟩, if_pos hb]
        · rw [if_neg (fun h => hb ⟨h.1, h.2.1, h.2.2.1⟩), if_neg hb]
    rw [e, ← Finset.card_filter, card_partner_in_double π a hq.2]
  · rw [if_neg hq]
    refine Finset.sum_eq_zero fun b _ => if_neg fun h => hq ⟨h.2.2.2, ?_⟩
    have h2 := two_le_mult π h.1 h.2.1 h.2.2.1
    have := hoff _ _ h.2.2.2
    omega

open Classical in
/-- **`2ℓ` loop events contain a pairing with `ℓ` loops.** -/
theorem card_loop_events {π : D.Pairing} (hπ : π ∈ D.pairings) :
    (D.ptPairs.filter fun ab => π ∈ D.canon [ab]).card = 2 * D.loops π := by
  classical
  rw [← card_loopPts hπ]
  refine Finset.card_bij (fun ab _ => ab.1) (fun ab hab => ?_) (fun a ha b hb h => ?_) (fun p hp => ?_)
  · rw [Finset.mem_filter, mem_canon] at hab
    have e := hab.2.2 ab (by simp)
    simp only [ptPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab
    simp only [loopPts, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [e]; exact hab.1.1
  · rw [Finset.mem_filter, mem_canon] at ha hb
    have ea := ha.2.2 a (by simp)
    have eb := hb.2.2 b (by simp)
    exact Prod.ext h (by rw [← ea, ← eb, h])
  · simp only [loopPts, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(p, π p), ?_, rfl⟩
    rw [Finset.mem_filter, mem_canon]
    refine ⟨?_, hπ, fun ab hab => ?_⟩
    · simp only [ptPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hp, (mem_pairings.1 hπ p).2.symm⟩
    · simp only [List.mem_singleton] at hab; rw [hab]

/-- Double counting of (pairing, event) incidences. -/
theorem sum_card_events_eq {α : Type*} (A : Finset D.Pairing) (T : Finset α) (L : α → List (Fin D.M × Fin D.M)) :
    ∑ π ∈ A, (T.filter fun t => π ∈ D.canon (L t)).card = ∑ t ∈ T, (D.canon (L t) ∩ A).card := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.card_filter]
  congr 1
  ext π
  simp [Finset.mem_filter, Finset.mem_inter, and_comm]

/-- **Markov's inequality**, counting form. -/
theorem card_filter_lt_mul_le {α : Type*} (A : Finset α) (f : α → ℕ) (J : ℕ) :
    (A.filter fun a => J < f a).card * (J + 1) ≤ ∑ a ∈ A, f a := by
  classical
  calc (A.filter fun a => J < f a).card * (J + 1) = ∑ _a ∈ A.filter (fun a => J < f a), (J + 1) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ a ∈ A.filter (fun a => J < f a), f a := Finset.sum_le_sum fun a ha => (Finset.mem_filter.1 ha).2
    _ ≤ ∑ a ∈ A, f a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _

/-! ### FB-INIT -/

theorem capJ_mul (hM : 1 ≤ D.M) : D.M2 ^ 2 ≤ (D.capJ + 1) * D.M ^ 2 := by
  have hpos : 0 < D.M ^ 2 := by positivity
  have h := Nat.div_add_mod (D.M2 ^ 2 + D.M ^ 2 - 1) (D.M ^ 2)
  have hr := Nat.mod_lt (D.M2 ^ 2 + D.M ^ 2 - 1) hpos
  unfold capJ
  set q := (D.M2 ^ 2 + D.M ^ 2 - 1) / D.M ^ 2
  have : D.M2 ^ 2 ≤ q * D.M ^ 2 := by
    have : D.M ^ 2 * q = q * D.M ^ 2 := mul_comm _ _
    omega
  nlinarith

theorem capL_mul (hM : 2 ≤ D.M) : 2 * D.M2 ≤ D.capL * (D.M - 1) := by
  have hpos : 0 < D.M - 1 := by omega
  have h := Nat.div_add_mod (2 * D.M2 + D.M - 2) (D.M - 1)
  have hr := Nat.mod_lt (2 * D.M2 + D.M - 2) hpos
  unfold capL
  set q := (2 * D.M2 + D.M - 2) / (D.M - 1)
  have : 2 * D.M2 ≤ q * (D.M - 1) := by
    have : (D.M - 1) * q = q * (D.M - 1) := mul_comm _ _
    omega
  nlinarith

open Classical in
/-- The conflict sum of a list with `k` pairs is at most `2k` times the per-point weight bound. -/
theorem conflict_le_of_through {I : Finset (List (Fin D.M × Fin D.M))} {δ : ℝ} (hδ : 0 ≤ δ)
    (hth : ∀ p, ∑ H ∈ I.filter (fun H => p ∈ pairPoints H), D.xw H ≤ δ) (G : List (Fin D.M × Fin D.M)) :
    ∑ H ∈ I.filter (fun H => ¬ Compat G H), D.xw H ≤ (2 * G.length : ℕ) * δ := by
  classical
  refine (conflict_sum_le I G).trans ?_
  refine (Finset.sum_le_sum fun p _ => hth p).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  gcongr
  have := List.toFinset_card_le (pairPoints G)
  rw [length_pairPoints] at this
  exact_mod_cast this

open Classical in
theorem sum_filter_union_le (A B : Finset (List (Fin D.M × Fin D.M))) (P : List (Fin D.M × Fin D.M) → Prop)
    [DecidablePred P] :
    ∑ H ∈ (A ∪ B).filter P, D.xw H ≤ ∑ H ∈ A.filter P, D.xw H + ∑ H ∈ B.filter P, D.xw H := by
  rw [Finset.filter_union]
  have hu := Finset.sum_union_inter (s₁ := A.filter P) (s₂ := B.filter P) (f := D.xw)
  have hi : 0 ≤ ∑ H ∈ A.filter P ∩ B.filter P, D.xw H := Finset.sum_nonneg fun H _ => xw_nonneg H
  linarith

theorem sum_union_le (A B : Finset (List (Fin D.M × Fin D.M))) :
    ∑ H ∈ A ∪ B, D.xw H ≤ ∑ H ∈ A, D.xw H + ∑ H ∈ B, D.xw H := by
  classical
  have hu := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := D.xw)
  have hi : 0 ≤ ∑ H ∈ A ∩ B, D.xw H := Finset.sum_nonneg fun H _ => xw_nonneg H
  linarith

theorem xw_two_eq (hM : 10 ≤ D.M) {G : List (Fin D.M × Fin D.M)} (hG : G.length = 2) :
    D.xw G / 2 = 1 / (((D.M : ℝ) - 1) * ((D.M : ℝ) - 3)) := by
  rw [xw_eq_of_length hG]
  have hM' : (10 : ℝ) ≤ D.M := by exact_mod_cast hM
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  norm_num
  have h1 : (D.M : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (D.M : ℝ) - 3 ≠ 0 := by linarith
  field_simp

theorem xw_one_eq (hM : 10 ≤ D.M) {G : List (Fin D.M × Fin D.M)} (hG : G.length = 1) :
    D.xw G / 2 = 1 / ((D.M : ℝ) - 1) := by
  rw [xw_eq_of_length hG]
  have hM' : (10 : ℝ) ≤ D.M := by exact_mod_cast hM
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  rw [Nat.cast_sub (by omega)]
  norm_num
  have h1 : (D.M : ℝ) - 1 ≠ 0 := by linarith
  field_simp

theorem pow_two_div_le (hM : 10 ≤ D.M) {k : ℕ} (hk : 1 ≤ k) : 2 * (2 / (D.M : ℝ)) ^ k ≤ 1 / 2 := by
  have hM' : (10 : ℝ) ≤ D.M := by exact_mod_cast hM
  have h0 : (0 : ℝ) ≤ 2 / D.M := by positivity
  have h1 : (2 : ℝ) / D.M ≤ 1 / 5 := by rw [div_le_iff₀ (by linarith)]; linarith
  have : (2 / (D.M : ℝ)) ^ k ≤ 2 / D.M := pow_le_of_le_one h0 (by linarith) (by omega)
  linarith

open Classical in
/-- **Lemma FB-INIT for FB** (III.2): with `δ` the weight of the bad events through a point, if `6δ ≤ 1/20` and
`M ≥ 100`, then the initial event of FB (no loops, multiplicity ≤ 2, at most `J` doubles) has probability at least
`0.7 · e^{−2W}`, where `W` bounds the total weight of the loops and triple edges. -/
theorem fb_init_ge (hM : 100 ≤ D.M) (hN : 0 < D.pairings.card)
    (hδ : 6 * (2 * D.maxDeg * (2 * (2 / (D.M : ℝ)) ^ 1) +
      ((2 * (3 * D.maxDeg ^ 2 * (D.M * D.maxDeg ^ 2)) : ℕ) : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 3)) ≤ 1 / 20) :
    7 / 10 * Real.exp (-(2 * ((D.M2 : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 1) +
      (((D.M * D.maxDeg ^ 2) ^ 2 : ℕ) : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 3)))) ≤
      ∑ k ∈ Finset.range (D.capJ + 1), ((D.fbStratum k).card : ℝ) / D.pairings.card := by
  classical
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 2 * D.maxDeg * (2 * (2 / (D.M : ℝ)) ^ 1) +
      ((2 * (3 * D.maxDeg ^ 2 * (D.M * D.maxDeg ^ 2)) : ℕ) : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 3) := ⟨_, rfl⟩
  rw [← hδdef] at hδ
  have hM10 : 10 ≤ D.M := by omega
  have hM' : (100 : ℝ) ≤ D.M := by exact_mod_cast hM
  have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
  have hNr : (0 : ℝ) < D.pairings.card := by exact_mod_cast hN
  obtain ⟨I, hI⟩ : ∃ I, I = D.loopEv ∪ D.tripleEv := ⟨_, rfl⟩
  have hspec : ∀ G ∈ I, (pairPoints G).Nodup ∧ 1 ≤ G.length ∧ G.length ≤ 3 := by
    intro G hG
    rw [hI] at hG
    rcases Finset.mem_union.1 hG with h | h
    · exact ⟨(loopEv_spec h).1, by rw [(loopEv_spec h).2]; norm_num⟩
    · exact ⟨(tripleEv_spec h).1, by rw [(tripleEv_spec h).2]; norm_num⟩
  have hth : ∀ p, ∑ H ∈ I.filter (fun H => p ∈ pairPoints H), D.xw H ≤ δ := fun p => by
    rw [hI, hδdef]
    exact (sum_filter_union_le _ _ _).trans (add_le_add (sum_loopEv_through hM10 p) (sum_tripleEv_through hM10 p))
  have hx : ∀ G ∈ I, D.xw G ≤ 1 / 2 := fun G hG =>
    (xw_le hM10 (hspec G hG).2.2).trans (pow_two_div_le hM10 (hspec G hG).2.1)
  have hconf : ∀ G ∈ I, ∑ H ∈ I.filter (fun H => ¬ Compat G H), D.xw H ≤ 1 / 2 := by
    intro G hG
    refine (conflict_le_of_through hδ0 hth G).trans ?_
    have : ((2 * G.length : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (show 2 * G.length ≤ 6 by have := (hspec G hG).2.2; omega)
    nlinarith
  obtain ⟨hA, hB⟩ := canon_lll I (fun G hG => (hspec G hG).1) hx hconf
  obtain ⟨av, hav⟩ : ∃ av, av = LLL.avoid D.pairings (fun G => D.canon G) I := ⟨_, rfl⟩
  rw [← hav] at hA hB
  -- the total weight
  have hW : ∑ G ∈ I, D.xw G ≤ (D.M2 : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 1) +
      (((D.M * D.maxDeg ^ 2) ^ 2 : ℕ) : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 3) := by
    rw [hI]
    exact (sum_union_le _ _).trans (add_le_add (sum_loopEv_le hM10) (sum_tripleEv_le hM10))
  have hav_ge : Real.exp (-(2 * ((D.M2 : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 1) +
      (((D.M * D.maxDeg ^ 2) ^ 2 : ℕ) : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 3)))) * D.pairings.card ≤ av.card := by
    refine le_trans ?_ hA
    gcongr
  -- avoiding pairings are in FB's strata
  have havs : ∀ π ∈ av, D.fbSystem.stratum π = some (D.doubles π) ∧ π ∈ D.pairings := by
    intro π hπ
    rw [hav] at hπ
    obtain ⟨hl, hm⟩ := fb_of_avoid (hI ▸ hπ)
    exact ⟨fb_stratum_iff.2 ⟨hl, hm, rfl⟩, pairings_of_avoid hπ⟩
  -- each double event is not much more likely given the avoidance
  have hev : ∀ t ∈ D.dtuples, ((D.canon (D.dList t) ∩ av).card : ℝ) ≤
      1 / (((D.M : ℝ) - 1) * ((D.M : ℝ) - 3)) * av.card * (20 / 19) := by
    intro t ht
    obtain ⟨hnd, hlen⟩ := dList_nodup ht
    have hb := hB (D.dList t) hnd
    have hc : ∑ H ∈ I.filter (fun H => ¬ Compat (D.dList t) H), D.xw H ≤ 1 / 20 := by
      refine (conflict_le_of_through hδ0 hth _).trans ?_
      rw [hlen]
      push_cast
      nlinarith
    have hcB := card_canon_eq_xw (D := D) hnd
    rw [xw_two_eq hM10 hlen] at hcB
    have hpos : (0 : ℝ) < ((D.M : ℝ) - 1) * ((D.M : ℝ) - 3) := by nlinarith
    have h1 : ((D.canon (D.dList t) ∩ av).card : ℝ) * (19 / 20) * D.pairings.card ≤
        1 / (((D.M : ℝ) - 1) * ((D.M : ℝ) - 3)) * D.pairings.card * av.card := by
      calc ((D.canon (D.dList t) ∩ av).card : ℝ) * (19 / 20) * D.pairings.card
          ≤ ((D.canon (D.dList t) ∩ av).card : ℝ) *
            (1 - ∑ H ∈ I.filter (fun H => ¬ Compat (D.dList t) H), D.xw H) * D.pairings.card := by
            gcongr; linarith
        _ ≤ (D.canon (D.dList t)).card * av.card := hb
        _ ≤ _ := by gcongr
    have h2 : ((D.canon (D.dList t) ∩ av).card : ℝ) * (19 / 20) ≤
        1 / (((D.M : ℝ) - 1) * ((D.M : ℝ) - 3)) * av.card := by
      have := le_of_mul_le_mul_right (a := (D.pairings.card : ℝ))
        (by linarith [h1] : ((D.canon (D.dList t) ∩ av).card : ℝ) * (19 / 20) * D.pairings.card ≤
          (1 / (((D.M : ℝ) - 1) * ((D.M : ℝ) - 3)) * av.card) * D.pairings.card) hNr
      exact this
    linarith
  -- Markov for the doubles
  have hsum : ((∑ π ∈ av, 4 * D.doubles π : ℕ) : ℝ) ≤
      D.dtuples.card * (1 / (((D.M : ℝ) - 1) * ((D.M : ℝ) - 3)) * av.card * (20 / 19)) := by
    have e1 : ∑ π ∈ av, 4 * D.doubles π = ∑ π ∈ av, (D.dtuples.filter fun t => π ∈ D.canon (D.dList t)).card :=
      Finset.sum_congr rfl fun π hπ => by
        obtain ⟨hst, hp⟩ := havs π hπ
        have hm := (fb_stratum_iff.1 hst).2.1
        rw [card_double_events hp fun u w _ => hm u w]
    rw [e1, sum_card_events_eq]
    push_cast
    calc (∑ t ∈ D.dtuples, ((D.canon (D.dList t) ∩ av).card : ℝ))
        ≤ ∑ _t ∈ D.dtuples, 1 / (((D.M : ℝ) - 1) * ((D.M : ℝ) - 3)) * av.card * (20 / 19) :=
          Finset.sum_le_sum hev
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmk := card_filter_lt_mul_le av D.doubles D.capJ
  have hcj := capJ_mul (D := D) (by omega)
  have hdt : D.dtuples.card ≤ D.M2 ^ 2 := by have := card_dtuples (D := D); omega
  -- the bad part is at most `3/10` of the avoiding pairings
  have hbad : ((av.filter fun π => D.capJ < D.doubles π).card : ℝ) ≤ 3 / 10 * av.card := by
    have hmk' : ((av.filter fun π => D.capJ < D.doubles π).card : ℝ) * (4 * (D.capJ + 1)) ≤
        ((∑ π ∈ av, 4 * D.doubles π : ℕ) : ℝ) := by
      have : (av.filter fun π => D.capJ < D.doubles π).card * (4 * (D.capJ + 1)) ≤ ∑ π ∈ av, 4 * D.doubles π := by
        rw [← Finset.mul_sum]; nlinarith
      exact_mod_cast this
    have hdt' : (D.dtuples.card : ℝ) ≤ (D.capJ + 1) * (D.M : ℝ) ^ 2 := by
      have : D.dtuples.card ≤ (D.capJ + 1) * D.M ^ 2 := hdt.trans hcj
      exact_mod_cast this
    have hpos : (0 : ℝ) < ((D.M : ℝ) - 1) * ((D.M : ℝ) - 3) := by nlinarith
    have hJ : (0 : ℝ) < D.capJ + 1 := by positivity
    have hav0 : (0 : ℝ) ≤ av.card := by positivity
    have key : (D.dtuples.card : ℝ) * (1 / (((D.M : ℝ) - 1) * ((D.M : ℝ) - 3)) * av.card * (20 / 19)) ≤
        3 / 10 * av.card * (4 * (D.capJ + 1)) := by
      rw [show (D.dtuples.card : ℝ) * (1 / (((D.M : ℝ) - 1) * ((D.M : ℝ) - 3)) * av.card * (20 / 19)) =
        (D.dtuples.card : ℝ) * av.card * 20 / (19 * (((D.M : ℝ) - 1) * ((D.M : ℝ) - 3))) by field_simp]
      rw [div_le_iff₀ (by positivity)]
      have hM2 : (D.M : ℝ) ^ 2 * 200 ≤ 228 * (((D.M : ℝ) - 1) * ((D.M : ℝ) - 3)) := by nlinarith
      have h1 := mul_le_mul_of_nonneg_right hdt' hav0
      have h2 := mul_le_mul_of_nonneg_left hM2 (show (0 : ℝ) ≤ (D.capJ + 1) * av.card by positivity)
      linarith
    have := hmk'.trans (hsum.trans key)
    exact le_of_mul_le_mul_right this (by positivity)
  -- the initial event contains the avoiding pairings with at most `J` doubles
  have hinit : (av.card : ℝ) - (av.filter fun π => D.capJ < D.doubles π).card ≤
      ∑ k ∈ Finset.range (D.capJ + 1), ((D.fbStratum k).card : ℝ) := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := av) (fun π => D.capJ < D.doubles π)
    have hsub : av.filter (fun π => ¬ D.capJ < D.doubles π) ⊆
        (Finset.range (D.capJ + 1)).biUnion D.fbStratum := by
      intro π hπ
      rw [Finset.mem_filter] at hπ
      obtain ⟨hst, hp⟩ := havs π hπ.1
      refine Finset.mem_biUnion.2 ⟨D.doubles π, Finset.mem_range.2 (by omega), ?_⟩
      simp only [fbStratum, Finset.mem_filter]
      exact ⟨hp, hst⟩
    have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h' : ((av.filter fun π => ¬ D.capJ < D.doubles π).card : ℝ) ≤
        ∑ k ∈ Finset.range (D.capJ + 1), ((D.fbStratum k).card : ℝ) := by exact_mod_cast this
    have hs' : ((av.filter fun π => D.capJ < D.doubles π).card : ℝ) +
        (av.filter fun π => ¬ D.capJ < D.doubles π).card = av.card := by exact_mod_cast hsplit
    linarith
  rw [← Finset.sum_div, le_div_iff₀ hNr]
  nlinarith

open Classical in
/-- **Lemma FB-INIT for FB′** (III.2): with `δ′` the weight of the bad events through a point, if `6δ′ ≤ 1/20` and
`M ≥ 100`, then FB′'s initial event (at most one loop per vertex, non-loop multiplicity ≤ 2, at most `L₀` loops and
`J` doubles) has probability at least `0.4 · e^{−2W′}`, where `W′` bounds the total weight of the double loops and
triple edges. -/
theorem fbp_init_ge (hM : 100 ≤ D.M) (hN : 0 < D.pairings.card)
    (hδ : 6 * (4 * D.maxDeg ^ 3 * (2 * (2 / (D.M : ℝ)) ^ 2) +
      ((2 * (3 * D.maxDeg ^ 2 * (D.M * D.maxDeg ^ 2)) : ℕ) : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 3)) ≤ 1 / 20) :
    2 / 5 * Real.exp (-(2 * (((D.M * D.maxDeg ^ 3 : ℕ) : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 2) +
      (((D.M * D.maxDeg ^ 2) ^ 2 : ℕ) : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 3)))) ≤
      ∑ j ∈ Finset.range (D.capJ + 1), ∑ l ∈ Finset.range (D.capL + 1),
        ((D.fbpStratum l j).card : ℝ) / D.pairings.card := by
  classical
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 4 * D.maxDeg ^ 3 * (2 * (2 / (D.M : ℝ)) ^ 2) +
      ((2 * (3 * D.maxDeg ^ 2 * (D.M * D.maxDeg ^ 2)) : ℕ) : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 3) := ⟨_, rfl⟩
  rw [← hδdef] at hδ
  have hM10 : 10 ≤ D.M := by omega
  have hM' : (100 : ℝ) ≤ D.M := by exact_mod_cast hM
  have hδ0 : 0 ≤ δ := by rw [hδdef]; positivity
  have hNr : (0 : ℝ) < D.pairings.card := by exact_mod_cast hN
  obtain ⟨I, hI⟩ : ∃ I, I = D.dloopEv ∪ D.tripleEv := ⟨_, rfl⟩
  have hspec : ∀ G ∈ I, (pairPoints G).Nodup ∧ 1 ≤ G.length ∧ G.length ≤ 3 := by
    intro G hG
    rw [hI] at hG
    rcases Finset.mem_union.1 hG with h | h
    · exact ⟨(dloopEv_spec h).1, by rw [(dloopEv_spec h).2]; norm_num⟩
    · exact ⟨(tripleEv_spec h).1, by rw [(tripleEv_spec h).2]; norm_num⟩
  have hth : ∀ p, ∑ H ∈ I.filter (fun H => p ∈ pairPoints H), D.xw H ≤ δ := fun p => by
    rw [hI, hδdef]
    exact (sum_filter_union_le _ _ _).trans (add_le_add (sum_dloopEv_through hM10 p) (sum_tripleEv_through hM10 p))
  have hx : ∀ G ∈ I, D.xw G ≤ 1 / 2 := fun G hG =>
    (xw_le hM10 (hspec G hG).2.2).trans (pow_two_div_le hM10 (hspec G hG).2.1)
  have hconf : ∀ G ∈ I, ∑ H ∈ I.filter (fun H => ¬ Compat G H), D.xw H ≤ 1 / 2 := by
    intro G hG
    refine (conflict_le_of_through hδ0 hth G).trans ?_
    have : ((2 * G.length : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (show 2 * G.length ≤ 6 by have := (hspec G hG).2.2; omega)
    nlinarith
  obtain ⟨hA, hB⟩ := canon_lll I (fun G hG => (hspec G hG).1) hx hconf
  obtain ⟨av, hav⟩ : ∃ av, av = LLL.avoid D.pairings (fun G => D.canon G) I := ⟨_, rfl⟩
  rw [← hav] at hA hB
  have hW : ∑ G ∈ I, D.xw G ≤ ((D.M * D.maxDeg ^ 3 : ℕ) : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 2) +
      (((D.M * D.maxDeg ^ 2) ^ 2 : ℕ) : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 3) := by
    rw [hI]
    exact (sum_union_le _ _).trans (add_le_add (sum_dloopEv_le hM10) (sum_tripleEv_le hM10))
  have hav_ge : Real.exp (-(2 * (((D.M * D.maxDeg ^ 3 : ℕ) : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 2) +
      (((D.M * D.maxDeg ^ 2) ^ 2 : ℕ) : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 3)))) * D.pairings.card ≤ av.card := by
    refine le_trans ?_ hA
    gcongr
  have havs : ∀ π ∈ av, D.fbpSystem.stratum π = some (D.loops π, D.doubles π) ∧ π ∈ D.pairings := by
    intro π hπ
    rw [hav] at hπ
    exact ⟨fbp_stratum_iff.2 ⟨fbp_of_avoid (hI ▸ hπ), rfl, rfl⟩, pairings_of_avoid hπ⟩
  have hpos : (0 : ℝ) < ((D.M : ℝ) - 1) * ((D.M : ℝ) - 3) := by nlinarith
  have hpos1 : (0 : ℝ) < (D.M : ℝ) - 1 := by linarith
  have hav0 : (0 : ℝ) ≤ av.card := by positivity
  -- a canonical event of `k ≤ 2` pairs given the avoidance
  have hcond : ∀ B : List (Fin D.M × Fin D.M), (pairPoints B).Nodup → B.length ≤ 2 →
      ((D.canon B ∩ av).card : ℝ) ≤ D.xw B / 2 * av.card * (20 / 19) := by
    intro B hnd hlen
    have hb := hB B hnd
    have hc : ∑ H ∈ I.filter (fun H => ¬ Compat B H), D.xw H ≤ 1 / 20 := by
      refine (conflict_le_of_through hδ0 hth _).trans ?_
      have : ((2 * B.length : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show 2 * B.length ≤ 4 by omega)
      nlinarith
    have hcB := card_canon_eq_xw (D := D) hnd
    have hx0 := xw_nonneg (D := D) B
    have h1 : ((D.canon B ∩ av).card : ℝ) * (19 / 20) * D.pairings.card ≤
        (D.xw B / 2 * av.card) * D.pairings.card := by
      calc ((D.canon B ∩ av).card : ℝ) * (19 / 20) * D.pairings.card
          ≤ ((D.canon B ∩ av).card : ℝ) * (1 - ∑ H ∈ I.filter (fun H => ¬ Compat B H), D.xw H) *
            D.pairings.card := by gcongr; linarith
        _ ≤ (D.canon B).card * av.card := hb
        _ ≤ (D.xw B / 2 * D.pairings.card) * av.card := by gcongr
        _ = _ := by ring
    have h2 := le_of_mul_le_mul_right h1 hNr
    linarith
  -- Markov for the doubles
  have hbadD : ((av.filter fun π => D.capJ < D.doubles π).card : ℝ) ≤ 3 / 10 * av.card := by
    have hsum : ((∑ π ∈ av, 4 * D.doubles π : ℕ) : ℝ) ≤
        D.dtuples.card * (1 / (((D.M : ℝ) - 1) * ((D.M : ℝ) - 3)) * av.card * (20 / 19)) := by
      have e1 : ∑ π ∈ av, 4 * D.doubles π =
          ∑ π ∈ av, (D.dtuples.filter fun t => π ∈ D.canon (D.dList t)).card :=
        Finset.sum_congr rfl fun π hπ => by
          obtain ⟨hst, hp⟩ := havs π hπ
          rw [card_double_events hp (fbp_stratum_iff.1 hst).1.2]
      rw [e1, sum_card_events_eq]
      push_cast
      calc (∑ t ∈ D.dtuples, ((D.canon (D.dList t) ∩ av).card : ℝ))
          ≤ ∑ _t ∈ D.dtuples, 1 / (((D.M : ℝ) - 1) * ((D.M : ℝ) - 3)) * av.card * (20 / 19) :=
            Finset.sum_le_sum fun t ht => by
              obtain ⟨hnd, hlen⟩ := dList_nodup ht
              have := hcond _ hnd hlen.le
              rwa [xw_two_eq hM10 hlen] at this
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcj := capJ_mul (D := D) (by omega)
    have hdt : D.dtuples.card ≤ D.M2 ^ 2 := by have := card_dtuples (D := D); omega
    have hmk' : ((av.filter fun π => D.capJ < D.doubles π).card : ℝ) * (4 * (D.capJ + 1)) ≤
        ((∑ π ∈ av, 4 * D.doubles π : ℕ) : ℝ) := by
      have := card_filter_lt_mul_le av D.doubles D.capJ
      have : (av.filter fun π => D.capJ < D.doubles π).card * (4 * (D.capJ + 1)) ≤ ∑ π ∈ av, 4 * D.doubles π := by
        rw [← Finset.mul_sum]; nlinarith
      exact_mod_cast this
    have hdt' : (D.dtuples.card : ℝ) ≤ (D.capJ + 1) * (D.M : ℝ) ^ 2 := by
      have : D.dtuples.card ≤ (D.capJ + 1) * D.M ^ 2 := hdt.trans hcj
      exact_mod_cast this
    have key : (D.dtuples.card : ℝ) * (1 / (((D.M : ℝ) - 1) * ((D.M : ℝ) - 3)) * av.card * (20 / 19)) ≤
        3 / 10 * av.card * (4 * (D.capJ + 1)) := by
      rw [show (D.dtuples.card : ℝ) * (1 / (((D.M : ℝ) - 1) * ((D.M : ℝ) - 3)) * av.card * (20 / 19)) =
        (D.dtuples.card : ℝ) * av.card * 20 / (19 * (((D.M : ℝ) - 1) * ((D.M : ℝ) - 3))) by field_simp]
      rw [div_le_iff₀ (by positivity)]
      have hM2 : (D.M : ℝ) ^ 2 * 200 ≤ 228 * (((D.M : ℝ) - 1) * ((D.M : ℝ) - 3)) := by nlinarith
      have h1 := mul_le_mul_of_nonneg_right hdt' hav0
      have h2 := mul_le_mul_of_nonneg_left hM2 (show (0 : ℝ) ≤ (D.capJ + 1) * av.card by positivity)
      linarith
    have := hmk'.trans (hsum.trans key)
    exact le_of_mul_le_mul_right this (by positivity)
  -- Markov for the loops
  have hbadL : ((av.filter fun π => D.capL < D.loops π).card : ℝ) ≤ 3 / 10 * av.card := by
    have hsum : ((∑ π ∈ av, 2 * D.loops π : ℕ) : ℝ) ≤ D.ptPairs.card * (1 / ((D.M : ℝ) - 1) * av.card * (20 / 19)) := by
      have e1 : ∑ π ∈ av, 2 * D.loops π = ∑ π ∈ av, (D.ptPairs.filter fun ab => π ∈ D.canon [ab]).card :=
        Finset.sum_congr rfl fun π hπ => by rw [card_loop_events (havs π hπ).2]
      rw [e1, sum_card_events_eq (L := fun ab => [ab])]
      push_cast
      calc (∑ ab ∈ D.ptPairs, ((D.canon [ab] ∩ av).card : ℝ))
          ≤ ∑ _ab ∈ D.ptPairs, 1 / ((D.M : ℝ) - 1) * av.card * (20 / 19) :=
            Finset.sum_le_sum fun ab hab => by
              have hnd : (pairPoints [ab]).Nodup := by
                simp only [ptPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab
                simp [pairPoints, hab.2]
              have := hcond _ hnd (by simp)
              rwa [xw_one_eq hM10 (by simp)] at this
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcl := capL_mul (D := D) (by omega)
    have hmk' : ((av.filter fun π => D.capL < D.loops π).card : ℝ) * (2 * (D.capL + 1)) ≤
        ((∑ π ∈ av, 2 * D.loops π : ℕ) : ℝ) := by
      have := card_filter_lt_mul_le av D.loops D.capL
      have : (av.filter fun π => D.capL < D.loops π).card * (2 * (D.capL + 1)) ≤ ∑ π ∈ av, 2 * D.loops π := by
        rw [← Finset.mul_sum]; nlinarith
      exact_mod_cast this
    have hpp : (D.ptPairs.card : ℝ) * 2 ≤ (D.capL + 1) * ((D.M : ℝ) - 1) := by
      have h' : (D.M2 : ℝ) * 2 ≤ D.capL * ((D.M : ℝ) - 1) := by
        have : 2 * D.M2 ≤ D.capL * (D.M - 1) := hcl
        have h'' : ((2 * D.M2 : ℕ) : ℝ) ≤ ((D.capL * (D.M - 1) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast [Nat.cast_sub (show 1 ≤ D.M by omega)] at h''
        linarith
      rw [card_ptPairs]
      nlinarith
    have key : (D.ptPairs.card : ℝ) * (1 / ((D.M : ℝ) - 1) * av.card * (20 / 19)) ≤
        3 / 10 * av.card * (2 * (D.capL + 1)) := by
      rw [show (D.ptPairs.card : ℝ) * (1 / ((D.M : ℝ) - 1) * av.card * (20 / 19)) =
        (D.ptPairs.card : ℝ) * av.card * 20 / (19 * ((D.M : ℝ) - 1)) by field_simp]
      rw [div_le_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right hpp hav0
      nlinarith
    have := hmk'.trans (hsum.trans key)
    exact le_of_mul_le_mul_right this (by positivity)
  -- the initial event
  have hinit : (av.card : ℝ) - (av.filter fun π => D.capJ < D.doubles π).card -
      (av.filter fun π => D.capL < D.loops π).card ≤
      ∑ j ∈ Finset.range (D.capJ + 1), ∑ l ∈ Finset.range (D.capL + 1), ((D.fbpStratum l j).card : ℝ) := by
    have hsub : av.filter (fun π => ¬ D.capJ < D.doubles π ∧ ¬ D.capL < D.loops π) ⊆
        ((Finset.range (D.capJ + 1)) ×ˢ (Finset.range (D.capL + 1))).biUnion fun jl => D.fbpStratum jl.2 jl.1 := by
      intro π hπ
      rw [Finset.mem_filter] at hπ
      obtain ⟨hst, hp⟩ := havs π hπ.1
      refine Finset.mem_biUnion.2 ⟨(D.doubles π, D.loops π), Finset.mem_product.2
        ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩, ?_⟩
      simp only [fbpStratum, Finset.mem_filter]
      exact ⟨hp, hst⟩
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    rw [Finset.sum_product] at h1
    have h1' : ((av.filter fun π => ¬ D.capJ < D.doubles π ∧ ¬ D.capL < D.loops π).card : ℝ) ≤
        ∑ j ∈ Finset.range (D.capJ + 1), ∑ l ∈ Finset.range (D.capL + 1), ((D.fbpStratum l j).card : ℝ) := by
      exact_mod_cast h1
    have hu : av ⊆ (av.filter fun π => ¬ D.capJ < D.doubles π ∧ ¬ D.capL < D.loops π) ∪
        ((av.filter fun π => D.capJ < D.doubles π) ∪ (av.filter fun π => D.capL < D.loops π)) := by
      intro π hπ
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h1 : D.capJ < D.doubles π
      · exact Or.inr (Or.inl ⟨hπ, h1⟩)
      by_cases h2 : D.capL < D.loops π
      · exact Or.inr (Or.inr ⟨hπ, h2⟩)
      exact Or.inl ⟨hπ, h1, h2⟩
    have hc1 := Finset.card_le_card hu
    have hc2 := Finset.card_union_le (av.filter fun π => ¬ D.capJ < D.doubles π ∧ ¬ D.capL < D.loops π)
      ((av.filter fun π => D.capJ < D.doubles π) ∪ (av.filter fun π => D.capL < D.loops π))
    have hc3 := Finset.card_union_le (av.filter fun π => D.capJ < D.doubles π) (av.filter fun π => D.capL < D.loops π)
    have hc : av.card ≤ (av.filter fun π => ¬ D.capJ < D.doubles π ∧ ¬ D.capL < D.loops π).card +
        ((av.filter fun π => D.capJ < D.doubles π).card + (av.filter fun π => D.capL < D.loops π).card) := by omega
    have hc' : (av.card : ℝ) ≤ (av.filter fun π => ¬ D.capJ < D.doubles π ∧ ¬ D.capL < D.loops π).card +
        ((av.filter fun π => D.capJ < D.doubles π).card + (av.filter fun π => D.capL < D.loops π).card) := by
      exact_mod_cast hc
    linarith
  simp_rw [← Finset.sum_div]
  rw [le_div_iff₀ hNr]
  nlinarith

end DegSeq

end RegularSampling
