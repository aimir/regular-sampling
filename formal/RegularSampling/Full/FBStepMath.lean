/-
  M5, switching samplers: the machine's tests are FB's. Codes `t < M⁴` are the d-switching slots; the slot test is
  membership in `dslots`, the validity test is `dvalid`, the array writes are `repair`, and the inverse test is
  `DInvOK` — so the inverse scan counts `bcount` (`fb_bcount_eq`).
-/
import RegularSampling.Full.FBStepScan
import RegularSampling.Graph.BcountExact

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp

noncomputable section

/-! ### Codes of four points -/

/-- The code of four numbers below `m`. -/
def enc4 (m a b c d : ℕ) : ℕ := a + m * (b + m * (c + m * d))

theorem div_mod_digit {m a x : ℕ} (ha : a < m) : (a + m * x) % m = a ∧ (a + m * x) / m = x := by
  have hm : 0 < m := by omega
  refine ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha], ?_⟩
  rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt ha, zero_add]

theorem dec_enc4 {m a b c d : ℕ} (ha : a < m) (hb : b < m) (hc : c < m) (hd : d < m) :
    dA m (enc4 m a b c d) = a ∧ dB m (enc4 m a b c d) = b ∧ dC m (enc4 m a b c d) = c ∧
      dD m (enc4 m a b c d) = d := by
  obtain ⟨e1, e2⟩ := div_mod_digit (x := b + m * (c + m * d)) ha
  obtain ⟨e3, e4⟩ := div_mod_digit (x := c + m * d) hb
  obtain ⟨e5, e6⟩ := div_mod_digit (x := d) hc
  unfold dA dB dC dD enc4
  rw [e2, e4, e6]
  exact ⟨e1, e3, e5, Nat.mod_eq_of_lt hd⟩

theorem enc4_lt {m a b c d : ℕ} (ha : a < m) (hb : b < m) (hc : c < m) (hd : d < m) : enc4 m a b c d < m ^ 4 := by
  unfold enc4
  have h1 : c + m * d < m * m := by nlinarith
  have h2 : b + m * (c + m * d) < m * (m * m) := by nlinarith
  have h3 : a + m * (b + m * (c + m * d)) < m * (m * (m * m)) := by nlinarith
  calc _ < m * (m * (m * m)) := h3
    _ = m ^ 4 := by ring

theorem enc4_dec {m t : ℕ} (ht : t < m ^ 4) : enc4 m (dA m t) (dB m t) (dC m t) (dD m t) = t := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at ht
    · exact h
  have hlt : t / m / m / m < m := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc t < m ^ 4 := ht
      _ = m * (m * m) * m := by ring
      _ = _ := by ring
  unfold enc4 dA dB dC dD
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_add_div (t / m / m) m, Nat.mod_add_div (t / m) m, Nat.mod_add_div t m]

theorem digits_lt {m t : ℕ} (ht : t < m ^ 4) : dA m t < m ∧ dB m t < m ∧ dC m t < m ∧ dD m t < m := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at ht
    · exact h
  exact ⟨Nat.mod_lt _ hm, Nat.mod_lt _ hm, Nat.mod_lt _ hm, Nat.mod_lt _ hm⟩

section Codes

variable {n : ℕ} (D : DegSeq n)

/-- The code of a slot. -/
def encZ (z : D.DSlot) : ℕ := enc4 D.M z.1 z.2.1 z.2.2.1 z.2.2.2

theorem encZ_lt (z : D.DSlot) : encZ D z < D.M ^ 4 := enc4_lt z.1.2 z.2.1.2 z.2.2.1.2 z.2.2.2.2

theorem dec_encZ (z : D.DSlot) : dA D.M (encZ D z) = z.1 ∧ dB D.M (encZ D z) = z.2.1 ∧ dC D.M (encZ D z) = z.2.2.1 ∧
    dD D.M (encZ D z) = z.2.2.2 := dec_enc4 z.1.2 z.2.1.2 z.2.2.1.2 z.2.2.2.2

theorem encZ_inj : Function.Injective (encZ D) := by
  intro z z' h
  obtain ⟨a1, a2, a3, a4⟩ := dec_encZ D z
  obtain ⟨b1, b2, b3, b4⟩ := dec_encZ D z'
  rw [h] at a1 a2 a3 a4
  exact Prod.ext (Fin.ext (a1.symm.trans b1)) (Prod.ext (Fin.ext (a2.symm.trans b2))
    (Prod.ext (Fin.ext (a3.symm.trans b3)) (Fin.ext (a4.symm.trans b4))))

/-- The slot of a code. -/
def decZ {t : ℕ} (ht : t < D.M ^ 4) : D.DSlot :=
  (⟨dA D.M t, (digits_lt ht).1⟩, ⟨dB D.M t, (digits_lt ht).2.1⟩, ⟨dC D.M t, (digits_lt ht).2.2.1⟩,
    ⟨dD D.M t, (digits_lt ht).2.2.2⟩)

theorem encZ_decZ {t : ℕ} (ht : t < D.M ^ 4) : encZ D (decZ D ht) = t := enc4_dec ht

/-- **Counting codes** is counting slots. -/
theorem count_codes (P : D.DSlot → Prop) [DecidablePred P] (pr : ℕ → Bool) (hpr : ∀ z, pr (encZ D z) = decide (P z)) :
    Nat.count (fun t => pr t = true) (D.M ^ 4) = (Finset.univ.filter P).card := by
  rw [Nat.count_eq_card_filter_range]
  symm
  refine Finset.card_bij (fun z _ => encZ D z) (fun z hz => ?_) (fun z _ z' _ h => encZ_inj D h) (fun t ht => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨encZ_lt D z, by rw [hpr]; simpa using hz⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at ht
    refine ⟨decZ D ht.1, ?_, encZ_decZ D ht.1⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := ht.2
    rw [← encZ_decZ D ht.1, hpr] at this
    simpa using this

/-- **Selecting** the code of a slot by its rank. -/
theorem scSel_count (pr : ℕ → Bool) (z : D.DSlot) (hz : pr (encZ D z) = true) :
    scSel pr (Nat.count (fun t => pr t = true) (encZ D z)) (D.M ^ 4) = encZ D z := by
  unfold scSel
  rw [if_pos (Nat.count_strict_mono hz (encZ_lt D z)), Nat.nth_count hz]

end Codes

/-! ### Slots and validity -/

theorem nat_mul_eq_one {a b : ℕ} : a * b = 1 ↔ a = 1 ∧ b = 1 :=
  ⟨fun h => ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

theorem toNat_mul (p q : Prop) [Decidable p] [Decidable q] :
    (decide p).toNat * (decide q).toNat = (decide (p ∧ q)).toNat := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

section Tests

variable {n : ℕ} (D : DegSeq n) (π : D.Pairing)

theorem own_rd (p : Fin D.M) : rd (arr (n + 1) D.ownN D.M) (n + 1) p = (D.owner p : ℕ) := by
  rw [rd_ow D p.2, D.ownN_val p]

theorem own_rd_pext (p : Fin D.M) : rd (arr (n + 1) D.ownN D.M) (n + 1) (D.pext π p) = (D.owner (π p) : ℕ) := by
  rw [D.pext_lt π p, own_rd]

theorem mcnt_owner (u w : Fin n) :
    mcnt D.M (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (arr (n + 1) D.ownN D.M) (n + 1) u w = D.mult π u w := by
  rw [mcnt_eq D π, ← DegSeq.mult_eq_multN]

/-- **The slot test is membership in `dslots`.** -/
theorem slotC_eq (z : D.DSlot) :
    slotC D.M (D.pext π) (arr (n + 1) D.ownN D.M) n (encZ D z) = (decide (z ∈ D.dslots π)).toNat := by
  classical
  obtain ⟨e1, e2, -, -⟩ := dec_encZ D z
  unfold slotC slotV
  rw [e1, e2, own_rd, own_rd, own_rd_pext, own_rd_pext, mcnt_owner]
  simp only [toNat_mul]
  congr 1
  simp only [DegSeq.dslots, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.val_inj]
  exact decide_eq_decide.2 (by tauto)

open Classical in
/-- **The validity test is `dvalid`.** -/
theorem validV_eq (z : D.DSlot) :
    validV D.M (arr (D.M + 1) (D.pext π) D.M) (arr (n + 1) D.ownN D.M) n
      (rd (arr (n + 1) D.ownN D.M) (n + 1) z.1) (rd (arr (n + 1) D.ownN D.M) (n + 1) (D.pext π z.1))
      (rd (arr (n + 1) D.ownN D.M) (n + 1) z.2.2.1) (rd (arr (n + 1) D.ownN D.M) (n + 1) (D.pext π z.2.2.1))
      (rd (arr (n + 1) D.ownN D.M) (n + 1) z.2.2.2) (rd (arr (n + 1) D.ownN D.M) (n + 1) (D.pext π z.2.2.2)) =
      (decide (D.dvalid π z)).toNat := by
  classical
  unfold validV
  rw [own_rd, own_rd, own_rd, own_rd_pext, own_rd_pext, own_rd_pext, mcnt_owner, mcnt_owner, mcnt_owner,
    mcnt_owner, mcnt_owner, mcnt_owner]
  simp only [toNat_mul]
  congr 1
  simp only [DegSeq.dvalid, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, ne_eq, Fin.val_inj]
  exact decide_eq_decide.2 (by tauto)

end Tests

/-! ### Re-pairing -/

section Repair

open DegSeq

variable {n : ℕ} (D : DegSeq n)

/-- The re-paired pairs of a d-switching at `z`. -/
def dList (π : D.Pairing) (z : D.DSlot) : List (Fin D.M × Fin D.M) :=
  [(z.1, z.2.2.1), (z.2.1, z.2.2.2), (π z.1, π z.2.2.1), (π z.2.1, π z.2.2.2)]

theorem pairPoints_dList (π : D.Pairing) (z : D.DSlot) : pairPoints (dList D π z) =
    [z.1, z.2.2.1, z.2.1, z.2.2.2, π z.1, π z.2.2.1, π z.2.1, π z.2.2.2] := by
  simp [dList, pairPoints]

/-- **The array writes are the re-pairing** (with eight distinct points). -/
theorem pext_repair (π : D.Pairing) (z : D.DSlot) (hnd : (pairPoints (dList D π z)).Nodup) :
    ∀ t < D.M, D.pext (D.repair π (dList D π z)) t = repF (D.pext π) z.1 z.2.1 z.2.2.1 z.2.2.2 t := by
  intro t ht
  have hnd' := hnd
  rw [pairPoints_dList] at hnd'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at hnd'
  obtain ⟨⟨n1, n2, n3, n4, n5, n6, n7⟩, ⟨n8, n9, n10, n11, n12, n13⟩, ⟨n14, n15, n16, n17, n18⟩, ⟨n19, n20, n21, n22⟩,
    ⟨n23, n24, n25⟩, ⟨n26, n27⟩, n28⟩ := hnd'
  have hv : ∀ {p q : Fin D.M}, p ≠ q → (p : ℕ) ≠ q := fun h e => h (Fin.ext e)
  have v1 := hv n1; have v2 := hv n2; have v3 := hv n3; have v4 := hv n4; have v5 := hv n5; have v6 := hv n6
  have v7 := hv n7; have v8 := hv n8; have v9 := hv n9; have v10 := hv n10; have v11 := hv n11; have v12 := hv n12
  have v13 := hv n13; have v14 := hv n14; have v15 := hv n15; have v16 := hv n16; have v17 := hv n17
  have v18 := hv n18; have v19 := hv n19; have v20 := hv n20; have v21 := hv n21; have v22 := hv n22
  have v23 := hv n23; have v24 := hv n24; have v25 := hv n25; have v26 := hv n26; have v27 := hv n27
  have v28 := hv n28
  obtain ⟨p, rfl⟩ : ∃ p : Fin D.M, (p : ℕ) = t := ⟨⟨t, ht⟩, rfl⟩
  rw [D.pext_lt]
  simp only [repF, Function.update_apply, D.pext_lt]
  by_cases hmem : p ∈ pairPoints (dList D π z)
  · obtain ⟨ab, hab, h | h⟩ := mem_pairPoints.1 hmem
    · have r := (D.repair_pair π _ hnd ab hab).1
      simp only [dList, List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl | rfl | rfl <;> (simp only at h r; subst h; rw [r]; simp [*] <;> omega)
    · have r := (D.repair_pair π _ hnd ab hab).2
      simp only [dList, List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl | rfl | rfl <;> (simp only at h r; subst h; rw [r]; simp [*] <;> omega)
  · rw [D.repair_other π _ p (fun ab hab => ⟨fun e => hmem (mem_pairPoints.2 ⟨ab, hab, Or.inl e⟩),
      fun e => hmem (mem_pairPoints.2 ⟨ab, hab, Or.inr e⟩)⟩)]
    rw [pairPoints_dList] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hmem
    have w1 := hv m1; have w2 := hv m2; have w3 := hv m3; have w4 := hv m4; have w5 := hv m5; have w6 := hv m6
    have w7 := hv m7; have w8 := hv m8
    simp [w1, w2, w3, w4, w5, w6, w7, w8]

end Repair

/-! ### The inverse test -/

section Inverse

open DegSeq

variable {n : ℕ} (D : DegSeq n)

theorem arr_congr {B L : ℕ} {f g : ℕ → ℕ} (h : ∀ t < L, f t = g t) : arr B f L = arr B g L :=
  Finset.sum_congr rfl fun t ht => by rw [h t (Finset.mem_range.1 ht)]

theorem pext_lt_succ (σ : D.Pairing) : ∀ t < D.M, D.pext σ t < D.M + 1 := fun t ht => by
  have := pext_lt_M D σ ht; omega

theorem arr_pext_inj {σ τ : D.Pairing} (h : arr (D.M + 1) (D.pext σ) D.M = arr (D.M + 1) (D.pext τ) D.M) :
    σ = τ := by
  apply D.pext_inj
  funext t
  by_cases ht : t < D.M
  · have h1 := arr_get (pext_lt_succ D σ) ht
    have h2 := arr_get (pext_lt_succ D τ) ht
    rw [h] at h1
    rw [← h1, h2]
  · simp [DegSeq.pext, ht]

theorem repF_congr {M : ℕ} {f₁ f₂ : ℕ → ℕ} (h : ∀ s < M, f₁ s = f₂ s) {a b c d : ℕ} (ha : a < M) (hb : b < M)
    (hc : c < M) (hd : d < M) : ∀ t < M, repF f₁ a b c d t = repF f₂ a b c d t := by
  intro t ht
  simp only [repF, Function.update_apply, h a ha, h b hb, h c hc, h d hd, h t ht]

/-- The slot test at any pairing. -/
theorem slotV_pext (σ : D.Pairing) (z : D.DSlot) :
    slotV D.M (arr (D.M + 1) (D.pext σ) D.M) (arr (n + 1) D.ownN D.M) n z.1 z.2.1
      (rd (arr (n + 1) D.ownN D.M) (n + 1) z.1) (rd (arr (n + 1) D.ownN D.M) (n + 1) z.2.1)
      (rd (arr (n + 1) D.ownN D.M) (n + 1) (D.pext σ z.1)) (rd (arr (n + 1) D.ownN D.M) (n + 1) (D.pext σ z.2.1)) =
      (decide (z ∈ D.dslots σ)).toNat := by
  classical
  unfold slotV
  rw [own_rd, own_rd, own_rd_pext, own_rd_pext, mcnt_owner]
  simp only [toNat_mul]
  congr 1
  simp only [DegSeq.dslots, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.val_inj]
  exact decide_eq_decide.2 (by tauto)

/-- A valid slot moves eight distinct points. -/
theorem nodup_of_valid {σ : D.Pairing} (hσ : σ ∈ D.pairings) {z : D.DSlot} (hz : z ∈ D.dslots σ)
    (hv : D.dvalid σ z) : (pairPoints (dList D σ z)).Nodup := by
  have hinv := fun p => (mem_pairings.1 hσ p).1
  obtain ⟨p1, p3, p5, p7⟩ := z
  simp only [dslots, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  obtain ⟨h13, hu3, hv4, huv, -⟩ := hz
  simp only [dvalid, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
  obtain ⟨⟨⟨n1, n2, n3, n4, n5⟩, ⟨n6, n7, n8, n9⟩, ⟨n10, n11, n12⟩, ⟨n13, n14⟩, n15, -⟩, -⟩ := hv
  have h24 : σ p1 ≠ σ p3 := fun e => h13 (by rw [← hinv p1, e, hinv])
  rw [pairPoints_dList]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true,
    and_true]
  constructorm* _ ∧ _
  all_goals first | trivial | (intro e; grind)

/-- FB's stratum from the stratum counts. -/
theorem strat_iff (σ : D.Pairing) (J : ℕ) :
    (LCo D.M (arr (D.M + 1) (D.pext σ) D.M) (arr (n + 1) D.ownN D.M) n / 2 = 0 ∧
      BADo D.M (arr (D.M + 1) (D.pext σ) D.M) (arr (n + 1) D.ownN D.M) n = 0 ∧
      DBLo D.M (arr (D.M + 1) (D.pext σ) D.M) (arr (n + 1) D.ownN D.M) n = J) ↔ D.fbSystem.stratum σ = some J := by
  rw [LCo_eq D σ, BADo_eq D σ, DBLo_eq D σ, DegSeq.fb_stratum_eq]
  split_ifs with h
  · simp [h.1, h.2]
  · simp only [reduceCtorEq, iff_false, not_and]
    intro h1 h2; exact absurd ⟨h1, h2⟩ h

theorem nd8V_one_iff (σ : D.Pairing) (z : D.DSlot) :
    nd8V z.1 z.2.2.1 z.2.1 z.2.2.2 (σ z.1) (σ z.2.2.1) (σ z.2.1) (σ z.2.2.2) = 1 ↔ (pairPoints (dList D σ z)).Nodup := by
  rw [pairPoints_dList]
  unfold nd8V
  simp only [toNat_mul, Bool.toNat_eq_one, decide_eq_true_eq, List.nodup_cons, List.mem_cons, List.not_mem_nil,
    or_false, not_or, List.nodup_nil, not_false_eq_true, and_true, ne_eq, Fin.val_inj]
  tauto

open Classical in
/-- **The inverse test is `DInvOK`.** -/
theorem dinvV_one_iff {π' : D.Pairing} (hπ' : π' ∈ D.pairings) (J : ℕ) (q : D.DSlot) :
    dinvV D.M (D.pext π') (arr (n + 1) D.ownN D.M) n J (encZ D q) = 1 ↔ D.DInvOK (some J) π' q := by
  obtain ⟨e1, e2, e3, e4⟩ := dec_encZ D q
  unfold dinvV dinvW eqMul validMul slotMul stratMul
  rw [e1, e2, e3, e4]
  simp only [nat_mul_eq_one, Bool.toNat_eq_one, decide_eq_true_eq, D.pext_lt]
  rw [nd8V_one_iff D π' q]
  have hL : D.dInvList π' q = dList D π' q := rfl
  unfold DegSeq.DInvOK
  rw [hL, ← pairPoints_dList]
  by_cases hnd : (pairPoints (dList D π' q)).Nodup
  · set σ := D.repair π' (dList D π' q) with hσ
    have hσp : σ ∈ D.pairings := D.repair_mem_pairings hπ' _ hnd (by
      intro p hp
      have hinv := fun p => (mem_pairings.1 hπ' p).1
      rw [pairPoints_dList] at hp ⊢
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hinv])
    have hg := pext_repair D π' q hnd
    have hga : ∀ p : Fin D.M, repF (D.pext π') q.1 q.2.1 q.2.2.1 q.2.2.2 p = σ p := fun p => by
      rw [← hg p p.2, D.pext_lt]
    rw [show arr (D.M + 1) (repF (D.pext π') q.1 q.2.1 q.2.2.1 q.2.2.2) D.M = arr (D.M + 1) (D.pext σ) D.M from
      arr_congr fun t ht => (hg t ht).symm]
    simp only [hga]
    have hslot := slotV_pext D σ (q.1, q.2.1, π' q.1, π' q.2.1)
    simp only [D.pext_lt] at hslot
    have hval := validV_eq D σ (q.1, q.2.1, π' q.1, π' q.2.1)
    simp only [D.pext_lt] at hval
    rw [hslot, hval]
    simp only [Bool.toNat_eq_one, decide_eq_true_eq]
    have hfwd : D.dInvFwd π' q = (q.1, q.2.1, π' q.1, π' q.2.1) := rfl
    rw [hfwd]
    have hS := strat_iff D σ J
    have hdm : D.dmove σ (q.1, q.2.1, π' q.1, π' q.2.1) = some π' ↔
        D.dvalid σ (q.1, q.2.1, π' q.1, π' q.2.1) ∧ D.repair σ (dList D σ (q.1, q.2.1, π' q.1, π' q.2.1)) = π' := by
      unfold DegSeq.dmove
      split_ifs with h <;> simp [h, dList]
    have harr2 : arr (D.M + 1) (repF (repF (D.pext π') q.1 q.2.1 q.2.2.1 q.2.2.2) q.1 q.2.1 (π' q.1) (π' q.2.1)) D.M =
        arr (D.M + 1) (repF (D.pext σ) q.1 q.2.1 (π' q.1) (π' q.2.1)) D.M :=
      arr_congr (repF_congr (fun s hs => (hg s hs).symm) q.1.2 q.2.1.2 (π' q.1).2 (π' q.2.1).2)
    rw [harr2]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      refine ⟨h0, hS.1 ⟨h1, h2, h3⟩, h4, hdm.2 ⟨h5, ?_⟩⟩
      have hr := pext_repair D σ _ (nodup_of_valid D hσp h4 h5)
      simp only at hr
      apply arr_pext_inj D
      rw [arr_congr hr]; exact h6
    · rintro ⟨h0, hst, h4, hmv⟩
      obtain ⟨h1, h2, h3⟩ := hS.2 hst
      obtain ⟨h5, hrep⟩ := hdm.1 hmv
      have hr := pext_repair D σ _ (nodup_of_valid D hσp h4 h5)
      simp only at hr
      refine ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, ?_⟩
      rw [← arr_congr hr, hrep]
  · simp only [hnd, false_and, iff_false]


open Classical in
/-- **The inverse scan counts FB's `b`.** -/
theorem bcount_eq_count {π' : D.Pairing} (hπ' : π' ∈ D.pairings) (J : ℕ) :
    D.fbSystem.bcount (some J) π' =
      Nat.count (fun t => dinvPr D.M (D.pext π') (arr (n + 1) D.ownN D.M) n J t = true) (D.M ^ 4) := by
  rw [D.fb_bcount_eq hπ', count_codes D (D.DInvOK (some J) π') _ (fun z => ?_)]
  exact decide_eq_decide.2 (dinvV_one_iff D hπ' J z)

open Classical in
/-- **The slot scan counts the slots.** -/
theorem card_dslots_eq_count (π : D.Pairing) :
    (D.dslots π).card = Nat.count (fun t => slotPr D.M (D.pext π) (arr (n + 1) D.ownN D.M) n t = true) (D.M ^ 4) := by
  rw [count_codes D (· ∈ D.dslots π) _ (fun z => ?_)]
  · congr 1; ext z; simp
  · unfold slotPr
    rw [slotC_eq]
    cases decide (z ∈ D.dslots π) <;> simp

theorem slotPr_encZ (π : D.Pairing) (z : D.DSlot) :
    slotPr D.M (D.pext π) (arr (n + 1) D.ownN D.M) n (encZ D z) = decide (z ∈ D.dslots π) := by
  classical
  unfold slotPr
  rw [slotC_eq]
  cases h : decide (z ∈ D.dslots π) <;> simp [h]

end Inverse

end

end FullParams

end RegularSampling
