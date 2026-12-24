/-
  M5, layer LN: rational Bernoulli coins. Library routines on `k + 16` variables use the scratch registers
  `1, …, 15` (`sc k i`) and variable 0 (counters and loop flags); the caller's data lives in variables `≥ 16`.

  `bernLoop` implements `Rand.bernoulli q`: registers 6, 7, 8 hold `num q`, `den q` and `log₂ (den q) + 1`; the
  result bit is left in register 5.
-/
import RegularSampling.Machine.RM.NLib

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-- Scratch register `i < 16` of a valuation of `k + 16` variables. -/
def sc (k i : ℕ) (h : i < 16 := by decide) : Fin (k + 16) := ⟨i, by omega⟩

@[simp] theorem sc_inj {k i j : ℕ} {hi : i < 16} {hj : j < 16} : sc k i hi = sc k j hj ↔ i = j := by
  simp [sc, Fin.ext_iff]

@[simp] theorem sc_eq_zero {k i : ℕ} {hi : i < 16} : sc k i hi = 0 ↔ i = 0 := by
  simp [sc, Fin.ext_iff]

@[simp] theorem zero_eq_sc {k i : ℕ} {hi : i < 16} : (0 : Fin (k + 16)) = sc k i hi ↔ i = 0 := by
  rw [eq_comm]; exact sc_eq_zero

/-- A variable is a low scratch register `0, …, 8` or none of them. -/
theorem fin_cases9 {k : ℕ} (i : Fin (k + 16)) :
    i = 0 ∨ i = sc k 1 ∨ i = sc k 2 ∨ i = sc k 3 ∨ i = sc k 4 ∨ i = sc k 5 ∨ i = sc k 6 ∨ i = sc k 7 ∨ i = sc k 8 ∨
      (i ≠ 0 ∧ i ≠ sc k 1 ∧ i ≠ sc k 2 ∧ i ≠ sc k 3 ∧ i ≠ sc k 4 ∧ i ≠ sc k 5 ∧ i ≠ sc k 6 ∧ i ≠ sc k 7 ∧
        i ≠ sc k 8) := by
  rcases i with ⟨v, hv⟩
  simp only [sc, Fin.ext_iff, Fin.val_zero, ne_eq]
  omega

section Bern

variable {k : ℕ}

/-- The preparation of a round: counter := L, acc := 0, power := 1. -/
def bernPre : NCode (k + 16) := .seq (N.copy 0 (sc k 8)) (.seq (N.set (sc k 1) 0) (N.set (sc k 2) 1))

/-- The end of a round: result := [u < num], flag := 1 − [u < den], then clear the temporaries. -/
def bernPost : NCode (k + 16) :=
  .seq (N.lt (sc k 5) (sc k 1) (sc k 6)) (.seq (N.lt (sc k 3) (sc k 1) (sc k 7))
    (.seq (N.sub 0 (sc k 4) (sc k 3)) (.seq (N.set (sc k 1) 0) (.seq (N.set (sc k 2) 0) (N.set (sc k 3) 0)))))

/-- One round of the Bernoulli rejection loop. -/
def bernRound : NCode (k + 16) := .seq bernPre (.seq (bitsLoop (sc k 1) (sc k 2) (sc k 3) (sc k 4)) bernPost)

/-- The Bernoulli rejection loop (entered with variable 0 nonzero). -/
def bernLoop : NCode (k + 16) := N.while_ bernRound

/-- The inside of `Rand.bernoulli q`: one round. -/
def bernP (q : ℚ) : Rand (Option Bool) :=
  .bind (.work 1 (bitSize q)) fun _ => .bind (bits (Nat.log2 q.den + 1)) fun u =>
    .pure (if u < q.den then some (decide (u < q.num.toNat)) else none)

theorem bernoulli_eq (q : ℚ) : bernoulli q = Rand.loop (bernP q) := rfl

/-- The state after a round with outcome `o`. -/
def bernOut (ν : Val (k + 16)) (o : Option Bool) : Val (k + 16) :=
  Function.update (Function.update (Function.update (Function.update (Function.update ν 0
    (if o = none then 1 else 0)) (sc k 5) (if o = some true then 1 else 0)) (sc k 1) 0) (sc k 2) 0) (sc k 3) 0

/-- The registers a round expects. -/
def BernReady (q : ℚ) (ν : Val (k + 16)) : Prop :=
  ν (sc k 3) = 0 ∧ ν (sc k 4) = 1 ∧ ν (sc k 6) = q.num.toNat ∧ ν (sc k 7) = q.den ∧
    ν (sc k 8) = Nat.log2 q.den + 1

theorem bernPre_det : DetA (bernPre (k := k))
    (fun ν => Function.update (Function.update (Function.update ν 0 (ν (sc k 8))) (sc k 1) 0) (sc k 2) 1)
    (fun ν => (nK (nA (k + 16) 0) (nsz ν) : ℝ≥0∞) +
      ((nK (nA (k + 16) 0) (nsz (Function.update ν 0 (ν (sc k 8)))) : ℝ≥0∞) +
        (nK (nA (k + 16) (Nat.size 1)) (nsz (Function.update (Function.update ν 0 (ν (sc k 8))) (sc k 1) 0)) :
          ℝ≥0∞))) := by
  have h := (DetA.op _ _ (nCopyI (k := k + 16) 0 (sc k 8))).seq ((DetA.op _ _ (nSetI (sc k 1) 0)).seq
    (DetA.op _ _ (nSetI (sc k 2) 1)))
  refine h.congr (fun ν => rfl) (fun ν => ?_)
  simp only [Nat.size_zero]
  exact le_rfl

/-- The function of `bernPost`. -/
def bernPostF (ν : Val (k + 16)) : Val (k + 16) :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update ν (sc k 5) (decide (ν (sc k 1) < ν (sc k 6))).toNat) (sc k 3)
      (decide (ν (sc k 1) < ν (sc k 7))).toNat) 0 (ν (sc k 4) - (decide (ν (sc k 1) < ν (sc k 7))).toNat))
        (sc k 1) 0) (sc k 2) 0) (sc k 3) 0

theorem bernPost_det (M : ℕ) (hM : 1 ≤ M) : DetOn (bernPost (k := k)) (fun ν => msz ν ≤ M) bernPostF
    (fun _ => 6 * (nK (nA (k + 16) 0) ((k + 16) * (M + 1)) : ℝ≥0∞)) := by
  have h1 := nOp_msz (nLtI (k := k + 16) (sc k 5) (sc k 1) (sc k 6)) M
    (fun ν hν => msz_update_le' hν _ ((size_toNat_le _).trans hM))
  have h2 := nOp_msz (nLtI (k := k + 16) (sc k 3) (sc k 1) (sc k 7)) M
    (fun ν hν => msz_update_le' hν _ ((size_toNat_le _).trans hM))
  have h3 := nOp_msz (nSubI (k := k + 16) 0 (sc k 4) (sc k 3)) M
    (fun ν hν => msz_update_le' hν _ ((size_sub_le_msz ν _ _).trans hν))
  have h4 := nOp_msz (A := nA (k + 16) (Nat.size 0)) (nSetI (k := k + 16) (sc k 1) 0) M
    (fun ν hν => msz_update_le' hν _ (by simp))
  have h5 := nOp_msz (A := nA (k + 16) (Nat.size 0)) (nSetI (k := k + 16) (sc k 2) 0) M
    (fun ν hν => msz_update_le' hν _ (by simp))
  have h6 := nOp_msz (A := nA (k + 16) (Nat.size 0)) (nSetI (k := k + 16) (sc k 3) 0) M
    (fun ν hν => msz_update_le' hν _ (by simp))
  have hpres : ∀ {f : Val (k + 16) → Val (k + 16)}, (∀ ν, msz ν ≤ M → msz (f ν) ≤ M) →
      ∀ ν, msz ν ≤ M → msz (f ν) ≤ M := fun h => h
  have h := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6 (fun ν hν => msz_update_le' hν _ (by simp)))
    (fun ν hν => msz_update_le' hν _ (by simp))) (fun ν hν => msz_update_le' hν _ ((size_sub_le_msz ν _ _).trans hν)))
    (fun ν hν => msz_update_le' hν _ ((size_toNat_le _).trans hM)))
    (fun ν hν => msz_update_le' hν _ ((size_toNat_le _).trans hM))
  refine h.mono (fun _ h => h) (fun ν _ => ?_) (fun ν _ => ?_)
  · unfold bernPostF
    funext i
    rcases fin_cases9 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    all_goals simp [Function.update_apply, *]
  · simp only [Nat.size_zero]
    have e : ((k + 16) * (M + 1)) = (k + 16) * (M + 1) := rfl
    push_cast; ring_nf; exact le_rfl

/-- The state after the preparation. -/
def bernPreF (ν : Val (k + 16)) : Val (k + 16) :=
  Function.update (Function.update (Function.update ν 0 (ν (sc k 8))) (sc k 1) 0) (sc k 2) 1

theorem bernRound_out (q : ℚ) (h1 : q ≤ 1) (ν : Val (k + 16)) (hν : BernReady q ν) (u : ℕ) :
    bernPostF (bitsFin (sc k 1) (sc k 2) (bernPreF ν) (Nat.log2 q.den + 1) u) =
      bernOut ν (if u < q.den then some (decide (u < q.num.toNat)) else none) := by
  obtain ⟨h3, h4, h6, h7, h8⟩ := hν
  have hnd : q.num.toNat ≤ q.den := by
    have : q.num ≤ q.den := Rat.num_le_denom_iff.2 h1
    omega
  unfold bernPostF bitsFin bernPreF bernOut
  funext i
  rcases fin_cases9 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  all_goals simp [Function.update_apply, *]
  all_goals by_cases hu : u < q.den <;> by_cases hn : (u : ℤ) < q.num <;> simp [hu, hn] <;> omega

/-- The cost bound of a round, for states within `M` bits and `L` random bits. -/
def bernK (k M L : ℕ) : ℝ≥0∞ :=
  ((3 * nK (nA (k + 16) 1) ((k + 16) * (M + 1)) + (2 * L + 2) * bitsC (k + 15) (M + L) +
    6 * nK (nA (k + 16) 0) ((k + 16) * (M + L + 2)) : ℕ) : ℝ≥0∞)

theorem nA_mono {k c c' : ℕ} (h : c ≤ c') : nA k c ≤ nA k c' := by
  unfold nA; exact Nat.pow_le_pow_left (by omega) 12

/-- **A round implements `bernP q`.** -/
theorem bernRound_impl (q : ℚ) (h1 : q ≤ 1) (M : ℕ) (hM1 : 1 ≤ M) (ν : Val (k + 16)) (hν : BernReady q ν)
    (hm : msz ν ≤ M) (e : ℕ) :
    Impl ((bernRound (k := k)).aden ν) (bernP q) (bernOut ν) (bernK k M (Nat.log2 q.den + 1)) e := by
  set L := Nat.log2 q.den + 1 with hL
  obtain ⟨h3, h4, h6, h7, h8⟩ := hν
  have hLM : Nat.size L ≤ M := by rw [hL, ← h8]; exact (size_le_msz ν _).trans hm
  -- the preparation
  have m1 : msz (Function.update ν 0 (ν (sc k 8))) ≤ M := msz_update_le' hm _ ((size_le_msz ν _).trans hm)
  have m2 : msz (Function.update (Function.update ν 0 (ν (sc k 8))) (sc k 1) 0) ≤ M := msz_update_le' m1 _ (by simp)
  have m3 : msz (bernPreF ν) ≤ M := msz_update_le' m2 _ (by simpa using hM1)
  have I1 : Impl ((bernPre (k := k)).aden ν) (Rand.work 1 (bitSize q)) (fun _ => bernPreF ν)
      ((3 * nK (nA (k + 16) 1) ((k + 16) * (M + 1)) : ℕ) : ℝ≥0∞) e := by
    refine Impl.det (bernPre_det ν).1 (Impl.mass_work _ _) (((bernPre_det ν).2).trans ?_)
    have b1 := (nK_le_msz (nA (k + 16) 0) ν M hm).trans (nK_mono (nA_mono (Nat.zero_le 1)) le_rfl)
    have b2 := (nK_le_msz (nA (k + 16) 0) _ M m1).trans (nK_mono (nA_mono (Nat.zero_le 1)) le_rfl)
    have b3 := nK_le_msz (nA (k + 16) (Nat.size 1)) _ M m2
    simp only [Nat.size_one] at b3
    calc _ ≤ ((3 * nK (nA (k + 16) 1) ((k + 16) * (M + 1)) : ℕ) : ℝ≥0∞) := by
          dsimp only; push_cast at b1 b2 b3 ⊢
          have := add_le_add b1 (add_le_add b2 b3)
          exact_mod_cast (show nK (nA (k + 16) 0) (nsz ν) + (nK (nA (k + 16) 0) (nsz (Function.update ν 0 (ν (sc k 8))))
            + nK (nA (k + 16) 1) (nsz (Function.update (Function.update ν 0 (ν (sc k 8))) (sc k 1) 0))) ≤
              3 * nK (nA (k + 16) 1) ((k + 16) * (M + 1)) by omega)
      _ ≤ _ := le_mul_of_one_le_right zero_le le_add_self
  -- the bits loop
  have hb0 : bernPreF ν 0 = L := by simp [bernPreF, h8, L]
  have hb4 : bernPreF ν (sc k 4) = 1 := by simp [bernPreF, h4]
  have hb3 : bernPreF ν (sc k 3) = 0 := by simp [bernPreF, h3]
  have I2 : Impl ((bitsLoop (sc k 1) (sc k 2) (sc k 3) (sc k 4)).aden (bernPreF ν)) (bits L)
      (bitsFin (sc k 1) (sc k 2) (bernPreF ν) L) ((((2 * L + 2) * bitsC (k + 15) (M + L)) : ℕ) : ℝ≥0∞) e := by
    refine ⟨fun G => bitsLoop_law (a := sc k 1) (p := sc k 2) (t := sc k 3) (o := sc k 4) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) L (bernPreF ν) hb0 hb4 hb3 G, ?_⟩
    refine (bitsLoop_cost (a := sc k 1) (p := sc k 2) (t := sc k 3) (o := sc k 4) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (bernPreF ν) hb4 hb3).trans ?_
    rw [hb0]
    have : (2 * L + 2) * bitsC (k + 15) (msz (bernPreF ν) + L) ≤ (2 * L + 2) * bitsC (k + 15) (M + L) :=
      Nat.mul_le_mul_left _ (bitsC_mono _ (by omega))
    calc _ ≤ ((((2 * L + 2) * bitsC (k + 15) (M + L)) : ℕ) : ℝ≥0∞) := by exact_mod_cast this
      _ ≤ _ := le_mul_of_one_le_right zero_le le_add_self
  -- the end of the round
  have I3 : ∀ u, (bits L).dist u ≠ 0 → Impl ((bernPost (k := k)).aden (bitsFin (sc k 1) (sc k 2) (bernPreF ν) L u))
      (Rand.pure (if u < q.den then some (decide (u < q.num.toNat)) else none)) (bernOut ν)
      ((6 * nK (nA (k + 16) 0) ((k + 16) * (M + L + 2)) : ℕ) : ℝ≥0∞) e := by
    intro u hu
    have hu' : u < 2 ^ L := by
      by_contra hn; rw [bits_dist, if_neg hn] at hu; exact hu rfl
    have hms : msz (bitsFin (sc k 1) (sc k 2) (bernPreF ν) L u) ≤ M + L + 1 := by
      unfold bitsFin
      refine msz_update_le' (msz_update_le' (msz_update_le' (m3.trans (by omega)) _ (by simp)) _ ?_) _ ?_
      · have : bernPreF ν (sc k 1) + bernPreF ν (sc k 2) * u = u := by simp [bernPreF]
        rw [this]; exact (Nat.size_le.mpr hu').trans (by omega)
      · have : bernPreF ν (sc k 2) * 2 ^ L = 2 ^ L := by simp [bernPreF]
        rw [this, Nat.size_pow]; omega
    obtain ⟨hpt, hc⟩ := bernPost_det (k := k) (M + L + 1) (by omega) _ hms
    refine Impl.det_pure (fun G => by rw [hpt G, bernRound_out q h1 ν ⟨h3, h4, h6, h7, h8⟩ u]) (hc.trans ?_)
    have e2 : (k + 16) * (M + L + 1 + 1) = (k + 16) * (M + L + 2) := by ring
    dsimp only
    rw [e2]
    push_cast
    exact le_mul_of_one_le_right zero_le le_add_self
  have J₂ := Impl.bind (k₁ := (bernPost (k := k)).aden)
    (k₂ := fun u => (Rand.pure (if u < q.den then some (decide (u < q.num.toNat)) else none) : Rand (Option Bool)))
    I2 (fun u hu => I3 u hu)
  have J := Impl.bind (k₁ := fun a => Rand.bind ((bitsLoop (sc k 1) (sc k 2) (sc k 3) (sc k 4)).aden a)
    (bernPost (k := k)).aden) (k₂ := fun _ => Rand.bind (bits L) fun u =>
      (Rand.pure (if u < q.den then some (decide (u < q.num.toNat)) else none) : Rand (Option Bool))) I1
    (fun _ _ => J₂)
  have hK : ((3 * nK (nA (k + 16) 1) ((k + 16) * (M + 1)) : ℕ) : ℝ≥0∞) +
      ((((2 * L + 2) * bitsC (k + 15) (M + L)) : ℕ) + ((6 * nK (nA (k + 16) 0) ((k + 16) * (M + L + 2)) : ℕ) : ℝ≥0∞))
      = bernK k M L := by
    unfold bernK; push_cast; ring
  rw [hK] at J
  exact J

theorem bernReady_out (q : ℚ) {ν : Val (k + 16)} (hν : BernReady q ν) (o : Option Bool) :
    BernReady q (bernOut ν o) := by
  obtain ⟨h3, h4, h6, h7, h8⟩ := hν
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [bernOut, *]

theorem msz_bernOut {ν : Val (k + 16)} {M : ℕ} (hM1 : 1 ≤ M) (hm : msz ν ≤ M) (o : Option Bool) :
    msz (bernOut ν o) ≤ M := by
  unfold bernOut
  refine msz_update_le' (msz_update_le' (msz_update_le' (msz_update_le' (msz_update_le' hm _ ?_) _ ?_) _
    (by simp)) _ (by simp)) _ (by simp)
  · split_ifs <;> simp [hM1]
  · split_ifs <;> simp [hM1]

/-- **The Bernoulli loop simulates `Rand.bernoulli q`.** Entered with variable 0 nonzero; the result bit is register
5. -/
theorem bernLoop_sim (q : ℚ) (h1 : q ≤ 1) (M : ℕ) (hM1 : 1 ≤ M) (ν : Val (k + 16)) (hν : BernReady q ν)
    (hm : msz ν ≤ M) (h0 : ν 0 ≠ 0) (e : ℕ) :
    Sim ((bernLoop (k := k)).aden ν) (fun ν' => decide (ν' (sc k 5) = 1)) (bernoulli q)
      (2 * (bernK k M (Nat.log2 q.den + 1) + (nK (nA (k + 16) 0) ((k + 16) * (M + 1)) : ℝ≥0∞))) e := by
  rw [bernoulli_eq, loop_eq]
  refine Sim.loopA (fun ν => decide (ν 0 ≠ 0)) _ (nTest (k + 15)) bernRound (fun _ => loopBody (bernP q))
    (fun _ => ()) (fun ν' => decide (ν' (sc k 5) = 1)) (fun ν' => BernReady q ν' ∧ msz ν' ≤ M)
    (bernK k M (Nat.log2 q.den + 1)) _ (fun a ha _ => ?_) (fun a ha _ a' ha' => ?_) (fun a ha => ?_) (fun _ => ?_)
    ν ⟨hν, hm⟩ (by simpa using h0)
  · refine (bernRound_impl q h1 M hM1 a ha.1 ha.2 e).toSim_map _ _ (fun o _ => ?_)
    rcases o with _ | ⟨_ | _⟩ <;> simp [bernOut]
  · obtain ⟨o, -, rfl⟩ := (bernRound_impl q h1 M hM1 a ha.1 ha.2 e).supp ha'
    exact ⟨bernReady_out q ha.1 o, msz_bernOut hM1 ha.2 o⟩
  · have h1' := U_le_nK (nA (k + 16) 0) (vsize (encN a)) (one_le_nA _ _)
    have h2' := nK_le_msz (nA (k + 16) 0) a M ha.2
    exact_mod_cast h1'.trans h2'
  · rw [loopBody_cost, bernP, cost_bind, cost_work]
    refine le_trans ?_ le_self_add
    have : 1 ≤ 1 * (bitSize q + 1) ^ e := by simp; exact Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this

end Bern

end

end RM

end RegularSampling
