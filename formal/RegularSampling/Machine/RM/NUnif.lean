/-
  M5, layer LN: uniform indices. `unifLoop` implements `uniformIdx N`, the rejection sampler of a uniform index
  below `N` (the same rounds as `Rand.uniform` of an `N`-element set, without the enumeration): registers 7, 8 hold
  `N` and `log₂ N + 1`; the index is left in register 5.
-/
import RegularSampling.Machine.RM.NBern

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-- One round of the uniform index sampler. -/
def uniIdxP (N : ℕ) : Rand (Option ℕ) :=
  .bind (.work 1 (Nat.log2 N + 1)) fun _ => .bind (bits (Nat.log2 N + 1)) fun u => .pure (if u < N then some u else none)

/-- A uniform index below `N`, by rejection. -/
def uniformIdx (N : ℕ) : Rand ℕ := Rand.loop (uniIdxP N)

section Unif

variable {k : ℕ}

/-- The end of a round: index := u · [u < N], flag := 1 − [u < N], then clear the temporaries. -/
def unifPost : NCode (k + 16) :=
  .seq (N.lt (sc k 3) (sc k 1) (sc k 7)) (.seq (N.mul (sc k 5) (sc k 1) (sc k 3))
    (.seq (N.sub 0 (sc k 4) (sc k 3)) (.seq (N.set (sc k 1) 0) (.seq (N.set (sc k 2) 0) (N.set (sc k 3) 0)))))

/-- One round. -/
def unifRound : NCode (k + 16) := .seq bernPre (.seq (bitsLoop (sc k 1) (sc k 2) (sc k 3) (sc k 4)) unifPost)

/-- The uniform index loop (entered with variable 0 nonzero). -/
def unifLoop : NCode (k + 16) := N.while_ unifRound

/-- The state after a round with outcome `o`. -/
def unifOut (ν : Val (k + 16)) (o : Option ℕ) : Val (k + 16) :=
  Function.update (Function.update (Function.update (Function.update (Function.update ν 0
    (if o = none then 1 else 0)) (sc k 5) (o.getD 0)) (sc k 1) 0) (sc k 2) 0) (sc k 3) 0

/-- The registers a round expects. -/
def UnifReady (N : ℕ) (ν : Val (k + 16)) : Prop :=
  ν (sc k 3) = 0 ∧ ν (sc k 4) = 1 ∧ ν (sc k 7) = N ∧ ν (sc k 8) = Nat.log2 N + 1

/-- The function of `unifPost`. -/
def unifPostF (ν : Val (k + 16)) : Val (k + 16) :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update ν (sc k 3) (decide (ν (sc k 1) < ν (sc k 7))).toNat) (sc k 5)
      (ν (sc k 1) * (decide (ν (sc k 1) < ν (sc k 7))).toNat)) 0 (ν (sc k 4) - (decide (ν (sc k 1) < ν (sc k 7))).toNat))
        (sc k 1) 0) (sc k 2) 0) (sc k 3) 0

theorem unifPost_det (M : ℕ) (hM : 1 ≤ M) : DetOn (unifPost (k := k)) (fun ν => msz ν ≤ M) unifPostF
    (fun _ => 6 * (nK (nA (k + 16) 0) ((k + 16) * (2 * M + 2)) : ℝ≥0∞)) := by
  have h1 := nOp_le (nLtI (k := k + 16) (sc k 3) (sc k 1) (sc k 7)) M
  have h2 := nOp_le (nMulI (k := k + 16) (sc k 5) (sc k 1) (sc k 3)) M
  have h3 := nOp_le (nSubI (k := k + 16) 0 (sc k 4) (sc k 3)) (2 * M + 1)
  have h4 := nOp_le (A := nA (k + 16) (Nat.size 0)) (nSetI (k := k + 16) (sc k 1) 0) (2 * M + 1)
  have h5 := nOp_le (A := nA (k + 16) (Nat.size 0)) (nSetI (k := k + 16) (sc k 2) 0) (2 * M + 1)
  have h6 := nOp_le (A := nA (k + 16) (Nat.size 0)) (nSetI (k := k + 16) (sc k 3) 0) (2 * M + 1)
  have h := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6 (fun ν hν => msz_update_le' hν _ (by simp)))
    (fun ν hν => msz_update_le' hν _ (by simp))) (fun ν hν => msz_update_le' hν _ ((size_sub_le_msz ν _ _).trans hν)))
    (fun ν hν => msz_update_le' (hν.trans (by omega)) _
      (size_mul_le' _ _ M ((size_le_msz ν _).trans hν) ((size_le_msz ν _).trans hν))))
    (fun ν hν => msz_update_le' hν _ ((size_toNat_le _).trans hM))
  refine h.mono (fun _ h => h) (fun ν _ => ?_) (fun ν _ => ?_)
  · unfold unifPostF
    funext i
    rcases fin_cases9 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    all_goals simp [Function.update_apply, *]
  · simp only [Nat.size_zero]
    have e1 : (k + 16) * (M + 1) ≤ (k + 16) * (2 * M + 2) := Nat.mul_le_mul_left _ (by omega)
    have e2 : (k + 16) * (2 * M + 1 + 1) = (k + 16) * (2 * M + 2) := by ring
    have b1 := nK_mono (A := nA (k + 16) 0) le_rfl e1
    rw [e2]
    have : nK (nA (k + 16) 0) ((k + 16) * (M + 1)) + (nK (nA (k + 16) 0) ((k + 16) * (M + 1)) +
        (nK (nA (k + 16) 0) ((k + 16) * (2 * M + 2)) + (nK (nA (k + 16) 0) ((k + 16) * (2 * M + 2)) +
          (nK (nA (k + 16) 0) ((k + 16) * (2 * M + 2)) + nK (nA (k + 16) 0) ((k + 16) * (2 * M + 2)))))) ≤
        6 * nK (nA (k + 16) 0) ((k + 16) * (2 * M + 2)) := by omega
    exact_mod_cast this

theorem unifRound_out (N : ℕ) (ν : Val (k + 16)) (hν : UnifReady N ν) (u : ℕ) :
    unifPostF (bitsFin (sc k 1) (sc k 2) (bernPreF ν) (Nat.log2 N + 1) u) =
      unifOut ν (if u < N then some u else none) := by
  obtain ⟨h3, h4, h7, h8⟩ := hν
  unfold unifPostF bitsFin bernPreF unifOut
  funext i
  rcases fin_cases9 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  all_goals simp [Function.update_apply, *]
  all_goals by_cases hu : u < N <;> simp [hu]

/-- The cost bound of a round, for states within `M` bits and `L` random bits. -/
def unifK (k M L : ℕ) : ℝ≥0∞ :=
  ((3 * nK (nA (k + 16) 1) ((k + 16) * (M + 1)) + (2 * L + 2) * bitsC (k + 15) (M + L) +
    6 * nK (nA (k + 16) 0) ((k + 16) * (2 * (M + L + 1) + 2)) : ℕ) : ℝ≥0∞)

/-- **A round implements `uniIdxP N`.** -/
theorem unifRound_impl (N : ℕ) (M : ℕ) (hM1 : 1 ≤ M) (ν : Val (k + 16)) (hν : UnifReady N ν)
    (hm : msz ν ≤ M) (e : ℕ) :
    Impl ((unifRound (k := k)).aden ν) (uniIdxP N) (unifOut ν) (unifK k M (Nat.log2 N + 1)) e := by
  set L := Nat.log2 N + 1 with hL
  obtain ⟨h3, h4, h7, h8⟩ := hν
  have hLM : Nat.size L ≤ M := by rw [hL, ← h8]; exact (size_le_msz ν _).trans hm
  -- the preparation
  have m1 : msz (Function.update ν 0 (ν (sc k 8))) ≤ M := msz_update_le' hm _ ((size_le_msz ν _).trans hm)
  have m2 : msz (Function.update (Function.update ν 0 (ν (sc k 8))) (sc k 1) 0) ≤ M := msz_update_le' m1 _ (by simp)
  have m3 : msz (bernPreF ν) ≤ M := msz_update_le' m2 _ (by simpa using hM1)
  have I1 : Impl ((bernPre (k := k)).aden ν) (Rand.work 1 (Nat.log2 N + 1)) (fun _ => bernPreF ν)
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
  have I3 : ∀ u, (bits L).dist u ≠ 0 → Impl ((unifPost (k := k)).aden (bitsFin (sc k 1) (sc k 2) (bernPreF ν) L u))
      (Rand.pure (if u < N then some u else none)) (unifOut ν)
      ((6 * nK (nA (k + 16) 0) ((k + 16) * (2 * (M + L + 1) + 2)) : ℕ) : ℝ≥0∞) e := by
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
    obtain ⟨hpt, hc⟩ := unifPost_det (k := k) (M + L + 1) (by omega) _ hms
    refine Impl.det_pure (fun G => by rw [hpt G, unifRound_out N ν ⟨h3, h4, h7, h8⟩ u]) (hc.trans ?_)
    dsimp only
    push_cast
    exact le_mul_of_one_le_right zero_le le_add_self
  have J₂ := Impl.bind (k₁ := (unifPost (k := k)).aden)
    (k₂ := fun u => (Rand.pure (if u < N then some u else none) : Rand (Option ℕ)))
    I2 (fun u hu => I3 u hu)
  have J := Impl.bind (k₁ := fun a => Rand.bind ((bitsLoop (sc k 1) (sc k 2) (sc k 3) (sc k 4)).aden a)
    (unifPost (k := k)).aden) (k₂ := fun _ => Rand.bind (bits L) fun u =>
      (Rand.pure (if u < N then some u else none) : Rand (Option ℕ))) I1
    (fun _ _ => J₂)
  have hK : ((3 * nK (nA (k + 16) 1) ((k + 16) * (M + 1)) : ℕ) : ℝ≥0∞) +
      ((((2 * L + 2) * bitsC (k + 15) (M + L)) : ℕ) +
        ((6 * nK (nA (k + 16) 0) ((k + 16) * (2 * (M + L + 1) + 2)) : ℕ) : ℝ≥0∞)) = unifK k M L := by
    unfold unifK; push_cast; ring
  rw [hK] at J
  exact J

theorem unifReady_out (N : ℕ) {ν : Val (k + 16)} (hν : UnifReady N ν) (o : Option ℕ) :
    UnifReady N (unifOut ν o) := by
  obtain ⟨h3, h4, h7, h8⟩ := hν
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [unifOut, *]

theorem msz_unifOut {ν : Val (k + 16)} {M : ℕ} (hM1 : 1 ≤ M) (hm : msz ν ≤ M) (o : Option ℕ)
    (ho : Nat.size (o.getD 0) ≤ M) : msz (unifOut ν o) ≤ M := by
  unfold unifOut
  refine msz_update_le' (msz_update_le' (msz_update_le' (msz_update_le' (msz_update_le' hm _ ?_) _ ho) _
    (by simp)) _ (by simp)) _ (by simp)
  split_ifs <;> simp [hM1]

/-- **The uniform index loop simulates `uniformIdx N`.** Entered with variable 0 nonzero; the index is register 5. -/
theorem unifLoop_sim (N : ℕ) (M : ℕ) (hM1 : 1 ≤ M) (ν : Val (k + 16)) (hν : UnifReady N ν)
    (hm : msz ν ≤ M) (h0 : ν 0 ≠ 0) (e : ℕ) :
    Sim ((unifLoop (k := k)).aden ν) (fun ν' => ν' (sc k 5)) (uniformIdx N)
      (2 * (unifK k M (Nat.log2 N + 1) + (nK (nA (k + 16) 0) ((k + 16) * (M + 1)) : ℝ≥0∞))) e := by
  have hNM : Nat.size N ≤ M := by rw [← hν.2.2.1]; exact (size_le_msz ν _).trans hm
  rw [uniformIdx, loop_eq]
  refine Sim.loopA (fun ν => decide (ν 0 ≠ 0)) _ (nTest (k + 15)) unifRound (fun _ => loopBody (uniIdxP N))
    (fun _ => ()) (fun ν' => ν' (sc k 5)) (fun ν' => UnifReady N ν' ∧ msz ν' ≤ M)
    (unifK k M (Nat.log2 N + 1)) _ (fun a ha _ => ?_) (fun a ha _ a' ha' => ?_) (fun a ha => ?_) (fun _ => ?_)
    ν ⟨hν, hm⟩ (by simpa using h0)
  · refine (unifRound_impl N M hM1 a ha.1 ha.2 e).toSim_map _ _ (fun o _ => ?_)
    rcases o with _ | n <;> simp [unifOut]
  · obtain ⟨o, ho, rfl⟩ := (unifRound_impl N M hM1 a ha.1 ha.2 e).supp ha'
    refine ⟨unifReady_out N ha.1 o, msz_unifOut hM1 ha.2 o ?_⟩
    rcases o with _ | n
    · simp
    · -- the accepted index is below `N`
      have hn : n < N := by
        by_contra hn
        rw [uniIdxP, dist_bind, tsum_unit, dist_work, one_mul, dist_bind, ENNReal.tsum_eq_zero.mpr] at ho
        · exact ho rfl
        · intro u
          by_cases hu : u < N
          · rw [dist_pure]; simp only [hu, if_true, Option.some.injEq]
            split_ifs with h
            · subst h; exact absurd hu hn
            · simp
          · rw [dist_pure]; simp [hu]
      simp only [Option.getD_some]
      exact (Nat.size_le_size hn.le).trans hNM
  · have h1' := U_le_nK (nA (k + 16) 0) (vsize (encN a)) (one_le_nA _ _)
    have h2' := nK_le_msz (nA (k + 16) 0) a M ha.2
    exact_mod_cast h1'.trans h2'
  · rw [loopBody_cost, uniIdxP, cost_bind, cost_work]
    refine le_trans ?_ le_self_add
    have : 1 ≤ 1 * (Nat.log2 N + 1 + 1) ^ e := by simp; exact Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this

end Unif

end

end RM

end RegularSampling
