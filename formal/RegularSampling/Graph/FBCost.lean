/-
  V.5: the cost of one run of FB and of FB′ is polynomial in the number of points `M` and of vertices `|R|`
  (`run_cost_le`: a uniform pairing, then at most `J (+ L₀) + 1` switchings, each a switching's work, a uniform slot
  and one rational coin whose bit size is `O(M²)`).
-/
import RegularSampling.Graph.SwitchSamplers
import RegularSampling.Graph.FBSucc
import RegularSampling.Sampler.SwitchCost

namespace RegularSampling

open scoped ENNReal

namespace DegSeq

variable {n : ℕ} (D : DegSeq n)

theorem self_le_two_pow (M : ℕ) : M ≤ 2 ^ M := (Nat.lt_two_pow_self).le

theorem pow_le_two_pow (M k : ℕ) : M ^ k ≤ 2 ^ (k * M) := by
  rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (self_le_two_pow M) k

theorem card_pairings_le : D.pairings.card ≤ 2 ^ (D.M * D.M) := by
  calc D.pairings.card ≤ Fintype.card D.Pairing := Finset.card_le_univ _
    _ = D.M ^ D.M := by simp [Pairing]
    _ ≤ 2 ^ (D.M * D.M) := pow_le_two_pow _ _

theorem maxDeg_le_M : D.maxDeg ≤ D.M := by
  rw [M_eq_sum]
  unfold maxDeg
  exact Finset.sup_le fun j hj => Finset.single_le_sum (fun i _ => Nat.zero_le _) hj

theorem M2_le_sq : D.M2 ≤ D.M ^ 2 := (D.M2_le).trans (by rw [sq]; exact Nat.mul_le_mul_right _ D.maxDeg_le_M)

theorem capJ_le_sq : D.capJ ≤ D.M ^ 2 + D.R.card + 2 := by
  unfold capJ logm
  have h1 : (D.M2 ^ 2 + D.M ^ 2 - 1) / D.M ^ 2 ≤ D.M ^ 2 + 1 := by
    rcases Nat.eq_zero_or_pos (D.M ^ 2) with h0 | h0
    · rw [h0]; simp
    · apply Nat.div_le_of_le_mul
      have : D.M2 ^ 2 ≤ (D.M ^ 2) ^ 2 := Nat.pow_le_pow_left D.M2_le_sq 2
      calc D.M2 ^ 2 + D.M ^ 2 - 1 ≤ D.M2 ^ 2 + D.M ^ 2 := Nat.sub_le _ _
        _ ≤ (D.M ^ 2) ^ 2 + D.M ^ 2 := by omega
        _ = D.M ^ 2 * (D.M ^ 2 + 1) := by ring
  have h2 : Nat.log 2 D.R.card ≤ D.R.card := Nat.log_le_self 2 _
  omega

theorem capL_le_sq : D.capL ≤ 3 * D.M ^ 2 + D.R.card + 1 := by
  unfold capL logm
  have h1 : (2 * D.M2 + D.M - 2) / (D.M - 1) ≤ 2 * D.M2 + D.M := (Nat.div_le_self _ _).trans (by omega)
  have h2 : Nat.log 2 D.R.card ≤ D.R.card := Nat.log_le_self 2 _
  have h3 := D.M2_le_sq
  have h4 : D.M ≤ D.M ^ 2 := Nat.le_self_pow (by norm_num) _
  omega

theorem fb_rankBound_le : D.fbSystem.rankBound ≤ D.capJ := by
  unfold SwitchSystem.rankBound
  refine Finset.sup_le fun t ht => ?_
  simp only [fbSystem, Finset.mem_image, Finset.mem_range] at ht
  obtain ⟨j, hj, rfl⟩ := ht
  simp [fbSystem]; omega

theorem fbp_rankBound_le : D.fbpSystem.rankBound ≤ D.capL + D.capJ := by
  unfold SwitchSystem.rankBound
  refine Finset.sup_le fun t ht => ?_
  simp only [fbpSystem, Finset.mem_image, Finset.mem_product, Finset.mem_range] at ht
  obtain ⟨⟨l, j⟩, ⟨hl, hj⟩, rfl⟩ := ht
  simp [fbpSystem]; omega

theorem bloD_le_four (j' : ℕ) : D.bloD j' ≤ D.M ^ 4 := by
  have h1 : D.M2 ^ 2 ≤ D.M ^ 4 := by
    have := Nat.pow_le_pow_left D.M2_le_sq 2; rw [← pow_mul] at this; simpa using this
  exact (D.bloD_le j').trans h1

/-- `b_t(x') ≤ |states| · max |slots|`. -/
theorem bcount_le {X ζ τ : Type} (S : SwitchSystem X ζ τ) (a b : ℕ) (ha : S.states.card ≤ 2 ^ a)
    (hb : ∀ x, (S.slots x).card ≤ 2 ^ b) (t : τ) (x' : X) : S.bcount t x' ≤ 2 ^ (a + b) := by
  classical
  unfold SwitchSystem.bcount
  calc _ ≤ (S.states.sigma fun x => S.slots x).card := Finset.card_filter_le _ _
    _ = ∑ x ∈ S.states, (S.slots x).card := Finset.card_sigma _ _
    _ ≤ ∑ x ∈ S.states, 2 ^ b := Finset.sum_le_sum fun x _ => hb x
    _ = S.states.card * 2 ^ b := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_right _ ha
    _ = 2 ^ (a + b) := (pow_add 2 a b).symm

/-- The acceptance coin of a step costs at most `4 (log₂ b̲ + log₂ b + 3)^{e+1}`. -/
theorem coin_cost_le (e : ℕ) (lo bc : ℕ) {A B : ℕ} (hA : lo ≤ 2 ^ A) (hB : bc ≤ 2 ^ B) :
    (Rand.bernoulli ((lo : ℚ) / bc)).cost e ≤ (4 * (A + B + 3) ^ (e + 1) : ℕ) := by
  refine (Rand.bernoulli_cost e _).trans ?_
  have h := bitSize_natDiv_le lo bc
  have h1 := log2_le_of_le_pow hA
  have h2 := log2_le_of_le_pow hB
  exact_mod_cast Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) (e + 1))

theorem uniform_cost_le' {α : Type} (e : ℕ) (s : Finset α) (hs : s.Nonempty) {a : ℕ} (ha : s.card ≤ 2 ^ a) :
    (Rand.uniform s).cost e ≤ (4 * (a + 2) ^ (e + 1) : ℕ) := by
  refine (Rand.uniform_cost e s hs).trans ?_
  have := log2_le_of_le_pow ha
  exact_mod_cast Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) (e + 1))

/-- One step of a switching sampler on `M` points. -/
def stepBound (e M : ℕ) : ℕ :=
  (M + 1) ^ 6 * (M + 2) ^ e + 4 * (4 * M + 3) ^ (e + 1) + 4 * (M * M + 9 * M + 4) ^ (e + 1)

/-- **FB costs `poly(M, |R|)` per run.** -/
theorem fbGraph_cost_le (e : ℕ) : D.fbGraph.cost e ≤
    (4 * (D.M * D.M + 2) ^ (e + 1) + (D.M ^ 2 + D.R.card + 3) * stepBound e D.M : ℕ) := by
  classical
  rw [fbGraph, Rand.cost_map]
  have hst : D.fbSystem.states.card ≤ 2 ^ (D.M * D.M) := D.card_pairings_le
  have hsl : ∀ x, (D.fbSystem.slots x).card ≤ 2 ^ (4 * D.M) := fun x =>
    (Finset.card_le_univ _).trans (by simpa [DSlot, pow_succ, mul_assoc] using pow_le_two_pow D.M 4)
  have hstep : ∀ x ∈ D.fbSystem.states, D.fbSystem.stratum x ∈ D.fbSystem.strata →
      (D.fbSystem.body x).cost e ≤ (stepBound e D.M : ℕ) := by
    intro x _ _
    by_cases hs : (D.fbSystem.slots x).Nonempty
    · refine (D.fbSystem.body_cost_le e x (4 * (4 * D.M + (D.M * D.M + 4 * D.M) + 3) ^ (e + 1) : ℕ)
        fun z _ x' _ => ?_).trans ?_
      · refine coin_cost_le e _ _ (A := 4 * D.M) ?_ (bcount_le _ (D.M * D.M) (4 * D.M) hst hsl _ _)
        have hb : D.fbSystem.blo (D.fbSystem.stratum x) (D.fbSystem.stratum x') ≤ D.M ^ 4 := by
          simp only [fbSystem]
          split
          · split_ifs
            · exact D.bloD_le_four _
            · exact Nat.zero_le _
          · exact Nat.zero_le _
        exact hb.trans (pow_le_two_pow _ _)
      · have hu := uniform_cost_le' e _ hs (hsl x)
        unfold SwitchSystem.stepWork SwitchSystem.stepSize at *
        simp only [fbSystem, switchWork]
        unfold stepBound
        have e1 : 4 * D.M + (D.M * D.M + 4 * D.M) + 3 = D.M * D.M + 8 * D.M + 3 := by ring
        rw [e1]
        have e2 : 4 * (D.M * D.M + 8 * D.M + 3) ^ (e + 1) ≤ 4 * (D.M * D.M + 9 * D.M + 4) ^ (e + 1) :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) _)
        have e3 : 4 * (4 * D.M + 2) ^ (e + 1) ≤ 4 * (4 * D.M + 3) ^ (e + 1) :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) _)
        calc ((((D.M + 1) ^ 6 * (D.M + 1 + 1) ^ e : ℕ) : ℝ≥0∞) + (Rand.uniform (D.fbSystem.slots x)).cost e +
              ((4 * (D.M * D.M + 8 * D.M + 3) ^ (e + 1) : ℕ) : ℝ≥0∞))
            ≤ (((D.M + 1) ^ 6 * (D.M + 2) ^ e : ℕ) : ℝ≥0∞) + ((4 * (4 * D.M + 3) ^ (e + 1) : ℕ) : ℝ≥0∞) +
              ((4 * (D.M * D.M + 9 * D.M + 4) ^ (e + 1) : ℕ) : ℝ≥0∞) := by
              gcongr
              · exact hu.trans (by exact_mod_cast e3)
          _ = _ := by push_cast; ring
    · unfold SwitchSystem.body
      simp only [hs, ↓reduceIte]
      split_ifs <;> (rw [Rand.cost_pure]; exact zero_le)
  by_cases hne : D.fbSystem.states.Nonempty
  · refine (D.fbSystem.run_cost_le e D.fb_init D.fb_move _ hstep).trans ?_
    have hu := uniform_cost_le' e _ hne hst
    have hr : D.fbSystem.rankBound + 1 ≤ D.M ^ 2 + D.R.card + 3 := by
      have := D.fb_rankBound_le; have := D.capJ_le_sq; omega
    calc (Rand.uniform D.fbSystem.states).cost e + (D.fbSystem.rankBound + 1) * (stepBound e D.M : ℝ≥0∞)
        ≤ ((4 * (D.M * D.M + 2) ^ (e + 1) : ℕ) : ℝ≥0∞) + ((D.M ^ 2 + D.R.card + 3 : ℕ) : ℝ≥0∞) *
            (stepBound e D.M : ℝ≥0∞) := by
          gcongr
          exact_mod_cast hr
      _ = _ := by push_cast; ring
  · rw [SwitchSystem.run_empty _ (Finset.not_nonempty_iff_eq_empty.1 hne), Rand.cost_pure]; exact zero_le

/-- **FB′ costs `poly(M, |R|)` per run.** -/
theorem fbpGraph_cost_le (e : ℕ) : D.fbpGraph.cost e ≤
    (4 * (D.M * D.M + 2) ^ (e + 1) + (4 * D.M ^ 2 + 2 * D.R.card + 4) * stepBound e D.M : ℕ) := by
  classical
  rw [fbpGraph, Rand.cost_map]
  have hst : D.fbpSystem.states.card ≤ 2 ^ (D.M * D.M) := D.card_pairings_le
  have hsl : ∀ x, (D.fbpSystem.slots x).card ≤ 2 ^ (4 * D.M + 1) := fun x => by
    refine (Finset.card_le_univ _).trans ?_
    have h3 : D.M ^ 3 ≤ 2 ^ (4 * D.M) :=
      (pow_le_two_pow D.M 3).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h4 : D.M ^ 4 ≤ 2 ^ (4 * D.M) := pow_le_two_pow D.M 4
    have : Fintype.card D.PSlot = D.M ^ 3 + D.M ^ 4 := by
      simp [PSlot, LSlot, DSlot, Fintype.card_sum, Fintype.card_prod]; ring
    rw [this, pow_succ 2 (4 * D.M)]; omega
  have hstep : ∀ x ∈ D.fbpSystem.states, D.fbpSystem.stratum x ∈ D.fbpSystem.strata →
      (D.fbpSystem.body x).cost e ≤ (stepBound e D.M : ℕ) := by
    intro x _ _
    by_cases hs : (D.fbpSystem.slots x).Nonempty
    · refine (D.fbpSystem.body_cost_le e x (4 * (4 * D.M + (D.M * D.M + (4 * D.M + 1)) + 3) ^ (e + 1) : ℕ)
        fun z _ x' _ => ?_).trans ?_
      · refine coin_cost_le e _ _ (A := 4 * D.M) ?_ (bcount_le _ (D.M * D.M) (4 * D.M + 1) hst hsl _ _)
        have hb : D.fbpSystem.blo (D.fbpSystem.stratum x) (D.fbpSystem.stratum x') ≤ D.M ^ 4 := by
          have hL : ∀ l j, D.bloL l j ≤ D.M ^ 4 := fun l j => by
            refine (D.bloL_le l j).trans ?_
            have : D.M2 * D.M ≤ D.M ^ 2 * D.M := Nat.mul_le_mul_right _ D.M2_le_sq
            have h' : D.M ^ 2 * D.M ≤ D.M ^ 4 := by
              rcases Nat.eq_zero_or_pos D.M with h0 | h0
              · rw [h0]; simp
              · calc D.M ^ 2 * D.M = D.M ^ 3 := by ring
                  _ ≤ D.M ^ 4 := Nat.pow_le_pow_right h0 (by norm_num)
            omega
          simp only [fbpSystem]
          split
          · split_ifs
            · exact hL _ _
            · exact D.bloD_le_four _
            · exact Nat.zero_le _
          · exact Nat.zero_le _
        exact hb.trans (pow_le_two_pow _ _)
      · have hu := uniform_cost_le' e _ hs (hsl x)
        unfold SwitchSystem.stepWork SwitchSystem.stepSize at *
        simp only [fbpSystem, switchWork]
        unfold stepBound
        have e1 : 4 * D.M + (D.M * D.M + (4 * D.M + 1)) + 3 = D.M * D.M + 8 * D.M + 4 := by ring
        rw [e1]
        have e2 : 4 * (D.M * D.M + 8 * D.M + 4) ^ (e + 1) ≤ 4 * (D.M * D.M + 9 * D.M + 4) ^ (e + 1) :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) _)
        have e3 : 4 * (4 * D.M + 1 + 2) ^ (e + 1) ≤ 4 * (4 * D.M + 3) ^ (e + 1) := le_of_eq (by ring_nf)
        calc ((((D.M + 1) ^ 6 * (D.M + 1 + 1) ^ e : ℕ) : ℝ≥0∞) + (Rand.uniform (D.fbpSystem.slots x)).cost e +
              ((4 * (D.M * D.M + 8 * D.M + 4) ^ (e + 1) : ℕ) : ℝ≥0∞))
            ≤ (((D.M + 1) ^ 6 * (D.M + 2) ^ e : ℕ) : ℝ≥0∞) + ((4 * (4 * D.M + 3) ^ (e + 1) : ℕ) : ℝ≥0∞) +
              ((4 * (D.M * D.M + 9 * D.M + 4) ^ (e + 1) : ℕ) : ℝ≥0∞) := by
              gcongr
          _ = _ := by push_cast; ring
    · unfold SwitchSystem.body
      simp only [hs, ↓reduceIte]
      split_ifs <;> (rw [Rand.cost_pure]; exact zero_le)
  by_cases hne : D.fbpSystem.states.Nonempty
  · refine (D.fbpSystem.run_cost_le e D.fbp_init D.fbp_move _ hstep).trans ?_
    have hu := uniform_cost_le' e _ hne hst
    have hr : D.fbpSystem.rankBound + 1 ≤ 4 * D.M ^ 2 + 2 * D.R.card + 4 := by
      have := D.fbp_rankBound_le; have := D.capJ_le_sq; have := D.capL_le_sq; omega
    calc (Rand.uniform D.fbpSystem.states).cost e + (D.fbpSystem.rankBound + 1) * (stepBound e D.M : ℝ≥0∞)
        ≤ ((4 * (D.M * D.M + 2) ^ (e + 1) : ℕ) : ℝ≥0∞) + ((4 * D.M ^ 2 + 2 * D.R.card + 4 : ℕ) : ℝ≥0∞) *
            (stepBound e D.M : ℝ≥0∞) := by
          gcongr
          exact_mod_cast hr
      _ = _ := by push_cast; ring
  · rw [SwitchSystem.run_empty _ (Finset.not_nonempty_iff_eq_empty.1 hne), Rand.cost_pure]; exact zero_le

end DegSeq

end RegularSampling
