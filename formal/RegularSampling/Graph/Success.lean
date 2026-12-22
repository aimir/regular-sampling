/-
  FB-SUCC′, deterministic part: the success probability of FB is at least the probability of its initial event times
  the product of the per-step acceptance ratios `ρ_i = (f_min(i)/f̄(i)) (b̲(i−1)/b̄)`.
-/
import RegularSampling.Graph.SuccCount
import RegularSampling.Graph.SwitchSamplers
import RegularSampling.Sampler.SwitchingBounds

namespace RegularSampling

/-- **Unrolling a chain of lower bounds**: if `Q j ≥ a j + ρ_{j+1} Q (j+1)` for `j < J` and `Q J ≥ a J`, with
`a ≥ 0` and `0 ≤ ρ ≤ 1`, then `Q 0 ≥ (Σ_{k ≤ J} a k) Π_{i=1}^{J} ρ_i`. -/
theorem unroll_chain : ∀ (J : ℕ) (Q a ρ : ℕ → ℝ), (∀ j < J, a j + Q (j + 1) * ρ (j + 1) ≤ Q j) → a J ≤ Q J →
    (∀ j, 0 ≤ a j) → (∀ j, 0 ≤ ρ j) → (∀ j, ρ j ≤ 1) →
    (∑ k ∈ Finset.range (J + 1), a k) * ∏ i ∈ Finset.range J, ρ (i + 1) ≤ Q 0
  | 0, Q, a, ρ, _, hJ, _, _, _ => by simpa using hJ
  | J + 1, Q, a, ρ, hQ, hJ, ha, hρ0, hρ1 => by
    have ih := unroll_chain J (fun j => Q (j + 1)) (fun j => a (j + 1)) (fun j => ρ (j + 1))
      (fun j hj => hQ (j + 1) (by omega)) hJ (fun j => ha _) (fun j => hρ0 _) (fun j => hρ1 _)
    have h0 := hQ 0 (by omega)
    have hp0 : 0 ≤ ∏ i ∈ Finset.range J, ρ (i + 1 + 1) := Finset.prod_nonneg fun i _ => hρ0 _
    have hp1 : ∏ i ∈ Finset.range J, ρ (i + 1 + 1) ≤ 1 := Finset.prod_le_one₀ (fun i _ => hρ0 _) fun i _ => hρ1 _
    rw [Finset.sum_range_succ', Finset.prod_range_succ']
    simp only [zero_add] at h0 ⊢
    have hs0 : 0 ≤ ∑ k ∈ Finset.range (J + 1), a (k + 1) := Finset.sum_nonneg fun k _ => ha _
    have e1 : (∑ k ∈ Finset.range (J + 1), a (k + 1) + a 0) * ((∏ i ∈ Finset.range J, ρ (i + 1 + 1)) * ρ 1) =
        ρ 1 * ((∑ k ∈ Finset.range (J + 1), a (k + 1)) * ∏ i ∈ Finset.range J, ρ (i + 1 + 1)) +
          a 0 * ((∏ i ∈ Finset.range J, ρ (i + 1 + 1)) * ρ 1) := by ring
    rw [e1]
    have h2 : a 0 * ((∏ i ∈ Finset.range J, ρ (i + 1 + 1)) * ρ 1) ≤ a 0 := by
      have : (∏ i ∈ Finset.range J, ρ (i + 1 + 1)) * ρ 1 ≤ 1 := by
        nlinarith [hρ0 1, hρ1 1]
      nlinarith [ha 0]
    have h3 : ρ 1 * ((∑ k ∈ Finset.range (J + 1), a (k + 1)) * ∏ i ∈ Finset.range J, ρ (i + 1 + 1)) ≤
        ρ 1 * Q 1 := mul_le_mul_of_nonneg_left ih (hρ0 1)
    linarith

namespace DegSeq

variable {n : ℕ} (D : DegSeq n)

open Classical in
/-- FB's stratum `j`: loop-free pairings of multiplicity ≤ 2 with `j` doubles. -/
noncomputable def fbStratum (j : ℕ) : Finset D.Pairing := D.pairings.filter fun π => D.fbSystem.stratum π = some j

/-- The minimal number of valid d-slots at a pairing with `j` doubles (Lemma FB-F). -/
def fminD (j : ℕ) : ℕ := 4 * j * D.M ^ 2 - 4 * j * D.M * (16 * D.maxDeg ^ 2 + 8 * j)

/-- FB's acceptance ratio for the `i`-th d-step from the end: `(f_min(i) / f̄(i)) (b̲_D(i − 1) / M₂²)`. -/
noncomputable def rhoD (i : ℕ) : ℝ :=
  ((D.fminD i : ℝ) * D.bloD (i - 1)) / ((D.M2 : ℝ) ^ 2 * (4 * i * D.M ^ 2 : ℕ))

variable {D}

theorem fb_stratum_iff {π : D.Pairing} {j : ℕ} :
    D.fbSystem.stratum π = some j ↔ D.loops π = 0 ∧ (∀ u w, D.mult π u w ≤ 2) ∧ D.doubles π = j := by
  classical
  simp only [fbSystem]
  split_ifs with h
  · simp [h]
  · simp only [reduceCtorEq, false_iff]
    exact fun h' => h ⟨h'.1, h'.2.1⟩

theorem bloD_le (j : ℕ) : D.bloD j ≤ D.M2 ^ 2 := by
  unfold bloD
  have : ((D.M2 : ℤ) ^ 2 - D.sumSq - 3 * D.M * D.maxDeg ^ 4 - 4 * D.M * D.maxDeg ^ 3 -
      24 * j * D.maxDeg * D.M2) ≤ ((D.M2 ^ 2 : ℕ) : ℤ) := by
    push_cast
    have : (0 : ℤ) ≤ D.sumSq + 3 * D.M * D.maxDeg ^ 4 + 4 * D.M * D.maxDeg ^ 3 + 24 * j * D.maxDeg * D.M2 := by
      positivity
    linarith
  exact Int.toNat_le.2 this

theorem rhoD_nonneg (i : ℕ) : 0 ≤ D.rhoD i := by
  unfold rhoD; positivity

theorem rhoD_le_one (i : ℕ) : D.rhoD i ≤ 1 := by
  unfold rhoD
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (D.M2 : ℝ) ^ 2 * (4 * i * D.M ^ 2 : ℕ) by positivity) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  rw [div_le_one hpos]
  have h1 : (D.fminD i : ℝ) ≤ (4 * i * D.M ^ 2 : ℕ) := by
    exact_mod_cast Nat.sub_le _ _
  have h2 : (D.bloD (i - 1) : ℝ) ≤ (D.M2 : ℝ) ^ 2 := by exact_mod_cast bloD_le (i - 1)
  have := mul_le_mul h1 h2 (by positivity) (by positivity)
  linarith

/-- The double counting for FB's d-steps: `|S_{j+1}| f_min(j+1) ≤ |S_j| M₂²`. -/
theorem fb_card_mul_le (j : ℕ) :
    (D.fbStratum (j + 1)).card * D.fminD (j + 1) ≤ (D.fbStratum j).card * D.M2 ^ 2 := by
  classical
  have := D.fbSystem.card_mul_le (some (j + 1)) (some j) (D.fminD (j + 1)) (D.M2 ^ 2) ?_ ?_ ?_
  · convert this using 3 <;> (ext x; simp only [fbStratum, Finset.mem_filter]; rfl)
  · intro π hπ hst z hz π' hmv
    change π ∈ D.pairings at hπ
    change z ∈ D.dslots π at hz
    change D.dmove π z = some π' at hmv
    rw [fb_stratum_iff] at hst
    unfold dmove at hmv
    split_ifs at hmv with hv
    obtain rfl := Option.some.inj hmv
    obtain ⟨hπ', hm0', hm', hiff⟩ := dmove_spec hπ hst.1 hst.2.1 hz hv
    have hz' := hz
    simp only [dslots, Finset.mem_filter, Finset.mem_univ, true_and] at hz'
    have hdd := doubles_succ hπ hz'.2.2.2.1 hz'.2.2.2.2 hiff
    refine ⟨hπ', ?_⟩
    rw [fb_stratum_iff]
    exact ⟨loops_eq_zero_of hm0', hm', by omega⟩
  · intro π hπ hst
    change π ∈ D.pairings at hπ
    rw [fb_stratum_iff] at hst
    have hF := fbF hπ hst.1 hst.2.1
    rw [hst.2.2] at hF
    have heq : ((D.fbSystem.slots π).filter fun z => (D.fbSystem.move π z).isSome) =
        (D.dslots π).filter (D.dvalid π) := by
      ext z
      by_cases hv : D.dvalid π z <;> simp [fbSystem, dmove, hv]
    rw [heq]
    unfold fminD
    omega
  · intro π' _ _
    unfold SwitchSystem.bcount
    refine le_trans ?_ ((card_dback_le π').trans (le_of_add_le_left (le_of_eq (card_dtuples (D := D)))))
    refine Finset.card_le_card fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_sigma] at hp ⊢
    exact ⟨hp.1, hp.2.2⟩

/-- One step of FB's chain: `σ(j) ≥ 1/N + σ(j+1) b̲_D(j) / f̄(j+1)` for `j < J`. -/
theorem fb_sigma_step {j : ℕ} (hj : j < D.capJ) :
    1 / (D.pairings.card : ℝ) + (D.fbSystem.sigma (some (j + 1)) : ℝ) * D.bloD j / (4 * (j + 1) * D.M ^ 2 : ℕ) ≤
      D.fbSystem.sigma (some j) := by
  classical
  have h := D.fbSystem.sigma_ge (some j) {some (j + 1)} (by
    intro t ht
    rw [Finset.mem_singleton] at ht
    subst ht
    refine Finset.mem_filter.2 ⟨?_, ?_, ?_⟩
    · show some (j + 1) ∈ (Finset.range (D.capJ + 1)).image some
      exact Finset.mem_image.2 ⟨j + 1, Finset.mem_range.2 (by omega), rfl⟩
    · show (some j).getD 0 < (some (j + 1)).getD 0
      simp
    · show decide (some (j + 1) = some 0) = false
      simp)
  have hini : D.fbSystem.initial (some j) = true := by simp [fbSystem]; omega
  rw [Finset.sum_singleton, hini, if_pos rfl] at h
  have hb : D.fbSystem.blo (some (j + 1)) (some j) = D.bloD j := by simp [fbSystem]
  have hf : D.fbSystem.fbar (some (j + 1)) = 4 * (j + 1) * D.M ^ 2 := by simp [fbSystem]
  rw [hb, hf] at h
  have h' : ((1 / (D.fbSystem.states.card : ℚ) + D.fbSystem.sigma (some (j + 1)) * D.bloD j /
      ((4 * (j + 1) * D.M ^ 2 : ℕ) : ℚ) : ℚ) : ℝ) ≤ (D.fbSystem.sigma (some j) : ℝ) := by exact_mod_cast h
  push_cast at h' ⊢
  exact h'

theorem fb_sigma_last : 1 / (D.pairings.card : ℝ) ≤ D.fbSystem.sigma (some D.capJ) := by
  classical
  have h := D.fbSystem.sigma_ge (some D.capJ) ∅ (Finset.empty_subset _)
  have hini : D.fbSystem.initial (some D.capJ) = true := by simp [fbSystem]
  rw [Finset.sum_empty, add_zero, hini, if_pos rfl] at h
  have h' : ((1 / (D.fbSystem.states.card : ℚ) : ℚ) : ℝ) ≤ (D.fbSystem.sigma (some D.capJ) : ℝ) := by
    exact_mod_cast h
  push_cast at h' ⊢
  exact h'

/-- **FB's success, deterministic part**: `|S₀| σ(0) ≥ Pr(initial event) · Π_{i ≤ J} ρ_i`. -/
theorem fb_success_ge :
    (∑ k ∈ Finset.range (D.capJ + 1), ((D.fbStratum k).card : ℝ) / D.pairings.card) *
        ∏ i ∈ Finset.range D.capJ, D.rhoD (i + 1) ≤
      (D.fbStratum 0).card * (D.fbSystem.sigma (some 0) : ℝ) := by
  classical
  refine unroll_chain D.capJ (fun j => (D.fbStratum j).card * (D.fbSystem.sigma (some j) : ℝ))
    (fun j => ((D.fbStratum j).card : ℝ) / D.pairings.card) D.rhoD (fun j hj => ?_) ?_ (fun j => by positivity)
    rhoD_nonneg rhoD_le_one
  · have hstep := fb_sigma_step hj
    have hσ := D.fbSystem.sigma_nonneg (some (j + 1))
    have hσ' : (0 : ℝ) ≤ D.fbSystem.sigma (some (j + 1)) := by exact_mod_cast hσ
    have hdc : ((D.fbStratum (j + 1)).card : ℝ) * D.fminD (j + 1) ≤ (D.fbStratum j).card * (D.M2 : ℝ) ^ 2 := by
      exact_mod_cast fb_card_mul_le j
    -- `|S_j| σ(j+1) b/f̄ ≥ |S_{j+1}| σ(j+1) ρ`
    have key : ((D.fbStratum (j + 1)).card : ℝ) * D.fbSystem.sigma (some (j + 1)) * D.rhoD (j + 1) ≤
        (D.fbStratum j).card * ((D.fbSystem.sigma (some (j + 1)) : ℝ) * D.bloD j / (4 * (j + 1) * D.M ^ 2 : ℕ)) := by
      unfold rhoD
      simp only [Nat.add_sub_cancel]
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (D.M2 : ℝ) ^ 2 * (4 * (j + 1) * D.M ^ 2 : ℕ) by positivity) with h0 | hpos
      · rw [← h0, div_zero, mul_zero]; positivity
      have hM2 : (0 : ℝ) < (D.M2 : ℝ) ^ 2 := by
        rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (D.M2 : ℝ) ^ 2 by positivity) with h | h
        · rw [← h, zero_mul] at hpos; exact absurd hpos (lt_irrefl _)
        · exact h
      have hf : (0 : ℝ) < ((4 * (j + 1) * D.M ^ 2 : ℕ) : ℝ) := by
        rcases eq_or_lt_of_le (show (0 : ℝ) ≤ ((4 * (j + 1) * D.M ^ 2 : ℕ) : ℝ) by positivity) with h | h
        · rw [← h, mul_zero] at hpos; exact absurd hpos (lt_irrefl _)
        · exact h
      rw [← mul_div_assoc, div_le_iff₀ hpos]
      have hb0 : (0 : ℝ) ≤ D.bloD j := by positivity
      have e : ((D.fbStratum j).card : ℝ) * ((D.fbSystem.sigma (some (j + 1)) : ℝ) * D.bloD j /
          ((4 * (j + 1) * D.M ^ 2 : ℕ) : ℝ)) * ((D.M2 : ℝ) ^ 2 * ((4 * (j + 1) * D.M ^ 2 : ℕ) : ℝ)) =
          ((D.fbStratum j).card * (D.M2 : ℝ) ^ 2) * ((D.fbSystem.sigma (some (j + 1)) : ℝ) * D.bloD j) := by
        field_simp
      rw [e]
      calc ((D.fbStratum (j + 1)).card : ℝ) * D.fbSystem.sigma (some (j + 1)) * (D.fminD (j + 1) * D.bloD j)
          = (((D.fbStratum (j + 1)).card : ℝ) * D.fminD (j + 1)) *
            ((D.fbSystem.sigma (some (j + 1)) : ℝ) * D.bloD j) := by ring
        _ ≤ _ := by gcongr
    have hN : (0 : ℝ) ≤ D.pairings.card := by positivity
    calc ((D.fbStratum j).card : ℝ) / D.pairings.card +
          (D.fbStratum (j + 1)).card * D.fbSystem.sigma (some (j + 1)) * D.rhoD (j + 1)
        ≤ (D.fbStratum j).card * (1 / D.pairings.card) +
          (D.fbStratum j).card * ((D.fbSystem.sigma (some (j + 1)) : ℝ) * D.bloD j /
            (4 * (j + 1) * D.M ^ 2 : ℕ)) := by
          rw [mul_one_div]; linarith
      _ = (D.fbStratum j).card * (1 / D.pairings.card +
          (D.fbSystem.sigma (some (j + 1)) : ℝ) * D.bloD j / (4 * (j + 1) * D.M ^ 2 : ℕ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hstep (by positivity)
  · rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left fb_sigma_last (by positivity)

end DegSeq

end RegularSampling
