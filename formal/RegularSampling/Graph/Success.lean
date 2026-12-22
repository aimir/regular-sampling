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

/-! ### FB′ -/

variable (D) in
open Classical in
/-- FB′'s stratum `(ℓ, j)`. -/
noncomputable def fbpStratum (l j : ℕ) : Finset D.Pairing :=
  D.pairings.filter fun π => D.fbpSystem.stratum π = some (l, j)

variable (D) in
/-- The minimal number of valid l-slots at a pairing with `ℓ` loops and `j` doubles (Lemma FB-L, forward). -/
def fminL (l j : ℕ) : ℕ :=
  2 * l * D.M ^ 2 - 2 * l * D.M * (3 * D.maxDeg ^ 2 + 8 * D.maxDeg + 4 * l + 8 * j)

variable (D) in
/-- FB′'s acceptance ratio for an l-step from `(ℓ, j)`: `(f_min/f̄) (b̲_L(ℓ − 1, j) / (M₂ M))`. -/
noncomputable def rhoL (l j : ℕ) : ℝ :=
  ((D.fminL l j : ℝ) * D.bloL (l - 1) j) / (((D.M2 * D.M : ℕ) : ℝ) * (2 * l * D.M ^ 2 : ℕ))

theorem fbp_stratum_iff {π : D.Pairing} {l j : ℕ} :
    D.fbpSystem.stratum π = some (l, j) ↔
      ((∀ u, D.mult π u u ≤ 2) ∧ (∀ u w, u ≠ w → D.mult π u w ≤ 2)) ∧ D.loops π = l ∧ D.doubles π = j := by
  classical
  simp only [fbpSystem]
  split_ifs with h
  · simp only [Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · simp only [reduceCtorEq, false_iff]
    exact fun h' => h h'.1

theorem bloL_le (l j : ℕ) : D.bloL l j ≤ D.M2 * D.M := by
  unfold bloL
  refine Int.toNat_le.2 ?_
  push_cast
  have : (0 : ℤ) ≤ l * D.maxDeg ^ 2 * D.M + 4 * j * D.M + 8 * j * D.maxDeg * D.M + 6 * D.maxDeg * D.M2 +
      2 * l * D.M2 + 4 * j * D.M2 + 2 * D.maxDeg ^ 2 * D.M2 := by positivity
  nlinarith

theorem rhoL_nonneg (l j : ℕ) : 0 ≤ D.rhoL l j := by
  unfold rhoL; positivity

theorem rhoL_le_one (l j : ℕ) : D.rhoL l j ≤ 1 := by
  unfold rhoL
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ ((D.M2 * D.M : ℕ) : ℝ) * (2 * l * D.M ^ 2 : ℕ) by positivity) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  rw [div_le_one hpos]
  have h1 : (D.fminL l j : ℝ) ≤ (2 * l * D.M ^ 2 : ℕ) := by exact_mod_cast Nat.sub_le _ _
  have h2 : (D.bloL (l - 1) j : ℝ) ≤ ((D.M2 * D.M : ℕ) : ℝ) := by exact_mod_cast bloL_le (l - 1) j
  have := mul_le_mul h1 h2 (by positivity) (by positivity)
  linarith

/-- An l-step of FB′ goes from stratum `(ℓ + 1, j)` to `(ℓ, j)`. -/
theorem lstep_stratum {π π' : D.Pairing} (hπ : π ∈ D.pairings) {l j : ℕ}
    (hst : D.fbpSystem.stratum π = some (l + 1, j)) {z : D.LSlot} (hz : z ∈ D.lslots π)
    (hmv : D.lmove π z = some π') : π' ∈ D.pairings ∧ D.fbpSystem.stratum π' = some (l, j) := by
  classical
  rw [fbp_stratum_iff] at hst
  obtain ⟨hst, hl, hj⟩ := hst
  unfold lmove at hmv
  split_ifs at hmv with hv
  obtain rfl := Option.some.inj hmv
  obtain ⟨hπ', hvv, hdiag, hoff⟩ := lmove_spec hπ hz hv
  generalize D.repair π _ = π' at hπ' hvv hdiag hoff ⊢
  have hst' : (∀ u, D.mult π' u u ≤ 2) ∧ (∀ u w, u ≠ w → D.mult π' u w ≤ 2) := by
    refine ⟨fun u => ?_, fun u w huw => ?_⟩
    · by_cases hu : u = D.owner z.1
      · subst hu; have := hst.1 (D.owner z.1); omega
      · rw [hdiag u hu]; exact hst.1 u
    · rcases hoff u w huw with h | h
      · omega
      · rw [h]; exact hst.2 u w huw
  have hloops : D.loops π' + 1 = D.loops π := by
    unfold loops
    rw [card_loopPoints, card_loopPoints,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (D.owner z.1)),
      ← Finset.add_sum_erase _ (fun u => D.mult π u u) (Finset.mem_univ (D.owner z.1)),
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
  exact ⟨hπ', fbp_stratum_iff.2 ⟨hst', by omega, by omega⟩⟩

/-- A d-step of FB′ goes from stratum `(0, j + 1)` to `(0, j)`. -/
theorem dstep_stratum {π π' : D.Pairing} (hπ : π ∈ D.pairings) {j : ℕ}
    (hst : D.fbpSystem.stratum π = some (0, j + 1)) {z : D.DSlot} (hz : z ∈ D.dslots π)
    (hmv : D.dmove π z = some π') : π' ∈ D.pairings ∧ D.fbpSystem.stratum π' = some (0, j) := by
  classical
  rw [fbp_stratum_iff] at hst
  obtain ⟨hst, hl, hj⟩ := hst
  unfold dmove at hmv
  split_ifs at hmv with hv
  obtain rfl := Option.some.inj hmv
  have hm : ∀ a b, D.mult π a b ≤ 2 := fun a b => by
    by_cases hab : a = b
    · subst hab; exact hst.1 a
    · exact hst.2 a b hab
  obtain ⟨hπ', hm0', hm', hiff⟩ := dmove_spec hπ hl hm hz hv
  have hz' := hz
  simp only [dslots, Finset.mem_filter, Finset.mem_univ, true_and] at hz'
  have hdd := doubles_succ hπ hz'.2.2.2.1 hz'.2.2.2.2 hiff
  generalize D.repair π _ = π' at hπ' hm0' hm' hiff hdd ⊢
  exact ⟨hπ', fbp_stratum_iff.2 ⟨⟨fun u => hm' u u, fun u w _ => hm' u w⟩, loops_eq_zero_of hm0', by omega⟩⟩

theorem fbp_slots_l {π : D.Pairing} {l j : ℕ} (hst : D.fbpSystem.stratum π = some (l + 1, j)) :
    D.fbpSystem.slots π = (D.lslots π).map Function.Embedding.inl := by
  rw [fbp_stratum_iff] at hst
  show (if 0 < D.loops π then _ else _) = _
  rw [if_pos (by omega)]

theorem fbp_slots_d {π : D.Pairing} {j : ℕ} (hst : D.fbpSystem.stratum π = some (0, j)) :
    D.fbpSystem.slots π = (D.dslots π).map Function.Embedding.inr := by
  rw [fbp_stratum_iff] at hst
  show (if 0 < D.loops π then _ else _) = _
  rw [if_neg (by omega)]

/-- The double counting for FB′'s l-steps: `|X(ℓ+1, j)| f_min ≤ |X(ℓ, j)| M₂ M`. -/
theorem fbp_card_mul_le_l (l j : ℕ) :
    (D.fbpStratum (l + 1) j).card * D.fminL (l + 1) j ≤ (D.fbpStratum l j).card * (D.M2 * D.M) := by
  classical
  have := D.fbpSystem.card_mul_le (some (l + 1, j)) (some (l, j)) (D.fminL (l + 1) j) (D.M2 * D.M) ?_ ?_ ?_
  · convert this using 3 <;> (ext x; simp only [fbpStratum, Finset.mem_filter]; rfl)
  · intro π hπ hst z hz π' hmv
    rw [fbp_slots_l hst] at hz
    obtain ⟨z', hz', rfl⟩ := Finset.mem_map.1 hz
    exact lstep_stratum hπ hst hz' hmv
  · intro π hπ hst
    change π ∈ D.pairings at hπ
    rw [fbp_slots_l hst]
    have hst' := fbp_stratum_iff.1 hst
    have hF := flF hπ hst'.1.2
    rw [hst'.2.1, hst'.2.2] at hF
    have heq : (((D.lslots π).map Function.Embedding.inl).filter fun z => (D.fbpSystem.move π z).isSome).card =
        ((D.lslots π).filter (D.lvalid π)).card := by
      rw [Finset.filter_map, Finset.card_map]
      congr 1
      ext z
      by_cases hv : D.lvalid π z <;> simp [fbpSystem, lmove, hv]
    rw [heq]
    unfold fminL
    omega
  · intro π' _ _
    unfold SwitchSystem.bcount
    refine le_trans ?_ ((card_lback_le π').trans (le_of_eq card_ltuples))
    refine Finset.card_le_card_of_surjOn (fun p => (⟨p.1, Sum.inl p.2⟩ : Σ _ : D.Pairing, D.PSlot)) ?_
    rintro ⟨π, z⟩ hp
    simp only [Finset.coe_filter, Finset.mem_sigma, Set.mem_setOf_eq] at hp
    obtain ⟨⟨hπ, hz⟩, hst, hmv⟩ := hp
    rw [fbp_slots_l hst] at hz
    obtain ⟨z', hz', rfl⟩ := Finset.mem_map.1 hz
    refine ⟨⟨π, z'⟩, ?_, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_sigma, Set.mem_setOf_eq]
    exact ⟨⟨hπ, hz'⟩, hmv⟩

/-- The double counting for FB′'s d-steps: `|X(0, j+1)| f_min ≤ |X(0, j)| M₂²`. -/
theorem fbp_card_mul_le_d (j : ℕ) :
    (D.fbpStratum 0 (j + 1)).card * D.fminD (j + 1) ≤ (D.fbpStratum 0 j).card * D.M2 ^ 2 := by
  classical
  have := D.fbpSystem.card_mul_le (some (0, j + 1)) (some (0, j)) (D.fminD (j + 1)) (D.M2 ^ 2) ?_ ?_ ?_
  · convert this using 3 <;> (ext x; simp only [fbpStratum, Finset.mem_filter]; rfl)
  · intro π hπ hst z hz π' hmv
    rw [fbp_slots_d hst] at hz
    obtain ⟨z', hz', rfl⟩ := Finset.mem_map.1 hz
    exact dstep_stratum hπ hst hz' hmv
  · intro π hπ hst
    change π ∈ D.pairings at hπ
    rw [fbp_slots_d hst]
    have hst' := fbp_stratum_iff.1 hst
    have hm : ∀ a b, D.mult π a b ≤ 2 := fun a b => by
      by_cases hab : a = b
      · subst hab; exact hst'.1.1 a
      · exact hst'.1.2 a b hab
    have hF := fbF hπ hst'.2.1 hm
    rw [hst'.2.2] at hF
    have heq : (((D.dslots π).map Function.Embedding.inr).filter fun z => (D.fbpSystem.move π z).isSome).card =
        ((D.dslots π).filter (D.dvalid π)).card := by
      rw [Finset.filter_map, Finset.card_map]
      congr 1
      ext z
      by_cases hv : D.dvalid π z <;> simp [fbpSystem, dmove, hv]
    rw [heq]
    unfold fminD
    omega
  · intro π' _ _
    unfold SwitchSystem.bcount
    refine le_trans ?_ ((card_dback_le π').trans (le_of_add_le_left (le_of_eq (card_dtuples (D := D)))))
    refine Finset.card_le_card_of_surjOn (fun p => (⟨p.1, Sum.inr p.2⟩ : Σ _ : D.Pairing, D.PSlot)) ?_
    rintro ⟨π, z⟩ hp
    simp only [Finset.coe_filter, Finset.mem_sigma, Set.mem_setOf_eq] at hp
    obtain ⟨⟨hπ, hz⟩, hst, hmv⟩ := hp
    rw [fbp_slots_d hst] at hz
    obtain ⟨z', hz', rfl⟩ := Finset.mem_map.1 hz
    refine ⟨⟨π, z'⟩, ?_, rfl⟩
    simp only [Finset.coe_filter, Finset.mem_sigma, Set.mem_setOf_eq]
    exact ⟨⟨hπ, hz'⟩, hmv⟩

/-- A generic step: `|X| ≥ |X′| f_min / b_max` turns `|X| σ b / F` into `|X′| σ ρ` with `ρ = f_min b / (b_max F)`. -/
theorem ratio_step {x x' f bmax b F σ : ℝ} (hx : x' * f ≤ x * bmax) (hx0 : 0 ≤ x) (hσ : 0 ≤ σ) (hb : 0 ≤ b)
    (hF : 0 ≤ F) (hbm : 0 ≤ bmax) (hf : 0 ≤ f) (hx'0 : 0 ≤ x') :
    x' * σ * (f * b / (bmax * F)) ≤ x * (σ * b / F) := by
  rcases eq_or_lt_of_le (mul_nonneg hbm hF) with h0 | hpos
  · rw [← h0, div_zero, mul_zero]; positivity
  have hF' : 0 < F := lt_of_le_of_ne hF (fun h => by rw [← h, mul_zero] at hpos; exact lt_irrefl _ hpos)
  have hbm' : 0 < bmax := lt_of_le_of_ne hbm (fun h => by rw [← h, zero_mul] at hpos; exact lt_irrefl _ hpos)
  rw [← mul_div_assoc, div_le_iff₀ hpos]
  have e : x * (σ * b / F) * (bmax * F) = (x * bmax) * (σ * b) := by field_simp
  rw [e]
  calc x' * σ * (f * b) = (x' * f) * (σ * b) := by ring
    _ ≤ _ := by gcongr

theorem one_le_capL : 1 ≤ D.capL := by
  unfold capL logm; exact le_add_left (Nat.le_add_left 1 _)

open Classical in
/-- One step of FB′'s recursion at `(ℓ, j)` with `ℓ < L`, `j ≤ J`: an l-step from `(ℓ+1, j)`, and at `ℓ = 0` also a
d-step from `(0, j+1)`. -/
theorem fbp_sigma_step {l j : ℕ} (hl : l < D.capL) (hj : j ≤ D.capJ) :
    1 / (D.pairings.card : ℝ) + (D.fbpSystem.sigma (some (l + 1, j)) : ℝ) * D.bloL l j / (2 * (l + 1) * D.M ^ 2 : ℕ) +
      (if l = 0 ∧ j < D.capJ then
        (D.fbpSystem.sigma (some (0, j + 1)) : ℝ) * D.bloD j / (4 * (j + 1) * D.M ^ 2 : ℕ) else 0) ≤
      D.fbpSystem.sigma (some (l, j)) := by
  have hini : D.fbpSystem.initial (some (l, j)) = true := by
    simp only [fbpSystem, decide_eq_true_eq]; omega
  have hmemL : some (l + 1, j) ∈ D.fbpSystem.strata.filter fun t => D.fbpSystem.rank (some (l, j)) <
      D.fbpSystem.rank t ∧ D.fbpSystem.final t = false := by
    refine Finset.mem_filter.2 ⟨?_, ?_, ?_⟩
    · show some (l + 1, j) ∈ ((Finset.range (D.capL + 1)) ×ˢ (Finset.range (D.capJ + 1))).image some
      exact Finset.mem_image.2 ⟨(l + 1, j), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
        Finset.mem_range.2 (by omega)⟩, rfl⟩
    · show ((some (l, j)).getD (0, 0)).1 + ((some (l, j)).getD (0, 0)).2 <
        ((some (l + 1, j)).getD (0, 0)).1 + ((some (l + 1, j)).getD (0, 0)).2
      simp
    · show decide (some (l + 1, j) = some (0, 0)) = false
      simp
  have hbL : D.fbpSystem.blo (some (l + 1, j)) (some (l, j)) = D.bloL l j := by simp [fbpSystem]
  have hfL : D.fbpSystem.fbar (some (l + 1, j)) = 2 * (l + 1) * D.M ^ 2 := by simp [fbpSystem]
  split_ifs with hd
  · obtain ⟨rfl, hj'⟩ := hd
    have hmemD : some (0, j + 1) ∈ D.fbpSystem.strata.filter fun t => D.fbpSystem.rank (some (0, j)) <
        D.fbpSystem.rank t ∧ D.fbpSystem.final t = false := by
      refine Finset.mem_filter.2 ⟨?_, ?_, ?_⟩
      · show some (0, j + 1) ∈ ((Finset.range (D.capL + 1)) ×ˢ (Finset.range (D.capJ + 1))).image some
        exact Finset.mem_image.2 ⟨(0, j + 1), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
          Finset.mem_range.2 (by omega)⟩, rfl⟩
      · show ((some (0, j)).getD (0, 0)).1 + ((some (0, j)).getD (0, 0)).2 <
          ((some (0, j + 1)).getD (0, 0)).1 + ((some (0, j + 1)).getD (0, 0)).2
        simp
      · show decide (some (0, j + 1) = some (0, 0)) = false
        simp
    have h := D.fbpSystem.sigma_ge (some (0, j)) {some (1, j), some (0, j + 1)} (by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hmemL
      · exact hmemD)
    rw [Finset.sum_pair (by simp), hini, if_pos rfl] at h
    have hbD : D.fbpSystem.blo (some (0, j + 1)) (some (0, j)) = D.bloD j := by simp [fbpSystem]
    have hfD : D.fbpSystem.fbar (some (0, j + 1)) = 4 * (j + 1) * D.M ^ 2 := by simp [fbpSystem]
    rw [hbL, hfL, hbD, hfD, show D.fbpSystem.states = D.pairings from rfl] at h
    have h' : (((1 / (D.pairings.card : ℚ) + (D.fbpSystem.sigma (some (0 + 1, j)) * D.bloL 0 j /
        ((2 * (0 + 1) * D.M ^ 2 : ℕ) : ℚ) + D.fbpSystem.sigma (some (0, j + 1)) * D.bloD j /
        ((4 * (j + 1) * D.M ^ 2 : ℕ) : ℚ))) : ℚ) : ℝ) ≤ (D.fbpSystem.sigma (some (0, j)) : ℝ) := by
      exact_mod_cast h
    push_cast at h' ⊢
    linarith
  · have h := D.fbpSystem.sigma_ge (some (l, j)) {some (l + 1, j)} (by
      intro t ht
      rw [Finset.mem_singleton] at ht
      subst ht
      exact hmemL)
    rw [Finset.sum_singleton, hini, if_pos rfl, hbL, hfL, show D.fbpSystem.states = D.pairings from rfl] at h
    have h' : ((1 / (D.pairings.card : ℚ) + D.fbpSystem.sigma (some (l + 1, j)) * D.bloL l j /
        ((2 * (l + 1) * D.M ^ 2 : ℕ) : ℚ) : ℚ) : ℝ) ≤ (D.fbpSystem.sigma (some (l, j)) : ℝ) := by
      exact_mod_cast h
    push_cast at h' ⊢
    linarith

theorem fbp_sigma_top {j : ℕ} (hj : j ≤ D.capJ) :
    1 / (D.pairings.card : ℝ) ≤ D.fbpSystem.sigma (some (D.capL, j)) := by
  have h := D.fbpSystem.sigma_ge (some (D.capL, j)) ∅ (Finset.empty_subset _)
  have hini : D.fbpSystem.initial (some (D.capL, j)) = true := by
    simp only [fbpSystem, decide_eq_true_eq]; omega
  rw [Finset.sum_empty, add_zero, hini, if_pos rfl] at h
  have h' : ((1 / (D.fbpSystem.states.card : ℚ) : ℚ) : ℝ) ≤ (D.fbpSystem.sigma (some (D.capL, j)) : ℝ) := by
    exact_mod_cast h
  push_cast at h' ⊢
  exact h'

/-- **FB′'s success, deterministic part**: with `r ≤ ρ_L` on every l-step,
`|X(0,0)| σ(0,0) ≥ Pr(initial event) · r^L · Π_{i ≤ J} ρ_D(i)`. -/
theorem fbp_success_ge (r : ℝ) (hr0 : 0 ≤ r)
    (hr : ∀ i j, 1 ≤ i → i ≤ D.capL → j ≤ D.capJ → r ≤ D.rhoL i j) :
    (∑ j ∈ Finset.range (D.capJ + 1), ∑ l ∈ Finset.range (D.capL + 1),
        ((D.fbpStratum l j).card : ℝ) / D.pairings.card) * r ^ D.capL *
        ∏ i ∈ Finset.range D.capJ, D.rhoD (i + 1) ≤
      (D.fbpStratum 0 0).card * (D.fbpSystem.sigma (some (0, 0)) : ℝ) := by
  classical
  have hL1 : 1 ≤ D.capL := one_le_capL
  have hr1 : r ≤ 1 := (hr 1 0 le_rfl hL1 (Nat.zero_le _)).trans (rhoL_le_one 1 0)
  have hN : (0 : ℝ) ≤ D.pairings.card := by positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℕ → ℝ, Q = fun l j => (D.fbpStratum l j).card * (D.fbpSystem.sigma (some (l, j)) : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ → ℝ, a = fun l j => ((D.fbpStratum l j).card : ℝ) / D.pairings.card := ⟨_, rfl⟩
  have hQe : ∀ l j, Q l j = (D.fbpStratum l j).card * (D.fbpSystem.sigma (some (l, j)) : ℝ) := fun l j => by rw [hQ]
  have hae : ∀ l j, a l j = (D.fbpStratum l j).card * (1 / (D.pairings.card : ℝ)) := fun l j => by
    rw [ha, mul_one_div]
  have ha0 : ∀ l j, 0 ≤ a l j := fun l j => by rw [hae]; positivity
  have hσ0 : ∀ l j, (0 : ℝ) ≤ D.fbpSystem.sigma (some (l, j)) := fun l j => by
    exact_mod_cast D.fbpSystem.sigma_nonneg _
  have hQ0 : ∀ l j, 0 ≤ Q l j := fun l j => by rw [hQe]; exact mul_nonneg (by positivity) (hσ0 l j)
  -- the l-step and d-step bounds
  have hlstep : ∀ l j, Q (l + 1) j * D.rhoL (l + 1) j ≤ (D.fbpStratum l j).card *
      ((D.fbpSystem.sigma (some (l + 1, j)) : ℝ) * D.bloL l j / (2 * (l + 1) * D.M ^ 2 : ℕ)) := by
    intro l j
    have hdc : ((D.fbpStratum (l + 1) j).card : ℝ) * D.fminL (l + 1) j ≤
        (D.fbpStratum l j).card * ((D.M2 * D.M : ℕ) : ℝ) := by exact_mod_cast fbp_card_mul_le_l l j
    have := ratio_step (b := (D.bloL l j : ℝ)) (F := ((2 * (l + 1) * D.M ^ 2 : ℕ) : ℝ))
      (σ := (D.fbpSystem.sigma (some (l + 1, j)) : ℝ)) hdc (by positivity) (hσ0 _ _) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity)
    rw [hQe]
    simpa only [rhoL, Nat.add_sub_cancel] using this
  have hdstep : ∀ j, Q 0 (j + 1) * D.rhoD (j + 1) ≤ (D.fbpStratum 0 j).card *
      ((D.fbpSystem.sigma (some (0, j + 1)) : ℝ) * D.bloD j / (4 * (j + 1) * D.M ^ 2 : ℕ)) := by
    intro j
    have hdc : ((D.fbpStratum 0 (j + 1)).card : ℝ) * D.fminD (j + 1) ≤
        (D.fbpStratum 0 j).card * ((D.M2 : ℝ) ^ 2) := by exact_mod_cast fbp_card_mul_le_d j
    have := ratio_step (b := (D.bloD j : ℝ)) (F := ((4 * (j + 1) * D.M ^ 2 : ℕ) : ℝ))
      (σ := (D.fbpSystem.sigma (some (0, j + 1)) : ℝ)) hdc (by positivity) (hσ0 _ _) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity)
    rw [hQe]
    simpa only [rhoD, Nat.add_sub_cancel] using this
  -- (A) along the l-chain at fixed `j`, from `ℓ = 1` up
  have hA : ∀ j ≤ D.capJ, (∑ k ∈ Finset.range D.capL, a (k + 1) j) * r ^ (D.capL - 1) ≤ Q 1 j := by
    intro j hj
    have hu := unroll_chain (D.capL - 1) (fun k => Q (k + 1) j) (fun k => a (k + 1) j)
      (fun k => D.rhoL (k + 1) j)
      (fun k hk => by
        have hs := fbp_sigma_step (D := D) (l := k + 1) (j := j) (by omega) hj
        rw [if_neg (by omega), add_zero] at hs
        have h2 := hlstep (k + 1) j
        show a (k + 1) j + Q (k + 1 + 1) j * D.rhoL (k + 1 + 1) j ≤ Q (k + 1) j
        rw [hae, hQe (k + 1)]
        calc ((D.fbpStratum (k + 1) j).card : ℝ) * (1 / D.pairings.card) + Q (k + 1 + 1) j * D.rhoL (k + 1 + 1) j
            ≤ (D.fbpStratum (k + 1) j).card * (1 / D.pairings.card) + (D.fbpStratum (k + 1) j).card *
              ((D.fbpSystem.sigma (some (k + 1 + 1, j)) : ℝ) * D.bloL (k + 1) j /
                (2 * (k + 1 + 1) * D.M ^ 2 : ℕ)) := by linarith
          _ = (D.fbpStratum (k + 1) j).card * (1 / D.pairings.card + (D.fbpSystem.sigma (some (k + 1 + 1, j)) : ℝ) *
              D.bloL (k + 1) j / (2 * (k + 1 + 1) * D.M ^ 2 : ℕ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity))
      (by
        show a (D.capL - 1 + 1) j ≤ Q (D.capL - 1 + 1) j
        rw [Nat.sub_add_cancel hL1, hae, hQe]
        exact mul_le_mul_of_nonneg_left (fbp_sigma_top hj) (by positivity))
      (fun k => ha0 _ _) (fun k => rhoL_nonneg _ _) (fun k => rhoL_le_one _ _)
    have hprod : r ^ (D.capL - 1) ≤ ∏ i ∈ Finset.range (D.capL - 1), D.rhoL (i + 1 + 1) j := by
      calc r ^ (D.capL - 1) = ∏ _i ∈ Finset.range (D.capL - 1), r := by
            rw [Finset.prod_const, Finset.card_range]
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hr0) fun i hi => hr (i + 1 + 1) j (by omega)
          (by rw [Finset.mem_range] at hi; omega) hj
    rw [Nat.sub_add_cancel hL1] at hu
    calc (∑ k ∈ Finset.range D.capL, a (k + 1) j) * r ^ (D.capL - 1)
        ≤ (∑ k ∈ Finset.range D.capL, a (k + 1) j) * ∏ i ∈ Finset.range (D.capL - 1), D.rhoL (i + 1 + 1) j :=
          mul_le_mul_of_nonneg_left hprod (Finset.sum_nonneg fun k _ => ha0 _ _)
      _ ≤ Q 1 j := hu
  -- (B) at `ℓ = 0`
  have hB : ∀ j ≤ D.capJ, (∑ l ∈ Finset.range (D.capL + 1), a l j) * r ^ D.capL +
      (if j < D.capJ then Q 0 (j + 1) * D.rhoD (j + 1) else 0) ≤ Q 0 j := by
    intro j hj
    have hs := fbp_sigma_step (D := D) (l := 0) (j := j) (by omega) hj
    have h1 := hlstep 0 j
    have hr1' : r ≤ D.rhoL 1 j := hr 1 j le_rfl hL1 hj
    have hrL : r ^ D.capL = r ^ (D.capL - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hL1]
    have hsum : ∑ l ∈ Finset.range (D.capL + 1), a l j = (∑ k ∈ Finset.range D.capL, a (k + 1) j) + a 0 j :=
      Finset.sum_range_succ' _ _
    have hrL1 : r ^ D.capL ≤ 1 := pow_le_one₀ hr0 hr1
    have hpart : (∑ k ∈ Finset.range D.capL, a (k + 1) j) * r ^ D.capL ≤ Q 1 j * D.rhoL 1 j := by
      rw [hrL, ← mul_assoc]
      exact mul_le_mul (hA j hj) hr1' hr0 (hQ0 1 j)
    have ha0' : a 0 j * r ^ D.capL ≤ a 0 j := mul_le_of_le_one_right (ha0 0 j) hrL1
    rw [hsum, add_mul, hQe 0 j, hae 0 j]
    rw [hae 0 j] at ha0'
    by_cases hd : j < D.capJ
    · rw [if_pos hd]
      rw [if_pos ⟨rfl, hd⟩] at hs
      have h2 := hdstep j
      calc (∑ k ∈ Finset.range D.capL, a (k + 1) j) * r ^ D.capL +
            (D.fbpStratum 0 j).card * (1 / (D.pairings.card : ℝ)) * r ^ D.capL + Q 0 (j + 1) * D.rhoD (j + 1)
          ≤ (D.fbpStratum 0 j).card * (1 / (D.pairings.card : ℝ)) + Q (0 + 1) j * D.rhoL (0 + 1) j +
            Q 0 (j + 1) * D.rhoD (j + 1) := by linarith
        _ ≤ (D.fbpStratum 0 j).card * (1 / (D.pairings.card : ℝ) + (D.fbpSystem.sigma (some (0 + 1, j)) : ℝ) *
            D.bloL 0 j / (2 * (0 + 1) * D.M ^ 2 : ℕ) + (D.fbpSystem.sigma (some (0, j + 1)) : ℝ) * D.bloD j /
            (4 * (j + 1) * D.M ^ 2 : ℕ)) := by
            have e : (D.fbpStratum 0 j).card * (1 / (D.pairings.card : ℝ) + (D.fbpSystem.sigma (some (0 + 1, j)) : ℝ) *
                D.bloL 0 j / (2 * (0 + 1) * D.M ^ 2 : ℕ) + (D.fbpSystem.sigma (some (0, j + 1)) : ℝ) * D.bloD j /
                (4 * (j + 1) * D.M ^ 2 : ℕ)) = (D.fbpStratum 0 j).card * (1 / (D.pairings.card : ℝ)) +
                (D.fbpStratum 0 j).card * ((D.fbpSystem.sigma (some (0 + 1, j)) : ℝ) * D.bloL 0 j /
                (2 * (0 + 1) * D.M ^ 2 : ℕ)) + (D.fbpStratum 0 j).card * ((D.fbpSystem.sigma (some (0, j + 1)) : ℝ) *
                D.bloD j / (4 * (j + 1) * D.M ^ 2 : ℕ)) := by ring
            rw [e]
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
    · rw [if_neg hd, add_zero]
      rw [if_neg (fun h => hd h.2), add_zero] at hs
      calc (∑ k ∈ Finset.range D.capL, a (k + 1) j) * r ^ D.capL +
            (D.fbpStratum 0 j).card * (1 / (D.pairings.card : ℝ)) * r ^ D.capL
          ≤ (D.fbpStratum 0 j).card * (1 / (D.pairings.card : ℝ)) + Q (0 + 1) j * D.rhoL (0 + 1) j := by linarith
        _ ≤ (D.fbpStratum 0 j).card * (1 / (D.pairings.card : ℝ) + (D.fbpSystem.sigma (some (0 + 1, j)) : ℝ) *
            D.bloL 0 j / (2 * (0 + 1) * D.M ^ 2 : ℕ)) := by
            have e : (D.fbpStratum 0 j).card * (1 / (D.pairings.card : ℝ) + (D.fbpSystem.sigma (some (0 + 1, j)) : ℝ) *
                D.bloL 0 j / (2 * (0 + 1) * D.M ^ 2 : ℕ)) = (D.fbpStratum 0 j).card * (1 / (D.pairings.card : ℝ)) +
                (D.fbpStratum 0 j).card * ((D.fbpSystem.sigma (some (0 + 1, j)) : ℝ) * D.bloL 0 j /
                (2 * (0 + 1) * D.M ^ 2 : ℕ)) := by ring
            rw [e]
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  -- (C) along the d-chain
  have hC := unroll_chain D.capJ (fun j => Q 0 j) (fun j => (∑ l ∈ Finset.range (D.capL + 1), a l j) * r ^ D.capL)
    D.rhoD
    (fun j hj => by
      have := hB j hj.le
      rw [if_pos hj] at this
      exact this)
    (by
      have := hB D.capJ le_rfl
      rw [if_neg (lt_irrefl _), add_zero] at this
      exact this)
    (fun j => mul_nonneg (Finset.sum_nonneg fun l _ => ha0 _ _) (pow_nonneg hr0 _)) rhoD_nonneg rhoD_le_one
  rw [← Finset.sum_mul, hQe] at hC
  rw [ha] at hC
  exact hC

end DegSeq

end RegularSampling
