/-
  Lemma FB-SUCC′ (full_proof.md III.3): the success probabilities of FB and FB′, from the deterministic part
  (`Graph/Success.lean`) and Lemma FB-INIT (`Graph/Init.lean`).
-/
import RegularSampling.Graph.Init
import RegularSampling.Graph.SuccNumerics

namespace RegularSampling

namespace DegSeq

variable {n : ℕ} {D : DegSeq n}

/-! ### The success probability as `|S₀| σ(0)` -/

theorem mem_fbStratum {π : D.Pairing} {j : ℕ} :
    π ∈ D.fbStratum j ↔ π ∈ D.pairings ∧ D.fbSystem.stratum π = some j := by
  unfold fbStratum; exact Finset.mem_filter

open Classical in
theorem card_fbStratum_zero : (D.fbStratum 0).card = D.graphs.card * ∏ j ∈ D.R, (D.y j).factorial := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := D.graphOf) (t := D.graphs) (fun π hπ => by
    rw [Finset.mem_coe, mem_fbStratum] at hπ
    exact Finset.mem_coe.2 (final_graphOf_mem D π hπ.1 hπ.2))]
  rw [Finset.sum_congr rfl fun H hH => ?_, Finset.sum_const, smul_eq_mul]
  rw [← card_final_graphOf D H hH]
  congr 1
  ext π
  rw [Finset.mem_filter, mem_fbStratum, Finset.mem_filter, and_assoc]

theorem fb_success_eq : (D.cFB : ℝ) * D.graphs.card = (D.fbStratum 0).card * (D.fbSystem.sigma (some 0) : ℝ) := by
  rw [card_fbStratum_zero, cFB]
  push_cast
  ring

theorem fbpStratum_zero : D.fbpStratum 0 0 = D.fbStratum 0 := by
  classical
  ext π
  rw [mem_fbStratum]
  simp only [fbpStratum, Finset.mem_filter]
  exact ⟨fun h => ⟨h.1, (fbp_final_iff D π h.1).1 h.2⟩, fun h => ⟨h.1, (fbp_final_iff D π h.1).2 h.2⟩⟩

theorem fbp_success_eq :
    (D.cFBp : ℝ) * D.graphs.card = (D.fbpStratum 0 0).card * (D.fbpSystem.sigma (some (0, 0)) : ℝ) := by
  rw [fbpStratum_zero, card_fbStratum_zero, cFBp]
  push_cast
  ring

/-! ### Per-step acceptance ratios -/

theorem real_le_natSub (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]; have : (a : ℝ) ≤ b := by exact_mod_cast h
    linarith

theorem real_le_toNat (z : ℤ) : (z : ℝ) ≤ ((z.toNat : ℕ) : ℝ) := by
  exact_mod_cast Int.self_le_toNat z

/-- `X Y ≥ 1 − a − b` when `X ≥ 1 − a`, `Y ≥ 1 − b`, `X, Y ≥ 0`, `a, b ≥ 0`. -/
theorem mul_ge_one_sub {X Y a b : ℝ} (hX : 1 - a ≤ X) (hY : 1 - b ≤ Y) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : 1 - (a + b) ≤ X * Y := by
  by_cases h : 1 - (a + b) ≤ 0
  · nlinarith
  push Not at h
  have h1 : 0 < 1 - a := by linarith
  have h2 : 0 < 1 - b := by linarith
  nlinarith [mul_le_mul hX hY h2.le hX0]

/-- **FB's per-step acceptance**: `ρ_D(i) ≥ 1 − ℓ_D` for `1 ≤ i ≤ J`. -/
theorem rhoD_ge (hM : 1 ≤ D.M) (hM2 : 0 < D.M2) {i : ℕ} (hi : 1 ≤ i) (hiJ : i ≤ D.capJ) :
    1 - (((16 * D.maxDeg ^ 2 + 8 * D.capJ : ℕ) : ℝ) / D.M + ((D.sumSq : ℝ) + 3 * D.M * D.maxDeg ^ 4 +
      4 * D.M * D.maxDeg ^ 3 + 24 * D.capJ * D.maxDeg * D.M2) / (D.M2 : ℝ) ^ 2) ≤ D.rhoD i := by
  have hMr : (1 : ℝ) ≤ D.M := by exact_mod_cast hM
  have hM2r : (0 : ℝ) < D.M2 := by exact_mod_cast hM2
  have hir : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hF : (0 : ℝ) < ((4 * i * D.M ^ 2 : ℕ) : ℝ) := by push_cast; positivity
  set X := (D.fminD i : ℝ) / ((4 * i * D.M ^ 2 : ℕ) : ℝ)
  set Y := (D.bloD (i - 1) : ℝ) / (D.M2 : ℝ) ^ 2
  have hρ : D.rhoD i = X * Y := by
    unfold rhoD; simp only [X, Y]; field_simp
  rw [hρ]
  refine mul_ge_one_sub ?_ ?_ (by positivity) (by positivity) (by positivity) (by positivity)
  · -- `f_min / f̄ ≥ 1 − (16Δ² + 8J)/M`
    simp only [X]
    rw [le_div_iff₀ hF]
    have h1 := real_le_natSub (4 * i * D.M ^ 2) (4 * i * D.M * (16 * D.maxDeg ^ 2 + 8 * i))
    unfold fminD
    refine le_trans ?_ h1
    push_cast
    have hiJ' : (i : ℝ) ≤ D.capJ := by exact_mod_cast hiJ
    have hM0 : (0 : ℝ) < D.M := by linarith
    rw [sub_mul, div_mul_eq_mul_div, mul_comm ((16 * (D.maxDeg : ℝ) ^ 2 + 8 * D.capJ)) _]
    rw [show (4 * (i : ℝ) * D.M ^ 2 * (16 * (D.maxDeg : ℝ) ^ 2 + 8 * D.capJ)) / D.M =
      4 * i * D.M * (16 * (D.maxDeg : ℝ) ^ 2 + 8 * D.capJ) by field_simp]
    have : 4 * (i : ℝ) * D.M * (16 * (D.maxDeg : ℝ) ^ 2 + 8 * i) ≤ 4 * i * D.M * (16 * (D.maxDeg : ℝ) ^ 2 + 8 * D.capJ) := by
      gcongr
    linarith
  · simp only [Y]
    rw [le_div_iff₀ (by positivity)]
    have h1 := real_le_toNat ((D.M2 : ℤ) ^ 2 - D.sumSq - 3 * D.M * D.maxDeg ^ 4 - 4 * D.M * D.maxDeg ^ 3 -
      24 * ((i - 1 : ℕ) : ℤ) * D.maxDeg * D.M2)
    unfold bloD
    refine le_trans ?_ h1
    push_cast
    have hi1 : ((i - 1 : ℕ) : ℝ) ≤ D.capJ := by
      have : i - 1 ≤ D.capJ := by omega
      exact_mod_cast this
    rw [sub_mul, div_mul_cancel₀ _ (by positivity)]
    have : 24 * ((i - 1 : ℕ) : ℝ) * D.maxDeg * D.M2 ≤ 24 * D.capJ * D.maxDeg * D.M2 := by gcongr
    linarith

/-- **FB′'s per-l-step acceptance**: `ρ_L(ℓ, j) ≥ 1 − ℓ_L` for `1 ≤ ℓ ≤ L`, `j ≤ J`. -/
theorem rhoL_ge (hM : 1 ≤ D.M) (hM2 : 0 < D.M2) {l j : ℕ} (hl : 1 ≤ l) (hlL : l ≤ D.capL) (hjJ : j ≤ D.capJ) :
    1 - (((3 * D.maxDeg ^ 2 + 8 * D.maxDeg + 4 * D.capL + 8 * D.capJ : ℕ) : ℝ) / D.M +
      ((D.capL : ℝ) * D.maxDeg ^ 2 * D.M + 4 * D.capJ * D.M + 8 * D.capJ * D.maxDeg * D.M +
        6 * D.maxDeg * D.M2 + 2 * D.capL * D.M2 + 4 * D.capJ * D.M2 + 2 * D.maxDeg ^ 2 * D.M2) /
        ((D.M2 : ℝ) * D.M)) ≤ D.rhoL l j := by
  have hMr : (1 : ℝ) ≤ D.M := by exact_mod_cast hM
  have hM2r : (0 : ℝ) < D.M2 := by exact_mod_cast hM2
  have hlr : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hM0 : (0 : ℝ) < D.M := by linarith
  have hF : (0 : ℝ) < ((2 * l * D.M ^ 2 : ℕ) : ℝ) := by push_cast; positivity
  set X := (D.fminL l j : ℝ) / ((2 * l * D.M ^ 2 : ℕ) : ℝ)
  set Y := (D.bloL (l - 1) j : ℝ) / ((D.M2 : ℝ) * D.M)
  have hρ : D.rhoL l j = X * Y := by
    unfold rhoL; simp only [X, Y]; push_cast; field_simp
  rw [hρ]
  have hlL' : (l : ℝ) ≤ D.capL := by exact_mod_cast hlL
  have hjJ' : (j : ℝ) ≤ D.capJ := by exact_mod_cast hjJ
  refine mul_ge_one_sub ?_ ?_ (by positivity) (by positivity) (by positivity) (by positivity)
  · simp only [X]
    rw [le_div_iff₀ hF]
    have h1 := real_le_natSub (2 * l * D.M ^ 2) (2 * l * D.M * (3 * D.maxDeg ^ 2 + 8 * D.maxDeg + 4 * l + 8 * j))
    unfold fminL
    refine le_trans ?_ h1
    push_cast
    rw [sub_mul, div_mul_eq_mul_div]
    rw [show ((3 * (D.maxDeg : ℝ) ^ 2 + 8 * D.maxDeg + 4 * D.capL + 8 * D.capJ) * (2 * l * D.M ^ 2)) / D.M =
      2 * l * D.M * (3 * (D.maxDeg : ℝ) ^ 2 + 8 * D.maxDeg + 4 * D.capL + 8 * D.capJ) by field_simp]
    have : 2 * (l : ℝ) * D.M * (3 * (D.maxDeg : ℝ) ^ 2 + 8 * D.maxDeg + 4 * l + 8 * j) ≤
        2 * l * D.M * (3 * (D.maxDeg : ℝ) ^ 2 + 8 * D.maxDeg + 4 * D.capL + 8 * D.capJ) := by gcongr
    linarith
  · simp only [Y]
    rw [le_div_iff₀ (by positivity)]
    have h1 := real_le_toNat (((D.M2 : ℤ) - ((l - 1 : ℕ) : ℤ) * D.maxDeg ^ 2) * D.M - 4 * j * D.M -
      8 * j * D.maxDeg * D.M - 6 * D.maxDeg * D.M2 - 2 * ((l - 1 : ℕ) : ℤ) * D.M2 - 4 * j * D.M2 -
      2 * D.maxDeg ^ 2 * D.M2)
    unfold bloL
    refine le_trans ?_ h1
    push_cast
    have hl1 : ((l - 1 : ℕ) : ℝ) ≤ D.capL := by
      have : l - 1 ≤ D.capL := by omega
      exact_mod_cast this
    rw [sub_mul, div_mul_cancel₀ _ (by positivity)]
    have e1 : ((l - 1 : ℕ) : ℝ) * D.maxDeg ^ 2 * D.M ≤ D.capL * D.maxDeg ^ 2 * D.M := by gcongr
    have e2 : 2 * ((l - 1 : ℕ) : ℝ) * D.M2 ≤ 2 * D.capL * D.M2 := by gcongr
    have e3 : 4 * (j : ℝ) * D.M ≤ 4 * D.capJ * D.M := by gcongr
    have e4 : 8 * (j : ℝ) * D.maxDeg * D.M ≤ 8 * D.capJ * D.maxDeg * D.M := by gcongr
    have e5 : 4 * (j : ℝ) * D.M2 ≤ 4 * D.capJ * D.M2 := by gcongr
    nlinarith

/-- `Π (1 − ℓ) ≥ e^{−2ℓk}` for `0 ≤ ℓ ≤ 1/2`. -/
theorem prod_ge_exp {k : ℕ} {f : ℕ → ℝ} {ℓ : ℝ} (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ 1 / 2) (hf : ∀ i < k, 1 - ℓ ≤ f i) :
    Real.exp (-(2 * ℓ * k)) ≤ ∏ i ∈ Finset.range k, f i := by
  have he : Real.exp (-(2 * ℓ * k)) = ∏ _i ∈ Finset.range k, Real.exp (-(2 * ℓ)) := by
    rw [Finset.prod_const, Finset.card_range, ← Real.exp_natCast_mul]
    congr 1; ring
  rw [he]
  exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i hi =>
    (exp_neg_two_mul_le_one_sub h0 h1).trans (hf i (Finset.mem_range.1 hi))

theorem pairings_pos (hgr : D.graphs.Nonempty) : 0 < D.pairings.card := by
  classical
  have h := card_fbStratum_zero (D := D)
  have hpos : 0 < (D.fbStratum 0).card := by
    rw [h]; exact Nat.mul_pos (Finset.card_pos.2 hgr) (Finset.prod_pos fun j _ => Nat.factorial_pos _)
  exact lt_of_lt_of_le hpos (Finset.card_le_card fun π hπ => (mem_fbStratum.1 hπ).1)

/-- **FB's success probability**, before the numerics. -/
theorem fb_succ_struct (hgr : D.graphs.Nonempty) (hM : 100 ≤ D.M) (hM2 : 0 < D.M2)
    (hδ : 6 * (2 * D.maxDeg * (2 * (2 / (D.M : ℝ)) ^ 1) +
      ((2 * (3 * D.maxDeg ^ 2 * (D.M * D.maxDeg ^ 2)) : ℕ) : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 3)) ≤ 1 / 20)
    (hℓ : ((16 * D.maxDeg ^ 2 + 8 * D.capJ : ℕ) : ℝ) / D.M + ((D.sumSq : ℝ) + 3 * D.M * D.maxDeg ^ 4 +
      4 * D.M * D.maxDeg ^ 3 + 24 * D.capJ * D.maxDeg * D.M2) / (D.M2 : ℝ) ^ 2 ≤ 1 / 2) :
    7 / 10 * Real.exp (-(2 * ((D.M2 : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 1) +
      (((D.M * D.maxDeg ^ 2) ^ 2 : ℕ) : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 3)))) *
      Real.exp (-(2 * (((16 * D.maxDeg ^ 2 + 8 * D.capJ : ℕ) : ℝ) / D.M + ((D.sumSq : ℝ) + 3 * D.M * D.maxDeg ^ 4 +
      4 * D.M * D.maxDeg ^ 3 + 24 * D.capJ * D.maxDeg * D.M2) / (D.M2 : ℝ) ^ 2) * D.capJ)) ≤
      (D.cFB : ℝ) * D.graphs.card := by
  have hN := pairings_pos hgr
  have hinit := fb_init_ge hM hN hδ
  have hsucc := fb_success_ge (D := D)
  have hℓ0 : 0 ≤ ((16 * D.maxDeg ^ 2 + 8 * D.capJ : ℕ) : ℝ) / D.M + ((D.sumSq : ℝ) + 3 * D.M * D.maxDeg ^ 4 +
      4 * D.M * D.maxDeg ^ 3 + 24 * D.capJ * D.maxDeg * D.M2) / (D.M2 : ℝ) ^ 2 := by positivity
  have hprod := prod_ge_exp (k := D.capJ) (f := fun i => D.rhoD (i + 1)) hℓ0 hℓ fun i hi =>
    rhoD_ge (by omega) hM2 (by omega) (by omega)
  rw [fb_success_eq]
  refine le_trans ?_ hsucc
  exact mul_le_mul hinit hprod (Real.exp_pos _).le (by positivity)

/-- **FB′'s success probability**, before the numerics. -/
theorem fbp_succ_struct (hgr : D.graphs.Nonempty) (hM : 100 ≤ D.M) (hM2 : 0 < D.M2)
    (hδ : 6 * (4 * D.maxDeg ^ 3 * (2 * (2 / (D.M : ℝ)) ^ 2) +
      ((2 * (3 * D.maxDeg ^ 2 * (D.M * D.maxDeg ^ 2)) : ℕ) : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 3)) ≤ 1 / 20)
    (hℓD : ((16 * D.maxDeg ^ 2 + 8 * D.capJ : ℕ) : ℝ) / D.M + ((D.sumSq : ℝ) + 3 * D.M * D.maxDeg ^ 4 +
      4 * D.M * D.maxDeg ^ 3 + 24 * D.capJ * D.maxDeg * D.M2) / (D.M2 : ℝ) ^ 2 ≤ 1 / 2)
    (hℓL : ((3 * D.maxDeg ^ 2 + 8 * D.maxDeg + 4 * D.capL + 8 * D.capJ : ℕ) : ℝ) / D.M +
      ((D.capL : ℝ) * D.maxDeg ^ 2 * D.M + 4 * D.capJ * D.M + 8 * D.capJ * D.maxDeg * D.M +
        6 * D.maxDeg * D.M2 + 2 * D.capL * D.M2 + 4 * D.capJ * D.M2 + 2 * D.maxDeg ^ 2 * D.M2) /
        ((D.M2 : ℝ) * D.M) ≤ 1 / 2) :
    2 / 5 * Real.exp (-(2 * (((D.M * D.maxDeg ^ 3 : ℕ) : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 2) +
      (((D.M * D.maxDeg ^ 2) ^ 2 : ℕ) : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 3)))) *
      Real.exp (-(2 * (((3 * D.maxDeg ^ 2 + 8 * D.maxDeg + 4 * D.capL + 8 * D.capJ : ℕ) : ℝ) / D.M +
      ((D.capL : ℝ) * D.maxDeg ^ 2 * D.M + 4 * D.capJ * D.M + 8 * D.capJ * D.maxDeg * D.M +
        6 * D.maxDeg * D.M2 + 2 * D.capL * D.M2 + 4 * D.capJ * D.M2 + 2 * D.maxDeg ^ 2 * D.M2) /
        ((D.M2 : ℝ) * D.M)) * D.capL)) *
      Real.exp (-(2 * (((16 * D.maxDeg ^ 2 + 8 * D.capJ : ℕ) : ℝ) / D.M + ((D.sumSq : ℝ) + 3 * D.M * D.maxDeg ^ 4 +
      4 * D.M * D.maxDeg ^ 3 + 24 * D.capJ * D.maxDeg * D.M2) / (D.M2 : ℝ) ^ 2) * D.capJ)) ≤
      (D.cFBp : ℝ) * D.graphs.card := by
  have hN := pairings_pos hgr
  have hinit := fbp_init_ge hM hN hδ
  set ℓL := ((3 * D.maxDeg ^ 2 + 8 * D.maxDeg + 4 * D.capL + 8 * D.capJ : ℕ) : ℝ) / D.M +
      ((D.capL : ℝ) * D.maxDeg ^ 2 * D.M + 4 * D.capJ * D.M + 8 * D.capJ * D.maxDeg * D.M +
        6 * D.maxDeg * D.M2 + 2 * D.capL * D.M2 + 4 * D.capJ * D.M2 + 2 * D.maxDeg ^ 2 * D.M2) /
        ((D.M2 : ℝ) * D.M) with hℓLdef
  have hℓL0 : 0 ≤ ℓL := by rw [hℓLdef]; positivity
  have hr0 : (0 : ℝ) ≤ 1 - ℓL := by linarith
  have hsucc := fbp_success_ge (D := D) (1 - ℓL) hr0 fun i j hi hiL hj => rhoL_ge (by omega) hM2 hi hiL hj
  have hℓ0 : 0 ≤ ((16 * D.maxDeg ^ 2 + 8 * D.capJ : ℕ) : ℝ) / D.M + ((D.sumSq : ℝ) + 3 * D.M * D.maxDeg ^ 4 +
      4 * D.M * D.maxDeg ^ 3 + 24 * D.capJ * D.maxDeg * D.M2) / (D.M2 : ℝ) ^ 2 := by positivity
  have hprod := prod_ge_exp (k := D.capJ) (f := fun i => D.rhoD (i + 1)) hℓ0 hℓD fun i hi =>
    rhoD_ge (by omega) hM2 (by omega) (by omega)
  have hpowL : Real.exp (-(2 * ℓL * D.capL)) ≤ (1 - ℓL) ^ D.capL := by
    have := prod_ge_exp (k := D.capL) (f := fun _ => 1 - ℓL) hℓL0 hℓL fun _ _ => le_rfl
    rwa [Finset.prod_const, Finset.card_range] at this
  rw [fbp_success_eq]
  refine le_trans ?_ hsucc
  have e : -(2 * ℓL * D.capL) = -(2 * ℓL * (D.capL : ℝ)) := rfl
  calc 2 / 5 * Real.exp (-(2 * (((D.M * D.maxDeg ^ 3 : ℕ) : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 2) +
        (((D.M * D.maxDeg ^ 2) ^ 2 : ℕ) : ℝ) * (2 * (2 / (D.M : ℝ)) ^ 3)))) * Real.exp (-(2 * ℓL * D.capL)) *
        Real.exp (-(2 * (((16 * D.maxDeg ^ 2 + 8 * D.capJ : ℕ) : ℝ) / D.M + ((D.sumSq : ℝ) + 3 * D.M * D.maxDeg ^ 4 +
        4 * D.M * D.maxDeg ^ 3 + 24 * D.capJ * D.maxDeg * D.M2) / (D.M2 : ℝ) ^ 2) * D.capJ))
      ≤ (∑ j ∈ Finset.range (D.capJ + 1), ∑ l ∈ Finset.range (D.capL + 1),
          ((D.fbpStratum l j).card : ℝ) / D.pairings.card) * (1 - ℓL) ^ D.capL *
          ∏ i ∈ Finset.range D.capJ, D.rhoD (i + 1) := by
        gcongr
    _ ≤ _ := le_rfl

/-! ### Facts about degree sequences for the numerics -/

theorem M_eq_sum : D.M = ∑ j ∈ D.R, D.y j := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := D.owner) (s := (Finset.univ : Finset (Fin D.M)))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  have e : ∀ u : Fin n, ((Finset.univ : Finset (Fin D.M)).filter fun p => D.owner p = u).card =
      if u ∈ D.R then D.y u else 0 := fun u => by
    rw [← D.card_pointsAt u]
    congr 1
  simp_rw [e]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem y_le_maxDeg {j : Fin n} (hj : j ∈ D.R) : D.y j ≤ D.maxDeg := Finset.le_sup hj

theorem M2_le : D.M2 ≤ D.maxDeg * D.M := by
  rw [M_eq_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => by
    have := y_le_maxDeg (D := D) hj
    calc D.y j * (D.y j - 1) ≤ D.y j * D.y j := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ D.maxDeg * D.y j := Nat.mul_le_mul_right _ this

theorem sumSq_le : D.sumSq ≤ D.maxDeg ^ 2 * D.M2 := by
  unfold sumSq M2
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => by
    have := y_le_maxDeg (D := D) hj
    have h1 : D.y j * (D.y j - 1) ≤ D.maxDeg ^ 2 := by
      calc D.y j * (D.y j - 1) ≤ D.y j * D.y j := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ ≤ D.maxDeg * D.maxDeg := Nat.mul_le_mul this this
        _ = D.maxDeg ^ 2 := by ring
    rw [sq]
    exact Nat.mul_le_mul_right _ h1

/-- `λ = ⌊log₂ m⌋ + 3`. -/
def lam (D : DegSeq n) : ℕ := Nat.log 2 D.R.card + 3

theorem capJ_le (hM : 1 ≤ D.M) : (D.capJ : ℝ) ≤ (D.maxDeg : ℝ) ^ 2 + D.lam := by
  have hMr : (0 : ℝ) < D.M := by exact_mod_cast hM
  have hq : ((D.M2 ^ 2 + D.M ^ 2 - 1) / D.M ^ 2 : ℕ) ≤ D.maxDeg ^ 2 + 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
    have h1 := M2_le (D := D)
    have h2 : D.M2 ^ 2 ≤ D.maxDeg ^ 2 * D.M ^ 2 := by rw [← mul_pow]; exact Nat.pow_le_pow_left h1 2
    have h3 : 1 ≤ D.M ^ 2 := Nat.one_le_pow _ _ hM
    have : D.M ^ 2 * (D.maxDeg ^ 2 + 1) = D.maxDeg ^ 2 * D.M ^ 2 + D.M ^ 2 := by ring
    omega
  unfold capJ logm lam
  have : (D.M2 ^ 2 + D.M ^ 2 - 1) / D.M ^ 2 + (Nat.log 2 D.R.card + 1) ≤ D.maxDeg ^ 2 + (Nat.log 2 D.R.card + 3) := by
    omega
  exact_mod_cast this

theorem capL_le (hM : 3 ≤ D.M) : (D.capL : ℝ) ≤ 3 * D.maxDeg + D.lam := by
  have hq : (2 * D.M2 + D.M - 2) / (D.M - 1) ≤ 3 * D.maxDeg + 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have h1 := M2_le (D := D)
    have : (D.M - 1) * (3 * D.maxDeg + 1) = 3 * D.maxDeg * (D.M - 1) + (D.M - 1) := by ring
    have h2 : 2 * (D.maxDeg * D.M) ≤ 3 * D.maxDeg * (D.M - 1) := by
      have : 2 * D.M ≤ 3 * (D.M - 1) := by omega
      calc 2 * (D.maxDeg * D.M) = D.maxDeg * (2 * D.M) := by ring
        _ ≤ D.maxDeg * (3 * (D.M - 1)) := Nat.mul_le_mul_left _ this
        _ = 3 * D.maxDeg * (D.M - 1) := by ring
    omega
  unfold capL logm lam
  have : (2 * D.M2 + D.M - 2) / (D.M - 1) + (Nat.log 2 D.R.card + 1) ≤ 3 * D.maxDeg + (Nat.log 2 D.R.card + 3) := by
    omega
  exact_mod_cast this

theorem pow_four_le_two_pow : ∀ k, 22 ≤ k → (k + 3) ^ 4 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h : (k + 1 + 3) ^ 4 ≤ 2 * (k + 3) ^ 4 := by
      have : 25 ≤ k + 3 := by omega
      nlinarith [sq_nonneg ((k + 3) ^ 2 : ℕ), this]
    rw [pow_succ 2 k]
    omega

/-- **`λ⁴ ≤ m`** once `m ≥ 2²²`. -/
theorem lam_pow_four_le (hm : 2 ^ 22 ≤ D.R.card) : (D.lam : ℝ) ^ 4 ≤ D.R.card := by
  have hk : 22 ≤ Nat.log 2 D.R.card := Nat.le_log_of_pow_le (by norm_num) hm
  have h1 := pow_four_le_two_pow _ hk
  have h2 := Nat.pow_log_le_self 2 (show D.R.card ≠ 0 by omega)
  have : D.lam ^ 4 ≤ D.R.card := by unfold lam; omega
  exact_mod_cast this

/-- **Lemma FB-SUCC′ (a)** (milestone M3). For fixed `K₁ ≥ 1`, `0 < κ ≤ 1` and `C_D`, there are `C_FB` and `m₀` such
that, for a graphical degree sequence on `m ≥ m₀` vertices with average degree `D̄ ≥ 1`, `Δ ≤ K₁D̄`, `M₂ ≥ κMD̄` and `D̄ ≤ C_D √m`, FB succeeds with
probability at least `e^{−C_FB D̄}`. -/
theorem fb_succ (K₁ κ C_D : ℝ) (hK : 1 ≤ K₁) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hC : 0 < C_D) :
    ∃ C_FB : ℝ, ∃ m₀ : ℕ, ∀ (n : ℕ) (D : DegSeq n), D.graphs.Nonempty → m₀ ≤ D.R.card → 1 ≤ D.avgDeg → (D.maxDeg : ℝ) ≤ K₁ * D.avgDeg →
      κ * D.M * D.avgDeg ≤ D.M2 → D.avgDeg ^ 2 ≤ C_D ^ 2 * D.R.card →
        Real.exp (-(C_FB * D.avgDeg)) ≤ D.cFB * D.graphs.card := by
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = K₁ ^ 4 / κ ^ 2 := ⟨_, rfl⟩
  have hB : B * κ ^ 2 = K₁ ^ 4 := by rw [hBdef]; field_simp
  obtain ⟨hB0, -, -, -, hK24, -, -, hB1⟩ := SuccNum.B_facts hK hκ0 hκ1 hB
  have hKB : K₁ ^ 2 ≤ B := by
    have := (SuccNum.B_facts hK hκ0 hκ1 hB).2.1
    have := (SuccNum.B_facts hK hκ0 hκ1 hB).2.2.1
    linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 20 * (48 * K₁ + 576 * K₁ ^ 4 * C_D ^ 2) + 40000 * B ^ 2 * (C_D ^ 2 + 1) :=
    ⟨_, rfl⟩
  refine ⟨1 + 2 * (4 * K₁ + 16 * K₁ ^ 4 * C_D ^ 2) + 2 * (100 * B ^ 2 * (C_D ^ 2 + 1)), ⌈r⌉₊ + 2 ^ 22, ?_⟩
  intro n D hgr hm hx hΔ hκ hxC
  -- the real parameters
  have hmr : r + 2 ^ 22 ≤ (D.R.card : ℝ) := by
    have h1 := Nat.le_ceil r
    have h2 : ((⌈r⌉₊ + 2 ^ 22 : ℕ) : ℝ) ≤ D.R.card := by exact_mod_cast hm
    push_cast at h2
    linarith
  have hmnat : 2 ^ 22 ≤ D.R.card := by omega
  have hmpos : (0 : ℝ) < D.R.card := by positivity
  have hm1 : 20 * (48 * K₁ + 576 * K₁ ^ 4 * C_D ^ 2) ≤ (D.R.card : ℝ) := by
    have : 0 ≤ 40000 * B ^ 2 * (C_D ^ 2 + 1) := by positivity
    linarith
  have hm2 : 40000 * B ^ 2 * (C_D ^ 2 + 1) ≤ (D.R.card : ℝ) := by
    have : 0 ≤ 20 * (48 * K₁ + 576 * K₁ ^ 4 * C_D ^ 2) := by
      have : 0 ≤ K₁ ^ 4 * C_D ^ 2 := by positivity
      linarith
    linarith
  have hMeq : (D.M : ℝ) = D.avgDeg * D.R.card := by
    unfold avgDeg; rw [div_mul_cancel₀ _ hmpos.ne']
  have hMr : (100 : ℝ) ≤ D.M := by
    rw [hMeq]
    have : (D.R.card : ℝ) ≤ D.avgDeg * D.R.card := le_mul_of_one_le_left hmpos.le hx
    have : (100 : ℝ) ≤ D.R.card := by
      have : ((2 ^ 22 : ℕ) : ℝ) ≤ D.R.card := by exact_mod_cast hmnat
      push_cast at this
      linarith
    linarith
  have hM100 : 100 ≤ D.M := by exact_mod_cast hMr
  have hM2pos : 0 < D.M2 := by
    have : (0 : ℝ) < κ * D.M * D.avgDeg := by
      have : (0 : ℝ) < D.M := by linarith
      have : 0 < D.avgDeg := by linarith
      positivity
    exact_mod_cast this.trans_le hκ
  have hM2le : (D.M2 : ℝ) ≤ D.maxDeg * D.M := by exact_mod_cast M2_le (D := D)
  have hS : (D.sumSq : ℝ) ≤ (D.maxDeg : ℝ) ^ 2 * D.M2 := by exact_mod_cast sumSq_le (D := D)
  have hJ := capJ_le (D := D) (by omega)
  have hlam := lam_pow_four_le hmnat
  have hlam1 : (1 : ℝ) ≤ D.lam := by unfold lam; norm_cast; omega
  have hΔ0 : (0 : ℝ) ≤ D.maxDeg := Nat.cast_nonneg _
  have hℓ := SuccNum.ellD_le hK hκ0 hκ1 hB hmpos hx hMeq hΔ0 hΔ hκ hS hJ (by linarith)
  have hJB : (D.capJ : ℝ) ≤ B * D.avgDeg ^ 2 + D.lam := by
    have : (D.maxDeg : ℝ) ^ 2 ≤ K₁ ^ 2 * D.avgDeg ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hΔ0 hΔ 2
    have : K₁ ^ 2 * D.avgDeg ^ 2 ≤ B * D.avgDeg ^ 2 := mul_le_mul_of_nonneg_right hKB (sq_nonneg _)
    linarith
  have hδ := SuccNum.fb_delta hmpos hx hMeq hΔ0 hΔ hxC hm1
  have hhalf := hℓ.trans (SuccNum.fb_ell_half hB1 hmpos hlam1 hlam hxC hm2)
  have hW := SuccNum.fb_W hmpos hx hMeq hΔ0 hΔ hM2le hxC
  have hℓJ := SuccNum.fb_ellJ hB1 hmpos hx (Nat.cast_nonneg _) hJB hlam1 hlam hxC hℓ
  refine le_trans ?_ (fb_succ_struct hgr hM100 hM2pos (by push_cast; exact hδ) (by push_cast; exact hhalf))
  have e1 : Real.exp (-D.avgDeg) ≤ 7 / 10 := by
    have h1 : Real.exp (-D.avgDeg) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h2 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
    have h3 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-1)).le
    linarith
  have hsplit : Real.exp (-((1 + 2 * (4 * K₁ + 16 * K₁ ^ 4 * C_D ^ 2) + 2 * (100 * B ^ 2 * (C_D ^ 2 + 1))) *
      D.avgDeg)) = Real.exp (-D.avgDeg) * Real.exp (-(2 * ((4 * K₁ + 16 * K₁ ^ 4 * C_D ^ 2) * D.avgDeg))) *
      Real.exp (-(2 * (100 * B ^ 2 * (C_D ^ 2 + 1) * D.avgDeg))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hsplit]
  gcongr ?_ * Real.exp ?_ * Real.exp ?_
  · push_cast; linarith
  · push_cast; linarith

/-- **Lemma FB-SUCC′ (b)** (milestone M3). For fixed `K₁ ≥ 1` and `0 < κ ≤ 1` there are `η > 0` and `m₀` such that,
for a graphical degree sequence on `m ≥ m₀` vertices with `D̄ ≥ 1`, `Δ ≤ K₁D̄`, `M₂ ≥ κMD̄` and `D̄³ ≤ η m`, FB′ succeeds with probability at least
`1/3`. -/
theorem fbp_succ (K₁ κ : ℝ) (hK : 1 ≤ K₁) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, ∀ (n : ℕ) (D : DegSeq n), D.graphs.Nonempty → m₀ ≤ D.R.card → 1 ≤ D.avgDeg → (D.maxDeg : ℝ) ≤ K₁ * D.avgDeg →
      κ * D.M * D.avgDeg ≤ D.M2 → D.avgDeg ^ 3 ≤ η * D.R.card →
        (1 : ℝ) / 3 ≤ D.cFBp * D.graphs.card := by
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = K₁ ^ 4 / κ ^ 2 := ⟨_, rfl⟩
  have hB : B * κ ^ 2 = K₁ ^ 4 := by rw [hBdef]; field_simp
  obtain ⟨hB0, hK4B, hBκ, hK21, hK24, hK34, hK14, hB1⟩ := SuccNum.B_facts hK hκ0 hκ1 hB
  have hKB : K₁ ^ 4 ≤ B := hK4B.trans hBκ
  have hcpos : 0 < 540000 * B ^ 2 := by positivity
  refine ⟨1 / (540000 * B ^ 2), by positivity, ⌈(540000 * B ^ 2) ^ 4⌉₊ + 2 ^ 22, ?_⟩
  intro n D hgr hm hx hΔ hκ hx3
  -- the real parameters
  have hmr : (540000 * B ^ 2) ^ 4 + 2 ^ 22 ≤ (D.R.card : ℝ) := by
    have h1 := Nat.le_ceil ((540000 * B ^ 2) ^ 4)
    have h2 : ((⌈(540000 * B ^ 2) ^ 4⌉₊ + 2 ^ 22 : ℕ) : ℝ) ≤ D.R.card := by exact_mod_cast hm
    push_cast at h2
    linarith
  have hmnat : 2 ^ 22 ≤ D.R.card := by omega
  have hmpos : (0 : ℝ) < D.R.card := by positivity
  have hm4 : (540000 * B ^ 2) ^ 4 ≤ (D.R.card : ℝ) := by
    have : (0 : ℝ) ≤ 2 ^ 22 := by positivity
    linarith
  have hm100 : (100 : ℝ) ≤ D.R.card := by
    have : ((2 ^ 22 : ℕ) : ℝ) ≤ D.R.card := by exact_mod_cast hmnat
    push_cast at this
    linarith
  have hMeq : (D.M : ℝ) = D.avgDeg * D.R.card := by
    unfold avgDeg; rw [div_mul_cancel₀ _ hmpos.ne']
  have hMr : (100 : ℝ) ≤ D.M := by
    rw [hMeq]
    have : (D.R.card : ℝ) ≤ D.avgDeg * D.R.card := le_mul_of_one_le_left hmpos.le hx
    linarith
  have hM100 : 100 ≤ D.M := by exact_mod_cast hMr
  have hM2pos : 0 < D.M2 := by
    have : (0 : ℝ) < κ * D.M * D.avgDeg := by
      have : (0 : ℝ) < D.M := by linarith
      have : 0 < D.avgDeg := by linarith
      positivity
    exact_mod_cast this.trans_le hκ
  have hS : (D.sumSq : ℝ) ≤ (D.maxDeg : ℝ) ^ 2 * D.M2 := by exact_mod_cast sumSq_le (D := D)
  have hJ := capJ_le (D := D) (by omega)
  have hL := capL_le (D := D) (by omega)
  have hlam := lam_pow_four_le hmnat
  have hlam1 : (1 : ℝ) ≤ D.lam := by unfold lam; norm_cast; omega
  have hΔ0 : (0 : ℝ) ≤ D.maxDeg := Nat.cast_nonneg _
  have hx0 : 0 ≤ D.avgDeg := by linarith
  have hx3' : 540000 * B ^ 2 * D.avgDeg ^ 3 ≤ (D.R.card : ℝ) := by
    calc 540000 * B ^ 2 * D.avgDeg ^ 3 ≤ 540000 * B ^ 2 * (1 / (540000 * B ^ 2) * (D.R.card : ℝ)) := by gcongr
      _ = (D.R.card : ℝ) := by field_simp
  have hQ := SuccNum.fbp_small hB1 hx (by linarith) hlam hx3' hm4
  -- the bounds on `ℓ_D`, `ℓ_L`, `W′`, `δ′`
  have hΔ3 : (D.maxDeg : ℝ) ^ 3 ≤ B * D.avgDeg ^ 3 := by
    calc (D.maxDeg : ℝ) ^ 3 ≤ (K₁ * D.avgDeg) ^ 3 := pow_le_pow_left₀ hΔ0 hΔ 3
      _ = K₁ ^ 3 * D.avgDeg ^ 3 := by ring
      _ ≤ B * D.avgDeg ^ 3 := by gcongr; linarith
  have hΔ4 : (D.maxDeg : ℝ) ^ 4 ≤ B * D.avgDeg ^ 4 := by
    calc (D.maxDeg : ℝ) ^ 4 ≤ (K₁ * D.avgDeg) ^ 4 := pow_le_pow_left₀ hΔ0 hΔ 4
      _ = K₁ ^ 4 * D.avgDeg ^ 4 := by ring
      _ ≤ B * D.avgDeg ^ 4 := by gcongr
  have hℓD := SuccNum.ellD_le hK hκ0 hκ1 hB hmpos hx hMeq hΔ0 hΔ hκ hS hJ (by linarith)
  have hℓL := SuccNum.ellL_le hK hκ0 hκ1 hB hmpos hx hMeq hΔ0 hΔ hκ hJ (Nat.cast_nonneg _) hL (by linarith)
  have hW := SuccNum.fbp_W hΔ3 hΔ4 hmpos hx hMeq
  have hδ := SuccNum.fbp_delta hB1 hΔ3 hΔ4 (by linarith) hx hMeq
  have hJB : (D.capJ : ℝ) ≤ B * D.avgDeg ^ 2 + D.lam := by
    have : (D.maxDeg : ℝ) ^ 2 ≤ K₁ ^ 2 * D.avgDeg ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hΔ0 hΔ 2
    have : K₁ ^ 2 * D.avgDeg ^ 2 ≤ B * D.avgDeg ^ 2 := by gcongr; linarith
    linarith
  have hLB : (D.capL : ℝ) ≤ 3 * B * D.avgDeg + D.lam := by
    have : K₁ * D.avgDeg ≤ B * D.avgDeg := by gcongr; linarith
    linarith
  obtain ⟨h1, h2, h3, h4⟩ := SuccNum.fbp_final hB1 hmpos hx (by linarith) (Nat.cast_nonneg _) hJB
    (Nat.cast_nonneg _) hLB hℓD hℓL hW hδ hQ
  refine le_trans ?_ (fbp_succ_struct hgr hM100 hM2pos (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith))
  apply SuccNum.one_third_le
  push_cast
  linarith

end DegSeq

end RegularSampling
