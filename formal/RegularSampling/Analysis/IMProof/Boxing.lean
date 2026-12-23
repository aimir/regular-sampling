/-
  [IM] Theorem `boxingOK` (§4 and Appendix B): `∫_{[−π,π]^m} F_β = (2 + O(m^{−p})) J₀`, `J₀ = ∫_{𝓑₀} F_β`.
  Split the box by the number `c(θ)` of coordinates with `|θ_j| < π/2`:
  `N₀ = {2c > m}` (near `0`), `N_π = {2c < m}` (near `π·1`), `N_tie = {2c = m}`.
  * `integral_Npi`: `∫_{N_π} F = ∫_{N₀} F`, since `F(θ + π·1) = F(θ)` (`Σ y_j` is even) and `F` is `2π`-periodic;
  * `tie_small`: `∫_{N_tie} |F| = O(m^{−p}) |J₀|`, because `N_tie ⊆ 𝓑′ ∪ 𝓑″` ([IM] Lemmas `firstcut`, `secondcut`);
  * `near0_proof` (`Near0.lean`): `∫_{N₀} F = J₀ + O(m^{−p}) |J₀|` (the tiling argument: [IM] Theorem `MishaMagic` of
    Appendix B applied to `φ ↦ F*(Tφ)`, with Corollary `Ibound` (§4.3) for the tiles and Lemma `goodplaces` for the
    rest).
  Note: [IM]'s correspondence table pairs `MishaMagic`'s `M` with `2πT`; since `B = T⁻¹[−π, π]^n`, the lattice basis
  is the columns of `2πT⁻¹`. Both satisfy (M_property), so nothing changes.
-/
import RegularSampling.Analysis.IMProof.Near0
import RegularSampling.Analysis.IMProof.Cuts

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MeasureTheory

variable {m : ℕ}

/-! ### The `π·1` symmetry -/

/-- `x ↦ x + π` on `(−π, 0]`, `x ↦ x − π` on `(0, π]`: the shift by `π` modulo `2π`. -/
noncomputable def gpi (x : ℝ) : ℝ := if x ≤ 0 then x + Real.pi else x - Real.pi

theorem measurable_gpi : Measurable gpi :=
  Measurable.ite measurableSet_Iic (measurable_id.add_const _) (measurable_id.sub_const _)

theorem map_shift_restrict (c a b : ℝ) :
    (volume.restrict (Set.Ioc a b)).map (fun x : ℝ => x + c) = volume.restrict (Set.Ioc (a + c) (b + c)) := by
  have h := Measure.restrict_map (μ := (volume : Measure ℝ)) (measurable_add_const c)
    (measurableSet_Ioc (a := a + c) (b := b + c))
  rw [(measurePreserving_add_right volume c).map_eq, Set.preimage_add_const_Ioc] at h
  simp only [add_sub_cancel_right] at h
  exact h.symm

/-- `gpi` preserves Lebesgue measure on `[−π, π]`. -/
theorem map_gpi : (volume.restrict (Set.Icc (-Real.pi) Real.pi)).map gpi =
    volume.restrict (Set.Icc (-Real.pi) Real.pi) := by
  have hπ := Real.pi_pos
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hsplit : volume.restrict (Set.Ioc (-Real.pi) Real.pi) =
      volume.restrict (Set.Ioc (-Real.pi) 0) + volume.restrict (Set.Ioc 0 Real.pi) := by
    rw [← Measure.restrict_union (Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1]) measurableSet_Ioc,
      Set.Ioc_union_Ioc_eq_Ioc (by linarith) hπ.le]
  have h1 : (volume.restrict (Set.Ioc (-Real.pi) 0)).map gpi = volume.restrict (Set.Ioc 0 Real.pi) := by
    rw [Measure.map_congr (g := fun x => x + Real.pi)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by simp [gpi, hx.2]), map_shift_restrict]
    congr 1; ring_nf
  have h2 : (volume.restrict (Set.Ioc 0 Real.pi)).map gpi = volume.restrict (Set.Ioc (-Real.pi) 0) := by
    rw [Measure.map_congr (g := fun x => x + -Real.pi)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by
        simp [gpi, not_le.mpr hx.1, sub_eq_add_neg]), map_shift_restrict]
    congr 1; ring_nf
  rw [hsplit, Measure.map_add _ _ measurable_gpi, h1, h2, add_comm]

/-- `G(θ)_j = gpi(θ_j)`, i.e. `θ + π·1` reduced into `(−π, π]^m`. -/
noncomputable def Gpi (θ : Fin m → ℝ) : Fin m → ℝ := fun j => gpi (θ j)

theorem measurable_Gpi : Measurable (Gpi : (Fin m → ℝ) → Fin m → ℝ) :=
  measurable_pi_iff.mpr fun j => measurable_gpi.comp (measurable_pi_apply j)

theorem map_Gpi : (volume.restrict (FourierAux.box : Set (Fin m → ℝ))).map Gpi = volume.restrict FourierAux.box := by
  have hbox : volume.restrict (FourierAux.box : Set (Fin m → ℝ)) =
      Measure.pi fun _ => volume.restrict (Set.Icc (-Real.pi) Real.pi) := by
    rw [volume_pi]; exact Measure.restrict_pi_pi _ _
  rw [hbox]
  unfold Gpi
  rw [Measure.pi_map_pi (fun _ => measurable_gpi.aemeasurable)]
  simp only [map_gpi]

theorem integral_box_comp_Gpi (f : (Fin m → ℝ) → ℂ) (hf : AEStronglyMeasurable f (volume.restrict FourierAux.box)) :
    ∫ θ in FourierAux.box, f (Gpi θ) = ∫ θ in FourierAux.box, f θ := by
  rw [← integral_map measurable_Gpi.aemeasurable (by rw [map_Gpi]; exact hf), map_Gpi]

theorem Fbeta_add_pi (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (θ : Fin m → ℝ) (hy : Even (∑ j, y j)) :
    FourierAux.Fbeta G y β (θ + fun _ : Fin m => Real.pi) = FourierAux.Fbeta G y β θ := by
  obtain ⟨k, hk⟩ := hy
  have h1 : ∀ q : Fin m × Fin m, Complex.exp (Complex.I * ((((θ + fun _ : Fin m => Real.pi) q.1 : ℝ) : ℂ) +
      (((θ + fun _ : Fin m => Real.pi) q.2 : ℝ) : ℂ))) = Complex.exp (Complex.I * ((θ q.1 : ℂ) + θ q.2)) := by
    intro q
    have : Complex.I * ((((θ + fun _ : Fin m => Real.pi) q.1 : ℝ) : ℂ) + (((θ + fun _ : Fin m => Real.pi) q.2 : ℝ) : ℂ)) =
        Complex.I * ((θ q.1 : ℂ) + θ q.2) + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [Pi.add_apply]; push_cast; ring
    rw [this, Complex.exp_periodic.int_mul _ _]
  have h2 : Complex.exp (-(Complex.I * ∑ j, (y j : ℂ) * (((θ + fun _ : Fin m => Real.pi) j : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * ∑ j, (y j : ℂ) * θ j)) := by
    have hs : (∑ j, (y j : ℂ)) = 2 * (k : ℂ) := by
      rw [← Nat.cast_sum, hk]; push_cast; ring
    have : -(Complex.I * ∑ j, (y j : ℂ) * (((θ + fun _ : Fin m => Real.pi) j : ℝ) : ℂ)) =
        -(Complex.I * ∑ j, (y j : ℂ) * θ j) + ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [Pi.add_apply]; push_cast
      have e : ∑ j, (y j : ℂ) * ((θ j : ℂ) + (Real.pi : ℂ)) = ∑ j, (y j : ℂ) * θ j + (∑ j, (y j : ℂ)) * Real.pi := by
        rw [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
      rw [e, hs]; ring
    rw [this, Complex.exp_periodic.int_mul _ _]
  simp only [FourierAux.Fbeta, h1, h2]

theorem Gpi_eq (θ : Fin m → ℝ) :
    Gpi θ = (θ + fun _ : Fin m => Real.pi) + fun j => (((if θ j ≤ 0 then 0 else -1 : ℤ)) : ℝ) * (2 * Real.pi) := by
  funext j
  simp only [Gpi, gpi, Pi.add_apply]
  split_ifs <;> push_cast <;> ring

theorem Fstar_Gpi (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (θ : Fin m → ℝ) (hy : Even (∑ j, y j)) :
    Fstar G y β (Gpi θ) = if m < 2 * (univ.filter fun j => Real.cos (θ j) < 0).card then
      FourierAux.Fbeta G y β θ else 0 := by
  rw [Gpi_eq, Fstar_add_two_pi]
  unfold Fstar
  simp only [Pi.add_apply, Real.cos_add_pi, neg_pos, Fbeta_add_pi G y β θ hy]

theorem cnt_cos_neg {θ : Fin m → ℝ} (hθ : θ ∈ FourierAux.box) (hZ : ∀ j, |θ j| ≠ Real.pi / 2) :
    (univ.filter fun j => Real.cos (θ j) < 0).card = m - cnt0 θ := by
  have hiff : ∀ j, Real.cos (θ j) < 0 ↔ ¬ |θ j| < Real.pi / 2 := fun j => by
    have hj : |θ j| ≤ Real.pi := abs_le.mpr ⟨(hθ j (Set.mem_univ _)).1, (hθ j (Set.mem_univ _)).2⟩
    constructor
    · intro h h'
      have := (cos_pos_iff_abs hj).mpr h'
      linarith
    · intro h
      have h2 : Real.pi / 2 < |θ j| := lt_of_le_of_ne (not_lt.mp h) (Ne.symm (hZ j))
      rw [← Real.cos_abs]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt h2 (by linarith [Real.pi_pos])
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun j => |θ j| < Real.pi / 2)
  rw [card_univ, Fintype.card_fin] at hc
  rw [filter_congr fun j _ => hiff j]
  unfold cnt0
  omega

theorem null_halfpi : volume {θ : Fin m → ℝ | ∃ j, |θ j| = Real.pi / 2} = 0 := by
  have hsub : {θ : Fin m → ℝ | ∃ j, |θ j| = Real.pi / 2} ⊆
      ⋃ j, ({θ | θ j = Real.pi / 2} ∪ {θ | θ j = -(Real.pi / 2)}) := by
    rintro θ ⟨j, hj⟩
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨j, (abs_eq (by positivity)).mp hj⟩
  refine measure_mono_null hsub (measure_iUnion_null fun j => measure_union_null ?_ ?_)
  · rw [volume_pi]; exact Measure.pi_hyperplane _ j _
  · rw [volume_pi]; exact Measure.pi_hyperplane _ j _

/-! ### Leaves -/

/-- **The `π·1` symmetry** (exact): `θ ↦ θ + π·1`, wrapped back into `[−π, π]^m` coordinatewise, preserves Lebesgue
measure, sends `N_π` onto `N₀` up to a null set (`|θ_j| ↦ π − |θ_j|`), and fixes `F_β` because `Σ_j y_j` is even and
`F_β` is `2π`-periodic in each coordinate. -/
theorem integral_Npi (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (hy : Even (∑ j, y j)) :
    ∫ t in Npi m, FourierAux.Fbeta G y β t = ∫ t in N0 m, FourierAux.Fbeta G y β t := by
  have hS : MeasurableSet {θ : Fin m → ℝ | 2 * cnt0 θ < m} :=
    measurable_cnt0 (MeasurableSet.of_discrete (s := {k : ℕ | 2 * k < m}))
  have h1 : ∫ t in Npi m, FourierAux.Fbeta G y β t =
      ∫ θ in FourierAux.box, {θ : Fin m → ℝ | 2 * cnt0 θ < m}.indicator (FourierAux.Fbeta G y β) θ := by
    rw [setIntegral_indicator hS]; rfl
  have hae : ∀ᵐ θ ∂(volume : Measure (Fin m → ℝ)), θ ∈ FourierAux.box →
      {θ : Fin m → ℝ | 2 * cnt0 θ < m}.indicator (FourierAux.Fbeta G y β) θ = Fstar G y β (Gpi θ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp null_halfpi] with θ hZ hθ
    have hZ' : ∀ j, |θ j| ≠ Real.pi / 2 := fun j h => hZ ⟨j, h⟩
    rw [Fstar_Gpi G y β θ hy, cnt_cos_neg hθ hZ', Set.indicator_apply]
    have hle : cnt0 θ ≤ m := (card_le_univ _).trans (by simp)
    simp only [Set.mem_ofPred_eq]
    by_cases h : 2 * cnt0 θ < m
    · simp [h, show m < 2 * (m - cnt0 θ) by omega]
    · simp [h, show ¬ m < 2 * (m - cnt0 θ) by omega]
  rw [h1, setIntegral_congr_ae measurableSet_box hae,
    integral_box_comp_Gpi _ (measurable_Fstar G y β).aestronglyMeasurable, integral_box_Fstar]

section Leaves

variable (p : ℕ) (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C)
include hσ0 hσ1 hB hC

/-- **[IM] Lemma `firstcut`** (for every constant `η > 0`; [IM] has `e^{−Ω(m^{1+ε})}`). -/
theorem firstcut (η : ℝ) (hη : 0 < η) : BoxEv p a b σ B C fun {m} G y β T ε e =>
    ∫ t in Bcut1 m (η * rho G y ε) ε, ‖FourierAux.Fbeta G y β t‖ ≤ e * ‖J0 G y β T (rho G y ε)‖ := by
  intro K
  obtain ⟨ε₁, hε₁, hJ0⟩ := J0_lower a b σ B C hσ0 hσ1 hB hC K
  refine ⟨min ε₁ 1, by positivity, fun ε hε hεle => ?_⟩
  obtain ⟨m₁, K₁, hJ⟩ := hJ0 ε hε (hεle.trans (min_le_left _ _))
  have hε1 : ε ≤ 1 := hεle.trans (min_le_right _ _)
  obtain ⟨m₂, hwb⟩ := Qw_weight_bounds a b σ B C hσ0 hB hC
  set e6 := Real.exp (6 * C) with he6
  have he6p : 0 < e6 := Real.exp_pos _
  have he6m : Real.exp (-(6 * C)) = e6⁻¹ := by rw [he6, Real.exp_neg]
  set cη := η ^ 2 * e6⁻¹ / (8 * Real.pi ^ 2) with hcηdef
  have hcη : 0 < cη := by positivity
  have hlog2π : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  set D := Real.log (2 * Real.pi) + |K₁| + |Real.log (2 * e6)| + 1 + p with hD
  have hD0 : 0 < D := by
    have : 0 ≤ |K₁| + |Real.log (2 * e6)| + (p : ℝ) := by positivity
    linarith
  obtain ⟨m₃, hm₃⟩ := eventually_le_rpow (a := ε / 2) (by positivity) (2 * D / ε / cη)
  obtain ⟨m₄, hm₄⟩ := eventually_le_rpow (a := 1 - ε / 2) (by linarith) 16
  refine ⟨max (max m₁ m₂) (max (max m₃ m₄) 3), 1, fun m hm G y β hcore T hT => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
  have hΛ := bigLambda_pos_of_core hcore hB hmpos
  have hΛ1 : bigLambda G y ≤ 1 := by
    have h1 := bigLambda_le_density G y hcore.le_host
    have h2 := density_nonneg G y
    linarith [h1.2]
  set Λ := bigLambda G y with hΛdef
  set ρ := rho G y ε with hρdef
  have hρ0 : 0 ≤ ρ := (rho_pos_of_core hcore hB hmpos ε).le
  have hρsq : ρ ^ 2 = Λ⁻¹ * (m : ℝ) ^ (-1 + 2 * ε) := rho_sq hΛ hmpos ε
  have h16 := hm₄ m (by omega)
  -- the pointwise bound on `𝓑′`
  have hpt : ∀ θ ∈ Bcut1 m (η * ρ) ε, ‖FourierAux.Fbeta G y β θ‖ ≤ Real.exp (-(cη * (m : ℝ) ^ (1 + ε))) :=
    fun θ hθ => by
      have hθc : (m : ℝ) ^ (1 - ε / 2) < 2 * cntMid (η * ρ) θ := hθ.2
      obtain ⟨U, hUc, hU⟩ := exists_pairs_mid θ (mul_nonneg hη.le hρ0)
      have hF := norm_Fbeta_le_of_pairs G hcore.host y β θ U (wlo := e6⁻¹ * Λ) (by positivity)
        (fun j k => by rw [← he6m]; exact (hwb m (by omega) G y β hcore j k).1) (by positivity) hU
      refine hF.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
      have hUbig : (m : ℝ) ^ (1 - ε / 2) / 4 ≤ U.card := by
        have : (cntMid (η * ρ) θ : ℝ) ≤ 2 * U.card := by exact_mod_cast hUc
        linarith
      have hU4 : (4 : ℝ) ≤ U.card := by linarith
      have hquad : (U.card : ℝ) ^ 2 / 4 ≤ ((U.card : ℝ) ^ 2 - U.card) / 2 - 2 := by nlinarith
      have hUsq : (m : ℝ) ^ (2 - ε) / 64 ≤ (U.card : ℝ) ^ 2 / 4 := by
        have h1 : ((m : ℝ) ^ (1 - ε / 2) / 4) ^ 2 ≤ (U.card : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hUbig 2
        have h2 : ((m : ℝ) ^ (1 - ε / 2)) ^ 2 = (m : ℝ) ^ (2 - ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hmr.le]; norm_num; ring_nf
        rw [div_pow, h2] at h1
        linarith
      have hcoef : 2 / Real.pi ^ 2 * (e6⁻¹ * Λ) * (2 * (η * ρ)) ^ 2 =
          8 / Real.pi ^ 2 * e6⁻¹ * η ^ 2 * (m : ℝ) ^ (-1 + 2 * ε) := by
        rw [mul_pow, mul_pow, hρsq]; field_simp; ring
      have hpow : (m : ℝ) ^ (-1 + 2 * ε) * (m : ℝ) ^ (2 - ε) = (m : ℝ) ^ (1 + ε) := by
        rw [← Real.rpow_add hmr]; ring_nf
      have hc0 : 0 ≤ 8 / Real.pi ^ 2 * e6⁻¹ * η ^ 2 * (m : ℝ) ^ (-1 + 2 * ε) := by positivity
      rw [hcoef]
      calc cη * (m : ℝ) ^ (1 + ε) = 8 / Real.pi ^ 2 * e6⁻¹ * η ^ 2 * (m : ℝ) ^ (-1 + 2 * ε) *
            ((m : ℝ) ^ (2 - ε) / 64) := by
            rw [← hpow, hcηdef]; field_simp; ring
        _ ≤ 8 / Real.pi ^ 2 * e6⁻¹ * η ^ 2 * (m : ℝ) ^ (-1 + 2 * ε) * ((U.card : ℝ) ^ 2 / 4) :=
            mul_le_mul_of_nonneg_left hUsq hc0
        _ ≤ 8 / Real.pi ^ 2 * e6⁻¹ * η ^ 2 * (m : ℝ) ^ (-1 + 2 * ε) * (((U.card : ℝ) ^ 2 - U.card) / 2 - 2) :=
            mul_le_mul_of_nonneg_left hquad hc0
  have hI := setIntegral_norm_Fbeta_le G y β (S := Bcut1 m (η * ρ) ε) Set.inter_subset_left hpt
  have hJm := hJ m (by omega) G y β hcore T hT
  have hRle : 2 * e6 * Λ * m ≤ 2 * e6 * m := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ1 (by positivity : (0 : ℝ) ≤ 2 * e6)) hmr.le
    linarith
  refine cut_compare (p := p) hm1 hI (R := 2 * e6 * Λ * m) (by positivity) (C₆ := 2 * e6) (by positivity)
    hRle hJm ?_
  -- the exponent count
  have hL1 : 1 ≤ Real.log m := by
    rw [Real.le_log_iff_exp_le hmr]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hm3
  set L := Real.log m with hL
  have hlogC : Real.log (2 * e6 * m / (2 * Real.pi)) ≤ |Real.log (2 * e6)| + L := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hmr.ne']
    linarith [le_abs_self (Real.log (2 * e6))]
  have hstep : (m : ℝ) * Real.log (2 * Real.pi) + m / 2 * Real.log (2 * e6 * m / (2 * Real.pi)) + K₁ * m +
      p * L ≤ D * (m * L) := by
    have hmL : (m : ℝ) ≤ m * L := by nlinarith
    have hLmL : L ≤ m * L := by nlinarith
    have h1 : (m : ℝ) / 2 * Real.log (2 * e6 * m / (2 * Real.pi)) ≤ |Real.log (2 * e6)| * (m * L) + m * L := by
      have := mul_le_mul_of_nonneg_left hlogC (by positivity : (0 : ℝ) ≤ m / 2)
      have h2 : (m : ℝ) / 2 * (|Real.log (2 * e6)| + L) ≤ |Real.log (2 * e6)| * (m * L) + m * L := by
        have := abs_nonneg (Real.log (2 * e6))
        nlinarith
      linarith
    have h3 : K₁ * m ≤ |K₁| * (m * L) := by
      have := mul_le_mul (le_abs_self K₁) hmL hmr.le (abs_nonneg K₁)
      linarith
    have h4 : (p : ℝ) * L ≤ p * (m * L) := mul_le_mul_of_nonneg_left hLmL (Nat.cast_nonneg p)
    have h5 : (m : ℝ) * Real.log (2 * Real.pi) ≤ Real.log (2 * Real.pi) * (m * L) := by
      have := mul_le_mul_of_nonneg_left hmL hlog2π.le
      linarith
    rw [hD]; nlinarith
  refine hstep.trans ?_
  have hlogle : L ≤ (m : ℝ) ^ (ε / 2) / (ε / 2) := log_le_rpow m (by positivity)
  have h3 := hm₃ m (by omega)
  have hpe : (m : ℝ) * (m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (ε / 2) = (m : ℝ) ^ (1 + ε) := by
    rw [mul_assoc, ← Real.rpow_add hmr, ← Real.rpow_one_add' hmr.le (by positivity)]; ring_nf
  have hmε : 0 < (m : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hmr _
  calc D * (m * L) ≤ D * (m * ((m : ℝ) ^ (ε / 2) / (ε / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogle hmr.le) hD0.le
    _ = (2 * D / ε) * ((m : ℝ) * (m : ℝ) ^ (ε / 2)) := by field_simp
    _ ≤ (cη * (m : ℝ) ^ (ε / 2)) * ((m : ℝ) * (m : ℝ) ^ (ε / 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ hcη] at h3; linarith
    _ = cη * (m : ℝ) ^ (1 + ε) := by rw [← hpe]; ring

set_option maxHeartbeats 1000000 in
/-- **[IM] Lemma `secondcut`** (for every constant `η > 0`; [IM] has `e^{−Ω(m log² m)}`). -/
theorem secondcut (η : ℝ) (hη : 0 < η) : BoxEv p a b σ B C fun {m} G y β T ε e =>
    ∫ t in Bcut2 m (η * rho G y ε) ε (bigLambda G y), ‖FourierAux.Fbeta G y β t‖ ≤
      e * ‖J0 G y β T (rho G y ε)‖ := by
  intro K
  obtain ⟨ε₁, hε₁, hJ0⟩ := J0_lower a b σ B C hσ0 hσ1 hB hC K
  obtain ⟨ε₂, hε₂, hρev⟩ := rho_eventually_le (a := a) (b := b) (C := C) hσ0 hB (Real.pi / (4 * η)) (by positivity)
  refine ⟨min (min ε₁ ε₂) 1, by positivity, fun ε hε hεle => ?_⟩
  obtain ⟨m₁, K₁, hJ⟩ := hJ0 ε hε (hεle.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨m₅, hρm⟩ := hρev ε hε (hεle.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨m₂, hwb⟩ := Qw_weight_bounds a b σ B C hσ0 hB hC
  set e6 := Real.exp (6 * C) with he6
  have he6p : 0 < e6 := Real.exp_pos _
  have he6m : Real.exp (-(6 * C)) = e6⁻¹ := by rw [he6, Real.exp_neg]
  have hlog2π : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  set D := Real.log (2 * Real.pi) + |K₁| + |Real.log (2 * e6)| + 1 + p with hD
  have hD0 : 0 < D := by
    have : 0 ≤ |K₁| + |Real.log (2 * e6)| + (p : ℝ) := by positivity
    linarith
  obtain ⟨m₄, hm₄⟩ := eventually_rpow_le (a := -(ε / 2)) (by linarith) (c := 2 / 3) (by norm_num)
  refine ⟨max (max (max m₁ m₂) (max m₄ m₅)) (max ⌈Real.exp (7 * D * e6)⌉₊ 42), 1,
    fun m hm G y β hcore T hT => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hm42 : (42 : ℝ) ≤ m := by exact_mod_cast (by omega : 42 ≤ m)
  have hΛ := bigLambda_pos_of_core hcore hB hmpos
  have hΛ1 : bigLambda G y ≤ 1 := by
    have h1 := bigLambda_le_density G y hcore.le_host
    have h2 := density_nonneg G y
    linarith [h1.2]
  set Λ := bigLambda G y with hΛdef
  set ρ := rho G y ε with hρdef
  have hρ := hρm m (by omega) G y β hcore
  have ht0 : 0 ≤ η * ρ := mul_nonneg hη.le hρ.1.le
  have htπ : η * ρ ≤ Real.pi / 4 := by
    have := mul_le_mul_of_nonneg_left hρ.2 hη.le
    rw [show η * (Real.pi / (4 * η)) = Real.pi / 4 by field_simp] at this
    exact this
  set L := Real.log m with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hmr]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 42)).trans hm42
  have hmid : (m : ℝ) ^ (1 - ε / 2) ≤ 2 * m / 3 := by
    have h := hm₄ m (by omega)
    have e : (m : ℝ) ^ (1 - ε / 2) = m * (m : ℝ) ^ (-(ε / 2)) := by
      rw [show (1 : ℝ) - ε / 2 = 1 + -(ε / 2) by ring, Real.rpow_add hmr, Real.rpow_one]
    rw [e]; nlinarith
  set X := e6⁻¹ * (m * L ^ 2) / 7 with hX
  -- the pointwise bound on `𝓑″`
  have hpt : ∀ θ ∈ Bcut2 m (η * ρ) ε Λ, ‖FourierAux.Fbeta G y β θ‖ ≤ Real.exp (-X) := fun θ hθ => by
    obtain ⟨hbox, hc1, hc2, hc3⟩ := hθ
    set t := η * ρ with htdef
    set U₁ := univ.filter fun j => |θ j| ≤ t with hU₁
    set U₂ := univ.filter fun j => Real.pi - t ≤ |θ j| with hU₂
    have hθπ : ∀ j, |θ j| ≤ Real.pi := fun j => abs_le.mpr (Set.mem_univ_pi.mp hbox j)
    have hdisj : Disjoint U₁ U₂ := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      rw [hU₁, mem_filter] at h1; rw [hU₂, mem_filter] at h2
      linarith [h1.2, h2.2, Real.pi_pos]
    have hsep : ∀ j ∈ U₁, ∀ k ∈ U₂, ∃ z : ℤ, |θ j + θ k - 2 * Real.pi * z| ≤ Real.pi ∧
        Real.pi / 2 ≤ |θ j + θ k - 2 * Real.pi * z| := fun j hj k hk => by
      rw [hU₁, mem_filter] at hj; rw [hU₂, mem_filter] at hk
      have hj' := abs_le.mp hj.2
      have hkπ := abs_le.mp (hθπ k)
      rcases le_or_gt 0 (θ k) with hk0 | hk0
      · rw [abs_of_nonneg hk0] at hk
        by_cases hx : θ j + θ k ≤ Real.pi
        · refine ⟨0, ?_, ?_⟩ <;> simp only [Int.cast_zero, mul_zero, sub_zero] <;>
            rw [abs_of_nonneg (by linarith)] <;> linarith
        · refine ⟨1, ?_, ?_⟩ <;> simp only [Int.cast_one, mul_one] <;>
            rw [abs_of_nonpos (by linarith)] <;> linarith
      · rw [abs_of_neg hk0] at hk
        by_cases hx : -Real.pi ≤ θ j + θ k
        · refine ⟨0, ?_, ?_⟩ <;> simp only [Int.cast_zero, mul_zero, sub_zero] <;>
            rw [abs_of_nonpos (by linarith)] <;> linarith
        · refine ⟨-1, ?_, ?_⟩ <;> simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, sub_neg_eq_add] <;>
            rw [abs_of_nonneg (by linarith)] <;> linarith
    have hF := norm_Fbeta_le_of_cross G hcore.host y β θ U₁ U₂ hdisj (wlo := e6⁻¹ * Λ) (by positivity)
      (fun j k => by rw [← he6m]; exact (hwb m (by omega) G y β hcore j k).1) (by positivity) hsep
    refine hF.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    -- sizes
    have hcover : (m : ℝ) ≤ U₁.card + U₂.card + cntMid t θ := by
      have hsub : (univ : Finset (Fin m)) ⊆ U₁ ∪ U₂ ∪ univ.filter (fun j => t ≤ |θ j| ∧ |θ j| ≤ Real.pi - t) := by
        intro j _
        simp only [hU₁, hU₂, mem_union, mem_filter, mem_univ, true_and]
        by_cases h1 : |θ j| ≤ t
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : Real.pi - t ≤ |θ j|
          · exact Or.inl (Or.inr h2)
          · exact Or.inr ⟨by linarith, by linarith⟩
      have h1 := card_le_card hsub
      have h2 := card_union_le (U₁ ∪ U₂) (univ.filter (fun j => t ≤ |θ j| ∧ |θ j| ≤ Real.pi - t))
      have h3 := card_union_le U₁ U₂
      rw [card_univ, Fintype.card_fin] at h1
      have hcm : cntMid t θ = (univ.filter (fun j => t ≤ |θ j| ∧ |θ j| ≤ Real.pi - t)).card := rfl
      have h : m ≤ U₁.card + U₂.card + cntMid t θ := by omega
      have : (m : ℝ) ≤ ((U₁.card + U₂.card + cntMid t θ : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this; exact this
    have hmid' : (cntMid t θ : ℝ) ≤ m / 3 := by linarith
    have hsum : 2 * (m : ℝ) / 3 ≤ U₁.card + U₂.card := by linarith
    have hprod : (m : ℝ) / 3 * (Λ⁻¹ * L ^ 2) ≤ U₁.card * U₂.card := by
      rcases le_or_gt ((m : ℝ) / 3) U₁.card with h1 | h1
      · exact mul_le_mul h1 hc3 (by positivity) (Nat.cast_nonneg _)
      · have h2 : (m : ℝ) / 3 ≤ U₂.card := by linarith
        calc (m : ℝ) / 3 * (Λ⁻¹ * L ^ 2) ≤ U₂.card * U₁.card := mul_le_mul h2 hc2 (by positivity) (Nat.cast_nonneg _)
          _ = U₁.card * U₂.card := mul_comm _ _
    have hcoef : 2 / Real.pi ^ 2 * (e6⁻¹ * Λ) * (Real.pi / 2) ^ 2 = e6⁻¹ * Λ / 2 := by field_simp
    rw [hcoef, hX]
    have hk : e6⁻¹ * Λ / 2 * ((m : ℝ) / 3 * (Λ⁻¹ * L ^ 2)) = e6⁻¹ * (m * L ^ 2) / 6 := by field_simp; ring
    have h42 : (42 : ℝ) ≤ m * L ^ 2 := by nlinarith
    have hΛe : e6⁻¹ * Λ ≤ e6⁻¹ := by have := inv_pos.mpr he6p; nlinarith
    calc e6⁻¹ * (m * L ^ 2) / 7 ≤ e6⁻¹ * (m * L ^ 2) / 6 - e6⁻¹ := by
          have := inv_pos.mpr he6p; nlinarith
      _ ≤ e6⁻¹ * Λ / 2 * ((m : ℝ) / 3 * (Λ⁻¹ * L ^ 2)) - e6⁻¹ * Λ := by rw [hk]; linarith
      _ = e6⁻¹ * Λ / 2 * ((m : ℝ) / 3 * (Λ⁻¹ * L ^ 2) - 2) := by ring
      _ ≤ e6⁻¹ * Λ / 2 * ((U₁.card : ℝ) * U₂.card - 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hI := setIntegral_norm_Fbeta_le G y β (S := Bcut2 m (η * ρ) ε Λ) Set.inter_subset_left hpt
  have hJm := hJ m (by omega) G y β hcore T hT
  have hRle : 2 * e6 * Λ * m ≤ 2 * e6 * m := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ1 (by positivity : (0 : ℝ) ≤ 2 * e6)) hmr.le
    linarith
  refine cut_compare (p := p) hm1 hI (R := 2 * e6 * Λ * m) (by positivity) (C₆ := 2 * e6) (by positivity)
    hRle hJm ?_
  have hlogC : Real.log (2 * e6 * m / (2 * Real.pi)) ≤ |Real.log (2 * e6)| + L := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hmr.ne']
    linarith [le_abs_self (Real.log (2 * e6))]
  have hstep : (m : ℝ) * Real.log (2 * Real.pi) + m / 2 * Real.log (2 * e6 * m / (2 * Real.pi)) + K₁ * m +
      p * L ≤ D * (m * L) := by
    have hmL : (m : ℝ) ≤ m * L := by nlinarith
    have hLmL : L ≤ m * L := by nlinarith
    have h1 : (m : ℝ) / 2 * Real.log (2 * e6 * m / (2 * Real.pi)) ≤ |Real.log (2 * e6)| * (m * L) + m * L := by
      have := mul_le_mul_of_nonneg_left hlogC (by positivity : (0 : ℝ) ≤ m / 2)
      have h2 : (m : ℝ) / 2 * (|Real.log (2 * e6)| + L) ≤ |Real.log (2 * e6)| * (m * L) + m * L := by
        have := abs_nonneg (Real.log (2 * e6))
        nlinarith
      linarith
    have h3 : K₁ * m ≤ |K₁| * (m * L) := by
      have := mul_le_mul (le_abs_self K₁) hmL hmr.le (abs_nonneg K₁)
      linarith
    have h4 : (p : ℝ) * L ≤ p * (m * L) := mul_le_mul_of_nonneg_left hLmL (Nat.cast_nonneg p)
    have h5 : (m : ℝ) * Real.log (2 * Real.pi) ≤ Real.log (2 * Real.pi) * (m * L) := by
      have := mul_le_mul_of_nonneg_left hmL hlog2π.le
      linarith
    rw [hD]; nlinarith
  refine hstep.trans ?_
  have hLbig : 7 * D * e6 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hmr]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp (7 * D * e6)⌉₊ ≤ m))
  rw [hX]
  have hmL0 : 0 ≤ (m : ℝ) * L := by positivity
  have : D * (m * L) * (7 * e6) ≤ (m * L ^ 2) := by
    calc D * (m * L) * (7 * e6) = (7 * D * e6) * (m * L) := by ring
      _ ≤ L * (m * L) := mul_le_mul_of_nonneg_right hLbig hmL0
      _ = m * L ^ 2 := by ring
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 7)]
  calc D * (m * L) * 7 = D * (m * L) * (7 * e6) * e6⁻¹ := by field_simp
    _ ≤ (m * L ^ 2) * e6⁻¹ := mul_le_mul_of_nonneg_right this (inv_pos.mpr he6p).le
    _ = e6⁻¹ * (m * L ^ 2) := mul_comm _ _

set_option linter.unusedSectionVars false in
/-- The arithmetic for `N_tie ⊆ 𝓑′(1) ∪ 𝓑″(1)`: `ρ ≤ π/2` and `Λ^{−1} log² m ≤ m/2 − ½ m^{1−ε/2}` for large `m`
(from `Λ ≥ B m^{σ−1}`, once `ε < σ/2`). -/
theorem tie_arith : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ)
    (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      rho G y ε ≤ Real.pi / 2 ∧ (bigLambda G y)⁻¹ * Real.log m ^ 2 ≤ (m : ℝ) / 2 - (m : ℝ) ^ (1 - ε / 2) / 2 := by
  obtain ⟨ε₁, hε₁, hrs⟩ := rho_small a b σ B C hσ0 hσ1 hB hC (Real.pi / 2) (by positivity)
  refine ⟨min ε₁ σ, lt_min hε₁ hσ0, fun ε hε hεle => ?_⟩
  obtain ⟨m₁, hm₁⟩ := hrs ε hε (hεle.trans (min_le_left _ _))
  have hεσ : ε ≤ σ := hεle.trans (min_le_right _ _)
  set c₀ := 16 / (B * σ ^ 2) with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  obtain ⟨m₂, hm₂⟩ := exists_rpow_ge (half_pos hε) (2 * c₀ + 1)
  refine ⟨max (max m₁ m₂) 1, fun m hm G y β hcore => ⟨(hm₁ m (by omega) G y β hcore).2, ?_⟩⟩
  have hmpos : 0 < m := by omega
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
  have hmr : (0 : ℝ) < m := by linarith
  have hΛ := bigLambda_pos_of_core hcore hB hmpos
  have hΛinv : (bigLambda G y)⁻¹ ≤ (m : ℝ) ^ (1 - σ) / B := by
    rw [inv_le_comm₀ hΛ (by positivity), inv_div, div_eq_mul_inv, ← Real.rpow_neg hmr.le, neg_sub]
    exact hcore.lam
  have hlog0 : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hlog2 : Real.log m ^ 2 ≤ 16 / σ ^ 2 * (m : ℝ) ^ (σ / 2) := by
    have h := pow_le_pow_left₀ hlog0 (log_le_rpow m (by positivity : 0 < σ / 4)) 2
    have hsq : ((m : ℝ) ^ (σ / 4)) ^ 2 = (m : ℝ) ^ (σ / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hmr.le]; congr 1; push_cast; ring
    calc Real.log m ^ 2 ≤ ((m : ℝ) ^ (σ / 4) / (σ / 4)) ^ 2 := h
      _ = 16 / σ ^ 2 * (m : ℝ) ^ (σ / 2) := by rw [div_pow, hsq]; field_simp; ring
  have hmain : (bigLambda G y)⁻¹ * Real.log m ^ 2 ≤ c₀ * (m : ℝ) ^ (1 - σ / 2) := by
    calc (bigLambda G y)⁻¹ * Real.log m ^ 2 ≤ (m : ℝ) ^ (1 - σ) / B * (16 / σ ^ 2 * (m : ℝ) ^ (σ / 2)) :=
          mul_le_mul hΛinv hlog2 (sq_nonneg _) (by positivity)
      _ = c₀ * ((m : ℝ) ^ (1 - σ) * (m : ℝ) ^ (σ / 2)) := by rw [hc₀]; field_simp
      _ = c₀ * (m : ℝ) ^ (1 - σ / 2) := by rw [← Real.rpow_add hmr]; congr 2; ring
  have hmono : c₀ * (m : ℝ) ^ (1 - σ / 2) ≤ c₀ * (m : ℝ) ^ (1 - ε / 2) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)) hc₀pos.le
  have hX : 0 ≤ (m : ℝ) ^ (1 - ε / 2) := by positivity
  have hsplit : (m : ℝ) ^ (1 - ε / 2) * (m : ℝ) ^ (ε / 2) = m := by rw [← Real.rpow_add hmr]; norm_num
  have hbig : 2 * (c₀ * (m : ℝ) ^ (1 - ε / 2)) + (m : ℝ) ^ (1 - ε / 2) ≤ m := by
    calc 2 * (c₀ * (m : ℝ) ^ (1 - ε / 2)) + (m : ℝ) ^ (1 - ε / 2) = (m : ℝ) ^ (1 - ε / 2) * (2 * c₀ + 1) := by
          ring
      _ ≤ (m : ℝ) ^ (1 - ε / 2) * (m : ℝ) ^ (ε / 2) := mul_le_mul_of_nonneg_left (hm₂ m (by omega)) hX
      _ = m := hsplit
  linarith

end Leaves

/-! ### The split of the box -/

theorem box_eq_union : (FourierAux.box : Set (Fin m → ℝ)) = N0 m ∪ (Npi m ∪ Ntie m) := by
  ext θ
  simp only [N0, Npi, Ntie, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    rcases lt_trichotomy m (2 * cnt0 θ) with h' | h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr (Or.inr ⟨h, h'.symm⟩)
    · exact Or.inr (Or.inl ⟨h, h'⟩)
  · rintro (h | h | h) <;> exact h.1

/-- `∫_{[−π,π]^m} F = ∫_{N₀} F + ∫_{N_π} F + ∫_{N_tie} F`. -/
theorem integral_box_split (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) :
    ∫ t in FourierAux.box, FourierAux.Fbeta G y β t = (∫ t in N0 m, FourierAux.Fbeta G y β t) +
      ((∫ t in Npi m, FourierAux.Fbeta G y β t) + ∫ t in Ntie m, FourierAux.Fbeta G y β t) := by
  have hI := integrableOn_Fbeta G y β
  have hsub0 : N0 m ⊆ FourierAux.box := Set.inter_subset_left
  have hsubpi : Npi m ⊆ FourierAux.box := Set.inter_subset_left
  have hsubtie : Ntie m ⊆ FourierAux.box := Set.inter_subset_left
  rw [box_eq_union]
  have hd1 : Disjoint (N0 m) (Npi m ∪ Ntie m) := by
    rw [Set.disjoint_left]
    rintro θ ⟨_, h0⟩ (⟨_, h1⟩ | ⟨_, h1⟩) <;> simp only [Set.mem_ofPred_eq] at h0 h1 <;> omega
  have hd2 : Disjoint (Npi m) (Ntie m) := by
    rw [Set.disjoint_left]
    rintro θ ⟨_, h0⟩ ⟨_, h1⟩
    simp only [Set.mem_ofPred_eq] at h0 h1
    omega
  rw [setIntegral_union hd1 (measurableSet_Npi.union measurableSet_Ntie) (hI.mono_set hsub0)
      ((hI.mono_set hsubpi).union (hI.mono_set hsubtie)),
    setIntegral_union hd2 measurableSet_Ntie (hI.mono_set hsubpi) (hI.mono_set hsubtie)]

/-! ### The tie set -/

/-- **Counting**: if `t ≤ π/2` and `Λ^{−1} log² m ≤ m/2 − ½ m^{1−ε/2}`, a point of `N_tie` outside `𝓑′` lies in `𝓑″`:
of the `m/2` coordinates with `|θ_j| < π/2` all but `cntMid` have `|θ_j| ≤ t`, and of the `m/2` others all but
`cntMid` have `|θ_j| ≥ π − t`. -/
theorem tie_sub {t ε Λ : ℝ} (ht : t ≤ Real.pi / 2)
    (hL : Λ⁻¹ * Real.log m ^ 2 ≤ (m : ℝ) / 2 - (m : ℝ) ^ (1 - ε / 2) / 2) {θ : Fin m → ℝ} (hθ : θ ∈ Ntie m)
    (h1 : θ ∉ Bcut1 m t ε) : θ ∈ Bcut2 m t ε Λ := by
  have ht' : t ≤ Real.pi / 2 := ht
  obtain ⟨hbox, htie⟩ := hθ
  simp only [Set.mem_ofPred_eq] at htie
  have hmid : 2 * (cntMid t θ : ℝ) ≤ (m : ℝ) ^ (1 - ε / 2) := by
    by_contra h
    exact h1 ⟨hbox, lt_of_not_ge h⟩
  have hpi := Real.pi_pos
  have hc0 : (2 * cnt0 θ : ℝ) = m := by exact_mod_cast htie
  -- the coordinates near `0`
  have hA : cnt0 θ ≤ (univ.filter fun j => |θ j| ≤ t).card + cntMid t θ := by
    unfold cnt0 cntMid
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro j hj
    simp only [mem_filter, mem_univ, true_and, mem_union] at hj ⊢
    by_cases h : |θ j| ≤ t
    · exact Or.inl h
    · exact Or.inr ⟨(lt_of_not_ge h).le, by linarith [ht']⟩
  -- the coordinates near `±π`
  have hP : m - cnt0 θ ≤ (univ.filter fun j => Real.pi - t ≤ |θ j|).card + cntMid t θ := by
    have hc : (univ.filter fun j => ¬ |θ j| < Real.pi / 2).card = m - cnt0 θ := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun j => |θ j| < Real.pi / 2)
      rw [card_univ, Fintype.card_fin] at this
      unfold cnt0
      omega
    rw [← hc]
    unfold cntMid
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro j hj
    simp only [mem_filter, mem_univ, true_and, mem_union] at hj ⊢
    by_cases h : Real.pi - t ≤ |θ j|
    · exact Or.inl h
    · exact Or.inr ⟨by linarith [ht'], (lt_of_not_ge h).le⟩
  have hle : cnt0 θ ≤ m := by omega
  have hA' : (cnt0 θ : ℝ) ≤ (univ.filter fun j => |θ j| ≤ t).card + cntMid t θ := by exact_mod_cast hA
  have hP' : ((m - cnt0 θ : ℕ) : ℝ) ≤ (univ.filter fun j => Real.pi - t ≤ |θ j|).card + cntMid t θ := by
    exact_mod_cast hP
  rw [Nat.cast_sub hle] at hP'
  refine ⟨hbox, hmid, ?_, ?_⟩ <;> linarith

/-- If `‖D‖ ≤ e ‖J‖` with `e ≥ 0`, then `2J + D = (2 + η) J` with `‖η‖ ≤ e`. -/
theorem absorb {I J D : ℂ} {e : ℝ} (he : 0 ≤ e) (hI : I = 2 * J + D) (hD : ‖D‖ ≤ e * ‖J‖) :
    ∃ η : ℂ, ‖η‖ ≤ e ∧ I = (2 + η) * J := by
  by_cases hJ : J = 0
  · refine ⟨0, by simpa using he, ?_⟩
    have hD0 : D = 0 := by
      rw [hJ, norm_zero, mul_zero] at hD
      exact norm_le_zero_iff.mp hD
    rw [hI, hJ, hD0]; ring
  · refine ⟨D / J, ?_, ?_⟩
    · rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hJ)]
      exact hD
    · rw [hI]; field_simp

/-- **[IM] Theorem `boxingOK`** from the symmetry, the two cuts and the near-`0` estimate. -/
theorem boxing_proof (p : ℕ) (_hp : 1 ≤ p) (a b σ B C K : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B)
    (hC : 0 < C) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ),
      IMCore 2 a b σ B C G y β → ∀ T, GoodT (Qw G β) (bigLambda G y * m) K T →
        ∃ η : ℂ, ‖η‖ ≤ c * (m : ℝ) ^ (-(p : ℝ)) ∧
          ∫ t in FourierAux.box, FourierAux.Fbeta G y β t =
            (2 + η) * ∫ t in B0 T (rho G y ε), FourierAux.Fbeta G y β t := by
  obtain ⟨ε₁, hε₁, h1⟩ := firstcut p a b σ B C hσ0 hσ1 hB hC 1 one_pos K
  obtain ⟨ε₂, hε₂, h2⟩ := secondcut p a b σ B C hσ0 hσ1 hB hC 1 one_pos K
  obtain ⟨ε₃, hε₃, h3⟩ := near0_proof p a b σ B C hσ0 hσ1 hB hC K
  obtain ⟨ε₄, hε₄, h4⟩ := tie_arith a b σ B C hσ0 hσ1 hB hC
  refine ⟨min (min ε₁ ε₂) (min ε₃ ε₄), lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄), fun ε hε hεle => ?_⟩
  obtain ⟨m₁, c₁, h1'⟩ := h1 ε hε (hεle.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨m₂, c₂, h2'⟩ := h2 ε hε (hεle.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨m₃, c₃, h3'⟩ := h3 ε hε (hεle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨m₄, h4'⟩ := h4 ε hε (hεle.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨max (max m₁ m₂) (max m₃ m₄), 2 * max c₃ 0 + max c₁ 0 + max c₂ 0,
    fun m hm G y β hcore T hT => ?_⟩
  have hm1 : m₁ ≤ m := by omega
  have hm2 : m₂ ≤ m := by omega
  have hm3 : m₃ ≤ m := by omega
  have hm4 : m₄ ≤ m := by omega
  have hx : 0 ≤ (m : ℝ) ^ (-(p : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hJn := norm_nonneg (J0 G y β T (rho G y ε))
  have hmax : ∀ c : ℝ, c * (m : ℝ) ^ (-(p : ℝ)) * ‖J0 G y β T (rho G y ε)‖ ≤
      max c 0 * (m : ℝ) ^ (-(p : ℝ)) * ‖J0 G y β T (rho G y ε)‖ := fun c =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hx) hJn
  have e1 := h1' m hm1 G y β hcore T hT
  have e2 := h2' m hm2 G y β hcore T hT
  have e3 := h3' m hm3 G y β hcore T hT
  obtain ⟨hρ, hL⟩ := h4' m hm4 G y β hcore
  simp only [one_mul] at e1 e2
  -- the tie set
  have hIn : IntegrableOn (fun t => ‖FourierAux.Fbeta G y β t‖) FourierAux.box := (integrableOn_Fbeta G y β).norm
  have htie : ‖∫ t in Ntie m, FourierAux.Fbeta G y β t‖ ≤
      (max c₁ 0 + max c₂ 0) * (m : ℝ) ^ (-(p : ℝ)) * ‖J0 G y β T (rho G y ε)‖ := by
    have hsub : Ntie m ⊆ FourierAux.box := Set.inter_subset_left
    have hsplit := integral_inter_add_sdiff (measurableSet_Bcut1 (m := m) (rho G y ε) ε) (hIn.mono_set hsub)
    have hle1 : ∫ t in Ntie m ∩ Bcut1 m (rho G y ε) ε, ‖FourierAux.Fbeta G y β t‖ ≤
        ∫ t in Bcut1 m (rho G y ε) ε, ‖FourierAux.Fbeta G y β t‖ :=
      setIntegral_mono_set (hIn.mono_set Set.inter_subset_left)
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) (Filter.Eventually.of_forall Set.inter_subset_right)
    have hle2 : ∫ t in Ntie m \ Bcut1 m (rho G y ε) ε, ‖FourierAux.Fbeta G y β t‖ ≤
        ∫ t in Bcut2 m (rho G y ε) ε (bigLambda G y), ‖FourierAux.Fbeta G y β t‖ :=
      setIntegral_mono_set (hIn.mono_set Set.inter_subset_left)
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.Eventually.of_forall fun θ hθ => tie_sub hρ hL hθ.1 hθ.2)
    calc ‖∫ t in Ntie m, FourierAux.Fbeta G y β t‖ ≤ ∫ t in Ntie m, ‖FourierAux.Fbeta G y β t‖ :=
          norm_integral_le_integral_norm _
      _ = _ := hsplit.symm
      _ ≤ c₁ * (m : ℝ) ^ (-(p : ℝ)) * ‖J0 G y β T (rho G y ε)‖ +
          c₂ * (m : ℝ) ^ (-(p : ℝ)) * ‖J0 G y β T (rho G y ε)‖ := add_le_add (hle1.trans e1) (hle2.trans e2)
      _ ≤ max c₁ 0 * (m : ℝ) ^ (-(p : ℝ)) * ‖J0 G y β T (rho G y ε)‖ +
          max c₂ 0 * (m : ℝ) ^ (-(p : ℝ)) * ‖J0 G y β T (rho G y ε)‖ := add_le_add (hmax c₁) (hmax c₂)
      _ = _ := by ring
  have hc : 0 ≤ 2 * max c₃ 0 + max c₁ 0 + max c₂ 0 := by positivity
  change ∃ η : ℂ, _ ∧ _ = (2 + η) * J0 G y β T (rho G y ε)
  refine absorb (mul_nonneg hc hx) (D := 2 * ((∫ t in N0 m, FourierAux.Fbeta G y β t) - J0 G y β T (rho G y ε)) +
    ∫ t in Ntie m, FourierAux.Fbeta G y β t) ?_ ?_
  · rw [integral_box_split, integral_Npi G y β hcore.even]; ring
  · calc ‖2 * ((∫ t in N0 m, FourierAux.Fbeta G y β t) - J0 G y β T (rho G y ε)) +
          ∫ t in Ntie m, FourierAux.Fbeta G y β t‖
        ≤ 2 * ‖(∫ t in N0 m, FourierAux.Fbeta G y β t) - J0 G y β T (rho G y ε)‖ +
            ‖∫ t in Ntie m, FourierAux.Fbeta G y β t‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]; norm_num
      _ ≤ 2 * (max c₃ 0 * (m : ℝ) ^ (-(p : ℝ)) * ‖J0 G y β T (rho G y ε)‖) +
            (max c₁ 0 + max c₂ 0) * (m : ℝ) ^ (-(p : ℝ)) * ‖J0 G y β T (rho G y ε)‖ := by
          refine add_le_add ?_ htie
          exact mul_le_mul_of_nonneg_left (e3.trans (hmax c₃)) (by norm_num)
      _ = _ := by ring

end MainAux

end RegularSampling.IM
