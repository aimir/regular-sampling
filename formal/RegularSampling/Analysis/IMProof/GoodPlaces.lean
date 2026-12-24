/-
  [IM] (arXiv:2508.18731) §4.2: Lemmas `firstcut`, `secondcut` and `goodplaces` (b). The shift `θ ↦ θ + π·1`
  (wrapped into `[−π, π]^m` by `Gpi`) preserves Lebesgue measure on the box and fixes `|F_β|`.
-/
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

/-! ### The regions of Lemma `goodplaces` -/

/-- `Σ_{j ∈ M(x, t)} x_j²`, where `M(x, t) = {j : |x_j| > t}`. -/
noncomputable def sqOut (t : ℝ) (x : Fin m → ℝ) : ℝ := ∑ j, if t < |x j| then x j ^ 2 else 0

/-- [IM] (bdefs): `𝓑_θ(η) = {θ ∈ [−π, π]^m : Σ_{j ∈ M(θ, ηρ)} θ_j² ≤ cap}` (`t = ηρ`, `cap = b(η) m^{−σ} Λ^{−1}`). -/
noncomputable def Btheta (m : ℕ) (t cap : ℝ) : Set (Fin m → ℝ) := FourierAux.box ∩ {θ | sqOut t θ ≤ cap}

/-- `𝓑_θ^π(η) = 𝓑_θ(η) + π·1 (mod 2π)`: the same condition for the distances `π − |θ_j|` to `±π`. -/
noncomputable def BthetaPi (m : ℕ) (t cap : ℝ) : Set (Fin m → ℝ) :=
  FourierAux.box ∩ {θ | sqOut t (fun j => Real.pi - |θ j|) ≤ cap}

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

/-- **[IM] Lemma `goodplaces` (b)**: outside `𝓑_θ(η) ∪ 𝓑_θ^π(η)`, `∫ |F_β| = O(m^{−p}) |J₀|` (from Lemmas
`firstcut`, `secondcut`, `thirdcut`; [IM] has `e^{−Ω(log² m)}`). -/
theorem goodplaces_b (η : ℝ) (hη : 0 < η) : ∃ b₀ > 0, ∀ bb ≥ b₀, BoxEv p a b σ B C fun {m} G y β T ε e =>
    ∫ t in FourierAux.box \ (Btheta m (η * rho G y ε) (bb * (m : ℝ) ^ (-σ) / bigLambda G y) ∪
        BthetaPi m (η * rho G y ε) (bb * (m : ℝ) ^ (-σ) / bigLambda G y)), ‖FourierAux.Fbeta G y β t‖ ≤
      e * ‖J0 G y β T (rho G y ε)‖ := by
  sorry

end Leaves

end MainAux

end RegularSampling.IM
