/-
  [IM] Theorem `boxingOK` (§4 and Appendix B): `∫_{[−π,π]^m} F_β = (2 + O(m^{−p})) J₀`, `J₀ = ∫_{𝓑₀} F_β`.
  Split the box by the number `c(θ)` of coordinates with `|θ_j| < π/2`:
  `N₀ = {2c > m}` (near `0`), `N_π = {2c < m}` (near `π·1`), `N_tie = {2c = m}`.
  * `integral_Npi`: `∫_{N_π} F = ∫_{N₀} F`, since `F(θ + π·1) = F(θ)` (`Σ y_j` is even) and `F` is `2π`-periodic;
  * `tie_small`: `∫_{N_tie} |F| = O(m^{−p}) |J₀|`, because `N_tie ⊆ 𝓑′ ∪ 𝓑″` ([IM] Lemmas `firstcut`, `secondcut`);
  * `near0`: `∫_{N₀} F = J₀ + O(m^{−p}) |J₀|` (the tiling argument: [IM] Theorem `MishaMagic` of Appendix B applied to
    `φ ↦ F*(Tφ)`, with Corollary `Ibound` (§4.3) for the tiles and Lemmas `goodplaces`, `thirdcut` for the rest).
  Note: [IM]'s correspondence table pairs `MishaMagic`'s `M` with `2πT`; since `B = T⁻¹[−π, π]^n`, the lattice basis
  is the columns of `2πT⁻¹`. Both satisfy (M_property), so nothing changes.
-/
import RegularSampling.Analysis.IMProof.InboxDefs

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MeasureTheory

variable {m : ℕ}

/-- `J₀ = ∫_{𝓑₀} F_β`. -/
noncomputable def J0 (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (ρ : ℝ) : ℂ :=
  ∫ t in B0 T ρ, FourierAux.Fbeta G y β t

/-- The number of coordinates with `|θ_j| < π/2`. -/
noncomputable def cnt0 (θ : Fin m → ℝ) : ℕ := (univ.filter fun j => |θ j| < Real.pi / 2).card

/-- Near `0`: more than half of the coordinates satisfy `|θ_j| < π/2`. -/
noncomputable def N0 (m : ℕ) : Set (Fin m → ℝ) := FourierAux.box ∩ {θ | m < 2 * cnt0 θ}

/-- Near `π·1`. -/
noncomputable def Npi (m : ℕ) : Set (Fin m → ℝ) := FourierAux.box ∩ {θ | 2 * cnt0 θ < m}

/-- Exactly half. -/
noncomputable def Ntie (m : ℕ) : Set (Fin m → ℝ) := FourierAux.box ∩ {θ | 2 * cnt0 θ = m}

/-- The number of coordinates in the middle ranges `ηρ ≤ |θ_j| ≤ π − ηρ`. -/
noncomputable def cntMid (t : ℝ) (θ : Fin m → ℝ) : ℕ := (univ.filter fun j => t ≤ |θ j| ∧ |θ j| ≤ Real.pi - t).card

/-- [IM] Lemma `firstcut`'s region `𝓑′(η)`: more than `½ m^{1−ε/2}` coordinates in the middle ranges (`t = ηρ`). -/
noncomputable def Bcut1 (m : ℕ) (t ε : ℝ) : Set (Fin m → ℝ) :=
  FourierAux.box ∩ {θ | (m : ℝ) ^ (1 - ε / 2) < 2 * cntMid t θ}

/-- [IM] Lemma `secondcut`'s region `𝓑″(η)`: at most `½ m^{1−ε/2}` coordinates in the middle ranges, and each of
`[−ηρ, ηρ]` and `π + [−ηρ, ηρ]` contains at least `Λ^{−1} log² m` coordinates. -/
noncomputable def Bcut2 (m : ℕ) (t ε Λ : ℝ) : Set (Fin m → ℝ) :=
  FourierAux.box ∩ {θ | 2 * (cntMid t θ : ℝ) ≤ (m : ℝ) ^ (1 - ε / 2) ∧
    Λ⁻¹ * Real.log m ^ 2 ≤ (univ.filter fun j => |θ j| ≤ t).card ∧
    Λ⁻¹ * Real.log m ^ 2 ≤ (univ.filter fun j => Real.pi - t ≤ |θ j|).card}

/-! ### Leaves -/

/-- **The `π·1` symmetry** (exact): `θ ↦ θ + π·1`, wrapped back into `[−π, π]^m` coordinatewise, preserves Lebesgue
measure, sends `N_π` onto `N₀` up to a null set (`|θ_j| ↦ π − |θ_j|`), and fixes `F_β` because `Σ_j y_j` is even and
`F_β` is `2π`-periodic in each coordinate. -/
theorem integral_Npi (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (hy : Even (∑ j, y j)) :
    ∫ t in Npi m, FourierAux.Fbeta G y β t = ∫ t in N0 m, FourierAux.Fbeta G y β t := by
  sorry

section Leaves

variable (p : ℕ) (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C)
include hσ0 hσ1 hB hC

/-- **[IM] Lemma `firstcut`** (for every constant `η > 0`; [IM] has `e^{−Ω(m^{1+ε})}`). -/
theorem firstcut (η : ℝ) (hη : 0 < η) : BoxEv p a b σ B C fun {m} G y β T ε e =>
    ∫ t in Bcut1 m (η * rho G y ε) ε, ‖FourierAux.Fbeta G y β t‖ ≤ e * ‖J0 G y β T (rho G y ε)‖ := by
  sorry

/-- **[IM] Lemma `secondcut`** (for every constant `η > 0`; [IM] has `e^{−Ω(m log² m)}`). -/
theorem secondcut (η : ℝ) (hη : 0 < η) : BoxEv p a b σ B C fun {m} G y β T ε e =>
    ∫ t in Bcut2 m (η * rho G y ε) ε (bigLambda G y), ‖FourierAux.Fbeta G y β t‖ ≤
      e * ‖J0 G y β T (rho G y ε)‖ := by
  sorry

/-- **Near `0`** ([IM] Theorem `MishaMagic` with Corollary `Ibound`, Lemmas `goodplaces`, `thirdcut`, and Lemma
`F*lemma`): `|∫_{N₀ − 𝓑₀} F_β| = O(m^{−p}) |J₀|`. -/
theorem near0 : BoxEv p a b σ B C fun {m} G y β T ε e =>
    ‖(∫ t in N0 m, FourierAux.Fbeta G y β t) - J0 G y β T (rho G y ε)‖ ≤ e * ‖J0 G y β T (rho G y ε)‖ := by
  sorry

/-- The arithmetic for `N_tie ⊆ 𝓑′(1) ∪ 𝓑″(1)`: `ρ ≤ π/2` and `Λ^{−1} log² m ≤ m/2 − ½ m^{1−ε/2}` for large `m`
(from `Λ ≥ B m^{σ−1}`, once `ε < σ/2`). -/
theorem tie_arith : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ)
    (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      rho G y ε ≤ Real.pi / 2 ∧ (bigLambda G y)⁻¹ * Real.log m ^ 2 ≤ (m : ℝ) / 2 - (m : ℝ) ^ (1 - ε / 2) / 2 := by
  sorry

end Leaves

/-! ### Measurability and integrability -/

theorem measurable_card_filter (P : Fin m → (Fin m → ℝ) → Prop) [∀ j θ, Decidable (P j θ)]
    (hP : ∀ j, MeasurableSet {θ | P j θ}) : Measurable fun θ => (univ.filter fun j => P j θ).card := by
  have h : (fun θ => (univ.filter fun j => P j θ).card) = fun θ => ∑ j, if P j θ then 1 else 0 := by
    funext θ; rw [card_filter]
  rw [h]
  exact Finset.measurable_sum _ fun j _ => Measurable.ite (hP j) measurable_const measurable_const

theorem measurable_cnt0 : Measurable (cnt0 : (Fin m → ℝ) → ℕ) :=
  measurable_card_filter _ fun j => measurableSet_lt (by fun_prop) measurable_const

theorem measurable_cntMid (t : ℝ) : Measurable (cntMid t : (Fin m → ℝ) → ℕ) :=
  measurable_card_filter _ fun j => by
    have h1 : MeasurableSet {θ : Fin m → ℝ | t ≤ |θ j|} := measurableSet_le measurable_const (by fun_prop)
    have h2 : MeasurableSet {θ : Fin m → ℝ | |θ j| ≤ Real.pi - t} := measurableSet_le (by fun_prop) measurable_const
    exact h1.inter h2

theorem measurableSet_box : MeasurableSet (FourierAux.box : Set (Fin m → ℝ)) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem measurableSet_N0 : MeasurableSet (N0 m) :=
  measurableSet_box.inter (measurable_cnt0 (MeasurableSet.of_discrete (s := {k : ℕ | m < 2 * k})))

theorem measurableSet_Npi : MeasurableSet (Npi m) :=
  measurableSet_box.inter (measurable_cnt0 (MeasurableSet.of_discrete (s := {k : ℕ | 2 * k < m})))

theorem measurableSet_Ntie : MeasurableSet (Ntie m) :=
  measurableSet_box.inter (measurable_cnt0 (MeasurableSet.of_discrete (s := {k : ℕ | 2 * k = m})))

theorem measurableSet_Bcut1 (t ε : ℝ) : MeasurableSet (Bcut1 m t ε) := by
  have h0 : Measurable fun θ : Fin m → ℝ => (cntMid t θ : ℝ) :=
    (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp (measurable_cntMid t)
  have h : Measurable fun θ : Fin m → ℝ => 2 * (cntMid t θ : ℝ) := measurable_const.mul h0
  exact measurableSet_box.inter (measurableSet_lt measurable_const h)

theorem continuous_Fbeta (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) : Continuous (FourierAux.Fbeta G y β) := by
  unfold FourierAux.Fbeta
  fun_prop

theorem integrableOn_Fbeta (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) :
    IntegrableOn (FourierAux.Fbeta G y β) FourierAux.box :=
  (continuous_Fbeta G y β).continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)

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
  obtain ⟨ε₃, hε₃, h3⟩ := near0 p a b σ B C hσ0 hσ1 hB hC K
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
