/-
  Definitions for [IM] Theorem `boxingOK` (arXiv:2508.18731, §4): `J₀`, the split of the box by
  `c(θ) = #{j : |θ_j| < π/2}`, the regions of Lemmas `firstcut` and `secondcut`, and measurability.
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

end MainAux

end RegularSampling.IM
