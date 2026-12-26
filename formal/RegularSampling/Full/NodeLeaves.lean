/-
  M5: the remaining implementation leaves, one per part of the node body.

  * `cls_leaf` (proved, `Full/ClsCost`): the classification (a deterministic LOOP program writing the type code);
  * `base_leaf` (proved, `Full/BaseLeaf`): BASE and BASE-fallback nodes (uniform completion by exact counting,
    Lemma BASE);
  * `fb_leaf` (proved, `Full/FBLeaf`): FB-fallback nodes (FB runs until success);
  * `handoff_leaf` (proved, `Full/FBpLeaf`): hand-off nodes (one FB′ run);
  * `formula_leaf`: formula nodes (one SAR-BF step: proposal, base coins, Huber's factory, acceptance), assembled
    (`Full/FormLeaf`) from three parts: the setup (`setup_part`), the output (`out_part`) and the coin machine
    (`coin_part`).
  Each holds for every scratch width from some point on (parts built on fewer registers are widened by renaming), and
  for every size exponent `e ≥ 60` (`e ≥ formE` for formula nodes). `node_leaf` (`Full/MachineTop`) assembles them,
  at `e = formE`, into the node body's specification.
-/
import RegularSampling.Full.RSNode
import RegularSampling.Full.ClsCost
import RegularSampling.Full.FBLeaf
import RegularSampling.Full.FBpLeaf
import RegularSampling.Full.BaseLeaf
import RegularSampling.Full.FormLeaf
import RegularSampling.Full.FormOut
import RegularSampling.Full.FormSet
import RegularSampling.Full.CoinTy
import RegularSampling.Full.CoinFBCost
import RegularSampling.Full.CoinApx

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand Polynomial

variable (Θ : FullParams)

theorem cls_leaf (hΘ : Θ.Supported) :
    ∃ w₀, ∀ w ≥ w₀, ∃ (cls : LS (14 + (w + 1))) (S B : Polynomial ℕ), ClsSpec w Θ cls S B :=
  Θ.cls_leaf_proof hΘ

theorem base_leaf (hΘ : Θ.Supported) (hex : Θ.ExactAll) (e : ℕ) (he : 60 ≤ e) :
    ∃ w₀, ∀ w ≥ w₀, ∃ R : RS (14 + (w + 1)), ∀ k, ∃ K : Polynomial ℕ,
      PartSpec w Θ e R (fun t => t = .base ∨ t = .baseFallback) k K :=
  Θ.base_leaf_proof e he

theorem fb_leaf (hΘ : Θ.Supported) (hex : Θ.ExactAll) (e : ℕ) (he : 60 ≤ e) :
    ∃ w₀, ∀ w ≥ w₀, ∃ R : RS (14 + (w + 1)), ∀ k, ∃ K : Polynomial ℕ,
      PartSpec w Θ e R (fun t => t = .fbFallback) k K :=
  Θ.fb_leaf_proof e he

theorem handoff_leaf (hΘ : Θ.Supported) (hex : Θ.ExactAll) (e : ℕ) (he : 60 ≤ e) :
    ∃ w₀, ∀ w ≥ w₀, ∃ R : RS (14 + (w + 1)), ∀ k, ∃ K : Polynomial ℕ,
      PartSpec w Θ e R (fun t => t = .handoff) k K :=
  Θ.handoff_leaf_proof e he

/-- **The formula part's setup**: exposed vertex, `B̃`, slack and the proposal's input. -/
theorem setup_part (hΘ : Θ.Supported) :
    ∃ X₀, ∀ X ≥ X₀, ∃ (fSet : LS (NF X)) (P : Polynomial ℕ), SetupSpec Θ X fSet P :=
  Θ.setup_part_proof hΘ

/-- **The formula part's output**: the child's node state, or the rejection. -/
theorem out_part (hΘ : Θ.Supported) :
    ∃ X₀, ∀ X ≥ X₀, ∃ (fOut : LS (NF X)) (P : Polynomial ℕ), OutSpec Θ X fOut P :=
  Θ.out_part_proof

/-- **The coin machine's type flag**: is the child an FB-fallback node? -/
theorem coin_ty (hΘ : Θ.Supported) :
    ∃ X₀, ∀ X ≥ X₀, ∀ hX : 2 ≤ X, ∃ (tyL : LS (7 + abC X)) (P : Polynomial ℕ), TySpec Θ X hX tyL P :=
  Θ.coin_ty_proof hΘ

/-- **The coin machine's FB run** at an FB-fallback child. -/
theorem coin_fb (hΘ : Θ.Supported) (hex : Θ.ExactAll) :
    ∃ X₀, ∀ X ≥ X₀, ∀ hX : 2 ≤ X, ∃ fbRS : RS (7 + abC X), FbSpec Θ X hX fbRS coinE coinC :=
  Θ.coin_fb_proof hex

/-- **The coin biases' programs**: deterministic LOOP programs approximating the two coin biases in polynomial
resources (the numerics: `F_p`, `q(S)`, exact counts, `c_FB`, `c_FB′`, `B̃`). -/
theorem coin_bias (hΘ : Θ.Supported) (hex : Θ.ExactAll) :
    ∃ X₀, ∀ X ≥ X₀, ∀ hX : 2 ≤ X, ∃ (sG sF : LS (7 + abC X)) (DS DW : ℕ), 1 ≤ DW ∧ 2 * (DS + DW * 53) ≤ coinE ∧
      BiasSpec Θ X hX sG sF DS DW := by
  sorry

/-- **The coin machine's approximation programs** (the numerics of the two coin biases). -/
theorem coin_apx (hΘ : Θ.Supported) (hex : Θ.ExactAll) :
    ∃ X₀, ∀ X ≥ X₀, ∀ hX : 2 ≤ X, ∃ apxG apxF : RS (7 + abC X), ApxSpec Θ X hX apxG apxF coinE coinC := by
  obtain ⟨X₀, h₀⟩ := Θ.coin_bias hΘ hex
  refine ⟨X₀, fun X hX hX2 => ?_⟩
  obtain ⟨sG, sF, DS, DW, hDW, hD, hB⟩ := h₀ X hX hX2
  exact ⟨.det sG, .det sF, apxSpec_of_bias Θ hX2 sG sF DS DW hB hDW hD⟩

/-- **The base coins of SAR-BF on the machine**, from its three parts (`coin_part_of_specs`). -/
theorem coin_part (hΘ : Θ.Supported) (hex : Θ.ExactAll) :
    ∃ X₀, ∀ X ≥ X₀, ∃ cRS : RS (ABr X), CoinSpec Θ X cRS coinE coinC := by
  obtain ⟨X₁, h₁⟩ := Θ.coin_ty hΘ
  obtain ⟨X₂, h₂⟩ := Θ.coin_fb hΘ hex
  obtain ⟨X₃, h₃⟩ := Θ.coin_apx hΘ hex
  refine ⟨max 2 (max X₁ (max X₂ X₃)), fun X hX => ?_⟩
  have h2 : 2 ≤ X := le_trans (le_max_left _ _) hX
  have hX' : max X₁ (max X₂ X₃) ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨tyL, P, hty⟩ := h₁ X (le_trans (le_max_left _ _) hX') h2
  obtain ⟨fbRS, hfb⟩ := h₂ X (le_trans (le_max_of_le_right (le_max_left _ _)) hX') h2
  obtain ⟨apxG, apxF, hapx⟩ := h₃ X (le_trans (le_max_of_le_right (le_max_right _ _)) hX') h2
  refine ⟨cRS X h2 tyL fbRS apxG apxF, ?_⟩
  have h := coin_part_of_specs Θ h2 tyL P hty fbRS coinE coinC hfb apxG apxF hapx
  rwa [show max coinE 53 = coinE by decide, show max coinC 53 = coinC by decide] at h

theorem formula_leaf (hΘ : Θ.Supported) (hex : Θ.ExactAll) (e : ℕ) (he : formE ≤ e) :
    ∃ w₀, ∀ w ≥ w₀, ∃ R : RS (14 + (w + 1)), ∀ k, ∃ K : Polynomial ℕ,
      PartSpec w Θ e R (fun t => t = .outOfBand ∨ t = .tame) k K := by
  obtain ⟨X₁, h₁⟩ := Θ.setup_part hΘ
  obtain ⟨X₂, h₂⟩ := Θ.out_part hΘ
  obtain ⟨X₃, h₃⟩ := Θ.coin_part hΘ hex
  obtain ⟨fSet, P₁, hs⟩ := h₁ (max X₁ (max X₂ X₃)) (le_max_left _ _)
  obtain ⟨fOut, P₂, ho⟩ := h₂ (max X₁ (max X₂ X₃)) (le_max_of_le_right (le_max_left _ _))
  obtain ⟨cRS, hc⟩ := h₃ (max X₁ (max X₂ X₃)) (le_max_of_le_right (le_max_right _ _))
  exact Θ.formula_leaf_of_specs hΘ hex hs ho hc e he

end FullParams

end RegularSampling
