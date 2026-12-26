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
  for every size exponent `e ≥ 60` (`e ≥ formE cE` for formula nodes, `cE` the coin numerics' uniform exponent bound,
  `coin_bias`). `node_leaf` (`Full/MachineTop`) assembles them,
  at `e = formE cE`, into the node body's specification.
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
import RegularSampling.Full.CoinSpec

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
resources (the numerics: `F_p`, `q(S)`, exact counts, `c_FB`, `c_FB′`, `B̃`). The exponents' bound `cE` is uniform
in the parameters (the sampler's size exponent is fixed before them, `exists_machine`): the degree of the numerics in
the precision does not depend on the parameters. -/
theorem coin_bias : ∃ cE : ℕ, coinE ≤ cE ∧ ∀ Θ : FullParams, Θ.Supported → Θ.ExactAll →
    ∃ X₀, ∀ X ≥ X₀, ∀ hX : 2 ≤ X, ∃ (sG sF : LS (7 + abC X)) (DS DW : ℕ), 1 ≤ DW ∧ 2 * (DS + DW * 53) ≤ cE ∧
      BiasSpec Θ X hX sG sF DS DW :=
  coin_bias_proof

/-- **The coin machine's approximation programs** (the numerics of the two coin biases), for a bound `cE` on the
bias programs' exponents. -/
theorem coin_apx {cE : ℕ} (hB : ∃ X₀, ∀ X ≥ X₀, ∀ hX : 2 ≤ X, ∃ (sG sF : LS (7 + abC X)) (DS DW : ℕ), 1 ≤ DW ∧
      2 * (DS + DW * 53) ≤ cE ∧ BiasSpec Θ X hX sG sF DS DW) :
    ∃ X₀, ∀ X ≥ X₀, ∀ hX : 2 ≤ X, ∃ apxG apxF : RS (7 + abC X), ApxSpec Θ X hX apxG apxF cE coinC := by
  obtain ⟨X₀, h₀⟩ := hB
  refine ⟨X₀, fun X hX hX2 => ?_⟩
  obtain ⟨sG, sF, DS, DW, hDW, hD, hB⟩ := h₀ X hX hX2
  exact ⟨.det sG, .det sF, apxSpec_of_bias Θ hX2 sG sF DS DW hB hDW hD⟩

theorem FbSpec.mono' {X : ℕ} {hX : 2 ≤ X} {fbRS : RS (7 + abC X)} {Ec Ec' Cc : ℕ} (h : FbSpec Θ X hX fbRS Ec Cc)
    (hE : Ec ≤ Ec') : FbSpec Θ X hX fbRS Ec' Cc := fun k e' he => h k e' (hE.trans he)

/-- **The base coins of SAR-BF on the machine**, from its three parts (`coin_part_of_specs`). -/
theorem coin_part (hΘ : Θ.Supported) (hex : Θ.ExactAll) {cE : ℕ} (hcE : coinE ≤ cE)
    (hB : ∃ X₀, ∀ X ≥ X₀, ∀ hX : 2 ≤ X, ∃ (sG sF : LS (7 + abC X)) (DS DW : ℕ), 1 ≤ DW ∧
      2 * (DS + DW * 53) ≤ cE ∧ BiasSpec Θ X hX sG sF DS DW) :
    ∃ X₀, ∀ X ≥ X₀, ∃ cRS : RS (ABr X), CoinSpec Θ X cRS cE coinC := by
  obtain ⟨X₁, h₁⟩ := Θ.coin_ty hΘ
  obtain ⟨X₂, h₂⟩ := Θ.coin_fb hΘ hex
  obtain ⟨X₃, h₃⟩ := Θ.coin_apx hB
  refine ⟨max 2 (max X₁ (max X₂ X₃)), fun X hX => ?_⟩
  have h2 : 2 ≤ X := le_trans (le_max_left _ _) hX
  have hX' : max X₁ (max X₂ X₃) ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨tyL, P, hty⟩ := h₁ X (le_trans (le_max_left _ _) hX') h2
  obtain ⟨fbRS, hfb⟩ := h₂ X (le_trans (le_max_of_le_right (le_max_left _ _)) hX') h2
  obtain ⟨apxG, apxF, hapx⟩ := h₃ X (le_trans (le_max_of_le_right (le_max_right _ _)) hX') h2
  refine ⟨cRS X h2 tyL fbRS apxG apxF, ?_⟩
  have h := coin_part_of_specs Θ h2 tyL P hty fbRS cE coinC (FbSpec.mono' Θ hfb hcE) apxG apxF hapx
  have h53 : 53 ≤ coinE := by decide
  rwa [show max cE 53 = cE from max_eq_left (by omega), show max coinC 53 = coinC by decide] at h

theorem formula_leaf (hΘ : Θ.Supported) (hex : Θ.ExactAll) {cE : ℕ} (hcE : coinE ≤ cE)
    (hB : ∃ X₀, ∀ X ≥ X₀, ∀ hX : 2 ≤ X, ∃ (sG sF : LS (7 + abC X)) (DS DW : ℕ), 1 ≤ DW ∧
      2 * (DS + DW * 53) ≤ cE ∧ BiasSpec Θ X hX sG sF DS DW) (e : ℕ) (he : formE cE ≤ e) :
    ∃ w₀, ∀ w ≥ w₀, ∃ R : RS (14 + (w + 1)), ∀ k, ∃ K : Polynomial ℕ,
      PartSpec w Θ e R (fun t => t = .outOfBand ∨ t = .tame) k K := by
  obtain ⟨X₁, h₁⟩ := Θ.setup_part hΘ
  obtain ⟨X₂, h₂⟩ := Θ.out_part hΘ
  obtain ⟨X₃, h₃⟩ := Θ.coin_part hΘ hex hcE hB
  obtain ⟨fSet, P₁, hs⟩ := h₁ (max X₁ (max X₂ X₃)) (le_max_left _ _)
  obtain ⟨fOut, P₂, ho⟩ := h₂ (max X₁ (max X₂ X₃)) (le_max_of_le_right (le_max_left _ _))
  obtain ⟨cRS, hc⟩ := h₃ (max X₁ (max X₂ X₃)) (le_max_of_le_right (le_max_right _ _))
  exact Θ.formula_leaf_of_specs hΘ hex hs ho hc e he

end FullParams

end RegularSampling
