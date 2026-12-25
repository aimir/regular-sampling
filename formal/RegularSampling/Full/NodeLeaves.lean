/-
  M5: the remaining implementation leaves, one per part of the node body.

  * `cls_leaf` (proved, `Full/ClsCost`): the classification (a deterministic LOOP program writing the type code);
  * `base_leaf` (proved, `Full/BaseLeaf`): BASE and BASE-fallback nodes (uniform completion by exact counting,
    Lemma BASE);
  * `fb_leaf` (proved, `Full/FBLeaf`): FB-fallback nodes (FB runs until success);
  * `handoff_leaf` (proved, `Full/FBpLeaf`): hand-off nodes (one FB′ run);
  * `formula_leaf`: formula nodes (one SAR-BF step: proposal, base coins, Huber's factory, acceptance).
  Each holds for every scratch width from some point on (parts built on fewer registers are widened by renaming), and
  for every size exponent `e ≥ 60` (`e ≥ 160` for formula nodes, as Huber's factory needs). `node_leaf`
  (`Full/MachineTop`) assembles them, at `e = 200`, into the node body's specification.
-/
import RegularSampling.Full.RSNode
import RegularSampling.Full.ClsCost
import RegularSampling.Full.FBLeaf
import RegularSampling.Full.FBpLeaf
import RegularSampling.Full.BaseLeaf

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

theorem formula_leaf (hΘ : Θ.Supported) (hex : Θ.ExactAll) (e : ℕ) (he : 160 ≤ e) :
    ∃ w₀, ∀ w ≥ w₀, ∃ R : RS (14 + (w + 1)), ∀ k, ∃ K : Polynomial ℕ,
      PartSpec w Θ e R (fun t => t = .outOfBand ∨ t = .tame) k K := by
  sorry

end FullParams

end RegularSampling
