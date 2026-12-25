/-
  M5, deterministic LOOP toolkit: counted loops (`rep`) with invariants, bounds on their operation counts and bit
  sizes, and the cost of a deterministic block against declared work.
-/
import RegularSampling.Machine.RM.RSSarbf

namespace RegularSampling
namespace RM
open scoped ENNReal
open RegularSampling.Rand
noncomputable section
namespace Comp

namespace LSK

variable {a : ℕ}

theorem exec_rep (n : LE a) (s : LS a) (σ : Fin a → ℕ) : (LS.rep n s).exec σ = (s.exec)^[n.eval σ] σ := rfl

/-- **Loop invariants**. -/
theorem iterate_inv (f : (Fin a → ℕ) → Fin a → ℕ) (Inv : ℕ → (Fin a → ℕ) → Prop) (N : ℕ) (σ : Fin a → ℕ)
    (h0 : Inv 0 σ) (hs : ∀ j τ, j < N → Inv j τ → Inv (j + 1) (f τ)) : ∀ j ≤ N, Inv j (f^[j] σ) := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply']
    exact hs j _ (by omega) (ih (by omega))

theorem repSteps_le (st : (Fin a → ℕ) → ℕ) (ex : (Fin a → ℕ) → Fin a → ℕ) (S : ℕ) :
    ∀ (N : ℕ) (σ : Fin a → ℕ), (∀ j < N, st (ex^[j] σ) ≤ S) → LS.repSteps st ex N σ ≤ 1 + N * (S + 6)
  | 0, _, _ => by simp [LS.repSteps]
  | N + 1, σ, h => by
    rw [LS.repSteps]
    have h1 := h 0 (by omega)
    have h2 := repSteps_le st ex S N (ex σ) (fun j hj => by
      have := h (j + 1) (by omega); rwa [Function.iterate_succ_apply] at this)
    simp only [Function.iterate_zero, id] at h1
    nlinarith

/-- The operations of a counted loop whose body takes at most `S` operations. -/
theorem steps_rep_le (n : LE a) (s : LS a) (σ : Fin a → ℕ) (S : ℕ)
    (h : ∀ j < n.eval σ, s.steps ((s.exec)^[j] σ) ≤ S) :
    (LS.rep n s).steps σ ≤ n.steps + 2 + n.eval σ * (S + 6) := by
  simp only [LS.steps]
  have := repSteps_le s.steps s.exec S (n.eval σ) σ h
  omega

/-- The bits of a counted loop whose body computes values of at most `B` bits. -/
theorem mb_rep_le (n : LE a) (s : LS a) (σ : Fin a → ℕ) (B : ℕ)
    (h : ∀ j < n.eval σ, s.mb ((s.exec)^[j] σ) ≤ B) : (LS.rep n s).mb σ ≤ max (n.mb σ) B := by
  simp only [LS.mb]
  refine max_le (le_max_left _ _) (le_trans (Finset.sup_le fun j hj => h j (Finset.mem_range.1 hj)) (le_max_right _ _))

end LSK

/-! ### Deterministic blocks against declared work -/

/-- **A deterministic block implements declared work**: if its operations and bits are bounded by `S` and `B`, it
implements `work W s` (any `W ≥ 1`) through its result, at constant `S · opc k (max b₀ (max 1 (max M B)))`. -/
theorem RS.impl_det_work {a : ℕ} (k b₀ : ℕ) (s : LS a) (σ : Fin a → ℕ) (W sz : ℕ) {e : ℕ} (M S B : ℕ)
    (hM : msz σ ≤ M) (hS : s.steps σ ≤ S) (hB : s.mb σ ≤ B) :
    Impl ((RS.det s).den k b₀ σ) (Rand.work W sz) (fun _ => s.exec σ)
      ((S * opc k (max b₀ (max 1 (max M B))) : ℕ) : ℝ≥0∞) e := by
  refine ⟨fun G => by rw [RS.den, tsum_work, tsum_rpure, tsum_unit, dist_work, one_mul], ?_⟩
  rw [RS.cost_det]
  have hb : bitsS b₀ s σ ≤ max b₀ (max 1 (max M B)) := by simp only [bitsS]; omega
  have h1 : s.steps σ * opc k (bitsS b₀ s σ) ≤ S * opc k (max b₀ (max 1 (max M B))) :=
    Nat.mul_le_mul hS (opc_mono' hb)
  calc ((s.steps σ * opc k (bitsS b₀ s σ) : ℕ) : ℝ≥0∞) ≤ ((S * opc k (max b₀ (max 1 (max M B))) : ℕ) : ℝ≥0∞) := by
        exact_mod_cast h1
    _ = ((S * opc k (max b₀ (max 1 (max M B))) : ℕ) : ℝ≥0∞) * 1 := (mul_one _).symm
    _ ≤ _ := by gcongr; exact le_add_self

end Comp
end
end RM
end RegularSampling
