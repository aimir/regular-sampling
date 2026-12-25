/-
  M5, switching samplers: FB's switching step as a random LOOP program (`stepRS`) on the step registers, with the
  machine states of a pairing (`stE`) and of the step's exits (`stOut`).
-/
import RegularSampling.Full.FBStepPhase
import RegularSampling.Full.FBPair
import RegularSampling.Full.RSNode
import RegularSampling.Machine.RM.RSBern

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-! ### `Impl` helpers -/

section Helpers

variable {α β γ : Type} {e : ℕ}

/-- Declared work on the implemented side only adds cost there. -/
theorem Impl.work_right {p : Rand α} {q : Rand β} {F : β → α} {K : ℝ≥0∞} (h : Impl p q F K e) (c s : ℕ) :
    Impl p (Rand.bind (Rand.work c s) fun _ => q) F K e := by
  refine ⟨fun G => by rw [h.1 G, tsum_work], ?_⟩
  refine h.2.trans ?_
  rw [Rand.cost_bind_work]
  gcongr
  exact le_add_self

/-- A point mass implements a point mass. -/
theorem Impl.pure_pure {F : β → α} (b : β) : Impl (Rand.pure (F b)) (Rand.pure b) F 0 e :=
  ⟨fun G => by rw [tsum_rpure, tsum_rpure], by rw [cost_pure]; exact zero_le⟩

/-- The loop's condition test after a round, bounded on the outputs. -/
theorem Impl.cond_tail {a : ℕ} {p : Rand (Fin a → ℕ)} {q : Rand β} {F : β → Fin a → ℕ} {K K₀ : ℝ≥0∞}
    (h : Impl p q F K e) (cc : (Fin a → ℕ) → ℕ) (hc : ∀ b, (cc (F b) : ℝ≥0∞) ≤ K₀) :
    Impl (Rand.bind p fun σ' => Rand.bind (Rand.work (cc σ') 0) fun _ => Rand.pure σ') q F (K + K₀) e := by
  have hb := Impl.bind (k₁ := fun σ' => Rand.bind (Rand.work (cc σ') 0) fun _ => Rand.pure σ')
    (k₂ := fun b => Rand.pure b) (G' := F) h (fun b _ => by
      have := Impl.work_left (e := e) (cc (F b)) (Impl.pure_pure (F := F) b) (hc b)
      simpa using this)
  have := Impl.of_bind_pure (g := id) (by simpa using hb)
  simpa using this

end Helpers

/-! ### The program -/

/-- The coin area. -/
def kmap : Fin 9 → Fin NU := ![X 35, X 36, X 37, X 38, X 39, X 40, X 41, X 42, X 43]

theorem kmap_inj : Function.Injective kmap := by decide

/-- **FB's switching step.** -/
def stepRS : RS NU :=
  .seq (.det phA) (.ite (eeq (ev (X 0)) (ec 0)) (.det phOK)
    (.seq (.det phCnt) (.ite (eeq (ev (X 2)) (ec 0)) (.det phFail)
      (.seq (.det phU) (.seq (unifRS.rename kmap) (.seq (.det phFwd)
        (.ite (ev (X 21)) (.seq (.det phRep) (.seq (bernRS.rename kmap) (.det phDec))) (.det phInv))))))))

end

end FullParams

end RegularSampling
