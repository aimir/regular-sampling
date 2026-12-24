/-
  M5, random LOOP components: drawing `L` fair bits.

  `bitsRS` (variables: 0 counter, 1 accumulator, 2 power, 3 coin) adds `pw · b` to the accumulator for each coin
  `b`, doubling `pw`, while the counter is nonzero. From `bv L 0 1` its result is `bv 0 r (2^L)` with `r` distributed
  as `Rand.bits L` (`bitsRS_law`), and its cost is at most `(L + 2) · bitsC k (max b₀ (L + 2))` (`bitsRS_cost`).
-/
import RegularSampling.Machine.RM.NCost
import RegularSampling.Prob.Basic

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

namespace Comp

/-- One step: accumulate the coin, double the power, clear the coin, decrement the counter. -/
def bitsStep : LS 4 :=
  .seq (.assign 1 (.bin .add (.var 1) (.bin .mul (.var 2) (.var 3))))
    (.seq (.assign 2 (.bin .add (.var 2) (.var 2)))
      (.seq (.assign 3 (.const 0)) (.assign 0 (.bin .sub (.var 0) (.const 1)))))

/-- The loop body: a coin, then the step. -/
def bitsBody : RS 4 := .seq (.coin 3) (.det bitsStep)

/-- **Draw bits**: while the counter is nonzero, run the body. -/
def bitsRS : RS 4 := .loop (.var 0) bitsBody

/-- The variables of the bit drawer. -/
def bv (i u pw : ℕ) : Fin 4 → ℕ := fun j => if j = 0 then i else if j = 1 then u else if j = 2 then pw else 0

theorem bv_zero (i u pw : ℕ) : bv i u pw 0 = i := rfl

theorem exec_bitsStep (i u pw : ℕ) (b : Bool) :
    bitsStep.exec (Function.update (bv (i + 1) u pw) 3 b.toNat) = bv i (u + pw * b.toNat) (pw + pw) := by
  funext j
  fin_cases j <;> simp [bitsStep, LS.exec, LE.eval, BOp.f, bv, Function.update_apply]

theorem tsum_bitsBody (k b₀ i u pw : ℕ) (H : (Fin 4 → ℕ) → ℝ≥0∞) :
    ∑' σ', (bitsBody.den k b₀ (bv (i + 1) u pw)).dist σ' * H σ' =
      2⁻¹ * H (bv i u (pw + pw)) + 2⁻¹ * H (bv i (u + pw) (pw + pw)) := by
  rw [bitsBody, RS.den, tsum_bind, RS.den, tsum_work, tsum_coin, tsum_rpure, tsum_rpure]
  simp only [RS.den]
  rw [tsum_work, tsum_rpure, tsum_work, tsum_rpure, exec_bitsStep i u pw false, exec_bitsStep i u pw true]
  simp

/-- **The law of the bit loop.** -/
theorem bitsRS_iter_law (k b₀ : ℕ) : ∀ (j u pw : ℕ) (G : (Fin 4 → ℕ) → ℝ≥0∞),
    ∑' y, (Rand.iter (bv j u pw) (loopBodyD k b₀ (.var 0) (bitsBody.den k b₀))).dist y * G y =
      ∑' r, (bits j).dist r * G (bv 0 (u + pw * r) (pw * 2 ^ j))
  | 0, u, pw, G => by
    rw [tsum_loopIter, if_neg (by simp [LE.eval, bv])]
    rw [bits, tsum_rpure]
    simp
  | j + 1, u, pw, G => by
    rw [tsum_loopIter, if_pos (by simp [LE.eval, bv]), tsum_bitsBody, bitsRS_iter_law k b₀ j,
      bitsRS_iter_law k b₀ j]
    rw [show bits (j + 1) = Rand.bind Rand.coin (fun b => Rand.bind (bits j) fun r =>
      Rand.pure (2 * r + if b then 1 else 0)) from rfl, tsum_coin, tsum_bind, tsum_bind]
    simp only [tsum_rpure, Bool.false_eq_true, if_false, if_true, add_zero]
    congr 2 <;> refine tsum_congr fun r => ?_ <;> congr 2 <;> ring

/-- **Drawing `L` bits** implements `Rand.bits L` (law). -/
theorem bitsRS_law (k b₀ L : ℕ) {e : ℕ} :
    Impl (bitsRS.den k b₀ (bv L 0 1)) (bits L) (fun r => bv 0 r (2 ^ L)) ⊤ e := by
  refine Impl.top_of_law fun G => ?_
  rw [bitsRS, RS.den, tsum_work, bitsRS_iter_law]
  simp

end Comp

end

end RM

end RegularSampling
