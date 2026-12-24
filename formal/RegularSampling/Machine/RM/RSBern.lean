/-
  M5, random LOOP components: a Bernoulli(N/D) coin.

  Variables: 0 `N`, 1 `D`, 2 loop flag, 3 result, 4 `L`, 5–8 the bit drawer (counter, accumulator, power, coin).
  `bernRS` computes `L = size D`, then repeats rounds: draw `L` bits `u`; if `u < D`, the result is `[u < N]` and the
  loop stops. Its law and cost are those of the twin `bernTwin N D` (`bernRS_impl`), a rejection loop with declared
  work `(size D + 1)^e` per round.
-/
import RegularSampling.Machine.RM.RSBits
import RegularSampling.Machine.RM.RSSize
import RegularSampling.Machine.RM.NLoopCost
import RegularSampling.Machine.RM.NPoly

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

namespace Comp

/-! ### The program -/

/-- The bit-length loop on variables 5 (number) and 4 (count). -/
def fSize : Fin 2 → Fin 9 := ![5, 4]

/-- The bit drawer on variables 5–8. -/
def fBits : Fin 4 → Fin 9 := fun i => ⟨i.val + 5, by omega⟩

theorem fSize_inj : Function.Injective fSize := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [fSize]
theorem fBits_inj : Function.Injective fBits := by
  intro i j h; simp only [fBits, Fin.mk.injEq] at h; exact Fin.ext (by omega)

/-- flag := 1; i := D; L := 0. -/
def bernPre : LS 9 := .seq (.assign 2 (.const 1)) (.seq (.assign 5 (.var 1)) (.assign 4 (.const 0)))

/-- i := L; u := 0; pw := 1; b := 0. -/
def bernSetup : LS 9 :=
  .seq (.assign 5 (.var 4)) (.seq (.assign 6 (.const 0)) (.seq (.assign 7 (.const 1)) (.assign 8 (.const 0))))

/-- If u < D: result := [u < N], flag := 0; else flag := 1. Then clear u, pw. -/
def bernPost : LS 9 :=
  .seq (.ite (.bin .lt (.var 6) (.var 1)) (.seq (.assign 3 (.bin .lt (.var 6) (.var 0))) (.assign 2 (.const 0)))
      (.assign 2 (.const 1)))
    (.seq (.assign 6 (.const 0)) (.assign 7 (.const 0)))

/-- One round. -/
def bernRound : RS 9 := .seq (.det bernSetup) (.seq (bitsRS.rename fBits) (.det bernPost))

/-- **The Bernoulli coin.** -/
def bernRS : RS 9 :=
  .seq (.det bernPre) (.seq (sizeRS.rename fSize) (.seq (.loop (.var 2) bernRound) (.det (.assign 4 (.const 0)))))

/-- The twin's round: declared work `(size D + 1)^e`, `size D` bits, accept below `D`, output `[u < N]`. -/
def bernTwinRound (N D : ℕ) : Rand (Option Bool) :=
  .bind (.work 1 (Nat.size D)) fun _ => .bind (bits (Nat.size D)) fun u =>
    .pure (if u < D then some (decide (u < N)) else none)

/-- **The twin** of the Bernoulli coin. -/
def bernTwin (N D : ℕ) : Rand Bool := Rand.loop (bernTwinRound N D)

/-! ### States -/

/-- Input: `N`, `D`. -/
def bernIn (N D : ℕ) : Fin 9 → ℕ := ![N, D, 0, 0, 0, 0, 0, 0, 0]

/-- Output: `N`, `D`, the result. -/
def bernOut (N D : ℕ) (b : Bool) : Fin 9 → ℕ := ![N, D, 0, b.toNat, 0, 0, 0, 0, 0]

/-- At the loop test, continuing. -/
def bernE (N D : ℕ) : Fin 9 → ℕ := ![N, D, 1, 0, Nat.size D, 0, 0, 0, 0]

/-- At the loop test, exiting with result `b`. -/
def bernX (N D : ℕ) (b : Bool) : Fin 9 → ℕ := ![N, D, 0, b.toNat, Nat.size D, 0, 0, 0, 0]

theorem exec_bernPre (N D : ℕ) : bernPre.exec (bernIn N D) = ![N, D, 1, 0, 0, D, 0, 0, 0] := by
  funext j; fin_cases j <;> simp [bernPre, LS.exec, LE.eval, bernIn, Function.update_apply]

theorem bernPre_comp (N D : ℕ) : (![N, D, 1, 0, 0, D, 0, 0, 0] : Fin 9 → ℕ) ∘ fSize = sv D 0 := by
  funext j; fin_cases j <;> simp [fSize, sv]

theorem merge_fSize (τ : Fin 9 → ℕ) (σ : Fin 2 → ℕ) (j : Fin 9) :
    merge fSize τ σ j = if j = 5 then σ 0 else if j = 4 then σ 1 else τ j := by
  split_ifs with h5 h4
  · subst h5; exact merge_apply fSize_inj τ σ 0
  · subst h4; exact merge_apply fSize_inj τ σ 1
  · exact merge_apply_of _ _ (fun i e => by fin_cases i <;> simp_all [fSize])

theorem merge_size (N D L : ℕ) :
    merge fSize (![N, D, 1, 0, 0, D, 0, 0, 0] : Fin 9 → ℕ) (sv 0 L) = ![N, D, 1, 0, L, 0, 0, 0, 0] := by
  funext j
  rw [merge_fSize]
  fin_cases j <;> simp [sv]

theorem exec_bernSetup (N D : ℕ) :
    bernSetup.exec (bernE N D) = ![N, D, 1, 0, Nat.size D, Nat.size D, 0, 1, 0] := by
  funext j; fin_cases j <;> simp [bernSetup, LS.exec, LE.eval, bernE, Function.update_apply]

theorem bernSetup_comp (N D : ℕ) :
    (![N, D, 1, 0, Nat.size D, Nat.size D, 0, 1, 0] : Fin 9 → ℕ) ∘ fBits = bv (Nat.size D) 0 1 := by
  funext j; fin_cases j <;> simp [fBits, bv]

theorem merge_fBits (τ : Fin 9 → ℕ) (σ : Fin 4 → ℕ) (j : Fin 9) :
    merge fBits τ σ j = if h : 5 ≤ j.val then σ ⟨j.val - 5, by omega⟩ else τ j := by
  split_ifs with h
  · obtain ⟨i, rfl⟩ : ∃ i : Fin 4, fBits i = j := ⟨⟨j.val - 5, by omega⟩, Fin.ext (by simp [fBits]; omega)⟩
    rw [merge_apply fBits_inj]; congr 1
  · exact merge_apply_of _ _ (fun i e => h (by rw [← e]; simp [fBits]))

theorem merge_bits (N D r : ℕ) :
    merge fBits (![N, D, 1, 0, Nat.size D, Nat.size D, 0, 1, 0] : Fin 9 → ℕ) (bv 0 r (2 ^ Nat.size D)) =
      ![N, D, 1, 0, Nat.size D, 0, r, 2 ^ Nat.size D, 0] := by
  funext j
  rw [merge_fBits]
  fin_cases j <;> simp [bv]

theorem exec_bernPost (N D r : ℕ) :
    bernPost.exec ![N, D, 1, 0, Nat.size D, 0, r, 2 ^ Nat.size D, 0] =
      if r < D then bernX N D (decide (r < N)) else bernE N D := by
  funext j
  by_cases h : r < D
  · rw [if_pos h]; fin_cases j <;> simp [bernPost, LS.exec, LE.eval, BOp.f, bernX, h] <;> rfl
  · rw [if_neg h]; fin_cases j <;> simp [bernPost, LS.exec, LE.eval, BOp.f, bernE, h, Function.update_apply]

theorem exec_bernFin (N D : ℕ) (b : Bool) : (LS.assign 4 (.const 0)).exec (bernX N D b) = bernOut N D b := by
  funext j; fin_cases j <;> simp [LS.exec, LE.eval, bernX, bernOut, Function.update_apply]

end Comp

end

end RM

end RegularSampling
