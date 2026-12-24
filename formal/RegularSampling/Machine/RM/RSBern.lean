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

/-! ### Law -/

theorem law_bernRound (k b₀ N D : ℕ) {e : ℕ} (G : (Fin 9 → ℕ) → ℝ≥0∞) :
    ∑' σ', (bernRound.den k b₀ (bernE N D)).dist σ' * G σ' =
      ∑' r, (bits (Nat.size D)).dist r * G (if r < D then bernX N D (decide (r < N)) else bernE N D) := by
  rw [bernRound, RS.den, tsum_bind, RS.den, tsum_work, tsum_rpure, exec_bernSetup, RS.den, tsum_bind]
  rw [(RS.den_rename fBits_inj k e bitsRS b₀ _).1]
  rw [bernSetup_comp, (bitsRS_law k _ (Nat.size D) (e := e)).1]
  refine tsum_congr fun r => ?_
  congr 1
  rw [merge_bits, RS.den, tsum_work, tsum_rpure, exec_bernPost]

theorem law_bernTwinBody (N D : ℕ) (G : (Fin 9 → ℕ) → ℝ≥0∞) :
    ∑' x, (loopBody (bernTwinRound N D)).dist x * G (Sum.elim (fun _ => bernE N D) (bernX N D) x) =
      ∑' r, (bits (Nat.size D)).dist r * G (if r < D then bernX N D (decide (r < N)) else bernE N D) := by
  rw [loopBody, tsum_bind, bernTwinRound, tsum_work, tsum_bind]
  refine tsum_congr fun r => ?_
  rw [tsum_rpure, tsum_rpure]
  congr 1
  split_ifs <;> rfl

/-- One round with the condition's re-evaluation implements one step of the twin (law). -/
theorem bernStep_law (k b₀ N D : ℕ) {e : ℕ} :
    Impl (Rand.bind (bernRound.den k b₀ (bernE N D)) fun σ' => Rand.bind (Rand.work (condC k b₀ (.var 2) σ') 0)
      fun _ => Rand.pure σ') (loopBody (bernTwinRound N D)) (Sum.elim (fun _ => bernE N D) (bernX N D)) ⊤ e := by
  refine Impl.top_of_law fun G => ?_
  rw [tsum_bind]
  simp_rw [tsum_work, tsum_rpure]
  rw [law_bernRound k b₀ N D (e := e), law_bernTwinBody]

theorem bernE_two (N D : ℕ) : (LE.var 2 : LE 9).eval (bernE N D) ≠ 0 := by simp [LE.eval, bernE]
theorem bernX_two (N D : ℕ) (b : Bool) : (LE.var 2 : LE 9).eval (bernX N D b) = 0 := by simp [LE.eval, bernX]

/-- The loop of the Bernoulli coin implements the twin (law). -/
theorem bernLoop_law (k b₀ N D : ℕ) {e : ℕ} :
    Impl (Rand.iter (bernE N D) (loopBodyD k b₀ (.var 2) (bernRound.den k b₀))) (bernTwin N D) (bernX N D) ⊤ e := by
  have h := RS.impl_loop (e := e) k b₀ (.var 2) bernRound (fun _ => loopBody (bernTwinRound N D))
    (fun _ => bernE N D) (bernX N D) (fun _ => ()) (fun _ => rfl) (fun σ => decide (σ 3 = 1))
    (fun b => by cases b <;> simp [bernX]) (fun _ => bernE_two N D) (bernX_two N D) ⊤ ⊤ ⊤
    (fun _ => bernStep_law k b₀ N D) (fun _ => by simp [ENNReal.top_mul]) (fun _ => le_top)
    (fun _ => by
      rw [loopBody, cost_bind, bernTwinRound, cost_bind, cost_work]
      refine le_trans ?_ le_self_add
      refine le_trans ?_ le_self_add
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)) ()
  refine Impl.top_of_law fun G => ?_
  rw [h.1 G]
  rfl

/-- **The Bernoulli coin implements its twin** (law). -/
theorem bernRS_law (k b₀ N D : ℕ) {e : ℕ} :
    Impl (bernRS.den k b₀ (bernIn N D)) (bernTwin N D) (bernOut N D) ⊤ e := by
  refine Impl.top_of_law fun G => ?_
  rw [bernRS, RS.den, tsum_bind, RS.den, tsum_work, tsum_rpure, exec_bernPre, RS.den, tsum_bind]
  rw [(RS.den_rename fSize_inj k e sizeRS b₀ _).1, bernPre_comp, sizeRS_law, merge_size, zero_add]
  rw [RS.den, tsum_bind, RS.den, tsum_work]
  have : (![N, D, 1, 0, Nat.size D, 0, 0, 0, 0] : Fin 9 → ℕ) = bernE N D := rfl
  rw [this, (bernLoop_law k b₀ N D (e := e)).1]
  refine tsum_congr fun b => ?_
  rw [RS.den, tsum_work, tsum_rpure, exec_bernFin]

end Comp

end

end RM

end RegularSampling
