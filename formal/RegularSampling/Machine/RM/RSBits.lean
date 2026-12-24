/-
  M5, random LOOP components: drawing `L` fair bits.

  `bitsRS` (variables: 0 counter, 1 accumulator, 2 power, 3 coin) adds `pw · b` to the accumulator for each coin
  `b`, doubling `pw`, while the counter is nonzero. From `bv L 0 1` its result is `bv 0 r (2^L)` with `r` distributed
  as `Rand.bits L` (`bitsRS_law`), and its cost is at most `(L + 2) · bitsC k (max b₀ (L + 2))` (`bitsRS_cost`).
-/
import RegularSampling.Machine.RM.NCost
import RegularSampling.Machine.RM.NBound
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

/-! ### Cost -/

/-- The cost of one iteration of the bit loop, with values of at most `B` bits. -/
def bitsC (k B : ℕ) : ℕ := 29 * opc k B + coinC k B + 1

theorem size_le_of_le_pow {x L : ℕ} (h : x ≤ 2 ^ L) : Nat.size x ≤ L + 1 :=
  Nat.size_le.2 (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (by omega)))

/-- The invariant of the bit loop. -/
def BitsInv (L : ℕ) (σ : Fin 4 → ℕ) : Prop := ∃ i u pw, σ = bv i u pw ∧ pw * 2 ^ i = 2 ^ L ∧ u < pw

theorem bitsInv_size {L : ℕ} {σ : Fin 4 → ℕ} (h : BitsInv L σ) : ∀ j, Nat.size (σ j) ≤ L + 1 := by
  obtain ⟨i, u, pw, rfl, hpw, hu⟩ := h
  have hpw1 : 1 ≤ pw := by omega
  have hpwL : pw ≤ 2 ^ L := by
    rw [← hpw]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hiL : i ≤ 2 ^ L := by
    rw [← hpw]
    calc i ≤ 2 ^ i := (Nat.lt_two_pow_self).le
      _ ≤ pw * 2 ^ i := Nat.le_mul_of_pos_left _ hpw1
  intro j
  fin_cases j <;> simp [bv]
  · exact size_le_of_le_pow hiL
  · exact size_le_of_le_pow (by omega)
  · exact size_le_of_le_pow hpwL

theorem msz_bitsInv {L : ℕ} {σ : Fin 4 → ℕ} (h : BitsInv L σ) : msz σ ≤ L + 1 :=
  msz_le_of _ _ (bitsInv_size h)

theorem bitsStep_straight : bitsStep.Straight := by simp [bitsStep, LS.Straight]

theorem bitsStep_steps (σ : Fin 4 → ℕ) : bitsStep.steps σ = 24 := by
  simp [bitsStep, LS.steps, LE.steps]

theorem bitsStep_bm (M : ℕ) : bitsStep.bm M ≤ 2 * M + 2 := by
  simp only [bitsStep, LS.bm, LS.bv, LE.bm, LE.bb, BOp.bb, Nat.size_zero, Nat.size_one]
  omega

theorem dist_bitsBody_ne (k b₀ i u pw : ℕ) {σ' : Fin 4 → ℕ} (h : (bitsBody.den k b₀ (bv (i + 1) u pw)).dist σ' ≠ 0) :
    σ' = bv i u (pw + pw) ∨ σ' = bv i (u + pw) (pw + pw) := by
  classical
  have e := tsum_bitsBody k b₀ i u pw (fun y => if y = σ' then 1 else 0)
  rw [tsum_eq_single σ' (fun y hy => by simp [hy])] at e
  simp only [if_true, mul_one] at e
  by_contra hc
  push_neg at hc
  rw [if_neg (Ne.symm hc.1), if_neg (Ne.symm hc.2)] at e
  simp at e
  exact h e

/-- **The cost of drawing `L` bits.** -/
theorem bitsRS_cost (k b₀ L : ℕ) :
    (bitsRS.den k b₀ (bv L 0 1)).cost 0 ≤ ((L + 2) * bitsC k (max b₀ (2 * L + 8)) : ℕ) := by
  set B := max b₀ (2 * L + 8) with hB
  have hE : ∀ σ, BitsInv L σ → bitsE b₀ (.var 0 : LE 4) σ ≤ B := by
    intro σ hσ
    have := msz_bitsInv hσ
    simp only [bitsE, LE.mb, hB]
    omega
  have hcond : ∀ σ, BitsInv L σ → (condC k b₀ (.var 0 : LE 4) σ : ℝ≥0∞) ≤ 3 * opc k B := by
    intro σ hσ
    unfold condC
    simp only [LE.steps]
    exact_mod_cast Nat.mul_le_mul_left 3 (opc_mono' (hE σ hσ))
  have hI0 : BitsInv L (bv L 0 1) := ⟨L, 0, 1, rfl, by ring, by norm_num⟩
  have hiter := RS.cost_iter_le k b₀ (.var 0) bitsBody (BitsInv L) (fun σ => σ 0) (bitsC k B)
    (fun σ hσ hc => by
      obtain ⟨i, u, pw, rfl, hpw, hu⟩ := hσ
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by simp [LE.eval, bv] at hc; omega⟩
      have hσI : BitsInv L (bv (j + 1) u pw) := ⟨j + 1, u, pw, rfl, hpw, hu⟩
      have hsupp : ∀ σ', (bitsBody.den k b₀ (bv (j + 1) u pw)).dist σ' ≠ 0 → BitsInv L σ' := by
        intro σ' hσ'
        rcases dist_bitsBody_ne k b₀ j u pw hσ' with rfl | rfl
        · exact ⟨j, u, pw + pw, rfl, by rw [← hpw, pow_succ]; ring, by omega⟩
        · exact ⟨j, u + pw, pw + pw, rfl, by rw [← hpw, pow_succ]; ring, by omega⟩
      have hbody : (bitsBody.den k b₀ (bv (j + 1) u pw)).cost 0 ≤
          (coinC k B : ℝ≥0∞) + 1 + ((24 * opc k B : ℕ) : ℝ≥0∞) := by
        rw [bitsBody]
        refine (RS.cost_seq_le k b₀ _ _ _ (C := ((24 * opc k B : ℕ) : ℝ≥0∞)) fun σ' hσ' => ?_).trans ?_
        · obtain ⟨bb, rfl⟩ : ∃ bb : Bool, σ' = Function.update (bv (j + 1) u pw) 3 bb.toNat := by
            rw [RS.den] at hσ'
            obtain ⟨_, -, h2⟩ := ACode.dist_bind_ne hσ'
            obtain ⟨bb, -, h3⟩ := ACode.dist_bind_ne h2
            exact ⟨bb, by by_contra hne; exact h3 (dist_pure_ne (Ne.symm hne))⟩
          rw [RS.cost_det, bitsStep_steps]
          have hsz : ∀ x, Nat.size (Function.update (bv (j + 1) u pw) 3 bb.toNat x) ≤ L + 1 := by
            intro x
            by_cases hx : x = 3
            · subst hx; rw [Function.update_self]; cases bb <;> simp
            · rw [Function.update_of_ne hx]; exact bitsInv_size hσI x
          have h1 := bitsS_le_of_straight (b₀ := b₀) bitsStep bitsStep_straight _ hsz
          have h2 := bitsStep_bm (L + 1)
          exact_mod_cast Nat.mul_le_mul_left 24 (opc_mono' (by omega))
        · rw [RS.cost_coin]
          have := msz_bitsInv hσI
          have hc : (coinC k (max b₀ (msz (bv (j + 1) u pw))) : ℝ≥0∞) ≤ coinC k B := by
            exact_mod_cast coinC_mono (by omega)
          exact add_le_add (add_le_add hc le_rfl) le_rfl
      have hsum : ∑' σ', (bitsBody.den k b₀ (bv (j + 1) u pw)).dist σ' * (condC k b₀ (.var 0) σ' : ℝ≥0∞) ≤
          3 * opc k B := tsum_le_of_supp' _ _ _ fun σ' hσ' => hcond σ' (hsupp σ' hσ')
      have h2 : ((2 * opc k (bitsE b₀ (.var 0 : LE 4) (bv (j + 1) u pw)) : ℕ) : ℝ≥0∞) ≤ 2 * opc k B := by
        exact_mod_cast Nat.mul_le_mul_left 2 (opc_mono' (hE _ hσI))
      calc ((2 * opc k (bitsE b₀ (.var 0 : LE 4) (bv (j + 1) u pw)) : ℕ) : ℝ≥0∞) +
            (bitsBody.den k b₀ (bv (j + 1) u pw)).cost 0 +
            ∑' σ', (bitsBody.den k b₀ (bv (j + 1) u pw)).dist σ' * (condC k b₀ (.var 0) σ' : ℝ≥0∞)
          ≤ 2 * opc k B + ((coinC k B : ℝ≥0∞) + 1 + ((24 * opc k B : ℕ) : ℝ≥0∞)) + 3 * opc k B :=
            add_le_add (add_le_add h2 hbody) hsum
        _ = (bitsC k B : ℝ≥0∞) := by unfold bitsC; push_cast; ring)
    (fun σ hσ _ => by
      have := Nat.mul_le_mul_left 2 (opc_mono' (k := k) (hE σ hσ))
      unfold bitsC
      exact_mod_cast (by omega : 2 * opc k (bitsE b₀ (.var 0 : LE 4) σ) ≤ 29 * opc k B + coinC k B + 1))
    (fun σ hσ hc σ' hσ' => by
      obtain ⟨i, u, pw, rfl, hpw, hu⟩ := hσ
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by simp [LE.eval, bv] at hc; omega⟩
      rcases dist_bitsBody_ne k b₀ j u pw hσ' with rfl | rfl
      · exact ⟨⟨j, u, pw + pw, rfl, by rw [← hpw, pow_succ]; ring, by omega⟩, by simp [bv]⟩
      · exact ⟨⟨j, u + pw, pw + pw, rfl, by rw [← hpw, pow_succ]; ring, by omega⟩, by simp [bv]⟩)
    (bv L 0 1) hI0
  show (RS.den k b₀ (.loop (.var 0) bitsBody) (bv L 0 1)).cost 0 ≤ _
  rw [RS.den, cost_bind, cost_work, tsum_unit, dist_work, one_mul]
  simp only [zero_add, one_pow, mul_one, pow_zero]
  calc ((condC k b₀ (.var 0 : LE 4) (bv L 0 1) : ℕ) : ℝ≥0∞) +
        (Rand.iter (bv L 0 1) (loopBodyD k b₀ (.var 0) (bitsBody.den k b₀))).cost 0
      ≤ 3 * opc k B + ((bv L 0 1 0 : ℕ) + 1) * bitsC k B := add_le_add (hcond _ hI0) hiter
    _ ≤ (bitsC k B : ℝ≥0∞) + (L + 1) * bitsC k B := by
        gcongr
        · unfold bitsC; push_cast
          calc (3 : ℝ≥0∞) * opc k B ≤ 29 * opc k B := by gcongr; norm_num
            _ ≤ 29 * opc k B + coinC k B + 1 := by rw [add_assoc]; exact le_self_add
        · simp [bv]
    _ = (((L + 2) * bitsC k B : ℕ) : ℝ≥0∞) := by push_cast; ring


end Comp

end

end RM

end RegularSampling
