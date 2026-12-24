/-
  M5, random LOOP components: the bit length of a number.

  `sizeRS` (variables: 0 the number, 1 a counter) halves the number and increments the counter until the number is
  zero. From `sv t L` it ends deterministically at `sv 0 (L + Nat.size t)` (`sizeRS_law`), at cost at most
  `(size t + 2) · 17 · opc k B` for `B = max b₀ (size t + size L + 2)` (`sizeRS_cost`).
-/
import RegularSampling.Machine.RM.NCost
import RegularSampling.Machine.RM.NBound

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

namespace Comp

theorem size_half {n : ℕ} (hn : n ≠ 0) : Nat.size n = Nat.size (n / 2) + 1 := by
  apply le_antisymm
  · rw [Nat.size_le]
    have := Nat.lt_size_self (n / 2)
    rw [pow_succ]
    omega
  · rw [Nat.succ_le_iff, Nat.lt_size]
    by_cases h2 : n / 2 = 0
    · rw [h2, Nat.size_zero, pow_zero]; omega
    · have h := Nat.lt_size.1 (show Nat.size (n / 2) - 1 < Nat.size (n / 2) by
        have := Nat.size_pos.2 (Nat.pos_of_ne_zero h2); omega)
      calc 2 ^ Nat.size (n / 2) = 2 * 2 ^ (Nat.size (n / 2) - 1) := by
            rw [← pow_succ']; congr 1; have := Nat.size_pos.2 (Nat.pos_of_ne_zero h2); omega
        _ ≤ 2 * (n / 2) := by gcongr
        _ ≤ n := Nat.mul_div_le n 2

/-- Halve the number, count. -/
def sizeStep : LS 2 :=
  .seq (.assign 0 (.bin .div (.var 0) (.const 2))) (.assign 1 (.bin .add (.var 1) (.const 1)))

/-- **Bit length**: halve while nonzero. -/
def sizeRS : RS 2 := .loop (.var 0) (.det sizeStep)

/-- The variables of the bit-length loop. -/
def sv (t L : ℕ) : Fin 2 → ℕ := fun j => if j = 0 then t else L

theorem exec_sizeStep (t L : ℕ) : sizeStep.exec (sv t L) = sv (t / 2) (L + 1) := by
  funext j
  fin_cases j <;> simp [sizeStep, LS.exec, LE.eval, BOp.f, sv, Function.update_apply]

theorem sizeRS_iter_law (k b₀ : ℕ) (G : (Fin 2 → ℕ) → ℝ≥0∞) : ∀ (t L : ℕ),
    ∑' y, (Rand.iter (sv t L) (loopBodyD k b₀ (.var 0) ((RS.det sizeStep).den k b₀))).dist y * G y =
      G (sv 0 (L + Nat.size t)) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro L
    rw [tsum_loopIter]
    by_cases ht : t = 0
    · subst ht
      rw [if_neg (by simp [LE.eval, sv])]
      simp
    · rw [if_pos (by simpa [LE.eval, sv] using ht), RS.den, tsum_work, tsum_rpure, exec_sizeStep,
        ih (t / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ht) (by norm_num)), size_half ht]
      congr 2
      ring

/-- **The bit length** (law): a point mass. -/
theorem sizeRS_law (k b₀ t L : ℕ) (G : (Fin 2 → ℕ) → ℝ≥0∞) :
    ∑' y, (sizeRS.den k b₀ (sv t L)).dist y * G y = G (sv 0 (L + Nat.size t)) := by
  rw [sizeRS, RS.den, tsum_work, sizeRS_iter_law]

theorem sizeRS_pt (k b₀ t L : ℕ) : IsPt (sizeRS.den k b₀ (sv t L)) (sv 0 (L + Nat.size t)) :=
  fun G => sizeRS_law k b₀ t L G

theorem sizeStep_straight : sizeStep.Straight := by simp [sizeStep, LS.Straight]

theorem sizeStep_steps (σ : Fin 2 → ℕ) : sizeStep.steps σ = 12 := by
  simp [sizeStep, LS.steps, LE.steps]

theorem sizeStep_bm (M : ℕ) : sizeStep.bm M ≤ M + 3 := by
  simp only [sizeStep, LS.bm, LS.bv, LE.bm, LE.bb, BOp.bb]
  have : Nat.size 2 = 2 := by decide
  rw [this, Nat.size_one]
  omega

/-- **The bit length** (cost). -/
theorem sizeRS_cost (k b₀ t L : ℕ) :
    (sizeRS.den k b₀ (sv t L)).cost 0 ≤ ((Nat.size t + 2) * (17 * opc k (max b₀ (Nat.size t + Nat.size L + 6))) : ℕ) := by
  set M := Nat.size t + Nat.size L + 2 with hM
  set B := max b₀ (M + 4) with hB
  -- invariant: the counter has gained what the number lost
  let I : (Fin 2 → ℕ) → Prop := fun σ => ∃ t' L', σ = sv t' L' ∧ t' ≤ t ∧ L' + Nat.size t' = L + Nat.size t
  have hsz : ∀ σ, I σ → ∀ j, Nat.size (σ j) ≤ M := by
    rintro σ ⟨t', L', rfl, ht', hL''⟩ j
    have hL' : L' ≤ L + Nat.size t := by omega
    have h1 : Nat.size t' ≤ Nat.size t := Nat.size_le_size ht'
    have h2 : Nat.size L' ≤ Nat.size L + Nat.size t + 1 := by
      calc Nat.size L' ≤ Nat.size (L + Nat.size t) := Nat.size_le_size hL'
        _ ≤ Nat.size L + Nat.size t + 1 := by
          have := BOp.size_f_le BOp.add (le_refl (Nat.size L)) (show Nat.size (Nat.size t) ≤ Nat.size t from
            Nat.size_le.2 Nat.lt_two_pow_self)
          simp only [BOp.f, BOp.bb] at this
          omega
    fin_cases j <;> simp [sv] <;> omega
  have hE : ∀ σ, I σ → bitsE b₀ (.var 0 : LE 2) σ ≤ B := by
    intro σ hσ
    have := msz_le_of _ _ (hsz σ hσ)
    simp only [bitsE, LE.mb, hB]
    omega
  have hcond : ∀ σ, I σ → (condC k b₀ (.var 0 : LE 2) σ : ℝ≥0∞) ≤ 3 * opc k B := by
    intro σ hσ
    unfold condC
    simp only [LE.steps]
    exact_mod_cast Nat.mul_le_mul_left 3 (opc_mono' (hE σ hσ))
  have hdet : ∀ σ, I σ → ((RS.det sizeStep).den k b₀ σ).cost 0 ≤ (12 * opc k B : ℕ) := by
    intro σ hσ
    rw [RS.cost_det, sizeStep_steps]
    have h1 := bitsS_le_of_straight (b₀ := b₀) sizeStep sizeStep_straight σ (hsz σ hσ)
    have h2 := sizeStep_bm M
    exact_mod_cast Nat.mul_le_mul_left 12 (opc_mono' (by omega))
  have hstepI : ∀ σ, I σ → (LE.var 0 : LE 2).eval σ ≠ 0 → ∀ σ', ((RS.det sizeStep).den k b₀ σ).dist σ' ≠ 0 →
      I σ' ∧ Nat.size (σ' 0) < Nat.size (σ 0) := by
    rintro σ ⟨t', L', rfl, ht', hL'⟩ hc σ' hσ'
    have ht0 : t' ≠ 0 := by simpa [LE.eval, sv] using hc
    rw [RS.dist_det _ _ _ _ _ hσ', exec_sizeStep]
    have hh := size_half ht0
    refine ⟨⟨t' / 2, L' + 1, rfl, (Nat.div_le_self _ _).trans ht', by omega⟩, ?_⟩
    simp only [sv, if_true]
    omega
  have hI0 : I (sv t L) := ⟨t, L, rfl, le_rfl, rfl⟩
  have hiter := RS.cost_iter_le k b₀ (.var 0) (.det sizeStep) I (fun σ => Nat.size (σ 0)) (17 * opc k B)
    (fun σ hσ hc => by
      have h2 : ((2 * opc k (bitsE b₀ (.var 0 : LE 2) σ) : ℕ) : ℝ≥0∞) ≤ 2 * opc k B := by
        exact_mod_cast Nat.mul_le_mul_left 2 (opc_mono' (hE σ hσ))
      have hs : ∑' σ', ((RS.det sizeStep).den k b₀ σ).dist σ' * (condC k b₀ (.var 0) σ' : ℝ≥0∞) ≤ 3 * opc k B :=
        tsum_le_of_supp' _ _ _ fun σ' hσ' => hcond σ' (hstepI σ hσ hc σ' hσ').1
      calc ((2 * opc k (bitsE b₀ (.var 0 : LE 2) σ) : ℕ) : ℝ≥0∞) + ((RS.det sizeStep).den k b₀ σ).cost 0 +
            ∑' σ', ((RS.det sizeStep).den k b₀ σ).dist σ' * (condC k b₀ (.var 0) σ' : ℝ≥0∞)
          ≤ 2 * opc k B + ((12 * opc k B : ℕ) : ℝ≥0∞) + 3 * opc k B := add_le_add (add_le_add h2 (hdet σ hσ)) hs
        _ = 17 * opc k B := by push_cast; ring)
    (fun σ hσ _ => by
      have := Nat.mul_le_mul_left 2 (opc_mono' (k := k) (hE σ hσ))
      exact_mod_cast (by omega : 2 * opc k (bitsE b₀ (.var 0 : LE 2) σ) ≤ 17 * opc k B))
    (fun σ hσ hc σ' hσ' => hstepI σ hσ hc σ' hσ')
    (sv t L) hI0
  show (RS.den k b₀ (.loop (.var 0) (.det sizeStep)) (sv t L)).cost 0 ≤ _
  rw [RS.den, cost_bind, cost_work, tsum_unit, dist_work, one_mul]
  simp only [zero_add, one_pow, mul_one, pow_zero]
  calc ((condC k b₀ (.var 0 : LE 2) (sv t L) : ℕ) : ℝ≥0∞) +
        (Rand.iter (sv t L) (loopBodyD k b₀ (.var 0) ((RS.det sizeStep).den k b₀))).cost 0
      ≤ 3 * opc k B + ((Nat.size (sv t L 0) : ℕ) + 1) * (17 * opc k B) := add_le_add (hcond _ hI0) hiter
    _ ≤ 17 * opc k B + (Nat.size t + 1) * (17 * opc k B) := by
        gcongr
        · norm_num
        · simp [sv]
    _ = (((Nat.size t + 2) * (17 * opc k B) : ℕ) : ℝ≥0∞) := by push_cast; ring

end Comp

end

end RM

end RegularSampling
