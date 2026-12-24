/-
  M5, random LOOP components: Euclid's algorithm (`gcdRS`, variables `x, y, t`), for normalizing rationals.

  The loop runs two Euclid steps per round while `y ≠ 0`; the rank `|x| + |y| + 1` (bit sizes) drops every round
  (`eucRank_lt`: after two steps the second entry has at most half the old `y`), so there are at most
  `2 (|x| + |y|) + 2` rounds. `gcdRS_law`: the result is `(gcd x y, 0, 0)`; `gcdRS_cost`: the cost is at most
  `(2 (|x| + |y|) + 3) · 45 · opc` at `|max x y| + 1` bits.
-/
import RegularSampling.Machine.RM.RSGeom

namespace RegularSampling
namespace RM
open scoped ENNReal
open RegularSampling.Rand
noncomputable section
namespace Comp

/-! ### Euclid's algorithm -/

/-- One Euclid step: if `y ≠ 0` then `(x, y) := (y, x mod y)`. -/
def eucF (p : ℕ × ℕ) : ℕ × ℕ := if p.2 = 0 then p else (p.2, p.1 % p.2)

theorem gcd_eucF (p : ℕ × ℕ) : Nat.gcd (eucF p).1 (eucF p).2 = Nat.gcd p.1 p.2 := by
  unfold eucF
  split_ifs with h
  · rfl
  · simp only
    rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

/-- The rank of a pair: `0` when `y = 0`, else `size x + size y + 1`. -/
def eucRank (p : ℕ × ℕ) : ℕ := if p.2 = 0 then 0 else Nat.size p.1 + Nat.size p.2 + 1

theorem size_lt_of_two_mul_lt {r y : ℕ} (h : 2 * r < y) : Nat.size r < Nat.size y := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp; exact Nat.size_pos.2 (by omega)
  · rw [Nat.lt_size]
    have h1 : 2 ^ (Nat.size r - 1) ≤ r := by
      have := Nat.lt_size.1 (show Nat.size r - 1 < Nat.size r by have := Nat.size_pos.2 hr; omega)
      exact this
    have h2 : 2 ^ Nat.size r = 2 * 2 ^ (Nat.size r - 1) := by
      rw [← pow_succ']; congr 1; have := Nat.size_pos.2 hr; omega
    omega

/-- Two Euclid steps lower the rank. -/
theorem eucRank_lt (x y : ℕ) (hy : y ≠ 0) : eucRank (eucF (eucF (x, y))) < eucRank (x, y) := by
  have h1 : eucF (x, y) = (y, x % y) := by simp [eucF, hy]
  rw [h1]
  unfold eucRank
  simp only [hy, if_false]
  by_cases hr1 : x % y = 0
  · simp [eucF, hr1]
  · have h2 : eucF (y, x % y) = (x % y, y % (x % y)) := by simp [eucF, hr1]
    rw [h2]
    by_cases hr2 : y % (x % y) = 0
    · simp [hr2]
    · simp only [hr2, if_false]
      have hm : x % y < y := Nat.mod_lt _ (Nat.pos_of_ne_zero hy)
      have s1 : Nat.size (x % y) ≤ Nat.size x := Nat.size_le_size (Nat.mod_le x y)
      have hpos : 0 < x % y := Nat.pos_of_ne_zero hr1
      have hlt : y % (x % y) < x % y := Nat.mod_lt _ hpos
      have hle : y % (x % y) ≤ y - x % y := by
        have := Nat.mod_add_div y (x % y)
        have hq : 1 ≤ y / (x % y) := (Nat.one_le_div_iff hpos).2 hm.le
        have : x % y ≤ x % y * (y / (x % y)) := Nat.le_mul_of_pos_right _ hq
        omega
      have s2 : Nat.size (y % (x % y)) < Nat.size y := size_lt_of_two_mul_lt (by omega)
      omega

/-! ### The program -/

def eucLS : LS 3 :=
  .ite (.var 1) (.seq (.assign 2 (.bin .mod (.var 0) (.var 1))) (.seq (.assign 0 (.var 1))
    (.seq (.assign 1 (.var 2)) (.assign 2 (.const 0))))) .skip

def euc2LS : LS 3 := .seq eucLS eucLS

/-- **Euclid's algorithm**: `x := gcd x y`, `y := 0`. -/
def gcdRS : RS 3 := .loop (.var 1) (.det euc2LS)

def gcdSt (p : ℕ × ℕ) : Fin 3 → ℕ := ![p.1, p.2, 0]

theorem exec_eucLS (p : ℕ × ℕ) : eucLS.exec (gcdSt p) = gcdSt (eucF p) := by
  funext j
  unfold eucF
  by_cases h : p.2 = 0
  · rw [if_pos h]; fin_cases j <;> simp [eucLS, LS.exec, LE.eval, gcdSt, h]
  · rw [if_neg h]; fin_cases j <;> simp [eucLS, LS.exec, LE.eval, BOp.f, gcdSt, h, Function.update_apply]

theorem exec_euc2LS (p : ℕ × ℕ) : euc2LS.exec (gcdSt p) = gcdSt (eucF (eucF p)) := by
  rw [euc2LS, LS.exec, exec_eucLS, exec_eucLS]

/-- **The law**: the loop ends at `(gcd x y, 0, 0)`. -/
theorem gcdLoop_law (k b₀ : ℕ) (p : ℕ × ℕ) (G : (Fin 3 → ℕ) → ℝ≥0∞) :
    ∑' σ, (Rand.iter (gcdSt p) (loopBodyD k b₀ (.var 1) ((RS.det euc2LS).den k b₀))).dist σ * G σ =
      G (gcdSt (Nat.gcd p.1 p.2, 0)) := by
  induction h : eucRank p using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    rw [tsum_loopIter]
    by_cases hy : p.2 = 0
    · have : (LE.var 1 : LE 3).eval (gcdSt p) = 0 := by simp [LE.eval, gcdSt, hy]
      rw [if_neg (by simp [this])]
      obtain ⟨x, y⟩ := p
      simp only at hy
      subst hy
      simp [gcdSt]
    · have : (LE.var 1 : LE 3).eval (gcdSt p) ≠ 0 := by simp [LE.eval, gcdSt, hy]
      rw [if_pos this, RS.den, tsum_work, tsum_rpure, exec_euc2LS]
      obtain ⟨x, y⟩ := p
      have hr := eucRank_lt x y hy
      rw [ih _ (h ▸ hr) _ rfl, gcd_eucF, gcd_eucF]

theorem gcdRS_law (k b₀ : ℕ) (p : ℕ × ℕ) (G : (Fin 3 → ℕ) → ℝ≥0∞) :
    ∑' σ, (gcdRS.den k b₀ (gcdSt p)).dist σ * G σ = G (gcdSt (Nat.gcd p.1 p.2, 0)) := by
  rw [gcdRS, RS.den, tsum_work, gcdLoop_law]

/-! ### Cost -/

theorem eucF_le {X : ℕ} (q : ℕ × ℕ) (h1 : q.1 ≤ X) (h2 : q.2 ≤ X) : (eucF q).1 ≤ X ∧ (eucF q).2 ≤ X := by
  unfold eucF
  split_ifs with h
  · exact ⟨h1, h2⟩
  · exact ⟨h2, (Nat.mod_le _ _).trans h1⟩

theorem eucLS_steps (σ : Fin 3 → ℕ) : eucLS.steps σ ≤ 20 := by
  simp only [eucLS, LS.steps, LE.steps]
  split_ifs <;> simp [LS.steps, LE.steps]

theorem euc2LS_steps (σ : Fin 3 → ℕ) : euc2LS.steps σ ≤ 40 := by
  simp only [euc2LS, LS.steps]
  have := eucLS_steps σ
  have := eucLS_steps (eucLS.exec σ)
  omega

theorem eucLS_mb (q : ℕ × ℕ) : eucLS.mb (gcdSt q) ≤ Nat.size q.1 := by
  simp only [eucLS, LS.mb, LE.mb]
  split_ifs with h
  · simp only [LS.exec, LS.mb, LE.mb, LE.eval, BOp.f, gcdSt, Nat.size_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have := Nat.size_le_size (Nat.mod_le q.1 q.2)
    simp only [max_le_iff]
    omega
  · simp [LS.mb]

theorem euc2LS_mb (q : ℕ × ℕ) : euc2LS.mb (gcdSt q) ≤ max (Nat.size q.1) (Nat.size q.2) := by
  simp only [euc2LS, LS.mb, exec_eucLS]
  refine max_le ((eucLS_mb q).trans (le_max_left _ _)) ((eucLS_mb (eucF q)).trans ?_)
  unfold eucF
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem msz_gcdSt (q : ℕ × ℕ) : msz (gcdSt q) ≤ max (Nat.size q.1) (Nat.size q.2) := by
  refine msz_le_of _ _ fun j => ?_
  fin_cases j <;> simp [gcdSt]

theorem eucRank_le (p : ℕ × ℕ) : eucRank p ≤ 2 * (Nat.size p.1 + Nat.size p.2) + 1 := by
  unfold eucRank; split_ifs <;> omega

/-- **The cost of Euclid's algorithm**: at most `(2 (|x| + |y|) + 3) · 45 · opc` at `|max x y| + 1` bits. -/
theorem gcdRS_cost (k b₀ : ℕ) (q : ℕ × ℕ) :
    (gcdRS.den k b₀ (gcdSt q)).cost 0 ≤
      (((2 * (Nat.size q.1 + Nat.size q.2) + 3) * (45 * opc k (max b₀ (Nat.size (max q.1 q.2) + 1))) : ℕ) : ℝ≥0∞) := by
  set X := max q.1 q.2 with hX
  set B := max b₀ (Nat.size X + 1) with hB
  have hsX : ∀ z, z ≤ X → Nat.size z ≤ Nat.size X := fun z hz => Nat.size_le_size hz
  let I : (Fin 3 → ℕ) → Prop := fun σ => ∃ r : ℕ × ℕ, σ = gcdSt r ∧ r.1 ≤ X ∧ r.2 ≤ X
  have hbE : ∀ r : ℕ × ℕ, r.1 ≤ X → r.2 ≤ X → opc k (bitsE b₀ (.var 1 : LE 3) (gcdSt r)) ≤ opc k B := by
    intro r h1 h2
    refine opc_mono' ?_
    have := msz_gcdSt r
    have := hsX _ h1; have := hsX _ h2
    simp only [bitsE, LE.mb, hB]
    omega
  have hit := RS.cost_iter_le k b₀ (.var 1) (.det euc2LS) I (fun σ => eucRank (σ 0, σ 1))
    ((45 * opc k B : ℕ) : ℝ≥0∞)
    (fun σ hσ hc => by
      obtain ⟨r, rfl, h1, h2⟩ := hσ
      rw [RS.cost_det, RS.den, tsum_work, tsum_rpure, exec_euc2LS]
      have e1 := hbE r h1 h2
      obtain ⟨h1', h2'⟩ := eucF_le r h1 h2
      obtain ⟨h1'', h2''⟩ := eucF_le _ h1' h2'
      have e2 : opc k (bitsE b₀ (.var 1 : LE 3) (gcdSt (eucF (eucF r)))) ≤ opc k B := hbE _ h1'' h2''
      have e3 : opc k (bitsS b₀ euc2LS (gcdSt r)) ≤ opc k B := by
        refine opc_mono' ?_
        have a1 := msz_gcdSt r
        have a2 := euc2LS_mb r
        have a3 := hsX _ h1
        have a4 := hsX _ h2
        have a5 : max (Nat.size r.1) (Nat.size r.2) ≤ Nat.size X := max_le a3 a4
        unfold bitsS
        rw [hB]
        exact max_le_max le_rfl (max_le (by omega) (max_le (a1.trans (a5.trans (by omega)))
          (a2.trans (a5.trans (by omega)))))
      have e4 : euc2LS.steps (gcdSt r) * opc k (bitsS b₀ euc2LS (gcdSt r)) ≤ 40 * opc k B :=
        Nat.mul_le_mul (euc2LS_steps _) e3
      have e5 : condC k b₀ (.var 1 : LE 3) (gcdSt (eucF (eucF r))) ≤ 3 * opc k B := by
        unfold condC; simp only [LE.steps]; exact Nat.mul_le_mul_left 3 e2
      have : 2 * opc k (bitsE b₀ (.var 1 : LE 3) (gcdSt r)) + euc2LS.steps (gcdSt r) *
          opc k (bitsS b₀ euc2LS (gcdSt r)) + condC k b₀ (.var 1 : LE 3) (gcdSt (eucF (eucF r))) ≤
          45 * opc k B := by linarith
      exact_mod_cast this)
    (fun σ hσ hc => by
      obtain ⟨r, rfl, h1, h2⟩ := hσ
      have := hbE r h1 h2
      exact_mod_cast (show 2 * opc k (bitsE b₀ (.var 1 : LE 3) (gcdSt r)) ≤ 45 * opc k B by omega))
    (fun σ hσ hc σ' hσ' => by
      obtain ⟨r, rfl, h1, h2⟩ := hσ
      rw [RS.dist_det _ _ _ _ _ hσ', exec_euc2LS]
      obtain ⟨h1', h2'⟩ := eucF_le r h1 h2
      refine ⟨⟨_, rfl, eucF_le _ h1' h2'⟩, ?_⟩
      have hy : r.2 ≠ 0 := by simpa [LE.eval, gcdSt] using hc
      obtain ⟨x, y⟩ := r
      simpa [gcdSt] using eucRank_lt x y hy)
    (gcdSt q) ⟨q, rfl, le_max_left _ _, le_max_right _ _⟩
  rw [gcdRS, RS.den, Rand.cost_bind_work]
  simp only [pow_zero, mul_one]
  have hr : eucRank ((gcdSt q) 0, (gcdSt q) 1) ≤ 2 * (Nat.size q.1 + Nat.size q.2) + 1 := by
    have e : ((gcdSt q) 0, (gcdSt q) 1) = q := by simp [gcdSt]
    rw [e]; exact eucRank_le q
  have hc0 : condC k b₀ (.var 1 : LE 3) (gcdSt q) ≤ 3 * opc k B := by
    unfold condC; simp only [LE.steps]; exact Nat.mul_le_mul_left 3 (hbE q (le_max_left _ _) (le_max_right _ _))
  calc ((condC k b₀ (.var 1 : LE 3) (gcdSt q) : ℕ) : ℝ≥0∞) +
        (Rand.iter (gcdSt q) (loopBodyD k b₀ (.var 1) ((RS.det euc2LS).den k b₀))).cost 0
      ≤ ((3 * opc k B : ℕ) : ℝ≥0∞) + ((eucRank ((gcdSt q) 0, (gcdSt q) 1) : ℕ) + 1) *
          ((45 * opc k B : ℕ) : ℝ≥0∞) := add_le_add (by exact_mod_cast hc0) hit
    _ ≤ (((2 * (Nat.size q.1 + Nat.size q.2) + 3) * (45 * opc k B) : ℕ) : ℝ≥0∞) := by
        have : 3 * opc k B + (eucRank ((gcdSt q) 0, (gcdSt q) 1) + 1) * (45 * opc k B) ≤
            (2 * (Nat.size q.1 + Nat.size q.2) + 3) * (45 * opc k B) := by
          have := Nat.mul_le_mul_right (45 * opc k B) (show eucRank ((gcdSt q) 0, (gcdSt q) 1) + 1 ≤
            2 * (Nat.size q.1 + Nat.size q.2) + 2 by omega)
          nlinarith
        exact_mod_cast this

end Comp
end
end RM
end RegularSampling
