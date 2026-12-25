/-
  M5, random LOOP components: coins of real bias, by lazy comparison with integer approximations.

  `apxCoinRS apx` keeps the level `k`, the prefix `u`, a loop flag, the result, the approximation `A k` (as its
  positive and negative parts) and a coin bit in seven registers, next to a region `σ` (the data defining `x`). Each
  round runs `apx`, a deterministic program that writes `A k` from `k` and `σ`, then decides or reads one more fair
  bit. `apxCoinRS_law`: it implements `Rand.approxCoin A c` (law), given the law of `apx`.
-/
import RegularSampling.Machine.RM.RSHuberLayout
import RegularSampling.Machine.RM.RSPow
import RegularSampling.Machine.RM.NLoopInv
import RegularSampling.Prob.ApproxCoin

namespace RegularSampling
namespace RM
open scoped ENNReal
open RegularSampling.Rand
noncomputable section
namespace Comp

/-! ### Registers -/

/-- The coin's registers: level, prefix, flag, result, `A⁺`, `A⁻`, coin bit. -/
def cr (k u f r ap an b : ℕ) : Fin 7 → ℕ := ![k, u, f, r, ap, an, b]

section Records
variable (k u f r ap an b v : ℕ)

@[simp] theorem cr_0 : cr k u f r ap an b 0 = k := rfl
@[simp] theorem cr_1 : cr k u f r ap an b 1 = u := rfl
@[simp] theorem cr_2 : cr k u f r ap an b 2 = f := rfl
@[simp] theorem cr_3 : cr k u f r ap an b 3 = r := rfl
@[simp] theorem cr_4 : cr k u f r ap an b 4 = ap := rfl
@[simp] theorem cr_5 : cr k u f r ap an b 5 = an := rfl
@[simp] theorem cr_6 : cr k u f r ap an b 6 = b := rfl

@[simp] theorem cr_u0 : Function.update (cr k u f r ap an b) 0 v = cr v u f r ap an b := by
  funext j; fin_cases j <;> rfl
@[simp] theorem cr_u1 : Function.update (cr k u f r ap an b) 1 v = cr k v f r ap an b := by
  funext j; fin_cases j <;> rfl
@[simp] theorem cr_u2 : Function.update (cr k u f r ap an b) 2 v = cr k u v r ap an b := by
  funext j; fin_cases j <;> rfl
@[simp] theorem cr_u3 : Function.update (cr k u f r ap an b) 3 v = cr k u f v ap an b := by
  funext j; fin_cases j <;> rfl
@[simp] theorem cr_u4 : Function.update (cr k u f r ap an b) 4 v = cr k u f r v an b := by
  funext j; fin_cases j <;> rfl
@[simp] theorem cr_u5 : Function.update (cr k u f r ap an b) 5 v = cr k u f r ap v b := by
  funext j; fin_cases j <;> rfl
@[simp] theorem cr_u6 : Function.update (cr k u f r ap an b) 6 v = cr k u f r ap an v := by
  funext j; fin_cases j <;> rfl

end Records

/-! ### Blocks -/

/-- `x := c` on the coin's registers. -/
def setR (i : Fin 7) (c : ℕ) : LS 7 := .assign i (.const c)

/-- Start: set the flag. -/
def apStart : LS 7 := setR 2 1

/-- Decided: write the result, clear the loop's registers. -/
def apDone (r : ℕ) : LS 7 :=
  lseq [setR 3 r, setR 2 0, setR 0 0, setR 1 0, setR 4 0, setR 5 0]

/-- Undecided: clear the approximation. -/
def apClr : LS 7 := lseq [setR 4 0, setR 5 0]

/-- After the coin: `u := 2u + b`, `k := k + 1`, clear the coin. -/
def apUpd : LS 7 :=
  lseq [.assign 1 (.bin .add (.bin .mul (.const 2) (.var 1)) (.var 6)), .assign 0 (.bin .add (.var 0) (.const 1)),
    setR 6 0]

section Exec
variable (k u f r ap an b : ℕ)

theorem exec_apStart : apStart.exec (cr k u 0 r ap an b) = cr k u 1 r ap an b := by
  simp only [apStart, setR, LS.exec, LE.eval, cr_u2]

theorem exec_apDone (r' : ℕ) : (apDone r').exec (cr k u f r ap an b) = cr 0 0 0 r' 0 0 b := by
  simp only [apDone, lseq, setR, LS.exec, LE.eval, cr_u0, cr_u1, cr_u2, cr_u3, cr_u4, cr_u5]

theorem exec_apClr : apClr.exec (cr k u f r ap an b) = cr k u f r 0 0 b := by
  simp only [apClr, lseq, setR, LS.exec, LE.eval, cr_u4, cr_u5]

theorem exec_apUpd : apUpd.exec (cr k u f r ap an b) = cr (k + 1) (2 * u + b) f r ap an 0 := by
  simp only [apUpd, lseq, setR, LS.exec, LE.eval, BOp.f, cr_0, cr_1, cr_6, cr_u0, cr_u1, cr_u6]

end Exec

variable {ab : ℕ}

/-- A block on the coin's registers. -/
def detA (s : LS 7) : RS (7 + ab) := .det (s.rename (Fin.castAdd ab))

/-- A coin register. -/
def vA (ab : ℕ) (i : Fin 7) : Fin (7 + ab) := Fin.castAdd ab i

/-- `u + 2 ≤ A`, i.e. `u + 1 + A⁻ < A⁺`. -/
def tTrue (ab : ℕ) : LE (7 + ab) := .bin .lt (.bin .add (.bin .add (.var (vA ab 1)) (.const 1)) (.var (vA ab 5)))
  (.var (vA ab 4))

/-- `A + 1 ≤ u`, i.e. `A⁺ < u + A⁻`. -/
def tFalse (ab : ℕ) : LE (7 + ab) := .bin .lt (.var (vA ab 4)) (.bin .add (.var (vA ab 1)) (.var (vA ab 5)))

/-- One round: the approximation, then decide or read a bit. -/
def apRound (apx : RS (7 + ab)) : RS (7 + ab) :=
  .seq apx (.ite (tTrue ab) (detA (apDone 1)) (.ite (tFalse ab) (detA (apDone 0))
    (.seq (detA apClr) (.seq (.coin (vA ab 6)) (detA apUpd)))))

/-- **The approximation coin** as a random LOOP program. -/
def apxCoinRS (apx : RS (7 + ab)) : RS (7 + ab) :=
  .seq (detA apStart) (.loop (.var (vA ab 2)) (apRound apx))

/-! ### Laws of the blocks -/

section Laws
variable (k b₀ : ℕ) (σ : Fin ab → ℕ)

theorem law_detA (s : LS 7) (r : Fin 7 → ℕ) (G : (Fin (7 + ab) → ℕ) → ℝ≥0∞) :
    ∑' σ', ((detA s).den k b₀ (Fin.append r σ)).dist σ' * G σ' = G (Fin.append (s.exec r) σ) := by
  rw [detA, RS.den, tsum_work, tsum_rpure, LS.exec_rename (Fin.castAdd_injective _ _), append_comp_castAdd',
    merge_castAdd]

theorem append_vA (r : Fin 7 → ℕ) (i : Fin 7) : Fin.append r σ (vA ab i) = r i := by
  simp only [vA, Fin.append_left]

theorem eval_tTrue (r : Fin 7 → ℕ) :
    (tTrue ab).eval (Fin.append r σ) ≠ 0 ↔ ((r 1 : ℤ) + 2 ≤ (r 4 : ℤ) - r 5) := by
  simp only [tTrue, LE.eval, BOp.f, append_vA]
  rw [ne_eq, Bool.toNat_eq_zero, decide_eq_false_iff_not, not_not]
  omega

theorem eval_tFalse (r : Fin 7 → ℕ) :
    (tFalse ab).eval (Fin.append r σ) ≠ 0 ↔ ((r 4 : ℤ) - r 5 + 1 ≤ r 1) := by
  simp only [tFalse, LE.eval, BOp.f, append_vA]
  rw [ne_eq, Bool.toNat_eq_zero, decide_eq_false_iff_not, not_not]
  omega

end Laws

/-! ### The round -/

/-- The coin at level `j`, prefix `u`. -/
def apE (σ : Fin ab → ℕ) (s : ℕ × ℕ) : Fin (7 + ab) → ℕ := Fin.append (cr s.1 s.2 1 0 0 0 0) σ

/-- The coin's result. -/
def apOut (σ : Fin ab → ℕ) (b : Bool) : Fin (7 + ab) → ℕ := Fin.append (cr 0 0 0 b.toNat 0 0 0) σ

/-- The coin with the approximation `A j` written. -/
def apA (σ : Fin ab → ℕ) (A : ℕ → ℤ) (j u : ℕ) : Fin (7 + ab) → ℕ :=
  Fin.append (cr j u 1 0 (A j).toNat (-A j).toNat 0) σ

theorem toNat_sub_toNat_neg (z : ℤ) : ((z.toNat : ℕ) : ℤ) - ((-z).toNat : ℕ) = z := by omega

section Round
variable (k b₀ : ℕ) (apx : RS (7 + ab)) (σ : Fin ab → ℕ) (A : ℕ → ℤ)

theorem law_ite' {a : ℕ} (c : LE a) (p q : RS a) (τ : Fin a → ℕ) (G : (Fin a → ℕ) → ℝ≥0∞) :
    ∑' σ', ((RS.ite c p q).den k b₀ τ).dist σ' * G σ' =
      if c.eval τ ≠ 0 then ∑' σ', (p.den k b₀ τ).dist σ' * G σ' else ∑' σ', (q.den k b₀ τ).dist σ' * G σ' := by
  rw [RS.den, tsum_work]
  split_ifs <;> rfl

theorem law_seq' {a : ℕ} (p q : RS a) (τ : Fin a → ℕ) (G : (Fin a → ℕ) → ℝ≥0∞) :
    ∑' σ', ((RS.seq p q).den k b₀ τ).dist σ' * G σ' =
      ∑' τ', (p.den k b₀ τ).dist τ' * ∑' σ', (q.den k b₀ τ').dist σ' * G σ' := by
  rw [RS.den, tsum_bind]

theorem law_coin' {a : ℕ} (i : Fin a) (τ : Fin a → ℕ) (G : (Fin a → ℕ) → ℝ≥0∞) :
    ∑' σ', ((RS.coin i).den k b₀ τ).dist σ' * G σ' =
      2⁻¹ * G (Function.update τ i 0) + 2⁻¹ * G (Function.update τ i 1) := by
  rw [RS.den, tsum_work, tsum_coin, tsum_rpure, tsum_rpure]
  simp

/-- **The law of a round**, given that `apx` writes `A j`. -/
theorem apRound_law (j u : ℕ)
    (hlaw : ∀ G : (Fin (7 + ab) → ℕ) → ℝ≥0∞, ∑' τ, (apx.den k b₀ (apE σ (j, u))).dist τ * G τ = G (apA σ A j u))
    (G : (Fin (7 + ab) → ℕ) → ℝ≥0∞) :
    ∑' τ, ((apRound apx).den k b₀ (apE σ (j, u))).dist τ * G τ =
      if (u : ℤ) + 2 ≤ A j then G (apOut σ true)
      else if A j + 1 ≤ (u : ℤ) then G (apOut σ false)
      else 2⁻¹ * G (apE σ (j + 1, 2 * u)) + 2⁻¹ * G (apE σ (j + 1, 2 * u + 1)) := by
  rw [apRound, law_seq', hlaw, law_ite']
  have hT := eval_tTrue σ (cr j u 1 0 (A j).toNat (-A j).toNat 0)
  have hF := eval_tFalse σ (cr j u 1 0 (A j).toNat (-A j).toNat 0)
  simp only [cr_1, cr_4, cr_5, toNat_sub_toNat_neg] at hT hF
  rw [apA]
  by_cases h1 : (u : ℤ) + 2 ≤ A j
  · rw [if_pos (hT.2 h1), if_pos h1, law_detA, exec_apDone]; rfl
  rw [if_neg (fun h => h1 (hT.1 h)), if_neg h1, law_ite']
  by_cases h2 : A j + 1 ≤ (u : ℤ)
  · rw [if_pos (hF.2 h2), if_pos h2, law_detA, exec_apDone]; rfl
  rw [if_neg (fun h => h2 (hF.1 h)), if_neg h2, law_seq', law_detA, exec_apClr, law_seq', law_coin']
  simp only [vA, update_append_castAdd, cr_u6]
  rw [law_detA, law_detA, exec_apUpd, exec_apUpd]
  simp only [add_zero, apE]

end Round

/-! ### Costs of the blocks -/

section BlockCost
variable (k b₀ : ℕ)

theorem cost_detA_le (s : LS 7) (hs : s.Straight) (r : Fin 7 → ℕ) (σ : Fin ab → ℕ)
    (M S B : ℕ) (hM : ∀ j, Nat.size (r j) ≤ M) (hS : s.steps r ≤ S) (hB : s.bm M ≤ B) :
    ((detA s).den k b₀ (Fin.append r σ)).cost 0 ≤
      ((S * opc k (max (max b₀ (msz σ)) (max (M + 1) B)) : ℕ) : ℝ≥0∞) := by
  rw [detA, RS.cost_det, LS.steps_rename (Fin.castAdd_injective _ _), append_comp_castAdd']
  have h1 := bitsS_rename (Fin.castAdd_injective 7 ab) b₀ s (Fin.append r σ)
  rw [append_comp_castAdd'] at h1
  have h2 := bitsS_le_of_straight (b₀ := max b₀ (mszOut (Fin.castAdd ab) (Fin.append r σ))) s hs r hM
  have h3 := mszOut_castAdd_le r σ
  have h4 : bitsS b₀ (s.rename (Fin.castAdd ab)) (Fin.append r σ) ≤ max (max b₀ (msz σ)) (max (M + 1) B) := by
    omega
  exact_mod_cast Nat.mul_le_mul hS (opc_mono' h4)

theorem apProgs_straight (r : ℕ) : (apDone r).Straight ∧ apClr.Straight ∧ apUpd.Straight ∧ apStart.Straight := by
  simp [apDone, apClr, apUpd, apStart, lseq, setR, LS.Straight]

theorem apProgs_steps (r : ℕ) (ρ : Fin 7 → ℕ) :
    (apDone r).steps ρ ≤ 30 ∧ apClr.steps ρ ≤ 30 ∧ apUpd.steps ρ ≤ 30 ∧ apStart.steps ρ ≤ 30 := by
  simp [apDone, apClr, apUpd, apStart, lseq, setR, LS.steps, LE.steps]

theorem size_two' : Nat.size 2 = 2 := by decide

theorem apProgs_bm (r M : ℕ) (hr : Nat.size r ≤ 1) :
    (apDone r).bm M ≤ 4 * M + 8 ∧ apClr.bm M ≤ 4 * M + 8 ∧ apUpd.bm M ≤ 4 * M + 8 ∧ apStart.bm M ≤ 4 * M + 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [apDone, lseq, setR, LS.bm, LS.bv, LE.bm, LE.bb, Nat.size_zero]; omega
  · simp only [apClr, lseq, setR, LS.bm, LS.bv, LE.bm, LE.bb, Nat.size_zero]; omega
  · simp only [apUpd, lseq, setR, LS.bm, LS.bv, LE.bm, LE.bb, BOp.bb, Nat.size_zero, Nat.size_one, size_two']
    omega
  · simp only [apStart, setR, LS.bm, LE.bm, Nat.size_one]; omega

theorem size_toNat_le (z : ℤ) : Nat.size z.toNat ≤ Nat.size z.natAbs := Nat.size_le_size (by omega)
theorem size_neg_toNat_le (z : ℤ) : Nat.size (-z).toNat ≤ Nat.size z.natAbs := Nat.size_le_size (by omega)

theorem size_boolLt (x y : ℕ) : Nat.size (decide (x < y)).toNat ≤ 1 := by
  cases decide (x < y) <;> simp

/-- The tests at a round's state. -/
theorem test_cost_le (c : LE (7 + ab)) (r : Fin 7 → ℕ) (σ : Fin ab → ℕ) (M X : ℕ) (hM : ∀ j, Nat.size (r j) ≤ M)
    (hX : c.mb (Fin.append r σ) ≤ X) :
    condC k b₀ c (Fin.append r σ) + 2 * opc k (bitsE b₀ c (Fin.append r σ)) ≤
      (c.steps + 4) * opc k (max (max b₀ (msz σ)) (max (M + 1) X)) := by
  have hm : msz (Fin.append r σ) ≤ max M (msz σ) :=
    msz_le_of _ _ fun j => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [Fin.append_left]; exact (hM i).trans (le_max_left _ _)
      · simp only [Fin.append_right]; exact (size_le_msz σ i).trans (le_max_right _ _)
  have h : bitsE b₀ c (Fin.append r σ) ≤ max (max b₀ (msz σ)) (max (M + 1) X) := by
    simp only [bitsE]; omega
  unfold condC
  have := opc_mono' (k := k) h
  calc (c.steps + 2) * opc k (bitsE b₀ c (Fin.append r σ)) + 2 * opc k (bitsE b₀ c (Fin.append r σ))
      ≤ (c.steps + 2) * opc k (max (max b₀ (msz σ)) (max (M + 1) X)) +
        2 * opc k (max (max b₀ (msz σ)) (max (M + 1) X)) := by gcongr
    _ = (c.steps + 4) * opc k (max (max b₀ (msz σ)) (max (M + 1) X)) := by ring

theorem tTrue_mb (r : Fin 7 → ℕ) (σ : Fin ab → ℕ) (M : ℕ) (hM : ∀ j, Nat.size (r j) ≤ M) :
    (tTrue ab).mb (Fin.append r σ) ≤ M + 4 := by
  simp only [tTrue, LE.mb, LE.eval, BOp.f, append_vA, Nat.size_one]
  have h1 := hM 1; have h5 := hM 5
  have a1 := size_add_le (r 1) 1
  have a2 := size_add_le (r 1 + 1) (r 5)
  have a3 := size_boolLt (r 1 + 1 + r 5) (r 4)
  rw [Nat.size_one] at a1
  omega

theorem tFalse_mb (r : Fin 7 → ℕ) (σ : Fin ab → ℕ) (M : ℕ) (hM : ∀ j, Nat.size (r j) ≤ M) :
    (tFalse ab).mb (Fin.append r σ) ≤ M + 4 := by
  simp only [tFalse, LE.mb, LE.eval, BOp.f, append_vA]
  have h1 := hM 1; have h5 := hM 5
  have a2 := size_add_le (r 1) (r 5)
  have a3 := size_boolLt (r 4) (r 1 + r 5)
  omega

end BlockCost

/-! ### The cost of a round -/

/-- A round's overhead beyond the approximation, at bit bound `B`. -/
def apOv (k B : ℕ) : ℕ := 200 * opc k B + coinC k B + 1

section RoundCost
variable (k b₀ : ℕ) (apx : RS (7 + ab)) (σ : Fin ab → ℕ) (A : ℕ → ℤ)

theorem size_cr_le (j u f r ap an b M : ℕ) (h0 : Nat.size j ≤ M) (h1 : Nat.size u ≤ M) (h2 : Nat.size f ≤ M)
    (h3 : Nat.size r ≤ M) (h4 : Nat.size ap ≤ M) (h5 : Nat.size an ≤ M) (h6 : Nat.size b ≤ M) :
    ∀ i, Nat.size (cr j u f r ap an b i) ≤ M := by
  intro i; fin_cases i <;> simpa

theorem cost_seq_eq {a : ℕ} (p q : RS a) (τ : Fin a → ℕ) :
    ((RS.seq p q).den k b₀ τ).cost 0 = (p.den k b₀ τ).cost 0 + ∑' x, (p.den k b₀ τ).dist x * (q.den k b₀ x).cost 0 := by
  rw [RS.den, cost_bind]

theorem cost_ite_eq {a : ℕ} (c : LE a) (p q : RS a) (τ : Fin a → ℕ) :
    ((RS.ite c p q).den k b₀ τ).cost 0 = ((condC k b₀ c τ + 2 * opc k (bitsE b₀ c τ) : ℕ) : ℝ≥0∞) +
      if c.eval τ ≠ 0 then (p.den k b₀ τ).cost 0 else (q.den k b₀ τ).cost 0 := by
  rw [RS.den, Rand.cost_bind_work]
  simp only [pow_zero, mul_one]
  split_ifs <;> rfl

theorem apRound_cost (j u : ℕ) (hu : u < 2 ^ j) (M : ℕ) (hjM : j + 1 ≤ M) (hAM : Nat.size (A j).natAbs ≤ M)
    (hlaw : ∀ G : (Fin (7 + ab) → ℕ) → ℝ≥0∞, ∑' τ, (apx.den k b₀ (apE σ (j, u))).dist τ * G τ = G (apA σ A j u)) :
    ((apRound apx).den k b₀ (apE σ (j, u))).cost 0 ≤
      (apx.den k b₀ (apE σ (j, u))).cost 0 + (apOv k (max (max b₀ (msz σ)) (4 * M + 8)) : ℝ≥0∞) := by
  set B := max (max b₀ (msz σ)) (4 * M + 8) with hB
  have sj : Nat.size j ≤ M := (Nat.size_le.2 Nat.lt_two_pow_self).trans (by omega)
  have su : Nat.size u ≤ M := (Nat.size_le.2 hu).trans (by omega)
  have sap := (size_toNat_le (A j)).trans hAM
  have san := (size_neg_toNat_le (A j)).trans hAM
  have s1 : Nat.size 1 ≤ M := by rw [Nat.size_one]; omega
  have s0 : Nat.size 0 ≤ M := by rw [Nat.size_zero]; exact Nat.zero_le _
  have hO : ∀ X, X ≤ 4 * M + 8 → opc k (max (max b₀ (msz σ)) (max (M + 1) X)) ≤ opc k B :=
    fun X hX => opc_mono' (by omega)
  have hdet : ∀ (s : LS 7) (r : Fin 7 → ℕ), s.Straight → s.steps r ≤ 30 → s.bm M ≤ 4 * M + 8 →
      (∀ i, Nat.size (r i) ≤ M) → ((detA s).den k b₀ (Fin.append r σ)).cost 0 ≤ ((30 * opc k B : ℕ) : ℝ≥0∞) := by
    intro s r hs hS hbm hr
    refine (cost_detA_le k b₀ s hs r σ M 30 _ hr hS hbm).trans ?_
    exact_mod_cast Nat.mul_le_mul_left 30 (hO _ le_rfl)
  obtain ⟨st1, st2, st3, -⟩ := apProgs_straight 1
  obtain ⟨st0, -, -, -⟩ := apProgs_straight 0
  have rA := size_cr_le j u 1 0 (A j).toNat (-A j).toNat 0 M sj su s1 s0 sap san s0
  have rC := size_cr_le j u 1 0 0 0 0 M sj su s1 s0 s0 s0 s0
  rw [apRound, cost_seq_eq, hlaw (fun τ => (RS.den k b₀ _ τ).cost 0), apA, cost_ite_eq]
  unfold apOv
  have tT := test_cost_le k b₀ (tTrue ab) _ σ M (M + 4) rA (tTrue_mb _ σ M rA)
  have tF := test_cost_le k b₀ (tFalse ab) _ σ M (M + 4) rA (tFalse_mb _ σ M rA)
  have tT' : condC k b₀ (tTrue ab) (Fin.append (cr j u 1 0 (A j).toNat (-A j).toNat 0) σ) +
      2 * opc k (bitsE b₀ (tTrue ab) (Fin.append (cr j u 1 0 (A j).toNat (-A j).toNat 0) σ)) ≤ 14 * opc k B :=
    tT.trans (Nat.mul_le_mul (by simp [tTrue, LE.steps]) (hO _ (by omega)))
  have tF' : condC k b₀ (tFalse ab) (Fin.append (cr j u 1 0 (A j).toNat (-A j).toNat 0) σ) +
      2 * opc k (bitsE b₀ (tFalse ab) (Fin.append (cr j u 1 0 (A j).toNat (-A j).toNat 0) σ)) ≤ 11 * opc k B :=
    tF.trans (Nat.mul_le_mul (by simp [tFalse, LE.steps]) (hO _ (by omega)))
  gcongr
  split_ifs with h1
  · -- decided `true`
    have hd := hdet (apDone 1) _ st1 (apProgs_steps 1 _).1 (apProgs_bm 1 M (by simp)).1 rA
    calc ((condC k b₀ (tTrue ab) _ + 2 * opc k (bitsE b₀ (tTrue ab) _) : ℕ) : ℝ≥0∞) +
          ((detA (apDone 1)).den k b₀ _).cost 0
        ≤ ((14 * opc k B : ℕ) : ℝ≥0∞) + ((30 * opc k B : ℕ) : ℝ≥0∞) := add_le_add (by exact_mod_cast tT') hd
      _ ≤ _ := by
          rw [← Nat.cast_add]
          exact_mod_cast (by omega : 14 * opc k B + 30 * opc k B ≤ 200 * opc k B + coinC k B + 1)
  rw [cost_ite_eq]
  split_ifs with h2
  · -- decided `false`
    have hd := hdet (apDone 0) _ st0 (apProgs_steps 0 _).1 (apProgs_bm 0 M (by simp)).1 rA
    calc ((condC k b₀ (tTrue ab) _ + 2 * opc k (bitsE b₀ (tTrue ab) _) : ℕ) : ℝ≥0∞) +
          (((condC k b₀ (tFalse ab) _ + 2 * opc k (bitsE b₀ (tFalse ab) _) : ℕ) : ℝ≥0∞) +
            ((detA (apDone 0)).den k b₀ _).cost 0)
        ≤ ((14 * opc k B : ℕ) : ℝ≥0∞) + (((11 * opc k B : ℕ) : ℝ≥0∞) + ((30 * opc k B : ℕ) : ℝ≥0∞)) :=
          add_le_add (by exact_mod_cast tT') (add_le_add (by exact_mod_cast tF') hd)
      _ ≤ _ := by
          rw [← Nat.cast_add, ← Nat.cast_add]
          exact_mod_cast (by omega :
            14 * opc k B + (11 * opc k B + 30 * opc k B) ≤ 200 * opc k B + coinC k B + 1)
  · -- undecided: clear, coin, update
    have hclr := hdet apClr _ st2 (apProgs_steps 0 _).2.1 (apProgs_bm 0 M (by simp)).2.1 rA
    have hupd : ∀ b : ℕ, b ≤ 1 → ((detA apUpd).den k b₀ (Fin.append (cr j u 1 0 0 0 b) σ)).cost 0 ≤
        ((30 * opc k B : ℕ) : ℝ≥0∞) := by
      intro b hb
      have sb : Nat.size b ≤ M := (Nat.size_le_size hb).trans (by rw [Nat.size_one]; omega)
      exact hdet apUpd _ st3 (apProgs_steps 0 _).2.2.1 (apProgs_bm 0 M (by simp)).2.2.1
        (size_cr_le j u 1 0 0 0 b M sj su s1 s0 s0 s0 sb)
    have hmC : msz (Fin.append (cr j u 1 0 0 0 0) σ) ≤ max M (msz σ) :=
      msz_le_of _ _ fun i => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · simp only [Fin.append_left]; exact (rC i).trans (le_max_left _ _)
        · simp only [Fin.append_right]; exact (size_le_msz σ i).trans (le_max_right _ _)
    have hcoin : ((RS.coin (vA ab 6)).den k b₀ (Fin.append (cr j u 1 0 0 0 0) σ)).cost 0 ≤
        ((coinC k B + 1 : ℕ) : ℝ≥0∞) := by
      rw [RS.cost_coin]
      exact_mod_cast Nat.add_le_add_right (coinC_mono (by omega)) 1
    rw [cost_seq_eq, law_detA, exec_apClr, cost_seq_eq, law_coin']
    simp only [vA, update_append_castAdd, cr_u6]
    have hu0 := hupd 0 (by omega); have hu1 := hupd 1 le_rfl
    calc ((condC k b₀ (tTrue ab) _ + 2 * opc k (bitsE b₀ (tTrue ab) _) : ℕ) : ℝ≥0∞) +
          (((condC k b₀ (tFalse ab) _ + 2 * opc k (bitsE b₀ (tFalse ab) _) : ℕ) : ℝ≥0∞) +
            (((detA apClr).den k b₀ _).cost 0 + (((RS.coin (Fin.castAdd ab 6)).den k b₀
              (Fin.append (cr j u 1 0 0 0 0) σ)).cost 0 +
              (2⁻¹ * ((detA apUpd).den k b₀ (Fin.append (cr j u 1 0 0 0 0) σ)).cost 0 +
                2⁻¹ * ((detA apUpd).den k b₀ (Fin.append (cr j u 1 0 0 0 1) σ)).cost 0))))
        ≤ ((14 * opc k B : ℕ) : ℝ≥0∞) + (((11 * opc k B : ℕ) : ℝ≥0∞) + (((30 * opc k B : ℕ) : ℝ≥0∞) +
            (((coinC k B + 1 : ℕ) : ℝ≥0∞) + (2⁻¹ * ((30 * opc k B : ℕ) : ℝ≥0∞) +
              2⁻¹ * ((30 * opc k B : ℕ) : ℝ≥0∞))))) := by
          gcongr
          all_goals first | exact hcoin | exact_mod_cast tT' | exact_mod_cast tF'
      _ = ((14 * opc k B + (11 * opc k B + (30 * opc k B + (coinC k B + 1 + 30 * opc k B))) : ℕ) : ℝ≥0∞) := by
          rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]; push_cast; ring
      _ ≤ _ := by
          exact_mod_cast (by omega : 14 * opc k B + (11 * opc k B + (30 * opc k B + (coinC k B + 1 +
            30 * opc k B))) ≤ 200 * opc k B + coinC k B + 1)

end RoundCost

/-! ### The coin -/

theorem KR_eq (k b₀ : ℕ) : KR k b₀ = (40 * 9 ^ 53) * bitsC k 0 * (b₀ + 1) ^ 53 := rfl

theorem coinC_le_KR (k b₀ X : ℕ) : coinC k (max b₀ X) ≤ KR k b₀ * (X + 1) ^ 53 := by
  have h1 : coinC k (max b₀ X) ≤ bitsC k (max b₀ X) := by unfold bitsC; omega
  refine h1.trans ((bitsC_scale k _).trans ?_)
  rw [KR_eq]
  have h : (max b₀ X + 1) ^ 53 ≤ (b₀ + 1) ^ 53 * (X + 1) ^ 53 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (max_add_one_le b₀ X) _
  have hN : 1 ≤ 40 * 9 ^ 53 := Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))
  generalize 40 * 9 ^ 53 = N at hN ⊢
  generalize bitsC k 0 = q at h ⊢
  generalize (b₀ + 1) ^ 53 = P at h ⊢
  generalize (X + 1) ^ 53 = Q at h ⊢
  generalize (max b₀ X + 1) ^ 53 = R at h ⊢
  calc q * R ≤ q * (P * Q) := Nat.mul_le_mul_left _ h
    _ = 1 * q * P * Q := by ring
    _ ≤ N * q * P * Q := by gcongr

theorem one_le_KR (k b₀ : ℕ) : 1 ≤ KR k b₀ := by
  rw [KR_eq]
  have h1 : 1 ≤ (b₀ + 1) ^ 53 := Nat.one_le_pow _ _ (by omega)
  have hN : 1 ≤ 40 * 9 ^ 53 := Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))
  have hq : 1 ≤ bitsC k 0 := by unfold bitsC; omega
  generalize 40 * 9 ^ 53 = N at hN ⊢
  generalize bitsC k 0 = q at hq ⊢
  generalize (b₀ + 1) ^ 53 = P at h1 ⊢
  calc 1 = 1 * 1 * 1 := by ring
    _ ≤ N * q * P := by gcongr

/-- The overhead constant of a round. -/
def KO (k b m : ℕ) : ℕ := 210 * 17 ^ 53 * KR k (max b m)

/-- The constant of the coin. -/
def KAp (Ka : ℝ≥0∞) (k b m : ℕ) : ℝ≥0∞ :=
  2 * (Ka + 2 * (KO k b m : ℝ≥0∞) + ((2 * opc k (max (max b m) 2) : ℕ) : ℝ≥0∞)) +
    ((40 * opc k (max (max b m) 12) : ℕ) : ℝ≥0∞)

theorem apOv_le (k b m M : ℕ) :
    apOv k (max (max b m) (4 * M + 8)) ≤ 202 * (KR k (max b m) * (4 * M + 9) ^ 53) := by
  unfold apOv
  have h1 := opc_le_KR k (max b m) (4 * M + 8)
  have h2 := coinC_le_KR k (max b m) (4 * M + 8)
  have h3 : 1 ≤ KR k (max b m) * (4 * M + 8 + 1) ^ 53 :=
    Nat.mul_le_mul (one_le_KR k _) (Nat.one_le_pow _ _ (by omega))
  rw [show 4 * M + 8 + 1 = 4 * M + 9 by ring] at h1 h2 h3
  generalize KR k (max b m) * (4 * M + 9) ^ 53 = T at h1 h2 h3
  calc 200 * opc k (max (max b m) (4 * M + 8)) + coinC k (max (max b m) (4 * M + 8)) + 1
      ≤ 200 * T + T + T := by gcongr
    _ = 202 * T := by ring

theorem size_lt_pow {x j : ℕ} (h : x < 2 ^ j) : Nat.size x ≤ j := Nat.size_le.2 h

theorem cost_work_pure {α : Type} (n : ℕ) (x : α) :
    (Rand.bind (Rand.work n 0) fun _ => Rand.pure x).cost 0 = n := by
  rw [Rand.cost_bind_work, cost_pure]; simp

theorem msz_append_cr (r : Fin 7 → ℕ) (σ : Fin ab → ℕ) (M : ℕ) (hr : ∀ i, Nat.size (r i) ≤ M) :
    msz (Fin.append r σ) ≤ max M (msz σ) :=
  msz_le_of _ _ fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact (hr i).trans (le_max_left _ _)
    · simp only [Fin.append_right]; exact (size_le_msz σ i).trans (le_max_right _ _)

/-- **The machine coin implements the approximation coin**, given a program `apx` that writes `A j` within the work
`c (c + j)` declared by the coin's round, with `|A j| < 2^{c + j + 1}`. -/
theorem apxCoinRS_impl (k b₀ : ℕ) (apx : RS (7 + ab)) (σ : Fin ab → ℕ) (A : ℕ → ℤ) (c : ℕ) (hc : 1 ≤ c)
    (Ka : ℝ≥0∞) {e : ℕ} (he : 53 ≤ e) (hAsz : ∀ j, Nat.size (A j).natAbs ≤ c + j + 1)
    (hapx : ∀ j u, u < 2 ^ j →
      Impl (apx.den k b₀ (apE σ (j, u))) (Rand.work c (c + j)) (fun _ => apA σ A j u) Ka e) :
    Impl ((apxCoinRS apx).den k b₀ (Fin.append (cr 0 0 0 0 0 0 0) σ)) (approxCoin A c) (apOut σ)
      (KAp Ka k b₀ (msz σ)) e := by
  classical
  set m := msz σ with hm
  let cnd : LE (7 + ab) := .var (vA ab 2)
  let Inv : ℕ × ℕ → Prop := fun s => s.2 < 2 ^ s.1
  let dE : (Fin (7 + ab) → ℕ) → ℕ × ℕ := fun τ => (τ (vA ab 0), τ (vA ab 1))
  let dOut : (Fin (7 + ab) → ℕ) → Bool := fun τ => decide (τ (vA ab 3) = 1)
  have hdE : ∀ s, Inv s → dE (apE σ s) = s := fun s _ => by simp [dE, apE, append_vA]
  have hdOut : ∀ b, dOut (apOut σ b) = b := fun b => by cases b <;> simp [dOut, apOut, append_vA]
  have hcE : ∀ s, cnd.eval (apE σ s) ≠ 0 := fun s => by simp [cnd, LE.eval, apE, append_vA]
  have hcOut : ∀ b, cnd.eval (apOut σ b) = 0 := fun b => by simp [cnd, LE.eval, apOut, append_vA]
  have hW : ∀ s : ℕ × ℕ, ((c * (c + s.1 + 1) ^ e : ℕ) : ℝ≥0∞) ≤ (approxBody A c s).cost e := fun s => by
    rw [approxBody, Rand.cost_bind_work]; exact le_self_add
  -- `(4M + 9)^53` with `M = c + j + 2` is paid by the round's work
  have hpay : ∀ j, (KR k (max b₀ m) * (4 * (c + j + 2) + 9) ^ 53 : ℕ) ≤ 17 ^ 53 * KR k (max b₀ m) * (c * (c + j + 1) ^ e) := by
    intro j
    have h1 : (4 * (c + j + 2) + 9) ^ 53 ≤ 17 ^ 53 * (c + j + 1) ^ 53 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) 53
    have h2 : (c + j + 1) ^ 53 ≤ c * (c + j + 1) ^ e :=
      (Nat.pow_le_pow_right (by omega) he).trans (Nat.le_mul_of_pos_left _ hc)
    calc KR k (max b₀ m) * (4 * (c + j + 2) + 9) ^ 53 ≤ KR k (max b₀ m) * (17 ^ 53 * (c * (c + j + 1) ^ e)) :=
          Nat.mul_le_mul_left _ (h1.trans (Nat.mul_le_mul_left _ h2))
      _ = 17 ^ 53 * KR k (max b₀ m) * (c * (c + j + 1) ^ e) := by ring
  -- tests on states with registers of at most `M` bits
  have hvar : ∀ (r : Fin 7 → ℕ) (M : ℕ), (∀ i, Nat.size (r i) ≤ M) →
      condC k b₀ cnd (Fin.append r σ) + 2 * opc k (bitsE b₀ cnd (Fin.append r σ)) ≤
        5 * opc k (max (max b₀ m) (4 * M + 8)) := by
    intro r M hr
    refine (test_cost_le k b₀ cnd r σ M 0 hr (by simp [cnd, LE.mb])).trans ?_
    exact Nat.mul_le_mul (by simp [cnd, LE.steps]) (opc_mono' (by omega))
  have hpres : ∀ s s', Inv s → (approxBody A c s).dist (.inl s') ≠ 0 → Inv s' := by
    rintro ⟨j, u⟩ ⟨j', u'⟩ hs hd
    simp only [Inv] at hs ⊢
    by_contra hI
    apply hd
    rw [show (approxBody A c (j, u)).dist (.inl (j', u')) = apD A c (j, u) (.inl (j', u')) from rfl, apD_eq]
    have n1 : ¬ (j + 1 = j' ∧ 2 * u = u') := by
      rintro ⟨rfl, rfl⟩; apply hI; rw [pow_succ]; omega
    have n2 : ¬ (j + 1 = j' ∧ 2 * u + 1 = u') := by
      rintro ⟨rfl, rfl⟩; apply hI; rw [pow_succ]; omega
    simp [n1, n2]
  -- the round
  have hstep : ∀ s, Inv s → Impl (Rand.bind ((apRound apx).den k b₀ (apE σ s)) fun σ' =>
      Rand.bind (Rand.work (condC k b₀ cnd σ') 0) fun _ => Rand.pure σ') (approxBody A c s)
      (Sum.elim (apE σ) (apOut σ)) (Ka + (KO k b₀ m : ℝ≥0∞)) e := by
    rintro ⟨j, u⟩ hu
    simp only [Inv] at hu
    have hlaw : ∀ G : (Fin (7 + ab) → ℕ) → ℝ≥0∞, ∑' τ, (apx.den k b₀ (apE σ (j, u))).dist τ * G τ =
        G (apA σ A j u) := fun G => by rw [(hapx j u hu).1 G, tsum_unit, dist_work, one_mul]
    refine ⟨fun G => ?_, ?_⟩
    · rw [tsum_bind]
      simp_rw [tsum_work, tsum_rpure]
      rw [apRound_law k b₀ apx σ A j u hlaw G]
      rw [show (∑' z, (approxBody A c (j, u)).dist z * G (Sum.elim (apE σ) (apOut σ) z)) =
        ∑' z, apD A c (j, u) z * (fun z => G (Sum.elim (apE σ) (apOut σ) z)) z from rfl, tsum_apD]
      split_ifs <;> rfl
    -- cost
    set M := c + j + 2 with hMdef
    have hround := apRound_cost k b₀ apx σ A j u hu M (by omega) ((hAsz j).trans (by omega)) hlaw
    rw [← hm] at hround
    set B := max (max b₀ m) (4 * M + 8) with hB
    have hapxc := (hapx j u hu).2
    rw [cost_work] at hapxc
    -- the tests after the round
    have hsj : Nat.size (j + 1) ≤ M := (size_lt_pow (Nat.lt_two_pow_self)).trans (by omega)
    have hs1 : Nat.size 1 ≤ M := by rw [Nat.size_one]; omega
    have hs0 : Nat.size 0 ≤ M := by rw [Nat.size_zero]; exact Nat.zero_le _
    have hT : ∀ τ, (τ = apOut σ true ∨ τ = apOut σ false ∨ τ = apE σ (j + 1, 2 * u) ∨
        τ = apE σ (j + 1, 2 * u + 1)) → (condC k b₀ cnd τ : ℝ≥0∞) ≤ ((5 * opc k B : ℕ) : ℝ≥0∞) := by
      intro τ hτ
      have key : ∃ r : Fin 7 → ℕ, τ = Fin.append r σ ∧ ∀ i, Nat.size (r i) ≤ M := by
        rcases hτ with rfl | rfl | rfl | rfl
        · exact ⟨_, rfl, size_cr_le 0 0 0 1 0 0 0 M hs0 hs0 hs0 (by simpa using hs1) hs0 hs0 hs0⟩
        · exact ⟨_, rfl, size_cr_le 0 0 0 0 0 0 0 M hs0 hs0 hs0 (by simpa using hs0) hs0 hs0 hs0⟩
        · exact ⟨_, rfl, size_cr_le (j + 1) (2 * u) 1 0 0 0 0 M hsj
            ((size_lt_pow (show 2 * u < 2 ^ (j + 1) by rw [pow_succ]; omega)).trans (by omega)) hs1 hs0 hs0 hs0 hs0⟩
        · exact ⟨_, rfl, size_cr_le (j + 1) (2 * u + 1) 1 0 0 0 0 M hsj
            ((size_lt_pow (show 2 * u + 1 < 2 ^ (j + 1) by rw [pow_succ]; omega)).trans (by omega)) hs1 hs0 hs0
            hs0 hs0⟩
      obtain ⟨r, rfl, hr⟩ := key
      have h1 := hvar r M hr
      rw [← hB] at h1
      have h2 : condC k b₀ cnd (Fin.append r σ) ≤ 5 * opc k B := (Nat.le_add_right _ _).trans h1
      exact_mod_cast h2
    have htest : ∑' τ, ((apRound apx).den k b₀ (apE σ (j, u))).dist τ * (condC k b₀ cnd τ : ℝ≥0∞) ≤
        ((5 * opc k B : ℕ) : ℝ≥0∞) := by
      rw [apRound_law k b₀ apx σ A j u hlaw]
      split_ifs
      · exact hT _ (Or.inl rfl)
      · exact hT _ (Or.inr (Or.inl rfl))
      · calc 2⁻¹ * (condC k b₀ cnd (apE σ (j + 1, 2 * u)) : ℝ≥0∞) +
              2⁻¹ * (condC k b₀ cnd (apE σ (j + 1, 2 * u + 1)) : ℝ≥0∞)
            ≤ 2⁻¹ * ((5 * opc k B : ℕ) : ℝ≥0∞) + 2⁻¹ * ((5 * opc k B : ℕ) : ℝ≥0∞) := by
              gcongr 2⁻¹ * ?_ + 2⁻¹ * ?_
              · exact hT _ (Or.inr (Or.inr (Or.inl rfl)))
              · exact hT _ (Or.inr (Or.inr (Or.inr rfl)))
          _ = _ := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    rw [cost_bind]
    simp only [cost_work_pure]
    have hov := apOv_le k b₀ m M
    rw [← hB] at hov
    have hop := opc_le_KR k (max b₀ m) (4 * M + 8)
    rw [show 4 * M + 8 + 1 = 4 * M + 9 by ring, ← hB] at hop
    have hp := hpay j
    have hfin : apOv k B + 5 * opc k B ≤ KO k b₀ m * (c * (c + j + 1) ^ e) := by
      unfold KO
      calc apOv k B + 5 * opc k B ≤ 202 * (KR k (max b₀ m) * (4 * M + 9) ^ 53) +
            5 * (KR k (max b₀ m) * (4 * M + 9) ^ 53) := by gcongr
        _ ≤ 210 * (17 ^ 53 * KR k (max b₀ m) * (c * (c + j + 1) ^ e)) := by
            rw [hMdef] at *
            generalize KR k (max b₀ m) * (4 * (c + j + 2) + 9) ^ 53 = P at hp ⊢
            generalize 17 ^ 53 * KR k (max b₀ m) * (c * (c + j + 1) ^ e) = Q at hp ⊢
            omega
        _ = 210 * 17 ^ 53 * KR k (max b₀ m) * (c * (c + j + 1) ^ e) := by ring
    have hWj := hW (j, u)
    simp only at hWj
    calc ((apRound apx).den k b₀ (apE σ (j, u))).cost 0 +
          ∑' τ, ((apRound apx).den k b₀ (apE σ (j, u))).dist τ * (condC k b₀ cnd τ : ℝ≥0∞)
        ≤ ((apx.den k b₀ (apE σ (j, u))).cost 0 + (apOv k B : ℝ≥0∞)) + ((5 * opc k B : ℕ) : ℝ≥0∞) :=
          add_le_add hround htest
      _ ≤ Ka * (((c * (c + j + 1) ^ e : ℕ) : ℝ≥0∞) + 1) +
            (KO k b₀ m : ℝ≥0∞) * ((c * (c + j + 1) ^ e : ℕ) : ℝ≥0∞) := by
          rw [add_assoc]
          refine add_le_add ?_ ?_
          · exact hapxc
          · rw [← Nat.cast_mul, ← Nat.cast_add]; exact_mod_cast hfin
      _ ≤ (Ka + (KO k b₀ m : ℝ≥0∞)) * ((approxBody A c (j, u)).cost e + 1) := by
          rw [add_mul]
          gcongr
          exact hWj.trans le_self_add
  -- the loop's overheads
  have hs0 : ∀ M, Nat.size 0 ≤ M := fun M => by rw [Nat.size_zero]; exact Nat.zero_le _
  have hov : ∀ s, Inv s → (2 * opc k (bitsE b₀ cnd (apE σ s)) : ℝ≥0∞) ≤
      (KO k b₀ m : ℝ≥0∞) * ((approxBody A c s).cost e + 1) := by
    rintro ⟨j, u⟩ hu
    simp only [Inv] at hu
    have hr := size_cr_le j u 1 0 0 0 0 (c + j + 2) ((size_lt_pow Nat.lt_two_pow_self).trans (by omega))
      ((size_lt_pow hu).trans (by omega)) (by rw [Nat.size_one]; omega) (hs0 _) (hs0 _) (hs0 _) (hs0 _)
    have h1 := hvar _ _ hr
    have h2 := opc_le_KR k (max b₀ m) (4 * (c + j + 2) + 8)
    rw [show 4 * (c + j + 2) + 8 + 1 = 4 * (c + j + 2) + 9 by ring] at h2
    have h3 := hpay j
    have h4 : 2 * opc k (bitsE b₀ cnd (apE σ (j, u))) ≤ KO k b₀ m * (c * (c + j + 1) ^ e) := by
      unfold KO
      have : 2 * opc k (bitsE b₀ cnd (apE σ (j, u))) ≤ 5 * opc k (max (max b₀ m) (4 * (c + j + 2) + 8)) :=
        (Nat.le_add_left _ _).trans h1
      calc 2 * opc k (bitsE b₀ cnd (apE σ (j, u))) ≤ 210 * (17 ^ 53 * KR k (max b₀ m) * (c * (c + j + 1) ^ e)) := by
            generalize opc k (max (max b₀ m) (4 * (c + j + 2) + 8)) = O at this h2
            generalize KR k (max b₀ m) * (4 * (c + j + 2) + 9) ^ 53 = P at h2 h3
            generalize 17 ^ 53 * KR k (max b₀ m) * (c * (c + j + 1) ^ e) = Q at h3 ⊢
            omega
        _ = _ := by ring
    calc (2 * opc k (bitsE b₀ cnd (apE σ (j, u))) : ℝ≥0∞)
        = ((2 * opc k (bitsE b₀ cnd (apE σ (j, u))) : ℕ) : ℝ≥0∞) := by push_cast; ring
      _ ≤ ((KO k b₀ m * (c * (c + j + 1) ^ e) : ℕ) : ℝ≥0∞) := by exact_mod_cast h4
      _ = (KO k b₀ m : ℝ≥0∞) * ((c * (c + j + 1) ^ e : ℕ) : ℝ≥0∞) := by rw [Nat.cast_mul]
      _ ≤ _ := by gcongr; exact (hW (j, u)).trans le_self_add
  have hovOut : ∀ b, (2 * opc k (bitsE b₀ cnd (apOut σ b)) : ℝ≥0∞) ≤
      ((2 * opc k (max (max b₀ m) 2) : ℕ) : ℝ≥0∞) := by
    intro b
    have hr := size_cr_le 0 0 0 b.toNat 0 0 0 1 (hs0 _) (hs0 _) (hs0 _) (by cases b <;> simp) (hs0 _) (hs0 _) (hs0 _)
    have hm' := msz_append_cr _ σ 1 hr
    have h : bitsE b₀ cnd (apOut σ b) ≤ max (max b₀ m) 2 := by
      simp only [bitsE, cnd, LE.mb, apOut]; omega
    have := Nat.mul_le_mul_left 2 (opc_mono' (k := k) h)
    calc (2 * opc k (bitsE b₀ cnd (apOut σ b)) : ℝ≥0∞) = ((2 * opc k (bitsE b₀ cnd (apOut σ b)) : ℕ) : ℝ≥0∞) := by
          push_cast; ring
      _ ≤ _ := by exact_mod_cast this
  have hcost : ∀ s, 1 ≤ (approxBody A c s).cost e := fun s => by
    refine le_trans ?_ (hW s)
    exact_mod_cast Nat.mul_le_mul hc (Nat.one_le_pow _ _ (by omega))
  have hiter := RS.impl_loop_inv (e := e) k b₀ cnd (apRound apx) (approxBody A c) Inv hpres (apE σ) (apOut σ) dE hdE
    dOut hdOut hcE hcOut _ _ _ hstep hov hovOut (fun s _ => hcost s) (0, 0) (by simp [Inv])
  have hstart : ∀ G : (Fin (7 + ab) → ℕ) → ℝ≥0∞,
      ∑' τ, ((detA apStart).den k b₀ (Fin.append (cr 0 0 0 0 0 0 0) σ)).dist τ * G τ = G (apE σ (0, 0)) :=
    fun G => by rw [law_detA, exec_apStart]; rfl
  refine ⟨fun G => ?_, ?_⟩
  · rw [apxCoinRS, law_seq', hstart, RS.den, tsum_work, hiter.1 G]; rfl
  rw [apxCoinRS, cost_seq_eq, hstart (fun τ => (RS.den k b₀ _ τ).cost 0), RS.den, Rand.cost_bind_work]
  simp only [pow_zero, mul_one]
  have hr0 := size_cr_le 0 0 0 0 0 0 0 1 (hs0 _) (hs0 _) (hs0 _) (hs0 _) (hs0 _) (hs0 _) (hs0 _)
  have hr1 := size_cr_le 0 0 1 0 0 0 0 1 (hs0 _) (hs0 _) (by rw [Nat.size_one]) (hs0 _) (hs0 _) (hs0 _) (hs0 _)
  have hst : ((detA apStart).den k b₀ (Fin.append (cr 0 0 0 0 0 0 0) σ)).cost 0 ≤
      ((30 * opc k (max (max b₀ m) 12) : ℕ) : ℝ≥0∞) := by
    refine (cost_detA_le k b₀ apStart (apProgs_straight 0).2.2.2 _ σ 1 30 12 hr0 (apProgs_steps 0 _).2.2.2
      ((apProgs_bm 0 1 (by simp)).2.2.2)).trans ?_
    rw [← hm]
    exact_mod_cast Nat.mul_le_mul_left 30 (opc_mono' (by omega))
  have hcd : (condC k b₀ cnd (apE σ (0, 0)) : ℝ≥0∞) ≤ ((5 * opc k (max (max b₀ m) 12) : ℕ) : ℝ≥0∞) := by
    have h := hvar _ 1 hr1
    exact_mod_cast (Nat.le_add_right _ _).trans h
  have hl := hiter.2
  change ((Rand.iter (apE σ (0, 0)) (loopBodyD k b₀ cnd ((apRound apx).den k b₀))).cost 0 ≤ _) at hl
  unfold KAp
  rw [show (approxCoin A c) = Rand.iter (0, 0) (approxBody A c) from rfl]
  generalize (Rand.iter ((0 : ℕ), (0 : ℕ)) (approxBody A c)).cost e = T at hl ⊢
  generalize (KO k b₀ m : ℝ≥0∞) = Q at hl ⊢
  generalize ((2 * opc k (max (max b₀ m) 2) : ℕ) : ℝ≥0∞) = R at hl ⊢
  generalize opc k (max (max b₀ m) 12) = O at hst hcd ⊢
  calc ((detA apStart).den k b₀ (Fin.append (cr 0 0 0 0 0 0 0) σ)).cost 0 +
        ((condC k b₀ (LE.var (vA ab 2)) (apE σ (0, 0)) : ℕ) +
          (Rand.iter (apE σ (0, 0)) (loopBodyD k b₀ (LE.var (vA ab 2)) ((apRound apx).den k b₀))).cost 0)
      ≤ ((30 * O : ℕ) : ℝ≥0∞) + (((5 * O : ℕ) : ℝ≥0∞) + 2 * (Ka + Q + Q + R) * (T + 1)) := by
        gcongr
    _ ≤ ((40 * O : ℕ) : ℝ≥0∞) * (T + 1) + 2 * (Ka + Q + Q + R) * (T + 1) := by
        rw [← add_assoc, ← Nat.cast_add]
        gcongr
        calc ((30 * O + 5 * O : ℕ) : ℝ≥0∞) ≤ ((40 * O : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega)
          _ = ((40 * O : ℕ) : ℝ≥0∞) * 1 := (mul_one _).symm
          _ ≤ ((40 * O : ℕ) : ℝ≥0∞) * (T + 1) := by gcongr; exact le_add_self
    _ = (2 * (Ka + 2 * Q + R) + ((40 * O : ℕ) : ℝ≥0∞)) * (T + 1) := by ring

/-- **The machine coin implements `realCoin x c`**, given approximations `A j` within `1` of `2^j x`. -/
theorem apxCoinRS_realCoin (k b₀ : ℕ) (apx : RS (7 + ab)) (σ : Fin ab → ℕ) (x : ℝ) (A : ℕ → ℤ) (c : ℕ)
    (hc : 1 ≤ c) (Ka : ℝ≥0∞) {e : ℕ} (he : 53 ≤ e) (hA : ∀ j, |(A j : ℝ) - 2 ^ j * x| ≤ 1)
    (hAsz : ∀ j, Nat.size (A j).natAbs ≤ c + j + 1)
    (hapx : ∀ j u, u < 2 ^ j →
      Impl (apx.den k b₀ (apE σ (j, u))) (Rand.work c (c + j)) (fun _ => apA σ A j u) Ka e) :
    Impl ((apxCoinRS apx).den k b₀ (Fin.append (cr 0 0 0 0 0 0 0) σ)) (realCoin x c) (apOut σ)
      (KAp Ka k b₀ (msz σ) * (8 * (∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j * (((j + 1 : ℕ) : ℝ≥0∞) ^ e)) + 1)) e :=
  Impl.trans_law (apxCoinRS_impl k b₀ apx σ A c hc Ka he hAsz hapx) (approxCoin_dist_eq A c x hA)
    (approxCoin_cost_le_realCoin A c e x)

end Comp
end
end RM
end RegularSampling
