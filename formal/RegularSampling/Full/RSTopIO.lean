/-
  M5, top level: input parsing and output.

  `parseRS` reads `n` (the trailing ones of the input number) and `d` (the ones after the first zero) by halving the
  input until it is zero, then sets the complement flag `c = [n ≤ 2d]`, replaces `d` by `n − 1 − d` when `c = 1`, and
  sets the outer flag: it ends in the sampler's start state (`parse_pt`). `finishL` complements the output when
  `c = 1`, as `encA J − o` with `J` the off-diagonal matrix (`finish_exec`).
-/
import RegularSampling.Full.RSTop
import RegularSampling.Machine.RM.VMNat
import RegularSampling.Machine.RM.NBridge

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

variable (w : ℕ)

theorem topSt_update (h : Fin 14 → ℕ) (i : Fin 14) (x : ℕ) :
    Function.update (topSt w h) (tR w i) x = topSt w (Function.update h i x) := by
  simp only [topSt, tR]; rw [update_append_castAdd]

/-! ### Parsing -/

/-- The parse loop's state: counts `a, b`, the remaining input `Y`, the phase `ph`. -/
def pS (a b Y ph : ℕ) : Fin (14 + w) → ℕ := topSt w (topR a b 0 0 Y 0 0 0 0 ph 0 0 0 0)

/-- One parse step: read the low bit, halve; count it as part of `n` (phase 0) or `d` (phase 1); a zero in phase 0
switches to phase 1. -/
def parseStep : LS (14 + w) :=
  .seq (.assign (tR w 8) (.bin .mod (.var (tR w 4)) (.const 2)))
  (.seq (.assign (tR w 4) (.bin .div (.var (tR w 4)) (.const 2)))
  (.seq (.ite (.var (tR w 9)) (.assign (tR w 1) (.bin .add (.var (tR w 1)) (.var (tR w 8))))
      (.ite (.var (tR w 8)) (.assign (tR w 0) (.bin .add (.var (tR w 0)) (.const 1))) (.assign (tR w 9) (.const 1))))
   (.assign (tR w 8) (.const 0))))

theorem exec_parseStep (a b Y ph : ℕ) : (parseStep w).exec (pS w a b Y ph) =
    if ph ≠ 0 then pS w a (b + Y % 2) (Y / 2) ph
    else if Y % 2 ≠ 0 then pS w (a + 1) b (Y / 2) 0 else pS w a b (Y / 2) 1 := by
  simp only [parseStep, LS.exec, LE.eval, BOp.f, pS, topSt_tR, topSt_update, topR_4, topR_u8, topR_u4, topR_8,
    topR_9]
  by_cases hph : ph = 0
  · subst hph
    simp only [ne_eq, not_true_eq_false, if_false]
    by_cases hY : Y % 2 = 0
    · simp only [hY, not_true_eq_false, if_false, topR_u9, topR_u8, topSt_update]
    · simp only [hY, not_false_eq_true, if_true, topR_0, topR_u0, topR_u8, topSt_update]
  · simp only [ne_eq, hph, not_false_eq_true, if_true, topR_1, topR_u1, topR_u8, topSt_update]

/-- The parse loop. -/
def parseLoop : RS (14 + w) := .loop (.var (tR w 4)) (.det (parseStep w))

theorem parse_phase1 (k : ℕ) (G : (Fin (14 + w) → ℕ) → ℝ≥0∞) : ∀ (j a b : ℕ),
    ∑' y, (Rand.iter (pS w a b (2 ^ j - 1) 1) (loopBodyD k 0 (.var (tR w 4)) ((RS.det (parseStep w)).den k 0))).dist y
      * G y = G (pS w a (b + j) 0 1) := by
  intro j
  induction j with
  | zero =>
    intro a b
    rw [tsum_loopIter, if_neg (by simp [LE.eval, pS, topSt_tR])]
    simp
  | succ j ih =>
    intro a b
    have hP : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have e1 : (2 ^ (j + 1) - 1) % 2 = 1 := by rw [pow_succ]; omega
    have e2 : (2 ^ (j + 1) - 1) / 2 = 2 ^ j - 1 := by rw [pow_succ]; omega
    rw [tsum_loopIter, if_pos (by simp only [LE.eval, pS, topSt_tR, topR_4]; rw [pow_succ]; omega), RS.den,
      tsum_work, tsum_rpure, exec_parseStep, if_pos one_ne_zero, e1, e2, ih]
    congr 2; ring

theorem parse_phase0 (k : ℕ) (G : (Fin (14 + w) → ℕ) → ℝ≥0∞) (dd : ℕ) : ∀ (j a b : ℕ),
    ∑' y, (Rand.iter (pS w a b (2 ^ j - 1 + 2 ^ (j + 1) * (2 ^ dd - 1)) 0)
      (loopBodyD k 0 (.var (tR w 4)) ((RS.det (parseStep w)).den k 0))).dist y * G y =
      G (pS w (a + j) (b + dd) 0 (if dd = 0 then 0 else 1)) := by
  intro j
  induction j with
  | zero =>
    intro a b
    rcases Nat.eq_zero_or_pos dd with h0 | h0
    · subst h0
      rw [tsum_loopIter, if_neg (by simp [LE.eval, pS, topSt_tR])]
      simp
    · have hP : 2 ≤ 2 ^ dd := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ dd := Nat.pow_le_pow_right (by norm_num) h0
      have e1 : (2 ^ 0 - 1 + 2 ^ (0 + 1) * (2 ^ dd - 1)) % 2 = 0 := by simp only [pow_zero, zero_add, pow_one]; omega
      have e2 : (2 ^ 0 - 1 + 2 ^ (0 + 1) * (2 ^ dd - 1)) / 2 = 2 ^ dd - 1 := by simp only [pow_zero, zero_add, pow_one]; omega
      rw [tsum_loopIter, if_pos (by simp only [LE.eval, pS, topSt_tR, topR_4]; simp; omega), RS.den,
        tsum_work, tsum_rpure, exec_parseStep, if_neg (by simp), e1, if_neg (by simp), e2, parse_phase1,
        if_neg (by omega)]
      simp
  | succ j ih =>
    intro a b
    have hP : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 ^ j * (2 ^ dd - 1) := ⟨_, rfl⟩
    have h1 : 2 ^ (j + 1 + 1) * (2 ^ dd - 1) = 4 * Q := by rw [hQ, pow_succ, pow_succ]; ring
    have h2 : 2 ^ (j + 1) * (2 ^ dd - 1) = 2 * Q := by rw [hQ, pow_succ]; ring
    have h3 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    have e1 : (2 ^ (j + 1) - 1 + 2 ^ (j + 1 + 1) * (2 ^ dd - 1)) % 2 = 1 := by rw [h1, h3]; omega
    have e2 : (2 ^ (j + 1) - 1 + 2 ^ (j + 1 + 1) * (2 ^ dd - 1)) / 2 = 2 ^ j - 1 + 2 ^ (j + 1) * (2 ^ dd - 1) := by
      rw [h1, h2, h3]; omega
    rw [tsum_loopIter, if_pos (by simp only [LE.eval, pS, topSt_tR, topR_4]; rw [h1, h3]; omega), RS.den,
      tsum_work, tsum_rpure, exec_parseStep, if_neg (by simp), e1, if_pos one_ne_zero, e2, ih]
    congr 2; ring

theorem bitsVal_replicate_true (k : ℕ) : bitsVal (List.replicate k true) = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, bitsVal, ih, if_pos rfl, pow_succ]
    have := Nat.one_le_two_pow (n := k)
    omega

theorem bitsVal_inputCode (n d : ℕ) : bitsVal (inputCode n d) = 2 ^ n - 1 + 2 ^ (n + 1) * (2 ^ d - 1) := by
  rw [inputCode, bitsVal_append, List.length_replicate, bitsVal_replicate_true, bitsVal, bitsVal_replicate_true,
    if_neg (by simp), pow_succ]
  ring

/-- **The parse loop** reads `n` and `d`. -/
theorem parseLoop_law (k n d : ℕ) (G : (Fin (14 + w) → ℕ) → ℝ≥0∞) :
    ∑' y, ((parseLoop w).den k 0 (pS w 0 0 (bitsVal (inputCode n d)) 0)).dist y * G y =
      G (pS w n d 0 (if d = 0 then 0 else 1)) := by
  rw [parseLoop, RS.den, tsum_work, bitsVal_inputCode, parse_phase0]
  simp

theorem parseStep_straight : (parseStep w).Straight := by simp [parseStep, LS.Straight]

theorem parseStep_steps (σ : Fin (14 + w) → ℕ) : (parseStep w).steps σ ≤ 40 := by
  simp only [parseStep, LS.steps, LE.steps]
  split_ifs <;> omega

theorem parseStep_bm (M : ℕ) (hM : 2 ≤ M) : (parseStep w).bm M ≤ M + 3 := by
  have h2 : Nat.size 2 = 2 := by decide
  simp only [parseStep, LS.bm, LS.bv, LE.bm, LE.bb, BOp.bb, h2, Nat.size_one, Nat.size_zero]
  omega

theorem size_le_self' (x : ℕ) : Nat.size x ≤ x := Nat.size_le.2 Nat.lt_two_pow_self

/-- **The parse loop's cost.** -/
theorem parseLoop_cost (k X : ℕ) :
    ((parseLoop w).den k 0 (pS w 0 0 X 0)).cost 0 ≤ (((Nat.size X + 2) * (45 * opc k (Nat.size X + 5)) : ℕ) : ℝ≥0∞) := by
  set L := Nat.size X with hL
  set B := L + 5 with hB
  let I : (Fin (14 + w) → ℕ) → Prop := fun σ => ∃ a b Y ph, σ = pS w a b Y ph ∧ a + b + Nat.size Y ≤ L ∧ ph ≤ 1
  have hsz : ∀ σ, I σ → ∀ j, Nat.size (σ j) ≤ L + 1 := by
    rintro σ ⟨a, b, Y, ph, rfl, hab, hph⟩
    refine size_topSt_le w _ _ (size_topR_le ?_ ?_ (size_zero_le _) (size_zero_le _) ?_ (size_zero_le _)
      (size_zero_le _) (size_zero_le _) (size_zero_le _) ?_ (size_zero_le _) (size_zero_le _) (size_zero_le _)
      (size_zero_le _))
    · have := size_le_self' a; omega
    · have := size_le_self' b; omega
    · omega
    · exact size_one_le _ _ hph
  have hE : ∀ σ, I σ → bitsE 0 (.var (tR w 4) : RM.LE (14 + w)) σ ≤ B := by
    intro σ hσ
    have := msz_le_of _ _ (hsz σ hσ)
    have h0 : (LE.var (tR w 4) : RM.LE (14 + w)).mb σ = 0 := rfl
    unfold bitsE; omega
  have hcond : ∀ σ, I σ → (condC k 0 (.var (tR w 4) : RM.LE (14 + w)) σ : ℝ≥0∞) ≤ 3 * opc k B := by
    intro σ hσ
    unfold condC
    have h1 : (LE.var (tR w 4) : RM.LE (14 + w)).steps = 1 := rfl
    rw [h1]
    exact_mod_cast Nat.mul_le_mul_left 3 (opc_mono' (hE σ hσ))
  have hdet : ∀ σ, I σ → ((RS.det (parseStep w)).den k 0 σ).cost 0 ≤ (40 * opc k B : ℕ) := by
    intro σ hσ
    rw [RS.cost_det]
    have h1 := bitsS_le_of_straight (b₀ := 0) (M := L + 2) (parseStep w) (parseStep_straight w) σ
      (fun j => (hsz σ hσ j).trans (Nat.le_succ _))
    have h2 := parseStep_bm w (L + 2) (by omega)
    have h3 := parseStep_steps w σ
    exact_mod_cast Nat.mul_le_mul h3 (opc_mono' (by omega))
  have hstepI : ∀ σ, I σ → (LE.var (tR w 4) : RM.LE (14 + w)).eval σ ≠ 0 → ∀ σ',
      ((RS.det (parseStep w)).den k 0 σ).dist σ' ≠ 0 →
      I σ' ∧ Nat.size (σ' (tR w 4)) < Nat.size (σ (tR w 4)) := by
    rintro σ ⟨a, b, Y, ph, rfl, hab, hph⟩ hc σ' hσ'
    have hY0 : Y ≠ 0 := by simpa [LE.eval, pS, topSt_tR] using hc
    rw [RS.dist_det _ _ _ _ _ hσ', exec_parseStep]
    have hh := size_half hY0
    have hm : Y % 2 ≤ 1 := Nat.lt_succ_iff.1 (Nat.mod_lt _ two_pos)
    split_ifs with h1 h2
    · refine ⟨⟨a, b + Y % 2, Y / 2, ph, rfl, by omega, hph⟩, ?_⟩
      simp only [pS, topSt_tR, topR_4]; omega
    · refine ⟨⟨a + 1, b, Y / 2, 0, rfl, by omega, by omega⟩, ?_⟩
      simp only [pS, topSt_tR, topR_4]; omega
    · refine ⟨⟨a, b, Y / 2, 1, rfl, by omega, le_rfl⟩, ?_⟩
      simp only [pS, topSt_tR, topR_4]; omega
  have hI0 : I (pS w 0 0 X 0) := ⟨0, 0, X, 0, rfl, by omega, by omega⟩
  have hiter := RS.cost_iter_le k 0 (.var (tR w 4)) (.det (parseStep w)) I (fun σ => Nat.size (σ (tR w 4)))
    (45 * opc k B)
    (fun σ hσ hc => by
      have h2 : ((2 * opc k (bitsE 0 (.var (tR w 4) : RM.LE (14 + w)) σ) : ℕ) : ℝ≥0∞) ≤ 2 * opc k B := by
        exact_mod_cast Nat.mul_le_mul_left 2 (opc_mono' (hE σ hσ))
      have hs : ∑' σ', ((RS.det (parseStep w)).den k 0 σ).dist σ' *
          (condC k 0 (.var (tR w 4)) σ' : ℝ≥0∞) ≤ 3 * opc k B :=
        tsum_le_of_supp' _ _ _ fun σ' hσ' => hcond σ' (hstepI σ hσ hc σ' hσ').1
      calc ((2 * opc k (bitsE 0 (.var (tR w 4) : RM.LE (14 + w)) σ) : ℕ) : ℝ≥0∞) +
            ((RS.det (parseStep w)).den k 0 σ).cost 0 +
            ∑' σ', ((RS.det (parseStep w)).den k 0 σ).dist σ' * (condC k 0 (.var (tR w 4)) σ' : ℝ≥0∞)
          ≤ 2 * opc k B + ((40 * opc k B : ℕ) : ℝ≥0∞) + 3 * opc k B := add_le_add (add_le_add h2 (hdet σ hσ)) hs
        _ = 45 * opc k B := by push_cast; ring)
    (fun σ hσ _ => by
      have := Nat.mul_le_mul_left 2 (opc_mono' (k := k) (hE σ hσ))
      exact_mod_cast (by omega : 2 * opc k (bitsE 0 (.var (tR w 4) : RM.LE (14 + w)) σ) ≤ 45 * opc k B))
    (fun σ hσ hc σ' hσ' => hstepI σ hσ hc σ' hσ')
    (pS w 0 0 X 0) hI0
  show (RS.den k 0 (.loop (.var (tR w 4)) (.det (parseStep w))) (pS w 0 0 X 0)).cost 0 ≤ _
  rw [RS.den, cost_bind, cost_work, tsum_unit, dist_work, one_mul]
  simp only [zero_add, one_pow, mul_one, pow_zero]
  calc ((condC k 0 (.var (tR w 4) : RM.LE (14 + w)) (pS w 0 0 X 0) : ℕ) : ℝ≥0∞) +
        (Rand.iter (pS w 0 0 X 0) (loopBodyD k 0 (.var (tR w 4)) ((RS.det (parseStep w)).den k 0))).cost 0
      ≤ 3 * opc k B + ((Nat.size (pS w 0 0 X 0 (tR w 4)) : ℕ) + 1) * (45 * opc k B) :=
        add_le_add (hcond _ hI0) hiter
    _ ≤ 45 * opc k B + (L + 1) * (45 * opc k B) := by
        gcongr
        · norm_num
        · simp [pS, topSt_tR, hL]
    _ = (((L + 2) * (45 * opc k B) : ℕ) : ℝ≥0∞) := by push_cast; ring

/-- After the loop: the complement flag `c = [n ≤ 2d]`, then `d := n − 1 − d` if `c`, the outer flag, clear. -/
def parseFin : LS (14 + w) :=
  .seq (.assign (tR w 7) (.bin .lt (.var (tR w 0)) (.bin .add (.bin .mul (.const 2) (.var (tR w 1))) (.const 1))))
  (.seq (.ite (.var (tR w 7)) (.assign (tR w 1) (.bin .sub (.bin .sub (.var (tR w 0)) (.const 1)) (.var (tR w 1))))
    .skip)
  (.seq (.assign (tR w 6) (.const 1)) (.assign (tR w 9) (.const 0))))

/-- The effective degree and the complement flag. -/
def dEff (n d : ℕ) : ℕ := if n ≤ 2 * d then n - 1 - d else d
def cFlag (n d : ℕ) : ℕ := if n ≤ 2 * d then 1 else 0

theorem exec_parseFin (n d ph : ℕ) :
    (parseFin w).exec (pS w n d 0 ph) = exitSt w n (dEff n d) (cFlag n d) none := by
  simp only [parseFin, LS.exec, LE.eval, BOp.f, pS, topSt_tR, topSt_update, topR_0, topR_1, topR_7, topR_u7,
    topR_u1, topR_u6, topR_u9, exitSt, dEff, cFlag]
  by_cases h : n ≤ 2 * d
  · have h' : n < 2 * d + 1 := by omega
    simp [h, h', topSt_update]
  · have h' : ¬ n < 2 * d + 1 := by omega
    simp [h, h', topSt_update]

theorem parseFin_straight : (parseFin w).Straight := by simp [parseFin, LS.Straight]

theorem parseFin_steps (σ : Fin (14 + w) → ℕ) : (parseFin w).steps σ ≤ 40 := by
  simp only [parseFin, LS.steps, LE.steps]
  split_ifs <;> omega

theorem parseFin_bm (M : ℕ) (hM : 2 ≤ M) : (parseFin w).bm M ≤ M + 4 := by
  have h2 : Nat.size 2 = 2 := by decide
  simp only [parseFin, LS.bm, LS.bv, LE.bm, LE.bb, BOp.bb, h2, Nat.size_one, Nat.size_zero]
  omega

/-- The parsing program. -/
def parseRS : RS (14 + w) := .seq (parseLoop w) (.det (parseFin w))

theorem initVars_eq (X : ℕ) : initVars (tR w 4) X = pS w 0 0 X 0 := by
  unfold initVars pS
  rw [show (0 : Fin (14 + w) → ℕ) = topSt w (topR 0 0 0 0 0 0 0 0 0 0 0 0 0 0) by
    funext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [topSt, Fin.append_left]; fin_cases i <;> rfl
    · simp [topSt], topSt_update, topR_u4]

theorem size_inputCode_le (n d : ℕ) : Nat.size (bitsVal (inputCode n d)) ≤ n + d + 1 := by
  have h := size_bitsVal_le' (inputCode n d)
  have hl : (inputCode n d).length = n + d + 1 := by simp [inputCode]; ring
  omega

/-- **Parsing** (law and cost): from the input, the sampler's start state. -/
theorem parse_law (k n d : ℕ) (G : (Fin (14 + w) → ℕ) → ℝ≥0∞) :
    ∑' y, ((parseRS w).den k 0 (initVars (tR w 4) (bitsVal (inputCode n d)))).dist y * G y =
      G (exitSt w n (dEff n d) (cFlag n d) none) := by
  rw [initVars_eq, parseRS, RS.den, tsum_bind, parseLoop_law, RS.den, tsum_work, tsum_rpure, exec_parseFin]

theorem parse_cost (k n d : ℕ) :
    ((parseRS w).den k 0 (initVars (tR w 4) (bitsVal (inputCode n d)))).cost 0 ≤
      (((n + d + 4) * (45 * opc k (n + d + 7)) : ℕ) : ℝ≥0∞) := by
  set X := bitsVal (inputCode n d) with hX
  have hL := size_inputCode_le n d
  rw [← hX] at hL
  rw [initVars_eq, parseRS, RS.den, cost_bind]
  have h1 := parseLoop_cost w k X
  have hpt := parseLoop_law w k n d
  rw [← hX] at hpt
  rw [hpt (fun σ => ((RS.det (parseFin w)).den k 0 σ).cost 0), RS.cost_det]
  have hsz : ∀ j, Nat.size (pS w n d 0 (if d = 0 then 0 else 1) j) ≤ n + d + 2 := by
    refine size_topSt_le w _ _ (size_topR_le ?_ ?_ (size_zero_le _) (size_zero_le _) (size_zero_le _)
      (size_zero_le _) (size_zero_le _) (size_zero_le _) (size_zero_le _) ?_ (size_zero_le _) (size_zero_le _)
      (size_zero_le _) (size_zero_le _))
    · have := size_le_self' n; omega
    · have := size_le_self' d; omega
    · exact (Nat.size_le_size (show (if d = 0 then 0 else 1) ≤ 1 by split_ifs <;> omega)).trans (by simp)
  have h2 := bitsS_le_of_straight (b₀ := 0) (M := n + d + 2) (parseFin w) (parseFin_straight w) _ hsz
  have h3 := parseFin_bm w (n + d + 2) (by omega)
  have h4 := parseFin_steps w (pS w n d 0 (if d = 0 then 0 else 1))
  have h5 : (parseFin w).steps (pS w n d 0 (if d = 0 then 0 else 1)) *
      opc k (bitsS 0 (parseFin w) (pS w n d 0 (if d = 0 then 0 else 1))) ≤ 40 * opc k (n + d + 7) :=
    Nat.mul_le_mul h4 (opc_mono' (by omega))
  have h6 : (Nat.size X + 2) * (45 * opc k (Nat.size X + 5)) ≤ (n + d + 3) * (45 * opc k (n + d + 7)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (opc_mono' (by omega)))
  calc ((parseLoop w).den k 0 (pS w 0 0 X 0)).cost 0 +
        (((parseFin w).steps (pS w n d 0 (if d = 0 then 0 else 1)) *
          opc k (bitsS 0 (parseFin w) (pS w n d 0 (if d = 0 then 0 else 1))) : ℕ) : ℝ≥0∞)
      ≤ (((n + d + 3) * (45 * opc k (n + d + 7)) : ℕ) : ℝ≥0∞) + ((40 * opc k (n + d + 7) : ℕ) : ℝ≥0∞) :=
        add_le_add (h1.trans (by exact_mod_cast h6)) (by exact_mod_cast h5)
    _ ≤ (((n + d + 4) * (45 * opc k (n + d + 7)) : ℕ) : ℝ≥0∞) := by
        rw [← Nat.cast_add]; exact_mod_cast (by nlinarith)

/-! ### Output: the complement -/

/-- `[t / n ≠ t % n]`: the off-diagonal indicator of position `t`. -/
def offI (n t : ℕ) : ℕ := (decide (t / n < t % n)).toNat + (decide (t % n < t / n)).toNat

/-- The off-diagonal mask up to position `k`. -/
def offD (n k : ℕ) : ℕ := ∑ t ∈ Finset.range k, offI n t * 2 ^ t

/-- One step of the mask loop: `M += [t/n ≠ t%n] · p; p := 2p; t += 1`. -/
def cBody : LS (14 + w) :=
  .seq (.assign (tR w 12) (.bin .add (.bin .lt (.bin .div (.var (tR w 10)) (.var (tR w 0)))
      (.bin .mod (.var (tR w 10)) (.var (tR w 0))))
    (.bin .lt (.bin .mod (.var (tR w 10)) (.var (tR w 0))) (.bin .div (.var (tR w 10)) (.var (tR w 0))))))
  (.seq (.assign (tR w 8) (.bin .add (.var (tR w 8)) (.bin .mul (.var (tR w 12)) (.var (tR w 9)))))
  (.seq (.assign (tR w 9) (.bin .mul (.const 2) (.var (tR w 9))))
  (.seq (.assign (tR w 10) (.bin .add (.var (tR w 10)) (.const 1)))
   (.assign (tR w 12) (.const 0)))))

/-- The mask loop. -/
def cLoop : LS (14 + w) := .rep (.var (tR w 11)) (cBody w)

/-- The complement of the output: `o := mask − o`. -/
def complL : LS (14 + w) :=
  .seq (.assign (tR w 8) (.const 0)) (.seq (.assign (tR w 9) (.const 1)) (.seq (.assign (tR w 10) (.const 0))
  (.seq (.assign (tR w 11) (.bin .mul (.var (tR w 0)) (.var (tR w 0))))
  (.seq (cLoop w)
  (.seq (.assign (tR w 4) (.bin .sub (.var (tR w 8)) (.var (tR w 4))))
  (.seq (.assign (tR w 8) (.const 0)) (.seq (.assign (tR w 9) (.const 0))
  (.seq (.assign (tR w 10) (.const 0)) (.assign (tR w 11) (.const 0))))))))))

/-- **The output phase**: complement when `c ≠ 0`. -/
def finishL : LS (14 + w) := .ite (.var (tR w 7)) (complL w) .skip

/-- The mask loop's state. -/
def cS (n dd o c M p t L : ℕ) : Fin (14 + w) → ℕ := topSt w (topR n dd 0 0 o 0 0 c M p t L 0 0)

theorem exec_cBody (n dd o c M p t L : ℕ) :
    (cBody w).exec (cS w n dd o c M p t L) = cS w n dd o c (M + offI n t * p) (2 * p) (t + 1) L := by
  simp only [cBody, LS.exec, LE.eval, BOp.f, cS, topSt_tR, topSt_update, topR_0, topR_8, topR_9, topR_10, topR_12,
    topR_u8, topR_u9, topR_u10, topR_u12, offI]

theorem iter_cBody (n dd o c L : ℕ) : ∀ k, (cBody w).exec^[k] (cS w n dd o c 0 1 0 L) =
    cS w n dd o c (offD n k) (2 ^ k) k L := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, exec_cBody, offD, offD, Finset.sum_range_succ, pow_succ]
    congr 1; ring

theorem exec_cLoop (n dd o c : ℕ) : (cLoop w).exec (cS w n dd o c 0 1 0 (n * n)) =
    cS w n dd o c (offD n (n * n)) (2 ^ (n * n)) (n * n) (n * n) := by
  rw [cLoop, LSK.exec_rep]
  simp only [LE.eval, cS, topSt_tR, topR_11]
  exact iter_cBody w n dd o c (n * n) (n * n)

theorem exec_complL (n dd o c : ℕ) :
    (complL w).exec (topSt w (topR n dd 0 0 o 0 0 c 0 0 0 0 0 0)) =
      topSt w (topR n dd 0 0 (offD n (n * n) - o) 0 0 c 0 0 0 0 0 0) := by
  simp only [complL, LS.exec, LE.eval, BOp.f, topSt_tR, topSt_update, topR_0, topR_u8, topR_u9, topR_u10, topR_u11]
  rw [show topSt w (topR n dd 0 0 o 0 0 c 0 1 0 (n * n) 0 0) = cS w n dd o c 0 1 0 (n * n) from rfl, exec_cLoop]
  simp only [cS, topSt_tR, topSt_update, topR_8, topR_4, topR_u4, topR_u8, topR_u9, topR_u10, topR_u11]

theorem encA_compl_add {n : ℕ} (H : Fin n → Fin n → Bool) (hH : ∀ i, H i i = false) :
    encA (complAdj H) + encA H = offD n (n * n) := by
  rw [encA, encA, offD, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hlt := Finset.mem_range.1 ht
  rw [dif_pos hlt, dif_pos hlt, ← add_mul]
  congr 1
  simp only [complAdj]
  split_ifs with hij
  · have e : t / n = t % n := Fin.ext_iff.1 hij
    rw [hij, hH]
    simp [offI, e]
  · have e : t / n ≠ t % n := fun e => hij (Fin.ext e)
    rcases lt_or_gt_of_ne e with h | h
    · cases H _ _ <;> simp [offI, h, not_lt.2 h.le]
    · cases H _ _ <;> simp [offI, h, not_lt.2 h.le]

theorem offD_sub_encA {n : ℕ} (H : Fin n → Fin n → Bool) (hH : ∀ i, H i i = false) :
    offD n (n * n) - encA H = encA (complAdj H) := by
  rw [← encA_compl_add H hH]; omega

/-- The output phase on an accepted attempt. -/
theorem exec_finishL (n dd c : ℕ) (H : Fin n → Fin n → Bool) :
    (finishL w).exec (exitSt w n dd c (some H)) =
      if c ≠ 0 then topSt w (topR n dd 0 0 (offD n (n * n) - encA H) 0 0 c 0 0 0 0 0 0) else exitSt w n dd c (some H) := by
  simp only [finishL, exitSt, LS.exec, LE.eval, topSt_tR, topR_7]
  split_ifs
  · exact exec_complL w n dd (encA H) c
  · rfl

/-! ### The output phase's cost -/

theorem cBody_steps (σ : Fin (14 + w) → ℕ) : (cBody w).steps σ = 48 := by
  simp [cBody, LS.steps, LE.steps]

theorem cBody_straight : (cBody w).Straight := by simp [cBody, LS.Straight]

theorem cBody_bm (M : ℕ) (hM : 2 ≤ M) : (cBody w).bm M ≤ 2 * M + 4 := by
  have h2 : Nat.size 2 = 2 := by decide
  simp only [cBody, LS.bm, LS.bv, LE.bm, LE.bb, BOp.bb, h2, Nat.size_one, Nat.size_zero]
  omega

theorem offI_le (n t : ℕ) : offI n t ≤ 1 := by
  unfold offI
  by_cases h : t / n < t % n
  · simp [h, not_lt.2 h.le]
  · by_cases h' : t % n < t / n <;> simp [h, h']

theorem offD_lt (n k : ℕ) : offD n k < 2 ^ k := by
  unfold offD
  calc ∑ t ∈ Finset.range k, offI n t * 2 ^ t ≤ ∑ t ∈ Finset.range k, 2 ^ t :=
        Finset.sum_le_sum fun t _ => by have := offI_le n t; nlinarith [Nat.one_le_two_pow (n := t)]
    _ < 2 ^ k := by
        induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- The mask loop's steps and bits. -/
theorem rep_cBody_cost (n dd o c : ℕ) (hdd : dd ≤ n) (hc : c ≤ 1) (ho : Nat.size o ≤ n * n + 1) :
    (cLoop w).steps (cS w n dd o c 0 1 0 (n * n)) ≤ 3 + n * n * 54 ∧
      (cLoop w).mb (cS w n dd o c 0 1 0 (n * n)) ≤ 2 * (n * n + 2) + 4 := by
  rw [cLoop]
  have hN : (LE.var (tR w 11) : RM.LE (14 + w)).eval (cS w n dd o c 0 1 0 (n * n)) = n * n := by
    simp [LE.eval, cS, topSt_tR]
  constructor
  · have h := LSK.steps_rep_le (.var (tR w 11)) (cBody w) (cS w n dd o c 0 1 0 (n * n)) 48
      (fun j _ => (cBody_steps w _).le)
    rw [hN] at h
    have h1 : (LE.var (tR w 11) : RM.LE (14 + w)).steps = 1 := rfl
    rw [h1] at h
    nlinarith
  · have h := LSK.mb_rep_le (.var (tR w 11)) (cBody w) (cS w n dd o c 0 1 0 (n * n)) (2 * (n * n + 2) + 4)
      (fun j hj => by
        rw [hN] at hj
        rw [iter_cBody]
        have hsz : ∀ r, Nat.size (cS w n dd o c (offD n j) (2 ^ j) j (n * n) r) ≤ n * n + 2 := by
          refine size_topSt_le w _ _ (size_topR_le ?_ ?_ (size_zero_le _) (size_zero_le _) (by omega)
            (size_zero_le _) (size_zero_le _) ?_ ?_ ?_ ?_ ?_ (size_zero_le _) (size_zero_le _))
          · have := size_le_sq (n := n) le_rfl; omega
          · have := size_le_sq hdd; omega
          · exact (Nat.size_le_size hc).trans (by simp)
          · exact (Nat.size_le.2 (offD_lt n j)).trans (by omega)
          · rw [Nat.size_pow]; omega
          · have := size_le_self' j; omega
          · have := size_le_self' (n * n); omega
        exact (LS.size_exec_le (cBody w) (cBody_straight w) _ hsz).2.trans (cBody_bm w _ (by omega)))
    have h0 : (LE.var (tR w 11) : RM.LE (14 + w)).mb (cS w n dd o c 0 1 0 (n * n)) = 0 := rfl
    rw [h0] at h
    omega

/-- **The output phase's cost.** -/
theorem finish_cost (k n dd c : ℕ) (H : Fin n → Fin n → Bool) (hdd : dd ≤ n) (hc : c ≤ 1) :
    ((RS.det (finishL w)).den k 0 (exitSt w n dd c (some H))).cost 0 ≤
      (((54 * (n * n) + 60) * opc k (2 * (n * n) + 10)) : ℕ) := by
  rw [RS.cost_det]
  have hsz := size_exitSt_le w n dd c hdd hc (some H)
  have ho : Nat.size (encA H) ≤ n * n + 1 := size_encA_le H
  obtain ⟨hst, hmb⟩ := rep_cBody_cost w n dd (encA H) c hdd hc ho
  have hex := exec_cLoop w n dd (encA H) c
  have hst' : (finishL w).steps (exitSt w n dd c (some H)) ≤ 54 * (n * n) + 60 := by
    simp only [finishL, complL, LS.steps, LS.exec, LE.steps, LE.eval, BOp.f, exitSt, topSt_tR, topSt_update, topR_7,
      topR_0, topR_u8, topR_u9, topR_u10, topR_u11]
    rw [show topSt w (topR n dd 0 0 (encA H) 0 0 c 0 1 0 (n * n) 0 0) = cS w n dd (encA H) c 0 1 0 (n * n) from rfl]
    split_ifs <;> omega
  have hmb' : (finishL w).mb (exitSt w n dd c (some H)) ≤ 2 * (n * n) + 10 := by
    simp only [finishL, complL, LS.mb, LS.exec, LE.mb, LE.eval, BOp.f, exitSt, topSt_tR, topSt_update, topR_7,
      topR_0, topR_u8, topR_u9, topR_u10, topR_u11, Nat.size_zero, Nat.size_one]
    rw [show topSt w (topR n dd 0 0 (encA H) 0 0 c 0 1 0 (n * n) 0 0) = cS w n dd (encA H) c 0 1 0 (n * n) from rfl,
      hex]
    simp only [cS, topSt_tR, topR_8, topR_4, topSt_update, topR_u4, topR_u8, topR_u9, topR_u10, Nat.size_zero]
    have h1 : Nat.size (n * n) ≤ n * n := size_le_self' _
    have h2 : Nat.size (offD n (n * n) - encA H) ≤ n * n :=
      (Nat.size_le_size (Nat.sub_le _ _)).trans (Nat.size_le.2 (offD_lt n (n * n)))
    have hmb2 : (cLoop w).mb (topSt w (topR n dd 0 0 (encA H) 0 0 c 0 1 0 (n * n) 0 0)) ≤ 2 * (n * n + 2) + 4 := hmb
    split_ifs <;> simp only [max_le_iff] <;> omega
  have hb : bitsS 0 (finishL w) (exitSt w n dd c (some H)) ≤ 2 * (n * n) + 10 := by
    have := msz_le_of _ _ hsz
    unfold bitsS; omega
  exact_mod_cast Nat.mul_le_mul hst' (opc_mono' hb)

end

end FullParams

end RegularSampling
