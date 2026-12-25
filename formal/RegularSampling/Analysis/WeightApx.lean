/-
  Certified numerics: the proposal weights `w_j = e^{β*_j}`.

  With the parameters of `BetaParams`, the integers `aW j = expFix Q (u_j) N` and `bW = expFix Q L_q N` (where `u` is
  the output of the β* algorithm) satisfy `lerr (aW j / bW) (e^{β*_j}) ≤ 2 · 2^{−p}` (`weightApx`).
-/
import RegularSampling.Analysis.BetaParams
import RegularSampling.Analysis.LogErr

namespace RegularSampling.Num

open Finset IM IM.MVAux IM.BetaIter

attribute [local irreducible] bQ bN bX bA bT

/-- The relative error of `expFix` at arguments `x ≤ X`: `N/2^Q + 2·2^{−N}`, once `N ≥ 6X`. -/
theorem expFix_rel (Q z N : ℕ) (X : ℝ) (hx : fx Q z ≤ X) (hN : 6 * X ≤ N) (hN1 : 1 ≤ N) :
    |(expFix Q z N : ℝ) - 2 ^ Q * Real.exp (fx Q z)| ≤
      (N / 2 ^ Q + 2 * (1 / 2) ^ N) * (2 ^ Q * Real.exp (fx Q z)) := by
  have hx0 := fx_nonneg Q z
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h6 : 6 * fx Q z ≤ N := by linarith
  have hfx : fx Q z / (N + 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  refine (expFix_err Q z N hfx).trans ?_
  have hf := pow_div_fact_le (fx Q z) hx0 N h6
  have he := Real.one_le_exp hx0
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have e1 : (N : ℝ) * Real.exp (fx Q z) = N / 2 ^ Q * (2 ^ Q * Real.exp (fx Q z)) := by field_simp
  rw [e1, add_mul]
  refine add_le_add le_rfl ?_
  have h2 : fx Q z ^ N / N.factorial * 2 ≤ 2 * (1 / 2) ^ N * Real.exp (fx Q z) := by
    have := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 2 * (1 / 2) ^ N)
    linarith
  calc 2 ^ Q * (fx Q z ^ N / N.factorial * 2) ≤ 2 ^ Q * (2 * (1 / 2) ^ N * Real.exp (fx Q z)) := by gcongr
    _ = 2 * (1 / 2) ^ N * (2 ^ Q * Real.exp (fx Q z)) := by ring

theorem expFix_pos (Q z N : ℕ) (hN : 1 ≤ N) : 0 < expFix Q z N := by
  unfold expFix
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  rw [sum_range_succ']
  simp [expT]

/-- `lerr` of `expFix` against `2^Q e^x`. -/
theorem expFix_lerr (Q z N : ℕ) (X : ℝ) (hx : fx Q z ≤ X) (hN : 6 * X ≤ N) (hN1 : 1 ≤ N)
    (hsmall : (N : ℝ) / 2 ^ Q + 2 * (1 / 2) ^ N ≤ 1 / 2) :
    lerr (expFix Q z N : ℝ) (2 ^ Q * Real.exp (fx Q z)) ≤ 2 * ((N : ℝ) / 2 ^ Q + 2 * (1 / 2) ^ N) :=
  lerr_le_of_abs_sub (by exact_mod_cast expFix_pos Q z N hN1) (by positivity) (expFix_rel Q z N X hx hN hN1) hsmall

/-- The integer weights. -/
def aW (P : BP) (u : Fin m → ℕ) (j : Fin m) : ℕ := expFix P.Q (u j) P.N
def bW (P : BP) : ℕ := expFix P.Q P.Lq P.N

/-- The budget gives `N/2^Q + 2·2^{−N} ≤ 2^{−p}/8`. -/
theorem bP_small (c₀ m p : ℕ) :
    ((bN c₀ m p : ℕ) : ℝ) / 2 ^ bQ c₀ m p + 2 * (1 / 2) ^ bN c₀ m p ≤ (1 / 2) ^ p / 8 := by
  have hb := bQ_budget c₀ m p
  have h1 : bN c₀ m p * 2 ^ (p + 4) ≤ 2 ^ bQ c₀ m p := by
    refine le_trans ?_ hb
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1r : ((bN c₀ m p : ℕ) : ℝ) * 2 ^ (p + 4) ≤ 2 ^ bQ c₀ m p := by exact_mod_cast h1
  have hQ : (0 : ℝ) < 2 ^ bQ c₀ m p := by positivity
  have hpN : p + 5 ≤ bN c₀ m p := by unfold bN bQ; omega
  have h2 : ((bN c₀ m p : ℕ) : ℝ) / 2 ^ bQ c₀ m p ≤ (1 / 2) ^ p / 16 := by
    rw [div_le_iff₀ hQ]
    have e : (1 / 2 : ℝ) ^ p / 16 * 2 ^ bQ c₀ m p = 2 ^ bQ c₀ m p / 2 ^ (p + 4) := by
      rw [one_div_pow, pow_add]; field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    exact h1r
  have h3 : 2 * (1 / 2 : ℝ) ^ bN c₀ m p ≤ (1 / 2) ^ p / 16 := by
    have : (1 / 2 : ℝ) ^ bN c₀ m p ≤ (1 / 2) ^ (p + 5) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hpN
    rw [pow_add] at this
    norm_num at this ⊢
    linarith
  linarith

/-- **The weights.** -/
theorem weightApx {m : ℕ} {C : ℝ} {y : Fin m → ℕ} (hm : 3 ≤ m) (ht : Tame C y) {c₀ : ℕ} (hC : C + 2 ≤ c₀)
    (p : ℕ) (j : Fin m) :
    lerr ((aW (bP c₀ m p) (iterT (bP c₀ m p) y (bT c₀ m p + 1)) j : ℝ) / bW (bP c₀ m p))
      (Real.exp (betaStar y j)) ≤ 2 * (1 / 2) ^ p := by
  set P := bP c₀ m p with hP
  set u := iterT P y (bT c₀ m p + 1) with hu
  have hPQ : P.Q = bQ c₀ m p := rfl
  have hPN : P.N = bN c₀ m p := rfl
  have hPW : P.W = bQ c₀ m p + bA c₀ m + 1 := rfl
  have hPL : P.Lq = 2 ^ (bQ c₀ m p + bA c₀ m) := rfl
  have hX : (bX c₀ m : ℝ) = 2 ^ (bA c₀ m + 2) := by rw [bX]; push_cast; rfl
  have hN6 : 6 * (bX c₀ m : ℝ) ≤ P.N := by
    rw [hPN]; have : 6 * bX c₀ m ≤ bN c₀ m p := by unfold bN; omega
    exact_mod_cast this
  have hN1 : 1 ≤ P.N := by rw [hPN]; unfold bN; omega
  have hsmall := bP_small c₀ m p
  have hsm : (P.N : ℝ) / 2 ^ P.Q + 2 * (1 / 2) ^ P.N ≤ 1 / 2 := by
    rw [hPN, hPQ]
    have : (1 / 2 : ℝ) ^ p / 8 ≤ 1 / 2 := by
      have := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := p); linarith
    linarith
  have hQp : (0 : ℝ) < 2 ^ P.Q := by positivity
  -- arguments
  have hL : P.Lq ≤ 2 ^ P.W := by rw [hPL, hPW]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hxu : fx P.Q (u j) ≤ bX c₀ m := by
    have h1 := iterT_le P y hL (bT c₀ m p + 1) j
    unfold fx
    rw [div_le_iff₀ hQp, hX]
    have : (u j : ℝ) ≤ 2 ^ P.W := by exact_mod_cast h1
    calc (u j : ℝ) ≤ 2 ^ P.W := this
      _ ≤ 2 ^ (bA c₀ m + 2) * 2 ^ P.Q := by
        rw [← pow_add, hPW, hPQ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hxL : fx P.Q P.Lq ≤ bX c₀ m := by
    unfold fx
    rw [div_le_iff₀ hQp, hX, hPL, hPQ]
    push_cast
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ha := expFix_lerr P.Q (u j) P.N _ hxu hN6 hN1 hsm
  have hb := expFix_lerr P.Q P.Lq P.N _ hxL hN6 hN1 hsm
  have hapos : (0 : ℝ) < aW P u j := by unfold aW; exact_mod_cast expFix_pos _ _ _ hN1
  have hbpos : (0 : ℝ) < bW P := by unfold bW; exact_mod_cast expFix_pos _ _ _ hN1
  -- `e^{β̃}` as a ratio
  have hratio : 2 ^ P.Q * Real.exp (fx P.Q (u j)) / (2 ^ P.Q * Real.exp (fx P.Q P.Lq)) =
      Real.exp (betaOf P u j) := by
    rw [mul_div_mul_left _ _ hQp.ne', ← Real.exp_sub]
    congr 1; unfold fx betaOf; ring
  have hd := lerr_div hapos (by positivity : (0 : ℝ) < 2 ^ P.Q * Real.exp (fx P.Q (u j))) hbpos
    (by positivity : (0 : ℝ) < 2 ^ P.Q * Real.exp (fx P.Q P.Lq))
  rw [hratio] at hd
  have hβ := betaParam hm ht hC p j
  have hexp : lerr (Real.exp (betaOf P u j)) (Real.exp (betaStar y j)) ≤ (1 / 2) ^ p := by
    rw [lerr_exp]; exact hβ
  have htot := (lerr_trans _ _ _).trans (add_le_add hd hexp)
  have hab : lerr (aW P u j : ℝ) (2 ^ P.Q * Real.exp (fx P.Q (u j))) +
      lerr (bW P : ℝ) (2 ^ P.Q * Real.exp (fx P.Q P.Lq)) ≤ (1 / 2) ^ p := by
    have e1 : (aW P u j : ℝ) = (expFix P.Q (u j) P.N : ℕ) := rfl
    have e2 : (bW P : ℝ) = (expFix P.Q P.Lq P.N : ℕ) := rfl
    rw [e1, e2]
    rw [hPN, hPQ] at ha hb
    rw [hPQ, hPN]
    have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) p
    linarith
  linarith

end RegularSampling.Num
