/-
  Certified numerics: an explicit parameter choice for the β* algorithm.

  For a `C`-tame sequence and a natural `c₀ ≥ C + 2`, the parameters `bP c₀ m p` (fixed-point bits `Q = 2p + 24X + 256`,
  Taylor terms `N = 8X + Q + 16`, box `[−2^a, 2^a]` with `2^a > size(m) + c₀`, `X = 2^{a+2}`) and `bT c₀ m p + 1`
  rounds give every coordinate of `β*` within `2^{−p}` (`betaParam`). All parameters are polynomial in `m` and `p`.
-/
import RegularSampling.Analysis.BetaAlg

namespace RegularSampling.Num

open Finset IM IM.MVAux IM.BetaIter

/-! ### Elementary bounds -/

theorem exp_nat_le_three_pow (k : ℕ) : Real.exp k ≤ 3 ^ k := by
  rw [← Real.exp_one_rpow, Real.rpow_natCast]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by have := Real.exp_one_lt_d9; linarith) k

theorem exp_nat_le_two_pow_two (k : ℕ) : Real.exp k ≤ 2 ^ (2 * k) := by
  refine (exp_nat_le_three_pow k).trans ?_
  rw [pow_mul]; norm_num
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) k

theorem two_mul_le_two_pow : ∀ k : ℕ, 2 * k ≤ 2 ^ k
  | 0 => by norm_num
  | 1 => by norm_num
  | k + 2 => by
    have := two_mul_le_two_pow (k + 1)
    rw [pow_succ]; omega

/-- `X^N/N! ≤ 2^{−N}` once `N ≥ 6X`. -/
theorem pow_div_fact_le (X : ℝ) (hX : 0 ≤ X) (N : ℕ) (hN : 6 * X ≤ N) :
    X ^ N / N.factorial ≤ (1 / 2) ^ N := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp
  have hNr : (0 : ℝ) < N := by exact_mod_cast hpos
  have h1 := Real.pow_div_factorial_le_exp (N : ℝ) hNr.le N
  have e : X ^ N / N.factorial = (X / N) ^ N * ((N : ℝ) ^ N / N.factorial) := by
    rw [div_pow]; field_simp
  rw [e]
  have h2 : Real.exp (N : ℝ) ≤ 3 ^ N := exp_nat_le_three_pow N
  calc (X / N) ^ N * ((N : ℝ) ^ N / N.factorial) ≤ (X / N) ^ N * 3 ^ N := by
        gcongr; exact h1.trans h2
    _ = (3 * X / N) ^ N := by rw [← mul_pow]; ring_nf
    _ ≤ (1 / 2) ^ N :=
        pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ hNr]; linarith) N

theorem log_le_size {m : ℕ} (hm : 2 ≤ m) : Real.log ((m : ℝ) - 1) ≤ Nat.size m := by
  have h1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h2 : (m : ℝ) - 1 < 2 ^ Nat.size m := by
    have := Nat.lt_size_self m
    have : (m : ℝ) < 2 ^ Nat.size m := by exact_mod_cast this
    linarith
  calc Real.log ((m : ℝ) - 1) ≤ Real.log (2 ^ Nat.size m) := Real.log_le_log (by linarith) h2.le
    _ = Nat.size m * Real.log 2 := by rw [Real.log_pow]
    _ ≤ Nat.size m * 1 := by
        gcongr
        have := Real.log_two_lt_d9; linarith
    _ = Nat.size m := mul_one _

/-! ### The parameters -/

/-- `L₀ = size(m) + c₀`. -/
def bL0 (c₀ m : ℕ) : ℕ := Nat.size m + c₀
/-- The box half-width exponent: `2^a > L₀`. -/
def bA (c₀ m : ℕ) : ℕ := Nat.size (bL0 c₀ m)
/-- The argument bound `X = 2^{a+2}` of the exponentials. -/
def bX (c₀ m : ℕ) : ℕ := 2 ^ (bA c₀ m + 2)
/-- Fixed-point bits. -/
def bQ (c₀ m p : ℕ) : ℕ := 2 * p + 24 * bX c₀ m + 256
/-- Taylor terms. -/
def bN (c₀ m p : ℕ) : ℕ := 8 * bX c₀ m + bQ c₀ m p + 16
/-- The parameters of the algorithm. -/
def bP (c₀ m p : ℕ) : BP := ⟨bQ c₀ m p, bN c₀ m p, bQ c₀ m p + bA c₀ m + 1, 2 ^ (bQ c₀ m p + bA c₀ m)⟩
/-- The number of rounds (minus one). -/
def bT (c₀ m p : ℕ) : ℕ := (p + 2 ^ bA c₀ m + 4) * (4 * 3 ^ (2 ^ (bA c₀ m + 1) + 2))

/-! ### The error bound -/

theorem exp_neg_nat_le (k : ℕ) : Real.exp (-(k : ℝ)) ≤ (1 / 2) ^ k := by
  rw [show -(k : ℝ) = k * (-1) by ring, Real.exp_nat_mul]
  refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ k
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
  have := Real.exp_one_gt_d9; norm_num; linarith

theorem mul_exp_neg_le (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos x)]
  have := Real.add_one_le_exp x; linarith

/-- The nat-level budget behind the fixed-point bits. -/
theorem bQ_budget (c₀ m p : ℕ) :
    (bN c₀ m p + 2) * 2 ^ (4 * bX c₀ m + p + 15) ≤ 2 ^ bQ c₀ m p := by
  obtain ⟨K, hK⟩ : ∃ K, K = p + 20 * bX c₀ m + 241 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 4 * bX c₀ m + p + 15 := ⟨_, rfl⟩
  have hQ : bQ c₀ m p = K + A := by unfold bQ; omega
  have hNK : bN c₀ m p + 2 ≤ 2 * K := by unfold bN bQ; omega
  rw [← hA, hQ, pow_add]
  exact Nat.mul_le_mul_right _ (hNK.trans (two_mul_le_two_pow K))

set_option maxHeartbeats 2000000 in
/-- **The parameter choice for the β* algorithm.** -/
theorem betaParam {m : ℕ} {C : ℝ} {y : Fin m → ℕ} (hm : 3 ≤ m) (ht : Tame C y) {c₀ : ℕ} (hC : C + 2 ≤ c₀)
    (p : ℕ) (j : Fin m) :
    |betaOf (bP c₀ m p) (iterT (bP c₀ m p) y (bT c₀ m p + 1)) j - betaStar y j| ≤ (1 / 2) ^ p := by
  set a := bA c₀ m with ha
  set Q := bQ c₀ m p with hQ
  set N := bN c₀ m p with hN
  set Xn := bX c₀ m with hXn
  set P := bP c₀ m p with hP
  set R := (Real.log ((m : ℝ) - 1) + C) / 2 with hR
  have hPQ : P.Q = Q := rfl
  have hPN : P.N = N := rfl
  have hPW : P.W = Q + a + 1 := rfl
  have hPL : P.Lq = 2 ^ (Q + a) := rfl
  have hXa : (Xn : ℝ) = 2 ^ (a + 2) := by rw [hXn, bX]; push_cast; rfl
  clear_value P N Q
  -- the box
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (ht.2 ⟨0, by omega⟩ ⟨0, by omega⟩)
  have hlog0 : 0 ≤ Real.log ((m : ℝ) - 1) := Real.log_nonneg (by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith)
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hL0a : bL0 c₀ m + 1 ≤ 2 ^ a := Nat.lt_size_self _
  have hL0a' : ((Nat.size m : ℕ) : ℝ) + c₀ + 1 ≤ 2 ^ a := by
    have : ((bL0 c₀ m + 1 : ℕ) : ℝ) ≤ ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast hL0a
    push_cast [bL0] at this; linarith
  have hRa : 2 * R + 1 ≤ 2 ^ a := by
    have := log_le_size (m := m) (by omega)
    rw [hR]; linarith
  have hQp : (0 : ℝ) < 2 ^ Q := by positivity
  have hLqQ : (P.Lq : ℝ) / 2 ^ P.Q = 2 ^ a := by
    rw [hPL, hPQ]; push_cast; rw [pow_add]; field_simp
  have hUQ : (((2 ^ P.W : ℕ) : ℝ) - P.Lq) / 2 ^ P.Q = 2 ^ a := by
    rw [hPW, hPL, hPQ]; push_cast
    rw [show Q + a + 1 = (Q + a) + 1 by ring, pow_succ, pow_add]; field_simp; ring
  set Lw : ℝ := -(P.Lq : ℝ) / 2 ^ P.Q - 1 / 2 ^ P.Q with hLw
  set Uw : ℝ := (((2 ^ P.W : ℕ) : ℝ) - P.Lq) / 2 ^ P.Q with hUw
  have hLw' : Lw = -(2 ^ a) - 1 / 2 ^ Q := by rw [hLw, neg_div, hLqQ, hPQ]
  have hUw' : Uw = 2 ^ a := hUQ
  have hQ1 : 1 / (2 : ℝ) ^ Q ≤ 1 := by rw [div_le_one hQp]; exact one_le_pow₀ (by norm_num)
  have hmax : max |Lw| |Uw| ≤ 2 ^ a + 1 := by
    rw [hLw', hUw']
    have h1 : |-(2 : ℝ) ^ a - 1 / 2 ^ Q| ≤ 2 ^ a + 1 := by
      have hpos : (0 : ℝ) < 2 ^ a + 1 / 2 ^ Q := by positivity
      rw [show -(2 : ℝ) ^ a - 1 / 2 ^ Q = -(2 ^ a + 1 / 2 ^ Q) by ring, abs_neg, abs_of_pos hpos]
      linarith
    have h2 : |(2 : ℝ) ^ a| ≤ 2 ^ a + 1 := by rw [abs_of_pos (by positivity)]; linarith
    exact max_le h1 h2
  -- the weight bounds
  have hwlo : Real.exp (-((2 : ℝ) ^ (a + 1) + 2)) / 4 ≤ wB Lw Uw := by
    unfold wB
    gcongr
    rw [pow_succ]; linarith
  have hwhi : wB Lw Uw ≤ 1 / 4 := by
    unfold wB
    have : Real.exp (-(2 * max |Lw| |Uw|)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := le_max_left |Lw| |Uw|; have := abs_nonneg Lw; linarith)
    linarith
  have hw0 : 0 < wB Lw Uw := by unfold wB; positivity
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hawlo : wB Lw Uw ≤ aB m Lw Uw := by
    unfold aB
    rw [show ((m : ℝ) - 2) * (wB Lw Uw / (((m : ℝ) - 1) * (1 / 4))) / 2 =
      wB Lw Uw * (2 * ((m : ℝ) - 2) / ((m : ℝ) - 1)) by field_simp; ring]
    refine le_mul_of_one_le_right hw0.le ?_
    rw [le_div_iff₀ (by linarith)]; linarith
  have hahi : aB m Lw Uw ≤ 1 / 2 := by
    unfold aB
    rw [show ((m : ℝ) - 2) * (wB Lw Uw / (((m : ℝ) - 1) * (1 / 4))) / 2 =
      wB Lw Uw * (2 * ((m : ℝ) - 2) / ((m : ℝ) - 1)) by field_simp; ring]
    have h2 : 2 * ((m : ℝ) - 2) / ((m : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h3 : 0 ≤ 2 * ((m : ℝ) - 2) / ((m : ℝ) - 1) := div_nonneg (by linarith) (by linarith)
    calc wB Lw Uw * (2 * ((m : ℝ) - 2) / ((m : ℝ) - 1)) ≤ 1 / 4 * 2 := mul_le_mul hwhi h2 h3 (by norm_num)
      _ = 1 / 2 := by norm_num
  -- the exponential sums
  set Xr : ℝ := (Xn : ℝ) with hXr
  have hX0 : 0 ≤ Xr := by positivity
  have hNX : N = 8 * Xn + Q + 16 := by rw [hN, hQ, hXn]; rfl
  have hQX : Q = 2 * p + 24 * Xn + 256 := by rw [hQ, hXn]; rfl
  have hN6 : 6 * Xr ≤ N := by
    have : 6 * Xn ≤ N := by omega
    rw [hXr]; exact_mod_cast this
  have hfact := pow_div_fact_le Xr hX0 N hN6
  have hdEr : dEr P Xr ≤ N * Real.exp Xr + 2 ^ Q * (2 * (1 / 2) ^ N) := by
    unfold dEr
    rw [hPN, hPQ]
    have h1 : Xr ^ N / N.factorial * 2 ≤ 2 * (1 / 2) ^ N := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ Q)
    linarith
  have hexX : 1 ≤ Real.exp Xr := Real.one_le_exp hX0
  have hE1 : Real.exp (Xr + 4) * Real.exp Xr ≤ 2 ^ (4 * Xn + 8) := by
    rw [← Real.exp_add]
    have := exp_nat_le_two_pow_two (2 * Xn + 4)
    rw [show Xr + 4 + Xr = ((2 * Xn + 4 : ℕ) : ℝ) by rw [hXr]; push_cast; ring]
    refine this.trans (le_of_eq ?_)
    congr 1; ring
  have hE2 : Real.exp (Xr + 4) ≤ 2 ^ (2 * Xn + 8) := by
    have := exp_nat_le_two_pow_two (Xn + 4)
    rw [show Xr + 4 = ((Xn + 4 : ℕ) : ℝ) by rw [hXr]; push_cast; ring]
    refine this.trans (le_of_eq ?_)
    congr 1
  have hbud : ((N : ℝ) + 2) * 2 ^ (4 * Xn + p + 15) ≤ 2 ^ Q := by
    have := bQ_budget c₀ m p
    rw [← hN, ← hQ, ← hXn] at this
    exact_mod_cast this
  have hkey : 16 * 2 ^ (p + 2) * Real.exp (Xr + 4) * (dEr P Xr + 3 / 2) ≤ 2 ^ Q := by
    have hA : 16 * 2 ^ (p + 2) * Real.exp (Xr + 4) * (N * Real.exp Xr + 3 / 2) ≤
        ((N : ℝ) + 2) * 2 ^ (4 * Xn + p + 15) / 2 := by
      have h1 : (N : ℝ) * Real.exp Xr + 3 / 2 ≤ ((N : ℝ) + 2) * Real.exp Xr := by nlinarith
      have h2 : (16 : ℝ) * 2 ^ (p + 2) * 2 ^ (4 * Xn + 8) = 2 ^ (4 * Xn + p + 15) / 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add,
          show 4 * Xn + p + 15 = (4 + (p + 2) + (4 * Xn + 8)) + 1 by ring, pow_succ]
        ring
      calc 16 * 2 ^ (p + 2) * Real.exp (Xr + 4) * (N * Real.exp Xr + 3 / 2)
          ≤ 16 * 2 ^ (p + 2) * Real.exp (Xr + 4) * (((N : ℝ) + 2) * Real.exp Xr) := by gcongr
        _ = 16 * 2 ^ (p + 2) * ((N : ℝ) + 2) * (Real.exp (Xr + 4) * Real.exp Xr) := by ring
        _ ≤ 16 * 2 ^ (p + 2) * ((N : ℝ) + 2) * 2 ^ (4 * Xn + 8) := by gcongr
        _ = ((N : ℝ) + 2) * (16 * 2 ^ (p + 2) * 2 ^ (4 * Xn + 8)) := by ring
        _ = ((N : ℝ) + 2) * 2 ^ (4 * Xn + p + 15) / 2 := by rw [h2]; ring
    have hB : 16 * 2 ^ (p + 2) * Real.exp (Xr + 4) * (2 ^ Q * (2 * (1 / 2) ^ N)) ≤ 2 ^ Q / 2 := by
      have hpow : (2 : ℝ) ^ (p + 2 * Xn + 15) * (1 / 2) ^ N ≤ 1 / 2 := by
        have hNe : N = (p + 2 * Xn + 15) + (N - (p + 2 * Xn + 15)) := by omega
        rw [hNe, pow_add (1 / 2 : ℝ), ← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow,
          one_mul]
        have : 1 ≤ N - (p + 2 * Xn + 15) := by omega
        calc (1 / 2 : ℝ) ^ (N - (p + 2 * Xn + 15)) ≤ (1 / 2) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) this
          _ = 1 / 2 := by norm_num
      have h3 : (16 : ℝ) * 2 ^ (p + 2) * 2 ^ (2 * Xn + 8) * 2 = 2 ^ (p + 2 * Xn + 15) := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add, ← pow_succ]
        congr 1; ring
      calc 16 * 2 ^ (p + 2) * Real.exp (Xr + 4) * (2 ^ Q * (2 * (1 / 2) ^ N))
          ≤ 16 * 2 ^ (p + 2) * 2 ^ (2 * Xn + 8) * (2 ^ Q * (2 * (1 / 2) ^ N)) := by gcongr
        _ = 2 ^ Q * ((16 * 2 ^ (p + 2) * 2 ^ (2 * Xn + 8) * 2) * (1 / 2) ^ N) := by ring
        _ = 2 ^ Q * ((2 : ℝ) ^ (p + 2 * Xn + 15) * (1 / 2) ^ N) := by rw [h3]
        _ ≤ 2 ^ Q * (1 / 2) := by gcongr
        _ = 2 ^ Q / 2 := by ring
    calc 16 * 2 ^ (p + 2) * Real.exp (Xr + 4) * (dEr P Xr + 3 / 2)
        ≤ 16 * 2 ^ (p + 2) * Real.exp (Xr + 4) * ((N * Real.exp Xr + 3 / 2) + 2 ^ Q * (2 * (1 / 2) ^ N)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 16 * 2 ^ (p + 2) * Real.exp (Xr + 4) * (N * Real.exp Xr + 3 / 2) +
          16 * 2 ^ (p + 2) * Real.exp (Xr + 4) * (2 ^ Q * (2 * (1 / 2) ^ N)) := by ring
      _ ≤ ((N : ℝ) + 2) * 2 ^ (4 * Xn + p + 15) / 2 + 2 ^ Q / 2 := add_le_add hA hB
      _ ≤ 2 ^ Q := by linarith
  -- consequences of the budget
  have hdE0 : 0 ≤ dEr P Xr := by unfold dEr; positivity
  have hK2 : (2 : ℝ) ≤ 16 * 2 ^ (p + 2) * Real.exp (Xr + 4) := by
    have h1 : (1 : ℝ) ≤ 2 ^ (p + 2) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ Real.exp (Xr + 4) := Real.one_le_exp (by linarith)
    have h3 := mul_le_mul h1 h2 (by norm_num) (by positivity)
    linarith
  have hδ : dEr P Xr ≤ 2 ^ P.Q / 2 := by
    have h1 := mul_le_mul hK2 (by linarith : dEr P Xr ≤ dEr P Xr + 3 / 2) hdE0 (by positivity)
    rw [hPQ]; linarith
  have hrAlg : rAlg P m Xr = ((m : ℝ) - 1) * (dEr P Xr + 3 / 2) / 2 ^ Q := by
    unfold rAlg; rw [hPQ]; ring
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hρeq : ρB m Lw Uw (rAlg P m Xr) = (dEr P Xr + 3 / 2) / (2 ^ Q * wB Lw Uw) := by
    unfold ρB; rw [hrAlg]; field_simp
  have hw2 : Real.exp (-(Xr + 4)) / 16 ≤ wB Lw Uw ^ 2 := by
    have h0 : (0 : ℝ) ≤ Real.exp (-((2 : ℝ) ^ (a + 1) + 2)) / 4 := by positivity
    have := pow_le_pow_left₀ h0 hwlo 2
    refine le_trans (le_of_eq ?_) this
    rw [div_pow, ← Real.exp_nat_mul, hXa]
    have e1 : -((2 : ℝ) ^ (a + 2) + 4) = ((2 : ℕ) : ℝ) * -((2 : ℝ) ^ (a + 1) + 2) := by
      push_cast; rw [show a + 2 = (a + 1) + 1 by ring, pow_succ 2 (a + 1)]; ring
    rw [e1]; norm_num
  have hρ : ρB m Lw Uw (rAlg P m Xr) ≤ wB Lw Uw * (1 / 2) ^ (p + 2) := by
    rw [hρeq, div_le_iff₀ (by positivity)]
    have hK : 0 < 16 * 2 ^ (p + 2) * Real.exp (Xr + 4) := by positivity
    have h1 : dEr P Xr + 3 / 2 ≤ 2 ^ Q / (16 * 2 ^ (p + 2) * Real.exp (Xr + 4)) := by
      rw [le_div_iff₀ hK]; linarith
    have h2 : 2 ^ Q / (16 * 2 ^ (p + 2) * Real.exp (Xr + 4)) =
        2 ^ Q * (Real.exp (-(Xr + 4)) / 16) * (1 / 2) ^ (p + 2) := by
      rw [Real.exp_neg]; field_simp; rw [← mul_pow]; norm_num
    have h3 : 2 ^ Q * (Real.exp (-(Xr + 4)) / 16) * (1 / 2) ^ (p + 2) ≤
        2 ^ Q * wB Lw Uw ^ 2 * (1 / 2) ^ (p + 2) := by gcongr
    calc dEr P Xr + 3 / 2 ≤ 2 ^ Q * wB Lw Uw ^ 2 * (1 / 2) ^ (p + 2) := by linarith
      _ = wB Lw Uw * (1 / 2) ^ (p + 2) * (2 ^ Q * wB Lw Uw) := by ring
  have hρ0 : 0 ≤ ρB m Lw Uw (rAlg P m Xr) := by rw [hρeq]; positivity
  have hρa : ρB m Lw Uw (rAlg P m Xr) / aB m Lw Uw / 2 ≤ (1 / 2) ^ (p + 3) := by
    have h1 : ρB m Lw Uw (rAlg P m Xr) / aB m Lw Uw ≤ ρB m Lw Uw (rAlg P m Xr) / wB Lw Uw :=
      div_le_div_of_nonneg_left hρ0 hw0 hawlo
    have h2 : ρB m Lw Uw (rAlg P m Xr) / wB Lw Uw ≤ (1 / 2) ^ (p + 2) := by
      rw [div_le_iff₀ hw0]; linarith
    rw [pow_succ]; linarith
  have hρ2 : ρB m Lw Uw (rAlg P m Xr) / 2 ≤ (1 / 2) ^ (p + 3) := by
    have : wB Lw Uw * (1 / 2) ^ (p + 2) ≤ (1 / 2) ^ (p + 2) :=
      mul_le_of_le_one_left (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (p + 2)).le (by linarith)
    rw [pow_succ]; linarith
  -- the rounds
  set t := bT c₀ m p with htt
  have hkT : ((2 : ℝ) ^ (a + 1) + 2) = ((2 ^ (a + 1) + 2 : ℕ) : ℝ) := by push_cast; ring
  have hT : (p : ℝ) + 2 ^ a + 4 ≤ aB m Lw Uw * t := by
    have h3 : Real.exp ((2 ^ (a + 1) + 2 : ℕ) : ℝ) ≤ 3 ^ (2 ^ (a + 1) + 2) := exp_nat_le_three_pow _
    have htc : (t : ℝ) = ((p : ℝ) + 2 ^ a + 4) * (4 * 3 ^ (2 ^ (a + 1) + 2)) := by
      rw [htt, bT]; push_cast; ring
    rw [htc]
    have hpos : (0 : ℝ) ≤ (p : ℝ) + 2 ^ a + 4 := by positivity
    have hw' : 1 ≤ wB Lw Uw * (4 * 3 ^ (2 ^ (a + 1) + 2)) := by
      have := hwlo
      rw [hkT] at this
      have hE : Real.exp (-(((2 ^ (a + 1) + 2 : ℕ) : ℝ))) * Real.exp (((2 ^ (a + 1) + 2 : ℕ) : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      have h4 : Real.exp (-(((2 ^ (a + 1) + 2 : ℕ) : ℝ))) / 4 * (4 * 3 ^ (2 ^ (a + 1) + 2)) ≥ 1 := by
        rw [← hE]
        have := Real.exp_pos (-(((2 ^ (a + 1) + 2 : ℕ) : ℝ)))
        nlinarith
      have h5 : (0 : ℝ) ≤ 4 * 3 ^ (2 ^ (a + 1) + 2) := by positivity
      nlinarith
    nlinarith
  have hiter : (1 - aB m Lw Uw) ^ t * R ≤ (1 / 2) ^ (p + 1) := by
    have h1 : (1 - aB m Lw Uw) ^ t ≤ Real.exp (-(aB m Lw Uw * t)) := by
      rw [show -(aB m Lw Uw * t) = (t : ℝ) * (-aB m Lw Uw) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) t
    have h2 : Real.exp (-(aB m Lw Uw * t)) ≤ Real.exp (-((p : ℝ) + 2 ^ a + 4)) :=
      Real.exp_le_exp.2 (by linarith)
    have hRa' : R ≤ 2 ^ a := by linarith
    have h3 : Real.exp (-((p : ℝ) + 2 ^ a + 4)) * R ≤
        Real.exp (-(p : ℝ)) * (2 ^ a * Real.exp (-(2 ^ a))) * Real.exp (-((4 : ℕ) : ℝ)) := by
      have e : Real.exp (-((p : ℝ) + 2 ^ a + 4)) = Real.exp (-(p : ℝ)) * Real.exp (-(2 ^ a)) *
          Real.exp (-((4 : ℕ) : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
      rw [e]
      have := Real.exp_pos (-(p : ℝ))
      have := Real.exp_pos (-((2 : ℝ) ^ a))
      have := Real.exp_pos (-((4 : ℕ) : ℝ))
      have : Real.exp (-(p : ℝ)) * Real.exp (-(2 ^ a)) * Real.exp (-((4 : ℕ) : ℝ)) * R ≤
          Real.exp (-(p : ℝ)) * Real.exp (-(2 ^ a)) * Real.exp (-((4 : ℕ) : ℝ)) * 2 ^ a :=
        mul_le_mul_of_nonneg_left hRa' (by positivity)
      linarith
    have h4 := mul_exp_neg_le ((2 : ℝ) ^ a)
    have h5 := exp_neg_nat_le p
    have h6 := exp_neg_nat_le 4
    have hpos1 := Real.exp_pos (-(p : ℝ))
    have hpos2 : 0 ≤ (2 : ℝ) ^ a * Real.exp (-(2 ^ a)) := by positivity
    have h7 : Real.exp (-(p : ℝ)) * ((2 : ℝ) ^ a * Real.exp (-(2 ^ a))) * Real.exp (-((4 : ℕ) : ℝ)) ≤
        (1 / 2) ^ p * 1 * (1 / 2) ^ 4 := by
      gcongr
    have h8 : (1 / 2 : ℝ) ^ p * 1 * (1 / 2) ^ 4 ≤ (1 / 2) ^ (p + 1) := by
      rw [pow_succ (1 / 2 : ℝ) p, mul_one]
      exact mul_le_mul_of_nonneg_left (by norm_num) (pow_nonneg (by norm_num) p)
    calc (1 - aB m Lw Uw) ^ t * R ≤ Real.exp (-((p : ℝ) + 2 ^ a + 4)) * R :=
          mul_le_mul_of_nonneg_right (h1.trans h2) hR0
      _ ≤ (1 / 2) ^ (p + 1) := h3.trans (h7.trans h8)
  -- the convergence theorem
  have hL : P.Lq ≤ 2 ^ P.W := by rw [hPL, hPW]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hXz : ∀ z : ℕ, z ≤ 2 ^ (P.W + 1) → fx P.Q z ≤ Xr := by
    intro z hz
    unfold fx
    rw [hPQ, div_le_iff₀ hQp, hXa]
    have : (z : ℝ) ≤ 2 ^ (Q + a + 1 + 1) := by rw [hPW] at hz; exact_mod_cast hz
    calc (z : ℝ) ≤ 2 ^ (Q + a + 1 + 1) := this
      _ = 2 ^ (a + 2) * 2 ^ Q := by rw [← pow_add]; congr 1; ring
  have hNle : 2 * Xr ≤ P.N + 1 := by rw [hPN]; linarith
  have hb1 : R + (R + 1) ≤ (P.Lq : ℝ) / 2 ^ P.Q := by rw [hLqQ]; linarith
  have hb2 : R + (R + 1) ≤ (((2 ^ P.W : ℕ) : ℝ) - P.Lq) / 2 ^ P.Q := by
    show R + (R + 1) ≤ Uw
    rw [hUw']; linarith
  have hDR : R + ρB m Lw Uw (rAlg P m Xr) / aB m Lw Uw / 2 + ρB m Lw Uw (rAlg P m Xr) / 2 ≤ R + 1 := by
    have h1 : (1 / 2 : ℝ) ^ (p + 3) ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ (p + 3) ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 2 := by norm_num
    linarith
  have hconv := betaAlg_conv P hm ht Xr (R + 1) hL hXz hNle hδ hb1 hb2 hDR t j
  refine hconv.trans ?_
  show (1 - aB m Lw Uw) ^ t * R + ρB m Lw Uw (rAlg P m Xr) / aB m Lw Uw / 2 + ρB m Lw Uw (rAlg P m Xr) / 2 ≤
    (1 / 2) ^ p
  have hsum : (1 / 2 : ℝ) ^ (p + 1) + (1 / 2) ^ (p + 3) + (1 / 2) ^ (p + 3) ≤ (1 / 2) ^ p := by
    rw [pow_succ, pow_succ, pow_succ, pow_succ]
    have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) p
    nlinarith
  linarith


end RegularSampling.Num
