/-
  Certified numerics on the machine: an offset for the coin program.

  With `K = j + n + c₀ + 8`, the parameters satisfy `Q, N, W ≤ 324 K`, and every value of `cbProg` is below
  `2^κ`, `κ = 2^20 (n + 1) K²` (`coinOK`). The offset's size is quadratic in the precision `j`.
-/
import RegularSampling.Machine.RM.HLCoin

namespace RegularSampling

namespace RM

namespace HL

open Num FullParams

/-! ### Sizes of the parameters -/

theorem two_pow_size_le (x : ℕ) : 2 ^ Nat.size x ≤ 2 * x + 1 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have h1 : 1 ≤ Nat.size x := Nat.size_pos.2 hx
    have h2 : 2 ^ (Nat.size x - 1) ≤ x := Nat.lt_size.1 (by omega)
    have : 2 ^ Nat.size x = 2 * 2 ^ (Nat.size x - 1) := by rw [← pow_succ']; congr 1; omega
    omega

theorem four_mul_le_two_pow (K : ℕ) (hK : 4 ≤ K) : 4 * K ≤ 2 ^ K := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    have : 16 ≤ 2 ^ K := (Nat.pow_le_pow_right (by norm_num) hK).trans' (by norm_num)
    rw [pow_succ]; omega

theorem size_le_self (x : ℕ) : Nat.size x ≤ x := Nat.size_le.2 Nat.lt_two_pow_self

/-- The size parameter. -/
def coinK (c₀ n j : ℕ) : ℕ := j + n + c₀ + 8

/-- The offset exponent. -/
def coinκ (c₀ n j : ℕ) : ℕ := 2 ^ 20 * (n + 1) * coinK c₀ n j ^ 2

section Params
variable {c₀ m n j : ℕ} (hmn : m ≤ n)
include hmn

theorem bL0_le : bL0 c₀ m ≤ coinK c₀ n j := by
  unfold bL0 coinK; have := size_le_self m; omega

theorem bA_le : bA c₀ m ≤ coinK c₀ n j := (size_le_self _).trans (bL0_le hmn)

theorem two_pow_bA_le : 2 ^ bA c₀ m ≤ 2 * coinK c₀ n j + 1 :=
  (two_pow_size_le _).trans (by have := bL0_le (c₀ := c₀) (j := j) hmn; omega)

theorem bX_le : bX c₀ m ≤ 9 * coinK c₀ n j := by
  unfold bX
  have h := two_pow_bA_le (c₀ := c₀) (j := j) hmn
  have hK : 8 ≤ coinK c₀ n j := by unfold coinK; omega
  rw [pow_add]; omega

theorem p_le : cbP m j ≤ coinK c₀ n j := by unfold cbP coinK; omega

theorem bQ_le : bQ c₀ m (cbP m j) ≤ 250 * coinK c₀ n j := by
  unfold bQ
  have h1 := bX_le (c₀ := c₀) (j := j) hmn
  have h2 := p_le (c₀ := c₀) (j := j) hmn
  have hK : 8 ≤ coinK c₀ n j := by unfold coinK; omega
  omega

theorem bN_le : bN c₀ m (cbP m j) ≤ 324 * coinK c₀ n j := by
  unfold bN
  have h1 := bX_le (c₀ := c₀) (j := j) hmn
  have h2 := bQ_le (c₀ := c₀) (j := j) hmn
  have hK : 8 ≤ coinK c₀ n j := by unfold coinK; omega
  omega

theorem bW_le : (bP c₀ m (cbP m j)).W ≤ 252 * coinK c₀ n j := by
  show bQ c₀ m (cbP m j) + bA c₀ m + 1 ≤ _
  have h1 := bQ_le (c₀ := c₀) (j := j) hmn
  have h2 := bA_le (c₀ := c₀) (j := j) hmn
  have hK : 8 ≤ coinK c₀ n j := by unfold coinK; omega
  omega

theorem bT_le : bT c₀ m (cbP m j) + 1 ≤ 2 ^ (12 * coinK c₀ n j + 3) := by
  unfold bT
  set K := coinK c₀ n j
  have hK : 8 ≤ K := by unfold K coinK; omega
  have h1 := two_pow_bA_le (c₀ := c₀) (j := j) hmn
  have h2 := p_le (c₀ := c₀) (j := j) hmn
  have hE : 2 ^ (bA c₀ m + 1) + 2 ≤ 5 * K := by rw [pow_succ]; omega
  have h3 : 3 ^ (2 ^ (bA c₀ m + 1) + 2) ≤ 2 ^ (10 * K) := by
    calc 3 ^ (2 ^ (bA c₀ m + 1) + 2) ≤ 4 ^ (5 * K) :=
          (Nat.pow_le_pow_left (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) hE)
      _ = 2 ^ (10 * K) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
  have h4 : cbP m j + 2 ^ bA c₀ m + 4 ≤ 2 ^ (2 * K) := by
    have : 3 * K + 5 ≤ 2 ^ (2 * K) := by
      calc 3 * K + 5 ≤ 4 * K := by omega
        _ ≤ 2 ^ K := four_mul_le_two_pow K (by omega)
        _ ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  calc (cbP m j + 2 ^ bA c₀ m + 4) * (4 * 3 ^ (2 ^ (bA c₀ m + 1) + 2)) + 1
      ≤ 2 ^ (2 * K) * (4 * 2 ^ (10 * K)) + 2 ^ (2 * K) * (4 * 2 ^ (10 * K)) := by
        have : 1 ≤ 2 ^ (2 * K) * (4 * 2 ^ (10 * K)) := Nat.one_le_iff_ne_zero.2 (by positivity)
        gcongr
    _ = 2 ^ (12 * K + 3) := by rw [show 12 * K + 3 = 2 * K + 10 * K + 3 by ring, pow_add, pow_add]; ring

end Params

/-! ### Exponent bounds -/

theorem succ_le_two_pow (N : ℕ) : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self

theorem expB_le_pow (Q z N w : ℕ) (hz : z + 1 ≤ 2 ^ w) : expB Q z N ≤ 2 ^ (Q + w * N + N) := by
  unfold expB
  calc 2 ^ Q * (z + 1) ^ N * (N + 1) ≤ 2 ^ Q * (2 ^ w) ^ N * 2 ^ N := by
        gcongr
        exact succ_le_two_pow N
    _ = 2 ^ (Q + w * N + N) := by rw [← pow_mul, ← pow_add, ← pow_add]

theorem betaV_le (P : BP) (n : ℕ) :
    betaV P n ≤ 2 ^ (P.Q + (P.Q + (P.W + 2) * P.N + P.N) + n) := by
  unfold betaV
  have h1 : 2 ^ (P.W + 1) + 1 ≤ 2 ^ (P.W + 2) := by
    rw [pow_succ 2 (P.W + 1)]; have := Nat.one_le_two_pow (n := P.W + 1); omega
  have h2 := expB_le_pow P.Q _ P.N _ h1
  calc 2 ^ P.Q * expB P.Q (2 ^ (P.W + 1)) P.N * (n + 1)
      ≤ 2 ^ P.Q * 2 ^ (P.Q + (P.W + 2) * P.N + P.N) * 2 ^ n := by
        gcongr; exact succ_le_two_pow n
    _ = _ := by rw [← pow_add, ← pow_add]

theorem cbV_le (j E M e : ℕ) (hE : E ≤ 2 ^ e) : cbV j E M ≤ 2 ^ (j + 3 + e + (M + M * e)) := by
  unfold cbV
  calc 2 ^ (j + 3) * E * (2 ^ M * E ^ M) ≤ 2 ^ (j + 3) * 2 ^ e * (2 ^ M * (2 ^ e) ^ M) := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, mul_comm e M]

theorem lt_two_pow_of_le {x y : ℕ} (h : x ≤ y) : x < 2 ^ y := h.trans_lt Nat.lt_two_pow_self

/-! ### The side conditions hold at offset `2^κ` -/

theorem coinOK (c₀ n d E A u t k j : ℕ) (hn : 1 ≤ n) (hdn : d ≤ n) (hE : E < 2 ^ n) (hA : A < 2 ^ (n * n))
    (hu : u < n) (ht : t < (clF n d E A u).length) (hk1 : 1 ≤ k) (hkc : k ≤ (clF n d E A u).length - t) :
    CoinOK c₀ n d E A u t k j (2 ^ coinκ c₀ n j) (n + 1) := by
  set K := coinK c₀ n j with hKd
  set κ := coinκ c₀ n j with hκd
  have hK8 : 8 ≤ K := by rw [hKd]; unfold coinK; omega
  have hnK : n ≤ K := by rw [hKd]; unfold coinK; omega
  have hjK : j ≤ K := by rw [hKd]; unfold coinK; omega
  set K2 := K ^ 2 with hK2d
  set X := n * K2 with hXd
  have hκ : κ = 2 ^ 20 * X + 2 ^ 20 * K2 := by rw [hκd, hXd, hK2d]; unfold coinκ; ring
  have hK2 : 8 * K ≤ K2 := by rw [hK2d, sq]; exact Nat.mul_le_mul_right K hK8
  have hnn : n * n ≤ K2 := by rw [hK2d, sq]; exact Nat.mul_le_mul hnK hnK
  set m := mOf E n with hm
  have hmn : m ≤ n := resL_len_le E n
  set P := coinP c₀ E n j with hP
  have hQ : P.Q ≤ 250 * K := bQ_le (c₀ := c₀) (j := j) hmn
  have hN : P.N ≤ 324 * K := bN_le (c₀ := c₀) (j := j) hmn
  have hW : P.W ≤ 252 * K := bW_le (c₀ := c₀) (j := j) hmn
  have hN16 : 16 ≤ P.N := by show 16 ≤ bN c₀ m (cbP m j); unfold bN; omega
  have hT := bT_le (c₀ := c₀) (j := j) hmn
  have hbL := bL0_le (c₀ := c₀) (j := j) hmn
  have hκ1 : 12 * K + 3 < κ := by omega
  -- the β* values
  have hWN : (P.W + 2) * P.N ≤ 82296 * K2 := by
    calc (P.W + 2) * P.N ≤ (254 * K) * (324 * K) := Nat.mul_le_mul (by omega) hN
      _ = 82296 * K2 := by rw [hK2d]; ring
  have hβ : betaV P n < 2 ^ κ := by
    refine (betaV_le P n).trans_lt (Nat.pow_lt_pow_right (by norm_num) ?_)
    omega
  -- the coin values
  set e := P.Q + (P.W + 1) * P.N + P.N with he
  have hEe : expB P.Q (2 ^ P.W) P.N ≤ 2 ^ e := by
    refine expB_le_pow _ _ _ _ ?_
    rw [pow_succ]; have := Nat.one_le_two_pow (n := P.W); omega
  have hWN' : (P.W + 1) * P.N ≤ 82296 * K2 := (Nat.mul_le_mul_right _ (by omega)).trans hWN
  have he' : e ≤ 2 ^ 17 * K2 := by omega
  have hne : n * e ≤ 2 ^ 17 * X := by
    calc n * e ≤ n * (2 ^ 17 * K2) := Nat.mul_le_mul_left _ he'
      _ = 2 ^ 17 * X := by rw [hXd]; ring
  have hnX : n ≤ X := by rw [hXd]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hcb : cbV j (expB P.Q (2 ^ P.W) P.N) n < 2 ^ κ := by
    refine (cbV_le j _ n e hEe).trans_lt (Nat.pow_lt_pow_right (by norm_num) ?_)
    omega
  have hnκ : n < κ := by omega
  have hnnκ : n * n ≤ κ := by omega
  have hn3 : n + 3 ≤ κ := by omega
  have hdκ : d ≤ κ := by omega
  have huκ : u ≤ κ := by omega
  have hm2 : 2 * m + 2 ≤ κ := by omega
  have hbL2 : 2 * bL0 c₀ m + 2 ≤ κ := by omega
  have hNW : bN c₀ m (cbP m j) + (bP c₀ m (cbP m j)).W ≤ κ := by
    show P.N + P.W ≤ κ; omega
  have hWκ : (bP c₀ m (cbP m j)).W < κ := by show P.W < κ; omega
  have hjκ : j + 1 < κ := by omega
  have h300 : 300 ≤ κ := by omega
  have hN1 : 1 ≤ (coinP c₀ E n j).N := by show 1 ≤ P.N; omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by omega⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, hN1, hn, hmn, by omega, hβ⟩,
    ?_, hdn, ⟨hN1, by omega, by omega, hcb⟩, ht, hk1, hkc⟩
  · exact hE.trans (Nat.pow_lt_pow_right (by norm_num) hnκ)
  · exact hA.trans_le (Nat.pow_le_pow_right (by norm_num) hnnκ)
  · exact Nat.pow_lt_pow_right (by norm_num) hnκ
  · exact lt_two_pow_of_le hdκ
  · exact hn3.trans (Nat.lt_two_pow_self).le
  · exact lt_two_pow_of_le huκ
  · exact lt_two_pow_of_le hm2
  · exact lt_two_pow_of_le hbL2
  · exact lt_two_pow_of_le hNW
  · exact Nat.pow_lt_pow_right (by norm_num) hWκ
  · exact (hT.trans_lt (Nat.pow_lt_pow_right (by norm_num) hκ1))
  · exact Nat.pow_lt_pow_right (by norm_num) hjκ
  · exact lt_two_pow_of_le h300
  · show 2 ^ (bQ c₀ m (cbP m j) + bA c₀ m) ≤ 2 ^ (bQ c₀ m (cbP m j) + bA c₀ m + 1)
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · exact hT.trans_lt (Nat.pow_lt_pow_right (by norm_num) hκ1)

end HL

end RM

end RegularSampling
