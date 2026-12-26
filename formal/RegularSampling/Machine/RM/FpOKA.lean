/-
  Certified numerics on the machine: the first stage's side conditions at a large offset.

  The parsing, the parameters and the β* program are safe at the offset `2^{coinκ c₀ n j}` (`preParts`, as in
  `coinOK`) and hence at any larger offset (`ParseOK.mono`, `ParOK.mono`, `BetaOK.mono`); so `PreOK` holds for every
  `κ ≥ coinκ c₀ n j'` once the precision fits (`preOK_of`).
-/
import RegularSampling.Machine.RM.FpOKP
import RegularSampling.Machine.RM.HLCoinBound

namespace RegularSampling

namespace RM

namespace HL

open Num

theorem ParseOK.mono {n d E A u O O' L L' : ℕ} (B : ParseOK n d E A u O L) (h : O ≤ O') (hL : L ≤ L') :
    ParseOK n d E A u O' L' :=
  ⟨B.hE.trans_le h, B.hA.trans_le h, B.hpn.trans_le h, B.hd.trans_le h, B.hn.trans h, B.hu.trans_le h,
    B.hnL.trans_le hL⟩

theorem ParOK.mono {c₀ m j O O' : ℕ} (B : ParOK c₀ m j O) (h : O ≤ O') : ParOK c₀ m j O' :=
  ⟨B.h1.trans_le h, B.h2.trans_le h, B.hN.trans_le h, B.hW.trans_le h, B.hT.trans_le h, B.hJ.trans_le h,
    B.hc.trans_le h⟩

theorem BetaOK.mono {P : BP} {m n O O' L L' : ℕ} (B : BetaOK P m n O L) (h : O ≤ O') (hL : L ≤ L') :
    BetaOK P m n O' L' :=
  ⟨B.hLq, B.hN1, B.hn, B.hmn, B.hmL.trans hL, B.hO.trans_le h⟩

/-- **The first stage's parts are safe at `2^{coinκ}`** (from `coinOK`). -/
theorem preParts (c₀ n d E A u j : ℕ) (hn : 1 ≤ n) (hdn : d ≤ n) (hE : E < 2 ^ n) (hA : A < 2 ^ (n * n))
    (hu : u < n) :
    ParseOK n d E A u (2 ^ coinκ c₀ n j) (n + 1) ∧ ParOK c₀ (mOf E n) j (2 ^ coinκ c₀ n j) ∧
      BetaOK (coinP c₀ E n j) (mOf E n) n (2 ^ coinκ c₀ n j) (n + 1) ∧ coinT c₀ E n j < 2 ^ coinκ c₀ n j := by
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
  have hWN : (P.W + 2) * P.N ≤ 82296 * K2 := by
    calc (P.W + 2) * P.N ≤ (254 * K) * (324 * K) := Nat.mul_le_mul (by omega) hN
      _ = 82296 * K2 := by rw [hK2d]; ring
  have hβ : betaV P n < 2 ^ κ := by
    refine (betaV_le P n).trans_lt (Nat.pow_lt_pow_right (by norm_num) ?_)
    omega
  have hnX : n ≤ X := by rw [hXd]; exact Nat.le_mul_of_pos_right _ (by omega)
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
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by omega⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, hN1, hn, hmn, by omega, hβ⟩, ?_⟩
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

/-- **`PreOK` at any large offset.** -/
theorem preOK_of {c₀ c₁ p₀ n d E A u p κ L : ℕ} (hn : 1 ≤ n) (hdn : d ≤ n) (hE : E < 2 ^ n)
    (hA : A < 2 ^ (n * n)) (hu : u < n) (hκ : coinκ c₀ n (fpJ c₁ p₀ (mOf E n) p) ≤ κ)
    (hJ : p + p₀ * mOf E n + c₁ + p₀ < 2 ^ κ) (hL : n + 1 ≤ L) : PreOK c₀ c₁ p₀ n d E A u p (2 ^ κ) L := by
  obtain ⟨h1, h2, h3, h4⟩ := preParts c₀ n d E A u (fpJ c₁ p₀ (mOf E n) p) hn hdn hE hA hu
  have hO := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hκ
  exact ⟨h1.mono hO hL, hJ, h2.mono hO, h3.mono hO hL, h4.trans_le hO, hdn⟩

end HL

end RM

end RegularSampling
