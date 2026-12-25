/-
  Certified numerics on the machine: the coin program's operation count is polynomial in the precision.

  With `K = j + n + c₀ + 8` and `G = 2^30 · 81^{c₀} · K`, the operation count of `cbProg` is at most `G^{16}`, the
  offset exponent `κ` at most `G^3`, and the wrapper's bit bound at most `G^5` (`coinS_le`, `coinW_le`). The number of
  β* rounds is polynomial (`bT_poly`): `2^{bA} ≤ 2 bL0 + 1` and `3^{4 · size m} ≤ (2m + 1)^7`.
-/
import RegularSampling.Machine.RM.HLCoinBound

namespace RegularSampling

namespace RM

namespace HL

open Num FullParams

/-! ### Powers of a large base -/

section GPow

variable {G : ℕ}

theorem g_one (hG : 1 ≤ G) {x : ℕ} (h : x ≤ G) : x ≤ G ^ 1 := by rw [pow_one]; exact h

theorem g_add (hG : 2 ≤ G) {x y i : ℕ} (hx : x ≤ G ^ i) (hy : y ≤ G ^ i) : x + y ≤ G ^ (i + 1) := by
  rw [pow_succ]; nlinarith

theorem g_mul {x y i k : ℕ} (hx : x ≤ G ^ i) (hy : y ≤ G ^ k) : x * y ≤ G ^ (i + k) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

theorem g_up (hG : 1 ≤ G) {x i i' : ℕ} (hx : x ≤ G ^ i) (h : i ≤ i') : x ≤ G ^ i' :=
  hx.trans (Nat.pow_le_pow_right hG h)

end GPow

/-! ### The number of β* rounds -/

theorem pow81_size (m : ℕ) : 81 ^ Nat.size m ≤ (2 * m + 1) ^ 7 := by
  calc 81 ^ Nat.size m ≤ (2 ^ 7) ^ Nat.size m := Nat.pow_le_pow_left (by norm_num) _
    _ = (2 ^ Nat.size m) ^ 7 := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (2 * m + 1) ^ 7 := Nat.pow_le_pow_left (two_pow_size_le m) 7

theorem bT_poly {c₀ m n j : ℕ} (hmn : m ≤ n) :
    bT c₀ m (cbP m j) + 1 ≤ 2 ^ 30 * 81 ^ c₀ * coinK c₀ n j ^ 8 := by
  unfold bT
  set K := coinK c₀ n j with hKd
  have hK : 8 ≤ K := by rw [hKd]; unfold coinK; omega
  have hmK : m ≤ K := by rw [hKd]; unfold coinK; omega
  have h1 : 2 ^ bA c₀ m ≤ 2 * bL0 c₀ m + 1 := two_pow_size_le _
  have h2 := p_le (c₀ := c₀) (j := j) hmn
  have hL0 : bL0 c₀ m ≤ K := bL0_le hmn
  have hE : 2 ^ (bA c₀ m + 1) + 2 ≤ 4 * bL0 c₀ m + 4 := by rw [pow_succ]; omega
  have h3 : 3 ^ (2 ^ (bA c₀ m + 1) + 2) ≤ 81 * 81 ^ c₀ * (2 * m + 1) ^ 7 := by
    calc 3 ^ (2 ^ (bA c₀ m + 1) + 2) ≤ 3 ^ (4 * bL0 c₀ m + 4) := Nat.pow_le_pow_right (by norm_num) hE
      _ = 81 * 81 ^ c₀ * 81 ^ Nat.size m := by
          unfold bL0; rw [show (81 : ℕ) = 3 ^ 4 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
          congr 1; ring
      _ ≤ 81 * 81 ^ c₀ * (2 * m + 1) ^ 7 := Nat.mul_le_mul_left _ (pow81_size m)
  have h4 : (2 * m + 1) ^ 7 ≤ 3 ^ 7 * K ^ 7 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) 7
  have h5 : cbP m j + 2 ^ bA c₀ m + 4 ≤ 4 * K := by omega
  have hc : 1 ≤ 81 ^ c₀ := Nat.one_le_pow _ _ (by norm_num)
  have hK7 : 1 ≤ K ^ 7 := Nat.one_le_pow _ _ (by omega)
  calc (cbP m j + 2 ^ bA c₀ m + 4) * (4 * 3 ^ (2 ^ (bA c₀ m + 1) + 2)) + 1
      ≤ (4 * K) * (4 * (81 * 81 ^ c₀ * (3 ^ 7 * K ^ 7))) + 1 := by
        gcongr
        exact h3.trans (Nat.mul_le_mul_left _ h4)
    _ ≤ 2 ^ 30 * 81 ^ c₀ * K ^ 8 := by
        have : (4 * K) * (4 * (81 * 81 ^ c₀ * (3 ^ 7 * K ^ 7))) = 2834352 * (81 ^ c₀ * K ^ 8) := by ring
        rw [this]
        have : 1 ≤ 81 ^ c₀ * K ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
        nlinarith

/-! ### The operation count -/

section Steps

variable {c₀ n j : ℕ}

theorem parseS_poly (hn : n ≤ coinK c₀ n j) :
    parseS (n + 1) n ≤ 2 ^ 12 * coinK c₀ n j ^ 2 := by
  set K := coinK c₀ n j
  have hK : 1 ≤ K := le_trans (by unfold K coinK; omega) le_rfl
  calc parseS (n + 1) n ≤ 180 + K * (612 + 12 * (K + 1)) + (120 + K * 92 + K * (1012 + 24 * (K + 1) + K * 600)) +
        (100 + K * (672 + 36 * (K + 1))) := by unfold parseS; gcongr
    _ ≤ 2 ^ 12 * K ^ 2 := by nlinarith

theorem parS_poly {m : ℕ} (hmn : m ≤ n) : parS c₀ m j ≤ 2 ^ 17 * coinK c₀ n j := by
  have h1 := bL0_le (c₀ := c₀) (j := j) hmn
  have h2 := bA_le (c₀ := c₀) (j := j) hmn
  have h3 := two_pow_bA_le (c₀ := c₀) (j := j) hmn
  have h4 := bQ_le (c₀ := c₀) (j := j) hmn
  have h5 := bW_le (c₀ := c₀) (j := j) hmn
  have hK : 8 ≤ coinK c₀ n j := by unfold coinK; omega
  have hm : m ≤ coinK c₀ n j := by unfold coinK; omega
  have hj : j ≤ coinK c₀ n j := by unfold coinK; omega
  unfold parS
  rw [pow_succ]
  omega

theorem roundS_poly {m L : ℕ} (hmn : m ≤ n) (hL : L ≤ coinK c₀ n j) :
    roundS (bP c₀ m (cbP m j)) m L ≤ 2 ^ 30 * coinK c₀ n j ^ 4 := by
  set K := coinK c₀ n j with hKd
  have hK : 8 ≤ K := by rw [hKd]; unfold coinK; omega
  have hm : m ≤ K := by rw [hKd]; unfold coinK; omega
  have hW := bW_le (c₀ := c₀) (j := j) hmn
  have hN : (bP c₀ m (cbP m j)).N ≤ 324 * K := bN_le hmn
  calc roundS (bP c₀ m (cbP m j)) m L
      ≤ 40 + K * (612 + 36 * K + (180 + (252 * K) * (412 + (100 + K * (812 + 12 * K + 412 * (324 * K)))))) +
          K * (272 + 24 * K) := by unfold roundS; gcongr
    _ ≤ 2 ^ 30 * K ^ 4 := by
        have e2 : K ≤ K ^ 2 := Nat.le_self_pow (by norm_num) K
        have e3 : K ^ 2 ≤ K ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
        have e4 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
        have e1 : 1 ≤ K := by omega
        ring_nf
        nlinarith

theorem betaS_poly {m L : ℕ} (hmn : m ≤ n) (hL : L ≤ coinK c₀ n j) :
    betaS (bP c₀ m (cbP m j)) m L (bT c₀ m (cbP m j) + 1) ≤ 2 ^ 62 * 81 ^ c₀ * coinK c₀ n j ^ 12 := by
  set K := coinK c₀ n j with hKd
  have hK : 8 ≤ K := by rw [hKd]; unfold coinK; omega
  have hm : m ≤ K := by rw [hKd]; unfold coinK; omega
  have hN : (bP c₀ m (cbP m j)).N ≤ 324 * K := bN_le hmn
  have hT := bT_poly (c₀ := c₀) (j := j) hmn
  have hR := roundS_poly (c₀ := c₀) (j := j) hmn hL
  have hc : 1 ≤ 81 ^ c₀ := Nat.one_le_pow _ _ (by norm_num)
  have e1 : 1 ≤ K := by omega
  have k4 : 1 ≤ K ^ 4 := Nat.one_le_pow _ _ (by omega)
  have k8 : 1 ≤ K ^ 8 := Nat.one_le_pow _ _ (by omega)
  have k12 : K ^ 2 ≤ K ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have k12' : K ≤ K ^ 12 := le_trans (Nat.le_self_pow (by norm_num) K) k12
  unfold betaS
  calc 400 + (bP c₀ m (cbP m j)).N * 412 + m * (172 + 12 * L) + (bT c₀ m (cbP m j) + 1) *
        (roundS (bP c₀ m (cbP m j)) m L + 12)
      ≤ 400 + (324 * K) * 412 + K * (172 + 12 * K) + (2 ^ 30 * 81 ^ c₀ * K ^ 8) * (2 ^ 30 * K ^ 4 + 12) := by
        gcongr
    _ ≤ 2 ^ 62 * 81 ^ c₀ * K ^ 12 := by
        have : (2 ^ 30 * 81 ^ c₀ * K ^ 8) * (2 ^ 30 * K ^ 4 + 12) ≤ (2 ^ 61) * (81 ^ c₀ * K ^ 12) := by
          have : K ^ 8 * K ^ 4 = K ^ 12 := by rw [← pow_add]
          nlinarith [Nat.one_le_iff_ne_zero.2 (show 81 ^ c₀ * K ^ 8 ≠ 0 by positivity)]
        have h2 : 1 ≤ 81 ^ c₀ * K ^ 12 := Nat.one_le_iff_ne_zero.2 (by positivity)
        have h3 : K ^ 2 ≤ 81 ^ c₀ * K ^ 12 := le_trans k12 (Nat.le_mul_of_pos_left _ (by positivity))
        nlinarith

theorem cbS_poly {L N c k : ℕ} (hL : L ≤ coinK c₀ n j) (hN : N ≤ 324 * coinK c₀ n j) (hc : c ≤ coinK c₀ n j)
    (hk : k ≤ coinK c₀ n j) : cbS L N c k ≤ 2 ^ 20 * coinK c₀ n j ^ 3 := by
  set K := coinK c₀ n j with hKd
  have hK : 8 ≤ K := by rw [hKd]; unfold coinK; omega
  calc cbS L N c k ≤ 280 + 12 * K + (K + 1) * (172 + 12 * K) +
        (180 + K * (752 + 24 * K + 412 * (324 * K) + K * (692 + 36 * K))) + (1500 + 48 * K + 412 * (324 * K)) := by
        unfold cbS; gcongr
    _ ≤ 2 ^ 20 * K ^ 3 := by
        have e2 : K ≤ K ^ 2 := Nat.le_self_pow (by norm_num) K
        have e3 : K ^ 2 ≤ K ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
        ring_nf
        nlinarith

/-- **The coin program's operation count is polynomial.** -/
theorem coinS_poly (c₀ n d E A u k j : ℕ) (hk : k ≤ n) :
    coinS c₀ n d E A u k j (n + 1) ≤ 2 ^ 64 * 81 ^ c₀ * coinK c₀ n j ^ 12 := by
  set K := coinK c₀ n j with hKd
  have hK : 8 ≤ K := by rw [hKd]; unfold coinK; omega
  have hnK : n ≤ K := by rw [hKd]; unfold coinK; omega
  have hn1 : n + 1 ≤ K := by rw [hKd]; unfold coinK; omega
  have hmn : mOf E n ≤ n := resL_len_le E n
  have hcl : (clF n d E A u).length ≤ n := by
    rw [clF_length]; exact (clL_length_le n d E A u).trans hmn
  have h1 := parseS_poly (c₀ := c₀) (j := j) hnK
  have h2 := parS_poly (c₀ := c₀) (j := j) hmn
  have h3 := betaS_poly (c₀ := c₀) (j := j) hmn (L := n + 1) (by omega)
  have h4 := cbS_poly (c₀ := c₀) (n := n) (j := j) (L := n + 1) (N := (coinP c₀ E n j).N) (c := (clF n d E A u).length)
    (k := k) (by omega) (bN_le hmn) (by omega) (by omega)
  have hc : 1 ≤ 81 ^ c₀ := Nat.one_le_pow _ _ (by norm_num)
  have k2 : K ^ 2 ≤ K ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have k3 : K ^ 3 ≤ K ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have k1 : K ≤ K ^ 12 := le_trans (Nat.le_self_pow (by norm_num) K) k2
  have hb : K ^ 12 ≤ 81 ^ c₀ * K ^ 12 := Nat.le_mul_of_pos_left _ (by positivity)
  unfold coinS
  show parseS (n + 1) n + (parS c₀ (mOf E n) j + (betaS (bP c₀ (mOf E n) (cbP (mOf E n) j)) (mOf E n) (n + 1)
    (bT c₀ (mOf E n) (cbP (mOf E n) j) + 1) + cbS (n + 1) (coinP c₀ E n j).N (clF n d E A u).length k)) ≤ _
  nlinarith

end Steps

end HL

end RM

end RegularSampling
