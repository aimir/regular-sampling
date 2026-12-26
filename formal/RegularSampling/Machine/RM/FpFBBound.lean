/-
  Certified numerics on the machine: sizes of the FB constants' values.

  With `m ≤ N` positions and degrees `ys p ≤ N`, every elementary quantity of `FpFB` is at most `B N = (N+1)^6 + 8`,
  every factor of the strata products at most `4 B²`, and the four results `fbN, fbD, fbNp, fbDp` (and `fbF, fbP`) at
  most `G N = (4 B²)^{4B+4}`. So the FB block's size hypotheses hold with `K = B N`, `μ = size (G N)` (`fbB_node`).
-/
import RegularSampling.Machine.RM.FpFB

namespace RegularSampling

namespace RM

namespace HL

open Num Finset

/-- The bound on the elementary quantities. -/
def fbBnd (N : ℕ) : ℕ := (N + 1) ^ 6 + 8

/-- The bound on the results. -/
def fbBig (N : ℕ) : ℕ := (4 * fbBnd N ^ 2) ^ (4 * fbBnd N + 4)

theorem pw (N : ℕ) {a b : ℕ} (h : a ≤ b) : N ^ a ≤ N ^ b + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · rw [zero_pow ha.ne']; exact Nat.zero_le _
  · exact (Nat.pow_le_pow_right hN h).trans (Nat.le_succ _)

theorem fbBnd_ge (N : ℕ) : N ^ 6 + N ^ 4 + 3 * N ^ 3 + N ^ 2 + 3 * N + 4 ≤ fbBnd N := by
  unfold fbBnd
  have h : (N + 1) ^ 6 = N ^ 6 + 6 * N ^ 5 + 15 * N ^ 4 + 20 * N ^ 3 + 15 * N ^ 2 + 6 * N + 1 := by ring
  rw [h]; omega

section Bounds

variable {N m : ℕ} {ys : ℕ → ℕ} (hm : m ≤ N) (hy : ∀ p < m, ys p ≤ N)
include hm hy

theorem fbM_le : fbM m ys ≤ N ^ 2 := by
  unfold fbM
  calc ∑ p ∈ range m, ys p ≤ ∑ _p ∈ range m, N := sum_le_sum fun p hp => hy p (mem_range.1 hp)
    _ = m * N := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ N * N := Nat.mul_le_mul_right _ hm
    _ = N ^ 2 := by ring

theorem fbM2_le : fbM2 m ys ≤ N ^ 3 := by
  unfold fbM2
  calc ∑ p ∈ range m, ys p * (ys p - 1) ≤ ∑ _p ∈ range m, N * N :=
        sum_le_sum fun p hp => Nat.mul_le_mul (hy p (mem_range.1 hp)) ((Nat.sub_le _ _).trans (hy p (mem_range.1 hp)))
    _ = m * (N * N) := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ N * (N * N) := Nat.mul_le_mul_right _ hm
    _ = N ^ 3 := by ring

omit hm in
theorem fbDl_le : fbDl m ys ≤ N := by
  unfold fbDl; exact Finset.sup_le fun p hp => hy p (mem_range.1 hp)

theorem fbSq_le : fbSq m ys ≤ N ^ 5 := by
  unfold fbSq
  calc ∑ p ∈ range m, (ys p * (ys p - 1)) ^ 2 ≤ ∑ _p ∈ range m, (N * N) ^ 2 :=
        sum_le_sum fun p hp => Nat.pow_le_pow_left
          (Nat.mul_le_mul (hy p (mem_range.1 hp)) ((Nat.sub_le _ _).trans (hy p (mem_range.1 hp)))) _
    _ = m * (N * N) ^ 2 := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ N * (N * N) ^ 2 := Nat.mul_le_mul_right _ hm
    _ = N ^ 5 := by ring

omit hy in
theorem fbLg_le : fbLg m ≤ N + 1 := by
  unfold fbLg; have := Nat.log_le_self 2 m; omega

theorem fbM2_sq : fbM2 m ys ^ 2 ≤ N ^ 6 := by
  calc fbM2 m ys ^ 2 ≤ (N ^ 3) ^ 2 := Nat.pow_le_pow_left (fbM2_le hm hy) 2
    _ = N ^ 6 := by ring

theorem fbM_sq : fbM m ys ^ 2 ≤ N ^ 4 := by
  calc fbM m ys ^ 2 ≤ (N ^ 2) ^ 2 := Nat.pow_le_pow_left (fbM_le hm hy) 2
    _ = N ^ 4 := by ring

theorem fbJ_le : fbJ m ys + 1 ≤ fbBnd N := by
  have h3 := fbLg_le hm
  have hB := fbBnd_ge N
  have h4 := fbM2_sq hm hy
  have h5 := fbM_sq hm hy
  unfold fbJ
  have hdiv : (fbM2 m ys ^ 2 + fbM m ys ^ 2 - 1) / fbM m ys ^ 2 ≤ fbM2 m ys ^ 2 + fbM m ys ^ 2 :=
    (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  omega

theorem fbL_le : fbL m ys + 1 ≤ fbBnd N := by
  have h1 := fbM2_le hm hy
  have h2 := fbM_le hm hy
  have h3 := fbLg_le hm
  have hB := fbBnd_ge N
  unfold fbL
  have hdiv : (2 * fbM2 m ys + fbM m ys - 2) / (fbM m ys - 1) ≤ 2 * fbM2 m ys + fbM m ys :=
    (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  omega

theorem fbBD_le (i : ℕ) : fbBD m ys i ≤ fbBnd N := by
  have hB := fbBnd_ge N
  have h4 := fbM2_sq hm hy
  unfold fbBD
  refine (Int.toNat_le.2 (?_ : _ ≤ ((fbM2 m ys ^ 2 : ℕ) : ℤ))).trans (by omega)
  have p1 : (0 : ℤ) ≤ fbSq m ys := by positivity
  have p2 : (0 : ℤ) ≤ 3 * fbM m ys * fbDl m ys ^ 4 := by positivity
  have p3 : (0 : ℤ) ≤ 4 * fbM m ys * fbDl m ys ^ 3 := by positivity
  have p4 : (0 : ℤ) ≤ 24 * i * fbDl m ys * fbM2 m ys := by positivity
  push_cast; linarith

theorem fbBL_le (t j : ℕ) : fbBL m ys t j ≤ fbBnd N := by
  have h1 := fbM2_le hm hy
  have h2 := fbM_le hm hy
  have hB := fbBnd_ge N
  have h4 : fbM2 m ys * fbM m ys ≤ N ^ 3 * N ^ 2 := Nat.mul_le_mul h1 h2
  have h5 : N ^ 3 * N ^ 2 ≤ N ^ 6 + 1 := by rw [← pow_add]; exact pw N (by norm_num)
  unfold fbBL
  refine (Int.toNat_le.2 (?_ : _ ≤ ((fbM2 m ys * fbM m ys : ℕ) : ℤ))).trans (by omega)
  have p0 : (0 : ℤ) ≤ t * fbDl m ys ^ 2 * fbM m ys := by positivity
  have p1 : (0 : ℤ) ≤ 4 * j * fbM m ys := by positivity
  have p2 : (0 : ℤ) ≤ 8 * j * fbDl m ys * fbM m ys := by positivity
  have p3 : (0 : ℤ) ≤ 6 * fbDl m ys * fbM2 m ys := by positivity
  have p4 : (0 : ℤ) ≤ 2 * t * fbM2 m ys := by positivity
  have p5 : (0 : ℤ) ≤ 4 * j * fbM2 m ys := by positivity
  have p6 : (0 : ℤ) ≤ 2 * fbDl m ys ^ 2 * fbM2 m ys := by positivity
  push_cast; nlinarith

theorem fbM_le_B : fbM m ys ≤ fbBnd N := by
  have := fbM_le hm hy; have := fbBnd_ge N; omega

theorem fbFD_le {i : ℕ} (hi : i < fbJ m ys) : fbFD m ys i ≤ 4 * fbBnd N ^ 2 := by
  have hJ := fbJ_le hm hy
  have hB := fbBnd_ge N
  have h5 := fbM_sq hm hy
  unfold fbFD
  have h2 : fbM m ys ^ 2 ≤ fbBnd N := by omega
  calc 4 * (i + 1) * fbM m ys ^ 2 ≤ 4 * fbBnd N * fbBnd N := Nat.mul_le_mul (by omega) h2
    _ = 4 * fbBnd N ^ 2 := by ring

theorem fbFL_le {t : ℕ} (ht : t < fbL m ys) : fbFL m ys t ≤ 4 * fbBnd N ^ 2 := by
  have hL := fbL_le hm hy
  have hB := fbBnd_ge N
  have h5 := fbM_sq hm hy
  unfold fbFL
  have h2 : fbM m ys ^ 2 ≤ fbBnd N := by omega
  calc 2 * (t + 1) * fbM m ys ^ 2 ≤ 4 * fbBnd N * fbBnd N := Nat.mul_le_mul (by omega) h2
    _ = 4 * fbBnd N ^ 2 := by ring

theorem fbX_ge : fbBnd N ≤ 4 * fbBnd N ^ 2 := by
  have : 1 ≤ fbBnd N := by unfold fbBnd; omega
  nlinarith

theorem fbX_pos : 1 ≤ 4 * fbBnd N ^ 2 := by
  have : 1 ≤ fbBnd N := by unfold fbBnd; omega
  nlinarith

theorem fbS_le : fbS m ys ≤ (4 * fbBnd N ^ 2) ^ (fbBnd N + 1) := by
  set X := 4 * fbBnd N ^ 2 with hX
  have hX1 : 1 ≤ X := fbX_pos (ys := ys) hm hy
  have hBX := fbX_ge (ys := ys) hm hy
  have hJ := fbJ_le hm hy
  unfold fbS
  have hterm : ∀ j ∈ range (fbJ m ys + 1),
      (∏ i ∈ range j, fbBD m ys i) * ∏ t ∈ range (fbJ m ys - j), fbFD m ys (j + t) ≤ X ^ fbJ m ys := by
    intro j hj
    have hj' := mem_range.1 hj
    have a1 : ∏ i ∈ range j, fbBD m ys i ≤ X ^ j := by
      have := Finset.prod_le_pow_card (range j) (fbBD m ys) X fun i _ => (fbBD_le hm hy i).trans hBX
      rwa [card_range] at this
    have a2 : ∏ t ∈ range (fbJ m ys - j), fbFD m ys (j + t) ≤ X ^ (fbJ m ys - j) := by
      have := Finset.prod_le_pow_card (range (fbJ m ys - j)) (fun t => fbFD m ys (j + t)) X fun t ht =>
        fbFD_le hm hy (by have := mem_range.1 ht; omega)
      rwa [card_range] at this
    calc _ ≤ X ^ j * X ^ (fbJ m ys - j) := Nat.mul_le_mul a1 a2
      _ = X ^ fbJ m ys := by rw [← pow_add]; congr 1; omega
  calc _ ≤ ∑ _j ∈ range (fbJ m ys + 1), X ^ fbJ m ys := sum_le_sum hterm
    _ = (fbJ m ys + 1) * X ^ fbJ m ys := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ X * X ^ fbBnd N := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hX1 (by omega))
    _ = X ^ (fbBnd N + 1) := by ring

theorem fbLs_le (j : ℕ) : fbLs m ys j ≤ (4 * fbBnd N ^ 2) ^ (fbBnd N + 1) := by
  set X := 4 * fbBnd N ^ 2 with hX
  have hX1 : 1 ≤ X := fbX_pos (ys := ys) hm hy
  have hBX := fbX_ge (ys := ys) hm hy
  have hL := fbL_le hm hy
  unfold fbLs
  have hterm : ∀ l ∈ range (fbL m ys + 1),
      (∏ t ∈ range l, fbBL m ys t j) * ∏ s ∈ range (fbL m ys - l), fbFL m ys (l + s) ≤ X ^ fbL m ys := by
    intro l hl
    have hl' := mem_range.1 hl
    have a1 : ∏ t ∈ range l, fbBL m ys t j ≤ X ^ l := by
      have := Finset.prod_le_pow_card (range l) (fun t => fbBL m ys t j) X fun t _ => (fbBL_le hm hy t j).trans hBX
      rwa [card_range] at this
    have a2 : ∏ s ∈ range (fbL m ys - l), fbFL m ys (l + s) ≤ X ^ (fbL m ys - l) := by
      have := Finset.prod_le_pow_card (range (fbL m ys - l)) (fun s => fbFL m ys (l + s)) X fun s hs =>
        fbFL_le hm hy (by have := mem_range.1 hs; omega)
      rwa [card_range] at this
    calc _ ≤ X ^ l * X ^ (fbL m ys - l) := Nat.mul_le_mul a1 a2
      _ = X ^ fbL m ys := by rw [← pow_add]; congr 1; omega
  calc _ ≤ ∑ _l ∈ range (fbL m ys + 1), X ^ fbL m ys := sum_le_sum hterm
    _ = (fbL m ys + 1) * X ^ fbL m ys := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ X * X ^ fbBnd N := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hX1 (by omega))
    _ = X ^ (fbBnd N + 1) := by ring

theorem fbSp_le : fbSp m ys ≤ (4 * fbBnd N ^ 2) ^ (2 * fbBnd N + 2) := by
  set X := 4 * fbBnd N ^ 2 with hX
  have hX1 : 1 ≤ X := fbX_pos (ys := ys) hm hy
  have hBX := fbX_ge (ys := ys) hm hy
  have hJ := fbJ_le hm hy
  unfold fbSp
  have hterm : ∀ j ∈ range (fbJ m ys + 1),
      (∏ i ∈ range j, fbBD m ys i) * (∏ t ∈ range (fbJ m ys - j), fbFD m ys (j + t)) * fbLs m ys j ≤
        X ^ fbJ m ys * X ^ (fbBnd N + 1) := by
    intro j hj
    have hj' := mem_range.1 hj
    have a1 : ∏ i ∈ range j, fbBD m ys i ≤ X ^ j := by
      have := Finset.prod_le_pow_card (range j) (fbBD m ys) X fun i _ => (fbBD_le hm hy i).trans hBX
      rwa [card_range] at this
    have a2 : ∏ t ∈ range (fbJ m ys - j), fbFD m ys (j + t) ≤ X ^ (fbJ m ys - j) := by
      have := Finset.prod_le_pow_card (range (fbJ m ys - j)) (fun t => fbFD m ys (j + t)) X fun t ht =>
        fbFD_le hm hy (by have := mem_range.1 ht; omega)
      rwa [card_range] at this
    have e : X ^ j * X ^ (fbJ m ys - j) = X ^ fbJ m ys := by rw [← pow_add]; congr 1; omega
    calc _ ≤ X ^ j * X ^ (fbJ m ys - j) * X ^ (fbBnd N + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul a1 a2) (fbLs_le hm hy j)
      _ = _ := by rw [e]
  calc _ ≤ ∑ _j ∈ range (fbJ m ys + 1), X ^ fbJ m ys * X ^ (fbBnd N + 1) := sum_le_sum hterm
    _ = (fbJ m ys + 1) * (X ^ fbJ m ys * X ^ (fbBnd N + 1)) := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ X * (X ^ fbBnd N * X ^ (fbBnd N + 1)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hX1 (by omega)))
    _ = X ^ (2 * fbBnd N + 2) := by rw [← pow_add, ← pow_succ']; congr 1; ring

theorem fbF_le : fbF m ys ≤ (4 * fbBnd N ^ 2) ^ fbBnd N := by
  set X := 4 * fbBnd N ^ 2 with hX
  have hBX := fbX_ge (ys := ys) hm hy
  have hX1 : 1 ≤ X := fbX_pos (ys := ys) hm hy
  have hB := fbBnd_ge N
  unfold fbF
  have h1 : ∀ p ∈ range m, (ys p).factorial ≤ N ^ N := fun p hp =>
    (Nat.factorial_le (hy p (mem_range.1 hp))).trans (Nat.factorial_le_pow N)
  calc _ ≤ (N ^ N) ^ m := by have := Finset.prod_le_pow_card (range m) (fun p => (ys p).factorial) _ h1
                             rwa [card_range] at this
    _ ≤ (N ^ N) ^ N := by
        rcases Nat.eq_zero_or_pos N with h0 | h0
        · subst h0; have : m = 0 := by omega
          subst this; simp
        · exact Nat.pow_le_pow_right (Nat.one_le_pow _ _ h0) hm
    _ = N ^ (N * N) := by rw [← pow_mul]
    _ ≤ X ^ (N * N) := Nat.pow_le_pow_left ((show N ≤ fbBnd N by omega).trans hBX) _
    _ ≤ X ^ fbBnd N := Nat.pow_le_pow_right hX1 (by rw [← sq]; omega)

omit hm hy in
theorem npair_le_fact : ∀ M, PairDec.npair M ≤ M.factorial
  | 0 => le_rfl
  | 1 => by simp [PairDec.npair]
  | k + 2 => by
    rw [PairDec.npair]
    have := npair_le_fact k
    have h1 : k.factorial ≤ (k + 1).factorial := Nat.factorial_le (by omega)
    calc (k + 1) * PairDec.npair k ≤ (k + 1) * (k + 1).factorial := Nat.mul_le_mul_left _ (this.trans h1)
      _ ≤ (k + 2) * (k + 1).factorial := Nat.mul_le_mul_right _ (by omega)
      _ = (k + 2).factorial := by rw [Nat.factorial_succ (k + 1)]

theorem fbP_le : fbP m ys ≤ (4 * fbBnd N ^ 2) ^ fbBnd N := by
  set X := 4 * fbBnd N ^ 2 with hX
  have hBX := fbX_ge (ys := ys) hm hy
  have hM := fbM_le_B hm hy
  unfold fbP
  calc _ ≤ (fbM m ys).factorial := npair_le_fact _
    _ ≤ (fbM m ys) ^ (fbM m ys) := Nat.factorial_le_pow _
    _ ≤ X ^ (fbM m ys) := Nat.pow_le_pow_left (hM.trans hBX) _
    _ ≤ X ^ fbBnd N := Nat.pow_le_pow_right (fbX_pos (ys := ys) hm hy) hM

theorem fbFDs_le : ∏ i ∈ range (fbJ m ys), fbFD m ys i ≤ (4 * fbBnd N ^ 2) ^ fbBnd N := by
  have := Finset.prod_le_pow_card (range (fbJ m ys)) (fbFD m ys) (4 * fbBnd N ^ 2)
    fun i hi => fbFD_le hm hy (mem_range.1 hi)
  rw [card_range] at this
  exact this.trans (Nat.pow_le_pow_right (fbX_pos (ys := ys) hm hy) (by have := fbJ_le hm hy; omega))

theorem fbFLs_le : ∏ t ∈ range (fbL m ys), fbFL m ys t ≤ (4 * fbBnd N ^ 2) ^ fbBnd N := by
  have := Finset.prod_le_pow_card (range (fbL m ys)) (fbFL m ys) (4 * fbBnd N ^ 2)
    fun t ht => fbFL_le hm hy (mem_range.1 ht)
  rw [card_range] at this
  exact this.trans (Nat.pow_le_pow_right (fbX_pos (ys := ys) hm hy) (by have := fbL_le hm hy; omega))

/-- **The four results are at most `fbBig N`.** -/
theorem fb_vals_le : fbN m ys ≤ fbBig N ∧ fbD m ys ≤ fbBig N ∧ fbNp m ys ≤ fbBig N ∧ fbDp m ys ≤ fbBig N := by
  set X := 4 * fbBnd N ^ 2 with hX
  have hX1 : 1 ≤ X := fbX_pos (ys := ys) hm hy
  have hF := fbF_le hm hy
  have hP := fbP_le hm hy
  have hS := fbS_le hm hy
  have hSp := fbSp_le hm hy
  have hFD := fbFDs_le hm hy
  have hFL := fbFLs_le hm hy
  have up : ∀ a, a ≤ 4 * fbBnd N + 4 → X ^ a ≤ fbBig N := fun a ha => Nat.pow_le_pow_right hX1 ha
  have hXX : X ^ fbBnd N ≤ X ^ fbBnd N * X ^ (fbBnd N + 1) := Nat.le_mul_of_pos_right _ (by positivity)
  unfold fbN fbD fbNp fbDp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs
  · calc _ ≤ X ^ fbBnd N * X ^ (fbBnd N + 1) := Nat.mul_le_mul hF hS
      _ = X ^ (2 * fbBnd N + 1) := by rw [← pow_add]; congr 1; ring
      _ ≤ _ := up _ (by omega)
  · exact hF.trans (up _ (by omega))
  · calc _ ≤ X ^ fbBnd N * X ^ fbBnd N := Nat.mul_le_mul hP hFD
      _ = X ^ (2 * fbBnd N) := by rw [← pow_add]; congr 1; ring
      _ ≤ _ := up _ (by omega)
  · exact hP.trans (up _ (by omega))
  · calc _ ≤ X ^ fbBnd N * X ^ (2 * fbBnd N + 2) := Nat.mul_le_mul hF hSp
      _ = X ^ (3 * fbBnd N + 2) := by rw [← pow_add]; congr 1; ring
      _ ≤ _ := up _ (by omega)
  · exact hF.trans (up _ (by omega))
  · calc _ ≤ X ^ fbBnd N * X ^ fbBnd N * X ^ fbBnd N := Nat.mul_le_mul (Nat.mul_le_mul hP hFD) hFL
      _ = X ^ (3 * fbBnd N) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ _ := up _ (by omega)
  · exact hP.trans (up _ (by omega))

theorem fbBnd_le_big : fbBnd N ≤ fbBig N :=
  (fbX_ge (ys := ys) hm hy).trans (Nat.le_self_pow (by omega) _)

/-- **The FB block's size hypotheses**, with `K = B N` and `μ = size (G N)`. -/
theorem fbB_node {L : ℕ} (hL : m ≤ L) : FBB m ys (fbBnd N) (Nat.size (fbBig N)) L := by
  have big : ∀ x, x ≤ fbBig N → x ≤ 2 ^ Nat.size (fbBig N) := fun x hx => hx.trans (Nat.lt_size_self _).le
  have hBb := fbBnd_le_big hm hy
  have hB := fbBnd_ge N
  have hX := fbX_ge (ys := ys) hm hy
  have hXb : 4 * fbBnd N ^ 2 ≤ fbBig N := Nat.le_self_pow (by omega) _
  have h1 : 1 ≤ fbBig N := le_trans (by unfold fbBnd; omega) hBb
  have h24 : 24 ≤ 4 * fbBnd N ^ 2 := by
    have : 9 ≤ fbBnd N := by unfold fbBnd; have := Nat.one_le_pow 6 (N + 1) (by omega); omega
    nlinarith
  refine ⟨Nat.size_pos.2 h1, big _ hBb, by omega, hL, fun p hp => by have := hy p hp; omega,
    fbM_le_B hm hy, fbJ_le hm hy, fbL_le hm hy, big _ (le_trans h24 hXb),
    big _ (le_trans (by have := fbM2_le hm hy; omega) hBb), big _ (le_trans (by have := fbDl_le (m := m) hy; omega) hBb),
    big _ (le_trans (by have := fbSq_le hm hy; have := pw N (show 5 ≤ 6 by norm_num); omega) hBb),
    big _ (le_trans (by have := fbLg_le hm; omega) hBb),
    big _ ((fbP_le hm hy).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    big _ ((fbF_le hm hy).trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩

end Bounds

end HL

end RM

end RegularSampling
