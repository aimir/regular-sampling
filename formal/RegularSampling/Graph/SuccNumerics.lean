/-
  The real-number estimates behind Lemma FB-SUCC′ (full_proof.md III.3): the hypotheses of `fb_succ_struct` and
  `fbp_succ_struct`, and the size of the exponents there, in terms of `m = |R|`, the average degree `x`, `K₁`, `κ`
  and `λ = ⌊log₂ m⌋ + 3`. Everything here is about real numbers; `B` stands for `K₁⁴/κ²`.
-/
import Mathlib

namespace RegularSampling

namespace SuccNum

/-- Constants: `B κ² = K⁴` with `K ≥ 1`, `0 < κ ≤ 1` gives `K⁴ ≤ Bκ ≤ B`. -/
theorem B_facts {K κ B : ℝ} (hK : 1 ≤ K) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hB : B * κ ^ 2 = K ^ 4) :
    0 ≤ B ∧ K ^ 4 ≤ B * κ ∧ B * κ ≤ B ∧ 1 ≤ K ^ 2 ∧ K ^ 2 ≤ K ^ 4 ∧ K ^ 3 ≤ K ^ 4 ∧ K ≤ K ^ 4 ∧ 1 ≤ B := by
  have hK0 : 0 < K := by linarith
  have hB0 : 0 ≤ B := by
    by_contra h
    push Not at h
    have : B * κ ^ 2 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    have : 0 < K ^ 4 := by positivity
    linarith
  have h1 : B * κ ^ 2 ≤ B * κ := by
    have : κ ^ 2 ≤ κ := by nlinarith
    exact mul_le_mul_of_nonneg_left this hB0
  have h2 : B * κ ≤ B := by
    have := mul_le_mul_of_nonneg_left hκ1 hB0
    linarith
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hK3 : K ^ 2 ≤ K ^ 3 := by
    have := mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ K ^ 2)
    linarith [show K ^ 3 = K ^ 2 * K by ring]
  have hK4 : K ^ 3 ≤ K ^ 4 := by
    have := mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ K ^ 3)
    linarith [show K ^ 4 = K ^ 3 * K by ring]
  have hK1 : K ≤ K ^ 2 := by nlinarith
  refine ⟨hB0, by linarith, h2, hK2, by linarith, hK4, by linarith, by linarith⟩

/-- The bound `ℓ_D ≤ B (51x + 32λ + 5)/m`. -/
theorem ellD_le {K κ B m x M Δ M2 S J lam : ℝ}
    (hK : 1 ≤ K) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hB : B * κ ^ 2 = K ^ 4)
    (hm : 0 < m) (hx : 1 ≤ x) (hM : M = x * m) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ K * x)
    (hκ : κ * M * x ≤ M2) (hS : S ≤ Δ ^ 2 * M2)
    (hJ : J ≤ Δ ^ 2 + lam) (hlam0 : 0 ≤ lam) :
    (16 * Δ ^ 2 + 8 * J) / M + (S + 3 * M * Δ ^ 4 + 4 * M * Δ ^ 3 + 24 * J * Δ * M2) / M2 ^ 2 ≤
      B * (51 * x + 32 * lam + 5) / m := by
  obtain ⟨hB0, hKB, hBκ, hK2, hK24, hK34, hK14, hB1⟩ := B_facts hK hκ0 hκ1 hB
  have hx0 : 0 < x := by linarith
  have hMpos : 0 < M := by rw [hM]; positivity
  have hq : κ * x ^ 2 * m ≤ M2 := by
    have : κ * M * x = κ * x ^ 2 * m := by rw [hM]; ring
    linarith
  have hqpos : 0 < κ * x ^ 2 * m := by positivity
  have hM2pos : 0 < M2 := lt_of_lt_of_le hqpos hq
  have hKx : 0 ≤ K * x := by positivity
  have hΔ2 : Δ ^ 2 ≤ K ^ 2 * x ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hΔ0 hΔ 2
  have hΔ3 : Δ ^ 3 ≤ K ^ 3 * x ^ 3 := by rw [← mul_pow]; exact pow_le_pow_left₀ hΔ0 hΔ 3
  have hΔ4 : Δ ^ 4 ≤ K ^ 4 * x ^ 4 := by rw [← mul_pow]; exact pow_le_pow_left₀ hΔ0 hΔ 4
  have hJ' : J ≤ K ^ 2 * x ^ 2 + lam := by linarith
  have hJ0 : 0 ≤ J ∨ J < 0 := le_or_gt 0 J
  -- the five pieces
  have p1 : (16 * Δ ^ 2 + 8 * J) / M ≤ (24 * B * x + 8 * B * lam) / m := by
    rw [div_le_div_iff₀ hMpos hm, hM]
    have a1 : K ^ 2 * x ^ 2 ≤ B * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have a2 : lam ≤ B * lam * x := by
      have : lam ≤ B * lam := le_mul_of_one_le_left hlam0 hB1
      have : B * lam ≤ B * lam * x := le_mul_of_one_le_right (by positivity) hx
      linarith
    have : 16 * Δ ^ 2 + 8 * J ≤ (24 * B * x + 8 * B * lam) * x := by nlinarith
    calc (16 * Δ ^ 2 + 8 * J) * m ≤ ((24 * B * x + 8 * B * lam) * x) * m := by gcongr
      _ = (24 * B * x + 8 * B * lam) * (x * m) := by ring
  have a0 : Δ ^ 2 * m ≤ B * M2 := by
    calc Δ ^ 2 * m ≤ K ^ 2 * x ^ 2 * m := by gcongr
      _ ≤ (B * κ) * x ^ 2 * m := by gcongr; linarith
      _ = B * (κ * x ^ 2 * m) := by ring
      _ ≤ B * M2 := by gcongr
  have p2 : S / M2 ^ 2 ≤ B / m := by
    rw [div_le_div_iff₀ (by positivity) hm]
    calc S * m ≤ Δ ^ 2 * M2 * m := by gcongr
      _ = M2 * (Δ ^ 2 * m) := by ring
      _ ≤ M2 * (B * M2) := by gcongr
      _ = B * M2 ^ 2 := by ring
  have p3 : 3 * M * Δ ^ 4 / M2 ^ 2 ≤ 3 * B * x / m := by
    rw [div_le_div_iff₀ (by positivity) hm]
    calc 3 * M * Δ ^ 4 * m ≤ 3 * (x * m) * (K ^ 4 * x ^ 4) * m := by rw [hM]; gcongr
      _ = 3 * x * (B * κ ^ 2) * (x ^ 2 * m) ^ 2 := by rw [hB]; ring
      _ = 3 * B * x * (κ * x ^ 2 * m) ^ 2 := by ring
      _ ≤ 3 * B * x * M2 ^ 2 := by gcongr
  have p4 : 4 * M * Δ ^ 3 / M2 ^ 2 ≤ 4 * B / m := by
    rw [div_le_div_iff₀ (by positivity) hm]
    calc 4 * M * Δ ^ 3 * m ≤ 4 * (x * m) * (K ^ 3 * x ^ 3) * m := by rw [hM]; gcongr
      _ = 4 * K ^ 3 * (x ^ 2 * m) ^ 2 := by ring
      _ ≤ 4 * K ^ 4 * (x ^ 2 * m) ^ 2 := by gcongr
      _ = 4 * B * (κ * x ^ 2 * m) ^ 2 := by rw [← hB]; ring
      _ ≤ 4 * B * M2 ^ 2 := by gcongr
  have p5 : 24 * J * Δ * M2 / M2 ^ 2 ≤ 24 * B * (x + lam) / m := by
    have e : 24 * J * Δ * M2 / M2 ^ 2 = 24 * J * Δ / M2 := by field_simp
    rw [e, div_le_div_iff₀ hM2pos hm]
    have hJΔ : J * Δ ≤ (K ^ 2 * x ^ 2 + lam) * (K * x) := by
      rcases hJ0 with h | h
      · exact mul_le_mul hJ' hΔ hΔ0 (by positivity)
      · have : J * Δ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le hΔ0
        have : 0 ≤ (K ^ 2 * x ^ 2 + lam) * (K * x) := by positivity
        linarith
    have b1 : K ^ 3 * x ^ 3 ≤ B * κ * x ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have b2 : K * lam * x ≤ B * κ * lam * x ^ 2 := by
      have : x ≤ x ^ 2 := by nlinarith
      have c1 : K * lam * x ≤ K * lam * x ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
      have c2 : K * (lam * x ^ 2) ≤ (B * κ) * (lam * x ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    calc 24 * J * Δ * m = 24 * (J * Δ) * m := by ring
      _ ≤ 24 * ((K ^ 2 * x ^ 2 + lam) * (K * x)) * m := by gcongr
      _ = 24 * (K ^ 3 * x ^ 3 + K * lam * x) * m := by ring
      _ ≤ 24 * (B * κ * x ^ 3 + B * κ * lam * x ^ 2) * m := by gcongr
      _ = 24 * B * (x + lam) * (κ * x ^ 2 * m) := by ring
      _ ≤ 24 * B * (x + lam) * M2 := by gcongr
  have split : (S + 3 * M * Δ ^ 4 + 4 * M * Δ ^ 3 + 24 * J * Δ * M2) / M2 ^ 2 =
      S / M2 ^ 2 + 3 * M * Δ ^ 4 / M2 ^ 2 + 4 * M * Δ ^ 3 / M2 ^ 2 + 24 * J * Δ * M2 / M2 ^ 2 := by ring
  have sum : (24 * B * x + 8 * B * lam) / m + B / m + 3 * B * x / m + 4 * B / m + 24 * B * (x + lam) / m =
      B * (51 * x + 32 * lam + 5) / m := by ring
  rw [split]
  linarith


theorem le_of_sq_le' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  rcases le_total 0 a with ha | ha
  · exact (sq_le_sq₀ ha hb).1 h
  · linarith

theorem ellD_nonneg {M Δ M2 S J : ℝ} (hMpos : 0 < M) (hΔ0 : 0 ≤ Δ) (hM2pos : 0 < M2) (hS0 : 0 ≤ S)
    (hJ0 : 0 ≤ J) :
    0 ≤ (16 * Δ ^ 2 + 8 * J) / M + (S + 3 * M * Δ ^ 4 + 4 * M * Δ ^ 3 + 24 * J * Δ * M2) / M2 ^ 2 := by
  have a1 : 0 ≤ 16 * Δ ^ 2 + 8 * J := by have := sq_nonneg Δ; linarith
  have a2 : 0 ≤ S + 3 * M * Δ ^ 4 + 4 * M * Δ ^ 3 + 24 * J * Δ * M2 := by
    have := mul_nonneg hMpos.le (pow_nonneg hΔ0 4)
    have := mul_nonneg hMpos.le (pow_nonneg hΔ0 3)
    have := mul_nonneg (mul_nonneg hJ0 hΔ0) hM2pos.le
    linarith
  exact add_nonneg (div_nonneg a1 hMpos.le) (div_nonneg a2 (by positivity))

theorem lam_sq_le {lam m : ℝ} (hlam1 : 1 ≤ lam) (hlam : lam ^ 4 ≤ m) : lam ^ 2 ≤ m ∧ lam ≤ m := by
  have h1 : 1 ≤ lam ^ 2 := by nlinarith
  have h2 : lam ^ 2 * 1 ≤ lam ^ 2 * lam ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg lam)
  have h3 : lam ≤ lam ^ 2 := by nlinarith
  constructor <;> nlinarith

/-- FB's `δ ≤ 1/20`. -/
theorem fb_delta {K C m x M Δ : ℝ} (hm : 0 < m) (hx : 1 ≤ x) (hM : M = x * m) (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ K * x) (hxC : x ^ 2 ≤ C ^ 2 * m) (hm1 : 20 * (48 * K + 576 * K ^ 4 * C ^ 2) ≤ m) :
    6 * (2 * Δ * (2 * (2 / M) ^ 1) + 2 * (3 * Δ ^ 2 * (M * Δ ^ 2)) * (2 * (2 / M) ^ 3)) ≤ 1 / 20 := by
  have hx0 : 0 < x := by linarith
  have hMpos : 0 < M := by rw [hM]; positivity
  have hΔ4 : Δ ^ 4 ≤ K ^ 4 * x ^ 4 := by rw [← mul_pow]; exact pow_le_pow_left₀ hΔ0 hΔ 4
  have e : 6 * (2 * Δ * (2 * (2 / M) ^ 1) + 2 * (3 * Δ ^ 2 * (M * Δ ^ 2)) * (2 * (2 / M) ^ 3)) =
      48 * (Δ / M) + 576 * (Δ ^ 4 / M ^ 2) := by field_simp; ring
  have d1 : Δ / M ≤ K / m := by
    rw [div_le_div_iff₀ hMpos hm, hM]
    calc Δ * m ≤ K * x * m := by gcongr
      _ = K * (x * m) := by ring
  have d2 : Δ ^ 4 / M ^ 2 ≤ K ^ 4 * C ^ 2 / m := by
    rw [div_le_div_iff₀ (by positivity) hm, hM]
    calc Δ ^ 4 * m ≤ K ^ 4 * x ^ 4 * m := by gcongr
      _ = K ^ 4 * x ^ 2 * (x ^ 2 * m) := by ring
      _ ≤ K ^ 4 * x ^ 2 * (C ^ 2 * m * m) := by gcongr
      _ = K ^ 4 * C ^ 2 * (x * m) ^ 2 := by ring
  have d3 : 48 * (K / m) + 576 * (K ^ 4 * C ^ 2 / m) ≤ 1 / 20 := by
    rw [show 48 * (K / m) + 576 * (K ^ 4 * C ^ 2 / m) = (48 * K + 576 * K ^ 4 * C ^ 2) / m by ring,
      div_le_iff₀ hm]
    linarith
  rw [e]; linarith

/-- `B (51x + 32λ + 5)/m ≤ 1/2` from `x² ≤ C² m`, `λ⁴ ≤ m` and `m ≥ 40000 B² (C² + 1)`. -/
theorem fb_ell_half {B C m x lam : ℝ} (hB1 : 1 ≤ B) (hm : 0 < m) (hlam1 : 1 ≤ lam)
    (hlam : lam ^ 4 ≤ m) (hxC : x ^ 2 ≤ C ^ 2 * m) (hm2 : 40000 * B ^ 2 * (C ^ 2 + 1) ≤ m) :
    B * (51 * x + 32 * lam + 5) / m ≤ 1 / 2 := by
  have hB0 : 0 ≤ B := by linarith
  have hl2 : lam ^ 2 ≤ m := (lam_sq_le hlam1 hlam).1
  have hC0 : 0 ≤ C ^ 2 := sq_nonneg C
  have hB2 : 1 ≤ B ^ 2 := by nlinarith
  have f1 : 200 * B * x ≤ m := by
    apply le_of_sq_le' hm.le
    have : 40000 * B ^ 2 * C ^ 2 ≤ m := by nlinarith
    calc (200 * B * x) ^ 2 = 40000 * B ^ 2 * x ^ 2 := by ring
      _ ≤ 40000 * B ^ 2 * (C ^ 2 * m) := by gcongr
      _ = (40000 * B ^ 2 * C ^ 2) * m := by ring
      _ ≤ m * m := by gcongr
      _ = m ^ 2 := by ring
  have f2 : 200 * B * lam ≤ m := by
    apply le_of_sq_le' hm.le
    have : 40000 * B ^ 2 ≤ m := by nlinarith
    calc (200 * B * lam) ^ 2 = 40000 * B ^ 2 * lam ^ 2 := by ring
      _ ≤ 40000 * B ^ 2 * m := by gcongr
      _ ≤ m * m := by gcongr
      _ = m ^ 2 := by ring
  have f3 : 200 * B ≤ m := by nlinarith
  rw [div_le_iff₀ hm]; linarith

/-- FB's `W ≤ (4K + 16K⁴C²) x`. -/
theorem fb_W {K C m x M Δ M2 : ℝ} (hm : 0 < m) (hx : 1 ≤ x) (hM : M = x * m) (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ K * x) (hM2le : M2 ≤ Δ * M) (hxC : x ^ 2 ≤ C ^ 2 * m) :
    M2 * (2 * (2 / M) ^ 1) + (M * Δ ^ 2) ^ 2 * (2 * (2 / M) ^ 3) ≤ (4 * K + 16 * K ^ 4 * C ^ 2) * x := by
  have hx0 : 0 < x := by linarith
  have hMpos : 0 < M := by rw [hM]; positivity
  have hΔ4 : Δ ^ 4 ≤ K ^ 4 * x ^ 4 := by rw [← mul_pow]; exact pow_le_pow_left₀ hΔ0 hΔ 4
  have e : M2 * (2 * (2 / M) ^ 1) + (M * Δ ^ 2) ^ 2 * (2 * (2 / M) ^ 3) = 4 * (M2 / M) + 16 * (Δ ^ 4 / M) := by
    field_simp; ring
  have w1 : M2 / M ≤ K * x := by
    rw [div_le_iff₀ hMpos]
    calc M2 ≤ Δ * M := hM2le
      _ ≤ K * x * M := by gcongr
  have w2 : Δ ^ 4 / M ≤ K ^ 4 * C ^ 2 * x := by
    rw [div_le_iff₀ hMpos, hM]
    calc Δ ^ 4 ≤ K ^ 4 * x ^ 4 := hΔ4
      _ = K ^ 4 * x ^ 2 * x ^ 2 := by ring
      _ ≤ K ^ 4 * x ^ 2 * (C ^ 2 * m) := by gcongr
      _ = K ^ 4 * C ^ 2 * x * (x * m) := by ring
  rw [e]; linarith

/-- FB's `ℓ_D · J ≤ 100 B² (C² + 1) x`. -/
theorem fb_ellJ {B C m x J lam ℓ : ℝ} (hB1 : 1 ≤ B) (hm : 0 < m) (hx : 1 ≤ x) (hJ0 : 0 ≤ J)
    (hJB : J ≤ B * x ^ 2 + lam) (hlam1 : 1 ≤ lam) (hlam : lam ^ 4 ≤ m) (hxC : x ^ 2 ≤ C ^ 2 * m)
    (hℓ : ℓ ≤ B * (51 * x + 32 * lam + 5) / m) :
    ℓ * J ≤ 100 * B ^ 2 * (C ^ 2 + 1) * x := by
  have hB0 : 0 ≤ B := by linarith
  have hlam0 : 0 ≤ lam := by linarith
  obtain ⟨hl2, hl1⟩ := lam_sq_le hlam1 hlam
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have step : ℓ * J ≤ B * (51 * x + 32 * lam + 5) / m * (B * x ^ 2 + lam) :=
    mul_le_mul hℓ hJB hJ0 (by positivity)
  refine step.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hm]
  have hxl : 2 * (x * lam) ≤ (C ^ 2 + 1) * m := by linarith [sq_nonneg (x - lam)]
  have t1 : B ^ 2 * x * x ^ 2 ≤ B ^ 2 * x * (C ^ 2 * m) := mul_le_mul_of_nonneg_left hxC (by positivity)
  have t2 : B * (2 * (x * lam)) ≤ B * ((C ^ 2 + 1) * m) := mul_le_mul_of_nonneg_left hxl hB0
  have hBx : B ≤ B ^ 2 * x := hB2.trans (le_mul_of_one_le_right (by positivity) hx)
  have t2' : B * ((C ^ 2 + 1) * m) ≤ (B ^ 2 * x) * ((C ^ 2 + 1) * m) :=
    mul_le_mul_of_nonneg_right hBx (by positivity)
  have t3 : B ^ 2 * x * (2 * (x * lam)) ≤ B ^ 2 * x * ((C ^ 2 + 1) * m) :=
    mul_le_mul_of_nonneg_left hxl (by positivity)
  have t4 : B * lam ^ 2 ≤ B * m := mul_le_mul_of_nonneg_left hl2 hB0
  have t4' : B * m ≤ B ^ 2 * x * m := mul_le_mul_of_nonneg_right hBx hm.le
  have t5 : B ^ 2 * x ^ 2 ≤ B ^ 2 * (C ^ 2 * m) := mul_le_mul_of_nonneg_left hxC (by positivity)
  have t5' : B ^ 2 * (C ^ 2 * m) ≤ B ^ 2 * (C ^ 2 * m) * x := le_mul_of_one_le_right (by positivity) hx
  have t6 : B * lam ≤ B * m := mul_le_mul_of_nonneg_left hl1 hB0
  have n1 : 0 ≤ B ^ 2 * C ^ 2 * x * m := by positivity
  have n2 : 0 ≤ B ^ 2 * x * m := by positivity
  linarith

/-- First fraction of `ℓ_L`. -/
theorem ellL_a {K κ B m x M Δ J L lam : ℝ}
    (hK : 1 ≤ K) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hB : B * κ ^ 2 = K ^ 4)
    (hm : 0 < m) (hx : 1 ≤ x) (hM : M = x * m) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ K * x)
    (hJ : J ≤ Δ ^ 2 + lam) (hL : L ≤ 3 * Δ + lam) (hlam0 : 0 ≤ lam) :
    (3 * Δ ^ 2 + 8 * Δ + 4 * L + 8 * J) / M ≤ B * (11 * x + 12 * lam + 20) / m := by
  obtain ⟨hB0, hKB, hBκ, hK2, hK24, hK34, hK14, hB1⟩ := B_facts hK hκ0 hκ1 hB
  have hx0 : 0 < x := by linarith
  have hMpos : 0 < M := by rw [hM]; positivity
  have hΔ2 : Δ ^ 2 ≤ K ^ 2 * x ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hΔ0 hΔ 2
  rw [div_le_div_iff₀ hMpos hm, hM]
  have a1 : K ^ 2 * x ^ 2 ≤ B * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have a2 : K * x ≤ B * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le
  have a3 : lam ≤ B * lam * x := by
    have : lam ≤ B * lam := le_mul_of_one_le_left hlam0 hB1
    have : B * lam ≤ B * lam * x := le_mul_of_one_le_right (by positivity) hx
    linarith
  have : 3 * Δ ^ 2 + 8 * Δ + 4 * L + 8 * J ≤ B * (11 * x + 12 * lam + 20) * x := by linarith
  calc (3 * Δ ^ 2 + 8 * Δ + 4 * L + 8 * J) * m ≤ (B * (11 * x + 12 * lam + 20) * x) * m := by gcongr
    _ = B * (11 * x + 12 * lam + 20) * (x * m) := by ring

/-- The terms of the second fraction of `ℓ_L` with `M₂` in the denominator. -/
theorem ellL_b1 {K κ B m x M Δ M2 J L lam : ℝ}
    (hK : 1 ≤ K) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hB : B * κ ^ 2 = K ^ 4)
    (hm : 0 < m) (hx : 1 ≤ x) (hM : M = x * m) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ K * x)
    (hκ : κ * M * x ≤ M2) (hJ : J ≤ Δ ^ 2 + lam) (hL0 : 0 ≤ L) (hL : L ≤ 3 * Δ + lam)
    (hlam0 : 0 ≤ lam) :
    L * Δ ^ 2 / M2 + 4 * J / M2 + 8 * J * Δ / M2 ≤ B * (11 * x + 13 * lam + 4) / m := by
  obtain ⟨hB0, hKB, hBκ, hK2, hK24, hK34, hK14, hB1⟩ := B_facts hK hκ0 hκ1 hB
  have hx0 : 0 < x := by linarith
  have hq : κ * x ^ 2 * m ≤ M2 := by
    have : κ * M * x = κ * x ^ 2 * m := by rw [hM]; ring
    linarith
  have hqpos : 0 < κ * x ^ 2 * m := by positivity
  have hM2pos : 0 < M2 := lt_of_lt_of_le hqpos hq
  have hΔ2 : Δ ^ 2 ≤ K ^ 2 * x ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hΔ0 hΔ 2
  have hJ' : J ≤ K ^ 2 * x ^ 2 + lam := by linarith
  have hL' : L ≤ 3 * K * x + lam := by linarith
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have hx21 : 1 ≤ x ^ 2 := by nlinarith
  have b1 : L * Δ ^ 2 / M2 ≤ B * (3 * x + lam) / m := by
    rw [div_le_div_iff₀ hM2pos hm]
    have c1 : L * Δ ^ 2 ≤ (3 * K * x + lam) * (K ^ 2 * x ^ 2) := mul_le_mul hL' hΔ2 (sq_nonneg _) (by linarith)
    have c2 : K ^ 3 * x ^ 3 ≤ B * κ * x ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have c3 : K ^ 2 * (lam * x ^ 2) ≤ B * κ * (lam * x ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc L * Δ ^ 2 * m ≤ (3 * K * x + lam) * (K ^ 2 * x ^ 2) * m := by gcongr
      _ = (3 * (K ^ 3 * x ^ 3) + K ^ 2 * (lam * x ^ 2)) * m := by ring
      _ ≤ (3 * (B * κ * x ^ 3) + B * κ * (lam * x ^ 2)) * m := by gcongr
      _ = B * (3 * x + lam) * (κ * x ^ 2 * m) := by ring
      _ ≤ B * (3 * x + lam) * M2 := by gcongr
  have b2 : 4 * J / M2 ≤ 4 * B * (1 + lam) / m := by
    rw [div_le_div_iff₀ hM2pos hm]
    have c1 : K ^ 2 * x ^ 2 ≤ B * κ * x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have c2 : lam ≤ B * κ * (lam * x ^ 2) := by
      have : 1 ≤ B * κ := by linarith
      have d1 : lam ≤ lam * x ^ 2 := le_mul_of_one_le_right hlam0 hx21
      have d2 : lam * x ^ 2 ≤ B * κ * (lam * x ^ 2) := le_mul_of_one_le_left (by positivity) this
      linarith
    calc 4 * J * m ≤ 4 * (B * κ * x ^ 2 + B * κ * (lam * x ^ 2)) * m := by gcongr; linarith
      _ = 4 * B * (1 + lam) * (κ * x ^ 2 * m) := by ring
      _ ≤ 4 * B * (1 + lam) * M2 := by gcongr
  have b3 : 8 * J * Δ / M2 ≤ 8 * B * (x + lam) / m := by
    rw [div_le_div_iff₀ hM2pos hm]
    have hJΔ : J * Δ ≤ (K ^ 2 * x ^ 2 + lam) * (K * x) := mul_le_mul hJ' hΔ hΔ0 (by positivity)
    have c1 : K ^ 3 * x ^ 3 ≤ B * κ * x ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have c2 : K * lam * x ≤ B * κ * lam * x ^ 2 := by
      have d1 : K * lam * x ≤ K * lam * x ^ 2 := mul_le_mul_of_nonneg_left hx2 (by positivity)
      have d2 : K * (lam * x ^ 2) ≤ (B * κ) * (lam * x ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    calc 8 * J * Δ * m = 8 * (J * Δ) * m := by ring
      _ ≤ 8 * ((K ^ 2 * x ^ 2 + lam) * (K * x)) * m := by gcongr
      _ = 8 * (K ^ 3 * x ^ 3 + K * lam * x) * m := by ring
      _ ≤ 8 * (B * κ * x ^ 3 + B * κ * lam * x ^ 2) * m := by gcongr
      _ = 8 * B * (x + lam) * (κ * x ^ 2 * m) := by ring
      _ ≤ 8 * B * (x + lam) * M2 := by gcongr
  have e : B * (3 * x + lam) / m + 4 * B * (1 + lam) / m + 8 * B * (x + lam) / m =
      B * (11 * x + 13 * lam + 4) / m := by ring
  linarith

/-- The terms of the second fraction of `ℓ_L` with `M` in the denominator. -/
theorem ellL_b2 {K B m x M Δ J L lam : ℝ} (hKB : K ^ 2 ≤ B) (hKB' : K ≤ B) (hB1 : 1 ≤ B)
    (hm : 0 < m) (hx : 1 ≤ x) (hM : M = x * m) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ K * x)
    (hJ : J ≤ Δ ^ 2 + lam) (hL : L ≤ 3 * Δ + lam) (hlam0 : 0 ≤ lam) :
    6 * Δ / M + 2 * L / M + 4 * J / M + 2 * Δ ^ 2 / M ≤ B * (6 * x + 6 * lam + 12) / m := by
  have hx0 : 0 < x := by linarith
  have hMpos : 0 < M := by rw [hM]; positivity
  have hΔ2 : Δ ^ 2 ≤ K ^ 2 * x ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hΔ0 hΔ 2
  have e : 6 * Δ / M + 2 * L / M + 4 * J / M + 2 * Δ ^ 2 / M = (6 * Δ + 2 * L + 4 * J + 2 * Δ ^ 2) / M := by ring
  rw [e, div_le_div_iff₀ hMpos hm, hM]
  have a1 : K ^ 2 * x ^ 2 ≤ B * x ^ 2 := mul_le_mul_of_nonneg_right hKB (by positivity)
  have a2 : K * x ≤ B * x := mul_le_mul_of_nonneg_right hKB' hx0.le
  have a3 : lam ≤ B * lam * x := by
    have : lam ≤ B * lam := le_mul_of_one_le_left hlam0 hB1
    have : B * lam ≤ B * lam * x := le_mul_of_one_le_right (by positivity) hx
    linarith
  have : 6 * Δ + 2 * L + 4 * J + 2 * Δ ^ 2 ≤ B * (6 * x + 6 * lam + 12) * x := by linarith
  calc (6 * Δ + 2 * L + 4 * J + 2 * Δ ^ 2) * m ≤ (B * (6 * x + 6 * lam + 12) * x) * m := by gcongr
    _ = B * (6 * x + 6 * lam + 12) * (x * m) := by ring

/-- The bound `ℓ_L ≤ B (28x + 31λ + 36)/m`. -/
theorem ellL_le {K κ B m x M Δ M2 J L lam : ℝ}
    (hK : 1 ≤ K) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hB : B * κ ^ 2 = K ^ 4)
    (hm : 0 < m) (hx : 1 ≤ x) (hM : M = x * m) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ K * x)
    (hκ : κ * M * x ≤ M2) (hJ : J ≤ Δ ^ 2 + lam) (hL0 : 0 ≤ L) (hL : L ≤ 3 * Δ + lam)
    (hlam0 : 0 ≤ lam) :
    (3 * Δ ^ 2 + 8 * Δ + 4 * L + 8 * J) / M + (L * Δ ^ 2 * M + 4 * J * M + 8 * J * Δ * M + 6 * Δ * M2 +
      2 * L * M2 + 4 * J * M2 + 2 * Δ ^ 2 * M2) / (M2 * M) ≤ B * (28 * x + 31 * lam + 36) / m := by
  obtain ⟨hB0, hKB, hBκ, hK2, hK24, hK34, hK14, hB1⟩ := B_facts hK hκ0 hκ1 hB
  have hx0 : 0 < x := by linarith
  have hMpos : 0 < M := by rw [hM]; positivity
  have hM2pos : 0 < M2 := by
    have : 0 < κ * M * x := by positivity
    linarith
  have ha := ellL_a hK hκ0 hκ1 hB hm hx hM hΔ0 hΔ hJ hL hlam0
  have hb1 := ellL_b1 hK hκ0 hκ1 hB hm hx hM hΔ0 hΔ hκ hJ hL0 hL hlam0
  have hb2 := ellL_b2 (by linarith) (by linarith) hB1 hm hx hM hΔ0 hΔ hJ hL hlam0
  have split : (L * Δ ^ 2 * M + 4 * J * M + 8 * J * Δ * M + 6 * Δ * M2 + 2 * L * M2 + 4 * J * M2 +
      2 * Δ ^ 2 * M2) / (M2 * M) = (L * Δ ^ 2 / M2 + 4 * J / M2 + 8 * J * Δ / M2) +
      (6 * Δ / M + 2 * L / M + 4 * J / M + 2 * Δ ^ 2 / M) := by
    field_simp; ring
  have e : B * (11 * x + 12 * lam + 20) / m + B * (11 * x + 13 * lam + 4) / m + B * (6 * x + 6 * lam + 12) / m =
      B * (28 * x + 31 * lam + 36) / m := by ring
  rw [split]
  linarith

/-- FB′'s `δ′ ≤ B (192x + 576x²)/m`. -/
theorem fbp_delta {B m x M Δ : ℝ} (hB1 : 1 ≤ B) (hΔB3 : Δ ^ 3 ≤ B * x ^ 3)
    (hΔB4 : Δ ^ 4 ≤ B * x ^ 4) (hm1 : 1 ≤ m) (hx : 1 ≤ x) (hM : M = x * m) :
    6 * (4 * Δ ^ 3 * (2 * (2 / M) ^ 2) + 2 * (3 * Δ ^ 2 * (M * Δ ^ 2)) * (2 * (2 / M) ^ 3)) ≤
      B * (192 * x + 576 * x ^ 2) / m := by
  have hm : 0 < m := by linarith
  have hx0 : 0 < x := by linarith
  have hMpos : 0 < M := by rw [hM]; positivity
  have hB0 : 0 ≤ B := by linarith
  have e : 6 * (4 * Δ ^ 3 * (2 * (2 / M) ^ 2) + 2 * (3 * Δ ^ 2 * (M * Δ ^ 2)) * (2 * (2 / M) ^ 3)) =
      192 * (Δ ^ 3 / M ^ 2) + 576 * (Δ ^ 4 / M ^ 2) := by field_simp; ring
  have d1 : Δ ^ 3 / M ^ 2 ≤ B * x / m := by
    rw [div_le_div_iff₀ (by positivity) hm, hM]
    calc Δ ^ 3 * m ≤ B * x ^ 3 * m := by gcongr
      _ ≤ B * x ^ 3 * m * m := le_mul_of_one_le_right (by positivity) hm1
      _ = B * x * (x * m) ^ 2 := by ring
  have d2 : Δ ^ 4 / M ^ 2 ≤ B * x ^ 2 / m := by
    rw [div_le_div_iff₀ (by positivity) hm, hM]
    calc Δ ^ 4 * m ≤ B * x ^ 4 * m := by gcongr
      _ ≤ B * x ^ 4 * m * m := le_mul_of_one_le_right (by positivity) hm1
      _ = B * x ^ 2 * (x * m) ^ 2 := by ring
  have e2 : 192 * (B * x / m) + 576 * (B * x ^ 2 / m) = B * (192 * x + 576 * x ^ 2) / m := by ring
  rw [e]; linarith

/-- FB′'s `W′ ≤ B (8x² + 16x³)/m`. -/
theorem fbp_W {B m x M Δ : ℝ} (hΔB3 : Δ ^ 3 ≤ B * x ^ 3) (hΔB4 : Δ ^ 4 ≤ B * x ^ 4) (hm : 0 < m)
    (hx : 1 ≤ x) (hM : M = x * m) :
    M * Δ ^ 3 * (2 * (2 / M) ^ 2) + (M * Δ ^ 2) ^ 2 * (2 * (2 / M) ^ 3) ≤ B * (8 * x ^ 2 + 16 * x ^ 3) / m := by
  have hx0 : 0 < x := by linarith
  have hMpos : 0 < M := by rw [hM]; positivity
  have e : M * Δ ^ 3 * (2 * (2 / M) ^ 2) + (M * Δ ^ 2) ^ 2 * (2 * (2 / M) ^ 3) = 8 * (Δ ^ 3 / M) + 16 * (Δ ^ 4 / M) := by
    field_simp; ring
  have d1 : Δ ^ 3 / M ≤ B * x ^ 2 / m := by
    rw [div_le_div_iff₀ hMpos hm, hM]
    calc Δ ^ 3 * m ≤ B * x ^ 3 * m := by gcongr
      _ = B * x ^ 2 * (x * m) := by ring
  have d2 : Δ ^ 4 / M ≤ B * x ^ 3 / m := by
    rw [div_le_div_iff₀ hMpos hm, hM]
    calc Δ ^ 4 * m ≤ B * x ^ 4 * m := by gcongr
      _ = B * x ^ 3 * (x * m) := by ring
  have e2 : 8 * (B * x ^ 2 / m) + 16 * (B * x ^ 3 / m) = B * (8 * x ^ 2 + 16 * x ^ 3) / m := by ring
  rw [e]; linarith

/-- The power mean inequality `(a + b + c)³ ≤ 9 (a³ + b³ + c³)`. -/
theorem cube_sum_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ 3 ≤ 9 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [mul_nonneg (sq_nonneg (a - b)) (add_nonneg ha hb), mul_nonneg (sq_nonneg (a - c)) (add_nonneg ha hc),
    mul_nonneg (sq_nonneg (b - c)) (add_nonneg hb hc),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c)))
      (sq_nonneg (c - a)))]

/-- `20000 B² (x + λ + 1)³ ≤ m` from `c x³ ≤ m`, `λ⁴ ≤ m` and `c⁴ ≤ m`, where `c = 540000 B²`. -/
theorem fbp_small {B m x lam : ℝ} (hB1 : 1 ≤ B) (hx : 1 ≤ x) (hlam0 : 0 ≤ lam) (hlam : lam ^ 4 ≤ m)
    (hx3 : 540000 * B ^ 2 * x ^ 3 ≤ m) (hm : (540000 * B ^ 2) ^ 4 ≤ m) :
    20000 * B ^ 2 * (x + lam + 1) ^ 3 ≤ m := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 540000 * B ^ 2 := ⟨_, rfl⟩
  rw [← hc] at hx3 hm
  have hc1 : 1 ≤ c := by rw [hc]; nlinarith
  have hc4 : c ≤ c ^ 4 := by
    have h1 : 1 ≤ c ^ 3 := one_le_pow₀ hc1
    nlinarith
  have hm0 : 0 ≤ m := by linarith
  have hl3 : c * lam ^ 3 ≤ m := by
    apply (pow_le_pow_iff_left₀ (by positivity) hm0 (four_ne_zero)).1
    calc (c * lam ^ 3) ^ 4 = c ^ 4 * (lam ^ 4) ^ 3 := by ring
      _ ≤ m * m ^ 3 := by gcongr
      _ = m ^ 4 := by ring
  have hcube := cube_sum_le (by linarith : (0 : ℝ) ≤ x) hlam0 zero_le_one
  have e : 20000 * B ^ 2 * 9 = c / 3 := by rw [hc]; ring
  calc 20000 * B ^ 2 * (x + lam + 1) ^ 3 ≤ 20000 * B ^ 2 * (9 * (x ^ 3 + lam ^ 3 + 1 ^ 3)) := by gcongr
    _ = (c * x ^ 3 + c * lam ^ 3 + c) / 3 := by rw [one_pow, ← mul_assoc, e]; ring
    _ ≤ (m + m + m) / 3 := by gcongr; linarith
    _ = m := by ring

/-- `1/3 ≤ (2/5) e^{−a} e^{−b} e^{−c}` when `a + b + c ≤ 1/6`. -/
theorem one_third_le {a b c : ℝ} (h : a + b + c ≤ 1 / 6) :
    (1 : ℝ) / 3 ≤ 2 / 5 * Real.exp (-a) * Real.exp (-b) * Real.exp (-c) := by
  have e : 2 / 5 * Real.exp (-a) * Real.exp (-b) * Real.exp (-c) = 2 / 5 * Real.exp (-(a + b + c)) := by
    rw [neg_add, neg_add, Real.exp_add, Real.exp_add]; ring
  rw [e]
  have := Real.add_one_le_exp (-(a + b + c))
  linarith

/-- The numerics of FB-SUCC′(b), given the bounds on `ℓ_D`, `ℓ_L`, `W′`, `δ′`. -/
theorem fbp_final {B m x lam J L ℓD ℓL W δ : ℝ} (hB1 : 1 ≤ B) (hm : 0 < m) (hx : 1 ≤ x) (hlam0 : 0 ≤ lam)
    (hJ0 : 0 ≤ J) (hJ : J ≤ B * x ^ 2 + lam) (hL0 : 0 ≤ L) (hL : L ≤ 3 * B * x + lam)
    (hℓD : ℓD ≤ B * (51 * x + 32 * lam + 5) / m)
    (hℓL : ℓL ≤ B * (28 * x + 31 * lam + 36) / m)
    (hW : W ≤ B * (8 * x ^ 2 + 16 * x ^ 3) / m) (hδ : δ ≤ B * (192 * x + 576 * x ^ 2) / m)
    (hQ : 20000 * B ^ 2 * (x + lam + 1) ^ 3 ≤ m) :
    δ ≤ 1 / 20 ∧ ℓD ≤ 1 / 2 ∧ ℓL ≤ 1 / 2 ∧ 2 * W + 2 * ℓL * L + 2 * ℓD * J ≤ 1 / 6 := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = x + lam + 1 := ⟨_, rfl⟩
  rw [← hP] at hQ
  have hB0 : 0 ≤ B := by linarith
  have hP1 : 1 ≤ P := by rw [hP]; linarith
  have hP0 : 0 ≤ P := by linarith
  have hPP2 : P ≤ P ^ 2 := by nlinarith
  have hP2P3 : P ^ 2 ≤ P ^ 3 := by
    have := mul_le_mul_of_nonneg_left hPP2 (sq_nonneg P)
    nlinarith
  have hxP : x ≤ P := by rw [hP]; linarith
  have hx2 : x ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by linarith) hxP 2
  have hx3 : x ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ (by linarith) hxP 3
  have hBB : B ≤ B ^ 2 := by nlinarith
  -- `t = B² P³ / m ≤ 1/20000`
  have ht : B ^ 2 * P ^ 3 / m ≤ 1 / 20000 := by rw [div_le_iff₀ hm]; linarith
  have u1 : B * P / m ≤ B ^ 2 * P ^ 3 / m := by
    apply div_le_div_of_nonneg_right _ hm.le
    exact mul_le_mul hBB (hPP2.trans hP2P3) hP0 (by positivity)
  have u2 : B ^ 2 * P ^ 2 / m ≤ B ^ 2 * P ^ 3 / m := by
    apply div_le_div_of_nonneg_right _ hm.le
    exact mul_le_mul_of_nonneg_left hP2P3 (by positivity)
  have u3 : B * P ^ 3 / m ≤ B ^ 2 * P ^ 3 / m := by
    apply div_le_div_of_nonneg_right _ hm.le
    exact mul_le_mul_of_nonneg_right hBB (by positivity)
  have hℓD' : ℓD ≤ 51 * (B * P / m) := by
    refine hℓD.trans ?_
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hm, hP]
    nlinarith
  have hℓL' : ℓL ≤ 36 * (B * P / m) := by
    refine hℓL.trans ?_
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hm, hP]
    nlinarith
  have hW' : W ≤ 24 * (B * P ^ 3 / m) := by
    refine hW.trans ?_
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hm]
    have : x ^ 2 ≤ P ^ 3 := hx2.trans hP2P3
    nlinarith
  have hδ' : δ ≤ 768 * (B * P ^ 3 / m) := by
    refine hδ.trans ?_
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hm]
    have : x ^ 2 ≤ P ^ 3 := hx2.trans hP2P3
    have : x ≤ P ^ 3 := hxP.trans (hPP2.trans hP2P3)
    nlinarith
  have hJ' : J ≤ B * P ^ 2 := by
    rw [hP]
    have : lam ≤ B * lam := le_mul_of_one_le_left hlam0 hB1
    nlinarith
  have hL' : L ≤ 3 * B * P := by
    rw [hP]
    have : lam ≤ B * lam := le_mul_of_one_le_left hlam0 hB1
    nlinarith
  have pL : ℓL * L ≤ 108 * (B ^ 2 * P ^ 2 / m) := by
    calc ℓL * L ≤ (36 * (B * P / m)) * (3 * B * P) := mul_le_mul hℓL' hL' hL0 (by positivity)
      _ = 108 * (B ^ 2 * P ^ 2 / m) := by ring
  have pD : ℓD * J ≤ 51 * (B ^ 2 * P ^ 3 / m) := by
    calc ℓD * J ≤ (51 * (B * P / m)) * (B * P ^ 2) := mul_le_mul hℓD' hJ' hJ0 (by positivity)
      _ = 51 * (B ^ 2 * P ^ 3 / m) := by ring
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have : 2 * ℓL * L = 2 * (ℓL * L) := by ring
  have : 2 * ℓD * J = 2 * (ℓD * J) := by ring
  linarith

end SuccNum

end RegularSampling
