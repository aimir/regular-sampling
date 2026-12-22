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

end SuccNum

end RegularSampling
