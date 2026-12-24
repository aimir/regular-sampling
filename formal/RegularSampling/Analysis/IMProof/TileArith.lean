/-
  [IM] §4.3 (Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731): the scalar steps of the assembly of
  Corollary `Ibound`.
  * `norm_chain`: from `I = F·Z₁·e^{k′}(1 + η′)` and `J₀′ = Z_c e^{k}(1 + η₀)` with `|η|, |η′| ≤ ½`:
    `|I| ≤ 3|F|(Z₁/Z_c)e^{|k′ − k|}|J₀′|`;
  * `gauss_ratio`: `Z₁/Z_c ≤ 2(√m)^{|J|}`;
  * `final_exp`: `e^{−c₀nm^{2ε}}(√m)^n e^{Cn} ≤ e^{−(c₀/2)nm^ε}` for large `m`.
-/
import RegularSampling.Analysis.IMProof.TileGeom

namespace RegularSampling.IM

namespace IBoundAux

open Finset

theorem norm_exp_le_mul (k k' : ℂ) : ‖Complex.exp k'‖ ≤ ‖Complex.exp k‖ * Real.exp ‖k' - k‖ := by
  have e : Complex.exp k' = Complex.exp k * Complex.exp (k' - k) := by rw [← Complex.exp_add]; ring_nf
  rw [e, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.2 ((Complex.re_le_norm _))

/-- **The norm chain.** -/
theorem norm_chain {F I J0' k k' η η' : ℂ} {Z₁ Zc : ℝ} (hZ₁ : 0 ≤ Z₁) (hZc : 0 < Zc)
    (hI : I = F * ((Z₁ : ℂ) * (Complex.exp k' * (1 + η')))) (hJ : J0' = (Zc : ℂ) * (Complex.exp k * (1 + η)))
    (hη : ‖η‖ ≤ 1 / 2) (hη' : ‖η'‖ ≤ 1 / 2) :
    ‖I‖ ≤ 3 * ‖F‖ * (Z₁ / Zc) * Real.exp ‖k' - k‖ * ‖J0'‖ := by
  have h1 : ‖1 + η'‖ ≤ 3 / 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have h2 : 1 / 2 ≤ ‖1 + η‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-η)
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  have hJn : ‖J0'‖ = Zc * (‖Complex.exp k‖ * ‖1 + η‖) := by
    rw [hJ, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hZc.le]
  have hIn : ‖I‖ = ‖F‖ * (Z₁ * (‖Complex.exp k'‖ * ‖1 + η'‖)) := by
    rw [hI, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hZ₁]
  rw [hIn, hJn]
  have hk := norm_exp_le_mul k k'
  have hE : 0 ≤ Real.exp ‖k' - k‖ := (Real.exp_pos _).le
  have hF := norm_nonneg F
  have hek := norm_nonneg (Complex.exp k)
  have hek' := norm_nonneg (Complex.exp k')
  have hn' := norm_nonneg (1 + η')
  calc ‖F‖ * (Z₁ * (‖Complex.exp k'‖ * ‖1 + η'‖))
      ≤ ‖F‖ * (Z₁ * ((‖Complex.exp k‖ * Real.exp ‖k' - k‖) * (3 / 2))) := by gcongr
    _ = 3 * ‖F‖ * (Z₁ / Zc) * Real.exp ‖k' - k‖ * (Zc * (‖Complex.exp k‖ * (1 / 2))) := by
        field_simp
    _ ≤ 3 * ‖F‖ * (Z₁ / Zc) * Real.exp ‖k' - k‖ * (Zc * (‖Complex.exp k‖ * ‖1 + η‖)) := by gcongr

/-- **The Gaussian normalization ratio.** -/
theorem gauss_ratio {G1 Z₁ Zc : ℝ} {m n : ℕ} (hn : n ≤ m) (hG : 0 < G1) (hGm : 1 ≤ G1 * Real.sqrt m)
    (hZ₁ : Z₁ ≤ G1 ^ (m - n)) (hZc : G1 ^ m / 2 ≤ Zc) : Z₁ / Zc ≤ 2 * Real.sqrt m ^ n := by
  have hGm' : 0 < G1 ^ m := pow_pos hG _
  have hZc0 : 0 < Zc := lt_of_lt_of_le (by positivity) hZc
  rw [div_le_iff₀ hZc0]
  have hs : G1⁻¹ ≤ Real.sqrt m := by
    rw [inv_le_iff_one_le_mul₀ hG]; linarith [mul_comm G1 (Real.sqrt m)]
  have hsplit : G1 ^ m = G1 ^ (m - n) * G1 ^ n := by rw [← pow_add, Nat.sub_add_cancel hn]
  calc Z₁ ≤ G1 ^ (m - n) := hZ₁
    _ = G1 ^ m * (G1⁻¹) ^ n := by rw [hsplit, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_pos hG _).ne', mul_one]
    _ ≤ G1 ^ m * Real.sqrt m ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.2 hG.le) hs n) hGm'.le
    _ = 2 * Real.sqrt m ^ n * (G1 ^ m / 2) := by ring
    _ ≤ 2 * Real.sqrt m ^ n * Zc := mul_le_mul_of_nonneg_left hZc (by positivity)

/-- **The final exponent**: the gain `e^{−c₀nm^{2ε}}` beats `(√m)^n e^{Cn}` with room `e^{−(c₀/2)nm^ε}`. -/
theorem final_exp {c₀ C ε : ℝ} (hc₀ : 0 < c₀) (hε : 0 < ε) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n : ℕ,
    Real.exp (-(c₀ * n * (m : ℝ) ^ (2 * ε))) * Real.sqrt m ^ n * Real.exp (C * n) ≤
      Real.exp (-(c₀ / 2 * n * (m : ℝ) ^ ε)) := by
  obtain ⟨m₀, hm₀⟩ := MainAux.exists_rpow_ge hε ((1 / (2 * ε) + c₀ / 2 + |C|) / c₀ + 1)
  refine ⟨max m₀ 1, fun m hm n => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hmr : (0 : ℝ) < m := by linarith
  set M := (m : ℝ) ^ ε with hM
  have hMge := hm₀ m (by omega)
  have hM1 : 1 ≤ M := Real.one_le_rpow hm1 hε.le
  have hM2 : (m : ℝ) ^ (2 * ε) = M ^ 2 := by
    rw [hM, ← Real.rpow_natCast, ← Real.rpow_mul hmr.le]; ring_nf
  -- `log √m ≤ M/(2ε)`
  have hlog : Real.log (Real.sqrt m) ≤ M / (2 * ε) := by
    rw [Real.log_sqrt hmr.le]
    have := Real.log_le_rpow_div hmr.le hε
    rw [← hM] at this
    calc Real.log m / 2 ≤ M / ε / 2 := by linarith
      _ = M / (2 * ε) := by field_simp
  have hsq : Real.sqrt m = Real.exp (Real.log (Real.sqrt m)) :=
    (Real.exp_log (Real.sqrt_pos.2 hmr)).symm
  -- the per-unit inequality
  have hunit : -(c₀ * M ^ 2) + Real.log (Real.sqrt m) + C ≤ -(c₀ / 2 * M) := by
    have h1 : (1 / (2 * ε) + c₀ / 2 + |C|) ≤ c₀ * M := by
      have := mul_le_mul_of_nonneg_left hMge hc₀.le
      rw [mul_add, mul_div_cancel₀ _ hc₀.ne'] at this
      linarith
    have h2 : (1 / (2 * ε) + c₀ / 2 + |C|) * M ≤ c₀ * M ^ 2 := by
      calc (1 / (2 * ε) + c₀ / 2 + |C|) * M ≤ c₀ * M * M := mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = c₀ * M ^ 2 := by ring
    have h3 : M / (2 * ε) = 1 / (2 * ε) * M := by ring
    have h4 : |C| ≤ |C| * M := le_mul_of_one_le_right (abs_nonneg _) hM1
    have h5 := le_abs_self C
    nlinarith
  rw [hM2, hsq, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_left hunit hn0]

end IBoundAux

end RegularSampling.IM
