/-
  **[IM] Corollary `Ibound`** (Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731, §4.3): for a tile
  `(J, lo, hi, w)` of Theorem `MishaMagic`,
    `|∫_{cuboid} F_β(T(w + y)) dy| ≤ C′ e^{−c|J|m^ε} |det T|⁻¹ |J₀|`.
  Proof (IBOUND_PLAN.md, revised architecture): reduce `z = Tw` mod `2π` to `θ`; factor
  `F_β(θ + Tx) = F_β(θ)·e^{−τ|x|²/2}·exp(R̃(TPx))` (`TileInt`), add Gaussian dummies on `J` (`TileFub`), apply the
  generic box theorem (`genbox`) to the tile and to `J₀`, compare the cumulants (`TileKappa`), and bound `|F_β(θ)|` by
  the edges leaving `J` (`TileGauss.tile_prod`).
-/
import RegularSampling.Analysis.IMProof.TileFinal
import RegularSampling.Analysis.IMProof.QwBounds
import RegularSampling.Analysis.IMProof.BoxingDefs

namespace RegularSampling.IM

namespace IBoundAux

open Finset Matrix MainAux MishaAux CumAux FlCAux

/-- Summing the per-order comparison bounds. -/
theorem sum_bound_aux (R : ℕ) (f : ℕ → ℝ) (K₁ K₂ : ℕ → ℝ) {S L CL n : ℝ} (hS : 0 ≤ S) (hL : L ≤ CL * n)
    (hL0 : 0 ≤ L) (hn : 0 ≤ n) (hf : ∀ r ∈ Icc 1 R, f r ≤ K₁ r * S ^ r * n + K₂ r * (r * S ^ (r - 1) * L)) :
    ∑ r ∈ Icc 1 R, f r ≤ (∑ r ∈ Icc 1 R, (|K₁ r| * S ^ r + |K₂ r| * (r * S ^ (r - 1) * CL))) * n := by
  rw [sum_mul]
  refine sum_le_sum fun r hr => (hf r hr).trans ?_
  have hSr : 0 ≤ S ^ r := pow_nonneg hS _
  have hSr1 : 0 ≤ (r : ℝ) * S ^ (r - 1) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hS _)
  have h1 : K₁ r * S ^ r * n ≤ |K₁ r| * S ^ r * n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hSr) hn
  have h2 : K₂ r * (r * S ^ (r - 1) * L) ≤ |K₂ r| * (r * S ^ (r - 1) * (CL * n)) :=
    calc K₂ r * (r * S ^ (r - 1) * L) ≤ |K₂ r| * (r * S ^ (r - 1) * L) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hSr1 hL0)
      _ ≤ |K₂ r| * (r * S ^ (r - 1) * (CL * n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hSr1) (abs_nonneg _)
  calc K₁ r * S ^ r * n + K₂ r * (r * S ^ (r - 1) * L)
      ≤ |K₁ r| * S ^ r * n + |K₂ r| * (r * S ^ (r - 1) * (CL * n)) := add_le_add h1 h2
    _ = (|K₁ r| * S ^ r + |K₂ r| * (r * S ^ (r - 1) * CL)) * n := by ring

set_option maxHeartbeats 4000000 in
/-- **[IM] Corollary `Ibound`.** -/
theorem ibound_proof (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C)
    (κ : ℝ) (hκ : 1 ≤ κ) (K : ℝ) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∃ c > 0, ∃ C' : ℝ,
    ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      ∀ T, GoodT (Qw G β) (bigLambda G y * m) K T →
        ∀ (J : Finset (Fin m)) (lo hi w : Fin m → ℝ), 1 ≤ J.card →
          (∀ j, j ∉ J → -(4 / 3 * rho G y ε) ≤ lo j ∧ lo j ≤ -(rho G y ε / 3) ∧ rho G y ε / 3 ≤ hi j ∧
            hi j ≤ 4 / 3 * rho G y ε) →
          (∃ x ∈ cellB ((2 * Real.pi) • T⁻¹), ∀ j, |w j - x j| ≤ rho G y ε / 3) →
          (∀ j, j ∉ J → w j = 0) → (∀ j ∈ J, rho G y ε / (9 * κ ^ 2) < |w j|) →
          ∑ j ∈ J, w j ^ 2 ≤ 2 * ((m : ℝ) ^ (-σ + ε) / bigLambda G y) →
            ‖sliceInt (fun φ => FourierAux.Fbeta G y β (T *ᵥ φ)) J lo hi w‖ ≤
              C' * Real.exp (-(c * J.card * (m : ℝ) ^ ε)) * (|T.det|⁻¹ * ‖J0 G y β T (rho G y ε)‖) := by
  /- constants -/
  obtain ⟨K', hK'1, hKK'⟩ : ∃ K', 1 ≤ K' ∧ K ≤ K' := ⟨max K 1, le_max_right _ _, le_max_left _ _⟩
  have hK'0 : 0 ≤ K' := by linarith
  obtain ⟨e6, he6⟩ : ∃ e6, e6 = Real.exp (6 * C) := ⟨_, rfl⟩
  have he61 : 1 ≤ e6 := by rw [he6]; exact Real.one_le_exp (by linarith)
  have he60 : 0 < e6 := by linarith
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, A₀ = |a| * B ^ (-(1 : ℝ) / 2) + 288 * e6 * K' ^ 3 * κ ^ 2 +
      4608 * e6 * K' ^ 5 * κ ^ 2 := ⟨_, rfl⟩
  have hA₀0 : 0 ≤ A₀ := by rw [hA₀]; positivity
  obtain ⟨ε₁, hε₁, hgen⟩ := genbox 1 le_rfl hσ0 hσ1 hB hA₀0 (by positivity : (0 : ℝ) ≤ 72 * e6) hK'0
  obtain ⟨ε₂, hε₂, hbc⟩ := box_change 1 a b σ B C hσ0 hσ1 hB hC K'
  obtain ⟨ε₃, hε₃, hρev⟩ := rho_eventually_le (a := a) (b := b) (C := C) hσ0 hB (1 / (8 * K')) (by positivity)
  refine ⟨min (min ε₁ ε₂) (min (σ / 4) ε₃), by positivity, fun ε hε hεle => ?_⟩
  have hεε₁ : ε ≤ ε₁ := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεε₂ : ε ≤ ε₂ := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε4 : ε ≤ σ / 4 := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεε₃ : ε ≤ ε₃ := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨m₁, cη, hgb⟩ := hgen ε hε hεε₁
  obtain ⟨m₂, c₂, hbc'⟩ := hbc ε hε hεε₂
  obtain ⟨m₃, hwb⟩ := Qw_weight_bounds a b σ B C hσ0 hB hC
  -- the cumulant comparison constants
  have hL2 : 2 ≤ ell1 1 σ := le_trans (by norm_num) (ell1_ge_three 1 hσ0 hσ1)
  have hTK := fun r (hr : r ∈ Icc 1 (r1 1 σ)) => tile_kappa r (ell1 1 σ) (mem_Icc.1 hr).1 hL2 K'
  choose! K₁ K₂ hKK using hTK
  obtain ⟨W, hW⟩ : ∃ W, W = Real.pi * K' + 1 := ⟨_, rfl⟩
  obtain ⟨CL, hCL⟩ : ∃ CL, CL = 144 * e6 * K' * W + K' ^ 3 * e6 * (|a| + 1 + 144 * e6) * W +
      32 * e6 ^ 2 * K' ^ 6 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = |a| + 1 + 144 * e6 * K' ^ 3 * κ ^ 2 + 16 * Real.pi * e6 + 72 * e6 := ⟨_, rfl⟩
  obtain ⟨CS, hCS⟩ : ∃ CS, CS = ∑ r ∈ Icc 1 (r1 1 σ), (|K₁ r| * S ^ r + |K₂ r| * (r * S ^ (r - 1) * CL)) :=
    ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = Real.exp (-(6 * C)) / (1296 * Real.pi ^ 2 * (κ ^ 2 * K') ^ 2) := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by rw [hc₀]; positivity
  obtain ⟨m₄, hfin⟩ := final_exp (C := CS) hc₀0 hε
  -- asymptotic conditions
  obtain ⟨m₅, hm₅⟩ := hρev ε hε hεε₃
  obtain ⟨m₆, hm₆⟩ := eventually_rpow_le (a := -σ - ε) (by linarith) (c := 1 / (648 * κ ^ 4 * K' ^ 2))
    (by positivity)
  obtain ⟨m₇, hm₇⟩ := eventually_rpow_le (a := -σ + ε) (by linarith) (c := 3 / (12800 * e6 * K' ^ 2))
    (by positivity)
  obtain ⟨m₈, hm₈⟩ := exists_rpow_ge (σ := 1 / 2) (by norm_num)
    (|a| + 288 * e6 * K' ^ 3 * κ ^ 2 + 4608 * e6 * K' ^ 5 * κ ^ 2 + 1)
  obtain ⟨m₉, hm₉⟩ := eventually_rpow_mul_exp_le 1 (c := 1 / 2) (ε := 2 * ε) (δ := 1 / 4) (by norm_num)
    (by linarith) (by norm_num)
  obtain ⟨m₁₀, hm₁₀⟩ := exists_nat_gt (2 * |cη| + 1)
  obtain ⟨m₁₁, hm₁₁⟩ := exists_rpow_ge hσ0 (1 / B)
  refine ⟨max (max (max m₁ m₂) (max m₃ m₄)) (max (max m₅ m₆) (max (max m₇ m₈) (max (max m₉ m₁₀) (max m₁₁ 24)))),
    c₀ / 2, by positivity, 6, fun m hm G y β hcore T hT J lo hi w hJ1 hbox hnear hsupp hbig hV => ?_⟩
  /- the instance -/
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm24 : (24 : ℝ) ≤ m := by exact_mod_cast (by omega : 24 ≤ m)
  have hT' : GoodT (Qw G β) (bigLambda G y * m) K' T := GoodT.mono hT hKK'
  have hdet : T.det ≠ 0 := goodT_det_ne hT
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, bigLambda G y = Λ := ⟨_, rfl⟩
  have hρL : rho G y ε = rhoL Λ m ε := by rw [rho_eq_rhoL, hΛ]
  have hΛlo : B * (m : ℝ) ^ (σ - 1) ≤ Λ := hΛ ▸ hcore.lam
  have hΛ1 : Λ ≤ 1 := by
    have h1 := bigLambda_le_density G y hcore.le_host
    have h2 := density_nonneg G y
    rw [← hΛ]; linarith [h1.2]
  obtain ⟨hΛ0, hρ0, hρle, hρge, hΛρ⟩ := rhoL_facts (ε := ε) hB hmpos hΛlo hΛ1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, rhoL Λ m ε = ρ := ⟨_, rfl⟩
  rw [hρ] at hρ0 hρle hρge hΛρ
  rw [hρL, hρ] at hbox hnear hbig ⊢
  rw [hΛ] at hV hT'
  have hρK : ρ ≤ 1 / (8 * K') := by
    have := (hm₅ m (by omega) G y β hcore).2
    rwa [hρL, hρ] at this
  have hρ1 : ρ ≤ 1 / 8 := hρK.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  -- `τ = Λm ≥ 1`
  have hτ1 : 1 ≤ Λ * m := by
    have h1 := hm₁₁ m (by omega)
    have h2 : (m : ℝ) ^ (σ - 1) * m = (m : ℝ) ^ σ := by
      rw [Real.rpow_sub_one hmr.ne', div_mul_cancel₀ _ hmr.ne']
    have h3 : B * (m : ℝ) ^ σ ≤ Λ * m := by
      rw [← h2, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hΛlo hmr.le
    have h4 : 1 ≤ B * (m : ℝ) ^ σ := by
      rw [div_le_iff₀ hB] at h1; linarith
    linarith
  have hτ0 : 0 < Λ * m := by linarith
  have hTQT : T.transpose * Qw G β * T = (Λ * m) • (1 : Matrix (Fin m) (Fin m) ℝ) :=
    goodT_TQT hT' hτ0.ne'
  -- weights
  have hl : ∀ j k, lam β j k * (1 - lam β j k) ≤ e6 * Λ := fun j k => by
    have := (hwb m (by omega) G y β hcore j k).2; rwa [← he6, hΛ] at this
  have hlo : ∀ j k, Real.exp (-(6 * C)) * Λ ≤ lam β j k * (1 - lam β j k) := fun j k => by
    have := (hwb m (by omega) G y β hcore j k).1; rwa [hΛ] at this
  have he : 0 ≤ e6 * Λ := by positivity
  have hδ : ∀ j, |delta G y β j| ≤ a := hcore.delta_inf
  -- powers of `m`
  have hpσε : (m : ℝ) ^ (-σ + ε) = (m : ℝ) ^ (-σ - ε) * (m : ℝ) ^ (2 * ε) := by
    rw [← Real.rpow_add hmr]; ring_nf
  have hpσε1 : (m : ℝ) ^ (-σ + ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm1 (by linarith)
  have hpσε2 : (m : ℝ) ^ (-σ + ε) ≤ (m : ℝ) ^ (-σ / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have hpσε3 : (m : ℝ) ^ (-σ + ε) ≤ (m : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have hp6 := hm₆ m (by omega)
  have hpe0 : 0 < (m : ℝ) ^ ε := Real.rpow_pos_of_pos hmr _
  have hpe2 : (m : ℝ) ^ (2 * ε) = ((m : ℝ) ^ ε) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmr.le]; ring_nf
  -- the base point
  obtain ⟨x, hx, hwx⟩ := hnear
  obtain ⟨hTx, hxb⟩ := cellB_bounds hT' hdet hx
  obtain ⟨z, hz⟩ : ∃ z, T *ᵥ w = z := ⟨_, rfl⟩
  obtain ⟨hzout, hzsum, hwz⟩ := z_bounds hT' hdet hmpos J hsupp
  rw [hz] at hzout hzsum hwz
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, ∑ j ∈ J, |w j| = S₁ := ⟨_, rfl⟩
  rw [hS₁] at hzout hzsum hwz
  have hS₁0 : 0 ≤ S₁ := hS₁ ▸ sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨hS1ρ, hS1sq, hJρ⟩ := S1_bounds J hρ0 hκ hbig hV
  rw [hS₁] at hS1ρ hS1sq
  have hwW : ∀ j, |w j| ≤ W := fun j => by
    have h1 := hwx j
    have h2 := hxb j
    have h3 : |w j| ≤ |x j| + |w j - x j| := by
      have := abs_add_le (x j) (w j - x j); rwa [add_sub_cancel] at this
    rw [hW]; linarith
  have hS1W : S₁ ≤ J.card * W := hS₁ ▸ S1_le_card J hwW
  have hzpi : ∀ j, |z j| ≤ Real.pi + K' * (ρ / 3) := fun j => by
    have e : z = T *ᵥ x + T *ᵥ (w - x) := by rw [← mulVec_add, add_sub_cancel, hz]
    rw [e, Pi.add_apply]
    refine (abs_add_le _ _).trans (add_le_add (hTx j) ?_)
    exact mulVec_abs_le' (by positivity) hT'.row (fun k => hwx k) j
  /- sizes -/
  have hΛS1ρ : Λ * S₁ * ρ ≤ 18 * κ ^ 2 * (m : ℝ) ^ (-σ + ε) := by
    have h := hS1ρ
    rw [show 9 * κ ^ 2 * (2 * ((m : ℝ) ^ (-σ + ε) / Λ)) = 18 * κ ^ 2 * (m : ℝ) ^ (-σ + ε) / Λ by ring,
      le_div_iff₀ hΛ0] at h
    linarith
  have hΛS1sq : Λ * S₁ ^ 2 ≤ 2 * J.card := by
    have h := hS1sq
    rw [show (J.card : ℝ) * (2 * ((m : ℝ) ^ (-σ + ε) / Λ)) = 2 * J.card * (m : ℝ) ^ (-σ + ε) / Λ by ring,
      le_div_iff₀ hΛ0] at h
    have : 2 * (J.card : ℝ) * (m : ℝ) ^ (-σ + ε) ≤ 2 * J.card :=
      mul_le_of_le_one_right (by positivity) hpσε1
    linarith
  -- `S₁ ≤ 18κ² m^{−σ−ε} mρ`
  have hS1m : S₁ ≤ 18 * κ ^ 2 * (m : ℝ) ^ (-σ - ε) * m * ρ := by
    have h : Λ * ρ * S₁ ≤ Λ * ρ * (18 * κ ^ 2 * (m : ℝ) ^ (-σ - ε) * m * ρ) := by
      have e : Λ * ρ * (18 * κ ^ 2 * (m : ℝ) ^ (-σ - ε) * m * ρ) =
          18 * κ ^ 2 * (m : ℝ) ^ (-σ - ε) * (Λ * m * ρ ^ 2) := by ring
      have e2 : 18 * κ ^ 2 * (m : ℝ) ^ (-σ - ε) * (m : ℝ) ^ (2 * ε) = 18 * κ ^ 2 * (m : ℝ) ^ (-σ + ε) := by
        rw [hpσε]; ring
      rw [e, hΛρ, e2]
      linarith
    exact le_of_mul_le_mul_left h (by positivity)
  have hS1m' : K' * S₁ / m ≤ ρ / (36 * κ ^ 2 * K') := by
    rw [div_le_div_iff₀ hmr (by positivity)]
    have h1 : 648 * κ ^ 4 * K' ^ 2 * (m : ℝ) ^ (-σ - ε) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hp6; linarith
    calc K' * S₁ * (36 * κ ^ 2 * K') = 36 * κ ^ 2 * K' ^ 2 * S₁ := by ring
      _ ≤ 36 * κ ^ 2 * K' ^ 2 * (18 * κ ^ 2 * (m : ℝ) ^ (-σ - ε) * m * ρ) :=
          mul_le_mul_of_nonneg_left hS1m (by positivity)
      _ = 648 * κ ^ 4 * K' ^ 2 * (m : ℝ) ^ (-σ - ε) * (ρ * m) := by ring
      _ ≤ 1 * (ρ * m) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ρ * m := one_mul _
  have hKK2 : K' ≤ K' ^ 2 := by nlinarith
  have hκ2 : 1 ≤ κ ^ 2 := by nlinarith
  have hS1m'' : K' * (K' * S₁ / m) ≤ ρ / (18 * κ ^ 2) := by
    have := mul_le_mul_of_nonneg_left hS1m' hK'0
    calc K' * (K' * S₁ / m) ≤ K' * (ρ / (36 * κ ^ 2 * K')) := this
      _ = ρ / (36 * κ ^ 2) := by field_simp
      _ ≤ ρ / (18 * κ ^ 2) := div_le_div_of_nonneg_left hρ0.le (by positivity) (by linarith)
  -- `|J| + 3 ≤ m/2`
  have hJm : (J.card : ℝ) + 3 ≤ m / 2 := by
    have h := hJρ
    rw [show 81 * κ ^ 4 * (2 * ((m : ℝ) ^ (-σ + ε) / Λ)) = 162 * κ ^ 4 * (m : ℝ) ^ (-σ + ε) / Λ by ring,
      le_div_iff₀ hΛ0, hpσε] at h
    -- `|J| (Λ m ρ²) ≤ 162 κ⁴ m^{−σ−ε} m^{2ε} m`
    have h2 : (J.card : ℝ) * (m : ℝ) ^ (2 * ε) ≤ 162 * κ ^ 4 * (m : ℝ) ^ (-σ - ε) * m * (m : ℝ) ^ (2 * ε) := by
      calc (J.card : ℝ) * (m : ℝ) ^ (2 * ε) = (J.card * ρ ^ 2 * Λ) * m := by rw [← hΛρ]; ring
        _ ≤ (162 * κ ^ 4 * ((m : ℝ) ^ (-σ - ε) * (m : ℝ) ^ (2 * ε))) * m := mul_le_mul_of_nonneg_right h hmr.le
        _ = 162 * κ ^ 4 * (m : ℝ) ^ (-σ - ε) * m * (m : ℝ) ^ (2 * ε) := by ring
    have h3 : (J.card : ℝ) ≤ 162 * κ ^ 4 * (m : ℝ) ^ (-σ - ε) * m :=
      le_of_mul_le_mul_right h2 (Real.rpow_pos_of_pos hmr _)
    have h4 : 162 * κ ^ 4 * (m : ℝ) ^ (-σ - ε) ≤ 1 / 4 := by
      have hp6' := hp6
      rw [le_div_iff₀ (by positivity)] at hp6'
      have hpos := Real.rpow_pos_of_pos hmr (-σ - ε)
      have : 648 * κ ^ 4 * (m : ℝ) ^ (-σ - ε) ≤ 648 * κ ^ 4 * (m : ℝ) ^ (-σ - ε) * K' ^ 2 :=
        le_mul_of_one_le_right (by positivity) (by nlinarith)
      linarith
    have h5 : 162 * κ ^ 4 * (m : ℝ) ^ (-σ - ε) * m ≤ m / 4 := by
      have := mul_le_mul_of_nonneg_right h4 hmr.le; linarith
    linarith
  have hJm' : J.card ≤ m := by
    have : (J.card : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hJm3 : J.card + 3 ≤ m := by
    have : ((J.card + 3 : ℕ) : ℝ) ≤ m := by push_cast; linarith
    exact_mod_cast this
  -- `ΛS₁ ≤ 18κ²√τ` and `ΛS₁ ≤ 18κ²√m`
  have hρτ : ρ * Real.sqrt (Λ * m) = (m : ℝ) ^ ε := by
    have h1 : (ρ * Real.sqrt (Λ * m)) ^ 2 = ((m : ℝ) ^ ε) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hτ0.le, ← hpe2, ← hΛρ]; ring
    have h2 : 0 ≤ ρ * Real.sqrt (Λ * m) := by positivity
    nlinarith [sq_nonneg (ρ * Real.sqrt (Λ * m) - (m : ℝ) ^ ε), sq_nonneg (ρ * Real.sqrt (Λ * m) + (m : ℝ) ^ ε)]
  have hΛSτ : Λ * S₁ ≤ 18 * κ ^ 2 * Real.sqrt (Λ * m) := by
    have h1 : Λ * S₁ * (m : ℝ) ^ ε ≤ 18 * κ ^ 2 * Real.sqrt (Λ * m) * (m : ℝ) ^ ε := by
      calc Λ * S₁ * (m : ℝ) ^ ε = Λ * S₁ * ρ * Real.sqrt (Λ * m) := by rw [← hρτ]; ring
        _ ≤ 18 * κ ^ 2 * (m : ℝ) ^ ε * Real.sqrt (Λ * m) :=
            mul_le_mul_of_nonneg_right (hΛS1ρ.trans (by nlinarith)) (Real.sqrt_nonneg _)
        _ = 18 * κ ^ 2 * Real.sqrt (Λ * m) * (m : ℝ) ^ ε := by ring
    exact le_of_mul_le_mul_right h1 hpe0
  have hΛSm : Λ * S₁ ≤ 18 * κ ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : Λ * S₁ * (m : ℝ) ^ (-(1 : ℝ) / 2 + ε) ≤ 18 * κ ^ 2 * (m : ℝ) ^ ε :=
      (mul_le_mul_of_nonneg_left hρge (by positivity)).trans (hΛS1ρ.trans (by nlinarith))
    have e : (m : ℝ) ^ ε = (m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
      rw [← Real.rpow_add hmr]; ring_nf
    rw [e, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hmr _)
  /- the reduced base point `θ ≡ z` mod `2π` -/
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin m → ℝ, (fun j => wrapPi (z j)) = θ := ⟨_, rfl⟩
  have hθbox : θ ∈ FourierAux.box := hθ ▸ wrap_mem_box z
  have hθπ : ∀ j, |θ j| ≤ Real.pi := fun j => by rw [← hθ]; exact abs_wrapPi_le_pi (z j)
  have hθz : ∀ j, |θ j| ≤ |z j| := fun j => by rw [← hθ]; exact abs_wrapPi_le (z j)
  have hX₀ : 0 ≤ K' * S₁ / m := by positivity
  have hout : ∀ j, j ∉ J → |θ j| ≤ K' * S₁ / m := fun j hj =>
    (hθz j).trans ((hzout j hj).trans (le_of_eq (by ring)))
  have hsum : ∑ j, |θ j| ≤ K' * S₁ := (sum_le_sum fun j _ => hθz j).trans hzsum
  obtain ⟨t, ht⟩ : ∃ t, ρ / (18 * (κ ^ 2 * K')) = t := ⟨_, rfl⟩
  have hκK : 1 ≤ κ ^ 2 * K' := by nlinarith
  have ht0 : 0 ≤ t := by rw [← ht]; positivity
  have htρ : t ≤ ρ := by rw [← ht]; exact div_le_self hρ0.le (by linarith)
  have hKρ : K' * ρ ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hρK hK'0
    rwa [show K' * (1 / (8 * K')) = 1 / 8 by field_simp] at this
  have htπ : t ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hJθ : ∀ j ∈ J, t < |θ j| := fun j hj => by
    have h1 := hbig j hj
    have h2 := hwz j
    have h3 : t < |z j| := by
      have e : K' / m * (K' * S₁) = K' * (K' * S₁ / m) := by ring
      rw [e] at h2
      have e2 : ρ / (9 * κ ^ 2) = ρ / (18 * κ ^ 2) + ρ / (18 * κ ^ 2) := by field_simp; ring
      have h4 : ρ / (18 * κ ^ 2) < K' * |z j| := by linarith
      rw [div_lt_iff₀ (by positivity)] at h4
      rw [← ht, div_lt_iff₀ (by positivity)]
      linarith [show K' * |z j| * (18 * κ ^ 2) = |z j| * (18 * (κ ^ 2 * K')) by ring]
    rw [← hθ]
    exact lt_abs_wrapPi h3 (hzpi j) (by linarith [Real.pi_gt_three])
  have hθout2 : ∀ j, j ∉ J → |θ j| ≤ t / 2 := fun j hj => by
    refine (hout j hj).trans (hS1m'.trans (le_of_eq ?_))
    rw [← ht]; field_simp; ring
  /- the regime of every edge -/
  have hzV : ∀ j, |z j| ≤ K' * Real.sqrt (2 * ((m : ℝ) ^ (-σ + ε) / Λ)) := fun j => by
    rw [← hz]
    exact mulVec_abs_le' (Real.sqrt_nonneg _) hT'.row
      (fun k => Real.abs_le_sqrt ((abs_le_sqrt_sum J hsupp k).trans hV)) j
  have hreg : ∀ p ∈ FourierAux.edges G, Regime (lam β p.1 p.2) (θ p.1 + θ p.2) := fun p _ =>
    regime_of (hl p.1 p.2) fun hd => by
      have hΛd : 3 / (16 * e6) < Λ := by rw [div_lt_iff₀ (by positivity)]; linarith
      have h7 := hm₇ m (by omega)
      have hV' : K' ^ 2 * (2 * ((m : ℝ) ^ (-σ + ε) / Λ)) ≤ 1 / 400 := by
        rw [show K' ^ 2 * (2 * ((m : ℝ) ^ (-σ + ε) / Λ)) = 2 * K' ^ 2 * (m : ℝ) ^ (-σ + ε) / Λ by ring,
          div_le_iff₀ hΛ0]
        have h8 : 2 * K' ^ 2 * (m : ℝ) ^ (-σ + ε) ≤ 3 / (6400 * e6) := by
          have := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ 2 * K' ^ 2)
          rwa [show 2 * K' ^ 2 * (3 / (12800 * e6 * K' ^ 2)) = 3 / (6400 * e6) by field_simp; ring] at this
        have h9 : 3 / (6400 * e6) < 1 / 400 * Λ := by
          rw [show 3 / (6400 * e6) = 1 / 400 * (3 / (16 * e6)) by field_simp; ring]
          linarith
        linarith
      have hs : K' * Real.sqrt (2 * ((m : ℝ) ^ (-σ + ε) / Λ)) ≤ 1 / 20 := by
        rw [← Real.sqrt_sq hK'0, ← Real.sqrt_mul (sq_nonneg _),
          show (1 : ℝ) / 20 = Real.sqrt ((1 / 20) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by linarith)
      calc |θ p.1 + θ p.2| ≤ |θ p.1| + |θ p.2| := abs_add_le _ _
        _ ≤ |z p.1| + |z p.2| := add_le_add (hθz _) (hθz _)
        _ ≤ 1 / 20 + 1 / 20 := add_le_add ((hzV _).trans hs) ((hzV _).trans hs)
        _ = 1 / 10 := by norm_num
  /- the tile integral -/
  have hsmall : ∀ b ∈ cubJc J lo hi, ∀ p ∈ FourierAux.edges G,
      |(T *ᵥ extJ J b) p.1 + (T *ᵥ extJ J b) p.2| ≤ 1 := fun b hb p _ => by
    have hb' : ∀ k, |extJ J b k| ≤ 4 / 3 * ρ :=
      extJ_abs_le J (by positivity) (fun j hj => ⟨(hbox j hj).1, (hbox j hj).2.2.2⟩) hb
    have h1 := mulVec_abs_le' (by positivity) hT'.row hb' p.1
    have h2 := mulVec_abs_le' (by positivity) hT'.row hb' p.2
    calc |(T *ᵥ extJ J b) p.1 + (T *ᵥ extJ J b) p.2| ≤ |(T *ᵥ extJ J b) p.1| + |(T *ᵥ extJ J b) p.2| :=
          abs_add_le _ _
      _ ≤ K' * (4 / 3 * ρ) + K' * (4 / 3 * ρ) := add_le_add h1 h2
      _ ≤ 1 := by nlinarith
  have hlh : ∀ j, j ∉ J → lo j < hi j := fun j hj => by
    have := hbox j hj; linarith [this.2.1, this.2.2.1]
  have hzF : ∀ u, FourierAux.Fbeta G y β (T *ᵥ w + u) = FourierAux.Fbeta G y β (θ + u) := fun u => by
    rw [hz, ← hθ]; exact Fbeta_wrap G y β z u
  have hI := sliceInt_eq G y β T hdet hTQT J lo hi w θ (r := ρ) hρ0 hlh hzF hreg hsmall
  /- `genbox` for the tile and for `J₀` -/
  have hm₁' : m ≥ m₁ := by omega
  have hRGt := rgHyp_tile (y := y) (a := a) hT' J he hl hreg hX₀ hout hsum hmpos hδ
  have eαB : 4 * e6 * K' ^ 2 * Λ * (m * (K' * S₁ / m) + 3 * (K' * S₁)) = 16 * e6 * K' ^ 3 * (Λ * S₁) := by
    field_simp; ring
  have eγB : 64 * e6 * K' ^ 4 * Λ * (m * (K' * S₁ / m) + 3 * (K' * S₁)) = 256 * e6 * K' ^ 5 * (Λ * S₁) := by
    field_simp; ring
  have h8 := hm₈ m (by omega)
  have hsqm : (m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2) = m := by
    rw [← Real.rpow_add hmr]; norm_num
  have hsq1 : 1 ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hm1 (by norm_num)
  have hΛS0 : 0 ≤ Λ * S₁ := by positivity
  have hκK3 : 0 ≤ e6 * K' ^ 3 * κ ^ 2 := by positivity
  have hκK5 : 0 ≤ e6 * K' ^ 5 * κ ^ 2 := by positivity
  have haLm : a + 16 * e6 * K' ^ 3 * (Λ * S₁) ≤ m := by
    have h1 : 16 * e6 * K' ^ 3 * (Λ * S₁) ≤ 288 * e6 * K' ^ 3 * κ ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 2) := by
      have := mul_le_mul_of_nonneg_left hΛSm (by positivity : (0 : ℝ) ≤ 16 * e6 * K' ^ 3); linarith
    have h2 : a ≤ |a| * (m : ℝ) ^ ((1 : ℝ) / 2) :=
      (le_abs_self a).trans (le_mul_of_one_le_right (abs_nonneg _) hsq1)
    have h3 : (|a| + 288 * e6 * K' ^ 3 * κ ^ 2) * (m : ℝ) ^ ((1 : ℝ) / 2) ≤ m :=
      calc (|a| + 288 * e6 * K' ^ 3 * κ ^ 2) * (m : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = m := hsqm
    linarith
  have hγLm : 256 * e6 * K' ^ 5 * (Λ * S₁) ≤ m := by
    have h1 : 256 * e6 * K' ^ 5 * (Λ * S₁) ≤ 4608 * e6 * K' ^ 5 * κ ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 2) := by
      have := mul_le_mul_of_nonneg_left hΛSm (by positivity : (0 : ℝ) ≤ 256 * e6 * K' ^ 5); linarith
    have h3 : (4608 * e6 * K' ^ 5 * κ ^ 2) * (m : ℝ) ^ ((1 : ℝ) / 2) ≤ m :=
      calc (4608 * e6 * K' ^ 5 * κ ^ 2) * (m : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg a]) (by positivity)
        _ = m := hsqm
    linarith
  have haρ : a * ρ ≤ |a| * B ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (-σ / 2 + ε) := by
    calc a * ρ ≤ |a| * ρ := mul_le_mul_of_nonneg_right (le_abs_self a) hρ0.le
      _ ≤ |a| * (B ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (-σ / 2 + ε)) :=
          mul_le_mul_of_nonneg_left hρle (abs_nonneg _)
      _ = |a| * B ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (-σ / 2 + ε) := by ring
  have hpσ2 : 0 ≤ (m : ℝ) ^ (-σ / 2 + ε) := (Real.rpow_pos_of_pos hmr _).le
  have hαρ : 16 * e6 * K' ^ 3 * (Λ * S₁) * ρ ≤ 288 * e6 * K' ^ 3 * κ ^ 2 * (m : ℝ) ^ (-σ / 2 + ε) := by
    have := mul_le_mul_of_nonneg_left (hΛS1ρ.trans (mul_le_mul_of_nonneg_left hpσε2 (by positivity)))
      (by positivity : (0 : ℝ) ≤ 16 * e6 * K' ^ 3)
    linarith
  have hγρ : 256 * e6 * K' ^ 5 * (Λ * S₁) * ρ ≤ 4608 * e6 * K' ^ 5 * κ ^ 2 * (m : ℝ) ^ (-σ / 2 + ε) := by
    have := mul_le_mul_of_nonneg_left (hΛS1ρ.trans (mul_le_mul_of_nonneg_left hpσε2 (by positivity)))
      (by positivity : (0 : ℝ) ≤ 256 * e6 * K' ^ 5)
    linarith
  have hA₀e : A₀ * (m : ℝ) ^ (-σ / 2 + ε) = |a| * B ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (-σ / 2 + ε) +
      288 * e6 * K' ^ 3 * κ ^ 2 * (m : ℝ) ^ (-σ / 2 + ε) + 4608 * e6 * K' ^ 5 * κ ^ 2 * (m : ℝ) ^ (-σ / 2 + ε) := by
    rw [hA₀]; ring
  have hA1 : 0 ≤ |a| * B ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (-σ / 2 + ε) := by positivity
  have hA2 : 0 ≤ 288 * e6 * K' ^ 3 * κ ^ 2 * (m : ℝ) ^ (-σ / 2 + ε) := by positivity
  have hA3 : 0 ≤ 4608 * e6 * K' ^ 5 * κ ^ 2 * (m : ℝ) ^ (-σ / 2 + ε) := by positivity
  obtain ⟨η', hη'b, hη'eq⟩ := hgb m hm₁' Λ (FourierAux.edges G) (linR G y β θ (PiM T J)) (gamR G β θ (PiM T J))
    (fun q => lamT β θ q.1 q.2) (a + 4 * e6 * K' ^ 2 * Λ * (m * (K' * S₁ / m) + 3 * (K' * S₁)))
    (64 * e6 * K' ^ 4 * Λ * (m * (K' * S₁ / m) + 3 * (K' * S₁))) (T * Pm J)
    (fun j => if j ∈ J then -ρ else lo j) (fun j => if j ∈ J then ρ else hi j)
    hΛlo hΛ1 hRGt (by rw [eαB]; exact haLm) (by rw [eγB]; exact hγLm)
    (by rw [hρ, eαB, add_mul]; linarith) (by rw [hρ, eγB]; linarith)
    (fun j => (mul_Pm_row T J j).trans (hT'.row j)) (fun k => (mul_Pm_col T J k).trans (hT'.col k))
    (fun j => by
      rw [hρ]
      split_ifs with hj
      · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · have := hbox j hj; exact ⟨by linarith, this.2.1, this.2.2.1, by linarith⟩)
  have hαB0 : 0 ≤ 16 * e6 * K' ^ 3 * (Λ * S₁) := by positivity
  obtain ⟨η₀, hη₀b, hη₀eq⟩ := hgb m hm₁' Λ (FourierAux.edges G) (fun j => Complex.I * delta G y β j)
    (fun _ _ => 0) (fun q => (lam β q.1 q.2 : ℂ)) a 0 T (fun _ => -ρ) (fun _ => ρ) hΛlo hΛ1
    (rgHyp_base he hl hδ) (by linarith) (by positivity) (by rw [hρ]; linarith) (by rw [zero_mul]; positivity)
    hT'.row hT'.col (fun j => by rw [hρ]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
  have hηsmall : ∀ η : ℂ, ‖η‖ ≤ cη * (m : ℝ) ^ (-((1 : ℕ) : ℝ)) → ‖η‖ ≤ 1 / 2 := fun η hη => by
    refine hη.trans ?_
    have h10 : 2 * |cη| + 1 < m := lt_of_lt_of_le hm₁₀ (by exact_mod_cast (by omega : m₁₀ ≤ m))
    rw [Nat.cast_one, Real.rpow_neg_one]
    calc cη * (m : ℝ)⁻¹ ≤ |cη| * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ 1 / 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hmr]; linarith [abs_nonneg cη]
  /- `J₀` as a truncated Gaussian expectation -/
  have hJ0 := hbc' m (by omega) G y β hcore T (by rw [hΛ]; exact hT')
  beta_reduce at hJ0
  rw [hρL, hρ, hΛ] at hJ0
  obtain ⟨Zc, hZc⟩ : ∃ Zc, ∫ x in cube m ρ, gwt (Λ * m) x = Zc := ⟨_, rfl⟩
  rw [hZc] at hJ0
  have hE0 : Ehat (Λ * m) ρ (fun φ => Complex.exp (Rfull G y β (T *ᵥ φ))) =
      Eset (Λ * m) (DaughterAux.box (fun _ => -ρ) (fun _ => ρ)) (fun x => Complex.exp (RG (FourierAux.edges G)
        (fun j => Complex.I * delta G y β j) (fun _ _ => 0) (fun q => (lam β q.1 q.2 : ℂ)) (T *ᵥ x))) := by
    rw [ehat_eq_eset, cube_eq_box]
    simp only [Rfull_eq_RG]
  rw [hE0, hη₀eq] at hJ0
  /- the norm chain -/
  obtain ⟨Z₁, hZ₁⟩ : ∃ Z₁, ∫ b in cubJc J lo hi, gwt (Λ * m) (extJ J b) = Z₁ := ⟨_, rfl⟩
  rw [hZ₁] at hI
  rw [boxJ_eq] at hI
  unfold RT at hI
  rw [hη'eq] at hI
  have hdet' : ((|T.det| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (abs_pos.2 hdet).ne'
  have hJ0' := congrArg (fun z : ℂ => z / ((|T.det| : ℝ) : ℂ)) hJ0
  rw [Complex.ofReal_mul, mul_assoc, mul_div_cancel_left₀ _ hdet'] at hJ0'
  have hZ₁0 : 0 ≤ Z₁ := hZ₁ ▸ MeasureTheory.setIntegral_nonneg
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun b _ => (Real.exp_pos _).le
  have hZc0 : 0 < Zc := hZc ▸ integral_cube_gwt_pos (Λ * m) hρ0
  have hch := norm_chain hZ₁0 hZc0 hI hJ0' (hηsmall η₀ hη₀b) (hηsmall η' hη'b)
  have hJn : ‖(∫ t in B0 T ρ, FourierAux.Fbeta G y β t) / ((|T.det| : ℝ) : ℂ)‖ =
      |T.det|⁻¹ * ‖J0 G y β T ρ‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _), div_eq_inv_mul]; rfl
  rw [hJn] at hch
  /- the product bound -/
  have hprod : ‖FourierAux.Fbeta G y β θ‖ ≤ Real.exp (-(c₀ * J.card * (m : ℝ) ^ (2 * ε))) := by
    have h1 := tile_prod G hcore.host y β θ hθbox J (wlo := Real.exp (-(6 * C)) * Λ) (by positivity) hlo ht0 htπ
      hJθ hθout2 hJm3
    have h2 := prod_exp_le (wlo := Real.exp (-(6 * C)) * Λ) (m := (m : ℝ)) (n := (J.card : ℝ)) (t := t) (ρ := ρ)
      (c₀ := κ ^ 2 * K') hΛ0 rfl (Real.exp_pos _).le hJm (Nat.cast_nonneg _) ht.symm (by positivity)
    rw [hΛρ, ← hc₀] at h2
    exact h1.trans h2
  /- the Gaussian normalizations -/
  have hratio : Z₁ / Zc ≤ 2 * Real.sqrt m ^ J.card := by
    have hG1 := G1_eq hτ0
    have hGpos : 0 < ∫ t : ℝ, Real.exp (-(Λ * m * t ^ 2) / 2) := by rw [hG1]; positivity
    have hGm : 1 ≤ (∫ t : ℝ, Real.exp (-(Λ * m * t ^ 2) / 2)) * Real.sqrt m := by
      rw [hG1, ← Real.sqrt_mul (by positivity)]
      refine Real.one_le_sqrt.2 ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hτ0]
      nlinarith [Real.pi_gt_three]
    have hsm : 4 * m * Real.exp (-(Λ * m * ρ ^ 2) / 2) ≤ 1 := by
      have h9 := hm₉ m (by omega)
      rw [Real.rpow_one] at h9
      rw [hΛρ, show -((m : ℝ) ^ (2 * ε)) / 2 = -(1 / 2 * (m : ℝ) ^ (2 * ε)) by ring]
      linarith
    exact gauss_ratio hJm' hGpos hGm (hZ₁ ▸ cubJc_gwt_le hτ0 J lo hi)
      (hZc ▸ cube_gwt_ge hτ0 hρ0.le hmpos hsm)
  /- the cumulant comparison -/
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hS1 : 1 ≤ S := by
    rw [hS]; have : 0 ≤ 144 * e6 * K' ^ 3 * κ ^ 2 + 16 * Real.pi * e6 + 72 * e6 := by positivity
    linarith [abs_nonneg a]
  have hS₁' : (a + 1 + 4 * e6 * K' ^ 2 * Λ * (m * (K' * S₁ / m) + 3 * (K' * S₁))) / (2 * Real.sqrt (Λ * m)) ≤ S :=
    (s1_le he60.le hK'0 hmpos hτ1 hΛSτ).trans (by
      rw [hS]; have : 0 ≤ 16 * Real.pi * e6 + 72 * e6 := by positivity
      linarith)
  have hS₂ : 16 * Real.pi * e6 ≤ S := by
    rw [hS]; have : 0 ≤ |a| + 1 + 144 * e6 * K' ^ 3 * κ ^ 2 + 72 * e6 := by positivity
    linarith
  have hS₃ : 72 * e6 / Real.sqrt (Λ * m) ≤ S := by
    refine (div_le_self (by positivity) (Real.one_le_sqrt.2 hτ1)).trans ?_
    rw [hS]; have : 0 ≤ |a| + 1 + 144 * e6 * K' ^ 3 * κ ^ 2 + 16 * Real.pi * e6 := by positivity
    linarith
  have hLst := Lstuff_le (a := a) he60.le hK'0 hΛ0 hmpos rfl hτ1 hS₁0 hS1W hΛS1sq
  rw [← hCL] at hLst
  have hLst0 : 0 ≤ 16 * e6 * (K' * S₁) + 128 * e6 * (K' * S₁) / Real.sqrt (Λ * m) +
      K' ^ 2 * (4 * (e6 * Λ) * m * (K' * S₁)) / (2 * Real.sqrt (Λ * m)) *
        ((a + 1 + 4 * e6 * K' ^ 2 * Λ * (m * (K' * S₁ / m) + 3 * (K' * S₁))) / (2 * Real.sqrt (Λ * m)) +
          72 * e6 / Real.sqrt (Λ * m)) := by
    have hs1p : 0 ≤ (a + 1 + 4 * e6 * K' ^ 2 * Λ * (m * (K' * S₁ / m) + 3 * (K' * S₁))) /
        (2 * Real.sqrt (Λ * m)) := by
      have ha : 0 ≤ a := (abs_nonneg _).trans (hδ ⟨0, hmpos⟩)
      positivity
    positivity
  have hcd := cumsum_diff_le (r1 1 σ)
    (fun r => cumulant (fun s => Efull (Λ * m) fun x => evalR (T *ᵥ x) (polyRG (FourierAux.edges G)
      (fun j => Complex.I * delta G y β j) (fun _ _ => 0) (fun q => (lam β q.1 q.2 : ℂ)) (ell1 1 σ)) ^ s) r)
    (fun r => cumulant (fun s => Efull (Λ * m) fun x => evalR ((T * Pm J) *ᵥ x) (polyRG (FourierAux.edges G)
      (linR G y β θ (PiM T J)) (gamR G β θ (PiM T J)) (fun q => lamT β θ q.1 q.2) (ell1 1 σ)) ^ s) r)
  have hcum := hcd.trans (sum_bound_aux (r1 1 σ) _ K₁ K₂ hS0 hLst hLst0 (Nat.cast_nonneg _)
    fun r hr => hKK r hr G y β θ (Qw G β) T (Λ * m) J Λ e6 a (K' * S₁ / m) (K' * S₁) (Λ * m) S hT' hdet hK'0
      hmpos rfl hτ1 he60 he hl hreg hX₀ hout hsum hθπ hδ hS1 hS₁' hS₂ hS₃)
  rw [← hCS] at hcum
  /- the final bound -/
  have hX : 0 ≤ |T.det|⁻¹ * ‖J0 G y β T ρ‖ := by positivity
  have hfin' := hfin m (by omega) J.card
  have hrat0 : 0 ≤ Z₁ / Zc := div_nonneg hZ₁0 hZc0.le
  refine hch.trans ?_
  calc 3 * ‖FourierAux.Fbeta G y β θ‖ * (Z₁ / Zc) * Real.exp ‖_‖ * (|T.det|⁻¹ * ‖J0 G y β T ρ‖)
      ≤ 3 * Real.exp (-(c₀ * J.card * (m : ℝ) ^ (2 * ε))) * (2 * Real.sqrt m ^ J.card) *
          Real.exp (CS * J.card) * (|T.det|⁻¹ * ‖J0 G y β T ρ‖) := by
        gcongr
    _ = 6 * (Real.exp (-(c₀ * J.card * (m : ℝ) ^ (2 * ε))) * Real.sqrt m ^ J.card * Real.exp (CS * J.card)) *
          (|T.det|⁻¹ * ‖J0 G y β T ρ‖) := by ring
    _ ≤ 6 * Real.exp (-(c₀ / 2 * J.card * (m : ℝ) ^ ε)) * (|T.det|⁻¹ * ‖J0 G y β T ρ‖) := by
        gcongr

end IBoundAux

end RegularSampling.IM
