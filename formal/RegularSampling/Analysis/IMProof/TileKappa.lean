/-
  [IM] §4.3 (Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731), Lemma `cumdifference` for the tile:
  the cumulants of the base exponent `R(TX)` and of the tile exponent `R̃(TPX)`, `X ~ N(0, τ⁻¹I)`, differ by
    `|κ_r − κ̃_r| ≤ K₁ S^r |J| + K₂ r S^{r−1}(L₂ + L₃ + L₁(s₁ + s₃))`
  (`tile_cmp` with the covariance bounds of `TileCov` and the coefficient bounds of `TileCoef`).
-/
import RegularSampling.Analysis.IMProof.TileCoef

namespace RegularSampling.IM

namespace IBoundAux

open Finset Matrix Complex FlCAux MainAux CumAux

/-- **The cumulant comparison for a tile.** -/
theorem tile_kappa (r ℓhat : ℕ) (hr : 1 ≤ r) (hℓ : 2 ≤ ℓhat) (K : ℝ) :
    ∃ K₁ K₂ : ℝ, ∀ {m : ℕ} (G : Host m) (y : Fin m → ℕ) (β θ : Fin m → ℝ) (Q T : Matrix (Fin m) (Fin m) ℝ)
      (s : ℝ) (J : Finset (Fin m)) (Λ e6 a X₀ X₃ τ S : ℝ),
      GoodT Q s K T → T.det ≠ 0 → 0 ≤ K → 0 < m → τ = Λ * m → 1 ≤ τ → 0 < e6 → 0 ≤ e6 * Λ →
      (∀ j k, lam β j k * (1 - lam β j k) ≤ e6 * Λ) →
      (∀ p ∈ FourierAux.edges G, Regime (lam β p.1 p.2) (θ p.1 + θ p.2)) → 0 ≤ X₀ →
      (∀ j, j ∉ J → |θ j| ≤ X₀) → (∑ j, |θ j| ≤ X₃) → (∀ j, |θ j| ≤ Real.pi) →
      (∀ j, |delta G y β j| ≤ a) →
      1 ≤ S → (a + 1 + 4 * e6 * K ^ 2 * Λ * (m * X₀ + 3 * X₃)) / (2 * Real.sqrt τ) ≤ S →
      16 * Real.pi * e6 ≤ S → 72 * e6 / Real.sqrt τ ≤ S →
      ‖cumulant (fun s => Efull τ fun x => evalR (T *ᵥ x) (polyRG (FourierAux.edges G)
          (fun j => Complex.I * delta G y β j) (fun _ _ => 0) (fun q => (lam β q.1 q.2 : ℂ)) ℓhat) ^ s) r -
        cumulant (fun s => Efull τ fun x => evalR ((T * Pm J) *ᵥ x) (polyRG (FourierAux.edges G)
          (linR G y β θ (PiM T J)) (gamR G β θ (PiM T J)) (fun q => lamT β θ q.1 q.2) ℓhat) ^ s) r‖ ≤
        K₁ * S ^ r * J.card + K₂ * (r * S ^ (r - 1) * (16 * e6 * X₃ + 128 * e6 * X₃ / Real.sqrt τ +
          K ^ 2 * (4 * (e6 * Λ) * m * X₃) / (2 * Real.sqrt τ) *
            ((a + 1 + 4 * e6 * K ^ 2 * Λ * (m * X₀ + 3 * X₃)) / (2 * Real.sqrt τ) + 72 * e6 / Real.sqrt τ))) := by
  obtain ⟨K₁, K₂, hcmp⟩ := tile_cmp r ℓhat hr hℓ (12 * K ^ 2)
  refine ⟨K₁, K₂, fun {m} G y β θ Q T s J Λ e6 a X₀ X₃ τ S hT hdet hK hm hτ hτ1 he6 he hl hreg hX₀ hout hsum hπ
    hδ hS1 hS₁ hS₂ hS₃ => ?_⟩
  have hτ0 : 0 < τ := by linarith
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ0
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hE : ∀ q ∈ FourierAux.edges G, q.1 < q.2 := fun q hq => (FourierAux.mem_edges.1 hq).1
  have hX₃ : 0 ≤ X₃ := (sum_nonneg fun _ _ => abs_nonneg _).trans hsum
  have ha : 0 ≤ a := (abs_nonneg _).trans (hδ ⟨0, hm⟩)
  have hαB : 0 ≤ 4 * e6 * K ^ 2 * Λ * (m * X₀ + 3 * X₃) := by
    have : 0 ≤ 4 * (e6 * Λ) * K ^ 2 * (m * X₀ + 3 * X₃) := by positivity
    linarith
  -- the two cumulants as `kappaPoly`
  have e1 := cum_polyRG_eq (FourierAux.edges G) hE (fun j => Complex.I * delta G y β j) (fun _ _ => 0)
    (fun q => (lam β q.1 q.2 : ℂ)) hτ0 T ℓhat hℓ r
  have e2' : (fun s => Efull τ fun x => evalR ((T * Pm J) *ᵥ x) (polyRG (FourierAux.edges G)
      (linR G y β θ (PiM T J)) (gamR G β θ (PiM T J)) (fun q => lamT β θ q.1 q.2) ℓhat) ^ s) =
      fun s => Efull τ fun x => evalR ((T * Pm J) *ᵥ x) (polyRG (FourierAux.edges G)
        (linR G y β θ (PiM T J)) (Bco G β θ) (fun q => lamT β θ q.1 q.2) ℓhat) ^ s := by
    have hx := fun x => evalR_polyRG_redist G y β θ T hdet J (fun q => lamT β θ q.1 q.2) ℓhat x
    simp only [hx]
  have e2 := cum_polyRG_eq (FourierAux.edges G) hE (linR G y β θ (PiM T J)) (Bco G β θ)
    (fun q => lamT β θ q.1 q.2) hτ0 (T * Pm J) ℓhat hℓ r
  rw [e1, e2', e2]
  -- the comparison
  have hPD : (τ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := Matrix.PosDef.one.smul (inv_pos.2 hτ0)
  have hEB := entryB_of_goodT hT
  set s1 := (a + 1 + 4 * e6 * K ^ 2 * Λ * (m * X₀ + 3 * X₃)) / (2 * Real.sqrt τ) with hs1
  have hs1p : 0 < s1 := by positivity
  have hs2p : 0 < 16 * Real.pi * e6 := by positivity
  have hs3p : 0 < 72 * e6 / Real.sqrt τ := by positivity
  have hcb := coefBounds_base (G := G) (y := y) ℓhat hτ hτ1 hm he6.le hl hδ (s1 := s1)
    (s2 := 16 * Real.pi * e6) (s3 := 72 * e6 / Real.sqrt τ)
    (by rw [hs1]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)) hs2p.le le_rfl
  have hct := coefBounds_tile (y := y) (a := a) hT J ℓhat hτ hτ1 hm he6.le he hl hreg hX₀ hout hsum hπ hδ
    (s1 := s1) (s2 := 16 * Real.pi * e6) (s3 := 72 * e6 / Real.sqrt τ)
    (by rw [hs1]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)) le_rfl le_rfl
  have hL1 := L1_bound (y := y) (τ := τ) hT J he hl hreg hsum (fun _ _ => 0) (Bco G β θ)
    (fun q => (lam β q.1 q.2 : ℂ)) (fun q => lamT β θ q.1 q.2)
  have hL2d := L2d_bound (G := G) (β := β) (θ := θ) (τ := τ) (fun q => (lam β q.1 q.2 : ℂ))
    (fun q => lamT β θ q.1 q.2) (fun j => Complex.I * delta G y β j) (linR G y β θ (PiM T J))
  have hL2 := L2_bound (G := G) (β := β) (θ := θ) hτ hτ1 hm he hl hreg hsum (fun q => (lam β q.1 q.2 : ℂ))
    (fun q => lamT β θ q.1 q.2) (fun j => Complex.I * delta G y β j) (linR G y β θ (PiM T J))
  have hL3 : ∀ ℓ ∈ Icc 3 ℓhat, ∑ j, ∑ k ∈ univ.filter (j < ·),
      ‖cRG (FourierAux.edges G) (fun j => Complex.I * delta G y β j) (fun _ _ => 0)
          (fun q => (lam β q.1 q.2 : ℂ)) τ ℓ j k -
        cRG (FourierAux.edges G) (linR G y β θ (PiM T J)) (Bco G β θ) (fun q => lamT β θ q.1 q.2) τ ℓ j k‖ ≤
        128 * e6 * X₃ / Real.sqrt τ := fun ℓ hℓ' =>
    L3_bound (mem_Icc.1 hℓ').1 hτ hτ1 hm he hl hreg hsum _ _ _ _
  have hL2nn : (0 : ℝ) ≤ 16 * e6 * X₃ := by positivity
  have h := hcmp m (τ⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) (bT T τ) (bT (T * Pm J) τ)
    (cRG (FourierAux.edges G) (fun j => Complex.I * delta G y β j) (fun _ _ => 0)
      (fun q => (lam β q.1 q.2 : ℂ)) τ)
    (cRG (FourierAux.edges G) (linR G y β θ (PiM T J)) (Bco G β θ) (fun q => lamT β θ q.1 q.2) τ) J
    s1 (16 * Real.pi * e6) (72 * e6 / Real.sqrt τ) S (s1 + 72 * e6 / Real.sqrt τ)
    (K ^ 2 * (4 * (e6 * Λ) * m * X₃) / (2 * Real.sqrt τ)) (16 * e6 * X₃) (128 * e6 * X₃ / Real.sqrt τ)
    hm hPD (by positivity)
    (fun p q => cov_bT_le hEB hK hm hτ0 p q)
    (fun p q => cov_bT_le (entryB_mul_Pm hEB hK J) hK hm hτ0 p q)
    (fun p q => cov_bT_diff_le hEB hK hm J hτ0 p q)
    hs1p hs2p hs3p hS1 hS₁ hS₂ hS₃ (by linarith) (by linarith) hcb hct hL1 (hL2d.trans hL2nn) hL2 hL3
    (by positivity)
  exact h

end IBoundAux

end RegularSampling.IM
