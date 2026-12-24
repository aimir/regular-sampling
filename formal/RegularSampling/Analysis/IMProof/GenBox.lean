/-
  **[IM] Theorem `genbox`** (§3; Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731) for the general
  exponent `R̃` of `GenR.lean`, on a box `ρ/3 ≤ −lo_j, hi_j ≤ 2ρ` and for any `T` with row and column sums `≤ K`:
    `E e^{R̃(TX̂)} = exp(Σ_{r≤r₁} κ_r(R̃_{ℓ₁}(TX))/r!) (1 + O(m^{−p}))`,
  where `X̂` is the Gaussian `∝ e^{−τ|x|²/2}`, `τ = Λm`, truncated to the box, and `X` is untruncated. The proof is that
  of [IM] Lemmas `applydaughter` and `truncatedsum` (`ApplyDaughter.lean`, `TruncSum.lean`) for `R̃`:
  1. `deltabound` + `rg_derivs` bound `Δ̂_t`; `gen_alpha_arith` checks (alphaneed); `eset_daughter` applies the daughter
     theorem;
  2. `rg_poly_bounds` + `gen_trunc_arith` replace `R̃` by `R̃_{ℓ₁}`, and `gen_untrunc` replaces `X̂` by `X`.
-/
import RegularSampling.Analysis.IMProof.GenBoxArith

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MeasureTheory DaughterAux CumAux

variable {m : ℕ}

/-- **Untruncation for `R̃_{ℓ₁}`**: the moments of `R̃_{ℓ₁}(TX̂)` and `R̃_{ℓ₁}(TX)` of order `s ≤ r₁` differ by
`≤ m^{−q}`, for `X̂` truncated to any measurable `S ⊇ U_m(ρ/3)`. -/
theorem gen_untrunc (p q : ℕ) {σ B cC K : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hcC : 0 ≤ cC) (hK : 0 ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (Λ : ℝ) (E : Finset (Fin m × Fin m)) (lin : Fin m → ℂ) (γ : Fin m → Fin m → ℂ)
      (μ : Fin m × Fin m → ℂ) (aL γL : ℝ) (T : Matrix (Fin m) (Fin m) ℝ) (S : Set (Fin m → ℝ)),
      MeasurableSet S → B * (m : ℝ) ^ (σ - 1) ≤ Λ → Λ ≤ 1 → RGHyp E lin γ μ aL γL (cC * Λ) → aL ≤ m → γL ≤ m →
      (∀ j, ∑ k, |T j k| ≤ K) → cube m (rhoL Λ m ε / 3) ⊆ S → rhoL Λ m ε ≤ 3 →
        ∀ s ≤ r1 p σ, ‖Eset (Λ * m) S (fun x => evalR (T *ᵥ x) (polyRG E lin γ μ (ell1 p σ)) ^ s) -
          Efull (Λ * m) (fun x => evalR (T *ᵥ x) (polyRG E lin γ μ (ell1 p σ)) ^ s)‖ ≤ (m : ℝ) ^ (-(q : ℝ)) := by
  have hℓ2 : 2 ≤ ell1 p σ := le_trans (by norm_num) (ell1_ge_three p hσ0 hσ1)
  set ℓ := ell1 p σ with hℓ
  set r := r1 p σ with hr
  set A : ℝ := K + 4 * K ^ 2 + cC * ℓ * (2 * K + 1) ^ ℓ + 1 with hA
  have hA1 : 1 ≤ A := by
    have : 0 ≤ K + 4 * K ^ 2 + cC * ℓ * (2 * K + 1) ^ ℓ := by positivity
    linarith
  set W0 : ℝ := A ^ r * ((ℓ * r).factorial : ℝ) * Real.exp 1 with hW0
  have hW0p : 0 < W0 := by positivity
  obtain ⟨m₃, hm₃⟩ := eventually_rpow_mul_exp_le ((3 * r + 2 + q : ℕ) : ℝ) (c := 1 / 18) (ε := 2 * ε)
    (δ := 1 / (60 * W0)) (by norm_num) (by linarith) (by positivity)
  obtain ⟨m₄, hm₄⟩ := eventually_rpow_mul_exp_le 1 (c := 1 / 18) (ε := 2 * ε) (δ := 1 / 4)
    (by norm_num) (by linarith) (by norm_num)
  obtain ⟨m₅, hm₅⟩ := exists_rpow_ge hσ0 (1 / B)
  refine ⟨max (max m₃ m₄) (max m₅ 1), fun m hm Λ E lin γ μ aL γL T S hSm hΛ hΛ1 hRG haL hγL hrow hcS hρ3 s hs => ?_⟩
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hmr1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
  obtain ⟨hΛ0, hρ, -, -, hΛρm⟩ := rhoL_facts (ε := ε) hB hmpos hΛ hΛ1
  set ρ := rhoL Λ m ε with hρdef
  have hτ1 : 1 ≤ Λ * m := by
    have h1 := hm₅ m (by omega)
    have h2 : B * (m : ℝ) ^ σ ≤ Λ * m := by
      have := mul_le_mul_of_nonneg_right hΛ hmr.le
      rwa [mul_assoc, ← Real.rpow_add_one hmr.ne', show σ - 1 + 1 = σ by ring] at this
    have h3 : 1 ≤ B * (m : ℝ) ^ σ := by rw [div_le_iff₀ hB] at h1; linarith
    linarith
  have hτρ : Λ * m * (ρ / 3) ^ 2 = (m : ℝ) ^ (2 * ε) / 9 := by rw [div_pow, ← mul_div_assoc, hΛρm]; ring
  have hE : Real.exp (-(Λ * m * (ρ / 3) ^ 2) / 2) = Real.exp (-(1 / 18 * (m : ℝ) ^ (2 * ε))) := by
    rw [hτρ]; congr 1; ring
  have hsmall : 4 * m * Real.exp (-(Λ * m * (ρ / 3) ^ 2) / 2) ≤ 1 := by
    have := hm₄ m (by omega)
    rw [Real.rpow_one] at this
    rw [hE]; linarith
  -- the pointwise bound `|R̃_ℓ(Tφ)|^s ≤ m^{3r} W₀ Σ_j (e^{φ_j} + e^{−φ_j})`
  set P := polyRG E lin γ μ ℓ with hP
  have hcL0 := hRG.cL0
  have haL0 := hRG.aL0 hmpos
  have hγL0 := hRG.γL0 hmpos
  have hbd : ∀ φ : Fin m → ℝ, ‖evalR (T *ᵥ φ) P ^ s‖ ≤
      ((m : ℝ) ^ 3) ^ r * W0 * ∑ j, (Real.exp (φ j) + Real.exp (-φ j)) := fun φ => by
    have hev := evalR_polyRG_le hRG hmpos hK hrow ℓ hℓ2 φ
    set M := ‖φ‖ with hM
    have hM0 : 0 ≤ M := norm_nonneg _
    have hcoef : aL * K + 4 * γL * K ^ 2 + cC * Λ * ℓ * (2 * K + 1) ^ ℓ ≤ m * A := by
      have h1 : aL * K ≤ m * K := mul_le_mul_of_nonneg_right haL hK
      have h2 : 4 * γL * K ^ 2 ≤ m * (4 * K ^ 2) := by nlinarith [sq_nonneg K]
      have h3 : cC * Λ * ℓ * (2 * K + 1) ^ ℓ ≤ m * (cC * ℓ * (2 * K + 1) ^ ℓ) := by
        have : cC * Λ * ℓ * (2 * K + 1) ^ ℓ ≤ cC * 1 * ℓ * (2 * K + 1) ^ ℓ := by gcongr
        have h0 : 0 ≤ cC * ℓ * (2 * K + 1) ^ ℓ := by positivity
        nlinarith
      rw [hA]; nlinarith
    have hev' : ‖evalR (T *ᵥ φ) P‖ ≤ (m : ℝ) ^ 3 * A * (1 + M) ^ ℓ := by
      refine hev.trans ?_
      calc (m : ℝ) ^ 2 * (aL * K + 4 * γL * K ^ 2 + cC * Λ * ℓ * (2 * K + 1) ^ ℓ) * (1 + M) ^ ℓ
          ≤ (m : ℝ) ^ 2 * (m * A) * (1 + M) ^ ℓ := by gcongr
        _ = (m : ℝ) ^ 3 * A * (1 + M) ^ ℓ := by ring
    have hbase : 1 ≤ (m : ℝ) ^ 3 * A * (1 + M) ^ ℓ := by
      have h1 : 1 ≤ (m : ℝ) ^ 3 := one_le_pow₀ hmr1
      have h2 : 1 ≤ (1 + M) ^ ℓ := one_le_pow₀ (by linarith)
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ (m : ℝ) ^ 3 * A * (1 + M) ^ ℓ :=
            mul_le_mul (mul_le_mul h1 hA1 zero_le_one (by positivity)) h2 zero_le_one (by positivity)
    have hfact : (1 + M) ^ (ℓ * r) ≤ ((ℓ * r).factorial : ℝ) * (Real.exp 1 * Real.exp M) := by
      have := Real.pow_div_factorial_le_exp (1 + M) (by linarith) (ℓ * r)
      rw [div_le_iff₀ (by positivity), Real.exp_add] at this
      linarith
    have hexpM : Real.exp M ≤ ∑ j, (Real.exp (φ j) + Real.exp (-φ j)) := exp_norm_le_sum hmpos φ
    rw [norm_pow]
    calc ‖evalR (T *ᵥ φ) P‖ ^ s ≤ ((m : ℝ) ^ 3 * A * (1 + M) ^ ℓ) ^ s := pow_le_pow_left₀ (norm_nonneg _) hev' s
      _ ≤ ((m : ℝ) ^ 3 * A * (1 + M) ^ ℓ) ^ r := pow_le_pow_right₀ hbase hs
      _ = ((m : ℝ) ^ 3) ^ r * A ^ r * (1 + M) ^ (ℓ * r) := by rw [mul_pow, mul_pow, ← pow_mul (1 + M) ℓ r]
      _ ≤ ((m : ℝ) ^ 3) ^ r * A ^ r * (((ℓ * r).factorial : ℝ) * (Real.exp 1 * Real.exp M)) :=
          mul_le_mul_of_nonneg_left hfact (by positivity)
      _ ≤ ((m : ℝ) ^ 3) ^ r * A ^ r *
            (((ℓ * r).factorial : ℝ) * (Real.exp 1 * ∑ j, (Real.exp (φ j) + Real.exp (-φ j)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexpM (Real.exp_pos 1).le) (by positivity)) (by positivity)
      _ = ((m : ℝ) ^ 3) ^ r * W0 * ∑ j, (Real.exp (φ j) + Real.exp (-φ j)) := by rw [hW0]; ring
  have hcont : Continuous fun φ : Fin m → ℝ => evalR (T *ᵥ φ) P ^ s := by
    unfold evalR
    refine Continuous.pow ?_ s
    refine (MvPolynomial.continuous_eval P).comp ?_
    refine continuous_pi fun j => Complex.continuous_ofReal.comp ?_
    simp only [mulVec, dotProduct]
    fun_prop
  have hmain := eset_sub_efull_le hSm hcS hmpos hτ1 (by positivity) (by linarith) (by positivity) hsmall
    hcont.measurable hbd
  refine hmain.trans ?_
  rw [hE]
  have h3 := hm₃ m (by omega)
  rw [Real.rpow_natCast] at h3
  rw [Real.rpow_neg hmr.le, Real.rpow_natCast, ← one_div, le_div_iff₀ (by positivity)]
  have hpow : ((m : ℝ) ^ 3) ^ r * (m : ℝ) ^ 2 * (m : ℝ) ^ q = (m : ℝ) ^ (3 * r + 2 + q) := by ring
  have hX := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 60 * W0)
  calc 60 * (((m : ℝ) ^ 3) ^ r * W0) * (m : ℝ) ^ 2 * Real.exp (-(1 / 18 * (m : ℝ) ^ (2 * ε))) * (m : ℝ) ^ q
      = 60 * W0 * ((m : ℝ) ^ (3 * r + 2 + q) * Real.exp (-(1 / 18 * (m : ℝ) ^ (2 * ε)))) := by
        rw [← hpow]; ring
    _ ≤ 60 * W0 * (1 / (60 * W0)) := hX
    _ = 1 := by field_simp

set_option maxHeartbeats 1000000 in
/-- **[IM] Theorem `genbox` for `R̃`**: for every `K` there is `ε₀ > 0` such that for `ε ∈ (0, ε₀]`, large `m` and all
data with `B m^{σ−1} ≤ Λ ≤ 1`, `RGHyp` (with `c_L = c_C Λ`), `a_L, γ_L ≤ m`, `a_L ρ, γ_L ρ ≤ A₀ m^{−σ/2+ε}`, `T` with row
and column sums `≤ K`, and a box `ρ/3 ≤ −lo_j, hi_j ≤ 2ρ`:
`E e^{R̃(TX̂)} = exp(Σ_{r≤r₁} κ_r(R̃_{ℓ₁}(TX))/r!) (1 + η)` with `|η| ≤ c m^{−p}`. -/
theorem genbox (p : ℕ) (hp : 1 ≤ p) {σ B A₀ cC K : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hA₀ : 0 ≤ A₀)
    (hcC : 0 ≤ cC) (hK : 0 ≤ K) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ (Λ : ℝ) (E : Finset (Fin m × Fin m))
      (lin : Fin m → ℂ) (γ : Fin m → Fin m → ℂ) (μ : Fin m × Fin m → ℂ) (aL γL : ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
      (lo hi : Fin m → ℝ),
      B * (m : ℝ) ^ (σ - 1) ≤ Λ → Λ ≤ 1 → RGHyp E lin γ μ aL γL (cC * Λ) → aL ≤ m → γL ≤ m →
      aL * rhoL Λ m ε ≤ A₀ * (m : ℝ) ^ (-σ / 2 + ε) → γL * rhoL Λ m ε ≤ A₀ * (m : ℝ) ^ (-σ / 2 + ε) →
      (∀ j, ∑ k, |T j k| ≤ K) → (∀ k, ∑ j, |T j k| ≤ K) →
      (∀ j, -(2 * rhoL Λ m ε) ≤ lo j ∧ lo j ≤ -(rhoL Λ m ε / 3) ∧ rhoL Λ m ε / 3 ≤ hi j ∧
        hi j ≤ 2 * rhoL Λ m ε) →
      ∃ η : ℂ, ‖η‖ ≤ c * (m : ℝ) ^ (-(p : ℝ)) ∧
        Eset (Λ * m) (box lo hi) (fun x => Complex.exp (RG E lin γ μ (T *ᵥ x))) =
          Complex.exp (∑ r ∈ Icc 1 (r1 p σ), cumulant (fun s => Efull (Λ * m) fun x =>
            evalR (T *ᵥ x) (polyRG E lin γ μ (ell1 p σ)) ^ s) r / r.factorial) * (1 + η) := by
  obtain ⟨ε₂, hε₂, htr⟩ := gen_trunc_arith p hσ0 hσ1 hB hA₀ hcC hK
  have hL : ∀ r : ℕ, ∃ c : ℝ, ∀ (μ μ' : ℕ → ℂ) (M δ : ℝ), 1 ≤ M → 0 ≤ δ → (∀ s ∈ Icc 1 r, ‖μ s‖ ≤ M ^ s) →
      (∀ s ∈ Icc 1 r, ‖μ' s‖ ≤ M ^ s) → (∀ s ∈ Icc 1 r, ‖μ s - μ' s‖ ≤ δ * M ^ s) →
        ‖cumulant μ r - cumulant μ' r‖ ≤ c * δ * M ^ r := fun r => cumulant_lip r
  choose cL hcL using hL
  refine ⟨min (σ / 32) ε₂, lt_min (by positivity) hε₂, fun ε hε hεle => ?_⟩
  have hε32 : ε ≤ σ / 32 := hεle.trans (min_le_left _ _)
  obtain ⟨m₁, c₁, hal⟩ := gen_alpha_arith p hσ0 hσ1 hB hA₀ hcC hK hε hε32
  obtain ⟨m₂, htr'⟩ := htr ε hε (hεle.trans (min_le_right _ _))
  set s₁ := r1 p σ with hs₁
  set ℓ₁ := ell1 p σ with hℓ₁
  have hs₁1 : 1 ≤ s₁ := r1_pos p hσ0 hσ1
  have hℓ₁3 : 3 ≤ ℓ₁ := ell1_ge_three p hσ0 hσ1
  obtain ⟨m₃, hun⟩ := gen_untrunc p (p + s₁) hσ0 hσ1 hB hcC hK hε
  obtain ⟨m₅, hm₅⟩ := eventually_rpow_le (a := -σ / 2 + ε) (by linarith)
    (by positivity : (0 : ℝ) < 1 / (B ^ (-(1 : ℝ) / 2) + 1))
  set C₂ := ∑ r ∈ Icc 1 s₁, |cL r| * (s₁ + 2 ^ s₁) with hC₂
  have hC₂0 : 0 ≤ C₂ := sum_nonneg fun r _ => by positivity
  refine ⟨max (max (max m₁ m₂) (max m₃ 7)) (max m₅ (⌈C₂⌉₊ + 1)), 3 * |c₁| + 2 * C₂,
    fun m hm Λ E lin γ μ aL γL T lo hi hΛ hΛ1 hRG haLm hγLm haL hγL hrow hcol hbox => ?_⟩
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
  have haL0 := hRG.aL0 hmpos
  have hγL0 := hRG.γL0 hmpos
  obtain ⟨hΛ0, hρ, hρB, -, hΛρm⟩ := rhoL_facts (ε := ε) hB hmpos hΛ hΛ1
  obtain ⟨hw192, hs₁m, hα0, hα1, hneed, hpow⟩ :=
    hal m (by omega) Λ aL γL hΛ hΛ1 haL0 hγL0 haL hγL
  obtain ⟨hX4, hMm, hΔM⟩ := htr' m (by omega) Λ aL γL hΛ hΛ1 haL0 hγL0 haL hγL
  set ρ := rhoL Λ m ε with hρdef
  set τ := Λ * m with hτdef
  have hτ : 0 < τ := mul_pos hΛ0 hmr
  -- the box
  have hlh : ∀ j, lo j < hi j := fun j => by linarith [(hbox j).2.1, (hbox j).2.2.1]
  have hbc : ∀ x ∈ box lo hi, x ∈ cube m (2 * ρ) := fun x hx j _ => by
    have := hx j (Set.mem_univ _)
    exact ⟨by linarith [(hbox j).1, this.1], by linarith [(hbox j).2.2.2, this.2]⟩
  have hcb : cube m (ρ / 3) ⊆ box lo hi := fun x hx j _ => by
    have := hx j (Set.mem_univ _)
    exact ⟨by linarith [(hbox j).2.1, this.1], by linarith [(hbox j).2.2.1, this.2]⟩
  have hTX : ∀ x ∈ box lo hi, ∀ j, |(T *ᵥ x) j| ≤ 2 * K * ρ := fun x hx j => by
    have := mulVec_abs_le (by positivity) hrow (hbc x hx) j
    linarith
  have hKρ : 2 * K * ρ ≤ 1 / 8 := by nlinarith [mul_nonneg hK hρ.le]
  have hTU : ∀ x ∈ box lo hi, T *ᵥ x ∈ U0 m := fun x hx j => lt_of_le_of_lt (hTX x hx j) (by linarith)
  obtain ⟨hsmooth, hder⟩ := rg_derivs hRG hmpos
  obtain ⟨D, hD, hDh⟩ := deltabound lo hi (4 * ρ) (fun j => (hlh j).le)
    (fun j => by linarith [(hbox j).1, (hbox j).2.2.2]) T K K hrow hcol (RG E lin γ μ) (U0 m) (isOpen_U0 m) hTU
    hsmooth (MRG m aL γL (cC * Λ) (2 * K * ρ)) (fun t => by
      obtain ⟨dB, h1, h2, h3⟩ := hder (2 * K * ρ) (by positivity) hKρ t
      exact ⟨dB, fun u x hx => h1 u _ (hTX x hx), h2, h3⟩)
  -- `g = R̃ ∘ T` on the box
  set Z : (Fin m → ℝ) → ℂ := fun x => RG E lin γ μ (T *ᵥ x) with hZ
  set P := polyRG E lin γ μ ℓ₁ with hP
  set Z' : (Fin m → ℝ) → ℂ := fun x => evalR (T *ᵥ x) P with hZ'
  have hZm : Measurable Z := by simp only [hZ]; unfold RG FlCAux.f3c FlCAux.flc; fun_prop
  have hZ'm : Measurable Z' := by
    simp only [hZ', evalR]
    exact ((MvPolynomial.continuous_eval P).comp (by fun_prop)).measurable
  set R₀ := RmaxG m aL γL (cC * Λ) (2 * K * ρ) with hR₀
  set Δ := RdeltaG m (cC * Λ) (2 * K * ρ) ℓ₁ with hΔ
  set M := R₀ + Δ + 1 with hM
  have hpt : ∀ x ∈ box lo hi, ‖Z x‖ ≤ R₀ ∧ ‖Z x - Z' x‖ ≤ Δ := fun x hx =>
    rg_poly_bounds hRG hmpos (by positivity) hKρ (T *ᵥ x) (hTX x hx) ℓ₁ hℓ₁3
  have h0box : (0 : Fin m → ℝ) ∈ box lo hi := fun j _ =>
    ⟨by simp only [Pi.zero_apply]; linarith [(hbox j).2.1], by simp only [Pi.zero_apply]; linarith [(hbox j).2.2.1]⟩
  have hΔ0 : 0 ≤ Δ := (norm_nonneg _).trans (hpt 0 h0box).2
  have hR₀0 : 0 ≤ R₀ := (norm_nonneg _).trans (hpt 0 h0box).1
  have hM1 : 1 ≤ M := by rw [hM]; linarith
  have hM0 : 0 < M := by linarith
  have hZb : ∀ x ∈ box lo hi, ‖Z x‖ ≤ M := fun x hx => by linarith [(hpt x hx).1]
  have hZ'b : ∀ x ∈ box lo hi, ‖Z' x‖ ≤ M := fun x hx => by
    have h1 : ‖Z' x‖ ≤ ‖Z x‖ + ‖Z x - Z' x‖ := by
      calc ‖Z' x‖ = ‖Z x - (Z x - Z' x)‖ := by ring_nf
        _ ≤ ‖Z x‖ + ‖Z x - Z' x‖ := norm_sub_le _ _
    linarith [(hpt x hx).1, (hpt x hx).2]
  -- the daughter theorem
  obtain ⟨κ, hκ, heq⟩ := eset_daughter (τ := τ) hlh Z hZm R₀ (fun x hx => (hpt x hx).1) D hD _ hDh s₁ hs₁1 hs₁m _
    hα0 hα1 hneed
  -- the three moment sequences
  have hbc' : IsCompact (box lo hi) := isCompact_dbox lo hi
  set μ₁ : ℕ → ℂ := fun s => Eset τ (box lo hi) fun x => Z x ^ s with hμ₁
  set μ₂ : ℕ → ℂ := fun s => Eset τ (box lo hi) fun x => Z' x ^ s with hμ₂
  set ν : ℕ → ℂ := fun s => Efull τ fun x => Z' x ^ s with hν
  have hpow_b : ∀ h : (Fin m → ℝ) → ℂ, (∀ x ∈ box lo hi, ‖h x‖ ≤ M) → ∀ s, ∀ x ∈ box lo hi, ‖h x ^ s‖ ≤ M ^ s :=
    fun h hh s x hx => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hh x hx) s
  have hμ₁b : ∀ s, ‖μ₁ s‖ ≤ M ^ s := fun s => eset_norm_le hbc' (by positivity) (hpow_b Z hZb s)
  have hμ₂b : ∀ s, ‖μ₂ s‖ ≤ M ^ s := fun s => eset_norm_le hbc' (by positivity) (hpow_b Z' hZ'b s)
  -- step 1: `R̃` vs `R̃_{ℓ₁}` under `X̂`
  have hd1 : ∀ s ∈ Icc 1 s₁, ‖μ₁ s - μ₂ s‖ ≤ (s₁ * Δ / M) * M ^ s := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := mem_Icc.1 hs
    have e : μ₁ s - μ₂ s = Eset τ (box lo hi) (fun x => Z x ^ s - Z' x ^ s) :=
      eset_sub hτ.le hbc' (hZm.pow_const s) (hZ'm.pow_const s) (hpow_b Z hZb s) (hpow_b Z' hZ'b s)
    rw [e]
    refine eset_norm_le hbc' (by positivity) fun x hx => ?_
    have hs2' : (s : ℝ) ≤ s₁ := by exact_mod_cast hs2
    calc ‖Z x ^ s - Z' x ^ s‖ ≤ s * M ^ (s - 1) * ‖Z x - Z' x‖ :=
          norm_pow_sub_pow_le' (hZb x hx) (hZ'b x hx) s
      _ ≤ s₁ * M ^ (s - 1) * Δ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hs2' (by positivity)) (hpt x hx).2 (norm_nonneg _)
            (by positivity)
      _ = s₁ * Δ / M * M ^ s := by
          rw [show M ^ s = M ^ (s - 1) * M by rw [← pow_succ]; congr 1; omega]
          field_simp
  -- step 2: `X̂` vs `X` for the polynomial `R̃_{ℓ₁}`
  have hρ3 : ρ ≤ 3 := by
    have h := hm₅ m (by omega)
    have hB'0 : 0 < B ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hB _
    calc ρ ≤ B ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (-σ / 2 + ε) := hρB
      _ ≤ (B ^ (-(1 : ℝ) / 2) + 1) * (1 / (B ^ (-(1 : ℝ) / 2) + 1)) := by gcongr; linarith
      _ ≤ 3 := by rw [mul_one_div, div_self (by positivity)]; norm_num
  have hun' := hun m (by omega) Λ E lin γ μ aL γL T (box lo hi) (measurableSet_dbox lo hi) hΛ hΛ1 hRG haLm hγLm
    hrow hcb hρ3
  set δ' := (m : ℝ) ^ (-((p + s₁ : ℕ) : ℝ)) with hδ'
  have hδ'0 : 0 ≤ δ' := (Real.rpow_pos_of_pos hmr _).le
  have hδ'1 : δ' ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm1
    (by have : (0 : ℝ) ≤ ((p + s₁ : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
  have h2M : ∀ s, 1 ≤ s → M ^ s + 1 ≤ (2 * M) ^ s := by
    intro s hs
    have h1 : 1 ≤ M ^ s := one_le_pow₀ hM1
    have h2 : (2 : ℝ) ≤ 2 ^ s := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
    rw [mul_pow]; nlinarith
  have hd2 : ∀ s ∈ Icc 1 s₁, ‖μ₂ s - ν s‖ ≤ δ' * (2 * M) ^ s := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := mem_Icc.1 hs
    have h := hun' s hs2
    have h2 : δ' ≤ δ' * (2 * M) ^ s :=
      le_mul_of_one_le_right hδ'0 (by linarith [h2M s hs1, pow_nonneg hM0.le s])
    exact h.trans h2
  have hνb : ∀ s ∈ Icc 1 s₁, ‖ν s‖ ≤ (2 * M) ^ s := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := mem_Icc.1 hs
    have h := (hun' s hs2).trans hδ'1
    have : ‖ν s‖ ≤ ‖μ₂ s‖ + 1 := by
      calc ‖ν s‖ = ‖μ₂ s - (μ₂ s - ν s)‖ := by ring_nf
        _ ≤ ‖μ₂ s‖ + ‖μ₂ s - ν s‖ := norm_sub_le _ _
        _ ≤ ‖μ₂ s‖ + 1 := by linarith
    linarith [hμ₂b s, h2M s hs1]
  -- each cumulant
  have hMp : ∀ r ≤ s₁, (2 * M) ^ r ≤ 2 ^ s₁ * (m : ℝ) ^ s₁ := by
    intro r hr
    calc (2 * M) ^ r ≤ (2 * M) ^ s₁ := pow_le_pow_right₀ (by linarith) hr
      _ = 2 ^ s₁ * M ^ s₁ := mul_pow _ _ _
      _ ≤ 2 ^ s₁ * (m : ℝ) ^ s₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0.le hMm _) (by positivity)
  have hmq : (m : ℝ) ^ (-((p + s₁ : ℕ) : ℝ)) * (m : ℝ) ^ s₁ = (m : ℝ) ^ (-(p : ℝ)) := by
    rw [← Real.rpow_natCast (m : ℝ) s₁, ← Real.rpow_add hmr]; congr 1; push_cast; ring
  have hr : ∀ r ∈ Icc 1 s₁, ‖(cumulant μ₁ r - cumulant ν r) / r.factorial‖ ≤
      |cL r| * (s₁ + 2 ^ s₁) * (m : ℝ) ^ (-(p : ℝ)) := by
    intro r hr'
    obtain ⟨hr1, hr2⟩ := mem_Icc.1 hr'
    have hsub : ∀ s ∈ Icc 1 r, s ∈ Icc 1 s₁ := fun s hs => mem_Icc.2 ⟨(mem_Icc.1 hs).1, (mem_Icc.1 hs).2.trans hr2⟩
    have e1 := hcL r μ₁ μ₂ M (s₁ * Δ / M) hM1 (by positivity) (fun s _ => hμ₁b s) (fun s _ => hμ₂b s)
      (fun s hs => hd1 s (hsub s hs))
    have e2 := hcL r μ₂ ν (2 * M) δ' (by linarith) hδ'0 (fun s hs => (hμ₂b s).trans (by
        linarith [h2M s (mem_Icc.1 hs).1])) (fun s hs => hνb s (hsub s hs)) (fun s hs => hd2 s (hsub s hs))
    have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero r)
    rw [norm_div, Complex.norm_natCast]
    refine (div_le_self (norm_nonneg _) hfac).trans ?_
    have b1 : cL r * (s₁ * Δ / M) * M ^ r ≤ |cL r| * s₁ * (m : ℝ) ^ (-(p : ℝ)) := by
      have e : s₁ * Δ / M * M ^ r = s₁ * (Δ * M ^ (r - 1)) := by
        rw [show M ^ r = M ^ (r - 1) * M by rw [← pow_succ]; congr 1; omega]; field_simp
      have hle : Δ * M ^ (r - 1) ≤ Δ * M ^ (s₁ - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (by omega)) hΔ0
      rw [mul_assoc, e]
      calc cL r * (s₁ * (Δ * M ^ (r - 1))) ≤ |cL r| * (s₁ * (Δ * M ^ (r - 1))) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |cL r| * (s₁ * (m : ℝ) ^ (-(p : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle.trans hΔM) (by positivity)) (abs_nonneg _)
        _ = |cL r| * s₁ * (m : ℝ) ^ (-(p : ℝ)) := by ring
    have b2 : cL r * δ' * (2 * M) ^ r ≤ |cL r| * 2 ^ s₁ * (m : ℝ) ^ (-(p : ℝ)) := by
      calc cL r * δ' * (2 * M) ^ r ≤ |cL r| * δ' * (2 * M) ^ r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hδ'0) (by positivity)
        _ ≤ |cL r| * δ' * (2 ^ s₁ * (m : ℝ) ^ s₁) :=
            mul_le_mul_of_nonneg_left (hMp r hr2) (mul_nonneg (abs_nonneg _) hδ'0)
        _ = |cL r| * 2 ^ s₁ * ((m : ℝ) ^ (-((p + s₁ : ℕ) : ℝ)) * (m : ℝ) ^ s₁) := by rw [hδ']; ring
        _ = |cL r| * 2 ^ s₁ * (m : ℝ) ^ (-(p : ℝ)) := by rw [hmq]
    calc ‖cumulant μ₁ r - cumulant ν r‖ ≤ ‖cumulant μ₁ r - cumulant μ₂ r‖ + ‖cumulant μ₂ r - cumulant ν r‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ cL r * (s₁ * Δ / M) * M ^ r + cL r * δ' * (2 * M) ^ r := add_le_add e1 e2
      _ ≤ |cL r| * s₁ * (m : ℝ) ^ (-(p : ℝ)) + |cL r| * 2 ^ s₁ * (m : ℝ) ^ (-(p : ℝ)) := add_le_add b1 b2
      _ = |cL r| * (s₁ + 2 ^ s₁) * (m : ℝ) ^ (-(p : ℝ)) := by ring
  set dsum := ∑ r ∈ Icc 1 s₁, (cumulant μ₁ r - cumulant ν r) / r.factorial with hdsum
  have hdsum_le : ‖dsum‖ ≤ C₂ * (m : ℝ) ^ (-(p : ℝ)) := by
    calc ‖dsum‖ ≤ ∑ r ∈ Icc 1 s₁, ‖(cumulant μ₁ r - cumulant ν r) / r.factorial‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Icc 1 s₁, |cL r| * (s₁ + 2 ^ s₁) * (m : ℝ) ^ (-(p : ℝ)) := sum_le_sum hr
      _ = C₂ * (m : ℝ) ^ (-(p : ℝ)) := by rw [hC₂, sum_mul]
  have hmp : (m : ℝ) ^ (-(p : ℝ)) ≤ 1 / m := by
    rw [Real.rpow_neg hmr.le, Real.rpow_natCast, ← one_div]
    exact one_div_le_one_div_of_le hmr (by
      calc (m : ℝ) = m ^ 1 := (pow_one _).symm
        _ ≤ m ^ p := pow_le_pow_right₀ hm1 hp)
  have hdsum1 : ‖dsum‖ ≤ 1 := by
    have hmC : C₂ ≤ m := by
      have h1 : C₂ ≤ ⌈C₂⌉₊ := Nat.le_ceil C₂
      have h2 : ((⌈C₂⌉₊ : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega : ⌈C₂⌉₊ ≤ m)
      linarith
    calc ‖dsum‖ ≤ C₂ * (m : ℝ) ^ (-(p : ℝ)) := hdsum_le
      _ ≤ C₂ * (1 / m) := mul_le_mul_of_nonneg_left hmp hC₂0
      _ ≤ 1 := by rw [mul_one_div, div_le_one hmr]; exact hmC
  -- assemble
  have hsum : ∑ r ∈ Icc 1 s₁, cumulant μ₁ r / r.factorial =
      ∑ r ∈ Icc 1 s₁, cumulant ν r / r.factorial + dsum := by
    rw [hdsum, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => by ring
  refine ⟨(1 + κ) ^ m * Complex.exp dsum - 1, ?_, ?_⟩
  · have hexp : ‖Complex.exp dsum‖ ≤ 3 := by
      rw [Complex.norm_exp]
      refine (Real.exp_le_exp.mpr ((Complex.re_le_norm dsum).trans hdsum1)).trans ?_
      have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
    have hexp1 := Complex.norm_exp_sub_one_le hdsum1
    have hk := hpow κ hκ
    have e : (1 + κ) ^ m * Complex.exp dsum - 1 = ((1 + κ) ^ m - 1) * Complex.exp dsum + (Complex.exp dsum - 1) := by
      ring
    rw [e]
    calc ‖((1 + κ) ^ m - 1) * Complex.exp dsum + (Complex.exp dsum - 1)‖
        ≤ ‖(1 + κ) ^ m - 1‖ * ‖Complex.exp dsum‖ + ‖Complex.exp dsum - 1‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ (c₁ * (m : ℝ) ^ (-(p : ℝ))) * 3 + 2 * (C₂ * (m : ℝ) ^ (-(p : ℝ))) := by
          have t1 : ‖(1 + κ) ^ m - 1‖ * ‖Complex.exp dsum‖ ≤ (c₁ * (m : ℝ) ^ (-(p : ℝ))) * 3 :=
            mul_le_mul hk hexp (norm_nonneg _) ((norm_nonneg _).trans hk)
          have t2 : ‖Complex.exp dsum - 1‖ ≤ 2 * (C₂ * (m : ℝ) ^ (-(p : ℝ))) := hexp1.trans (by linarith [hdsum_le])
          linarith
      _ ≤ (3 * |c₁| + 2 * C₂) * (m : ℝ) ^ (-(p : ℝ)) := by
          have : c₁ ≤ |c₁| := le_abs_self _
          have hx : 0 ≤ (m : ℝ) ^ (-(p : ℝ)) := (Real.rpow_pos_of_pos hmr _).le
          nlinarith
  · have h1 : Eset τ (box lo hi) (fun x => Complex.exp (Z x)) =
        (1 + κ) ^ m * Complex.exp (∑ r ∈ Icc 1 s₁, cumulant μ₁ r / r.factorial) := heq
    show Eset τ (box lo hi) (fun x => Complex.exp (Z x)) = _
    rw [h1, hsum, Complex.exp_add]
    ring

end MainAux

end RegularSampling.IM
