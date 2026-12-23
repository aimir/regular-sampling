/-
  [IM] Theorem `inbox` (§5.1), through the proof of Theorem `genbox` (§3) with `𝒞 = U_m(ρ)` and `γ ≡ 0`.
  With `τ = Λm`, `θ = Tφ` and `X̂` the Gaussian with density `∝ e^{−τ|φ|²/2}` truncated to `U_m(ρ)`:
  1. `box_change`: `∫_{𝓑₀} F_β = |T| ∫_{U(ρ)} e^{−τ|φ|²/2} dφ · E e^{R(TX̂)}` (`F_β = e^{−θᵀQ_wθ/2 + R(θ)}` on `𝓑₀`);
  2. `gauss_box`: `|T| ∫_{U(ρ)} e^{−τ|φ|²/2} = (1 + O(m^{−p})) ∫ e^{−θᵀQ_wθ/2}`;
  3. `applydaughter`: `E e^{R(TX̂)} = (1 + O(m^{−p})) exp(Σ_{r≤r₁} κ_r(R(TX̂))/r!)` ([IM] Lemma `applydaughter`);
  4. `truncatedsum`: the cumulant sum equals that of `R_{ℓ₁}(Y)`, `Y ~ N(0, Q_w⁻¹)`, up to `O(m^{−p})`
     ([IM] Lemma `truncatedsum`);
  5. `cum_trunc`: `ℓ₁ → ℓ₀` ([IM] Theorem `genbox`, by `cumdiff`);
  6. `cum_drop`: the cumulants `r₀ < r ≤ r₁` are `O(m^{−p})` ([IM] Theorem `inbox`, by Lemma `better`).
  `inbox` is proved from these six leaves.
-/
import RegularSampling.Analysis.IMProof.Box
import RegularSampling.Analysis.IMProof.Elementary
import RegularSampling.Analysis.IMProof.CumBounds

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MeasureTheory CumAux

variable {m : ℕ}

/-- `r₁ = ⌊4(p + 1)/σ⌋` ([IM] (sweak)): the number of cumulants kept by the daughter theorem. -/
noncomputable def r1 (p : ℕ) (σ : ℝ) : ℕ := ⌊4 * ((p : ℝ) + 1) / σ⌋₊

/-- `ℓ₁ = ⌊11(p + 1)/σ²⌋` ([IM] Lemma `truncatedsum`). -/
noncomputable def ell1 (p : ℕ) (σ : ℝ) : ℕ := ⌊11 * ((p : ℝ) + 1) / σ ^ 2⌋₊

/-- The part of order `≥ 3` of `f_λ(z) = log(1 + λ(e^{iz} − 1))`: `f_λ(z) − iλz + λ(1 − λ)z²/2`, which is
`Σ_{ℓ≥3} c_ℓ(λ) z^ℓ` for `|z| < 1`. -/
noncomputable def f3 (lamv : ℝ) (z : ℂ) : ℂ :=
  ElemAux.fl lamv z - Complex.I * lamv * z + lamv * (1 - lamv) * z ^ 2 / 2

/-- [IM]'s `R(θ) = i Σ_j δ_j θ_j + Σ_{jk∈G} Σ_{ℓ≥3} c_ℓ(λ_jk)(θ_j + θ_k)^ℓ`, with the series summed. On `𝓑₀`,
`F_β(θ) = exp(−θᵀQ_wθ/2 + R(θ))`. -/
noncomputable def Rfull (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (θ : Fin m → ℝ) : ℂ :=
  Complex.I * ∑ j, (delta G y β j : ℂ) * θ j +
    ∑ p ∈ FourierAux.edges G, f3 (lam β p.1 p.2) (θ p.1 + θ p.2)

/-- The cube `U_m(ρ) = [−ρ, ρ]^m`. -/
def cube (m : ℕ) (ρ : ℝ) : Set (Fin m → ℝ) := Set.univ.pi fun _ => Set.Icc (-ρ) ρ

/-- `e^{−τ|x|²/2}`. -/
noncomputable def gwt (τ : ℝ) (x : Fin m → ℝ) : ℝ := Real.exp (-(τ * ∑ j, x j ^ 2) / 2)

/-- `E h(X̂)`, where `X̂` has density `∝ e^{−τ|x|²/2}` on `U_m(ρ)` ([IM]'s truncated Gaussian, with `τ = Λm`). -/
noncomputable def Ehat (τ ρ : ℝ) (h : (Fin m → ℝ) → ℂ) : ℂ :=
  (∫ x in cube m ρ, h x * (gwt τ x : ℂ)) / ((∫ x in cube m ρ, gwt τ x : ℝ) : ℂ)

/-- The cumulants `κ_r(g(X̂))`, from the moments `E g(X̂)^s` by the moment–cumulant recursion. -/
noncomputable def cumHat (τ ρ : ℝ) (g : (Fin m → ℝ) → ℂ) : ℕ → ℂ :=
  cumulant fun s => Ehat τ ρ fun x => g x ^ s

/-- Uniform eventual statements about `𝓑₀`: for every `K` there is `ε₀ > 0` such that for every `ε ∈ (0, ε₀]` there
are `m₀` and `c` with `P G y β T ε (c m^{−p})` for all `m ≥ m₀`, all `IMCore 2` data and every good `T`. -/
def BoxEv (p : ℕ) (a b σ B C : ℝ)
    (P : ∀ {m : ℕ}, Host m → (Fin m → ℕ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ K : ℝ, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ)
    (β : Fin m → ℝ), IMCore 2 a b σ B C G y β → ∀ T, GoodT (Qw G β) (bigLambda G y * m) K T →
      P G y β T ε (c * (m : ℝ) ^ (-(p : ℝ)))

/-! ### The six steps (leaves) -/

section Leaves

variable (p : ℕ) (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C)
include hσ0 hσ1 hB hC

/-- **Step 1.** Change of variables `θ = Tφ` (`|T| = |det T|`), and `F_β(Tφ) = e^{−τ|φ|²/2 + R(Tφ)}` on `U(ρ)`, since
`TᵀQ_wT = τI` and `|θ_j + θ_k| = O(ρ)` is small. -/
theorem box_change : BoxEv p a b σ B C fun {m} G y β T ε _ =>
    ∫ t in B0 T (rho G y ε), FourierAux.Fbeta G y β t =
      ((|T.det| * ∫ x in cube m (rho G y ε), gwt (bigLambda G y * m) x : ℝ) : ℂ) *
        Ehat (bigLambda G y * m) (rho G y ε) (fun φ => Complex.exp (Rfull G y β (T *ᵥ φ))) := by
  sorry

/-- **Step 2.** `|T| ∫_{U(ρ)} e^{−τ|φ|²/2} = (1 + η) ∫ e^{−θᵀQ_wθ/2}` with `|η| = O(m^{−p})`: the full integral is
`|T| (2π/τ)^{m/2} = (2π)^{m/2} |Q_w|^{−1/2}`, and the Gaussian tail outside `U(ρ)` is `≤ 2m e^{−τρ²/2} = 2m e^{−m^{2ε}/2}`. -/
theorem gauss_box : BoxEv p a b σ B C fun {m} G y β T ε e =>
    ∃ η : ℝ, |η| ≤ e ∧ |T.det| * ∫ x in cube m (rho G y ε), gwt (bigLambda G y * m) x =
      (∫ x, GaussAux.gw (Qw G β) x) * (1 + η) := by
  sorry

/-- **Step 3 ([IM] Lemma `applydaughter`).** From the daughter theorem ([Isaev, arXiv:2508.16952, Theorem 1.2]) with
`Δ̂_t` bounded by `Deltabound`. -/
theorem applydaughter : BoxEv p a b σ B C fun {m} G y β T ε e =>
    ∃ η : ℂ, ‖η‖ ≤ e ∧ Ehat (bigLambda G y * m) (rho G y ε) (fun φ => Complex.exp (Rfull G y β (T *ᵥ φ))) =
      Complex.exp (∑ r ∈ Icc 1 (r1 p σ),
        cumHat (bigLambda G y * m) (rho G y ε) (fun φ => Rfull G y β (T *ᵥ φ)) r / r.factorial) * (1 + η) := by
  sorry

/-- **Step 4 ([IM] Lemma `truncatedsum`).** Truncate `R` to `R_{ℓ₁}` and replace `TX̂` by `TX ~ N(0, Q_w⁻¹)` (the
moments of the truncated and full Gaussians differ by `e^{−Ω(m^{2ε})}`, [mother, Lemma 4.1]). -/
theorem truncatedsum : BoxEv p a b σ B C fun {m} G y β T ε e =>
    ∃ η : ℂ, ‖η‖ ≤ e ∧
      ∑ r ∈ Icc 1 (r1 p σ), cumHat (bigLambda G y * m) (rho G y ε) (fun φ => Rfull G y β (T *ᵥ φ)) r / r.factorial =
        ∑ r ∈ Icc 1 (r1 p σ), kappa G y β (ell1 p σ) r / r.factorial + η := by
  sorry

/-- **Step 5 ([IM] Theorem `genbox`).** `ℓ₁ → ℓ₀`, by Theorem `cumdiff`. -/
theorem cum_trunc : BoxEv p a b σ B C fun {m} G y β _ _ e =>
    ∃ η : ℂ, ‖η‖ ≤ e ∧
      ∑ r ∈ Icc 1 (r1 p σ), kappa G y β (ell1 p σ) r / r.factorial =
        ∑ r ∈ Icc 1 (r1 p σ), kappa G y β (ell0 p σ) r / r.factorial + η := by
  sorry

end Leaves

/-- `r₀ = ℓ₀ − 2 ≤ r₁`. -/
theorem r0_le_r1 (p : ℕ) {σ : ℝ} (hσ0 : 0 < σ) : ell0 p σ - 2 ≤ r1 p σ := by
  unfold ell0 r1
  set x := ((1 + p : ℕ) : ℝ) / σ with hx
  have hx0 : 0 ≤ x := by positivity
  have hq := Nat.ceil_lt_add_one hx0
  apply Nat.le_floor
  have e : 4 * ((p : ℝ) + 1) / σ = 4 * x := by rw [hx]; push_cast; ring
  rw [e]
  rcases Nat.lt_or_ge (2 * ⌈x⌉₊) 2 with h | h
  · rw [Nat.sub_eq_zero_of_le h.le]; simp only [Nat.cast_zero]; positivity
  · rw [Nat.cast_sub h]; push_cast; linarith

/-- For `r > r₀ = ℓ₀ − 2`: `1 − σ⌈r/2⌉ ≤ −p`. -/
theorem exponent_drop (p : ℕ) {σ : ℝ} (hσ0 : 0 < σ) {r : ℕ} (hr : ell0 p σ - 2 < r) :
    1 - σ * ((r + 1) / 2 : ℕ) ≤ -(p : ℝ) := by
  unfold ell0 at hr
  set q := ⌈((1 + p : ℕ) : ℝ) / σ⌉₊ with hq
  have hq1 : ((1 + p : ℕ) : ℝ) / σ ≤ q := Nat.le_ceil _
  have hr2 : q ≤ (r + 1) / 2 := by omega
  have : ((1 + p : ℕ) : ℝ) ≤ σ * q := by rwa [div_le_iff₀ hσ0, mul_comm] at hq1
  have h2 : σ * (q : ℝ) ≤ σ * ((r + 1) / 2 : ℕ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hr2) hσ0.le
  push_cast at this
  linarith

/-- **Step 6 ([IM] Theorem `inbox`).** `κ_r(R_{ℓ₀}(Y)) = O(m^{1−⌈r/2⌉σ})` (Lemma `better`, `γ ≡ 0`), which is
`O(m^{−p})` for `r₀ < r ≤ r₁`. -/
theorem cum_drop (p : ℕ) (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    BoxEv p a b σ B C fun {m} G y β _ _ e =>
      ∃ η : ℂ, ‖η‖ ≤ e ∧
        ∑ r ∈ Icc 1 (r1 p σ), kappa G y β (ell0 p σ) r / r.factorial =
          cumSum G y β (ell0 p σ) (ell0 p σ - 2) + η := by
  obtain ⟨m₀, K, hK⟩ := better a b σ B C hσ0 hσ1 hB hC (ell0 p σ) (r1 p σ)
  intro _
  refine ⟨1, one_pos, fun ε _ _ => ⟨max m₀ 1, max K 0 * (r1 p σ), fun m hm G y β hcore T _ => ?_⟩⟩
  have hx : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hx1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  set r₀ := ell0 p σ - 2
  have h01 := r0_le_r1 p hσ0
  refine ⟨∑ r ∈ Ioc r₀ (r1 p σ), kappa G y β (ell0 p σ) r / r.factorial, ?_, ?_⟩
  · calc ‖∑ r ∈ Ioc r₀ (r1 p σ), kappa G y β (ell0 p σ) r / r.factorial‖
        ≤ ∑ r ∈ Ioc r₀ (r1 p σ), ‖kappa G y β (ell0 p σ) r / r.factorial‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Ioc r₀ (r1 p σ), max K 0 * (m : ℝ) ^ (-(p : ℝ)) := by
          refine sum_le_sum fun r hr => ?_
          obtain ⟨hr1, hr2⟩ := mem_Ioc.1 hr
          have hk := hK m (by omega) G y β hcore (ell0 p σ) le_rfl r (mem_Icc.2 ⟨by omega, hr2⟩)
          have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero r)
          rw [norm_div, Complex.norm_natCast]
          calc ‖kappa G y β (ell0 p σ) r‖ / r.factorial ≤ ‖kappa G y β (ell0 p σ) r‖ :=
                div_le_self (norm_nonneg _) hfac
            _ ≤ K * (m : ℝ) ^ (1 - σ * ((r + 1) / 2 : ℕ)) := hk
            _ ≤ max K 0 * (m : ℝ) ^ (1 - σ * ((r + 1) / 2 : ℕ)) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hx _).le
            _ ≤ max K 0 * (m : ℝ) ^ (-(p : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (exponent_drop p hσ0 hr1))
                  (le_max_right _ _)
      _ = (Ioc r₀ (r1 p σ)).card * (max K 0 * (m : ℝ) ^ (-(p : ℝ))) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (r1 p σ) * (max K 0 * (m : ℝ) ^ (-(p : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (le_max_right _ _) (Real.rpow_pos_of_pos hx _).le)
          rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le _ _
      _ = max K 0 * (r1 p σ) * (m : ℝ) ^ (-(p : ℝ)) := by ring
  · rw [cumSum]
    have hI : Icc 1 (r1 p σ) = Icc 1 r₀ ∪ Ioc r₀ (r1 p σ) := by
      ext r; simp only [mem_union, mem_Icc, mem_Ioc]; omega
    rw [hI, sum_union]
    rw [disjoint_left]; intro r h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega


/-- **[IM] Theorem `inbox`**: `∫_{𝓑₀} F_β = ∫ e^{−θᵀQ_wθ/2} dθ · exp(Σ_{r≤r₀} κ_r/r!) · e^θ` with `|θ| ≤ c m^{−p}`,
for every good `T` and every small enough `ε`. -/
theorem inbox (p : ℕ) (hp : 1 ≤ p) (a b σ B C K : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ),
      IMCore 2 a b σ B C G y β → ∀ T, GoodT (Qw G β) (bigLambda G y * m) K T →
        ∃ θ : ℂ, ‖θ‖ ≤ c * (m : ℝ) ^ (-(p : ℝ)) ∧
          ∫ t in B0 T (rho G y ε), FourierAux.Fbeta G y β t =
            ((∫ x, GaussAux.gw (Qw G β) x : ℝ) : ℂ) * Complex.exp (cumSum G y β (ell0 p σ) (ell0 p σ - 2)) *
              Complex.exp θ := by
  obtain ⟨ε₁, hε₁, h1⟩ := box_change p a b σ B C hσ0 hσ1 hB hC K
  obtain ⟨ε₂, hε₂, h2⟩ := gauss_box p a b σ B C hσ0 hσ1 hB hC K
  obtain ⟨ε₃, hε₃, h3⟩ := applydaughter p a b σ B C hσ0 hσ1 hB hC K
  obtain ⟨ε₄, hε₄, h4⟩ := truncatedsum p a b σ B C hσ0 hσ1 hB hC K
  obtain ⟨ε₅, hε₅, h5⟩ := cum_trunc p a b σ B C hσ0 hσ1 hB hC K
  obtain ⟨ε₆, hε₆, h6⟩ := cum_drop p a b σ B C hσ0 hσ1 hB hC K
  refine ⟨min (min (min ε₁ ε₂) (min ε₃ ε₄)) (min ε₅ ε₆), by positivity, fun ε hε hεle => ?_⟩
  simp only [le_min_iff] at hεle
  obtain ⟨⟨⟨e1, e2⟩, ⟨e3, e4⟩⟩, ⟨e5, e6⟩⟩ := hεle
  obtain ⟨m₁, c₁, k1⟩ := h1 ε hε e1
  obtain ⟨m₂, c₂, k2⟩ := h2 ε hε e2
  obtain ⟨m₃, c₃, k3⟩ := h3 ε hε e3
  obtain ⟨m₄, c₄, k4⟩ := h4 ε hε e4
  obtain ⟨m₅, c₅, k5⟩ := h5 ε hε e5
  obtain ⟨m₆, c₆, k6⟩ := h6 ε hε e6
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨m₇, hm₇⟩ := exists_rpow_ge hp' (2 * (max c₂ 0 + max c₃ 0))
  refine ⟨max (max (max m₁ m₂) (max m₃ m₄)) (max (max m₅ m₆) (max m₇ 1)),
    max c₄ 0 + max c₅ 0 + max c₆ 0 + 3 / 2 * (max c₂ 0 + max c₃ 0), fun m hm G y β hcore T hT => ?_⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set x := (m : ℝ) ^ (-(p : ℝ)) with hxdef
  have hx : 0 < x := Real.rpow_pos_of_pos hmpos _
  have hx2 : (max c₂ 0 + max c₃ 0) * x ≤ 1 / 2 := by
    have h := hm₇ m (by omega)
    rw [hxdef, Real.rpow_neg hmpos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hmpos _)]
    linarith
  have I1 := k1 m (by omega) G y β hcore T hT
  obtain ⟨η₂, hη₂, I2⟩ := k2 m (by omega) G y β hcore T hT
  obtain ⟨η₃, hη₃, I3⟩ := k3 m (by omega) G y β hcore T hT
  obtain ⟨η₄, hη₄, I4⟩ := k4 m (by omega) G y β hcore T hT
  obtain ⟨η₅, hη₅, I5⟩ := k5 m (by omega) G y β hcore T hT
  obtain ⟨η₆, hη₆, I6⟩ := k6 m (by omega) G y β hcore T hT
  have mx : ∀ c : ℝ, c * x ≤ max c 0 * x := fun c => mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le
  have h0 : ∀ c : ℝ, 0 ≤ max c 0 * x := fun c => mul_nonneg (le_max_right _ _) hx.le
  have hη₂' : ‖(η₂ : ℂ)‖ ≤ max c₂ 0 * x := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [mx c₂]
  have hη₃' : ‖η₃‖ ≤ max c₃ 0 * x := by linarith [mx c₃]
  have hη₂h : ‖(η₂ : ℂ)‖ ≤ 1 / 2 := by linarith [h0 c₃]
  have hη₃h : ‖η₃‖ ≤ 1 / 2 := by linarith [h0 c₂]
  have hne : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → 1 + z ≠ 0 := by
    intro z hz h
    have : z = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hz; norm_num at hz
  refine ⟨η₄ + η₅ + η₆ + Complex.log (1 + η₂) + Complex.log (1 + η₃), ?_, ?_⟩
  · have l2 := Complex.norm_log_one_add_half_le_self hη₂h
    have l3 := Complex.norm_log_one_add_half_le_self hη₃h
    calc ‖η₄ + η₅ + η₆ + Complex.log (1 + η₂) + Complex.log (1 + η₃)‖
        ≤ ‖η₄‖ + ‖η₅‖ + ‖η₆‖ + ‖Complex.log (1 + η₂)‖ + ‖Complex.log (1 + η₃)‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact (norm_add₃_le).trans le_rfl
      _ ≤ max c₄ 0 * x + max c₅ 0 * x + max c₆ 0 * x + 3 / 2 * (max c₂ 0 * x) + 3 / 2 * (max c₃ 0 * x) := by
          linarith [mx c₄, mx c₅, mx c₆]
      _ = (max c₄ 0 + max c₅ 0 + max c₆ 0 + 3 / 2 * (max c₂ 0 + max c₃ 0)) * x := by ring
  · rw [I1, I2, I3, I4, I5, I6]
    simp only [Complex.exp_add, Complex.exp_log (hne _ hη₂h), Complex.exp_log (hne _ hη₃h)]
    push_cast
    ring

end MainAux

end RegularSampling.IM
