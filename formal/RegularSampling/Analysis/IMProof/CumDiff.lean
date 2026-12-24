/-
  [IM] §6, the cumulant difference (proof of the leaf `cum_diff`). Lowering `y_u` and `y_w` by one adds
  `W = i(θ_u + θ_w)` to `R_{ℓ₀}` (`polyR_remSeq`). Then:
  * `r = 1`: `κ₁(Z + W) − κ₁(Z) = E W = 0` exactly (`gaussExp` is linear and kills odd monomials);
  * `r ≥ 2`: [IM] Theorem `cumdiff` with `μ₁ = 2/((a + 1)m)` (the linear coefficients differ only at `u`, `w`) and
    the bounds `m C_ℓ ≤ D τ^{−1/2}`, giving `|κ_r(Z + W) − κ_r(Z)| = O(τ^{−r/2}) = O(1/(Λm))`.
-/
import RegularSampling.Analysis.IMProof.Inbox
import RegularSampling.Analysis.IMProof.Remove

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MvPolynomial CumAux

variable {m : ℕ}

theorem delta_remSeq (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) {u w : Fin m} (hu : 1 ≤ y u) (hw : 1 ≤ y w)
    (j : Fin m) :
    delta G (SwapAux.remSeq y u w) β j = delta G y β j + (if j = u ∨ j = w then 1 else 0) := by
  unfold delta; rw [remSeq_cast y hu hw]; ring

theorem polyR_remSeq (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) {u w : Fin m} (huw : u ≠ w) (hu : 1 ≤ y u)
    (hw : 1 ≤ y w) (ℓ₀ : ℕ) :
    polyR G (SwapAux.remSeq y u w) β ℓ₀ = polyR G y β ℓ₀ + (C Complex.I * X u + C Complex.I * X w) := by
  unfold polyR
  simp_rw [delta_remSeq G y β hu hw]
  have : ∀ j : Fin m, C (Complex.I * ((delta G y β j + (if j = u ∨ j = w then 1 else 0) : ℝ) : ℂ)) *
      (X j : MvPolynomial (Fin m) ℂ) = C (Complex.I * (delta G y β j : ℂ)) * X j +
        ((if j = u then C Complex.I * X j else 0) + (if j = w then C Complex.I * X j else 0)) := by
    intro j
    by_cases h1 : j = u
    · subst h1; simp [huw, mul_add, add_mul, map_add]
    · by_cases h2 : j = w
      · subst h2; simp [h1, mul_add, add_mul, map_add]
      · simp [h1, h2]
  simp_rw [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

/-- `m C_ℓ ≤ (a/2 + c₀) τ^{−1/2}` for every `ℓ ≥ 1` (with `c_L = c₀ τ/m`, `τ ≥ 1`). -/
theorem CbR_factor_diff {m : ℕ} {τ a c₀ : ℝ} (hm : 1 ≤ m) (ha : 0 ≤ a) (hc₀ : 0 ≤ c₀) (hτ1 : 1 ≤ τ) (ℓ : ℕ)
    (hℓ : 1 ≤ ℓ) :
    (m : ℝ) * CbR m a (c₀ * τ / m) τ ℓ ≤ (a / 2 + c₀) * (τ ^ (-(1 / 2 : ℝ))) ^ (1 : ℝ) := by
  have hx : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hτ : 0 < τ := by linarith
  have ht : 0 < τ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hτ _
  rw [Real.rpow_one]
  rcases Nat.lt_or_ge ℓ 3 with h3 | h3
  · interval_cases ℓ
    · simp only [CbR, ite_true]
      have e : (m : ℝ) * (a / (2 * m * Real.sqrt τ)) = a / 2 * τ ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hτ.le]; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) ht.le
    · simp only [CbR]; norm_num; positivity
  · simp only [CbR, show ℓ ≠ 1 by omega, show ℓ ≠ 2 by omega, ite_false]
    have e : (m : ℝ) * (c₀ * τ / m / Real.sqrt τ ^ ℓ) = c₀ * τ ^ (-(((ℓ : ℝ) - 2) / 2)) := by
      have h1 : Real.sqrt τ ^ ℓ = τ ^ ((ℓ : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; ring_nf
      have h2 : τ ^ (-(((ℓ : ℝ) - 2) / 2)) = τ / τ ^ ((ℓ : ℝ) / 2) := by
        rw [show -(((ℓ : ℝ) - 2) / 2) = 1 - (ℓ : ℝ) / 2 by ring, Real.rpow_sub hτ, Real.rpow_one]
      rw [h1, h2]; field_simp
    rw [e]
    have : τ ^ (-(((ℓ : ℝ) - 2) / 2)) ≤ τ ^ (-(1 / 2 : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le hτ1
      have : (3 : ℝ) ≤ ℓ := by exact_mod_cast h3
      linarith
    calc c₀ * τ ^ (-(((ℓ : ℝ) - 2) / 2)) ≤ c₀ * τ ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left this hc₀
      _ ≤ (a / 2 + c₀) * τ ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right (by linarith) ht.le

/-- **[IM] §6, cumulant difference** (proof of the leaf `cum_diff`). -/
theorem cum_diff_proof (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      ∀ u w : Fin m, u ≠ w → IMCore 2 a b σ B C G (SwapAux.remSeq y u w) β →
        ‖cumSum G (SwapAux.remSeq y u w) β (ell0 1 σ) (ell0 1 σ - 2) - cumSum G y β (ell0 1 σ) (ell0 1 σ - 2)‖ ≤
          c / (bigLambda G y * m) := by
  obtain ⟨m₁, A, hcov⟩ := covbounds_Qw a b σ B C hσ0 hσ1 hB hC
  obtain ⟨m₂, hpar⟩ := param_bounds a b σ B C hσ0 hB hC
  set ℓ₀ := ell0 1 σ with hℓ₀
  have hℓ₀2 : 2 ≤ ℓ₀ := by
    rw [hℓ₀, ell0]; have : 0 < ⌈((1 + 1 : ℕ) : ℝ) / σ⌉₊ := Nat.ceil_pos.2 (by positivity); omega
  set r₀ := ℓ₀ - 2
  have hK : ∀ r : ℕ, ∃ K : ℝ, 1 ≤ r → ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ)
      (c c' : ℕ → Fin n → Fin n → ℂ) (Cb μ : ℕ → ℝ) (M : ℝ), 1 ≤ n → S.PosDef → 0 < τ → CovBounds S τ A →
        (∀ ℓ, 0 ≤ Cb ℓ) → (∀ ℓ, 0 ≤ μ ℓ) → CoefBounds ℓ₀ c Cb → CoefBounds ℓ₀ c' Cb →
        ∑ j, ‖c 1 j j - c' 1 j j‖ ≤ μ 1 * (n : ℝ) ^ 2 * Cb 1 →
        ∑ j, ‖c 2 j j - c' 2 j j‖ ≤ μ 2 * (n : ℝ) ^ 2 * Cb 2 →
        (∀ ℓ ∈ Icc 2 ℓ₀, ∑ j, ∑ k ∈ univ.filter (j < ·), ‖c ℓ j k - c' ℓ j k‖ ≤ μ ℓ * (n : ℝ) ^ 2 * Cb ℓ) →
        ProdBound r (max ℓ₀ 2) Cb (fun ℓv => ∑ i, μ (ℓv i)) M →
          ‖kappaPoly S (pairPoly τ ℓ₀ c) r - kappaPoly S (pairPoly τ ℓ₀ c') r‖ ≤ K * (n : ℝ) ^ (r + 1) * M := by
    intro r
    by_cases hr : 1 ≤ r
    · obtain ⟨K, hK⟩ := cumdiff_coef r ℓ₀ hr hℓ₀2 A
      exact ⟨K, fun _ => hK⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose Kf hKf using hK
  set c₀ := 25 * Real.exp (6 * C) with hc₀
  set a' := a + 1 with ha'
  set D := a' / 2 + c₀ with hD
  refine ⟨max (max m₁ m₂) 7, ∑ r ∈ Icc 1 r₀, |Kf r| * D ^ r * r * (2 / a'),
    fun m hm G y β hcore u w huw hcore'' => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hx : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨hτ1, -, hck⟩ := hpar m (by omega) G y β hcore
  set τ := bigLambda G y * m with hτdef
  have hτ : 0 < τ := by linarith
  have ha : 0 ≤ a := (abs_nonneg _).trans (hcore.delta_inf ⟨0, by omega⟩)
  have ha'0 : 0 < a' := by rw [ha']; linarith
  have hc₀0 : 0 ≤ c₀ := by positivity
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hu : 1 ≤ y u := hcore.pos u
  have hw : 1 ≤ y w := hcore.pos w
  set y'' := SwapAux.remSeq y u w with hy''
  have hcL : ∀ ℓ', 2 ≤ ℓ' → ∀ j k, ‖taylorCoeff ℓ' (lam β j k)‖ ≤ c₀ * τ / m := by
    intro ℓ' hℓ' j k
    have := hck ℓ' hℓ' j k
    rw [hτdef, mul_div_assoc, mul_div_cancel_right₀ _ hx.ne']
    linarith
  set Cb := CbR m a' (c₀ * τ / m) τ with hCbdef
  have hCb0 : ∀ ℓ', 0 ≤ Cb ℓ' := by
    intro ℓ'; simp only [hCbdef, CbR]; split_ifs <;> positivity
  have hC2 : Cb 2 = 0 := by simp [hCbdef, CbR]
  have hδ1 : ∀ j, |delta G y β j| ≤ a' := fun j => (hcore.delta_inf j).trans (by linarith)
  have hδ2 : ∀ j, |delta G y'' β j| ≤ a' := fun j => (hcore''.delta_inf j).trans (by linarith)
  have hcb := coefR_bounds G y β hτ hm1 hδ1 hcL ℓ₀ ℓ₀
  have hcb'' := coefR_bounds G y'' β hτ hm1 hδ2 hcL ℓ₀ ℓ₀
  set μ₁ := 2 / ((m : ℝ) * a') with hμ₁
  have hμ₁0 : 0 ≤ μ₁ := by positivity
  set μ : ℕ → ℝ := fun ℓ => if ℓ = 1 then μ₁ else 0 with hμ
  have hμ0 : ∀ ℓ, 0 ≤ μ ℓ := fun ℓ => by simp only [hμ]; split_ifs <;> simp [hμ₁0]
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  -- the coefficient differences: only `c¹_uu`, `c¹_ww` change, by `i/(2τ^{1/2})`
  have d1 : ∑ j, ‖coefR G y'' β τ ℓ₀ 1 j j - coefR G y β τ ℓ₀ 1 j j‖ ≤ μ 1 * (m : ℝ) ^ 2 * Cb 1 := by
    have e : ∀ j, ‖coefR G y'' β τ ℓ₀ 1 j j - coefR G y β τ ℓ₀ 1 j j‖ =
        (if j = u ∨ j = w then 1 / (2 * Real.sqrt τ) else 0) := by
      intro j
      rw [coefR_one, coefR_one, delta_remSeq G y β hu hw]
      by_cases hj : j = u ∨ j = w
      · simp only [hj, ite_true]
        rw [show Complex.I * ((delta G y β j + 1 : ℝ) : ℂ) / (2 * (Real.sqrt τ : ℂ)) -
            Complex.I * (delta G y β j : ℂ) / (2 * (Real.sqrt τ : ℂ)) = Complex.I / (2 * (Real.sqrt τ : ℂ)) by
          push_cast; ring]
        rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, Complex.norm_ofNat]
      · simp [hj]
    simp_rw [e, sum_pair_ind huw]
    simp only [hμ, ite_true, hCbdef, CbR, hμ₁]
    rw [le_iff_eq_or_lt]; left
    field_simp
  have d2 : ∑ j, ‖coefR G y'' β τ ℓ₀ 2 j j - coefR G y β τ ℓ₀ 2 j j‖ ≤ μ 2 * (m : ℝ) ^ 2 * Cb 2 := by
    simp [coefR_two, hC2]
  have d3 : ∀ ℓ ∈ Icc 2 ℓ₀, ∑ j, ∑ k ∈ univ.filter (j < ·),
      ‖coefR G y'' β τ ℓ₀ ℓ j k - coefR G y β τ ℓ₀ ℓ j k‖ ≤ μ ℓ * (m : ℝ) ^ 2 * Cb ℓ := by
    intro ℓ hℓ
    have hℓ2 := (mem_Icc.1 hℓ).1
    have heq : ∀ j k, coefR G y'' β τ ℓ₀ ℓ j k = coefR G y β τ ℓ₀ ℓ j k := by
      intro j k
      rcases Nat.lt_or_ge ℓ 3 with h3 | h3
      · have : ℓ = 2 := by omega
        subst this; rw [coefR_two, coefR_two]
      · rw [coefR_high _ _ _ _ _ h3, coefR_high _ _ _ _ _ h3]
    simp [heq, hμ, show ℓ ≠ 1 by omega]
  -- the product bound with `u = τ^{−1/2}`
  have hpb : ∀ r, 1 ≤ r → ProdBound r ℓ₀ Cb (fun ℓv => ∑ i, μ (ℓv i))
      ((m : ℝ) ^ (-(r : ℝ)) * D ^ r * (τ ^ (-(1 / 2 : ℝ))) ^ (r : ℝ) * (r * μ₁)) := by
    intro r hr
    refine prodBound_gen hx (Real.rpow_pos_of_pos hτ _) (Real.rpow_le_one_of_one_le_of_nonpos hτ1 (by norm_num))
      hD0 hCb0 hC2 (fun _ => 1) (fun ℓ h1 _ => CbR_factor_diff hm1 ha'0.le hc₀0 hτ1 ℓ h1) _
      (fun ℓv => sum_nonneg fun i _ => hμ0 _) (fun ℓv => ?_) (fun ℓv _ _ _ _ => by simp)
    calc ∑ i, μ (ℓv i) ≤ ∑ _i : Fin r, μ₁ := sum_le_sum fun i _ => by simp only [hμ]; split_ifs <;> simp [hμ₁0]
      _ = r * μ₁ := by simp
  -- each cumulant difference
  have hr : ∀ r ∈ Icc 1 r₀, ‖(kappa G y'' β ℓ₀ r - kappa G y β ℓ₀ r) / r.factorial‖ ≤
      |Kf r| * D ^ r * r * (2 / a') / τ := by
    intro r hr
    have hr1 := (mem_Icc.1 hr).1
    have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero r)
    have hRHS : 0 ≤ |Kf r| * D ^ r * r * (2 / a') / τ := by positivity
    rcases Nat.lt_or_ge r 2 with h2 | h2
    · -- `r = 1`: `E W = 0`
      have : r = 1 := by omega
      subst this
      have e1 : kappa G y'' β ℓ₀ 1 - kappa G y β ℓ₀ 1 = 0 := by
        rw [show kappa G y'' β ℓ₀ 1 = kappaPoly (Qw G β)⁻¹ (polyR G y'' β ℓ₀) 1 from rfl,
          show kappa G y β ℓ₀ 1 = kappaPoly (Qw G β)⁻¹ (polyR G y β ℓ₀) 1 from rfl, kappaPoly_one, kappaPoly_one,
          hy'', polyR_remSeq G y β huw hu hw, gaussExp_add, gaussExp_add, gaussExp_C_mul_X, gaussExp_C_mul_X]
        ring
      rw [e1, zero_div, norm_zero]; exact hRHS
    · rw [norm_div, Complex.norm_natCast]
      refine (div_le_self (norm_nonneg _) hfac).trans ?_
      rw [kappa_eq G y'' β hτ le_rfl, kappa_eq G y β hτ le_rfl]
      refine (hKf r hr1 m (Qw G β)⁻¹ τ _ _ Cb μ _ hm1 (MainAux.Qw_posDef G β (by omega) hcore.host).inv hτ (hcov m (by omega) G y β hcore)
        hCb0 hμ0 hcb'' hcb d1 d2 d3 (by
          have h2 : 2 ≤ ℓ₀ := by
            rw [hℓ₀, ell0]; have : 0 < ⌈((1 + 1 : ℕ) : ℝ) / σ⌉₊ := Nat.ceil_pos.2 (by positivity); omega
          rw [max_eq_left h2]; exact hpb r hr1)).trans ?_
      have hτr : (τ ^ (-(1 / 2 : ℝ))) ^ (r : ℝ) ≤ τ⁻¹ := by
        rw [← Real.rpow_mul hτ.le, ← Real.rpow_neg_one]
        apply Real.rpow_le_rpow_of_exponent_le hτ1
        have : (2 : ℝ) ≤ r := by exact_mod_cast h2
        linarith
      have e3 : (m : ℝ) ^ (r + 1) * ((m : ℝ) ^ (-(r : ℝ)) * D ^ r * (τ ^ (-(1 / 2 : ℝ))) ^ (r : ℝ) * (r * μ₁)) =
          D ^ r * r * (2 / a') * (τ ^ (-(1 / 2 : ℝ))) ^ (r : ℝ) := by
        rw [hμ₁, Real.rpow_neg hx.le, Real.rpow_natCast]
        field_simp
        ring
      rw [mul_assoc, e3]
      have hpos : 0 ≤ D ^ r * r * (2 / a') := by positivity
      calc Kf r * (D ^ r * r * (2 / a') * (τ ^ (-(1 / 2 : ℝ))) ^ (r : ℝ))
          ≤ |Kf r| * (D ^ r * r * (2 / a') * (τ ^ (-(1 / 2 : ℝ))) ^ (r : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _)
              (mul_nonneg hpos (Real.rpow_nonneg (Real.rpow_pos_of_pos hτ _).le _))
        _ ≤ |Kf r| * (D ^ r * r * (2 / a') * τ⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτr hpos) (abs_nonneg _)
        _ = |Kf r| * D ^ r * r * (2 / a') / τ := by ring
  rw [cumSum, cumSum, ← sum_sub_distrib]
  simp_rw [← sub_div]
  calc ‖∑ r ∈ Icc 1 r₀, (kappa G y'' β ℓ₀ r - kappa G y β ℓ₀ r) / r.factorial‖
      ≤ ∑ r ∈ Icc 1 r₀, ‖(kappa G y'' β ℓ₀ r - kappa G y β ℓ₀ r) / r.factorial‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Icc 1 r₀, |Kf r| * D ^ r * r * (2 / a') / τ := sum_le_sum hr
    _ = (∑ r ∈ Icc 1 r₀, |Kf r| * D ^ r * r * (2 / a')) / τ := by rw [sum_div]

end MainAux

end RegularSampling.IM
