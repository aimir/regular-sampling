/-
  Daughter theorem, layer D5d: identification. The normalized cumulants are the logarithm of the normalized moments,
  `log Σ_q μ_q z^q/q! = Σ_r κ_r z^r/r!` (with `κ = cumulant μ` given by the recursion of `BetaModel`), so the level
  `kap 0` evaluated anywhere at `U = ∅` holds `κ_r(f)/r!` for the Hoeffding decomposition of `f`.
-/
import RegularSampling.Analysis.IMProof.DHoeff2
import RegularSampling.Analysis.BetaModel

namespace RegularSampling.IM.DAlg

open MeasureTheory Finset Function DMob DExp PowerSeries

/-- `log Σ_q μ_q z^q/q! = Σ_r κ_r z^r/r!`. -/
theorem plog_moments (m : ℕ → ℂ) (h0 : m 0 = 1) :
    plog (𝕜 := ℂ) (mk fun q => m q / (q.factorial : ℂ)) = mk fun r => cumulant m r / (r.factorial : ℂ) := by
  set ℓ : ℂ⟦X⟧ := mk fun r => cumulant m r / (r.factorial : ℂ) with hℓ
  set M : ℂ⟦X⟧ := mk fun q => m q / (q.factorial : ℂ) with hM
  have hℓ0 : constantCoeff ℓ = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hℓ, coeff_mk, cumulant]; simp
  have hM0 : constantCoeff M = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hM, coeff_mk, h0]; simp
  have hode : zD M = zD ℓ * M := by
    ext q
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq; simp [coeff_mul]
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [coeff_zD, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => coeff a (zD ℓ) * coeff b M) (r + 1), sum_range_succ']
    simp only [coeff_zD, hℓ, hM, coeff_mk, Nat.cast_zero, zero_mul, add_zero]
    -- the cumulant recursion
    have hc : cumulant m (r + 1) = m (r + 1) - ∑ s ∈ range r, (r.choose s : ℂ) * cumulant m (s + 1) * m (r - s) := by
      rw [cumulant, Fin.sum_univ_eq_sum_range (fun s => (r.choose s : ℂ) * cumulant m (s + 1) * m (r - s))]
    have hm : m (r + 1) = ∑ s ∈ range (r + 1), (r.choose s : ℂ) * cumulant m (s + 1) * m (r - s) := by
      rw [sum_range_succ, Nat.choose_self, Nat.sub_self, h0]; push_cast; rw [hc]; ring
    have hr : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
    have hterm : ∀ s ∈ range (r + 1), ((s + 1 : ℕ) : ℂ) * (cumulant m (s + 1) / ((s + 1).factorial : ℂ)) *
        (m (r + 1 - (s + 1)) / ((r + 1 - (s + 1)).factorial : ℂ)) =
        (r.choose s : ℂ) * cumulant m (s + 1) * m (r - s) / (r.factorial : ℂ) := fun s hs => by
      have hsr : s ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hs)
      have hfac := Nat.choose_mul_factorial_mul_factorial hsr
      rw [show r + 1 - (s + 1) = r - s by omega, Nat.factorial_succ]
      have h1 : (s.factorial : ℂ) ≠ 0 := by exact_mod_cast s.factorial_ne_zero
      have h2 : ((r - s).factorial : ℂ) ≠ 0 := by exact_mod_cast (r - s).factorial_ne_zero
      have h3 : ((s + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
      have h4 : ((r.choose s : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hsr).ne'
      rw [← hfac]; push_cast; field_simp
    rw [sum_congr rfl hterm, ← sum_div, ← hm, Nat.factorial_succ]
    push_cast
    have h3 : ((r : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    field_simp
  have hpexp : pexp (𝕜 := ℂ) ℓ = M :=
    ode_unique ℂ (u := zD ℓ) (constantCoeff_zD ℓ) (zD_pexp hℓ0) hode (by rw [constantCoeff_pexp, hM0])
  rw [← hpexp, plog_pexp hℓ0]

theorem coeff_pexp_monomial_one {R : Type*} [CommRing R] [Algebra ℂ R] (P : R) (q : ℕ) :
    coeff q (pexp (𝕜 := ℂ) (monomial 1 P)) = ((q.factorial : ℂ)⁻¹) • P ^ q := by
  have h0 : constantCoeff (monomial 1 P : R⟦X⟧) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, if_neg (by omega)]
  rw [coeff_pexp_eq ℂ h0 le_rfl, expPart, map_sum]
  simp only [coeff_smul, monomial_pow, mul_one, coeff_monomial]
  rw [sum_eq_single q]
  · simp
  · intro b _ hb; rw [if_neg (Ne.symm hb), smul_zero]
  · intro h; simp at h

variable {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, Nonempty (Ω i)]
variable (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- A family free in every coordinate is constant. -/
theorem free_all_const {X : A Ω} (hX : ∀ k, X ∈ free k) (U : Finset (Fin n)) (z z₀ : ∀ i, Ω i) :
    X.1 U z = X.1 ∅ z₀ := by
  induction U using Finset.induction_on with
  | empty => exact X.loc (by simp)
  | insert k U _ ih => rw [free_insert (hX k), ih]

/-- **`kap 0` holds the cumulants**: `κ_{0,r}(∅) = κ_r(P([n]))/r!`. -/
theorem kap_zero_eval (P : A Ω) (z₀ : ∀ i, Ω i) (r : ℕ) :
    (coeff r (kap μ P 0)).1 ∅ z₀ =
      cumulant (fun q => ∫ z, (P.1 univ z) ^ q ∂Measure.pi μ) r / (r.factorial : ℂ) := by
  set ev := evalA (Ω := Ω) ∅ z₀
  set mom : ℕ → ℂ := fun q => ∫ z, (P.1 univ z) ^ q ∂Measure.pi μ
  have hmom0 : mom 0 = 1 := by simp [mom]
  have h1 : map ev.toRingHom (pexp (𝕜 := ℂ) (kap μ P 0)) = mk fun q => mom q / (q.factorial : ℂ) := by
    ext q
    rw [coeff_map, pexp_kap, coeff_cmap, coeff_mk, coeff_pexp_monomial_one]
    show (Eiter μ 0 (((q.factorial : ℂ)⁻¹) • P ^ q)).1 ∅ z₀ = _
    rw [Eiter_zero_apply]
    simp only [A.smul_apply, A.pow_apply, mom]
    rw [integral_const_mul, div_eq_inv_mul]
  have h2 : map ev.toRingHom (kap μ P 0) = mk fun r => cumulant mom r / (r.factorial : ℂ) := by
    have hc : constantCoeff (map ev.toRingHom (kap μ P 0)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_kap, map_zero]
    rw [← plog_pexp (𝕜 := ℂ) hc, ← map_pexp, h1, plog_moments mom hmom0]
  have := congrArg (coeff r) h2
  rw [coeff_map, coeff_mk] at this
  exact this

end RegularSampling.IM.DAlg
