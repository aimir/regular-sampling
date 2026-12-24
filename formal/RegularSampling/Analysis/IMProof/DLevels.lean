/-
  Daughter theorem, layer D4a: the levels of conditional cumulants. Starting from `kap n = P z` (the decomposition
  `P` placed in degree 1), each coordinate `k` is integrated out by
  `kap k = E^k(kap (k+1)) + log E^k exp(h)`, `h = kap (k+1) − E^k(kap (k+1))`.
  Then `exp(kap j) = E^{[j,n)} exp(P z)` (so `kap 0` holds the normalized cumulants), `kap j` is free in the
  coordinates `≥ j`, and the increments `d = kap (j+1) − kap j` satisfy `E^j exp(d) = 1`.
-/
import RegularSampling.Analysis.IMProof.DTfun

namespace RegularSampling.IM.DAlg

open MeasureTheory Finset Function DMob DExp PowerSeries

variable {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]
variable (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- `E^{[j,n)} = E^j ∘ ⋯ ∘ E^{n−1}`. -/
noncomputable def Eiter (j : ℕ) : A Ω →ₗ[ℂ] A Ω :=
  if h : j < n then (E μ ⟨j, h⟩).comp (Eiter (j + 1)) else LinearMap.id
termination_by n - j

theorem Eiter_of_lt {j : ℕ} (h : j < n) : Eiter μ j = (E μ ⟨j, h⟩).comp (Eiter μ (j + 1)) := by
  rw [Eiter, dif_pos h]

theorem Eiter_of_ge {j : ℕ} (h : n ≤ j) : Eiter μ j = LinearMap.id := by
  rw [Eiter, dif_neg (by omega)]

theorem Eiter_one (j : ℕ) : Eiter μ j (1 : A Ω) = 1 := by
  by_cases h : j < n
  · rw [Eiter_of_lt μ h, LinearMap.comp_apply, Eiter_one (j + 1), E_one]
  · rw [Eiter_of_ge μ (by omega)]; rfl
termination_by n - j

/-- `E^{[j,n)}(a X) = a E^{[j,n)} X` when `a` is free in the coordinates `≥ j`. -/
theorem Eiter_mul_left (j : ℕ) {a : A Ω} (ha : ∀ k : Fin n, j ≤ k.val → a ∈ free k) (X : A Ω) :
    Eiter μ j (a * X) = a * Eiter μ j X := by
  by_cases h : j < n
  · rw [Eiter_of_lt μ h, LinearMap.comp_apply, LinearMap.comp_apply,
      Eiter_mul_left (j + 1) (fun k hk => ha k (by omega)) X, E_mul_left μ (ha ⟨j, h⟩ le_rfl)]
  · rw [Eiter_of_ge μ (by omega)]; rfl
termination_by n - j

theorem Eiter_free (j : ℕ) (X : A Ω) : ∀ k : Fin n, j ≤ k.val → Eiter μ j X ∈ free k := by
  intro k hk
  have h : j < n := lt_of_le_of_lt hk k.2
  rw [Eiter_of_lt μ h, LinearMap.comp_apply]
  by_cases hjk : k.val = j
  · have : k = ⟨j, h⟩ := Fin.ext hjk
    subst this; exact E_mem_free μ _ _
  · exact E_mem_free_of_ne μ (fun h' => hjk (by rw [h'])) (Eiter_free (j + 1) X k (by omega))
termination_by n - j

theorem Eiter_free_of_lt (j : ℕ) {X : A Ω} {k : Fin n} (hk : k.val < j) (hX : X ∈ free k) :
    Eiter μ j X ∈ free k := by
  by_cases h : j < n
  · rw [Eiter_of_lt μ h, LinearMap.comp_apply]
    exact E_mem_free_of_ne μ (fun h' => by rw [h'] at hk; exact lt_irrefl _ hk)
      (Eiter_free_of_lt (j + 1) (by omega) hX)
  · rw [Eiter_of_ge μ (by omega)]; exact hX
termination_by n - j

/-! ### One level -/

/-- `h = K − E^k K`. -/
noncomputable def hser (k : Fin n) (K : (A Ω)⟦X⟧) : (A Ω)⟦X⟧ := K - cmap (E μ k) K

/-- `δ = log E^k exp(h)`. -/
noncomputable def dser (k : Fin n) (K : (A Ω)⟦X⟧) : (A Ω)⟦X⟧ :=
  plog (𝕜 := ℂ) (cmap (E μ k) (pexp (𝕜 := ℂ) (hser μ k K)))

/-- `K ↦ E^k K + log E^k exp(K − E^k K)`. -/
noncomputable def step (k : Fin n) (K : (A Ω)⟦X⟧) : (A Ω)⟦X⟧ := cmap (E μ k) K + dser μ k K

theorem constantCoeff_cmapE (k : Fin n) {K : (A Ω)⟦X⟧} (hK : constantCoeff K = 0) :
    constantCoeff (cmap (E μ k) K) = 0 := by
  rw [constantCoeff_cmap, hK, map_zero]

theorem constantCoeff_hser (k : Fin n) {K : (A Ω)⟦X⟧} (hK : constantCoeff K = 0) :
    constantCoeff (hser μ k K) = 0 := by
  rw [hser, map_sub, hK, constantCoeff_cmapE μ k hK, sub_zero]

theorem constantCoeff_Epexp (k : Fin n) (K : (A Ω)⟦X⟧) :
    constantCoeff (cmap (E μ k) (pexp (𝕜 := ℂ) K)) = 1 := by
  rw [constantCoeff_cmap, constantCoeff_pexp, E_one]

theorem constantCoeff_step (k : Fin n) {K : (A Ω)⟦X⟧} (hK : constantCoeff K = 0) :
    constantCoeff (step μ k K) = 0 := by
  rw [step, map_add, constantCoeff_cmapE μ k hK, dser, constantCoeff_plog, add_zero]

theorem E_coeff_hser (k : Fin n) (K : (A Ω)⟦X⟧) (q : ℕ) : E μ k (coeff q (hser μ k K)) = 0 := by
  rw [hser, map_sub, coeff_cmap, E_sub_self]

theorem coeff_cmapE_mem (k : Fin n) (K : (A Ω)⟦X⟧) (q : ℕ) : coeff q (cmap (E μ k) K) ∈ free k := by
  rw [coeff_cmap]; exact E_mem_free μ k _

/-- `exp(step K) = E^k exp(K)`. -/
theorem pexp_step (k : Fin n) {K : (A Ω)⟦X⟧} (hK : constantCoeff K = 0) :
    pexp (𝕜 := ℂ) (step μ k K) = cmap (E μ k) (pexp (𝕜 := ℂ) K) := by
  rw [step, dser, pexp_add (constantCoeff_cmapE μ k hK) (constantCoeff_plog _),
    pexp_plog (constantCoeff_Epexp μ k _)]
  have hfree : ∀ i, coeff i (pexp (𝕜 := ℂ) (cmap (E μ k) K)) ∈ free k :=
    coeff_pexp_mem (free k) (coeff_cmapE_mem μ k K)
  rw [← cmap_mul_left (E μ k) (fun i b => E_mul_left μ (hfree i) b),
    ← pexp_add (constantCoeff_cmapE μ k hK) (constantCoeff_hser μ k hK), hser, add_sub_cancel]

/-- Freeness is preserved by a step and gained in the integrated coordinate. -/
theorem step_free (k : Fin n) {K : (A Ω)⟦X⟧} {k' : Fin n} (hk' : k' ≠ k) (hK : ∀ q, coeff q K ∈ free k')
    (q : ℕ) : coeff q (step μ k K) ∈ free k' := by
  have h1 : ∀ q, coeff q (cmap (E μ k) K) ∈ free k' := fun q => by
    rw [coeff_cmap]; exact E_mem_free_of_ne μ hk' (hK q)
  have h2 : ∀ q, coeff q (hser μ k K) ∈ free k' := fun q => by
    rw [hser, map_sub]; exact (free k').sub_mem (hK q) (h1 q)
  have h3 : ∀ q, coeff q (cmap (E μ k) (pexp (𝕜 := ℂ) (hser μ k K))) ∈ free k' := fun q => by
    rw [coeff_cmap]; exact E_mem_free_of_ne μ hk' (coeff_pexp_mem (free k') h2 q)
  rw [step, map_add, dser]
  exact (free k').add_mem (h1 q) (coeff_plog_mem (free k') h3 q)

theorem step_free_self (k : Fin n) (K : (A Ω)⟦X⟧) (q : ℕ) : coeff q (step μ k K) ∈ free k := by
  have h3 : ∀ q, coeff q (cmap (E μ k) (pexp (𝕜 := ℂ) (hser μ k K))) ∈ free k := coeff_cmapE_mem μ k _
  rw [step, map_add, dser]
  exact (free k).add_mem (coeff_cmapE_mem μ k K q) (coeff_plog_mem (free k) h3 q)

/-- `δ` has no linear term. -/
theorem coeff_one_dser (k : Fin n) {K : (A Ω)⟦X⟧} (hK : constantCoeff K = 0) : coeff 1 (dser μ k K) = 0 := by
  rw [dser, coeff_plog_eq ℂ (constantCoeff_Epexp μ k _) le_rfl, logPart]
  simp only [sum_range_succ, range_one, sum_singleton, if_pos, zero_smul, zero_add, one_ne_zero, if_false,
    Nat.sub_self, pow_zero, Nat.cast_one, div_one, one_smul, pow_one, map_sub, coeff_cmap, coeff_one]
  rw [coeff_pexp_eq ℂ (constantCoeff_hser μ k hK) le_rfl, expPart]
  simp only [sum_range_succ, range_one, sum_singleton, map_add, coeff_smul, pow_zero, pow_one, coeff_one]
  simp [E_coeff_hser, E_one]

/-! ### The levels -/

/-- The conditional cumulants of level `j` (normalized by `r!`), as a power series. -/
noncomputable def kap (P : A Ω) (j : ℕ) : (A Ω)⟦X⟧ :=
  if h : j < n then step μ ⟨j, h⟩ (kap P (j + 1)) else monomial 1 P
termination_by n - j

theorem kap_of_lt (P : A Ω) {j : ℕ} (h : j < n) : kap μ P j = step μ ⟨j, h⟩ (kap μ P (j + 1)) := by
  rw [kap, dif_pos h]

theorem kap_of_ge (P : A Ω) {j : ℕ} (h : n ≤ j) : kap μ P j = monomial 1 P := by
  rw [kap, dif_neg (by omega)]

theorem constantCoeff_kap (P : A Ω) (j : ℕ) : constantCoeff (kap μ P j) = 0 := by
  by_cases h : j < n
  · rw [kap_of_lt μ P h]; exact constantCoeff_step μ _ (constantCoeff_kap P (j + 1))
  · rw [kap_of_ge μ P (by omega), ← coeff_zero_eq_constantCoeff_apply, coeff_monomial, if_neg (by omega)]
termination_by n - j

theorem kap_free (P : A Ω) (j : ℕ) : ∀ k : Fin n, j ≤ k.val → ∀ q, coeff q (kap μ P j) ∈ free k := by
  intro k hk q
  have h : j < n := lt_of_le_of_lt hk k.2
  rw [kap_of_lt μ P h]
  by_cases hjk : k.val = j
  · have : k = ⟨j, h⟩ := Fin.ext hjk
    subst this; exact step_free_self μ _ _ q
  · exact step_free μ _ (fun h' => hjk (by rw [h'])) (fun q => kap_free P (j + 1) k (by omega) q) q
termination_by n - j

/-- `exp(kap j) = E^{[j,n)} exp(P z)`. -/
theorem pexp_kap (P : A Ω) (j : ℕ) :
    pexp (𝕜 := ℂ) (kap μ P j) = cmap (Eiter μ j) (pexp (𝕜 := ℂ) (monomial 1 P)) := by
  by_cases h : j < n
  · rw [kap_of_lt μ P h, pexp_step μ _ (constantCoeff_kap μ P (j + 1)), pexp_kap P (j + 1), Eiter_of_lt μ h]
    ext q; simp
  · rw [kap_of_ge μ P (by omega), Eiter_of_ge μ (by omega)]
    ext q; simp
termination_by n - j

/-- The increment `kap (j+1) − kap j = h − δ`. -/
theorem kap_sub (P : A Ω) {j : ℕ} (h : j < n) :
    kap μ P (j + 1) - kap μ P j = hser μ ⟨j, h⟩ (kap μ P (j + 1)) - dser μ ⟨j, h⟩ (kap μ P (j + 1)) := by
  rw [kap_of_lt μ P h, step, hser]; ring

/-- `E^j exp(kap (j+1) − kap j) = 1`. -/
theorem E_pexp_incr (P : A Ω) {j : ℕ} (h : j < n) :
    cmap (E μ ⟨j, h⟩) (pexp (𝕜 := ℂ) (kap μ P (j + 1) - kap μ P j)) = 1 := by
  have hd : constantCoeff (kap μ P (j + 1) - kap μ P j) = 0 := by
    rw [map_sub, constantCoeff_kap, constantCoeff_kap, sub_zero]
  have hfree : ∀ i, coeff i (pexp (𝕜 := ℂ) (kap μ P j)) ∈ free ⟨j, h⟩ :=
    coeff_pexp_mem (free ⟨j, h⟩) (kap_free μ P j ⟨j, h⟩ le_rfl)
  have e1 : pexp (𝕜 := ℂ) (kap μ P (j + 1)) =
      pexp (𝕜 := ℂ) (kap μ P j) * pexp (𝕜 := ℂ) (kap μ P (j + 1) - kap μ P j) := by
    rw [← pexp_add (constantCoeff_kap μ P j) hd, add_sub_cancel]
  have e2 : cmap (E μ ⟨j, h⟩) (pexp (𝕜 := ℂ) (kap μ P (j + 1))) = pexp (𝕜 := ℂ) (kap μ P j) := by
    rw [kap_of_lt μ P h, pexp_step μ _ (constantCoeff_kap μ P (j + 1))]
  rw [e1, cmap_mul_left (E μ ⟨j, h⟩) (fun i b => E_mul_left μ (hfree i) b)] at e2
  have hu := isUnit_pexp (𝕜 := ℂ) (kap μ P j)
  exact hu.mul_left_cancel (e2.trans (mul_one _).symm)

end RegularSampling.IM.DAlg
