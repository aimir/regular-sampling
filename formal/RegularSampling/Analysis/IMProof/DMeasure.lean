/-
  Daughter theorem, layer D5a: the expectations `E^k` against the product measure. Replacing coordinate `k` by an
  independent sample preserves `Π_i μ_i`, so `∫ E^k X (V) = ∫ X (V ∪ {k})`, hence
  `∫ E^{[j,n)} X (V) = ∫ X (V ∪ [j, n))`, and `E^{[0,n)} X (∅) ≡ ∫ X ([n]) dΠ_i μ_i`.
-/
import RegularSampling.Analysis.IMProof.DMain

namespace RegularSampling.IM.DAlg

open MeasureTheory Finset Function

variable {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]
variable (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

theorem measurePreserving_update (k : Fin n) :
    MeasurePreserving (fun p : (∀ i, Ω i) × Ω k => update p.1 k p.2) ((Measure.pi μ).prod (μ k))
      (Measure.pi μ) := by
  refine ⟨measurable_update', ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (∀ i, Ω i) × Ω k => update p.1 k p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (update s k Set.univ)) ×ˢ s k := by
    ext ⟨z, t⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h k⟩
      by_cases hi : i = k
      · subst hi; simp
      · have := h i; rw [update_of_ne hi] at this; rw [update_of_ne hi]; exact this
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = k
      · subst hi; simpa using h2
      · rw [update_of_ne hi]; have := h1 i; rwa [update_of_ne hi] at this
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase univ (fun i => μ i (s i)) (mem_univ k),
    ← Finset.mul_prod_erase univ (fun i => μ i (update s k Set.univ i)) (mem_univ k)]
  simp only [update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [update_of_ne (ne_of_mem_erase hi)]

theorem integral_update (k : Fin n) {F : (∀ i, Ω i) → ℂ} (hF : Measurable F) {C : ℝ} (hC : ∀ z, ‖F z‖ ≤ C) :
    ∫ z, (∫ t, F (update z k t) ∂μ k) ∂Measure.pi μ = ∫ z, F z ∂Measure.pi μ := by
  have hm : Measurable fun p : (∀ i, Ω i) × Ω k => F (update p.1 k p.2) := hF.comp measurable_update'
  have hint : Integrable (fun p : (∀ i, Ω i) × Ω k => F (update p.1 k p.2)) ((Measure.pi μ).prod (μ k)) :=
    Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun p => hC _)
  have hmap := (measurePreserving_update μ k).map_eq
  calc ∫ z, (∫ t, F (update z k t) ∂μ k) ∂Measure.pi μ
      = ∫ p, F (update p.1 k p.2) ∂((Measure.pi μ).prod (μ k)) := (integral_prod _ hint).symm
    _ = ∫ z, F z ∂(Measure.map (fun p : (∀ i, Ω i) × Ω k => update p.1 k p.2) ((Measure.pi μ).prod (μ k))) :=
        (integral_map measurable_update'.aemeasurable (by rw [hmap]; exact hF.aestronglyMeasurable)).symm
    _ = ∫ z, F z ∂Measure.pi μ := by rw [hmap]

theorem integral_E (k : Fin n) (X : A Ω) (V : Finset (Fin n)) :
    ∫ z, (E μ k X).1 V z ∂Measure.pi μ = ∫ z, X.1 (insert k V) z ∂Measure.pi μ := by
  obtain ⟨C, -, hC⟩ := X.exists_bound
  simp only [E_apply]
  exact integral_update μ k (X.measurable _) (fun z => hC _ z)

/-- The coordinates `≥ j`. -/
def Hset (j : ℕ) : Finset (Fin n) := univ.filter fun k => j ≤ k.val

theorem integral_Eiter (j : ℕ) (X : A Ω) (V : Finset (Fin n)) :
    ∫ z, (Eiter μ j X).1 V z ∂Measure.pi μ = ∫ z, X.1 (V ∪ Hset j) z ∂Measure.pi μ := by
  by_cases h : j < n
  · have hs : insert (⟨j, h⟩ : Fin n) V ∪ Hset (j + 1) = V ∪ Hset j := by
      ext k
      simp only [mem_union, mem_insert, Hset, mem_filter, mem_univ, true_and, Fin.ext_iff]
      by_cases hk : k ∈ V <;> simp only [hk, or_true, true_or, or_false, false_or] <;> omega
    rw [Eiter_of_lt μ h, LinearMap.comp_apply, integral_E, integral_Eiter (j + 1), hs]
  · rw [Eiter_of_ge μ (by omega)]
    have : Hset (n := n) j = ∅ := by
      ext k; simp only [Hset, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_le]; omega
    rw [this, union_empty]; rfl
termination_by n - j

/-- `E^{[0,n)} X (∅) = ∫ X ([n]) dΠ_i μ_i`. -/
theorem Eiter_zero_apply (X : A Ω) (x : ∀ i, Ω i) :
    (Eiter μ 0 X).1 ∅ x = ∫ z, X.1 univ z ∂Measure.pi μ := by
  have hc : ∀ z, (Eiter μ 0 X).1 ∅ z = (Eiter μ 0 X).1 ∅ x := fun z => (Eiter μ 0 X).loc (by simp)
  have e1 : ∫ z, (Eiter μ 0 X).1 ∅ z ∂Measure.pi μ = (Eiter μ 0 X).1 ∅ x := by
    simp only [hc, integral_const, probReal_univ, one_smul]
  rw [← e1, integral_Eiter]
  congr 2
  ext k; simp [Hset]

end RegularSampling.IM.DAlg
