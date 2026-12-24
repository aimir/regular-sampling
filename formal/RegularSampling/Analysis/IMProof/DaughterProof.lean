/-
  Daughter theorem, layer D5f: from `ℝ^n` with supports `S_i` to the product of the subtypes `S_i`, and the proof of
  `daughterthm` from `DAlg.daughter_abstract` (with the case `α = 0` obtained as a limit).
-/
import RegularSampling.Analysis.IMProof.DaughterDefs
import RegularSampling.Analysis.IMProof.DAbstract

namespace RegularSampling.IM

namespace DaughterAux

open Finset MeasureTheory

variable {n : ℕ}

theorem measure_subtype_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ} (hS : MeasurableSet S)
    (hμS : μ Sᶜ = 0) : μ S = 1 := by
  have := measure_add_measure_compl (μ := μ) hS
  rw [hμS, add_zero, measure_univ] at this
  exact this

theorem comap_apply_subtype {μ : Measure ℝ} {S : Set ℝ} (hS : MeasurableSet S) {s : Set S} (hs : MeasurableSet s) :
    μ.comap Subtype.val s = μ (Subtype.val '' s) :=
  Measure.comap_apply _ Subtype.val_injective (fun _ ht => hS.subtype_image ht) _ hs

theorem isProb_comap {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ} (hS : MeasurableSet S)
    (hμS : μ Sᶜ = 0) : IsProbabilityMeasure (μ.comap (Subtype.val : S → ℝ)) :=
  ⟨by rw [comap_apply_subtype hS MeasurableSet.univ, Set.image_univ, Subtype.range_coe,
    measure_subtype_eq_one hS hμS]⟩

/-- `Π_i (μ_i restricted to S_i)` is carried to `Π_i μ_i` by the inclusion. -/
theorem map_subtype_pi (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (S : Fin n → Set ℝ)
    (hS : ∀ i, MeasurableSet (S i)) (hμS : ∀ i, μ i (S i)ᶜ = 0) :
    haveI := fun i => isProb_comap (hS i) (hμS i)
    Measure.map (fun z : (∀ i, S i) => fun i => (z i : ℝ)) (Measure.pi fun i => (μ i).comap Subtype.val) =
      Measure.pi μ := by
  haveI := fun i => isProb_comap (hS i) (hμS i)
  have hφ : Measurable fun z : (∀ i, S i) => fun i => (z i : ℝ) :=
    measurable_pi_iff.mpr fun i => measurable_subtype_coe.comp (measurable_pi_apply i)
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hφ (MeasurableSet.univ_pi hs)]
  have hpre : (fun z : (∀ i, S i) => fun i => (z i : ℝ)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => Subtype.val ⁻¹' s i := by
    ext z; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [comap_apply_subtype (hS i) (measurable_subtype_coe (hs i)), Subtype.image_preimage_coe, Set.inter_comm]
  exact measure_inter_conull (hμS i)

/-- **[Isaev, arXiv:2508.16952, Theorem 1.2]**, in the form of `daughterthm`. -/
theorem daughter_proof (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (S : Fin n → Set ℝ)
    (hS : ∀ i, MeasurableSet (S i)) (hμS : ∀ i, μ i (S i)ᶜ = 0) (g : (Fin n → ℝ) → ℂ) (hg : Measurable g)
    (M : ℝ) (hgM : ∀ x ∈ Set.univ.pi S, ‖g x‖ ≤ M) (D : Finset (Fin n) → ℝ) (hD : DeltaBounds g (Set.univ.pi S) D)
    (Dh : ℕ → ℝ) (hDh : DhatBounds D Dh) (s : ℕ) (hs : 1 ≤ s) (α : ℝ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1 / 100) (hneed : AlphaNeed n α Dh) :
    ∃ K : ℂ, ‖K‖ ≤ Real.exp (n * (100 * α) ^ (s + 1)) - 1 ∧
      ∫ x, Complex.exp (g x) ∂(Measure.pi μ) =
        (1 + K) * Complex.exp (∑ r ∈ Icc 1 s, cumMeasure (Measure.pi μ) g r / r.factorial) := by
  haveI := fun i => isProb_comap (hS i) (hμS i)
  haveI : ∀ i, Nonempty (S i) := fun i =>
    (nonempty_of_measure_ne_zero (μ := μ i) (by rw [measure_subtype_eq_one (hS i) (hμS i)]; simp)).to_subtype
  set μ' : ∀ i, Measure (S i) := fun i => (μ i).comap Subtype.val
  set φ : (∀ i, S i) → (Fin n → ℝ) := fun z i => (z i : ℝ) with hφdef
  have hφ : Measurable φ := measurable_pi_iff.mpr fun i => measurable_subtype_coe.comp (measurable_pi_apply i)
  have hφS : ∀ z, φ z ∈ Set.univ.pi S := fun z i _ => (z i).2
  set f : (∀ i, S i) → ℂ := fun z => g (φ z)
  have hf : Measurable f := hg.comp hφ
  have hfM : ∀ z, ‖f z‖ ≤ M := fun z => hgM _ (hφS z)
  have hmap := map_subtype_pi μ S hS hμS
  have htr : ∀ F : (Fin n → ℝ) → ℂ, Measurable F → ∫ x, F x ∂Measure.pi μ = ∫ z, F (φ z) ∂Measure.pi μ' :=
    fun F hF => by
      rw [← hmap]
      exact integral_map hφ.aemeasurable hF.aestronglyMeasurable
  set z₀ : ∀ i, S i := fun i => Classical.arbitrary _
  have hD0 : ∀ V, 0 ≤ D V := fun V => (norm_nonneg _).trans (hD V _ _ (hφS z₀) (hφS z₀))
  have hDf : ∀ V (z p : ∀ i, S i), ‖∑ S' ∈ V.powerset, (-1 : ℂ) ^ S'.card * f (S'.piecewise p z)‖ ≤ D V := by
    intro V z p
    have h := hD V (φ z) (φ p) (hφS z) (hφS p)
    unfold altSum at h
    have e : ∀ S' : Finset (Fin n), f (S'.piecewise p z) = g (S'.piecewise (φ p) (φ z)) := fun S' => by
      simp only [f]; congr 1; funext i
      by_cases hi : i ∈ S' <;> simp [φ, hi]
    simp only [e]
    exact h
  have hcum : ∀ r, cumMeasure (Measure.pi μ) g r = cumulant (fun q => ∫ z, f z ^ q ∂Measure.pi μ') r :=
    fun r => by
      unfold cumMeasure; congr 1; funext q; exact htr (fun x => g x ^ q) (hg.pow_const q)
  have hexp : ∫ x, Complex.exp (g x) ∂Measure.pi μ = ∫ z, Complex.exp (f z) ∂Measure.pi μ' :=
    htr _ hg.cexp
  set c := ∑ r ∈ Icc 1 s, cumMeasure (Measure.pi μ) g r / r.factorial
  have hc : c = ∑ r ∈ Icc 1 s, cumulant (fun q => ∫ z, f z ^ q ∂Measure.pi μ') r / (r.factorial : ℂ) :=
    sum_congr rfl fun r _ => by rw [hcum]
  set K := Complex.exp (-c) * ∫ x, Complex.exp (g x) ∂Measure.pi μ - 1
  refine ⟨K, ?_, ?_⟩
  · -- the bound, for every admissible `α' > 0`
    have hall : ∀ a, 0 < a → a ≤ 1 / 100 → ∑ t ∈ Icc 1 n, (12 : ℝ) ^ t * Dh t ≤ a →
        ‖K‖ ≤ Real.exp (n * (16 * a) ^ (s + 1)) - 1 := fun a ha0 ha1 hna => by
      have := DAlg.daughter_abstract μ' hf hfM D hD0 hDf Dh hDh hs ha0 ha1 hna
      rw [← hc, ← hexp] at this
      exact this
    rcases hα0.lt_or_eq with hpos | hzero
    · refine (hall α hpos hα1 hneed).trans ?_
      have h1 : (16 * α) ^ (s + 1) ≤ (100 * α) ^ (s + 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
      have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n))
      linarith
    · subst hzero
      have h0 : Real.exp (n * (100 * 0) ^ (s + 1)) - 1 = 0 := by simp [zero_pow (Nat.succ_ne_zero s)]
      rw [h0]
      by_contra hK
      push_neg at hK
      set a := min (1 / 100) (min (1 / (64 * ((n : ℝ) + 1))) (‖K‖ / (64 * ((n : ℝ) + 1))))
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have ha0 : 0 < a := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
      have ha1 : a ≤ 1 / 100 := min_le_left _ _
      have ha2 : a ≤ 1 / (64 * ((n : ℝ) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      have ha3 : a ≤ ‖K‖ / (64 * ((n : ℝ) + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have hb := hall a ha0 ha1 (by unfold AlphaNeed at hneed; linarith)
      have h16 : (16 * a) ^ (s + 1) ≤ 16 * a :=
        pow_le_of_le_one (by positivity) (by linarith) (Nat.succ_ne_zero s)
      set x := (n : ℝ) * (16 * a) ^ (s + 1)
      have hx0 : 0 ≤ x := by positivity
      have hxa : x ≤ 16 * (n : ℝ) * a := by
        calc x ≤ (n : ℝ) * (16 * a) := mul_le_mul_of_nonneg_left h16 (Nat.cast_nonneg n)
          _ = 16 * n * a := by ring
      have hnn : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hx1 : x ≤ 1 / 4 := by
        refine hxa.trans ?_
        calc 16 * (n : ℝ) * a ≤ 16 * ((n : ℝ) + 1) * (1 / (64 * ((n : ℝ) + 1))) := by gcongr
          _ = 1 / 4 := by field_simp; ring
      have hxK : x ≤ ‖K‖ / 4 := by
        refine hxa.trans ?_
        calc 16 * (n : ℝ) * a ≤ 16 * ((n : ℝ) + 1) * (‖K‖ / (64 * ((n : ℝ) + 1))) := by gcongr
          _ = ‖K‖ / 4 := by field_simp; ring
      have hexp1 := Real.abs_exp_sub_one_le (x := x) (by rw [abs_of_nonneg hx0]; linarith)
      rw [abs_of_nonneg (by linarith [Real.add_one_le_exp x]), abs_of_nonneg hx0] at hexp1
      linarith
  · rw [show (1 + K) = Complex.exp (-c) * ∫ x, Complex.exp (g x) ∂Measure.pi μ by ring, mul_comm,
      ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

end DaughterAux

end RegularSampling.IM
