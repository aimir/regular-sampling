/-
  Daughter theorem, layer D5c: counting. `Σ_{W ∋ i} Σ_U e^{γ|U|} Δ_{U ∪ W} ≤ Σ_{V ∋ i} (4e^γ)^{|V|} Δ_V`
  (each `V` arises from at most `4^{|V|}` pairs), and grouping by `|V|` bounds this by `Σ_t (4e^γ)^t Δ̂_t`.
-/
import RegularSampling.Analysis.IMProof.DHoeff

namespace RegularSampling.IM.DAlg

open MeasureTheory Finset Function DMob

variable {n : ℕ}

theorem sum_pairs_union_le (i : Fin n) (G : Finset (Fin n) → ℝ) (hG : ∀ V, 0 ≤ G V) :
    ∑ W ∈ univ.filter (i ∈ ·), ∑ U, G (U ∪ W) ≤ ∑ V ∈ univ.filter (i ∈ ·), 4 ^ V.card * G V := by
  rw [← sum_product']
  rw [← sum_fiberwise_of_maps_to' (s := (univ.filter (i ∈ ·)) ×ˢ (univ : Finset (Finset (Fin n))))
    (t := univ.filter (i ∈ ·)) (g := fun p => p.2 ∪ p.1) (fun p hp => by
      simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hp ⊢
      exact mem_union_right _ hp) G]
  refine sum_le_sum fun V _ => ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hG V)
  have hsub : ((univ.filter (i ∈ ·)) ×ˢ (univ : Finset (Finset (Fin n)))).filter (fun p => p.2 ∪ p.1 = V) ⊆
      V.powerset ×ˢ V.powerset := fun p hp => by
    simp only [mem_filter, mem_product] at hp
    simp only [mem_product, mem_powerset]
    exact ⟨hp.2 ▸ subset_union_right, hp.2 ▸ subset_union_left⟩
  have := card_le_card hsub
  rw [card_product, card_powerset] at this
  have h4 : ((2 ^ V.card * 2 ^ V.card : ℕ) : ℝ) = 4 ^ V.card := by push_cast; rw [← mul_pow]; norm_num
  rw [← h4]
  exact_mod_cast this

theorem sum_by_card (i : Fin n) (c : ℝ) (D : Finset (Fin n) → ℝ) :
    ∑ V ∈ univ.filter (i ∈ ·), c ^ V.card * D V =
      ∑ t ∈ Icc 1 n, c ^ t * ∑ V ∈ (univ.powersetCard t).filter (i ∈ ·), D V := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (i ∈ ·)) (t := Icc 1 n) (g := Finset.card) (fun V hV => by
      simp only [mem_filter, mem_univ, true_and] at hV
      simp only [mem_Icc]
      exact ⟨card_pos.mpr ⟨i, hV⟩, (card_le_univ V).trans (by simp)⟩)]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  have : (univ.filter (i ∈ ·)).filter (fun V : Finset (Fin n) => V.card = t) =
      (univ.powersetCard t).filter (i ∈ ·) := by
    ext V; simp [mem_powersetCard, and_comm]
  rw [this]
  exact sum_congr rfl fun V hV => by
    simp only [mem_filter, mem_powersetCard] at hV; rw [hV.1.2]

variable {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, Nonempty (Ω i)]
variable (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- **The hypothesis of the decomposition theorem from the `Δ̂` bounds.** -/
theorem hoeff_hyp {f : (∀ i, Ω i) → ℂ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M)
    (D : Finset (Fin n) → ℝ) (hD0 : ∀ V, 0 ≤ D V)
    (hD : ∀ V (z p : ∀ i, Ω i), ‖∑ S ∈ V.powerset, (-1 : ℂ) ^ S.card * f (S.piecewise p z)‖ ≤ D V)
    (Dh : ℕ → ℝ) (hDh : ∀ t, 1 ≤ t → ∀ j : Fin n, ∑ V ∈ (univ.powersetCard t).filter (j ∈ ·), D V ≤ Dh t)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (i : Fin n) :
    ∑ W ∈ univ.filter (i ∈ ·), Gam γ W (hoeff μ hf hM) ≤ ∑ t ∈ Icc 1 n, (12 : ℝ) ^ t * Dh t := by
  have hc : 4 * Real.exp γ ≤ 12 := by
    have := Real.exp_le_exp.mpr hγ1
    have h3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
    linarith
  calc ∑ W ∈ univ.filter (i ∈ ·), Gam γ W (hoeff μ hf hM)
      ≤ ∑ W ∈ univ.filter (i ∈ ·), ∑ U, Real.exp (γ * (U ∪ W).card) * D (U ∪ W) :=
        sum_le_sum fun W _ => (Gam_hoeff_le μ hf hM D hD γ W).trans (sum_le_sum fun U _ =>
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (by exact_mod_cast card_le_card subset_union_left) hγ0)) (hD0 _))
    _ ≤ ∑ V ∈ univ.filter (i ∈ ·), 4 ^ V.card * (Real.exp (γ * V.card) * D V) :=
        sum_pairs_union_le i (fun V => Real.exp (γ * V.card) * D V) fun V => mul_nonneg (Real.exp_pos _).le (hD0 V)
    _ = ∑ V ∈ univ.filter (i ∈ ·), (4 * Real.exp γ) ^ V.card * D V := by
        refine sum_congr rfl fun V _ => ?_
        rw [mul_pow, ← Real.exp_natCast_mul, mul_comm (V.card : ℝ) γ]; ring
    _ = ∑ t ∈ Icc 1 n, (4 * Real.exp γ) ^ t * ∑ V ∈ (univ.powersetCard t).filter (i ∈ ·), D V := sum_by_card i _ D
    _ ≤ ∑ t ∈ Icc 1 n, (12 : ℝ) ^ t * Dh t := sum_le_sum fun t ht => by
        have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
        have h0 : 0 ≤ ∑ V ∈ (univ.powersetCard t).filter (i ∈ ·), D V := sum_nonneg fun V _ => hD0 V
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hc t) (hDh t ht1 i) h0 (by positivity)

end RegularSampling.IM.DAlg
