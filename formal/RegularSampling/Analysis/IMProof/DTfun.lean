/-
  Daughter theorem, layer D3c: the level functionals `T_L(X) = Σ_{W ⊆ L} Γ_W(X)` and
  `T_{L,i}(X) = Σ_{W ⊆ L, i ∈ W} Γ_W(X)`, for the set `L` of coordinates still present at a level. `T_L` is
  submultiplicative and `T_{L,i}` obeys the product rule relative to it (from the Leibniz bound for `Γ`); both are
  contracted by `E^k` for `k ∉ L`. The norm `‖·‖_γ` is submultiplicative as well.
-/
import RegularSampling.Analysis.IMProof.DGamma
import RegularSampling.Analysis.IMProof.DMaj

namespace RegularSampling.IM.DAlg

open MeasureTheory Finset Function DMob DExp

variable {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, Nonempty (Ω i)]

/-- `T_L(X) = Σ_{W ⊆ L} Γ_W(X)`. -/
noncomputable def Tf (γ : ℝ) (L : Finset (Fin n)) (X : A Ω) : ℝ := ∑ W ∈ L.powerset, Gam γ W X

/-- `T_{L,i}(X) = Σ_{W ⊆ L, i ∈ W} Γ_W(X)`. -/
noncomputable def Tfi (γ : ℝ) (L : Finset (Fin n)) (i : Fin n) (X : A Ω) : ℝ :=
  ∑ W ∈ L.powerset.filter (i ∈ ·), Gam γ W X

theorem sum_union_conv (S : Finset (Finset (Fin n))) (F : Finset (Fin n) → Finset (Fin n) → ℝ) :
    ∑ W ∈ S, ∑ W₁, ∑ W₂, (if W₁ ∪ W₂ = W then F W₁ W₂ else 0) =
      ∑ W₁, ∑ W₂, if W₁ ∪ W₂ ∈ S then F W₁ W₂ else 0 := by
  rw [sum_comm]; refine sum_congr rfl fun W₁ _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun W₂ _ => ?_
  rw [sum_ite_eq]

theorem Tf_isMaj {γ : ℝ} (hγ : 0 ≤ γ) (L : Finset (Fin n)) : IsMaj (Tf (Ω := Ω) γ L) where
  nonneg X := sum_nonneg fun W _ => Gam_nonneg γ W X
  add X Y := by
    unfold Tf; rw [← sum_add_distrib]; exact sum_le_sum fun W _ => Gam_add γ W X Y
  mul X Y := by
    unfold Tf
    have hp : univ.filter (· ⊆ L) = L.powerset := by ext; simp
    calc ∑ W ∈ L.powerset, Gam γ W (X * Y)
        ≤ ∑ W ∈ L.powerset, ∑ W₁, ∑ W₂, (if W₁ ∪ W₂ = W then Gam γ W₁ X * Gam γ W₂ Y else 0) :=
          sum_le_sum fun W _ => Gam_mul hγ W X Y
      _ = ∑ W₁, ∑ W₂, (if W₁ ∪ W₂ ∈ L.powerset then Gam γ W₁ X * Gam γ W₂ Y else 0) := sum_union_conv _ _
      _ = (∑ W₁ ∈ L.powerset, Gam γ W₁ X) * ∑ W₂ ∈ L.powerset, Gam γ W₂ Y := by
          rw [sum_mul_sum, ← hp, sum_filter]
          refine sum_congr rfl fun W₁ _ => ?_
          rw [sum_filter]
          by_cases h1 : W₁ ⊆ L
          · simp only [h1, if_true]
            refine sum_congr rfl fun W₂ _ => ?_
            simp [mem_powerset, union_subset_iff, h1]
          · simp only [h1, if_false]
            refine sum_eq_zero fun W₂ _ => ?_
            simp [mem_powerset, union_subset_iff, h1]
  smul c X := by
    unfold Tf; rw [mul_sum]; exact sum_le_sum fun W _ => Gam_smul γ W c X
  one := by
    unfold Tf
    simp only [Gam_one]
    rw [sum_ite_eq']; simp

theorem Tfi_isDer {γ : ℝ} (hγ : 0 ≤ γ) (L : Finset (Fin n)) (i : Fin n) :
    IsDer (Tf (Ω := Ω) γ L) (Tfi γ L i) where
  nonneg X := sum_nonneg fun W _ => Gam_nonneg γ W X
  add X Y := by
    unfold Tfi; rw [← sum_add_distrib]; exact sum_le_sum fun W _ => Gam_add γ W X Y
  mul X Y := by
    unfold Tfi Tf
    have hp : univ.filter (· ⊆ L) = L.powerset := by ext; simp
    have hpi : univ.filter (fun W => W ⊆ L ∧ i ∈ W) = L.powerset.filter (i ∈ ·) := by ext; simp
    calc ∑ W ∈ L.powerset.filter (i ∈ ·), Gam γ W (X * Y)
        ≤ ∑ W ∈ L.powerset.filter (i ∈ ·), ∑ W₁, ∑ W₂, (if W₁ ∪ W₂ = W then Gam γ W₁ X * Gam γ W₂ Y else 0) :=
          sum_le_sum fun W _ => Gam_mul hγ W X Y
      _ = ∑ W₁, ∑ W₂, (if W₁ ∪ W₂ ∈ L.powerset.filter (i ∈ ·) then Gam γ W₁ X * Gam γ W₂ Y else 0) :=
          sum_union_conv _ _
      _ ≤ ∑ W₁, ∑ W₂, ((if W₁ ⊆ L ∧ i ∈ W₁ then (if W₂ ⊆ L then Gam γ W₁ X * Gam γ W₂ Y else 0) else 0) +
            (if W₁ ⊆ L then (if W₂ ⊆ L ∧ i ∈ W₂ then Gam γ W₁ X * Gam γ W₂ Y else 0) else 0)) := by
          refine sum_le_sum fun W₁ _ => sum_le_sum fun W₂ _ => ?_
          have h0 : 0 ≤ Gam γ W₁ X * Gam γ W₂ Y := mul_nonneg (Gam_nonneg _ _ _) (Gam_nonneg _ _ _)
          simp only [mem_filter, mem_powerset, union_subset_iff, mem_union]
          by_cases a1 : W₁ ⊆ L <;> by_cases a2 : W₂ ⊆ L <;> by_cases b1 : i ∈ W₁ <;> by_cases b2 : i ∈ W₂ <;>
            simp [a1, a2, b1, b2, h0]
      _ = (∑ W₁ ∈ L.powerset.filter (i ∈ ·), Gam γ W₁ X) * (∑ W₂ ∈ L.powerset, Gam γ W₂ Y) +
            (∑ W₁ ∈ L.powerset, Gam γ W₁ X) * (∑ W₂ ∈ L.powerset.filter (i ∈ ·), Gam γ W₂ Y) := by
          have e1 : ∀ G : Finset (Fin n) → ℝ, ∑ W ∈ L.powerset, G W = ∑ W, if W ⊆ L then G W else 0 :=
            fun G => by rw [← sum_filter, hp]
          have e2 : ∀ G : Finset (Fin n) → ℝ, ∑ W ∈ L.powerset.filter (i ∈ ·), G W =
              ∑ W, if W ⊆ L ∧ i ∈ W then G W else 0 := fun G => by rw [← sum_filter, hpi]
          rw [sum_mul_sum, sum_mul_sum, e2, e1, ← sum_add_distrib]
          refine sum_congr rfl fun W₁ _ => ?_
          rw [sum_add_distrib]
          congr 1
          · by_cases c : W₁ ⊆ L ∧ i ∈ W₁
            · simp only [c, and_self, if_true]; rw [e1]
            · simp only [c, if_false, sum_const_zero]
          · by_cases c : W₁ ⊆ L
            · simp only [c, if_true]; rw [e2]
            · simp only [c, if_false, sum_const_zero]
  smul c X := by
    unfold Tfi; rw [mul_sum]; exact sum_le_sum fun W _ => Gam_smul γ W c X
  one := by
    unfold Tfi
    refine (sum_eq_zero fun W hW => ?_).le
    rw [Gam_one, if_neg]
    rintro rfl
    simp at hW

theorem N_isMaj {γ : ℝ} (hγ : 0 ≤ γ) : IsMaj (N (Ω := Ω) γ) where
  nonneg := N_nonneg γ
  add := N_add γ
  mul := N_mul hγ
  smul := N_smul γ
  one := (N_one γ).le

theorem N_le_Tf (γ : ℝ) (L : Finset (Fin n)) (X : A Ω) : N γ X ≤ Tf γ L X := by
  rw [← Gam_empty]
  exact single_le_sum (f := fun W => Gam γ W X) (fun W _ => Gam_nonneg γ W X) (empty_mem_powerset L)

variable (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

theorem Tf_E {γ : ℝ} (hγ : 0 ≤ γ) {L : Finset (Fin n)} {k : Fin n} (hk : k ∉ L) (X : A Ω) :
    Tf γ L (E μ k X) ≤ Tf γ L X :=
  sum_le_sum fun W hW => Gam_E_le μ hγ (fun h => hk (mem_powerset.mp hW h)) X

theorem Tfi_E {γ : ℝ} (hγ : 0 ≤ γ) {L : Finset (Fin n)} {k : Fin n} (hk : k ∉ L) (i : Fin n) (X : A Ω) :
    Tfi γ L i (E μ k X) ≤ Tfi γ L i X :=
  sum_le_sum fun W hW => Gam_E_le μ hγ (fun h => hk (mem_powerset.mp (mem_filter.mp hW).1 h)) X

end RegularSampling.IM.DAlg
