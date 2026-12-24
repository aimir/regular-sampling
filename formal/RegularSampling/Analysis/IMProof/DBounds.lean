/-
  Daughter theorem, layer D4b: the bounds on the conditional cumulants. With `κ_{j,b}` the coefficient `b` of
  `kap j`, the mixed quantities `Z_b(i) = Σ_{j'} Σ_{A ⊆ [0,j')} [i ∈ A ∪ {j'}] Γ_{A ∪ {j'}}(κ_{j'+1,b})` satisfy
  `Z_b(i) ≤ [b = 1] Σ_{W ∋ i} Γ_W(P) + Σ_{j''} T_{[0,j''),i}(δ^{(j'')}_b)` (unrolling the levels), and the
  increment majorant then gives `Σ_{b ≤ B} R^b Z_b(i) ≤ 1/4` for all `B` when `R Σ_{W ∋ i} Γ_W(P) ≤ 1/8`.
-/
import RegularSampling.Analysis.IMProof.DLevels

namespace RegularSampling.IM.DAlg

open MeasureTheory Finset Function DMob DExp PowerSeries

variable {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, Nonempty (Ω i)]
variable (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- The coordinates below `j`. -/
def Lset (j : ℕ) : Finset (Fin n) := univ.filter fun k => k.val < j

theorem notMem_Lset (k : Fin n) : k ∉ Lset (n := n) k.val := by simp [Lset]

theorem insert_mem_Lset {j : Fin n} {A : Finset (Fin n)} (hA : A ⊆ Lset j.val) {m : ℕ} (hm : j.val < m) :
    ∀ k ∈ insert j A, k.val < m := by
  intro k hk
  rcases mem_insert.mp hk with rfl | hk
  · exact hm
  · have := hA hk; simp [Lset] at this; omega

theorem insert_injOn :
    Set.InjOn (fun p : (Σ _ : Fin n, Finset (Fin n)) => insert p.1 p.2)
      {p | p.2 ⊆ Lset (n := n) p.1.val} := by
  rintro ⟨j₁, A₁⟩ h₁ ⟨j₂, A₂⟩ h₂ he
  simp only [Set.mem_setOf_eq] at h₁ h₂ he
  have hj : j₁ = j₂ := by
    by_contra hne
    have m1 : j₁ ∈ insert j₂ A₂ := he ▸ mem_insert_self j₁ A₁
    have m2 : j₂ ∈ insert j₁ A₁ := he.symm ▸ mem_insert_self j₂ A₂
    rcases mem_insert.mp m1 with h | h
    · exact hne h
    rcases mem_insert.mp m2 with h' | h'
    · exact hne h'.symm
    have a1 := h₂ h; have a2 := h₁ h'
    simp [Lset] at a1 a2
    omega
  subst hj
  have n1 : j₁ ∉ A₁ := fun h => notMem_Lset j₁ (h₁ h)
  have n2 : j₁ ∉ A₂ := fun h => notMem_Lset j₁ (h₂ h)
  have : A₁ = A₂ := by
    rw [← erase_insert n1, he, erase_insert n2]
  subst this; rfl

/-- Sets `A ∪ {j'}` with `A ⊆ [0, j')` are distinct for distinct `(j', A)`. -/
theorem sum_insert_le (p : Fin n → Prop) [DecidablePred p] (F : Finset (Fin n) → ℝ) (hF : ∀ W, 0 ≤ F W)
    (S : Finset (Finset (Fin n))) (hS : ∀ j', p j' → ∀ A ⊆ Lset j'.val, insert j' A ∈ S) :
    ∑ j' ∈ univ.filter p, ∑ A ∈ (Lset j'.val).powerset, F (insert j' A) ≤ ∑ W ∈ S, F W := by
  rw [sum_sigma' (univ.filter p) (fun j' => (Lset j'.val).powerset) (fun j' A => F (insert j' A))]
  refine sum_le_sum_of_injOn (fun p : (Σ _ : Fin n, Finset (Fin n)) => insert p.1 p.2)
    (insert_injOn.mono fun p hp => by simp only [mem_coe, mem_sigma, mem_powerset] at hp; exact hp.2) ?_
    (fun _ _ => le_rfl) (fun W _ _ => hF W)
  intro W hW
  simp only [mem_image, mem_sigma, mem_filter, mem_univ, true_and, mem_powerset] at hW
  obtain ⟨⟨j', A⟩, ⟨hp, hA⟩, rfl⟩ := hW
  exact hS j' hp A hA

variable (γ : ℝ) (P : A Ω)

/-- `Z_b(i)`. -/
noncomputable def Zf (b : ℕ) (i : Fin n) : ℝ :=
  ∑ j' : Fin n, ∑ A ∈ (Lset j'.val).powerset,
    if i ∈ insert j' A then Gam γ (insert j' A) (coeff b (kap μ P (j'.val + 1))) else 0

/-- `Y_b(j') = Σ_{A ⊆ [0,j')} Γ_{A ∪ {j'}}(κ_{j'+1,b})`. -/
noncomputable def Yf (j' : Fin n) (b : ℕ) : ℝ :=
  ∑ A ∈ (Lset j'.val).powerset, Gam γ (insert j' A) (coeff b (kap μ P (j'.val + 1)))

/-- `Y_b(j', i) = Σ_{A ⊆ [0,j'), i ∈ A} Γ_{A ∪ {j'}}(κ_{j'+1,b})`. -/
noncomputable def Yfi (j' i : Fin n) (b : ℕ) : ℝ :=
  ∑ A ∈ (Lset j'.val).powerset.filter (i ∈ ·), Gam γ (insert j' A) (coeff b (kap μ P (j'.val + 1)))

theorem Zf_nonneg (b : ℕ) (i : Fin n) : 0 ≤ Zf μ γ P b i :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> simp [Gam_nonneg]

theorem Yf_le_Zf (j' : Fin n) (b : ℕ) : Yf μ γ P j' b ≤ Zf μ γ P b j' := by
  unfold Zf Yf
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j'' : Fin n => ∑ A ∈ (Lset j''.val).powerset,
    if j' ∈ insert j'' A then Gam γ (insert j'' A) (coeff b (kap μ P (j''.val + 1))) else 0)
    (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> simp [Gam_nonneg]) (mem_univ j'))
  exact sum_congr rfl fun A _ => by rw [if_pos (mem_insert_self _ _)]

theorem sum_Yfi_le_Zf (i : Fin n) (b : ℕ) : ∑ j', Yfi μ γ P j' i b ≤ Zf μ γ P b i := by
  unfold Zf Yfi
  refine sum_le_sum fun j' _ => ?_
  rw [sum_filter]
  refine sum_le_sum fun A _ => ?_
  by_cases h : i ∈ A
  · rw [if_pos h, if_pos (mem_insert_of_mem h)]
  · rw [if_neg h]; split_ifs <;> simp [Gam_nonneg]

theorem Gam_zero (W : Finset (Fin n)) : Gam γ W (0 : A Ω) = 0 := by
  have := Gam_smul γ W 0 (0 : A Ω)
  rw [zero_smul, norm_zero, zero_mul] at this
  exact le_antisymm this (Gam_nonneg _ _ _)

theorem Zf_zero (i : Fin n) : Zf μ γ P 0 i = 0 := by
  unfold Zf
  refine sum_eq_zero fun j' _ => sum_eq_zero fun A _ => ?_
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_kap, Gam_zero]; simp

theorem Tf_hser_le {hγ : 0 ≤ γ} (j' : Fin n) (c : ℕ) :
    Tf γ (Lset j'.val) (coeff c (hser μ j' (kap μ P (j'.val + 1)))) ≤ Yf μ γ P j' c := by
  unfold Tf Yf
  refine sum_le_sum fun A hA => ?_
  rw [hser, map_sub, coeff_cmap]
  exact Gam_sub_E μ (fun h => notMem_Lset j' (mem_powerset.mp hA h)) _

theorem Tfi_hser_le (j' i : Fin n) (c : ℕ) :
    Tfi γ (Lset j'.val) i (coeff c (hser μ j' (kap μ P (j'.val + 1)))) ≤ Yfi μ γ P j' i c := by
  unfold Tfi Yfi
  refine sum_le_sum fun A hA => ?_
  rw [hser, map_sub, coeff_cmap]
  exact Gam_sub_E μ (fun h => notMem_Lset j' (mem_powerset.mp (mem_filter.mp hA).1 h)) _

/-- **Unrolling the levels**: `Γ_W(κ_{m,b}) ≤ Γ_W(κ_{n,b}) + Σ_{j'' ≥ m} Γ_W(δ^{(j'')}_b)` for `W ⊆ [0, m)`. -/
theorem Gam_kap_le {hγ : 0 ≤ γ} (b : ℕ) (m : ℕ) {W : Finset (Fin n)} (hW : ∀ k ∈ W, k.val < m) :
    Gam γ W (coeff b (kap μ P m)) ≤ Gam γ W (coeff b (monomial 1 P)) +
      ∑ j'' ∈ univ.filter (fun j'' : Fin n => m ≤ j''.val),
        Gam γ W (coeff b (dser μ j'' (kap μ P (j''.val + 1)))) := by
  by_cases h : m < n
  · have ih := Gam_kap_le (hγ := hγ) b (m + 1) (fun k hk => (hW k hk).trans (Nat.lt_succ_self m))
    rw [kap_of_lt μ P h, step, map_add, coeff_cmap]
    have hsplit : univ.filter (fun j'' : Fin n => m ≤ j''.val) =
        insert ⟨m, h⟩ (univ.filter (fun j'' : Fin n => m + 1 ≤ j''.val)) := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    have hnot : (⟨m, h⟩ : Fin n) ∉ univ.filter (fun j'' : Fin n => m + 1 ≤ j''.val) := by simp
    rw [hsplit, sum_insert hnot]
    have hE := Gam_E_le μ hγ (k := ⟨m, h⟩) (W := W) (fun hk => lt_irrefl m (hW _ hk)) (coeff b (kap μ P (m + 1)))
    calc Gam γ W (E μ ⟨m, h⟩ (coeff b (kap μ P (m + 1))) + coeff b (dser μ ⟨m, h⟩ (kap μ P (m + 1))))
        ≤ Gam γ W (coeff b (kap μ P (m + 1))) + Gam γ W (coeff b (dser μ ⟨m, h⟩ (kap μ P (m + 1)))) :=
          (Gam_add γ W _ _).trans (add_le_add hE le_rfl)
      _ ≤ _ := by linarith
  · rw [kap_of_ge μ P (by omega)]
    have : univ.filter (fun j'' : Fin n => m ≤ j''.val) = ∅ := by
      ext k; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_le]; omega
    rw [this, sum_empty, add_zero]
termination_by n - m

end RegularSampling.IM.DAlg
