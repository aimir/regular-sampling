/-
  Daughter theorem, layer D2c: the norm `‖π‖_γ = Σ_V e^{γ|V|} sup_x |π(V, x)|` of [Isaev, arXiv:2508.16952, §3.1],
  computed from the partial sums through Möbius coefficients `mc X V x = Σ_{W ⊆ V} (−1)^{|V∖W|} X W x`.
  It is submultiplicative, `E^k` and `R^k_t` contract it (`γ ≥ 0`), and `E^k` gains `e^{−γ}` on `k`-restricted
  families; the split into `k`-free and `k`-restricted parts is additive (Lemma `dep/indep` of the paper).
-/
import RegularSampling.Analysis.IMProof.DAlg

namespace RegularSampling.IM.DAlg

open MeasureTheory Finset Function DMob

variable {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- The Möbius coefficient `π(V, x)` of `X`. -/
def mc (X : A Ω) (V : Finset (Fin n)) (x : ∀ i, Ω i) : ℂ := mob (fun W => X.1 W x) V

theorem mc_add (X Y : A Ω) (V : Finset (Fin n)) (x : ∀ i, Ω i) : mc (X + Y) V x = mc X V x + mc Y V x :=
  mob_add (fun W => X.1 W x) (fun W => Y.1 W x) V

theorem mc_sub (X Y : A Ω) (V : Finset (Fin n)) (x : ∀ i, Ω i) : mc (X - Y) V x = mc X V x - mc Y V x :=
  mob_sub (fun W => X.1 W x) (fun W => Y.1 W x) V

theorem mc_neg (X : A Ω) (V : Finset (Fin n)) (x : ∀ i, Ω i) : mc (-X) V x = -mc X V x :=
  mob_neg (fun W => X.1 W x) V

theorem mc_smul (c : ℂ) (X : A Ω) (V : Finset (Fin n)) (x : ∀ i, Ω i) : mc (c • X) V x = c * mc X V x :=
  mob_mul_const c (fun W => X.1 W x) V

theorem mc_mul (X Y : A Ω) (V : Finset (Fin n)) (x : ∀ i, Ω i) :
    mc (X * Y) V x = ∑ V₁, ∑ V₂, if V₁ ∪ V₂ = V then mc X V₁ x * mc Y V₂ x else 0 :=
  mob_mul (fun W => X.1 W x) (fun W => Y.1 W x) V

theorem mc_one (V : Finset (Fin n)) (x : ∀ i, Ω i) : mc (1 : A Ω) V x = if V = ∅ then 1 else 0 :=
  mob_const 1 V

theorem mc_empty (X : A Ω) (x : ∀ i, Ω i) : mc X ∅ x = X.1 ∅ x := mob_empty _

theorem mc_free {k : Fin n} {X : A Ω} (hX : X ∈ free k) {V : Finset (Fin n)} (hk : k ∈ V) (x : ∀ i, Ω i) :
    mc X V x = 0 := mob_free hX hk x

theorem mc_R {k : Fin n} (t : Ω k) (X : A Ω) {V : Finset (Fin n)} (hk : k ∉ V) (x : ∀ i, Ω i) :
    mc (R k t X) V x = mc X (insert k V) (update x k t) + mc X V (update x k t) := by
  unfold mc
  rw [mob_insert _ hk]
  simp only [R_apply, sub_add_cancel]

theorem mc_bound (X : A Ω) : ∃ C, 0 ≤ C ∧ ∀ V x, ‖mc X V x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := X.exists_bound
  refine ⟨2 ^ n * C, by positivity, fun V x => ?_⟩
  unfold mc mob
  calc ‖∑ W ∈ V.powerset, (-1 : ℂ) ^ (V \ W).card * X.1 W x‖ ≤ ∑ W ∈ V.powerset, C := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun W _ => ?_)
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact hC W x
    _ = 2 ^ V.card * C := by rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring
    _ ≤ 2 ^ n * C := by
        gcongr
        · norm_num
        · exact (card_le_univ V).trans (by simp)

variable [∀ i, Nonempty (Ω i)]

/-- `sup_x |π(V, x)|`. -/
noncomputable def supm (X : A Ω) (V : Finset (Fin n)) : ℝ := ⨆ x, ‖mc X V x‖

theorem bdd_mc (X : A Ω) (V : Finset (Fin n)) : BddAbove (Set.range fun x => ‖mc X V x‖) := by
  obtain ⟨C, -, hC⟩ := mc_bound X
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC V x⟩

theorem le_supm (X : A Ω) (V : Finset (Fin n)) (x : ∀ i, Ω i) : ‖mc X V x‖ ≤ supm X V :=
  le_ciSup (bdd_mc X V) x

theorem supm_le {X : A Ω} {V : Finset (Fin n)} {c : ℝ} (h : ∀ x, ‖mc X V x‖ ≤ c) : supm X V ≤ c := ciSup_le h

theorem supm_nonneg (X : A Ω) (V : Finset (Fin n)) : 0 ≤ supm X V :=
  (norm_nonneg _).trans (le_supm X V (Classical.arbitrary _))

/-- The norm `‖X‖_γ = Σ_V e^{γ|V|} sup_x |π(V, x)|`. -/
noncomputable def N (γ : ℝ) (X : A Ω) : ℝ := ∑ V, Real.exp (γ * V.card) * supm X V

theorem N_nonneg (γ : ℝ) (X : A Ω) : 0 ≤ N γ X :=
  sum_nonneg fun V _ => mul_nonneg (Real.exp_pos _).le (supm_nonneg X V)

theorem supm_add (X Y : A Ω) (V : Finset (Fin n)) : supm (X + Y) V ≤ supm X V + supm Y V :=
  supm_le fun x => by rw [mc_add]; exact (norm_add_le _ _).trans (add_le_add (le_supm _ _ _) (le_supm _ _ _))

theorem supm_smul (c : ℂ) (X : A Ω) (V : Finset (Fin n)) : supm (c • X) V ≤ ‖c‖ * supm X V :=
  supm_le fun x => by rw [mc_smul, norm_mul]; exact mul_le_mul_of_nonneg_left (le_supm _ _ _) (norm_nonneg _)

theorem supm_neg (X : A Ω) (V : Finset (Fin n)) : supm (-X) V = supm X V := by
  unfold supm; simp only [mc_neg, norm_neg]

theorem N_add (γ : ℝ) (X Y : A Ω) : N γ (X + Y) ≤ N γ X + N γ Y := by
  unfold N; rw [← sum_add_distrib]
  exact sum_le_sum fun V _ => by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (supm_add X Y V) (Real.exp_pos _).le

theorem N_smul (γ : ℝ) (c : ℂ) (X : A Ω) : N γ (c • X) ≤ ‖c‖ * N γ X := by
  unfold N; rw [mul_sum]
  exact sum_le_sum fun V _ => by
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (supm_smul c X V) (Real.exp_pos _).le

theorem N_neg (γ : ℝ) (X : A Ω) : N γ (-X) = N γ X := by unfold N; simp only [supm_neg]

theorem N_sub (γ : ℝ) (X Y : A Ω) : N γ (X - Y) ≤ N γ X + N γ Y := by
  rw [sub_eq_add_neg]; exact (N_add γ X (-Y)).trans (by rw [N_neg])

theorem N_sum {κ : Type*} (γ : ℝ) (s : Finset κ) (X : κ → A Ω) : N γ (∑ a ∈ s, X a) ≤ ∑ a ∈ s, N γ (X a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [N, supm, mc, mob]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact (N_add γ _ _).trans (add_le_add le_rfl ih)

theorem supm_mul (X Y : A Ω) (V : Finset (Fin n)) :
    supm (X * Y) V ≤ ∑ V₁, ∑ V₂, if V₁ ∪ V₂ = V then supm X V₁ * supm Y V₂ else 0 :=
  supm_le fun x => by
    rw [mc_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun V₁ _ => (norm_sum_le _ _).trans (sum_le_sum fun V₂ _ => ?_))
    split_ifs
    · rw [norm_mul]; exact mul_le_mul (le_supm _ _ _) (le_supm _ _ _) (norm_nonneg _) (supm_nonneg _ _)
    · simp

theorem N_mul {γ : ℝ} (hγ : 0 ≤ γ) (X Y : A Ω) : N γ (X * Y) ≤ N γ X * N γ Y := by
  unfold N
  rw [sum_mul_sum]
  calc ∑ V, Real.exp (γ * V.card) * supm (X * Y) V
      ≤ ∑ V, ∑ V₁, ∑ V₂, if V₁ ∪ V₂ = V then Real.exp (γ * V.card) * (supm X V₁ * supm Y V₂) else 0 := by
        refine sum_le_sum fun V _ => ?_
        refine (mul_le_mul_of_nonneg_left (supm_mul X Y V) (Real.exp_pos _).le).trans (le_of_eq ?_)
        rw [mul_sum]; refine sum_congr rfl fun V₁ _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun V₂ _ => ?_
        split_ifs <;> simp
    _ = ∑ V₁, ∑ V₂, Real.exp (γ * (V₁ ∪ V₂).card) * (supm X V₁ * supm Y V₂) := by
        rw [sum_comm]; refine sum_congr rfl fun V₁ _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun V₂ _ => ?_
        rw [sum_ite_eq]; simp
    _ ≤ ∑ V₁, ∑ V₂, Real.exp (γ * V₁.card) * supm X V₁ * (Real.exp (γ * V₂.card) * supm Y V₂) := by
        refine sum_le_sum fun V₁ _ => sum_le_sum fun V₂ _ => ?_
        have h1 : Real.exp (γ * (V₁ ∪ V₂).card) ≤ Real.exp (γ * V₁.card) * Real.exp (γ * V₂.card) := by
          rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_union_le V₁ V₂) hγ
        have := mul_le_mul_of_nonneg_right h1 (mul_nonneg (supm_nonneg X V₁) (supm_nonneg Y V₂))
        linarith
    _ = _ := rfl

theorem supm_one (V : Finset (Fin n)) : supm (1 : A Ω) V = if V = ∅ then 1 else 0 := by
  unfold supm
  simp only [mc_one]
  split_ifs <;> simp

theorem N_one (γ : ℝ) : N γ (1 : A Ω) = 1 := by
  unfold N
  simp only [supm_one, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, card_empty]
  simp

theorem norm_le_N {γ : ℝ} (X : A Ω) (x : ∀ i, Ω i) : ‖X.1 ∅ x‖ ≤ N γ X := by
  rw [← mc_empty]
  refine (le_supm X ∅ x).trans ?_
  unfold N
  have := single_le_sum (f := fun V => Real.exp (γ * V.card) * supm X V)
    (fun V _ => mul_nonneg (Real.exp_pos _).le (supm_nonneg X V)) (mem_univ ∅)
  simpa using this

/-- Splitting a sum over subsets according to `k`. -/
theorem sum_split_insert (k : Fin n) (f : Finset (Fin n) → ℝ) :
    ∑ V, f V = ∑ V ∈ univ.filter (k ∉ ·), (f V + f (insert k V)) := by
  rw [sum_add_distrib, ← sum_filter_add_sum_filter_not univ (k ∉ ·) f]
  congr 1
  refine sum_nbij' (fun V => V.erase k) (fun V => insert k V) ?_ ?_ ?_ ?_ ?_
  · intro V _; simp
  · intro V _; simp
  · intro V hV; simp only [mem_filter, mem_univ, true_and, not_not] at hV; exact insert_erase hV
  · intro V hV; simp only [mem_filter, mem_univ, true_and] at hV; exact erase_insert hV
  · intro V hV; simp only [mem_filter, mem_univ, true_and, not_not] at hV; rw [insert_erase hV]

variable (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

theorem mc_E (k : Fin n) (X : A Ω) {V : Finset (Fin n)} (hk : k ∉ V) (x : ∀ i, Ω i) :
    mc (E μ k X) V x = ∫ t, (mc X (insert k V) (update x k t) + mc X V (update x k t)) ∂μ k := by
  have e : ∀ t, mc X (insert k V) (update x k t) + mc X V (update x k t) = mc (R k t X) V x :=
    fun t => (mc_R t X hk x).symm
  simp only [e]
  unfold mc mob
  simp only [E_apply_R]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun W _ => (integral_const_mul _ _).symm
  · intro W _
    exact (integrable_sec μ X.2 k _ x).const_mul _

theorem supm_E_le (k : Fin n) (X : A Ω) {V : Finset (Fin n)} (hk : k ∉ V) :
    supm (E μ k X) V ≤ supm X (insert k V) + supm X V :=
  supm_le fun x => by
    rw [mc_E μ k X hk]
    have := norm_integral_le_of_norm_le_const (μ := μ k)
      (f := fun t => mc X (insert k V) (update x k t) + mc X V (update x k t)) (C := supm X (insert k V) + supm X V)
      (ae_of_all _ fun t => (norm_add_le _ _).trans (add_le_add (le_supm _ _ _) (le_supm _ _ _)))
    simpa using this

theorem supm_E_mem (k : Fin n) (X : A Ω) {V : Finset (Fin n)} (hk : k ∈ V) : supm (E μ k X) V = 0 := by
  unfold supm; simp [mc_free (E_mem_free μ k X) hk]

/-- `‖E^k X‖_γ ≤ ‖X‖_γ`. -/
theorem N_E_le {γ : ℝ} (hγ : 0 ≤ γ) (k : Fin n) (X : A Ω) : N γ (E μ k X) ≤ N γ X := by
  unfold N
  rw [sum_split_insert k, sum_split_insert k (fun V => Real.exp (γ * V.card) * supm X V)]
  refine sum_le_sum fun V hV => ?_
  simp only [mem_filter, mem_univ, true_and] at hV
  rw [supm_E_mem μ k X (mem_insert_self k V), mul_zero, add_zero]
  have h1 : Real.exp (γ * V.card) ≤ Real.exp (γ * (insert k V).card) := by
    rw [Real.exp_le_exp, card_insert_of_notMem hV]; push_cast; nlinarith
  calc Real.exp (γ * V.card) * supm (E μ k X) V ≤ Real.exp (γ * V.card) * (supm X (insert k V) + supm X V) :=
        mul_le_mul_of_nonneg_left (supm_E_le μ k X hV) (Real.exp_pos _).le
    _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_right h1 (supm_nonneg X (insert k V)), supm_nonneg X V]

/-- `‖E^k X‖_γ ≤ e^{−γ} ‖X‖_γ` for `k`-restricted `X`. -/
theorem N_E_res {γ : ℝ} (k : Fin n) {X : A Ω} (hX : ∀ V, k ∉ V → ∀ x, mc X V x = 0) :
    N γ (E μ k X) ≤ Real.exp (-γ) * N γ X := by
  have hz : ∀ V, k ∉ V → supm X V = 0 := fun V hV => by unfold supm; simp [hX V hV]
  unfold N
  rw [sum_split_insert k, sum_split_insert k (fun V => Real.exp (γ * V.card) * supm X V), mul_sum]
  refine sum_le_sum fun V hV => ?_
  simp only [mem_filter, mem_univ, true_and] at hV
  rw [supm_E_mem μ k X (mem_insert_self k V), mul_zero, add_zero, hz V hV, mul_zero, zero_add]
  have h1 : Real.exp (γ * V.card) = Real.exp (-γ) * Real.exp (γ * (insert k V).card) := by
    rw [← Real.exp_add, card_insert_of_notMem hV]; push_cast; ring_nf
  calc Real.exp (γ * V.card) * supm (E μ k X) V ≤ Real.exp (γ * V.card) * (supm X (insert k V) + supm X V) :=
        mul_le_mul_of_nonneg_left (supm_E_le μ k X hV) (Real.exp_pos _).le
    _ = _ := by rw [hz V hV, add_zero, h1, mul_assoc]

end RegularSampling.IM.DAlg
