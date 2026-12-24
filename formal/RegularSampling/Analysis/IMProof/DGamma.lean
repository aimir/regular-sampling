/-
  Daughter theorem, layer D3a: the quantities `Γ_{W,γ}(π) = sup_y ‖∂^W_y π‖_γ` of [Isaev, arXiv:2508.16952, §3.2],
  with the supremum over `(x, y)` taken inside the sum over `U`:
  `Gam γ W X = Σ_U e^{γ|U|} sup_{x,y} |dc X W U x y|`, where the doubled Möbius coefficient
  `dc X W U x y = mob_{U'} mob_{T} X (U' ∪ T) (x with x_T := y_T)` (evaluated at `U`, `W`) is the coefficient of
  `∂^W_y X` at `U` up to the sign `(−1)^{|W|}`. Since `X ↦ X (U' ∪ T) (x with x_T := y_T)` is multiplicative,
  `dc` of a product is a double union convolution, which gives the Leibniz bound
  `Γ_W(XY) ≤ Σ_{W₁ ∪ W₂ = W} Γ_{W₁}(X) Γ_{W₂}(Y)`. Also `Γ_W(E^k X) ≤ Γ_W(X)` and
  `Γ_W(X − E^k X) ≤ Γ_{W ∪ {k}}(X)` for `k ∉ W`.
-/
import RegularSampling.Analysis.IMProof.DNorm2

namespace RegularSampling.IM.DAlg

open MeasureTheory Finset Function DMob

variable {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]

theorem measurable_piecewise_right (T : Finset (Fin n)) (y : ∀ i, Ω i) :
    Measurable fun x : (∀ i, Ω i) => T.piecewise y x := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases hi : i ∈ T
  · simp only [Finset.piecewise_eq_of_mem _ _ _ hi]; exact measurable_const
  · simp only [Finset.piecewise_eq_of_notMem _ _ _ hi]; exact measurable_pi_apply i

theorem piecewise_update_y {T : Finset (Fin n)} {k : Fin n} (hk : k ∉ T) (y x : ∀ i, Ω i) (t : Ω k) :
    T.piecewise (update y k t) x = T.piecewise y x :=
  T.piecewise_congr (fun i hi => update_of_ne (by rintro rfl; exact hk hi) _ _) fun _ _ => rfl

theorem update_piecewise_x {T : Finset (Fin n)} {k : Fin n} (hk : k ∉ T) (y x : ∀ i, Ω i) (t : Ω k) :
    update (T.piecewise y x) k t = T.piecewise y (update x k t) := by
  rw [update_piecewise, piecewise_update_y hk]

theorem update_piecewise_insert {T : Finset (Fin n)} {k : Fin n} (hk : k ∉ T) (y x : ∀ i, Ω i) (t : Ω k) :
    update (T.piecewise y x) k t = (insert k T).piecewise (update y k t) x := by
  rw [piecewise_insert, piecewise_update_y hk, update_self]

/-- The doubled Möbius coefficient. -/
def dc (X : A Ω) (W U : Finset (Fin n)) (x y : ∀ i, Ω i) : ℂ :=
  mob (fun U' => mob (fun T => X.1 (U' ∪ T) (T.piecewise y x)) W) U

theorem dc_add (X Y : A Ω) (W U : Finset (Fin n)) (x y : ∀ i, Ω i) :
    dc (X + Y) W U x y = dc X W U x y + dc Y W U x y := by
  unfold dc
  rw [← mob_add]; congr 1; funext U'; exact mob_add _ _ W

theorem dc_sub (X Y : A Ω) (W U : Finset (Fin n)) (x y : ∀ i, Ω i) :
    dc (X - Y) W U x y = dc X W U x y - dc Y W U x y := by
  unfold dc
  rw [← mob_sub]; congr 1; funext U'; exact mob_sub _ _ W

theorem dc_smul (c : ℂ) (X : A Ω) (W U : Finset (Fin n)) (x y : ∀ i, Ω i) :
    dc (c • X) W U x y = c * dc X W U x y := by
  unfold dc
  rw [← mob_mul_const]; congr 1; funext U'; exact mob_mul_const c _ W

theorem dc_neg (X : A Ω) (W U : Finset (Fin n)) (x y : ∀ i, Ω i) : dc (-X) W U x y = -dc X W U x y := by
  have := dc_smul (-1) X W U x y
  rw [neg_one_smul, neg_one_mul] at this
  exact this

theorem dc_empty (X : A Ω) (U : Finset (Fin n)) (x y : ∀ i, Ω i) : dc X ∅ U x y = mc X U x := by
  unfold dc mc
  congr 1; funext U'
  rw [mob_empty, union_empty, piecewise_empty]

theorem mob_ite_const {ι : Type*} [DecidableEq ι] (p : Prop) [Decidable p] (f : Finset ι → ℂ) (U : Finset ι) :
    mob (fun V => if p then f V else 0) U = if p then mob f U else 0 := by
  split_ifs <;> simp [mob]

theorem dc_mul (X Y : A Ω) (W U : Finset (Fin n)) (x y : ∀ i, Ω i) :
    dc (X * Y) W U x y = ∑ W₁, ∑ W₂, if W₁ ∪ W₂ = W then
      ∑ U₁, ∑ U₂, (if U₁ ∪ U₂ = U then dc X W₁ U₁ x y * dc Y W₂ U₂ x y else 0) else 0 := by
  unfold dc
  have h1 : ∀ U', mob (fun T => (X * Y).1 (U' ∪ T) (T.piecewise y x)) W =
      ∑ W₁, ∑ W₂, if W₁ ∪ W₂ = W then mob (fun T => X.1 (U' ∪ T) (T.piecewise y x)) W₁ *
        mob (fun T => Y.1 (U' ∪ T) (T.piecewise y x)) W₂ else 0 := fun U' =>
    mob_mul (fun T => X.1 (U' ∪ T) (T.piecewise y x)) (fun T => Y.1 (U' ∪ T) (T.piecewise y x)) W
  simp only [h1]
  rw [mob_sum]; refine sum_congr rfl fun W₁ _ => ?_
  rw [mob_sum]; refine sum_congr rfl fun W₂ _ => ?_
  rw [mob_ite_const]
  split_ifs
  · exact mob_mul (fun U' => mob (fun T => X.1 (U' ∪ T) (T.piecewise y x)) W₁)
      (fun U' => mob (fun T => Y.1 (U' ∪ T) (T.piecewise y x)) W₂) U
  · rfl

theorem dc_one (W U : Finset (Fin n)) (x y : ∀ i, Ω i) :
    dc (1 : A Ω) W U x y = if W = ∅ ∧ U = ∅ then 1 else 0 := by
  unfold dc
  simp only [A.one_apply, mob_const]
  by_cases hW : W = ∅ <;> by_cases hU : U = ∅ <;> simp [hW, hU]

/-- `R^k_t` on doubled coefficients, `k ∉ W`. -/
theorem dc_R {k : Fin n} {W : Finset (Fin n)} (hkW : k ∉ W) (t : Ω k) (X : A Ω) (U : Finset (Fin n))
    (x y : ∀ i, Ω i) :
    dc (R k t X) W U x y =
      if k ∈ U then 0 else dc X W (insert k U) (update x k t) y + dc X W U (update x k t) y := by
  set h : Finset (Fin n) → ℂ := fun V => mob (fun T => X.1 (V ∪ T) (T.piecewise y (update x k t))) W with hh
  have e : ∀ U', mob (fun T => (R k t X).1 (U' ∪ T) (T.piecewise y x)) W = h (insert k U') := fun U' => by
    rw [hh]
    unfold mob
    refine sum_congr rfl fun T hT => ?_
    have hkT : k ∉ T := fun h => hkW (mem_powerset.mp hT h)
    dsimp only
    rw [R_apply, update_piecewise_x hkT, insert_union]
  unfold dc
  simp only [e]
  split_ifs with hkU
  · exact DMob.mob_free (f := fun U' => h (insert k U')) (fun V => by simp only [insert_idem]) hkU
  · rw [mob_insert h hkU, sub_add_cancel]

/-- The difference `X − R^k_t X` raises `W` to `W ∪ {k}`. -/
theorem dc_sub_R {k : Fin n} {W : Finset (Fin n)} (hkW : k ∉ W) (t : Ω k) (X : A Ω) (U : Finset (Fin n))
    (x y : ∀ i, Ω i) :
    dc X W U x y - dc (R k t X) W U x y = -dc X (insert k W) U x (update y k t) := by
  rw [← dc_sub]
  unfold dc
  rw [← mob_neg]
  congr 1; funext U'
  set G : Finset (Fin n) → ℂ := fun T => X.1 (U' ∪ T) (T.piecewise (update y k t) x) with hG
  have e : mob (fun T => (X - R k t X).1 (U' ∪ T) (T.piecewise y x)) W = mob (fun T => G T - G (insert k T)) W := by
    unfold mob
    refine sum_congr rfl fun T hT => ?_
    have hkT : k ∉ T := fun h => hkW (mem_powerset.mp hT h)
    dsimp only
    rw [A.sub_apply, R_apply, hG]
    simp only
    rw [piecewise_update_y hkT, update_piecewise_insert hkT, ← union_insert]
  rw [e]
  show _ = -(mob G (insert k W))
  rw [mob_insert G hkW]
  have : mob (fun T => G T - G (insert k T)) W = mob G W - mob (fun T => G (insert k T)) W :=
    mob_sub G (fun T => G (insert k T)) W
  rw [this]; ring

variable (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

theorem mob_integral {ι α : Type*} [DecidableEq ι] [MeasurableSpace α] {ν : Measure α} (F : Finset ι → α → ℂ)
    (hF : ∀ V, Integrable (F V) ν) (U : Finset ι) :
    mob (fun V => ∫ t, F V t ∂ν) U = ∫ t, mob (fun V => F V t) U ∂ν := by
  unfold mob
  rw [integral_finsetSum]
  · exact sum_congr rfl fun W _ => (integral_const_mul _ _).symm
  · exact fun W _ => (hF W).const_mul _

theorem integrable_mob {ι α : Type*} [DecidableEq ι] [MeasurableSpace α] {ν : Measure α} (F : Finset ι → α → ℂ)
    (hF : ∀ V, Integrable (F V) ν) (U : Finset ι) : Integrable (fun t => mob (fun V => F V t) U) ν := by
  unfold mob
  exact integrable_finsetSum _ fun W _ => (hF W).const_mul _

theorem integrable_R_pt (k : Fin n) (X : A Ω) (V : Finset (Fin n)) (z : ∀ i, Ω i) :
    Integrable (fun t => (R k t X).1 V z) (μ k) :=
  integrable_sec μ X.2 k (insert k V) z

/-- `E^k` on doubled coefficients is the average of `R^k_t`. -/
theorem dc_E (k : Fin n) (X : A Ω) (W U : Finset (Fin n)) (x y : ∀ i, Ω i) :
    dc (E μ k X) W U x y = ∫ t, dc (R k t X) W U x y ∂μ k := by
  unfold dc
  have h1 : ∀ U', mob (fun T => (E μ k X).1 (U' ∪ T) (T.piecewise y x)) W =
      ∫ t, mob (fun T => (R k t X).1 (U' ∪ T) (T.piecewise y x)) W ∂μ k := fun U' => by
    simp only [E_apply_R]
    exact mob_integral (fun T t => (R k t X).1 (U' ∪ T) (T.piecewise y x))
      (fun T => integrable_R_pt μ k X _ _) W
  simp only [h1]
  exact mob_integral _ (fun U' => integrable_mob _ (fun T => integrable_R_pt μ k X _ _) W) U

theorem integrable_dc_R (k : Fin n) (X : A Ω) (W U : Finset (Fin n)) (x y : ∀ i, Ω i) :
    Integrable (fun t => dc (R k t X) W U x y) (μ k) := by
  unfold dc
  exact integrable_mob _ (fun U' => integrable_mob _ (fun T => integrable_R_pt μ k X _ _) W) U

theorem dc_sub_E {k : Fin n} {W : Finset (Fin n)} (hkW : k ∉ W) (X : A Ω) (U : Finset (Fin n))
    (x y : ∀ i, Ω i) :
    dc (X - E μ k X) W U x y = ∫ t, -dc X (insert k W) U x (update y k t) ∂μ k := by
  rw [dc_sub, dc_E]
  have e : ∀ t, -dc X (insert k W) U x (update y k t) = dc X W U x y - dc (R k t X) W U x y :=
    fun t => (dc_sub_R hkW t X U x y).symm
  simp only [e]
  rw [integral_sub (integrable_const _) (integrable_dc_R μ k X W U x y), integral_const]
  simp

/-! ### Sup norms -/

theorem dc_bound (X : A Ω) : ∃ C, 0 ≤ C ∧ ∀ W U x y, ‖dc X W U x y‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := X.exists_bound
  have hm : ∀ (g : Finset (Fin n) → ℂ) (D : ℝ), (∀ V, ‖g V‖ ≤ D) → ∀ V, ‖mob g V‖ ≤ 2 ^ n * D := by
    intro g D hD V
    unfold mob
    calc ‖∑ W ∈ V.powerset, (-1 : ℂ) ^ (V \ W).card * g W‖ ≤ ∑ W ∈ V.powerset, D := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun W _ => ?_)
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact hD W
      _ = 2 ^ V.card * D := by rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ n * D := by
          have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD ∅)
          gcongr
          · norm_num
          · exact (card_le_univ V).trans (by simp)
  refine ⟨2 ^ n * (2 ^ n * C), by positivity, fun W U x y => ?_⟩
  exact hm _ _ (fun U' => hm _ _ (fun T => hC _ _) W) U

variable [∀ i, Nonempty (Ω i)]

/-- `sup_{x,y} |dc X W U x y|`. -/
noncomputable def supD (X : A Ω) (W U : Finset (Fin n)) : ℝ :=
  ⨆ p : (∀ i, Ω i) × (∀ i, Ω i), ‖dc X W U p.1 p.2‖

theorem bdd_dc (X : A Ω) (W U : Finset (Fin n)) :
    BddAbove (Set.range fun p : (∀ i, Ω i) × (∀ i, Ω i) => ‖dc X W U p.1 p.2‖) := by
  obtain ⟨C, -, hC⟩ := dc_bound X
  exact ⟨C, by rintro _ ⟨p, rfl⟩; exact hC W U p.1 p.2⟩

theorem le_supD (X : A Ω) (W U : Finset (Fin n)) (x y : ∀ i, Ω i) : ‖dc X W U x y‖ ≤ supD X W U :=
  le_ciSup (bdd_dc X W U) (x, y)

theorem supD_le {X : A Ω} {W U : Finset (Fin n)} {c : ℝ} (h : ∀ x y, ‖dc X W U x y‖ ≤ c) : supD X W U ≤ c :=
  ciSup_le fun p => h p.1 p.2

theorem supD_nonneg (X : A Ω) (W U : Finset (Fin n)) : 0 ≤ supD X W U :=
  (norm_nonneg _).trans (le_supD X W U (Classical.arbitrary _) (Classical.arbitrary _))

theorem supD_empty (X : A Ω) (U : Finset (Fin n)) : supD X ∅ U = supm X U := by
  refine le_antisymm (supD_le fun x y => by rw [dc_empty]; exact le_supm X U x) (supm_le fun x => ?_)
  rw [← dc_empty X U x x]; exact le_supD X ∅ U x x

/-- `Γ_{W,γ}(X)`. -/
noncomputable def Gam (γ : ℝ) (W : Finset (Fin n)) (X : A Ω) : ℝ := ∑ U, Real.exp (γ * U.card) * supD X W U

theorem Gam_nonneg (γ : ℝ) (W : Finset (Fin n)) (X : A Ω) : 0 ≤ Gam γ W X :=
  sum_nonneg fun U _ => mul_nonneg (Real.exp_pos _).le (supD_nonneg X W U)

theorem Gam_empty (γ : ℝ) (X : A Ω) : Gam γ ∅ X = N γ X := by
  unfold Gam N; simp only [supD_empty]

theorem Gam_add (γ : ℝ) (W : Finset (Fin n)) (X Y : A Ω) : Gam γ W (X + Y) ≤ Gam γ W X + Gam γ W Y := by
  unfold Gam; rw [← sum_add_distrib]
  refine sum_le_sum fun U _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (supD_le fun x y => ?_) (Real.exp_pos _).le
  rw [dc_add]; exact (norm_add_le _ _).trans (add_le_add (le_supD _ _ _ _ _) (le_supD _ _ _ _ _))

theorem Gam_smul (γ : ℝ) (W : Finset (Fin n)) (c : ℂ) (X : A Ω) : Gam γ W (c • X) ≤ ‖c‖ * Gam γ W X := by
  unfold Gam; rw [mul_sum]
  refine sum_le_sum fun U _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left (supD_le fun x y => ?_) (Real.exp_pos _).le
  rw [dc_smul, norm_mul]; exact mul_le_mul_of_nonneg_left (le_supD _ _ _ _ _) (norm_nonneg _)

theorem Gam_neg (γ : ℝ) (W : Finset (Fin n)) (X : A Ω) : Gam γ W (-X) = Gam γ W X := by
  unfold Gam supD; simp only [dc_neg, norm_neg]

theorem Gam_sub (γ : ℝ) (W : Finset (Fin n)) (X Y : A Ω) : Gam γ W (X - Y) ≤ Gam γ W X + Gam γ W Y := by
  rw [sub_eq_add_neg]; exact (Gam_add γ W X (-Y)).trans (by rw [Gam_neg])

theorem Gam_one (γ : ℝ) (W : Finset (Fin n)) : Gam γ W (1 : A Ω) = if W = ∅ then 1 else 0 := by
  unfold Gam supD
  simp only [dc_one]
  split_ifs with hW
  · rw [sum_eq_single ∅]
    · simp [hW]
    · intro U _ hU; simp [hU]
    · simp
  · simp [hW]

theorem Gam_mul {γ : ℝ} (hγ : 0 ≤ γ) (W : Finset (Fin n)) (X Y : A Ω) :
    Gam γ W (X * Y) ≤ ∑ W₁, ∑ W₂, if W₁ ∪ W₂ = W then Gam γ W₁ X * Gam γ W₂ Y else 0 := by
  have hs : ∀ U, supD (X * Y) W U ≤ ∑ W₁, ∑ W₂, if W₁ ∪ W₂ = W then
      ∑ U₁, ∑ U₂, (if U₁ ∪ U₂ = U then supD X W₁ U₁ * supD Y W₂ U₂ else 0) else 0 := fun U =>
    supD_le fun x y => by
      rw [dc_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun W₁ _ => (norm_sum_le _ _).trans (sum_le_sum fun W₂ _ => ?_))
      split_ifs
      · refine (norm_sum_le _ _).trans (sum_le_sum fun U₁ _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun U₂ _ => ?_))
        split_ifs
        · rw [norm_mul]; exact mul_le_mul (le_supD _ _ _ _ _) (le_supD _ _ _ _ _) (norm_nonneg _) (supD_nonneg _ _ _)
        · simp
      · simp
  have key : ∀ W₁ W₂ : Finset (Fin n),
      ∑ U, Real.exp (γ * U.card) * ∑ U₁, ∑ U₂, (if U₁ ∪ U₂ = U then supD X W₁ U₁ * supD Y W₂ U₂ else 0) ≤
        Gam γ W₁ X * Gam γ W₂ Y := fun W₁ W₂ => by
    unfold Gam
    rw [sum_mul_sum]
    calc ∑ U, Real.exp (γ * U.card) * ∑ U₁, ∑ U₂, (if U₁ ∪ U₂ = U then supD X W₁ U₁ * supD Y W₂ U₂ else 0)
        = ∑ U₁, ∑ U₂, Real.exp (γ * (U₁ ∪ U₂).card) * (supD X W₁ U₁ * supD Y W₂ U₂) := by
          simp only [mul_sum]
          rw [sum_comm]; refine sum_congr rfl fun U₁ _ => ?_
          rw [sum_comm]; refine sum_congr rfl fun U₂ _ => ?_
          simp only [mul_ite, mul_zero]
          rw [sum_ite_eq]; simp
      _ ≤ ∑ U₁, ∑ U₂, Real.exp (γ * U₁.card) * supD X W₁ U₁ * (Real.exp (γ * U₂.card) * supD Y W₂ U₂) := by
          refine sum_le_sum fun U₁ _ => sum_le_sum fun U₂ _ => ?_
          have h1 : Real.exp (γ * (U₁ ∪ U₂).card) ≤ Real.exp (γ * U₁.card) * Real.exp (γ * U₂.card) := by
            rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_union_le U₁ U₂) hγ
          have := mul_le_mul_of_nonneg_right h1 (mul_nonneg (supD_nonneg X W₁ U₁) (supD_nonneg Y W₂ U₂))
          linarith
  unfold Gam
  calc ∑ U, Real.exp (γ * U.card) * supD (X * Y) W U
      ≤ ∑ U, Real.exp (γ * U.card) * ∑ W₁, ∑ W₂, (if W₁ ∪ W₂ = W then
          ∑ U₁, ∑ U₂, (if U₁ ∪ U₂ = U then supD X W₁ U₁ * supD Y W₂ U₂ else 0) else 0) :=
        sum_le_sum fun U _ => mul_le_mul_of_nonneg_left (hs U) (Real.exp_pos _).le
    _ = ∑ W₁, ∑ W₂, if W₁ ∪ W₂ = W then
          ∑ U, Real.exp (γ * U.card) * ∑ U₁, ∑ U₂, (if U₁ ∪ U₂ = U then supD X W₁ U₁ * supD Y W₂ U₂ else 0)
          else 0 := by
        simp only [mul_sum]
        rw [sum_comm]; refine sum_congr rfl fun W₁ _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun W₂ _ => ?_
        split_ifs <;> simp [mul_sum]
    _ ≤ _ := by
        refine sum_le_sum fun W₁ _ => sum_le_sum fun W₂ _ => ?_
        split_ifs
        · exact key W₁ W₂
        · rfl

theorem supD_E_le {k : Fin n} {W : Finset (Fin n)} (hkW : k ∉ W) (X : A Ω) {U : Finset (Fin n)} (hkU : k ∉ U) :
    supD (E μ k X) W U ≤ supD X W (insert k U) + supD X W U :=
  supD_le fun x y => by
    rw [dc_E]
    have := norm_integral_le_of_norm_le_const (μ := μ k) (f := fun t => dc (R k t X) W U x y)
      (C := supD X W (insert k U) + supD X W U) (ae_of_all _ fun t => by
        rw [dc_R hkW t X U x y, if_neg hkU]
        exact (norm_add_le _ _).trans (add_le_add (le_supD _ _ _ _ _) (le_supD _ _ _ _ _)))
    simpa using this

theorem supD_E_mem {k : Fin n} {W : Finset (Fin n)} (hkW : k ∉ W) (X : A Ω) {U : Finset (Fin n)} (hkU : k ∈ U) :
    supD (E μ k X) W U = 0 := by
  have : ∀ x y, dc (E μ k X) W U x y = 0 := fun x y => by
    rw [dc_E]; simp only [dc_R hkW _ X U x y, if_pos hkU, integral_zero]
  unfold supD; simp [this]

/-- `Γ_W(E^k X) ≤ Γ_W(X)` for `k ∉ W`. -/
theorem Gam_E_le {γ : ℝ} (hγ : 0 ≤ γ) {k : Fin n} {W : Finset (Fin n)} (hkW : k ∉ W) (X : A Ω) :
    Gam γ W (E μ k X) ≤ Gam γ W X := by
  unfold Gam
  rw [sum_split_insert k, sum_split_insert k (fun U => Real.exp (γ * U.card) * supD X W U)]
  refine sum_le_sum fun U hU => ?_
  simp only [mem_filter, mem_univ, true_and] at hU
  rw [supD_E_mem μ hkW X (mem_insert_self k U), mul_zero, add_zero]
  have h1 : Real.exp (γ * U.card) ≤ Real.exp (γ * (insert k U).card) := by
    rw [Real.exp_le_exp, card_insert_of_notMem hU]; push_cast; nlinarith
  calc Real.exp (γ * U.card) * supD (E μ k X) W U ≤ Real.exp (γ * U.card) * (supD X W (insert k U) + supD X W U) :=
        mul_le_mul_of_nonneg_left (supD_E_le μ hkW X hU) (Real.exp_pos _).le
    _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_right h1 (supD_nonneg X W (insert k U)), supD_nonneg X W U]

/-- `Γ_W(X − E^k X) ≤ Γ_{W ∪ {k}}(X)` for `k ∉ W`. -/
theorem Gam_sub_E {γ : ℝ} {k : Fin n} {W : Finset (Fin n)} (hkW : k ∉ W) (X : A Ω) :
    Gam γ W (X - E μ k X) ≤ Gam γ (insert k W) X := by
  unfold Gam
  refine sum_le_sum fun U _ => mul_le_mul_of_nonneg_left (supD_le fun x y => ?_) (Real.exp_pos _).le
  rw [dc_sub_E μ hkW]
  have := norm_integral_le_of_norm_le_const (μ := μ k) (f := fun t => -dc X (insert k W) U x (update y k t))
    (C := supD X (insert k W) U) (ae_of_all _ fun t => by rw [norm_neg]; exact le_supD _ _ _ _ _)
  simpa using this

end RegularSampling.IM.DAlg
