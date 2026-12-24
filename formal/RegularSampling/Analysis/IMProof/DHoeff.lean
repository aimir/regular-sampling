/-
  Daughter theorem, layer D5b: the Hoeffding decomposition `Π_f(U)(x) = ∫ f(x_U, z_{U^c}) dz` and the bound
  `Γ_W(Π_f) ≤ Σ_U e^{γ|U|} Δ_{U ∪ W}` ([Isaev, arXiv:2508.16952, Lemma L:partial-Delta], here with the
  deterministic `Δ`), hence `Σ_{W ∋ i} Γ_W(Π_f) ≤ Σ_{V ∋ i} (4e^γ)^{|V|} Δ_V`.
-/
import RegularSampling.Analysis.IMProof.DMeasure

namespace RegularSampling.IM.DAlg

open MeasureTheory Finset Function DMob

variable {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]

/-! ### Combinatorics of the doubled coefficients -/

/-- For disjoint `U`, `W`, the double Möbius transform of `g(U' ∪ T)` is the Möbius transform at `U ∪ W`. -/
theorem mob_mob_union {ι : Type*} [DecidableEq ι] (g : Finset ι → ℂ) (W : Finset ι) :
    ∀ U : Finset ι, Disjoint U W → mob (fun U' => mob (fun T => g (U' ∪ T)) W) U = mob g (U ∪ W) := by
  induction W using Finset.induction_on with
  | empty => intro U _; simp [mob_empty]
  | insert k W hkW ih =>
    intro U hUW
    have hkU : k ∉ U := fun h => disjoint_left.mp hUW h (mem_insert_self k W)
    have hdis : Disjoint (insert k U) W := by
      rw [disjoint_insert_left]; exact ⟨hkW, disjoint_of_subset_right (subset_insert _ _) hUW⟩
    have e : ∀ U', mob (fun T => g (U' ∪ T)) (insert k W) =
        mob (fun T => g (insert k U' ∪ T)) W - mob (fun T => g (U' ∪ T)) W := fun U' => by
      rw [mob_insert _ hkW]
      congr 2
      funext T; rw [union_insert, insert_union]
    simp only [e]
    rw [show (fun U' => mob (fun T => g (insert k U' ∪ T)) W - mob (fun T => g (U' ∪ T)) W) =
      (fun U' => mob (fun T => g (insert k U' ∪ T)) W) - (fun U' => mob (fun T => g (U' ∪ T)) W) from rfl,
      mob_sub, ← mob_insert (fun U' => mob (fun T => g (U' ∪ T)) W) hkU, ih _ hdis, insert_union, union_insert]

/-- Overlaps between `U` and `W` only change the sign of `dc`. -/
theorem dc_erase (X : A Ω) {W U : Finset (Fin n)} {i : Fin n} (hiW : i ∈ W) (hiU : i ∈ U) (x y : ∀ i, Ω i) :
    dc X W U x y = -dc X (W.erase i) U x y := by
  have hW : W = insert i (W.erase i) := (insert_erase hiW).symm
  have hi' : i ∉ W.erase i := notMem_erase i W
  unfold dc
  set φ : Finset (Fin n) → Finset (Fin n) → ℂ := fun U' T => X.1 (U' ∪ T) (T.piecewise y x)
  have e : ∀ U', mob (fun T => φ U' T) W =
      mob (fun T => φ U' (insert i T)) (W.erase i) - mob (fun T => φ U' T) (W.erase i) := fun U' => by
    conv_lhs => rw [hW]
    exact mob_insert _ hi'
  simp only [φ] at e
  simp only [e]
  rw [show (fun U' => mob (fun T => X.1 (U' ∪ insert i T) ((insert i T).piecewise y x)) (W.erase i) -
      mob (fun T => X.1 (U' ∪ T) (T.piecewise y x)) (W.erase i)) =
    (fun U' => mob (fun T => X.1 (U' ∪ insert i T) ((insert i T).piecewise y x)) (W.erase i)) -
      (fun U' => mob (fun T => X.1 (U' ∪ T) (T.piecewise y x)) (W.erase i)) from rfl, mob_sub]
  have h0 : mob (fun U' => mob (fun T => X.1 (U' ∪ insert i T) ((insert i T).piecewise y x)) (W.erase i)) U = 0 :=
    DMob.mob_free (fun V => by
      congr 1; funext T; congr 2
      rw [insert_union, union_insert, insert_idem, ← union_insert]) hiU
  rw [h0, zero_sub]

theorem norm_dc_sdiff (X : A Ω) (U : Finset (Fin n)) (x y : ∀ i, Ω i) :
    ∀ W, ‖dc X W U x y‖ = ‖dc X (W \ U) U x y‖ := by
  intro W
  induction W using Finset.strongInduction with
  | H W ih =>
    by_cases h : ∃ i ∈ W, i ∈ U
    · obtain ⟨i, hiW, hiU⟩ := h
      have hs : W.erase i \ U = W \ U := by
        ext k
        have hk : k = i → k ∈ U := fun e => e ▸ hiU
        simp only [mem_sdiff, mem_erase]
        tauto
      rw [dc_erase X hiW hiU, norm_neg, ih _ (erase_ssubset hiW), hs]
    · push_neg at h
      have hs : W \ U = W := by
        ext k
        have hk : k ∈ W → k ∉ U := h k
        simp only [mem_sdiff]
        tauto
      rw [hs]

/-! ### The Hoeffding decomposition -/

variable (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

theorem measurable_piecewise_pair (U : Finset (Fin n)) :
    Measurable fun p : (∀ i, Ω i) × (∀ i, Ω i) => U.piecewise p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases hi : i ∈ U
  · simp only [Finset.piecewise_eq_of_mem _ _ _ hi]; exact (measurable_pi_apply i).comp measurable_fst
  · simp only [Finset.piecewise_eq_of_notMem _ _ _ hi]; exact (measurable_pi_apply i).comp measurable_snd

/-- `Π_f(U)(x) = ∫ f(x on U, z off U) dz`. -/
noncomputable def hoeffF (f : (∀ i, Ω i) → ℂ) : Fam Ω := fun U x => ∫ z, f (U.piecewise x z) ∂Measure.pi μ

theorem isGood_hoeff {f : (∀ i, Ω i) → ℂ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    IsGood (hoeffF μ f) := by
  refine ⟨fun U => ?_, ⟨M, fun U x => ?_⟩, fun U x x' h => ?_⟩
  · have hm : StronglyMeasurable (uncurry fun (x z : ∀ i, Ω i) => f (U.piecewise x z)) :=
      (hf.comp (measurable_piecewise_pair U)).stronglyMeasurable
    exact (hm.integral_prod_right (ν := Measure.pi μ)).measurable
  · have := norm_integral_le_of_norm_le_const (μ := Measure.pi μ) (f := fun z => f (U.piecewise x z)) (C := M)
      (ae_of_all _ fun z => hM _)
    simpa [hoeffF] using this
  · unfold hoeffF
    congr 1; funext z
    congr 1
    exact U.piecewise_congr (fun i hi => h i hi) (fun _ _ => rfl)

/-- The Hoeffding decomposition of `f`. -/
noncomputable def hoeff {f : (∀ i, Ω i) → ℂ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) : A Ω :=
  ⟨hoeffF μ f, isGood_hoeff μ hf hM⟩

theorem hoeff_univ {f : (∀ i, Ω i) → ℂ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (x : ∀ i, Ω i) :
    (hoeff μ hf hM).1 univ x = f x := by
  show ∫ z, f (univ.piecewise x z) ∂Measure.pi μ = f x
  simp

/-- `dc` of the Hoeffding decomposition, for disjoint `U`, `W`, is an average of alternating sums. -/
theorem dc_hoeff {f : (∀ i, Ω i) → ℂ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) {W U : Finset (Fin n)}
    (hUW : Disjoint U W) (x y : ∀ i, Ω i) :
    dc (hoeff μ hf hM) W U x y =
      ∫ z, mob (fun S => f (S.piecewise (U.piecewise x y) z)) (U ∪ W) ∂Measure.pi μ := by
  have hint : ∀ S : Finset (Fin n), Integrable (fun z => f (S.piecewise (U.piecewise x y) z)) (Measure.pi μ) :=
    fun S => Integrable.of_bound ((hf.comp ((measurable_piecewise_pair S).comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable) M (ae_of_all _ fun z => hM _)
  have hpt : ∀ U' ∈ U.powerset, ∀ T ∈ W.powerset,
      (hoeff μ hf hM).1 (U' ∪ T) (T.piecewise y x) =
        ∫ z, f ((U' ∪ T).piecewise (U.piecewise x y) z) ∂Measure.pi μ := fun U' hU' T hT => by
    show ∫ z, f ((U' ∪ T).piecewise (T.piecewise y x) z) ∂Measure.pi μ = _
    congr 1; funext z; congr 1
    refine (U' ∪ T).piecewise_congr (fun i hi => ?_) (fun _ _ => rfl)
    by_cases hiT : i ∈ T
    · have hiU : i ∉ U := fun h => disjoint_left.mp hUW h (mem_powerset.mp hT hiT)
      rw [piecewise_eq_of_mem _ _ _ hiT, piecewise_eq_of_notMem _ _ _ hiU]
    · have hiU' : i ∈ U' := (mem_union.mp hi).resolve_right hiT
      rw [piecewise_eq_of_notMem _ _ _ hiT, piecewise_eq_of_mem _ _ _ (mem_powerset.mp hU' hiU')]
  have e0 : (fun z => mob (fun S => f (S.piecewise (U.piecewise x y) z)) (U ∪ W)) =
      fun z => mob (fun U' => mob (fun T => f ((U' ∪ T).piecewise (U.piecewise x y) z)) W) U :=
    funext fun z => (mob_mob_union _ W U hUW).symm
  rw [e0]
  unfold dc
  have e1 : ∀ U' ∈ U.powerset, mob (fun T => (hoeff μ hf hM).1 (U' ∪ T) (T.piecewise y x)) W =
      ∫ z, mob (fun T => f ((U' ∪ T).piecewise (U.piecewise x y) z)) W ∂Measure.pi μ := fun U' hU' => by
    rw [← mob_integral _ (fun T => hint _)]
    unfold mob
    exact sum_congr rfl fun T hT => by dsimp only; rw [hpt U' hU' T hT]
  rw [← mob_integral _ (fun U' => integrable_mob _ (fun T => hint _) W)]
  unfold mob
  exact sum_congr rfl fun U' hU' => by
    dsimp only
    rw [show (∑ W_1 ∈ W.powerset, (-1 : ℂ) ^ (W \ W_1).card * (hoeff μ hf hM).1 (U' ∪ W_1) (W_1.piecewise y x)) =
      mob (fun T => (hoeff μ hf hM).1 (U' ∪ T) (T.piecewise y x)) W from rfl, e1 U' hU']
    rfl

/-- `‖mob g V‖ = ‖Σ_{S ⊆ V} (−1)^{|S|} g S‖`. -/
theorem norm_mob_eq_alt {ι : Type*} [DecidableEq ι] (g : Finset ι → ℂ) (V : Finset ι) :
    ‖mob g V‖ = ‖∑ S ∈ V.powerset, (-1 : ℂ) ^ S.card * g S‖ := by
  have : mob g V = (-1) ^ V.card * ∑ S ∈ V.powerset, (-1 : ℂ) ^ S.card * g S := by
    unfold mob
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have h := DMob.neg_one_pow_sdiff (R := ℂ) (empty_subset S) (mem_powerset.mp hS)
    rw [sdiff_empty, sdiff_empty] at h
    rw [h, mul_assoc]
  rw [this, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

variable [∀ i, Nonempty (Ω i)]

/-- **[Isaev, Lemma L:partial-Delta]**: `|∂^W_y Π_f(U, x)| ≤ Δ_{U ∪ W}`, so
`Γ_W(Π_f) ≤ Σ_U e^{γ|U|} Δ_{U ∪ W}`. -/
theorem Gam_hoeff_le {f : (∀ i, Ω i) → ℂ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M)
    (D : Finset (Fin n) → ℝ)
    (hD : ∀ V (z p : ∀ i, Ω i), ‖∑ S ∈ V.powerset, (-1 : ℂ) ^ S.card * f (S.piecewise p z)‖ ≤ D V)
    (γ : ℝ) (W : Finset (Fin n)) :
    Gam γ W (hoeff μ hf hM) ≤ ∑ U, Real.exp (γ * U.card) * D (U ∪ W) := by
  unfold Gam
  refine sum_le_sum fun U _ => mul_le_mul_of_nonneg_left (supD_le fun x y => ?_) (Real.exp_pos _).le
  rw [norm_dc_sdiff, dc_hoeff μ hf hM disjoint_sdiff]
  have := norm_integral_le_of_norm_le_const (μ := Measure.pi μ)
    (f := fun z => mob (fun S => f (S.piecewise (U.piecewise x y) z)) (U ∪ W \ U)) (C := D (U ∪ W))
    (ae_of_all _ fun z => by
      rw [norm_mob_eq_alt, union_sdiff_self_eq_union]; exact hD _ _ _)
  simpa using this

end RegularSampling.IM.DAlg
