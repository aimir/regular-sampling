/-
  Daughter theorem, layer D2b: the algebra of decompositions of [Isaev, arXiv:2508.16952, §3.1], stored through
  partial sums `Π(U) = Σ_{V ⊆ U} π(V)` (so the product is pointwise): families `X U x` (`U ⊆ [n]`, `x ∈ Π_i Ω_i`)
  that are measurable, bounded, and local (`X U x` depends only on `x_U`). On it act the replacement maps
  `R^k_t X (U) (x) = X (U ∪ {k}) (x with x_k := t)` (algebra maps) and the expectations
  `E^k X (U) (x) = ∫ X (U ∪ {k}) (x with x_k := t) dμ_k(t)` (linear maps). `X` is `k`-free when `R^k_t X = X` for all
  `t`; the `k`-free families form a subalgebra, `E^k X` is `k`-free, and `E^k (a X) = a E^k X` for `k`-free `a`.
-/
import RegularSampling.Analysis.IMProof.DExp
import RegularSampling.Analysis.IMProof.DMob

namespace RegularSampling.IM.DAlg

open MeasureTheory Finset Function

variable {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- Families `X U x`. -/
abbrev Fam (Ω : Fin n → Type*) := Finset (Fin n) → (∀ i, Ω i) → ℂ

/-- `X U x` depends only on `x_U`. -/
def Local (X : Fam Ω) : Prop := ∀ U x x', (∀ i ∈ U, x i = x' i) → X U x = X U x'

/-- Measurable, bounded and local. -/
def IsGood (X : Fam Ω) : Prop := (∀ U, Measurable (X U)) ∧ (∃ C, ∀ U x, ‖X U x‖ ≤ C) ∧ Local X

variable (Ω) in
/-- The algebra of good families. -/
def goodAlg : Subalgebra ℂ (Fam Ω) where
  carrier := {X | IsGood X}
  mul_mem' {X Y} hX hY := by
    obtain ⟨C, hC⟩ := hX.2.1
    obtain ⟨D, hD⟩ := hY.2.1
    refine ⟨fun U => (hX.1 U).mul (hY.1 U), ⟨C * D, fun U x => ?_⟩, fun U x x' h => ?_⟩
    · rw [Pi.mul_apply, Pi.mul_apply, norm_mul]
      exact mul_le_mul (hC U x) (hD U x) (norm_nonneg _) ((norm_nonneg _).trans (hC U x))
    · simp only [Pi.mul_apply]; rw [hX.2.2 U x x' h, hY.2.2 U x x' h]
  add_mem' {X Y} hX hY := by
    obtain ⟨C, hC⟩ := hX.2.1
    obtain ⟨D, hD⟩ := hY.2.1
    refine ⟨fun U => (hX.1 U).add (hY.1 U), ⟨C + D, fun U x => ?_⟩, fun U x x' h => ?_⟩
    · rw [Pi.add_apply, Pi.add_apply]
      exact (norm_add_le _ _).trans (add_le_add (hC U x) (hD U x))
    · simp only [Pi.add_apply]; rw [hX.2.2 U x x' h, hY.2.2 U x x' h]
  algebraMap_mem' c := ⟨fun U => measurable_const, ⟨‖c‖, fun U x => le_rfl⟩, fun U x x' _ => rfl⟩

/-- The algebra `A` of decompositions. -/
abbrev A (Ω : Fin n → Type*) [∀ i, MeasurableSpace (Ω i)] := ↥(goodAlg Ω)

theorem A.measurable (X : A Ω) (U : Finset (Fin n)) : Measurable (X.1 U) := X.2.1 U

theorem A.exists_bound (X : A Ω) : ∃ C, 0 ≤ C ∧ ∀ U x, ‖X.1 U x‖ ≤ C := by
  obtain ⟨C, hC⟩ := X.2.2.1
  exact ⟨max C 0, le_max_right _ _, fun U x => (hC U x).trans (le_max_left _ _)⟩

theorem A.loc (X : A Ω) {U : Finset (Fin n)} {x x' : ∀ i, Ω i} (h : ∀ i ∈ U, x i = x' i) : X.1 U x = X.1 U x' :=
  X.2.2.2 U x x' h

@[simp] theorem A.one_apply (U : Finset (Fin n)) (x : ∀ i, Ω i) : (1 : A Ω).1 U x = 1 := rfl
@[simp] theorem A.zero_apply (U : Finset (Fin n)) (x : ∀ i, Ω i) : (0 : A Ω).1 U x = 0 := rfl
@[simp] theorem A.add_apply (X Y : A Ω) (U : Finset (Fin n)) (x : ∀ i, Ω i) :
    (X + Y).1 U x = X.1 U x + Y.1 U x := rfl
@[simp] theorem A.sub_apply (X Y : A Ω) (U : Finset (Fin n)) (x : ∀ i, Ω i) :
    (X - Y).1 U x = X.1 U x - Y.1 U x := rfl
@[simp] theorem A.neg_apply (X : A Ω) (U : Finset (Fin n)) (x : ∀ i, Ω i) : (-X).1 U x = -X.1 U x := rfl
@[simp] theorem A.mul_apply (X Y : A Ω) (U : Finset (Fin n)) (x : ∀ i, Ω i) :
    (X * Y).1 U x = X.1 U x * Y.1 U x := rfl
@[simp] theorem A.smul_apply (c : ℂ) (X : A Ω) (U : Finset (Fin n)) (x : ∀ i, Ω i) :
    (c • X).1 U x = c * X.1 U x := rfl
@[simp] theorem A.algebraMap_apply (c : ℂ) (U : Finset (Fin n)) (x : ∀ i, Ω i) :
    (algebraMap ℂ (A Ω) c).1 U x = c := rfl
@[simp] theorem A.pow_apply (X : A Ω) (k : ℕ) (U : Finset (Fin n)) (x : ∀ i, Ω i) :
    (X ^ k).1 U x = X.1 U x ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, A.mul_apply, ih, pow_succ]
@[simp] theorem A.sum_apply {κ : Type*} (s : Finset κ) (X : κ → A Ω) (U : Finset (Fin n)) (x : ∀ i, Ω i) :
    (∑ a ∈ s, X a).1 U x = ∑ a ∈ s, (X a).1 U x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [sum_insert ha, A.add_apply, ih, sum_insert ha]

theorem A.ext' {X Y : A Ω} (h : ∀ U x, X.1 U x = Y.1 U x) : X = Y := Subtype.ext (funext fun U => funext (h U))

/-! ### Replacement maps -/

/-- `R^k_t X (U) (x) = X (U ∪ {k}) (x with x_k := t)`. -/
def Rf (k : Fin n) (t : Ω k) (X : Fam Ω) : Fam Ω := fun U x => X (insert k U) (update x k t)

theorem isGood_Rf (k : Fin n) (t : Ω k) {X : Fam Ω} (hX : IsGood X) : IsGood (Rf k t X) := by
  obtain ⟨C, hC⟩ := hX.2.1
  refine ⟨fun U => (hX.1 _).comp measurable_update_left, ⟨C, fun U x => hC _ _⟩, fun U x x' h => ?_⟩
  refine hX.2.2 _ _ _ fun i hi => ?_
  by_cases hik : i = k
  · subst hik; simp
  · rw [update_of_ne hik, update_of_ne hik]
    exact h i ((mem_insert.mp hi).resolve_left hik)

/-- The replacement map as an algebra map. -/
def R (k : Fin n) (t : Ω k) : A Ω →ₐ[ℂ] A Ω where
  toFun X := ⟨Rf k t X.1, isGood_Rf k t X.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem R_apply (k : Fin n) (t : Ω k) (X : A Ω) (U : Finset (Fin n)) (x : ∀ i, Ω i) :
    (R k t X).1 U x = X.1 (insert k U) (update x k t) := rfl

theorem R_R_comm {j k : Fin n} (hjk : j ≠ k) (s : Ω j) (t : Ω k) (X : A Ω) : R j s (R k t X) = R k t (R j s X) := by
  refine A.ext' fun U x => ?_
  simp only [R_apply]
  rw [insert_comm, update_comm hjk]

/-! ### Freeness -/

/-- The `k`-free families: `R^k_t X = X` for every `t`. -/
def free (k : Fin n) : Subalgebra ℂ (A Ω) where
  carrier := {X | ∀ t, R k t X = X}
  mul_mem' {a b} ha hb t := by rw [map_mul, ha t, hb t]
  add_mem' {a b} ha hb t := by rw [map_add, ha t, hb t]
  algebraMap_mem' c t := AlgHom.commutes _ c

theorem free_insert {k : Fin n} {X : A Ω} (hX : X ∈ free k) (U : Finset (Fin n)) (x : ∀ i, Ω i) :
    X.1 (insert k U) x = X.1 U x := by
  have := congrArg (fun Y : A Ω => Y.1 U x) (hX (x k))
  simp only [R_apply, update_eq_self] at this
  exact this

theorem mem_free_of_insert {k : Fin n} {X : A Ω} (h : ∀ U x, X.1 (insert k U) x = X.1 U x) : X ∈ free k := by
  intro t
  refine A.ext' fun U x => ?_
  rw [R_apply]
  have e1 : ∀ V x, X.1 V x = X.1 (V.erase k) x := fun V x => by
    by_cases hk : k ∈ V
    · rw [← h (V.erase k) x, insert_erase hk]
    · rw [erase_eq_of_notMem hk]
  rw [e1, e1 U, erase_insert_eq_erase]
  refine X.loc fun i hi => ?_
  have : i ≠ k := ne_of_mem_erase hi
  rw [update_of_ne this]

theorem mob_free {k : Fin n} {X : A Ω} (hX : X ∈ free k) {V : Finset (Fin n)} (hk : k ∈ V) (x : ∀ i, Ω i) :
    DMob.mob (fun W => X.1 W x) V = 0 :=
  DMob.mob_free (fun W => free_insert hX W x) hk

theorem R_mem_free (k : Fin n) (t : Ω k) (X : A Ω) : R k t X ∈ free k := by
  refine mem_free_of_insert fun U x => ?_
  simp only [R_apply, insert_idem]

theorem R_mem_free_of_ne {j k : Fin n} (hjk : j ≠ k) (t : Ω k) {X : A Ω} (hX : X ∈ free j) : R k t X ∈ free j :=
  fun s => by rw [R_R_comm hjk, hX s]

/-! ### Expectations -/

variable (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- `E^k X (U) (x) = ∫ X (U ∪ {k}) (x with x_k := t) dμ_k(t)`. -/
noncomputable def Ef (k : Fin n) (X : Fam Ω) : Fam Ω := fun U x => ∫ t, X (insert k U) (update x k t) ∂μ k

theorem integrable_sec {X : Fam Ω} (hX : IsGood X) (k : Fin n) (V : Finset (Fin n)) (x : ∀ i, Ω i) :
    Integrable (fun t => X V (update x k t)) (μ k) := by
  obtain ⟨C, hC⟩ := hX.2.1
  exact Integrable.of_bound ((hX.1 V).comp (measurable_update x)).aestronglyMeasurable C
    (ae_of_all _ fun t => hC _ _)

theorem isGood_Ef (k : Fin n) {X : Fam Ω} (hX : IsGood X) : IsGood (Ef μ k X) := by
  obtain ⟨C, hC⟩ := hX.2.1
  refine ⟨fun U => ?_, ⟨C, fun U x => ?_⟩, fun U x x' h => ?_⟩
  · have hm : StronglyMeasurable (uncurry fun (x : ∀ i, Ω i) (t : Ω k) => X (insert k U) (update x k t)) :=
      ((hX.1 _).comp measurable_update').stronglyMeasurable
    exact (hm.integral_prod_right (ν := μ k)).measurable
  · have := norm_integral_le_of_norm_le_const (μ := μ k)
      (f := fun t => X (insert k U) (update x k t)) (C := C) (ae_of_all _ fun t => hC _ _)
    simpa [Ef] using this
  · unfold Ef
    congr 1
    funext t
    refine hX.2.2 _ _ _ fun i hi => ?_
    by_cases hik : i = k
    · subst hik; simp
    · rw [update_of_ne hik, update_of_ne hik]
      exact h i ((mem_insert.mp hi).resolve_left hik)

/-- The expectation in coordinate `k`, as a linear map. -/
noncomputable def E (k : Fin n) : A Ω →ₗ[ℂ] A Ω where
  toFun X := ⟨Ef μ k X.1, isGood_Ef μ k X.2⟩
  map_add' X Y := by
    refine A.ext' fun U x => ?_
    exact integral_add (integrable_sec μ X.2 k _ x) (integrable_sec μ Y.2 k _ x)
  map_smul' c X := by
    refine A.ext' fun U x => ?_
    exact integral_const_mul c _

theorem E_apply (k : Fin n) (X : A Ω) (U : Finset (Fin n)) (x : ∀ i, Ω i) :
    (E μ k X).1 U x = ∫ t, X.1 (insert k U) (update x k t) ∂μ k := rfl

theorem E_apply_R (k : Fin n) (X : A Ω) (U : Finset (Fin n)) (x : ∀ i, Ω i) :
    (E μ k X).1 U x = ∫ t, (R k t X).1 U x ∂μ k := rfl

theorem E_mem_free (k : Fin n) (X : A Ω) : E μ k X ∈ free k := by
  refine mem_free_of_insert fun U x => ?_
  simp only [E_apply, insert_idem]

theorem E_one (k : Fin n) : E μ k (1 : A Ω) = 1 := by
  refine A.ext' fun U x => ?_
  simp [E_apply]

/-- `E^k (a X) = a E^k X` for `k`-free `a`. -/
theorem E_mul_left {k : Fin n} {a : A Ω} (ha : a ∈ free k) (X : A Ω) : E μ k (a * X) = a * E μ k X := by
  refine A.ext' fun U x => ?_
  simp only [E_apply, A.mul_apply]
  have : ∀ t, a.1 (insert k U) (update x k t) = a.1 U x := fun t => by
    have := congrArg (fun Y : A Ω => Y.1 U x) (ha t)
    simpa only [R_apply] using this
  simp only [this]
  exact integral_const_mul _ _

theorem E_idem (k : Fin n) (X : A Ω) : E μ k (E μ k X) = E μ k X := by
  have := E_mul_left μ (E_mem_free μ k X) (1 : A Ω)
  rwa [mul_one, E_one, mul_one] at this

theorem E_R_comm {j k : Fin n} (hjk : j ≠ k) (s : Ω j) (X : A Ω) : R j s (E μ k X) = E μ k (R j s X) := by
  refine A.ext' fun U x => ?_
  simp only [R_apply, E_apply]
  congr 1
  funext t
  rw [insert_comm, update_comm (Ne.symm hjk)]

theorem E_mem_free_of_ne {j k : Fin n} (hjk : j ≠ k) {X : A Ω} (hX : X ∈ free j) : E μ k X ∈ free j :=
  fun s => by rw [E_R_comm μ hjk, hX s]

/-- `E^k X − X` vanishes under `E^k`. -/
theorem E_sub_self (k : Fin n) (X : A Ω) : E μ k (X - E μ k X) = 0 := by
  rw [map_sub, E_idem, sub_self]

end RegularSampling.IM.DAlg
