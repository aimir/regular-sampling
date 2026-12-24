/-
  [IM] Appendix B (Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731): measurability and the two
  fundamental domains of `𝓛 = Mℤⁿ` used in the proof of Theorem `MishaMagic`:
  * the cell `B`; and
  * `D* = (B − ⋃_{J ≠ ∅} Piece J) ∪ ⋃_{J ≠ ∅} Slab J`, in which every piece of minimal type `J ≠ ∅` is replaced
    by its slab (a union of whole fibers).
  Measurability of the tubes and slabs uses the Lusin–Souslin theorem (injective continuous images of Borel sets
  are Borel), with injectivity from `uniq`.
-/
import RegularSampling.Analysis.IMProof.MishaPiece

namespace RegularSampling.IM

namespace MishaAux

open Finset Matrix MeasureTheory

variable {n : ℕ}

/-- `k ↦ Mk`. -/
noncomputable def latHom (M : Matrix (Fin n) (Fin n) ℝ) : (Fin n → ℤ) →+ (Fin n → ℝ) where
  toFun k := M *ᵥ zv k
  map_zero' := by rw [zv_zero, mulVec_zero]
  map_add' a b := by rw [zv_add, mulVec_add]

/-- The lattice `𝓛 = Mℤⁿ`. -/
noncomputable def lat (M : Matrix (Fin n) (Fin n) ℝ) : AddSubgroup (Fin n → ℝ) := (latHom M).range

instance (M : Matrix (Fin n) (Fin n) ℝ) : Countable (lat M) := (latHom M).rangeRestrict_surjective.countable

theorem mem_lat {M : Matrix (Fin n) (Fin n) ℝ} {g : Fin n → ℝ} : g ∈ lat M ↔ ∃ k, M *ᵥ zv k = g :=
  AddMonoidHom.mem_range

theorem zv_neg (k : Fin n → ℤ) : zv (-k) = -zv k := by funext j; simp [zv]

theorem lat_vadd {M : Matrix (Fin n) (Fin n) ℝ} (g : lat M) (x : Fin n → ℝ) : g +ᵥ x = (g : Fin n → ℝ) + x := rfl

theorem measurableSet_UJ (J : Finset (Fin n)) (r : ℝ) : MeasurableSet (UJ J r) := by
  have e : UJ J r = (⋂ j, {x : Fin n → ℝ | |x j| ≤ r}) ∩ ⋂ j, {x : Fin n → ℝ | j ∈ J → x j = 0} := by
    ext x; simp [UJ]
  rw [e]
  refine (MeasurableSet.iInter fun j => ?_).inter (MeasurableSet.iInter fun j => ?_)
  · exact measurableSet_le (measurable_pi_apply j).abs measurable_const
  · by_cases hj : j ∈ J
    · simp only [hj, forall_const]; exact measurableSet_eq_fun (measurable_pi_apply j) measurable_const
    · simp [hj]

theorem measurableSet_isBase (D : MD n) (J : Finset (Fin n)) : MeasurableSet {t : Fin n → ℝ | IsBase D J t} := by
  have e : {t : Fin n → ℝ | IsBase D J t} = {_t : Fin n → ℝ | (J.card : ℝ) ≤ D.ζ * n} ∩
      (⋂ j, {t : Fin n → ℝ | j ∉ J → t j = 0}) ∩ (⋂ j, {t : Fin n → ℝ | t j ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)}) ∩
      {t | ∑ j, |t j| ≤ massJ D J} ∩ ⋂ j, {t : Fin n → ℝ | j ∈ J → thJ D J < |t j|} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · intro h; exact ⟨⟨⟨⟨h.card, h.supp⟩, h.cell⟩, h.mass⟩, h.big⟩
    · rintro ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩; exact ⟨a, b, c, d, e⟩
  rw [e]
  refine ((((MeasurableSet.const _).inter (MeasurableSet.iInter fun j => ?_)).inter
    (MeasurableSet.iInter fun j => ?_)).inter ?_).inter (MeasurableSet.iInter fun j => ?_)
  · by_cases hj : j ∈ J
    · simp [hj]
    · simp only [hj, not_false_eq_true, forall_const]
      exact measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  · exact measurableSet_Ioc.preimage (measurable_pi_apply j)
  · exact measurableSet_le (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).abs) measurable_const
  · by_cases hj : j ∈ J
    · simp only [hj, forall_const]; exact measurableSet_lt measurable_const (measurable_pi_apply j).abs
    · simp [hj]

/-- The union of the pieces of nonempty type. -/
def Pc (D : MD n) : Set (Fin n → ℝ) := ⋃ (J : Finset (Fin n)) (_ : J.Nonempty), Piece D J

/-- The fundamental domain `D*`. -/
def Dstar (D : MD n) : Set (Fin n → ℝ) :=
  (cellB D.M \ Pc D) ∪ ⋃ (J : Finset (Fin n)) (_ : J.Nonempty), Slab D J

namespace MD.Good

variable {D : MD n} (h : D.Good)
include h

theorem measurableSet_InJ (J : Finset (Fin n)) : MeasurableSet {p | InJ D J p} := by
  have e : {p | InJ D J p} = ⋃ k : Fin n → ℤ,
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => D.M *ᵥ z.1 + z.2 + D.M *ᵥ zv k) ''
        ({t | IsBase D J t} ×ˢ UJ J (rJ D J)) := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨t, ht, k, hu⟩
      exact ⟨k, t, _, ⟨ht, hu⟩, by abel⟩
    · rintro ⟨k, t, u, ⟨ht, hu⟩, rfl⟩
      exact ⟨t, ht, k, by convert hu using 1; abel⟩
  rw [e]
  refine MeasurableSet.iUnion fun k => ?_
  refine MeasurableSet.image_of_continuousOn_injOn ((measurableSet_isBase D J).prod (measurableSet_UJ J _))
    (by fun_prop) ?_
  rintro ⟨t, u⟩ ⟨ht, hu⟩ ⟨t', u'⟩ ⟨ht', hu'⟩ heq
  simp only at heq
  have heq' : D.M *ᵥ t + u = D.M *ᵥ t' + u' + D.M *ᵥ zv 0 := by
    rw [zv_zero, mulVec_zero, add_zero]; exact add_right_cancel heq
  obtain ⟨-, rfl, rfl⟩ := h.uniq ht ht' hu hu' heq'
  rfl

theorem measurableSet_base' (J : Finset (Fin n)) : MeasurableSet {t | Base' D J t} := by
  have e : {t | Base' D J t} = {t | IsBase D J t} ∩
      ⋂ K : Finset (Fin n), {t : Fin n → ℝ | K ⊂ J → ¬ InJ D K (D.M *ᵥ t)} := by
    ext t; simp [Base']
  rw [e]
  refine (measurableSet_isBase D J).inter (MeasurableSet.iInter fun K => ?_)
  by_cases hK : K ⊂ J
  · simp only [hK, forall_const]
    exact ((h.measurableSet_InJ K).preimage (by fun_prop : Measurable fun t : Fin n → ℝ => D.M *ᵥ t)).compl
  · simp [hK]

theorem measurableSet_slab (J : Finset (Fin n)) : MeasurableSet (Slab D J) := by
  have e : Slab D J = (fun z : (Fin n → ℝ) × (Fin n → ℝ) => D.M *ᵥ z.1 + z.2) ''
      ({t | Base' D J t} ×ˢ UJ J (rJ D J)) := by
    ext p
    simp only [Slab, Set.mem_setOf_eq, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨t, ht, hu⟩; exact ⟨t, _, ⟨ht, hu⟩, by abel⟩
    · rintro ⟨t, u, ⟨ht, hu⟩, rfl⟩; exact ⟨t, ht, by simpa using hu⟩
  rw [e]
  refine MeasurableSet.image_of_continuousOn_injOn ((h.measurableSet_base' J).prod (measurableSet_UJ J _))
    (by fun_prop) ?_
  rintro ⟨t, u⟩ ⟨ht, hu⟩ ⟨t', u'⟩ ⟨ht', hu'⟩ heq
  simp only at heq
  have heq' : D.M *ᵥ t + u = D.M *ᵥ t' + u' + D.M *ᵥ zv 0 := by
    rw [zv_zero, mulVec_zero, add_zero]; exact heq
  obtain ⟨-, rfl, rfl⟩ := h.uniq ht.1 ht'.1 hu hu' heq'
  rfl

theorem measurableSet_piece (J : Finset (Fin n)) : MeasurableSet (Piece D J) := by
  have e : Piece D J = {p | InJ D J p} ∩ ⋂ K : Finset (Fin n), {p | K ⊂ J → ¬ InJ D K p} := by
    ext p; simp [Piece]
  rw [e]
  refine (h.measurableSet_InJ J).inter (MeasurableSet.iInter fun K => ?_)
  by_cases hK : K ⊂ J
  · simp only [hK, forall_const]; exact (h.measurableSet_InJ K).compl
  · simp [hK]

theorem measurableSet_cellB : MeasurableSet (cellB D.M) := by
  have : cellB D.M = (fun x => D.M⁻¹ *ᵥ x) ⁻¹' Set.univ.pi (fun _ => Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) := by
    ext x; simp [cellB]
  rw [this]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).preimage (by fun_prop)

theorem measurableSet_Pc : MeasurableSet (Pc D) :=
  MeasurableSet.iUnion fun J => MeasurableSet.iUnion fun _ => h.measurableSet_piece J

theorem measurableSet_Dstar : MeasurableSet (Dstar D) :=
  (h.measurableSet_cellB.diff h.measurableSet_Pc).union
    (MeasurableSet.iUnion fun J => MeasurableSet.iUnion fun _ => h.measurableSet_slab J)

/-! ### The fundamental domains -/

theorem cell_rep (x : Fin n → ℝ) : ∃ k : Fin n → ℤ, x + D.M *ᵥ zv k ∈ cellB D.M := by
  have e := h.wrapB_eq x
  refine ⟨-(fun j => ⌈(D.M⁻¹ *ᵥ x) j - 1 / 2⌉), ?_⟩
  have : x + D.M *ᵥ zv (-(fun j => ⌈(D.M⁻¹ *ᵥ x) j - 1 / 2⌉)) = wrapB D.M x := by
    calc _ = (wrapB D.M x + D.M *ᵥ zv (fun j => ⌈(D.M⁻¹ *ᵥ x) j - 1 / 2⌉)) +
          D.M *ᵥ zv (-(fun j => ⌈(D.M⁻¹ *ᵥ x) j - 1 / 2⌉)) := by rw [← e]
      _ = wrapB D.M x := by rw [zv_neg, mulVec_neg]; abel
  rw [this]; exact h.wrapB_mem x

theorem isFD_cell : IsAddFundamentalDomain (lat D.M) (cellB D.M) volume := by
  refine IsAddFundamentalDomain.mk' h.measurableSet_cellB.nullMeasurableSet fun x => ?_
  obtain ⟨k, hk⟩ := h.cell_rep x
  refine ⟨⟨D.M *ᵥ zv k, mem_lat.2 ⟨k, rfl⟩⟩, ?_, ?_⟩
  · show D.M *ᵥ zv k + x ∈ cellB D.M
    rw [add_comm]; exact hk
  · rintro ⟨g, hg⟩ hgx
    obtain ⟨k₁, rfl⟩ := mem_lat.1 hg
    have hgx' : D.M *ᵥ zv k₁ + x ∈ cellB D.M := hgx
    have : x + D.M *ᵥ zv k + D.M *ᵥ zv (k₁ - k) ∈ cellB D.M := by
      convert hgx' using 1; rw [zv_sub, mulVec_sub]; abel
    have hk0 := h.cell_unique hk this
    rw [sub_eq_zero] at hk0
    subst hk0; rfl

omit h in
theorem pc_add (p : Fin n → ℝ) (k : Fin n → ℤ) : p + D.M *ᵥ zv k ∈ Pc D ↔ p ∈ Pc D := by
  simp only [Pc, Set.mem_iUnion, piece_add]

theorem cube_not_pc {p : Fin n → ℝ} {k : Fin n → ℤ} (hp : p - D.M *ᵥ zv k ∈ Ucube n D.ρ) : p ∉ Pc D := by
  simp only [Pc, Set.mem_iUnion, not_exists]
  exact fun J hJ => h.not_piece_of_cube hJ hp

theorem slab_sub_pc {J : Finset (Fin n)} (hJ : J.Nonempty) : Slab D J ⊆ Pc D := fun p hp =>
  Set.mem_iUnion.2 ⟨J, Set.mem_iUnion.2 ⟨hJ, h.slab_sub_piece J hp⟩⟩

/-- Distinct points of `D*` are not congruent. -/
theorem dstar_unique {a : Fin n → ℝ} {k : Fin n → ℤ} (ha : a ∈ Dstar D) (hb : a + D.M *ᵥ zv k ∈ Dstar D) :
    k = 0 := by
  rcases ha with ⟨haB, haP⟩ | ha
  · rcases hb with ⟨hbB, -⟩ | hb
    · exact h.cell_unique haB hbB
    · obtain ⟨K, hK, hbK⟩ := Set.mem_iUnion₂.1 hb
      exact absurd ((pc_add (D := D) a k).1 (h.slab_sub_pc hK hbK)) haP
  · obtain ⟨J, hJ, haJ⟩ := Set.mem_iUnion₂.1 ha
    rcases hb with ⟨-, hbP⟩ | hb
    · exact absurd ((pc_add (D := D) a k).2 (h.slab_sub_pc hJ haJ)) hbP
    · obtain ⟨K, -, hbK⟩ := Set.mem_iUnion₂.1 hb
      have hJK : J = K := h.piece_disj (h.slab_sub_piece J haJ)
        ((piece_add D K a k).1 (h.slab_sub_piece K hbK))
      subst hJK
      obtain ⟨t, ht, hu⟩ := haJ
      obtain ⟨t', ht', hu'⟩ := hbK
      have heq : D.M *ᵥ t' + (a + D.M *ᵥ zv k - D.M *ᵥ t') =
          D.M *ᵥ t + (a - D.M *ᵥ t) + D.M *ᵥ zv k := by abel
      exact (h.uniq ht'.1 ht.1 hu' hu heq).1

theorem isFD_Dstar : IsAddFundamentalDomain (lat D.M) (Dstar D) volume := by
  refine IsAddFundamentalDomain.mk' h.measurableSet_Dstar.nullMeasurableSet fun x => ?_
  have hex : ∃ k : Fin n → ℤ, x + D.M *ᵥ zv k ∈ Dstar D := by
    obtain ⟨k₀, hk₀⟩ := h.cell_rep x
    by_cases hP : x + D.M *ᵥ zv k₀ ∈ Pc D
    · obtain ⟨J, hJ, hPJ⟩ := Set.mem_iUnion₂.1 hP
      obtain ⟨k, hk⟩ := h.piece_slab hPJ
      refine ⟨k₀ - k, Or.inr (Set.mem_iUnion₂.2 ⟨J, hJ, ?_⟩)⟩
      convert hk using 1; rw [zv_sub, mulVec_sub]; abel
    · exact ⟨k₀, Or.inl ⟨hk₀, hP⟩⟩
  obtain ⟨k, hk⟩ := hex
  refine ⟨⟨D.M *ᵥ zv k, mem_lat.2 ⟨k, rfl⟩⟩, ?_, ?_⟩
  · show D.M *ᵥ zv k + x ∈ Dstar D
    rw [add_comm]; exact hk
  rintro ⟨g, hg⟩ hgx
  obtain ⟨k₁, rfl⟩ := mem_lat.1 hg
  have hgx : D.M *ᵥ zv k₁ + x ∈ Dstar D := hgx
  rw [add_comm] at hgx
  have : x + D.M *ᵥ zv k + D.M *ᵥ zv (k₁ - k) ∈ Dstar D := by
    convert hgx using 1; rw [zv_sub, mulVec_sub]; abel
  have hk0 := h.dstar_unique hk this
  rw [sub_eq_zero] at hk0
  subst hk0; rfl

end MD.Good

end MishaAux

end RegularSampling.IM
