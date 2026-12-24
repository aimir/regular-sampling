/-
  [IM] Appendix B (Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731): the pieces of minimal type.
  * `piece_disj`: pieces of different types are disjoint (from the nesting lemma).
  * `uniq`: within one type, the base and fiber offset are unique (and the lattice shift is 0)
    ([IM] Lemma `l:pi` (c)).
  * `cover`: every point of `B − B_abs` lies in a tube ([IM] S-lemma (a)).
  * `tile_of_base`: a base gives a tile of Theorem `MishaMagic` ([IM] Lemma `l:oneU` (c)).
-/
import RegularSampling.Analysis.IMProof.MishaNest

namespace RegularSampling.IM

namespace MishaAux

open Finset Matrix

variable {n : ℕ}

/-- A base whose point lies in no tube of a proper subset. -/
def Base' (D : MD n) (J : Finset (Fin n)) (t : Fin n → ℝ) : Prop :=
  IsBase D J t ∧ ∀ K, K ⊂ J → ¬ InJ D K (D.M *ᵥ t)

/-- The points of minimal type `J`. -/
def Piece (D : MD n) (J : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {p | InJ D J p ∧ ∀ K, K ⊂ J → ¬ InJ D K p}

/-- The fibers of the bases of minimal type `J` (a fundamental domain for `𝓛` acting on `Piece J`). -/
def Slab (D : MD n) (J : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {p | ∃ t, Base' D J t ∧ p - D.M *ᵥ t ∈ UJ J (rJ D J)}

theorem piece_add (D : MD n) (J : Finset (Fin n)) (p : Fin n → ℝ) (k : Fin n → ℤ) :
    p + D.M *ᵥ zv k ∈ Piece D J ↔ p ∈ Piece D J := by
  simp only [Piece, Set.mem_setOf_eq, InJ_add]

theorem InJ_sub (D : MD n) (J : Finset (Fin n)) (p : Fin n → ℝ) (k : Fin n → ℤ) :
    InJ D J (p - D.M *ᵥ zv k) ↔ InJ D J p := by
  have := InJ_add D J (p - D.M *ᵥ zv k) k
  rw [sub_add_cancel] at this; exact this.symm

theorem UJ_empty (r : ℝ) : UJ (∅ : Finset (Fin n)) r = Ucube n r := by
  ext x; simp [UJ, Ucube]

theorem rJ_empty (D : MD n) : rJ D ∅ = D.ρ := by simp [rJ]

/-- `InJ ∅ p` iff `p ∈ U_n(ρ) + 𝓛`. -/
theorem InJ_empty (D : MD n) (hρ : 0 ≤ D.ρ) (hκ : 0 ≤ D.κ) (hζ : 0 ≤ D.ζ) (p : Fin n → ℝ) :
    InJ D ∅ p ↔ ∃ k : Fin n → ℤ, p - D.M *ᵥ zv k ∈ Ucube n D.ρ := by
  constructor
  · rintro ⟨t, ht, k, hk⟩
    have : t = 0 := funext fun j => ht.supp j (notMem_empty j)
    rw [this, mulVec_zero, sub_zero, UJ_empty, rJ_empty] at hk
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    refine ⟨0, ⟨by simp; positivity, fun _ _ => rfl, fun j => ⟨by norm_num, by norm_num⟩, ?_,
      fun j hj => absurd hj (notMem_empty j)⟩, k, ?_⟩
    · simp only [Pi.zero_apply, abs_zero, sum_const_zero, massJ, card_empty, Nat.cast_zero, sub_zero]
      positivity
    · rw [mulVec_zero, sub_zero, UJ_empty, rJ_empty]; exact hk

namespace MD.Good

variable {D : MD n} (h : D.Good)
include h

/-- The fiber of a base meeting a `K`-tube lies in the `(J ∩ K)`-tube. -/
theorem nest_In {J K : Finset (Fin n)} {t u : Fin n → ℝ} (ht : IsBase D J t) (hu : u ∈ UJ J (rJ D J))
    (hK : InJ D K (D.M *ᵥ t + u)) {v : Fin n → ℝ} (hv : v ∈ UJ J (rJ D J)) :
    InJ D (J ∩ K) (D.M *ᵥ t + v) := by
  obtain ⟨t', ht', k, hk⟩ := hK
  obtain ⟨τ, hτ, k', hall⟩ := h.nest ht ht' hu hk (by abel)
  exact ⟨τ, hτ, k', hall v hv⟩

theorem zero_mem_UJ {J : Finset (Fin n)} (hJ : (J.card : ℝ) ≤ D.ζ * n) : (0 : Fin n → ℝ) ∈ UJ J (rJ D J) :=
  ⟨fun j => by simp; exact (h.rJ_pos hJ).le, fun j _ => rfl⟩

/-- **Pieces of different types are disjoint.** -/
theorem piece_disj {J K : Finset (Fin n)} {p : Fin n → ℝ} (hJ : p ∈ Piece D J) (hK : p ∈ Piece D K) : J = K := by
  have key : ∀ {J K : Finset (Fin n)}, p ∈ Piece D J → p ∈ Piece D K → J ⊆ K := by
    intro J K hJ hK
    obtain ⟨t, ht, k, hu⟩ := hJ.1
    have e : D.M *ᵥ t + (p - D.M *ᵥ t - D.M *ᵥ zv k) = p - D.M *ᵥ zv k := by abel
    have hK' : InJ D K (D.M *ᵥ t + (p - D.M *ᵥ t - D.M *ᵥ zv k)) := by
      rw [e, InJ_sub]; exact hK.1
    have h1 := h.nest_In ht hu hK' hu
    rw [e, InJ_sub] at h1
    by_contra hsub
    have hss : J ∩ K ⊂ J := ⟨inter_subset_left, fun hc => hsub (fun x hx => mem_of_mem_inter_right (hc hx))⟩
    exact hJ.2 _ hss h1
  exact Subset.antisymm (key hJ hK) (key hK hJ)

/-- **Uniqueness within one type** ([IM] Lemma `l:pi` (c)). -/
theorem uniq {J : Finset (Fin n)} {t t' u u' : Fin n → ℝ} {k : Fin n → ℤ} (ht : IsBase D J t)
    (ht' : IsBase D J t') (hu : u ∈ UJ J (rJ D J)) (hu' : u' ∈ UJ J (rJ D J))
    (heq : D.M *ᵥ t + u = D.M *ᵥ t' + u' + D.M *ᵥ zv k) : k = 0 ∧ t = t' ∧ u = u' := by
  have huI : ∀ j, |u j| ≤ D.ρ := fun j => (hu.1 j).trans (h.rJ_le J)
  have huI' : ∀ j, |u' j| ≤ D.ρ := fun j => (hu'.1 j).trans (h.rJ_le J)
  obtain ⟨hk0, -, -⟩ := h.step1 ht.supp ht'.supp (base_abs ht) (base_abs ht') huI huI' heq
  rw [inter_self] at hk0
  set σ := t - t' - zv k with hσ
  have hσ0 : ∀ j, j ∉ J → σ j = 0 := fun j hj => by
    simp [hσ, ht.supp j hj, ht'.supp j hj, zv, hk0 j hj]
  have hkey : D.M *ᵥ σ + u = D.M *ᵥ 0 + u' := by
    rw [mulVec_zero, zero_add]; simp only [hσ, mulVec_sub]
    linear_combination heq
  obtain ⟨hσz, huu⟩ := h.decomp_unique ht.card hσ0 hu.2 (fun _ _ => rfl) hu'.2 hkey
  have hk : k = 0 := by
    funext j
    have e := congrFun hσz j
    simp only [hσ, Pi.sub_apply, zv] at e
    have h1 := ht.cell j
    have h2 := ht'.cell j
    apply int_eq_zero_of_abs_lt
    rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨hk, ?_, huu⟩
  funext j
  have e := congrFun hσz j
  simp only [hσ, Pi.sub_apply, Pi.zero_apply, zv, hk, Pi.zero_apply, Int.cast_zero, sub_zero] at e
  linarith

/-- Slabs lie in their pieces. -/
theorem slab_sub_piece (J : Finset (Fin n)) : Slab D J ⊆ Piece D J := by
  rintro p ⟨t, ⟨ht, hmin⟩, hu⟩
  refine ⟨⟨t, ht, 0, by rwa [zv_zero, mulVec_zero, sub_zero]⟩, fun K hK hIn => ?_⟩
  have e : D.M *ᵥ t + (p - D.M *ᵥ t) = p := by abel
  rw [← e] at hIn
  have := h.nest_In ht hu hIn (h.zero_mem_UJ ht.card)
  rw [add_zero, inter_eq_right.2 hK.1] at this
  exact hmin K hK this

/-- Every point of a piece is congruent to a point of its slab. -/
theorem piece_slab {J : Finset (Fin n)} {p : Fin n → ℝ} (hp : p ∈ Piece D J) :
    ∃ k : Fin n → ℤ, p - D.M *ᵥ zv k ∈ Slab D J := by
  obtain ⟨t, ht, k, hu⟩ := hp.1
  refine ⟨k, t, ⟨ht, fun K hK hIn => ?_⟩, by rwa [sub_right_comm]⟩
  have hu' : p - D.M *ᵥ zv k - D.M *ᵥ t ∈ UJ J (rJ D J) := by rwa [sub_right_comm]
  have h0 : InJ D K (D.M *ᵥ t + 0) := by rwa [add_zero]
  have := h.nest_In ht (h.zero_mem_UJ ht.card) h0 hu'
  rw [inter_eq_right.2 hK.1, show D.M *ᵥ t + (p - D.M *ᵥ zv k - D.M *ᵥ t) = p - D.M *ᵥ zv k by abel,
    InJ_sub] at this
  exact hp.2 K hK this

/-- Points of `U_n(ρ) + 𝓛` are in no piece of nonempty type. -/
theorem not_piece_of_cube {J : Finset (Fin n)} (hJ : J.Nonempty) {p : Fin n → ℝ} {k : Fin n → ℤ}
    (hp : p - D.M *ᵥ zv k ∈ Ucube n D.ρ) : p ∉ Piece D J := fun hP =>
  hP.2 ∅ (Finset.empty_ssubset.2 hJ) ((InJ_empty D h.hρ0.le h.κpos.le h.hζ0.le p).2 ⟨k, hp⟩)

/-- **Coverage** ([IM] S-lemma (a)): a point `y ∈ B` with `Σ_{|y_j| > ρ/3} |y_j| ≤ ζnρ/3` lies in the tube of
`J(y) = {j : |y_j| > ρ/3}`. -/
theorem cover {y : Fin n → ℝ} (hy : y ∈ cellB D.M)
    (hφ : ∑ j, (if D.ρ / 3 < |y j| then |y j| else 0) ≤ D.ζ * n * D.ρ / 3) :
    InJ D (univ.filter fun j => D.ρ / 3 < |y j|) y := by
  set J := univ.filter fun j => D.ρ / 3 < |y j| with hJdef
  have hk := h.κpos
  have hn := h.nR
  have hr := h.hρ0
  have hz := h.hζ0
  have hφJ : ∑ j ∈ J, |y j| ≤ D.ζ * n * D.ρ / 3 := by rw [hJdef, sum_filter]; exact hφ
  have hJc : (J.card : ℝ) ≤ D.ζ * n := by
    have h1 : (J.card : ℝ) * (D.ρ / 3) ≤ ∑ j ∈ J, |y j| := by
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun j hj => (mem_filter.1 hj).2.le
    have h2 : (J.card : ℝ) * (D.ρ / 3) ≤ (D.ζ * n) * (D.ρ / 3) := by linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  obtain ⟨t, u, ht, hu, hyd⟩ := h.decomp hJc y
  have hMt : ∀ j ∈ J, (D.M *ᵥ t) j = y j := fun j hj => by
    have := congrFun hyd j; simp only [Pi.add_apply, hu j hj, add_zero] at this; exact this.symm
  have ht1 : ∑ j, |t j| ≤ 2 * D.κ * (D.ζ * n * D.ρ / 3) := by
    have := h.l1_le_supp hJc ht
    have e : ∑ j ∈ J, |(D.M *ᵥ t) j| = ∑ j ∈ J, |y j| := sum_congr rfl fun j hj => by rw [hMt j hj]
    rw [e] at this
    exact this.trans (mul_le_mul_of_nonneg_left hφJ (by positivity))
  have hκ2 := h.κ2ζ
  have hoff : ∀ j, j ∉ J → |(D.M *ᵥ t) j| ≤ D.ρ / 150 := fun j hj => by
    have h1 := h.off_supp ht hj
    have h2 : D.κ / n * ∑ i, |t i| ≤ D.κ / n * (2 * D.κ * (D.ζ * n * D.ρ / 3)) :=
      mul_le_mul_of_nonneg_left ht1 (by positivity)
    have e : D.κ / n * (2 * D.κ * (D.ζ * n * D.ρ / 3)) = 2 / 3 * (D.κ ^ 2 * D.ζ) * D.ρ := by
      field_simp
    nlinarith
  have huI : ∀ j, |u j| ≤ D.ρ / 2 := fun j => by
    by_cases hj : j ∈ J
    · rw [hu j hj, abs_zero]; positivity
    · have hyj : |y j| ≤ D.ρ / 3 := by
        have : ¬ (D.ρ / 3 < |y j|) := fun hc => hj (mem_filter.2 ⟨mem_univ _, hc⟩)
        linarith [not_lt.1 this]
      have e : u j = y j - (D.M *ᵥ t) j := by
        have := congrFun hyd j; simp only [Pi.add_apply] at this; linarith
      rw [e]
      have := abs_sub (y j) ((D.M *ᵥ t) j)
      linarith [hoff j hj]
  have huUJ : u ∈ UJ J (rJ D J) := ⟨fun j => (huI j).trans (h.rJ_ge hJc), hu⟩
  -- `t` is close to `s = M⁻¹y ∈ (−½, ½]ⁿ` on `J`
  have hts : ∀ j ∈ J, |t j| ≤ 1 / 2 + D.κ * D.ρ / 2 := fun j hj => by
    have e : D.M⁻¹ *ᵥ y = t + D.M⁻¹ *ᵥ u := by rw [hyd, mulVec_add, h.inv_mulVec]
    have h1 := h.near_diagInv u j
    rw [hu j hj, mul_zero, sub_zero] at h1
    have hu1 : ∑ i, |u i| ≤ n * (D.ρ / 2) := by
      calc ∑ i, |u i| ≤ ∑ _i : Fin n, D.ρ / 2 := sum_le_sum fun i _ => huI i
        _ = n * (D.ρ / 2) := by simp
    have h2 : D.κ / n * ∑ i, |u i| ≤ D.κ * D.ρ / 2 := by
      calc D.κ / n * ∑ i, |u i| ≤ D.κ / n * (n * (D.ρ / 2)) := mul_le_mul_of_nonneg_left hu1 (by positivity)
        _ = D.κ * D.ρ / 2 := by field_simp
    have hs := hy j
    rw [e] at hs
    simp only [Pi.add_apply, Set.mem_Ioc] at hs
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2]
  -- wrap
  set k' : Fin n → ℤ := fun j => ⌈t j - 1 / 2⌉ with hk'
  set τ : Fin n → ℝ := t - zv k' with hτ
  have hτj : ∀ j, τ j = t j - (⌈t j - 1 / 2⌉ : ℝ) := fun j => by simp [hτ, zv, hk']
  have hθ := h.thJ_le hJc
  have hθ' := h.thJ_le' hJc
  have hμ := h.μpos
  refine ⟨τ, ⟨hJc, fun j hj => ?_, fun j => ?_, ?_, fun j hj => ?_⟩, k', ?_⟩
  · rw [hτj, ht j hj, (wrap_scalar 0).2.2.1.2 ⟨by norm_num, by norm_num⟩]; simp
  · rw [hτj]; exact (wrap_scalar _).1
  · calc ∑ j, |τ j| ≤ ∑ j, |t j| := sum_le_sum fun j _ => by rw [hτj]; exact (wrap_scalar _).2.1
      _ ≤ 2 * D.κ * (D.ζ * n * D.ρ / 3) := ht1
      _ ≤ massJ D J := by
        unfold massJ
        have : 0 ≤ (D.ζ * n - J.card) * D.ρ := mul_nonneg (by linarith) hr.le
        nlinarith [mul_pos (mul_pos hk hz) (mul_pos hn hr)]
  · rw [hτj]
    by_cases hk0 : ⌈t j - 1 / 2⌉ = 0
    · rw [hk0, Int.cast_zero, sub_zero]
      have h1 := h.near_diag t j
      have h2 : D.κ / n * ∑ i, |t i| ≤ D.ρ / 150 := by
        have : D.κ / n * ∑ i, |t i| ≤ D.κ / n * (2 * D.κ * (D.ζ * n * D.ρ / 3)) :=
          mul_le_mul_of_nonneg_left ht1 (by positivity)
        have e : D.κ / n * (2 * D.κ * (D.ζ * n * D.ρ / 3)) = 2 / 3 * (D.κ ^ 2 * D.ζ) * D.ρ := by
          field_simp
        nlinarith
      have hyj : D.ρ / 3 < |y j| := (mem_filter.1 hj).2
      rw [← hMt j hj] at hyj
      have h3 : |D.M j j * t j| ≤ D.μ * |t j| := by
        rw [abs_mul, abs_of_pos (h.diag_pos j)]
        exact mul_le_mul_of_nonneg_right (h.hμ j) (abs_nonneg _)
      have h4 : D.ρ / 4 < D.μ * |t j| := by
        have := abs_sub_abs_le_abs_sub ((D.M *ᵥ t) j) (D.M j j * t j)
        linarith
      have h5 : D.ρ / (4 * D.μ) < |t j| := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    · have h1 := (wrap_scalar (t j)).2.2.2 hk0
      have h2 := hts j hj
      have h3 := h.κρ
      linarith
  · have e : y - D.M *ᵥ τ - D.M *ᵥ zv k' = u := by
      rw [sub_sub, ← mulVec_add, show τ + zv k' = t by simp [hτ], hyd]; abel
    rw [e]; exact huUJ

/-! ### Tiles from bases ([IM] Lemma `l:oneU` (c)) -/

/-- Off `J`, the point of a base is within `ρ/50` of `0`. -/
theorem base_off' {J : Finset (Fin n)} {t : Fin n → ℝ} (ht : IsBase D J t) {j : Fin n} (hj : j ∉ J) :
    |(D.M *ᵥ t) j| ≤ D.ρ / 50 := by
  have h1 := h.base_off ht hj
  have h2 := h.κ2ζ
  have hr := h.hρ0
  nlinarith

theorem tile_cuboid {J : Finset (Fin n)} {t : Fin n → ℝ} (ht : IsBase D J t) {j : Fin n} (hj : j ∉ J) :
    -(4 / 3 * D.ρ) ≤ (D.M *ᵥ t) j - rJ D J ∧ (D.M *ᵥ t) j - rJ D J ≤ -(D.ρ / 3) ∧
      D.ρ / 3 ≤ (D.M *ᵥ t) j + rJ D J ∧ (D.M *ᵥ t) j + rJ D J ≤ 4 / 3 * D.ρ := by
  have h1 := abs_le.1 (h.base_off' ht hj)
  have h2 := h.rJ_ge ht.card
  have h3 := h.rJ_le J
  have hr := h.hρ0
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem tile_near {J : Finset (Fin n)} {t : Fin n → ℝ} (ht : IsBase D J t) :
    ∃ x ∈ cellB D.M, ∀ j, |(if j ∈ J then (D.M *ᵥ t) j else 0) - x j| ≤ D.ρ / 3 := by
  refine ⟨D.M *ᵥ t, h.base_cell ht, fun j => ?_⟩
  split_ifs with hj
  · simp; have := h.hρ0; positivity
  · rw [zero_sub, abs_neg]
    have := h.base_off' ht hj
    have := h.hρ0
    linarith

theorem tile_big {J : Finset (Fin n)} {t : Fin n → ℝ} (ht : IsBase D J t) {j : Fin n} (hj : j ∈ J) :
    D.ρ * D.M j j / (9 * D.μ) < |(D.M *ᵥ t) j| := by
  have hk := h.κpos
  have hn := h.nR
  have hr := h.hρ0
  have hz := h.hζ0
  have hμ := h.μpos
  have hd := h.diag_pos j
  have h1 := h.near_diag t j
  have h2 : D.κ / n * ∑ i, |t i| ≤ 2 * D.κ ^ 2 * D.ζ * D.ρ := by
    calc D.κ / n * ∑ i, |t i| ≤ D.κ / n * (2 * D.κ * D.ζ * n * D.ρ) :=
          mul_le_mul_of_nonneg_left (h.base_l1 ht) (by positivity)
      _ = 2 * D.κ ^ 2 * D.ζ * D.ρ := by field_simp
  have hθ : D.ρ / (6 * D.μ) ≤ thJ D J := by
    unfold thJ
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 0 ≤ (J.card : ℝ) / (2 * D.ζ * n) := by positivity
    nlinarith
  have hbig := ht.big j hj
  have h3 : D.M j j * (D.ρ / (6 * D.μ)) < |D.M j j * t j| := by
    rw [abs_mul, abs_of_pos hd]
    exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hθ hbig) hd
  have h4 : |D.M j j * t j| ≤ |(D.M *ᵥ t) j| + 2 * D.κ ^ 2 * D.ζ * D.ρ := by
    have := abs_sub_abs_le_abs_sub (D.M j j * t j) ((D.M *ᵥ t) j)
    rw [abs_sub_comm] at h1
    linarith
  -- `m_jj ρ/(18μ) ≥ ρ/(18κ²) > 2κ²ζρ`
  have h5 : D.ρ / (18 * D.κ ^ 2) ≤ D.M j j * D.ρ / (18 * D.μ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmd := (h.mp.diag j).1
    have hμκ := h.hμκ
    have : 1 ≤ D.M j j * D.κ := by
      have := mul_le_mul_of_nonneg_right hmd hk.le
      rwa [inv_mul_cancel₀ hk.ne'] at this
    have : D.μ ≤ D.M j j * D.κ ^ 2 := by nlinarith
    nlinarith
  have h6 : 2 * D.κ ^ 2 * D.ζ * D.ρ < D.ρ / (18 * D.κ ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    have := h.κ4ζ
    have e : 2 * D.κ ^ 2 * D.ζ * D.ρ * (18 * D.κ ^ 2) = 36 * (D.κ ^ 4 * D.ζ) * D.ρ := by ring
    rw [e]; nlinarith
  have e1 : D.M j j * (D.ρ / (6 * D.μ)) = D.ρ * D.M j j / (9 * D.μ) + D.M j j * D.ρ / (18 * D.μ) := by
    field_simp; ring
  linarith

end MD.Good

end MishaAux

end RegularSampling.IM
