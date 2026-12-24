/-
  [IM] Appendix B (Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731): the geometry behind Theorem
  `MishaMagic`.

  We reorganize [IM]'s proof as a *partition* of the torus `ℝⁿ/𝓛` (`𝓛 = Mℤⁿ`), with no inclusion–exclusion.
  * A *base* for `J ⊆ [n]` is `t ∈ (−½, ½]ⁿ` supported on `J` (so `Mt ∈ B ∩ span{f_j : j ∈ J}`), with
    a sliding mass bound `Σ|t_j| ≤ (κζn + ζn − |J|)ρ` (in place of [IM]'s P2) and
    a sliding lower bound `|t_j| > θ_J` on `J` (in place of [IM]'s P3).
  * Its *fiber* is `Mt + U_J(r_J)`, with [IM]'s radius `r_J = ρ(1 − |J|/(2ζn))`.
  * `InJ J p`: `p` lies (mod `𝓛`) in the fiber of some base for `J`.
  * The **nesting lemma** (`nest`, [IM] Lemma `l:inter`): if a `J`-fiber meets a `K`-fiber, then the whole
    `J`-fiber lies in a `(J ∩ K)`-fiber.
  Hence every point has a unique *minimal type*, and the pieces `Piece J` of minimal type `J` are pairwise
  disjoint. This makes [IM]'s Lemma `l:manyU` and S-lemma (c, d) unnecessary.
-/
import RegularSampling.Analysis.IMProof.TileSum

namespace RegularSampling.IM

namespace MishaAux

open Finset Matrix

variable {n : ℕ}

/-- An integer vector as a real vector. -/
def zv (k : Fin n → ℤ) : Fin n → ℝ := fun j => (k j : ℝ)

/-- The data of Appendix B: the lattice matrix `M` and the constants `κ` (of `(M_property)`),
`μ ≥ max_i m_ii`, `ζ`, `ρ`. -/
structure MD (n : ℕ) where
  M : Matrix (Fin n) (Fin n) ℝ
  κ : ℝ
  μ : ℝ
  ζ : ℝ
  ρ : ℝ

/-- The standing assumptions of Appendix B, with explicit smallness conditions. -/
structure MD.Good (D : MD n) : Prop where
  mp : MProp D.κ D.M
  hκ : 1 ≤ D.κ
  hμ : ∀ i, D.M i i ≤ D.μ
  hμκ : D.μ ≤ D.κ
  hn : 0 < n
  hζ0 : 0 < D.ζ
  hζ : D.ζ ≤ 1 / (100 * D.κ ^ 4)
  hρ0 : 0 < D.ρ
  hρ : D.ρ ≤ 1 / (10 * D.κ)

/-! ### Scalar wrapping -/

/-- Wrapping a real number into `(−½, ½]`. -/
theorem wrap_scalar (τ : ℝ) :
    τ - (⌈τ - 1 / 2⌉ : ℝ) ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) ∧ |τ - (⌈τ - 1 / 2⌉ : ℝ)| ≤ |τ| ∧
      (⌈τ - 1 / 2⌉ = 0 ↔ τ ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) ∧
      (⌈τ - 1 / 2⌉ ≠ 0 → 1 - |τ| ≤ |τ - (⌈τ - 1 / 2⌉ : ℝ)|) := by
  have c1 := Int.le_ceil (τ - 1 / 2)
  have c2 := Int.ceil_lt_add_one (τ - 1 / 2)
  have hmem : τ - (⌈τ - 1 / 2⌉ : ℝ) ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith, by linarith⟩
  have hiff : ⌈τ - 1 / 2⌉ = 0 ↔ τ ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) := by
    constructor
    · intro h0; rw [h0] at c1 c2; push_cast at c1 c2; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  refine ⟨hmem, ?_, hiff, ?_⟩
  · by_cases h0 : ⌈τ - 1 / 2⌉ = 0
    · rw [h0]; simp
    · have hout : τ ∉ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) := fun hin => h0 (hiff.2 hin)
      have hτ : 1 / 2 ≤ |τ| := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hout
        rcases hout with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have := abs_le.2 ⟨hmem.1.le, hmem.2⟩
      linarith
  · intro h0
    have hk : (1 : ℝ) ≤ |(⌈τ - 1 / 2⌉ : ℝ)| := by
      have : (1 : ℤ) ≤ |⌈τ - 1 / 2⌉| := Int.one_le_abs h0
      exact_mod_cast this
    have := abs_sub_abs_le_abs_sub (⌈τ - 1 / 2⌉ : ℝ) τ
    rw [abs_sub_comm] at this
    linarith

namespace MD.Good

variable {D : MD n} (h : D.Good)
include h

/-! ### Basic estimates -/

theorem κpos : 0 < D.κ := by linarith [h.hκ]

theorem nR : (0 : ℝ) < n := by exact_mod_cast h.hn

theorem diag_pos (j : Fin n) : 0 < D.M j j := lt_of_lt_of_le (inv_pos.2 h.κpos) (h.mp.diag j).1

theorem diagInv_pos (j : Fin n) : 0 < D.M⁻¹ j j := lt_of_lt_of_le (inv_pos.2 h.κpos) (h.mp.diagInv j).1

theorem absdiag (j : Fin n) : |D.M j j| ≤ D.κ := by
  rw [abs_of_pos (h.diag_pos j)]; exact (h.mp.diag j).2

theorem absdiagInv (j : Fin n) : |D.M⁻¹ j j| ≤ D.κ := by
  rw [abs_of_pos (h.diagInv_pos j)]; exact (h.mp.diagInv j).2

theorem row (i : Fin n) : ∑ k, |D.M i k| ≤ 2 * D.κ := row_abs_sum_le h.κpos.le h.absdiag h.mp.off i

theorem rowInv (i : Fin n) : ∑ k, |D.M⁻¹ i k| ≤ 2 * D.κ :=
  row_abs_sum_le h.κpos.le h.absdiagInv h.mp.offInv i

theorem μpos : 0 < D.μ := lt_of_lt_of_le (h.diag_pos ⟨0, h.hn⟩) (h.hμ _)

theorem inv_mul : D.M⁻¹ * D.M = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h.mp.det_ne)

theorem mul_inv : D.M * D.M⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h.mp.det_ne)

theorem inv_mulVec (v : Fin n → ℝ) : D.M⁻¹ *ᵥ (D.M *ᵥ v) = v := by
  rw [mulVec_mulVec, h.inv_mul, one_mulVec]

theorem mulVec_inv (v : Fin n → ℝ) : D.M *ᵥ (D.M⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, h.mul_inv, one_mulVec]

/-- `|(Mv)_j − m_jj v_j| ≤ (κ/n)‖v‖₁`. -/
theorem near_diag (v : Fin n → ℝ) (j : Fin n) :
    |(D.M *ᵥ v) j - D.M j j * v j| ≤ D.κ / n * ∑ i, |v i| := by
  rw [mulVec_split]; simpa using off_sum_le h.κpos.le h.mp.off v j

theorem near_diagInv (v : Fin n → ℝ) (j : Fin n) :
    |(D.M⁻¹ *ᵥ v) j - D.M⁻¹ j j * v j| ≤ D.κ / n * ∑ i, |v i| := by
  rw [mulVec_split]; simpa using off_sum_le h.κpos.le h.mp.offInv v j

/-- `|v_j| ≤ κ(|(Mv)_j| + (κ/n)‖v‖₁)`. -/
theorem coord_le (v : Fin n → ℝ) (j : Fin n) :
    |v j| ≤ D.κ * (|(D.M *ᵥ v) j| + D.κ / n * ∑ i, |v i|) := by
  have h1 := h.near_diag v j
  have h2 : |D.M j j * v j| ≤ |(D.M *ᵥ v) j| + D.κ / n * ∑ i, |v i| := by
    have := abs_sub_abs_le_abs_sub (D.M j j * v j) ((D.M *ᵥ v) j)
    rw [abs_sub_comm] at h1; linarith
  have h3 : |v j| ≤ D.κ * |D.M j j * v j| := by
    rw [abs_mul, abs_of_pos (h.diag_pos j)]
    have hd := (h.mp.diag j).1
    have : D.κ⁻¹ * |v j| ≤ D.M j j * |v j| := mul_le_mul_of_nonneg_right hd (abs_nonneg _)
    have hk := h.κpos
    calc |v j| = D.κ * (D.κ⁻¹ * |v j|) := by field_simp
      _ ≤ D.κ * (D.M j j * |v j|) := mul_le_mul_of_nonneg_left this hk.le
  calc |v j| ≤ D.κ * |D.M j j * v j| := h3
    _ ≤ D.κ * (|(D.M *ᵥ v) j| + D.κ / n * ∑ i, |v i|) := mul_le_mul_of_nonneg_left h2 h.κpos.le

/-- For `v` supported on `J` and `j ∉ J`: `|(Mv)_j| ≤ (κ/n)‖v‖₁`. -/
theorem off_supp {J : Finset (Fin n)} {v : Fin n → ℝ} (hv : ∀ j, j ∉ J → v j = 0) {j : Fin n} (hj : j ∉ J) :
    |(D.M *ᵥ v) j| ≤ D.κ / n * ∑ i, |v i| := by
  have := h.near_diag v j
  rwa [hv j hj, mul_zero, sub_zero] at this

/-- `‖Mv‖_∞ ≤ 2κ‖v‖_∞`. -/
theorem mulVec_le {v : Fin n → ℝ} {c : ℝ} (hv : ∀ k, |v k| ≤ c) (j : Fin n) : |(D.M *ᵥ v) j| ≤ 2 * D.κ * c :=
  mulVec_inf_le h.row hv j

theorem mulVecInv_le {v : Fin n → ℝ} {c : ℝ} (hv : ∀ k, |v k| ≤ c) (j : Fin n) :
    |(D.M⁻¹ *ᵥ v) j| ≤ 2 * D.κ * c :=
  mulVec_inf_le h.rowInv hv j

/-! ### Numerical consequences of the smallness conditions -/

theorem κ2ζ : D.κ ^ 2 * D.ζ ≤ 1 / 100 := by
  have hk := h.hκ
  have h4 : D.κ ^ 2 ≤ D.κ ^ 4 := pow_le_pow_right₀ hk (by norm_num)
  have hz := h.hζ
  rw [le_div_iff₀ (by positivity)] at hz
  have : D.κ ^ 2 * D.ζ * 100 ≤ D.ζ * (100 * D.κ ^ 4) := by nlinarith [h.hζ0]
  linarith

theorem κ3ζ : D.κ ^ 3 * D.ζ ≤ 1 / 100 := by
  have hk := h.hκ
  have h4 : D.κ ^ 3 ≤ D.κ ^ 4 := pow_le_pow_right₀ hk (by norm_num)
  have hz := h.hζ
  rw [le_div_iff₀ (by positivity)] at hz
  have : D.κ ^ 3 * D.ζ * 100 ≤ D.ζ * (100 * D.κ ^ 4) := by nlinarith [h.hζ0]
  linarith

theorem κ4ζ : D.κ ^ 4 * D.ζ ≤ 1 / 100 := by
  have hz := h.hζ
  rw [le_div_iff₀ (by have := h.κpos; positivity)] at hz
  linarith

theorem κζ : D.κ * D.ζ ≤ 1 / 100 := by
  have hk := h.hκ
  have : D.κ ≤ D.κ ^ 2 := by nlinarith
  nlinarith [h.κ2ζ, h.hζ0]

theorem ζle : D.ζ ≤ 1 / 100 := by
  have hk := h.hκ
  nlinarith [h.κζ, h.hζ0]

theorem κρ : D.κ * D.ρ ≤ 1 / 10 := by
  have := h.hρ
  rw [le_div_iff₀ (by have := h.κpos; positivity)] at this
  linarith

/-- `|J| ≤ ζn` gives `|J|/n ≤ ζ`. -/
theorem card_div {J : Finset (Fin n)} (hJ : (J.card : ℝ) ≤ D.ζ * n) : (J.card : ℝ) / n ≤ D.ζ := by
  rw [div_le_iff₀ h.nR]; exact hJ

/-! ### Vectors supported on a small set -/

/-- **[IM] Lemma `l:Mtrans`** (the part used here): a vector `σ` supported on `J`, `|J| ≤ ζn`, has
`‖σ‖₁ ≤ 2κ Σ_{j ∈ J} |(Mσ)_j|`. -/
theorem l1_le_supp {J : Finset (Fin n)} (hJ : (J.card : ℝ) ≤ D.ζ * n) {σ : Fin n → ℝ}
    (hσ : ∀ j, j ∉ J → σ j = 0) : ∑ j, |σ j| ≤ 2 * D.κ * ∑ j ∈ J, |(D.M *ᵥ σ) j| := by
  set S := ∑ j, |σ j| with hS
  have hS' : S = ∑ j ∈ J, |σ j| := by
    rw [hS]; symm
    exact sum_subset (subset_univ _) fun j _ hj => by rw [hσ j hj, abs_zero]
  have hk := h.κpos
  have hb : ∑ j ∈ J, |σ j| ≤ ∑ j ∈ J, D.κ * (|(D.M *ᵥ σ) j| + D.κ / n * S) :=
    sum_le_sum fun j _ => h.coord_le σ j
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at hb
  have hc : (J.card : ℝ) * (D.κ / n * S) ≤ D.ζ * D.κ * S := by
    have hS0 : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
    have : (J.card : ℝ) * (D.κ / n * S) = (J.card / n) * (D.κ * S) := by field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_right (h.card_div hJ) (mul_nonneg hk.le hS0)
    linarith
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  have hkz : D.κ * (D.ζ * D.κ * S) ≤ S / 2 := by
    have : D.κ * (D.ζ * D.κ * S) = (D.κ ^ 2 * D.ζ) * S := by ring
    rw [this]; nlinarith [h.κ2ζ]
  have := mul_le_mul_of_nonneg_left hc hk.le
  nlinarith

/-- Uniqueness of the decomposition `p = Mt + u` (`t` supported on `J`, `u` vanishing on `J`). -/
theorem decomp_unique {J : Finset (Fin n)} (hJ : (J.card : ℝ) ≤ D.ζ * n) {t u t' u' : Fin n → ℝ}
    (ht : ∀ j, j ∉ J → t j = 0) (hu : ∀ j ∈ J, u j = 0) (ht' : ∀ j, j ∉ J → t' j = 0)
    (hu' : ∀ j ∈ J, u' j = 0) (heq : D.M *ᵥ t + u = D.M *ᵥ t' + u') : t = t' ∧ u = u' := by
  have hσ : ∀ j, j ∉ J → (t - t') j = 0 := fun j hj => by simp [ht j hj, ht' j hj]
  have hM : ∀ j ∈ J, (D.M *ᵥ (t - t')) j = 0 := fun j hj => by
    have := congrFun heq j
    simp only [Pi.add_apply, hu j hj, hu' j hj, add_zero] at this
    rw [mulVec_sub]; simp [this]
  have h1 := h.l1_le_supp hJ hσ
  have hz : ∑ j ∈ J, |(D.M *ᵥ (t - t')) j| = 0 := sum_eq_zero fun j hj => by rw [hM j hj, abs_zero]
  rw [hz, mul_zero] at h1
  have h0 : ∀ j, (t - t') j = 0 := fun j =>
    abs_eq_zero.1 (le_antisymm ((single_le_sum (fun i _ => abs_nonneg ((t - t') i)) (mem_univ j)).trans h1)
      (abs_nonneg _))
  have htt : t = t' := funext fun j => sub_eq_zero.1 (h0 j)
  refine ⟨htt, ?_⟩
  rw [htt] at heq; exact add_left_cancel heq

/-- **Decomposition** `p = Mt + u` with `t` supported on `J` and `u` vanishing on `J` (for `|J| ≤ ζn`). -/
theorem decomp {J : Finset (Fin n)} (hJ : (J.card : ℝ) ≤ D.ζ * n) (p : Fin n → ℝ) :
    ∃ t u : Fin n → ℝ, (∀ j, j ∉ J → t j = 0) ∧ (∀ j ∈ J, u j = 0) ∧ p = D.M *ᵥ t + u := by
  classical
  let P : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v j => if j ∈ J then v j else 0
      map_add' := fun v w => by funext j; by_cases hj : j ∈ J <;> simp [hj]
      map_smul' := fun c v => by funext j; by_cases hj : j ∈ J <;> simp [hj] }
  let f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := D.M.mulVecLin ∘ₗ P + (LinearMap.id - P)
  have hP1 : ∀ v j, j ∉ J → P v j = 0 := fun v j hj => by simp [P, hj]
  have hP2 : ∀ v, ∀ j ∈ J, (v - P v) j = 0 := fun v j hj => by simp [P, hj]
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have heq : D.M *ᵥ P v + (v - P v) = D.M *ᵥ (0 : Fin n → ℝ) + 0 := by
      rw [mulVec_zero, add_zero]; exact hv
    obtain ⟨h1, h2⟩ := h.decomp_unique hJ (hP1 v) (hP2 v) (fun _ _ => rfl) (fun _ _ => rfl) heq
    rw [h1] at h2
    funext j; have := congrFun h2 j; simpa using this
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.1 hinj) p
  exact ⟨P v, v - P v, hP1 v, hP2 v, hv.symm⟩

/-! ### The cell `B` and the wrap `τ_B` -/

theorem wrapB_mem (x : Fin n → ℝ) : wrapB D.M x ∈ cellB D.M := by
  intro j
  unfold wrapB
  rw [h.inv_mulVec]
  exact (wrap_scalar _).1

theorem wrapB_eq (x : Fin n → ℝ) :
    x = wrapB D.M x + D.M *ᵥ zv (fun j => ⌈(D.M⁻¹ *ᵥ x) j - 1 / 2⌉) := by
  unfold wrapB zv
  rw [← mulVec_add]
  have : ((fun j => (D.M⁻¹ *ᵥ x) j - ((⌈(D.M⁻¹ *ᵥ x) j - 1 / 2⌉ : ℤ) : ℝ)) +
      fun j => ((⌈(D.M⁻¹ *ᵥ x) j - 1 / 2⌉ : ℤ) : ℝ)) = D.M⁻¹ *ᵥ x := by
    funext j; simp
  rw [this, h.mulVec_inv]

/-- Two points of `B` congruent mod `𝓛` coincide. -/
theorem cell_unique {x : Fin n → ℝ} {k : Fin n → ℤ} (hx : x ∈ cellB D.M)
    (hxk : x + D.M *ᵥ zv k ∈ cellB D.M) : k = 0 := by
  funext j
  have h1 := hx j
  have h2 := hxk j
  rw [mulVec_add, h.inv_mulVec] at h2
  simp only [Pi.add_apply, zv, Set.mem_Ioc] at h1 h2
  have : ((k j : ℤ) : ℝ) < 1 := by linarith
  have : (-1 : ℝ) < ((k j : ℤ) : ℝ) := by linarith
  have a : k j < 1 := by exact_mod_cast (by linarith : ((k j : ℤ) : ℝ) < 1)
  have b : -1 < k j := by exact_mod_cast (by linarith : (-1 : ℝ) < ((k j : ℤ) : ℝ))
  simp only [Pi.zero_apply]; omega

theorem wrapB_of_mem {x : Fin n → ℝ} (hx : x ∈ cellB D.M) : wrapB D.M x = x := by
  have e := h.wrapB_eq x
  set k := fun j => ⌈(D.M⁻¹ *ᵥ x) j - 1 / 2⌉
  have : k = 0 := by
    have hw := h.wrapB_mem x
    have hx' : wrapB D.M x + D.M *ᵥ zv k ∈ cellB D.M := by rw [← e]; exact hx
    exact h.cell_unique hw hx'
  have hz : zv (0 : Fin n → ℤ) = 0 := by funext j; simp [zv]
  rw [this, hz, mulVec_zero, add_zero] at e
  exact e.symm

theorem wrapB_add (x : Fin n → ℝ) (k : Fin n → ℤ) : wrapB D.M (x + D.M *ᵥ zv k) = wrapB D.M x := by
  unfold wrapB
  congr 1
  funext j
  rw [mulVec_add, h.inv_mulVec]
  simp only [Pi.add_apply, zv]
  have : (D.M⁻¹ *ᵥ x) j + (k j : ℝ) - 1 / 2 = ((D.M⁻¹ *ᵥ x) j - 1 / 2) + ((k j : ℤ) : ℝ) := by ring
  rw [this, Int.ceil_add_intCast]; push_cast; ring

/-- Points of `B` are bounded: `|x_j| ≤ κ`. -/
theorem cell_bdd {x : Fin n → ℝ} (hx : x ∈ cellB D.M) (j : Fin n) : |x j| ≤ D.κ := by
  have e : x = D.M *ᵥ (D.M⁻¹ *ᵥ x) := (h.mulVec_inv x).symm
  rw [e]
  have := h.mulVec_le (c := 1 / 2) (v := D.M⁻¹ *ᵥ x) (fun k => abs_le.2 ⟨(hx k).1.le, (hx k).2⟩) j
  linarith

/-- `U_n(ρ) ⊆ B`. -/
theorem cube_sub_cell : Ucube n D.ρ ⊆ cellB D.M := by
  intro x hx j
  have h1 := h.mulVecInv_le hx j
  have h2 := h.κρ
  have := abs_le.1 (h1.trans (by linarith : 2 * D.κ * D.ρ ≤ 1 / 5))
  exact ⟨by linarith, by linarith⟩

end MD.Good

end MishaAux

end RegularSampling.IM
