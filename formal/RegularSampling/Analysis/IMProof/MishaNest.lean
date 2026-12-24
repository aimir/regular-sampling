/-
  [IM] Appendix B (Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731): bases, fibers, tubes, and
  the nesting lemma ([IM] Lemma `l:inter`, with the sliding conditions of `MishaGeom.lean`).
-/
import RegularSampling.Analysis.IMProof.MishaGeom

namespace RegularSampling.IM

namespace MishaAux

open Finset Matrix

variable {n : ℕ}

/-- The fiber radius `r_J = ρ(1 − |J|/(2ζn))`. -/
noncomputable def rJ (D : MD n) (J : Finset (Fin n)) : ℝ := D.ρ * (1 - J.card / (2 * D.ζ * n))

/-- The lower bound `θ_J = ρ(1 + |J|/(2ζn))/(6μ)` for the coefficients of a base on `J` ([IM]'s `ρ_J^−`). -/
noncomputable def thJ (D : MD n) (J : Finset (Fin n)) : ℝ := D.ρ * (1 + J.card / (2 * D.ζ * n)) / (6 * D.μ)

/-- The sliding mass bound `(κζn + ζn − |J|)ρ` (in place of [IM]'s P2). -/
noncomputable def massJ (D : MD n) (J : Finset (Fin n)) : ℝ := (D.κ * D.ζ * n + (D.ζ * n - J.card)) * D.ρ

/-- A *base* for `J`: coefficients `t ∈ (−½, ½]ⁿ` supported on `J`, of small total mass, and not small on `J`.
Its point is `Mt ∈ B ∩ span{f_j : j ∈ J}` and its fiber is `Mt + U_J(r_J)`. -/
structure IsBase (D : MD n) (J : Finset (Fin n)) (t : Fin n → ℝ) : Prop where
  card : (J.card : ℝ) ≤ D.ζ * n
  supp : ∀ j, j ∉ J → t j = 0
  cell : ∀ j, t j ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)
  mass : ∑ j, |t j| ≤ massJ D J
  big : ∀ j ∈ J, thJ D J < |t j|

/-- `p` lies, modulo `𝓛`, in the fiber of a base for `J`. -/
def InJ (D : MD n) (J : Finset (Fin n)) (p : Fin n → ℝ) : Prop :=
  ∃ t, IsBase D J t ∧ ∃ k : Fin n → ℤ, p - D.M *ᵥ t - D.M *ᵥ zv k ∈ UJ J (rJ D J)

theorem zv_add (k k' : Fin n → ℤ) : zv (k + k') = zv k + zv k' := by funext j; simp [zv]

theorem zv_zero : zv (0 : Fin n → ℤ) = 0 := by funext j; simp [zv]

theorem zv_sub (k k' : Fin n → ℤ) : zv (k - k') = zv k - zv k' := by funext j; simp [zv]

/-- `InJ` is `𝓛`-invariant. -/
theorem InJ_add (D : MD n) (J : Finset (Fin n)) (p : Fin n → ℝ) (k : Fin n → ℤ) :
    InJ D J (p + D.M *ᵥ zv k) ↔ InJ D J p := by
  constructor
  · rintro ⟨t, ht, k', hk'⟩
    refine ⟨t, ht, k' - k, ?_⟩
    have : p - D.M *ᵥ t - D.M *ᵥ zv (k' - k) = p + D.M *ᵥ zv k - D.M *ᵥ t - D.M *ᵥ zv k' := by
      rw [zv_sub, mulVec_sub]; abel
    rwa [this]
  · rintro ⟨t, ht, k', hk'⟩
    refine ⟨t, ht, k' + k, ?_⟩
    have : p + D.M *ᵥ zv k - D.M *ᵥ t - D.M *ᵥ zv (k' + k) = p - D.M *ᵥ t - D.M *ᵥ zv k' := by
      rw [zv_add, mulVec_add]; abel
    rwa [this]

theorem int_eq_zero_of_abs_lt {z : ℤ} (hz : |(z : ℝ)| < 1) : z = 0 := by
  have := abs_lt.1 hz
  have a : z < 1 := by exact_mod_cast this.2
  have b : -1 < z := by exact_mod_cast this.1
  omega

namespace MD.Good

variable {D : MD n} (h : D.Good)
include h

/-! ### The radii -/

theorem rJ_ge {J : Finset (Fin n)} (hJ : (J.card : ℝ) ≤ D.ζ * n) : D.ρ / 2 ≤ rJ D J := by
  unfold rJ
  have hz := h.hζ0
  have hn := h.nR
  have : (J.card : ℝ) / (2 * D.ζ * n) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have := h.hρ0
  nlinarith

theorem rJ_le (J : Finset (Fin n)) : rJ D J ≤ D.ρ := by
  unfold rJ
  have : 0 ≤ (J.card : ℝ) / (2 * D.ζ * n) := by have := h.hζ0; have := h.nR; positivity
  have := h.hρ0
  nlinarith

theorem rJ_pos {J : Finset (Fin n)} (hJ : (J.card : ℝ) ≤ D.ζ * n) : 0 < rJ D J :=
  lt_of_lt_of_le (by linarith [h.hρ0]) (h.rJ_ge hJ)

/-- `r_I = r_J + ρ(|J| − |I|)/(2ζn)`. -/
theorem rJ_diff (I J : Finset (Fin n)) :
    rJ D I = rJ D J + D.ρ * ((J.card : ℝ) - I.card) / (2 * D.ζ * n) := by
  unfold rJ
  have := h.hζ0.ne'
  have := h.nR.ne'
  field_simp
  ring

theorem thJ_pos (J : Finset (Fin n)) : 0 < thJ D J := by
  unfold thJ
  have := h.hζ0; have := h.nR; have := h.μpos; have := h.hρ0
  positivity

theorem thJ_le {J : Finset (Fin n)} (hJ : (J.card : ℝ) ≤ D.ζ * n) : thJ D J ≤ D.ρ / (4 * D.μ) := by
  unfold thJ
  have hz := h.hζ0
  have hn := h.nR
  have hμ := h.μpos
  have : (J.card : ℝ) / (2 * D.ζ * n) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := h.hρ0
  calc D.ρ * (1 + (J.card : ℝ) / (2 * D.ζ * n)) * (4 * D.μ)
      = (D.ρ * D.μ) * ((1 + (J.card : ℝ) / (2 * D.ζ * n)) * 4) := by ring
    _ ≤ (D.ρ * D.μ) * 6 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = D.ρ * (6 * D.μ) := by ring

/-- `θ_J = θ_I + ρ(|J| − |I|)/(12ζnμ)`. -/
theorem thJ_diff (I J : Finset (Fin n)) :
    thJ D J = thJ D I + D.ρ * ((J.card : ℝ) - I.card) / (12 * D.ζ * n * D.μ) := by
  unfold thJ
  have := h.hζ0.ne'
  have := h.nR.ne'
  have := h.μpos.ne'
  field_simp
  ring

theorem massJ_le {J : Finset (Fin n)} : massJ D J ≤ 2 * D.κ * D.ζ * n * D.ρ := by
  unfold massJ
  have hk := h.hκ; have hz := h.hζ0; have hn := h.nR; have hr := h.hρ0
  have hc : (0 : ℝ) ≤ J.card := by positivity
  have h1 : D.κ * D.ζ * n + (D.ζ * n - J.card) ≤ 2 * D.κ * D.ζ * n := by
    nlinarith [mul_nonneg (sub_nonneg.2 hk) (mul_pos hz hn).le]
  calc (D.κ * D.ζ * n + (D.ζ * n - J.card)) * D.ρ ≤ (2 * D.κ * D.ζ * n) * D.ρ :=
        mul_le_mul_of_nonneg_right h1 hr.le
    _ = 2 * D.κ * D.ζ * n * D.ρ := by ring

omit h in
theorem massJ_diff (I J : Finset (Fin n)) : massJ D I = massJ D J + ((J.card : ℝ) - I.card) * D.ρ := by
  unfold massJ; ring

/-! ### Consequences for a base -/

omit h in
theorem base_abs {J : Finset (Fin n)} {t : Fin n → ℝ} (ht : IsBase D J t) (j : Fin n) : |t j| ≤ 1 / 2 :=
  abs_le.2 ⟨(ht.cell j).1.le, (ht.cell j).2⟩

theorem base_l1 {J : Finset (Fin n)} {t : Fin n → ℝ} (ht : IsBase D J t) :
    ∑ j, |t j| ≤ 2 * D.κ * D.ζ * n * D.ρ :=
  ht.mass.trans h.massJ_le

/-- Off `J`, the point of a base is small: `|(Mt)_j| ≤ 2κ²ζρ`. -/
theorem base_off {J : Finset (Fin n)} {t : Fin n → ℝ} (ht : IsBase D J t) {j : Fin n} (hj : j ∉ J) :
    |(D.M *ᵥ t) j| ≤ 2 * D.κ ^ 2 * D.ζ * D.ρ := by
  have h1 := h.off_supp ht.supp hj
  have h2 := h.base_l1 ht
  have hk := h.κpos
  have hn := h.nR
  calc |(D.M *ᵥ t) j| ≤ D.κ / n * ∑ i, |t i| := h1
    _ ≤ D.κ / n * (2 * D.κ * D.ζ * n * D.ρ) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * D.κ ^ 2 * D.ζ * D.ρ := by field_simp

/-- The point of a base lies in `B`. -/
theorem base_cell {J : Finset (Fin n)} {t : Fin n → ℝ} (ht : IsBase D J t) : D.M *ᵥ t ∈ cellB D.M := by
  intro j; rw [h.inv_mulVec]; exact ht.cell j

/-! ### The lattice step ([IM] Lemma `l:pi`) -/

/-- If `Mt + u = Mt' + u' + Mk` with `t` on `J`, `t'` on `K`, `‖t‖_∞, ‖t'‖_∞ ≤ ½` and `‖u‖_∞, ‖u'‖_∞ ≤ ρ`,
then `k` is supported on `J ∩ K`, and `|t_j| ≤ 4κρ` on `J − K` (and `|t'_j| ≤ 4κρ` on `K − J`). -/
theorem step1 {J K : Finset (Fin n)} {t t' u u' : Fin n → ℝ} {k : Fin n → ℤ}
    (ht : ∀ j, j ∉ J → t j = 0) (ht' : ∀ j, j ∉ K → t' j = 0) (htc : ∀ j, |t j| ≤ 1 / 2)
    (htc' : ∀ j, |t' j| ≤ 1 / 2) (hu : ∀ j, |u j| ≤ D.ρ) (hu' : ∀ j, |u' j| ≤ D.ρ)
    (heq : D.M *ᵥ t + u = D.M *ᵥ t' + u' + D.M *ᵥ zv k) :
    (∀ j, j ∉ J ∩ K → k j = 0) ∧ (∀ j ∈ J, j ∉ K → |t j| ≤ 4 * D.κ * D.ρ) ∧
      (∀ j ∈ K, j ∉ J → |t' j| ≤ 4 * D.κ * D.ρ) := by
  have hN : ∀ j, (k j : ℝ) = t j - t' j + (D.M⁻¹ *ᵥ (u - u')) j := by
    intro j
    have := congrArg (fun x => (D.M⁻¹ *ᵥ x) j) heq
    simp only [mulVec_add, h.inv_mulVec, Pi.add_apply] at this
    rw [mulVec_sub]; simp only [Pi.sub_apply, zv] at this ⊢
    linarith
  have hNb : ∀ j, |(D.M⁻¹ *ᵥ (u - u')) j| ≤ 4 * D.κ * D.ρ := by
    intro j
    have := h.mulVecInv_le (c := 2 * D.ρ) (v := u - u')
      (fun i => by simp only [Pi.sub_apply]; exact (abs_sub _ _).trans (by linarith [hu i, hu' i])) j
    linarith
  have hκρ := h.κρ
  refine ⟨fun j hj => ?_, fun j hj hjK => ?_, fun j hj hjJ => ?_⟩
  · rw [mem_inter, not_and_or] at hj
    apply int_eq_zero_of_abs_lt
    rw [hN j]
    rcases hj with hj | hj
    · rw [ht j hj, zero_sub]
      have := htc' j; have := hNb j
      calc |-t' j + (D.M⁻¹ *ᵥ (u - u')) j| ≤ |t' j| + |(D.M⁻¹ *ᵥ (u - u')) j| := by
            have := abs_add_le (-t' j) ((D.M⁻¹ *ᵥ (u - u')) j); rwa [abs_neg] at this
        _ < 1 := by linarith
    · rw [ht' j hj, sub_zero]
      have := htc j; have := hNb j
      calc |t j + (D.M⁻¹ *ᵥ (u - u')) j| ≤ |t j| + |(D.M⁻¹ *ᵥ (u - u')) j| := abs_add_le _ _
        _ < 1 := by linarith
  · have hk : k j = 0 := by
      apply int_eq_zero_of_abs_lt
      rw [hN j, ht' j hjK, sub_zero]
      have := htc j; have := hNb j
      calc |t j + (D.M⁻¹ *ᵥ (u - u')) j| ≤ |t j| + |(D.M⁻¹ *ᵥ (u - u')) j| := abs_add_le _ _
        _ < 1 := by linarith
    have e := hN j
    rw [hk, ht' j hjK] at e
    push_cast at e
    have : t j = -(D.M⁻¹ *ᵥ (u - u')) j := by linarith
    rw [this, abs_neg]; exact hNb j
  · have hk : k j = 0 := by
      apply int_eq_zero_of_abs_lt
      rw [hN j, ht j hjJ, zero_sub]
      have := htc' j; have := hNb j
      calc |-t' j + (D.M⁻¹ *ᵥ (u - u')) j| ≤ |t' j| + |(D.M⁻¹ *ᵥ (u - u')) j| := by
            have := abs_add_le (-t' j) ((D.M⁻¹ *ᵥ (u - u')) j); rwa [abs_neg] at this
        _ < 1 := by linarith
    have e := hN j
    rw [hk, ht j hjJ] at e
    push_cast at e
    have : t' j = (D.M⁻¹ *ᵥ (u - u')) j := by linarith
    rw [this]; exact hNb j

theorem μ_ge : D.κ⁻¹ ≤ D.μ := ((h.mp.diag ⟨0, h.hn⟩).1).trans (h.hμ _)

theorem inv_μ_le : 1 / D.μ ≤ D.κ := by
  rw [div_le_iff₀ h.μpos]
  have := h.μ_ge
  have hk := h.κpos
  calc (1 : ℝ) = D.κ * D.κ⁻¹ := by field_simp
    _ ≤ D.κ * D.μ := mul_le_mul_of_nonneg_left this hk.le

/-- `θ_J ≤ κρ/4`. -/
theorem thJ_le' {J : Finset (Fin n)} (hJ : (J.card : ℝ) ≤ D.ζ * n) : thJ D J ≤ D.κ * D.ρ / 4 := by
  have h1 := h.thJ_le hJ
  have h2 := h.inv_μ_le
  have hr := h.hρ0
  have : D.ρ / (4 * D.μ) = D.ρ / 4 * (1 / D.μ) := by field_simp
  rw [this] at h1
  nlinarith

/-! ### Peeling off `J − K` -/

/-- **Peeling off `J − K`** (the computation in [IM] Lemma `l:inter`): if `t` is supported on `J`, `|J| ≤ ζn`,
with `|t_j| ≤ 4κρ` on `J − K`, then the part `a = t·1_{J − K}` decomposes as `Ma = Ms + w` with `s` supported on
`J ∩ K`, `w` vanishing on `J ∩ K`, `‖s‖₁ ≤ 8κ³ζρ|J − K|`, `‖s‖_∞ ≤ 8κ³ρ|J − K|/n` and `|w_j| ≤ 8κ²ρ|J − K|/n`
off `J`. -/
theorem peel {J K : Finset (Fin n)} (hJ : (J.card : ℝ) ≤ D.ζ * n) {t : Fin n → ℝ}
    (ht : ∀ j, j ∉ J → t j = 0) (hsm : ∀ j ∈ J, j ∉ K → |t j| ≤ 4 * D.κ * D.ρ) :
    ∃ s w : Fin n → ℝ, (∀ j, j ∉ J ∩ K → s j = 0) ∧ (∀ j ∈ J ∩ K, w j = 0) ∧
      D.M *ᵥ (fun j => if j ∈ K then 0 else t j) = D.M *ᵥ s + w ∧
      ∑ j, |s j| ≤ 8 * D.κ ^ 3 * D.ζ * D.ρ * (J \ K).card ∧
      (∀ j, |s j| ≤ 8 * D.κ ^ 3 * D.ρ * (J \ K).card / n) ∧
      (∀ j, j ∉ J → |w j| ≤ 8 * D.κ ^ 2 * D.ρ * (J \ K).card / n) := by
  set a : Fin n → ℝ := fun j => if j ∈ K then 0 else t j with ha
  set c : ℝ := ((J \ K).card : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hk := h.κpos
  have hn := h.nR
  have hr := h.hρ0
  have hz := h.hζ0
  have hasupp : ∀ j, j ∉ J \ K → a j = 0 := fun j hj => by
    simp only [ha]
    split_ifs with hK
    · rfl
    · exact ht j (fun hJj => hj (mem_sdiff.2 ⟨hJj, hK⟩))
  have ha1 : ∑ j, |a j| ≤ 4 * D.κ * D.ρ * c := by
    rw [← sum_subset (subset_univ (J \ K)) fun j _ hj => by rw [hasupp j hj, abs_zero]]
    calc ∑ j ∈ J \ K, |a j| ≤ ∑ j ∈ J \ K, 4 * D.κ * D.ρ := sum_le_sum fun j hj => by
          obtain ⟨hJj, hKj⟩ := mem_sdiff.1 hj
          simp only [ha, if_neg hKj]; exact hsm j hJj hKj
      _ = 4 * D.κ * D.ρ * c := by rw [sum_const, nsmul_eq_mul, hc]; ring
  have hI : ((J ∩ K).card : ℝ) ≤ D.ζ * n := le_trans (by exact_mod_cast card_le_card inter_subset_left) hJ
  obtain ⟨s, w, hs, hw, hdec⟩ := h.decomp hI (D.M *ᵥ a)
  have hMa : ∀ j ∈ J ∩ K, |(D.M *ᵥ a) j| ≤ D.κ / n * ∑ i, |a i| := fun j hj =>
    h.off_supp hasupp (fun h' => (mem_sdiff.1 h').2 (mem_of_mem_inter_right hj))
  have hMs : ∀ j ∈ J ∩ K, (D.M *ᵥ s) j = (D.M *ᵥ a) j := fun j hj => by
    have := congrFun hdec j; simp only [Pi.add_apply, hw j hj, add_zero] at this; exact this.symm
  -- ‖s‖₁
  have hs1 : ∑ j, |s j| ≤ 8 * D.κ ^ 3 * D.ζ * D.ρ * c := by
    have h1 := h.l1_le_supp hI hs
    have h2 : ∑ j ∈ J ∩ K, |(D.M *ᵥ s) j| ≤ (J ∩ K).card * (D.κ / n * (4 * D.κ * D.ρ * c)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun j hj => by
        rw [hMs j hj]
        exact (hMa j hj).trans (mul_le_mul_of_nonneg_left ha1 (by positivity))
    have h3 : ((J ∩ K).card : ℝ) * (D.κ / n * (4 * D.κ * D.ρ * c)) ≤ D.ζ * (4 * D.κ ^ 2 * D.ρ * c) := by
      have := h.card_div hI
      have e : ((J ∩ K).card : ℝ) * (D.κ / n * (4 * D.κ * D.ρ * c)) =
          ((J ∩ K).card / n) * (4 * D.κ ^ 2 * D.ρ * c) := by field_simp
      rw [e]; exact mul_le_mul_of_nonneg_right this (by positivity)
    calc ∑ j, |s j| ≤ 2 * D.κ * (D.ζ * (4 * D.κ ^ 2 * D.ρ * c)) :=
          h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity))
      _ = 8 * D.κ ^ 3 * D.ζ * D.ρ * c := by ring
  have hsmall : D.κ / n * (8 * D.κ ^ 3 * D.ζ * D.ρ * c) ≤ D.κ / n * (D.κ * D.ρ * c / 10) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := h.κ2ζ
    have e : 8 * D.κ ^ 3 * D.ζ * D.ρ * c = (D.κ ^ 2 * D.ζ) * (8 * D.κ * D.ρ * c) := by ring
    rw [e]
    calc (D.κ ^ 2 * D.ζ) * (8 * D.κ * D.ρ * c) ≤ (1 / 100) * (8 * D.κ * D.ρ * c) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ D.κ * D.ρ * c / 10 := by nlinarith [mul_nonneg (mul_nonneg hk.le hr.le) hc0]
  refine ⟨s, w, hs, hw, hdec, hs1, fun j => ?_, fun j hj => ?_⟩
  · by_cases hj : j ∈ J ∩ K
    · have h1 := h.coord_le s j
      rw [hMs j hj] at h1
      have h2 : |(D.M *ᵥ a) j| ≤ D.κ / n * (4 * D.κ * D.ρ * c) :=
        (hMa j hj).trans (mul_le_mul_of_nonneg_left ha1 (by positivity))
      have h3 : D.κ / n * ∑ i, |s i| ≤ D.κ / n * (8 * D.κ ^ 3 * D.ζ * D.ρ * c) :=
        mul_le_mul_of_nonneg_left hs1 (by positivity)
      calc |s j| ≤ D.κ * (D.κ / n * (4 * D.κ * D.ρ * c) + D.κ / n * (D.κ * D.ρ * c / 10)) :=
            h1.trans (mul_le_mul_of_nonneg_left (by linarith) hk.le)
        _ = 4.1 * D.κ ^ 3 * D.ρ * c / n := by field_simp; ring
        _ ≤ 8 * D.κ ^ 3 * D.ρ * c / n := by
            apply div_le_div_of_nonneg_right _ hn.le
            nlinarith [pow_pos hk 3, mul_nonneg (pow_pos hk 3).le (mul_nonneg hr.le hc0)]
    · rw [hs j hj, abs_zero]; positivity
  · have e : w j = (D.M *ᵥ a) j - (D.M *ᵥ s) j := by
      have := congrFun hdec j; simp only [Pi.add_apply] at this; linarith
    have h1 : |(D.M *ᵥ a) j| ≤ D.κ / n * (4 * D.κ * D.ρ * c) :=
      (h.off_supp hasupp (fun h' => hj (mem_sdiff.1 h').1)).trans
        (mul_le_mul_of_nonneg_left ha1 (by positivity))
    have h2 : |(D.M *ᵥ s) j| ≤ D.κ / n * (D.κ * D.ρ * c / 10) :=
      ((h.off_supp hs (fun h' => hj (mem_of_mem_inter_left h'))).trans
        (mul_le_mul_of_nonneg_left hs1 (by positivity))).trans hsmall
    rw [e]
    calc |(D.M *ᵥ a) j - (D.M *ᵥ s) j| ≤ |(D.M *ᵥ a) j| + |(D.M *ᵥ s) j| := abs_sub _ _
      _ ≤ D.κ / n * (4 * D.κ * D.ρ * c) + D.κ / n * (D.κ * D.ρ * c / 10) := add_le_add h1 h2
      _ = 4.1 * D.κ ^ 2 * D.ρ * c / n := by field_simp; ring
      _ ≤ 8 * D.κ ^ 2 * D.ρ * c / n := by
          apply div_le_div_of_nonneg_right _ hn.le
          nlinarith [mul_nonneg (sq_nonneg D.κ) (mul_nonneg hr.le hc0)]

/-! ### The nesting lemma -/

/-- **Nesting** ([IM] Lemma `l:inter`): if the fiber of a base `t` for `J` meets (mod `𝓛`) the fiber of a base
`t'` for `K`, then the whole `J`-fiber lies (mod `𝓛`) in the fiber of a base for `J ∩ K`. -/
theorem nest {J K : Finset (Fin n)} {t t' u u' : Fin n → ℝ} {k : Fin n → ℤ} (ht : IsBase D J t)
    (ht' : IsBase D K t') (hu : u ∈ UJ J (rJ D J)) (hu' : u' ∈ UJ K (rJ D K))
    (heq : D.M *ᵥ t + u = D.M *ᵥ t' + u' + D.M *ᵥ zv k) :
    ∃ τ, IsBase D (J ∩ K) τ ∧ ∃ k' : Fin n → ℤ, ∀ v ∈ UJ J (rJ D J),
      D.M *ᵥ t + v - D.M *ᵥ τ - D.M *ᵥ zv k' ∈ UJ (J ∩ K) (rJ D (J ∩ K)) := by
  have hk := h.κpos
  have hn := h.nR
  have hr := h.hρ0
  have hz := h.hζ0
  have hJc := ht.card
  have hKc := ht'.card
  have hI : ((J ∩ K).card : ℝ) ≤ D.ζ * n := le_trans (by exact_mod_cast card_le_card inter_subset_left) hJc
  have huI : ∀ j, |u j| ≤ D.ρ := fun j => (hu.1 j).trans (h.rJ_le J)
  have huI' : ∀ j, |u' j| ≤ D.ρ := fun j => (hu'.1 j).trans (h.rJ_le K)
  obtain ⟨hk0, hsmJ, hsmK⟩ := h.step1 ht.supp ht'.supp (base_abs ht) (base_abs ht') huI huI' heq
  obtain ⟨s, w, hs, hw, hMa, hs1, hsj, hwj⟩ := h.peel hJc ht.supp hsmJ
  obtain ⟨s', w', hs', hw', hMa', -, -, hwj'⟩ := h.peel hKc ht'.supp hsmK
  rw [inter_comm K J] at hs' hw'
  -- the split `t = tI + a`, `t' = t'I + a'`
  set tI : Fin n → ℝ := fun j => if j ∈ K then t j else 0 with htI
  set t'I : Fin n → ℝ := fun j => if j ∈ J then t' j else 0 with ht'I
  have e1 : D.M *ᵥ t = D.M *ᵥ tI + (D.M *ᵥ s + w) := by
    rw [← hMa, ← mulVec_add]; congr 1; funext j; simp only [htI, Pi.add_apply]; split_ifs <;> simp
  have e2 : D.M *ᵥ t' = D.M *ᵥ t'I + (D.M *ᵥ s' + w') := by
    rw [← hMa', ← mulVec_add]; congr 1; funext j; simp only [ht'I, Pi.add_apply]; split_ifs <;> simp
  have htI0 : ∀ j, j ∉ J ∩ K → tI j = 0 := fun j hj => by
    simp only [htI]; split_ifs with hK
    · exact ht.supp j fun hJ => hj (mem_inter.2 ⟨hJ, hK⟩)
    · rfl
  have ht'I0 : ∀ j, j ∉ J ∩ K → t'I j = 0 := fun j hj => by
    simp only [ht'I]; split_ifs with hJ
    · exact ht'.supp j fun hK => hj (mem_inter.2 ⟨hJ, hK⟩)
    · rfl
  -- (xyww): `u' − u = w − w'`
  set σ : Fin n → ℝ := tI + s - t'I - s' - zv k with hσ
  have hσ0 : ∀ j, j ∉ J ∩ K → σ j = 0 := fun j hj => by
    simp only [hσ, Pi.sub_apply, Pi.add_apply, htI0 j hj, hs j hj, ht'I0 j hj, hs' j hj, zv, hk0 j hj]
    simp
  have hkey : D.M *ᵥ σ + (w + u) = D.M *ᵥ 0 + (w' + u') := by
    rw [mulVec_zero, zero_add]
    simp only [hσ, mulVec_sub, mulVec_add]
    linear_combination heq - e1 + e2
  obtain ⟨-, hwu⟩ := h.decomp_unique hI hσ0
    (fun j hj => by simp [hw j hj, hu.2 j (mem_of_mem_inter_left hj)]) (fun _ _ => rfl)
    (fun j hj => by simp [hw' j hj, hu'.2 j (mem_of_mem_inter_right hj)]) hkey
  -- the new base
  set τ0 : Fin n → ℝ := tI + s with hτ0
  set k' : Fin n → ℤ := fun j => ⌈τ0 j - 1 / 2⌉ with hk'
  set τ : Fin n → ℝ := τ0 - zv k' with hτ
  have hτ00 : ∀ j, j ∉ J ∩ K → τ0 j = 0 := fun j hj => by simp [hτ0, htI0 j hj, hs j hj]
  have hk'0 : ∀ j, j ∉ J ∩ K → k' j = 0 := fun j hj => by
    simp only [hk', hτ00 j hj, zero_sub]; norm_num
  have hτj : ∀ j, τ j = τ0 j - (⌈τ0 j - 1 / 2⌉ : ℝ) := fun j => by simp [hτ, zv, hk']
  have hMτ : D.M *ᵥ τ + D.M *ᵥ zv k' = D.M *ᵥ t - w := by
    rw [← mulVec_add, show τ + zv k' = τ0 by simp [hτ], e1, hτ0, mulVec_add]; abel
  -- card bookkeeping
  have cJ : (J.card : ℝ) - (J ∩ K).card = (J \ K).card := by
    have := card_sdiff_add_card_inter J K; push_cast [← this]; ring
  have cK : (K.card : ℝ) - (J ∩ K).card = (K \ J).card := by
    have := card_sdiff_add_card_inter K J; rw [inter_comm K J] at this; push_cast [← this]; ring
  have hcJ : ((J \ K).card : ℝ) ≤ D.ζ * n := le_trans (by exact_mod_cast card_le_card sdiff_subset) hJc
  have h16 : 8 * D.κ ^ 2 ≤ 1 / (2 * D.ζ) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [h.κ2ζ]
  have hslide : ∀ c : ℝ, 0 ≤ c → 8 * D.κ ^ 2 * D.ρ * c / n ≤ D.ρ * c / (2 * D.ζ * n) := by
    intro c hc
    rw [div_le_div_iff₀ hn (by positivity)]
    have : 8 * D.κ ^ 2 * (2 * D.ζ) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at h16
    have hρc : 0 ≤ D.ρ * c * n := by positivity
    nlinarith
  refine ⟨τ, ⟨hI, fun j hj => ?_, fun j => ?_, ?_, fun j hj => ?_⟩, k', fun v hv => ?_⟩
  · -- support
    rw [hτj, hτ00 j hj, (wrap_scalar 0).2.2.1.2 ⟨by norm_num, by norm_num⟩]; simp
  · -- cell
    rw [hτj]; exact (wrap_scalar _).1
  · -- mass
    have hpt : ∀ j, |τ j| ≤ |tI j| + |s j| := fun j => by
      rw [hτj]; exact (wrap_scalar _).2.1.trans (abs_add_le _ _)
    have htI : ∑ j, |tI j| ≤ ∑ j, |t j| := sum_le_sum fun j _ => by
      simp only [htI]; split_ifs <;> simp
    have hm := ht.mass
    rw [massJ_diff (D := D) (J ∩ K) J, cJ]
    have : 8 * D.κ ^ 3 * D.ζ * D.ρ * (J \ K).card ≤ ((J \ K).card : ℝ) * D.ρ := by
      have := h.κ3ζ
      have hc : (0 : ℝ) ≤ (J \ K).card := by positivity
      nlinarith [mul_nonneg hc hr.le]
    calc ∑ j, |τ j| ≤ ∑ j, (|tI j| + |s j|) := sum_le_sum fun j _ => hpt j
      _ = ∑ j, |tI j| + ∑ j, |s j| := sum_add_distrib
      _ ≤ massJ D J + ((J \ K).card : ℝ) * D.ρ := by linarith
  · -- big
    have hJj := mem_of_mem_inter_left hj
    have hKj := mem_of_mem_inter_right hj
    have hτ0j : τ0 j = t j + s j := by simp [hτ0, htI, hKj]
    have hsj' : |s j| ≤ 8 * D.κ ^ 3 * D.ρ * (J \ K).card / n := hsj j
    have hθ := h.thJ_diff (J ∩ K) J
    rw [cJ] at hθ
    have hbig := ht.big j hJj
    by_cases hk'j : ⌈τ0 j - 1 / 2⌉ = 0
    · rw [hτj, hk'j, Int.cast_zero, sub_zero, hτ0j]
      have h96 : 8 * D.κ ^ 3 * D.ρ * (J \ K).card / n ≤ D.ρ * (J \ K).card / (12 * D.ζ * n * D.μ) := by
        have hc : (0 : ℝ) ≤ (J \ K).card := by positivity
        have hμ := h.μpos
        rw [div_le_div_iff₀ hn (by positivity)]
        have : 8 * D.κ ^ 3 * (12 * D.ζ * D.μ) ≤ 1 := by
          have h4 := h.κ4ζ
          have hμκ := h.hμκ
          have : D.κ ^ 3 * D.μ ≤ D.κ ^ 4 := by
            calc D.κ ^ 3 * D.μ ≤ D.κ ^ 3 * D.κ := mul_le_mul_of_nonneg_left hμκ (by positivity)
              _ = D.κ ^ 4 := by ring
          nlinarith
        have hρc : 0 ≤ D.ρ * (J \ K).card * n := by positivity
        nlinarith
      have := abs_sub_abs_le_abs_sub (t j) (-s j)
      rw [sub_neg_eq_add, abs_neg] at this
      linarith
    · rw [hτj]
      have hw1 := (wrap_scalar (τ0 j)).2.2.2 hk'j
      have hτ0b : |τ0 j| ≤ 1 / 2 + |s j| := by rw [hτ0j]; linarith [abs_add_le (t j) (s j), base_abs ht j]
      have hs8 : 8 * D.κ ^ 3 * D.ρ * (J \ K).card / n ≤ 8 * D.κ ^ 3 * D.ζ * D.ρ := by
        rw [div_le_iff₀ hn]
        have : 8 * D.κ ^ 3 * D.ρ * (J \ K).card ≤ 8 * D.κ ^ 3 * D.ρ * (D.ζ * n) :=
          mul_le_mul_of_nonneg_left hcJ (by positivity)
        linarith
      have hθI := h.thJ_le' hI
      have h3 := h.κ3ζ
      have h1 := h.κρ
      have : 8 * D.κ ^ 3 * D.ζ * D.ρ ≤ 1 / 100 := by
        have hρ10 : D.ρ ≤ 1 / 10 := by
          have : D.ρ ≤ D.κ * D.ρ := by nlinarith [h.hκ]
          linarith
        have := mul_le_mul h3 hρ10 hr.le (by norm_num)
        nlinarith
      linarith
  · -- the fiber
    have hvec : D.M *ᵥ t + v - D.M *ᵥ τ - D.M *ᵥ zv k' = w + v := by
      rw [sub_sub, hMτ]; abel
    rw [hvec]
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · by_cases hJj : j ∈ J
      · rw [Pi.add_apply, hv.2 j hJj, add_zero]
        by_cases hKj : j ∈ K
        · rw [hw j (mem_inter.2 ⟨hJj, hKj⟩), abs_zero]; exact (h.rJ_pos hI).le
        · have e : w j = w' j + u' j := by
            have := congrFun hwu j; simp only [Pi.add_apply, hu.2 j hJj, add_zero] at this; exact this
          rw [e, h.rJ_diff (J ∩ K) K, cK]
          have hc : (0 : ℝ) ≤ (K \ J).card := by positivity
          have := hslide _ hc
          have := hwj' j hKj
          have := hu'.1 j
          have := abs_add_le (w' j) (u' j)
          have e2 : D.ρ * ((K \ J).card : ℝ) / (2 * D.ζ * n) = D.ρ * (K \ J).card / (2 * D.ζ * n) := rfl
          linarith
      · rw [Pi.add_apply, h.rJ_diff (J ∩ K) J, cJ]
        have hc : (0 : ℝ) ≤ (J \ K).card := by positivity
        have := hslide _ hc
        have := hwj j hJj
        have := hv.1 j
        have := abs_add_le (w j) (v j)
        linarith
    · rw [Pi.add_apply, hw j hj, hv.2 j (mem_of_mem_inter_left hj), add_zero]

end MD.Good

end MishaAux

end RegularSampling.IM
