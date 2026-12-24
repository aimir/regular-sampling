/-
  [IM] Appendix B (Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731): the integral over one slab.
  By Fubini over the split `ℝⁿ = ℝ^J × ℝ^{J^c}`, `∫_{Slab J} H` is an integral of tile integrals over the
  `J`-coordinates `a ∈ [−κ, κ]^J` of the base points. Each tile integral is at most `L` if the tile meets
  `B − B_abs` (mod `𝓛`). Otherwise the whole fiber lies in `B_abs` (mod `𝓛`), and the fiber integral is bounded by
  `∫_{fiber} |H|·1_{B_abs}∘τ_B`.
-/
import RegularSampling.Analysis.IMProof.MishaFD

namespace RegularSampling.IM

namespace MishaAux

open Finset Matrix MeasureTheory

variable {n : ℕ}

/-- Join `J`-coordinates `a` and `J^c`-coordinates `b`. (The `J`-coordinates are indexed by `{i // ¬ i ∉ J}`,
which avoids the `Finset` coercion's `Fintype` instance.) -/
def joinJ (J : Finset (Fin n)) (a : {i // ¬ i ∉ J} → ℝ) (b : {j // j ∉ J} → ℝ) : Fin n → ℝ :=
  fun j => if hj : j ∉ J then b ⟨j, hj⟩ else a ⟨j, hj⟩

/-- The `J`-coordinates `a`, extended by `0`. -/
def wJ (J : Finset (Fin n)) (a : {i // ¬ i ∉ J} → ℝ) : Fin n → ℝ := fun j => if hj : j ∉ J then 0 else a ⟨j, hj⟩

theorem joinJ_eq (J : Finset (Fin n)) (a : {i // ¬ i ∉ J} → ℝ) (b : {j // j ∉ J} → ℝ) :
    joinJ J a b = wJ J a + extJ J b := by
  funext j; by_cases hj : j ∈ J <;> simp [joinJ, wJ, extJ, hj]

theorem symm_eq (J : Finset (Fin n)) (z : ({j // j ∉ J} → ℝ) × ({i // ¬ i ∉ J} → ℝ)) :
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (· ∉ J)).symm z = joinJ J z.2 z.1 := by
  rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]; rfl

/-- Bounded functions are integrable on bounded sets. -/
theorem intOn_bdd {E : Type*} [NormedAddCommGroup E] {s : Set (Fin n → ℝ)} {R : ℝ}
    (hs : ∀ x ∈ s, ∀ j, |x j| ≤ R) {g : (Fin n → ℝ) → E} (hg : AEStronglyMeasurable g volume) {C : ℝ}
    (hC : ∀ x, ‖g x‖ ≤ C) : IntegrableOn g s := by
  have hsub : s ⊆ Set.Icc (fun _ => -R) (fun _ => R) := fun x hx =>
    ⟨fun j => (abs_le.1 (hs x hx j)).1, fun j => (abs_le.1 (hs x hx j)).2⟩
  exact Measure.integrableOn_of_bounded (ne_of_lt ((measure_mono hsub).trans_lt measure_Icc_lt_top)) hg
    (ae_of_all _ fun x => hC x)

/-- The error integrand `|H|·1_{B_abs}∘τ_B`. -/
noncomputable def errF (M : Matrix (Fin n) (Fin n) ℝ) (H : (Fin n → ℝ) → ℂ) (Babs : Set (Fin n → ℝ))
    (x : Fin n → ℝ) : ℝ :=
  Babs.indicator (fun y => ‖H y‖) (wrapB M x)

theorem measurable_wrapB (M : Matrix (Fin n) (Fin n) ℝ) : Measurable (wrapB M) := by
  unfold wrapB
  refine (by fun_prop : Continuous fun v : Fin n → ℝ => M *ᵥ v).measurable.comp ?_
  refine measurable_pi_iff.2 fun j => ?_
  have h1 : Measurable fun x : Fin n → ℝ => (M⁻¹ *ᵥ x) j :=
    (measurable_pi_apply j).comp (by fun_prop : Continuous fun x : Fin n → ℝ => M⁻¹ *ᵥ x).measurable
  exact h1.sub (measurable_from_top.comp (Int.measurable_ceil.comp (h1.sub measurable_const)))

theorem measurable_errF (M : Matrix (Fin n) (Fin n) ℝ) {H : (Fin n → ℝ) → ℂ} (hH : Measurable H)
    {Babs : Set (Fin n → ℝ)} (hB : MeasurableSet Babs) : Measurable (errF M H Babs) :=
  (hH.norm.indicator hB).comp (measurable_wrapB M)

theorem errF_nonneg (M : Matrix (Fin n) (Fin n) ℝ) (H : (Fin n → ℝ) → ℂ) (Babs : Set (Fin n → ℝ))
    (x : Fin n → ℝ) : 0 ≤ errF M H Babs x :=
  Set.indicator_nonneg (fun _ _ => norm_nonneg _) _

theorem errF_le (M : Matrix (Fin n) (Fin n) ℝ) {H : (Fin n → ℝ) → ℂ} {C : ℝ} (hC : ∀ x, ‖H x‖ ≤ C)
    (Babs : Set (Fin n → ℝ)) (x : Fin n → ℝ) : ‖errF M H Babs x‖ ≤ C := by
  rw [Real.norm_of_nonneg (errF_nonneg M H Babs x)]
  unfold errF
  by_cases hx : wrapB M x ∈ Babs
  · rw [Set.indicator_of_mem hx]; exact hC _
  · rw [Set.indicator_of_notMem hx]; exact (norm_nonneg _).trans (hC x)

namespace MD.Good

variable {D : MD n} (h : D.Good)
include h

theorem H_wrapB {H : (Fin n → ℝ) → ℂ} (hper : ∀ x (k : Fin n → ℤ), H (x + D.M *ᵥ fun j => (k j : ℝ)) = H x)
    (x : Fin n → ℝ) : H (wrapB D.M x) = H x := by
  have e := h.wrapB_eq x
  conv_rhs => rw [e]
  exact (hper _ _).symm

theorem errF_add {H : (Fin n → ℝ) → ℂ} (Babs : Set (Fin n → ℝ)) (x : Fin n → ℝ) (k : Fin n → ℤ) :
    errF D.M H Babs (x + D.M *ᵥ zv k) = errF D.M H Babs x := by
  unfold errF; rw [h.wrapB_add]

theorem slab_bdd {J : Finset (Fin n)} {x : Fin n → ℝ} (hx : x ∈ Slab D J) (j : Fin n) :
    |x j| ≤ D.κ + D.ρ := by
  obtain ⟨t, ht, hu⟩ := hx
  have e : x j = (D.M *ᵥ t) j + (x - D.M *ᵥ t) j := by simp
  rw [e]
  have h1 := h.cell_bdd (h.base_cell ht.1) j
  have h2 := (hu.1 j).trans (h.rJ_le J)
  exact (abs_add_le _ _).trans (by linarith)

/-- Membership of `joinJ J a b` in a slab, when `a` comes from a base `t`: `b` lies in the box
`Π_{j ∉ J} [(Mt)_j − r_J, (Mt)_j + r_J]`. -/
theorem slab_mem_iff {J : Finset (Fin n)} {t : Fin n → ℝ} (ht : Base' D J t) {a : {i // ¬ i ∉ J} → ℝ}
    (ha : ∀ j (hj : ¬ j ∉ J), (D.M *ᵥ t) j = a ⟨j, hj⟩) (b : {j // j ∉ J} → ℝ) :
    joinJ J a b ∈ Slab D J ↔
      b ∈ Set.univ.pi fun j : {j // j ∉ J} => Set.Icc ((D.M *ᵥ t) j - rJ D J) ((D.M *ᵥ t) j + rJ D J) := by
  constructor
  · rintro ⟨t', ht', hu'⟩
    have hu : ∀ j ∈ J, (joinJ J a b - D.M *ᵥ t) j = 0 := fun j hj => by
      simp [joinJ, hj, ha j (not_not.2 hj)]
    have heq : D.M *ᵥ t + (joinJ J a b - D.M *ᵥ t) = D.M *ᵥ t' + (joinJ J a b - D.M *ᵥ t') := by abel
    obtain ⟨rfl, -⟩ := h.decomp_unique ht.1.card ht.1.supp hu ht'.1.supp hu'.2 heq
    intro j _
    have := hu'.1 j
    simp only [Pi.sub_apply, joinJ, dif_pos j.2] at this
    exact ⟨by linarith [(abs_le.1 this).1], by linarith [(abs_le.1 this).2]⟩
  · intro hb
    refine ⟨t, ht, fun j => ?_, fun j hj => ?_⟩
    · by_cases hj : j ∈ J
      · simp [joinJ, hj, ha j (not_not.2 hj)]; exact (h.rJ_pos ht.1.card).le
      · have := hb ⟨j, hj⟩ (Set.mem_univ _)
        simp only [Pi.sub_apply, joinJ, dif_pos hj]
        exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
    · simp [joinJ, hj, ha j (not_not.2 hj)]

/-- **The fiber bound.** For fixed `J`-coordinates `a`, the fiber integral of `H` over the slab is at most
`L·1_{[−κ, κ]^J}(a) + (fiber integral of |H|·1_{B_abs}∘τ_B)`. -/
theorem inner_bound (hμ : D.μ = ⨆ i, D.M i i) {H : (Fin n → ℝ) → ℂ}
    (hper : ∀ x (k : Fin n → ℤ), H (x + D.M *ᵥ fun j => (k j : ℝ)) = H x) {Babs : Set (Fin n → ℝ)}
    {L : ℝ} (hL : 0 ≤ L) {J : Finset (Fin n)} (_hJ : J.Nonempty)
    (hT : ∀ lo hi w, Tile D.M D.ρ Babs J lo hi w → ‖sliceInt H J lo hi w‖ ≤ L) (a : {i // ¬ i ∉ J} → ℝ) :
    ‖∫ b, (Slab D J).indicator H (joinJ J a b)‖ ≤
      (Set.Icc (fun _ => -D.κ) (fun _ => D.κ)).indicator (fun _ => L) a +
        ∫ b, (Slab D J).indicator (errF D.M H Babs) (joinJ J a b) := by
  by_cases hex : ∃ t, Base' D J t ∧ ∀ j (hj : ¬ j ∉ J), (D.M *ᵥ t) j = a ⟨j, hj⟩
  · obtain ⟨t, ht, ha⟩ := hex
    set box := Set.univ.pi fun j : {j // j ∉ J} =>
      Set.Icc ((D.M *ᵥ t) j - rJ D J) ((D.M *ᵥ t) j + rJ D J) with hbox
    have hboxm : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have e1 : (fun b => (Slab D J).indicator H (joinJ J a b)) =
        box.indicator fun b => H (wJ J a + extJ J b) := by
      funext b
      by_cases hb : b ∈ box
      · rw [Set.indicator_of_mem ((h.slab_mem_iff ht ha b).2 hb), Set.indicator_of_mem hb, joinJ_eq]
      · rw [Set.indicator_of_notMem (fun hc => hb ((h.slab_mem_iff ht ha b).1 hc)),
          Set.indicator_of_notMem hb]
    have e2 : (fun b => (Slab D J).indicator (errF D.M H Babs) (joinJ J a b)) =
        box.indicator fun b => errF D.M H Babs (wJ J a + extJ J b) := by
      funext b
      by_cases hb : b ∈ box
      · rw [Set.indicator_of_mem ((h.slab_mem_iff ht ha b).2 hb), Set.indicator_of_mem hb, joinJ_eq]
      · rw [Set.indicator_of_notMem (fun hc => hb ((h.slab_mem_iff ht ha b).1 hc)),
          Set.indicator_of_notMem hb]
    rw [e1, e2, integral_indicator hboxm, integral_indicator hboxm]
    -- `a ∈ [−κ, κ]^J`
    have haI : a ∈ Set.Icc (fun _ : {i // ¬ i ∉ J} => -D.κ) (fun _ => D.κ) := by
      have hb := fun j (_ : ¬ j ∉ J) => h.cell_bdd (h.base_cell ht.1) j
      refine ⟨fun j => ?_, fun j => ?_⟩
      · rw [← ha j j.2]; exact (abs_le.1 (hb j j.2)).1
      · rw [← ha j j.2]; exact (abs_le.1 (hb j j.2)).2
    rw [Set.indicator_of_mem haI]
    have hw : wJ J a = fun j => if j ∈ J then (D.M *ᵥ t) j else 0 := by
      funext j; by_cases hj : j ∈ J
      · simp [wJ, hj, ha j (not_not.2 hj)]
      · simp [wJ, hj]
    have hG0 : 0 ≤ ∫ b in box, errF D.M H Babs (wJ J a + extJ J b) :=
      setIntegral_nonneg hboxm fun b _ => errF_nonneg _ _ _ _
    by_cases hit : ∃ y ∈ UJ J (2 * D.ρ), wrapB D.M (wJ J a + y) ∈ cellB D.M \ Babs
    · have htile : Tile D.M D.ρ Babs J (fun j => (D.M *ᵥ t) j - rJ D J) (fun j => (D.M *ᵥ t) j + rJ D J)
          (wJ J a) := by
        refine ⟨fun j hj => h.tile_cuboid ht.1 hj, ?_, fun j hj => by simp [wJ, hj], fun j hj => ?_, hit⟩
        · rw [hw]; exact h.tile_near ht.1
        · rw [hw]
          show _ < |(if j ∈ J then (D.M *ᵥ t) j else 0)|
          rw [if_pos hj, ← hμ]; exact h.tile_big ht.1 hj
      have := hT _ _ _ htile
      unfold sliceInt at this
      linarith
    · push Not at hit
      have hfib : ∀ b ∈ box, errF D.M H Babs (wJ J a + extJ J b) = ‖H (wJ J a + extJ J b)‖ := by
        intro b hb
        have hy : extJ J b ∈ UJ J (2 * D.ρ) := by
          refine ⟨fun j => ?_, fun j hj => by simp [extJ, hj]⟩
          by_cases hj : j ∈ J
          · simp [extJ, hj]; have := h.hρ0; positivity
          · have h1 := hb ⟨j, hj⟩ (Set.mem_univ _)
            have h2 := h.base_off' ht.1 hj
            have h3 := h.rJ_le J
            simp only [extJ, dif_neg hj]
            rw [abs_le] at h2 ⊢
            have := h.hρ0
            constructor <;> linarith [h1.1, h1.2]
        have hwB : wrapB D.M (wJ J a + extJ J b) ∈ Babs := by
          by_contra hc
          exact hit _ hy ⟨h.wrapB_mem _, hc⟩
        unfold errF
        rw [Set.indicator_of_mem hwB, h.H_wrapB hper]
      calc ‖∫ b in box, H (wJ J a + extJ J b)‖ ≤ ∫ b in box, ‖H (wJ J a + extJ J b)‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ b in box, errF D.M H Babs (wJ J a + extJ J b) :=
            (setIntegral_congr_fun hboxm fun b hb => (hfib b hb).symm)
        _ ≤ L + ∫ b in box, errF D.M H Babs (wJ J a + extJ J b) := by linarith
  · have hz : ∀ b, joinJ J a b ∉ Slab D J := by
      rintro b ⟨t, ht, hu⟩
      refine hex ⟨t, ht, fun j hj => ?_⟩
      have := hu.2 j (not_not.1 hj)
      simp only [Pi.sub_apply, joinJ, dif_neg hj] at this
      linarith
    have e1 : (fun b => (Slab D J).indicator H (joinJ J a b)) = fun _ => 0 := by
      funext b; exact Set.indicator_of_notMem (hz b) _
    have e2 : (fun b => (Slab D J).indicator (errF D.M H Babs) (joinJ J a b)) = fun _ => 0 := by
      funext b; exact Set.indicator_of_notMem (hz b) _
    rw [e1, e2]
    simp only [integral_zero, norm_zero, add_zero]
    exact Set.indicator_nonneg (fun _ _ => hL) _

/-- **Fubini over a slab**: `‖∫_{Slab J} H‖ ≤ (2κ)^{|J|} L + ∫_{Slab J} |H|·1_{B_abs}∘τ_B`. -/
theorem slab_bound (hμ : D.μ = ⨆ i, D.M i i) {H : (Fin n → ℝ) → ℂ} (hHm : Measurable H) {C : ℝ}
    (hC : ∀ x, ‖H x‖ ≤ C) (hper : ∀ x (k : Fin n → ℤ), H (x + D.M *ᵥ fun j => (k j : ℝ)) = H x)
    {Babs : Set (Fin n → ℝ)} (hBabs : MeasurableSet Babs) {L : ℝ} (hL : 0 ≤ L) {J : Finset (Fin n)}
    (hJ : J.Nonempty) (hT : ∀ lo hi w, Tile D.M D.ρ Babs J lo hi w → ‖sliceInt H J lo hi w‖ ≤ L) :
    ‖∫ x in Slab D J, H x‖ ≤ (2 * D.κ) ^ J.card * L + ∫ x in Slab D J, errF D.M H Babs x := by
  obtain ⟨e, he⟩ : ∃ e, e = MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => ℝ) (· ∉ J) := ⟨_, rfl⟩
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => (volume : Measure ℝ)) (· ∉ J)
  rw [← volume_pi, ← volume_pi, ← volume_pi, ← he] at hmp
  have hmp' := hmp.symm e
  have hS := h.measurableSet_slab J
  have hHi : IntegrableOn H (Slab D J) :=
    intOn_bdd (fun x hx j => h.slab_bdd hx j) hHm.aestronglyMeasurable hC
  have hFi : IntegrableOn (errF D.M H Babs) (Slab D J) :=
    intOn_bdd (fun x hx j => h.slab_bdd hx j) (measurable_errF D.M hHm hBabs).aestronglyMeasurable
      (errF_le D.M hC Babs)
  -- Fubini for a function integrable on the slab
  have fub : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : (Fin n → ℝ) → E),
      IntegrableOn g (Slab D J) →
        (∫ x in Slab D J, g x = ∫ a, ∫ b, (Slab D J).indicator g (joinJ J a b)) ∧
          Integrable (fun a => ∫ b, (Slab D J).indicator g (joinJ J a b)) := by
    intro E _ _ g hg
    have hint : Integrable (fun z => (Slab D J).indicator g (e.symm z)) (volume.prod volume) :=
      (hmp'.integrable_comp_emb e.symm.measurableEmbedding).2 ((integrable_indicator_iff hS).2 hg)
    have hj : (fun z => (Slab D J).indicator g (e.symm z)) =
        fun z => (Slab D J).indicator g (joinJ J z.2 z.1) := by
      funext z; rw [he, symm_eq]
    rw [hj] at hint
    refine ⟨?_, hint.integral_prod_right⟩
    rw [← integral_indicator hS, ← hmp'.integral_comp' ((Slab D J).indicator g)]
    show ∫ z, (Slab D J).indicator g (e.symm z) ∂(volume.prod volume) = _
    rw [hj, integral_prod_symm _ hint]
  obtain ⟨eH, -⟩ := fub H hHi
  obtain ⟨eF, hGi⟩ := fub (errF D.M H Babs) hFi
  set box := Set.Icc (fun _ : {i // ¬ i ∉ J} => -D.κ) (fun _ => D.κ) with hbox
  have hboxm : MeasurableSet box := measurableSet_Icc
  have hbi : Integrable (box.indicator fun _ => L) :=
    (integrable_indicator_iff hboxm).2 (integrableOn_const (measure_Icc_lt_top.ne))
  have hvol : volume.real box = (2 * D.κ) ^ J.card := by
    rw [Measure.real, Real.volume_Icc_pi_toReal (fun _ => by linarith [h.κpos])]
    simp only [sub_neg_eq_add, prod_const, card_univ]
    rw [Fintype.card_subtype]
    simp only [not_not, filter_mem_eq_inter, univ_inter]
    ring
  rw [eH, eF]
  calc ‖∫ a, ∫ b, (Slab D J).indicator H (joinJ J a b)‖
      ≤ ∫ a, ‖∫ b, (Slab D J).indicator H (joinJ J a b)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ a, (box.indicator (fun _ => L) a + ∫ b, (Slab D J).indicator (errF D.M H Babs) (joinJ J a b)) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hbi.add hGi)
          (ae_of_all _ fun a => h.inner_bound hμ hper hL hJ hT a)
    _ = (2 * D.κ) ^ J.card * L + ∫ a, ∫ b, (Slab D J).indicator (errF D.M H Babs) (joinJ J a b) := by
        rw [integral_add hbi hGi, integral_indicator_const _ hboxm, hvol, smul_eq_mul]

end MD.Good

end MishaAux

end RegularSampling.IM
