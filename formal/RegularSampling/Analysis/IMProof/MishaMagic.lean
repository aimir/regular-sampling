/-
  **[IM] Theorem `MishaMagic`** (Appendix B; Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731),
  assembled from the partition into pieces of minimal type (`MishaGeom`, `MishaNest`, `MishaPiece`), the
  fundamental domain `D*` (`MishaFD`) and the slab bound (`MishaInt`):
  `∫_{B − U(ρ)} H = ∫_{D* − U(ρ)} H = ∫_{rest} H + Σ_{J ≠ ∅} ∫_{Slab J} H`, where `rest ⊆ B_abs`.
  The error terms `∫_{rest}|H| + Σ_J ∫_{Slab J} |H|·1_{B_abs}∘τ_B` add up to at most `∫_{B_abs}|H|`.
  Explicit smallness: `ζ ≤ 1/(100κ⁴)`, `ρ ≤ 1/(10κ)`.
-/
import RegularSampling.Analysis.IMProof.MishaInt

namespace RegularSampling.IM

namespace MishaAux

open Finset Matrix MeasureTheory

variable {n : ℕ}

/-- `Σ_{J ≠ ∅} c^{|J|} L(|J|) ≤ Σ_{j=1}^n (cn)^j L(j)`. -/
theorem sum_nonempty_le (c : ℝ) (hc : 0 ≤ c) (L : ℕ → ℝ) (hL : ∀ j, 0 ≤ L j) :
    ∑ J ∈ (univ : Finset (Finset (Fin n))).filter (·.Nonempty), c ^ J.card * L J.card ≤
      ∑ j ∈ Icc 1 n, (c * n) ^ j * L j := by
  classical
  set g : ℕ → ℝ := fun m => if m = 0 then 0 else c ^ m * L m with hg
  have e1 : ∑ J ∈ (univ : Finset (Finset (Fin n))).filter (·.Nonempty), c ^ J.card * L J.card =
      ∑ J ∈ (univ : Finset (Fin n)).powerset, g J.card := by
    rw [powerset_univ, sum_filter]
    refine sum_congr rfl fun J _ => ?_
    simp only [hg, card_eq_zero, ← not_nonempty_iff_eq_empty]
    by_cases hJ : J.Nonempty <;> simp [hJ]
  rw [e1, sum_powerset_apply_card, card_univ, Fintype.card_fin]
  have e2 : range (n + 1) = insert 0 (Icc 1 n) := by
    ext m; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [e2, sum_insert (by simp)]
  simp only [hg, if_pos rfl, smul_zero, zero_add]
  refine sum_le_sum fun j hj => ?_
  have hj0 : j ≠ 0 := by have := (mem_Icc.1 hj).1; omega
  rw [if_neg hj0, nsmul_eq_mul, mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hL j)
  rw [mul_comm (c ^ j)]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hc j)
  exact_mod_cast Nat.choose_le_pow n j

namespace MD.Good

variable {D : MD n} (h : D.Good)
include h

theorem dstar_bdd {x : Fin n → ℝ} (hx : x ∈ Dstar D) (j : Fin n) : |x j| ≤ D.κ + D.ρ := by
  rcases hx with ⟨hB, -⟩ | hS
  · linarith [h.cell_bdd hB j, h.hρ0]
  · obtain ⟨J, -, hJ⟩ := Set.mem_iUnion₂.1 hS
    exact h.slab_bdd hJ j

theorem cell_bdd' {x : Fin n → ℝ} (hx : x ∈ cellB D.M) (j : Fin n) : |x j| ≤ D.κ + D.ρ := by
  linarith [h.cell_bdd hx j, h.hρ0]

/-- Points of `B − U(ρ)` outside every piece lie in `B_abs`. -/
theorem rest_sub {Babs : Set (Fin n → ℝ)}
    (hS : {x | x ∈ cellB D.M ∧ D.ζ * n * D.ρ / 3 < ∑ j, if D.ρ / 3 < |x j| then |x j| else 0} ⊆ Babs) :
    (cellB D.M \ Pc D) \ Ucube n D.ρ ⊆ Babs := by
  classical
  rintro x ⟨⟨hB, hP⟩, hU⟩
  by_contra hx
  have hφ : ∑ j, (if D.ρ / 3 < |x j| then |x j| else 0) ≤ D.ζ * n * D.ρ / 3 :=
    not_lt.1 fun hlt => hx (hS ⟨hB, hlt⟩)
  have hIn := h.cover hB hφ
  obtain ⟨J, hJ⟩ := Finset.exists_minimal (s := (univ : Finset (Finset (Fin n))).filter fun K => InJ D K x)
    ⟨_, mem_filter.2 ⟨mem_univ _, hIn⟩⟩
  have hJx : InJ D J x := (mem_filter.1 hJ.1).2
  have hmin : ∀ K, K ⊂ J → ¬ InJ D K x := fun K hK hKx =>
    hK.2 (hJ.2 (mem_filter.2 ⟨mem_univ _, hKx⟩) hK.1)
  rcases J.eq_empty_or_nonempty with rfl | hJne
  · obtain ⟨k, hk⟩ := (InJ_empty D h.hρ0.le h.κpos.le h.hζ0.le x).1 hJx
    have hk0 : k = 0 := by
      have h1 := h.cube_sub_cell hk
      have : x - D.M *ᵥ zv k + D.M *ᵥ zv k ∈ cellB D.M := by rwa [sub_add_cancel]
      exact h.cell_unique h1 this
    rw [hk0, zv_zero, mulVec_zero, sub_zero] at hk
    exact hU hk
  · exact hP (Set.mem_iUnion₂.2 ⟨J, hJne, hJx, hmin⟩)

/-- **The core of `MishaMagic`.** -/
theorem misha_core (hμ : D.μ = ⨆ i, D.M i i) {H : (Fin n → ℝ) → ℂ} (hHm : Measurable H) {C : ℝ}
    (hC : ∀ x, ‖H x‖ ≤ C) (hper : ∀ x (k : Fin n → ℤ), H (x + D.M *ᵥ fun j => (k j : ℝ)) = H x)
    {Babs : Set (Fin n → ℝ)} (hBm : MeasurableSet Babs) (hBsub : Babs ⊆ cellB D.M)
    (hS : {x | x ∈ cellB D.M ∧ D.ζ * n * D.ρ / 3 < ∑ j, if D.ρ / 3 < |x j| then |x j| else 0} ⊆ Babs)
    {L : ℕ → ℝ} (hL : ∀ j, 0 ≤ L j)
    (hT : ∀ J lo hi w, 1 ≤ J.card → Tile D.M D.ρ Babs J lo hi w → ‖sliceInt H J lo hi w‖ ≤ L J.card) :
    ‖∫ x in cellB D.M \ Ucube n D.ρ, H x‖ ≤
      (∫ x in Babs, ‖H x‖) + ∑ J ∈ (univ : Finset (Finset (Fin n))).filter (·.Nonempty),
        (2 * D.κ) ^ J.card * L J.card := by
  classical
  set NE := (univ : Finset (Finset (Fin n))).filter (·.Nonempty) with hNE
  set U := Ucube n D.ρ with hUdef
  set B := cellB D.M with hBdef
  set rest := (B \ Pc D) \ U with hrest
  set SU := ⋃ J ∈ NE, Slab D J with hSU
  set F := errF D.M H Babs with hF
  have hUm : MeasurableSet U := by
    have : U = ⋂ j, {x : Fin n → ℝ | |x j| ≤ D.ρ} := by ext x; simp [hUdef, Ucube]
    rw [this]; exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j).abs measurable_const
  have hBm' : MeasurableSet B := h.measurableSet_cellB
  have hPm := h.measurableSet_Pc
  have hSUm : MeasurableSet SU := Finset.measurableSet_biUnion _ fun J _ => h.measurableSet_slab J
  have hrestm : MeasurableSet rest := (hBm'.diff hPm).diff hUm
  have hFm := measurable_errF D.M hHm hBm
  have hUB : U ⊆ B := h.cube_sub_cell
  have hUP : ∀ x ∈ U, x ∉ Pc D := fun x hx => h.cube_not_pc (k := 0) (by rwa [zv_zero, mulVec_zero, sub_zero])
  have hSUP : SU ⊆ Pc D := fun x hx => by
    obtain ⟨J, hJ, hxJ⟩ := Set.mem_iUnion₂.1 hx
    exact h.slab_sub_pc (mem_filter.1 hJ).2 hxJ
  have hDS : Dstar D = (B \ Pc D) ∪ SU := by
    simp only [Dstar, hSU, hNE, mem_filter, mem_univ, true_and]
    rfl
  have hUD : U ⊆ Dstar D := fun x hx => Or.inl ⟨hUB hx, hUP x hx⟩
  have hDU : Dstar D \ U = rest ∪ SU := by
    rw [hDS]; ext x
    simp only [Set.mem_diff, Set.mem_union, hrest]
    constructor
    · rintro ⟨hx | hx, hxU⟩
      · exact Or.inl ⟨hx, hxU⟩
      · exact Or.inr hx
    · rintro (⟨hx, hxU⟩ | hx)
      · exact ⟨Or.inl hx, hxU⟩
      · exact ⟨Or.inr hx, fun hxU => hUP x hxU (hSUP hx)⟩
  have hdisj : Disjoint rest SU := Set.disjoint_left.2 fun x hx hxS => hx.1.2 (hSUP hxS)
  have hpair : Set.Pairwise (↑NE) (Function.onFun Disjoint fun J => Slab D J) := by
    intro J _ K _ hJK
    exact Set.disjoint_left.2 fun x hxJ hxK =>
      hJK (h.piece_disj (h.slab_sub_piece J hxJ) (h.slab_sub_piece K hxK))
  -- integrability
  have intH : ∀ s : Set (Fin n → ℝ), (∀ x ∈ s, ∀ j, |x j| ≤ D.κ + D.ρ) → IntegrableOn H s :=
    fun s hs => intOn_bdd hs hHm.aestronglyMeasurable hC
  have intF : ∀ s : Set (Fin n → ℝ), (∀ x ∈ s, ∀ j, |x j| ≤ D.κ + D.ρ) → IntegrableOn F s :=
    fun s hs => intOn_bdd hs hFm.aestronglyMeasurable (errF_le D.M hC Babs)
  have bB : ∀ x ∈ B, ∀ j, |x j| ≤ D.κ + D.ρ := fun x hx j => h.cell_bdd' hx j
  have bD : ∀ x ∈ Dstar D, ∀ j, |x j| ≤ D.κ + D.ρ := fun x hx j => h.dstar_bdd hx j
  have bR : ∀ x ∈ rest, ∀ j, |x j| ≤ D.κ + D.ρ := fun x hx => bB x hx.1.1
  have bSU : ∀ x ∈ SU, ∀ j, |x j| ≤ D.κ + D.ρ := fun x hx => bD x (by rw [hDS]; exact Or.inr hx)
  have bSl : ∀ J, ∀ x ∈ Slab D J, ∀ j, |x j| ≤ D.κ + D.ρ := fun J x hx j => h.slab_bdd hx j
  -- (a) change of fundamental domain
  have hinvH : ∀ (g : lat D.M) (x : Fin n → ℝ), H (g +ᵥ x) = H x := by
    rintro ⟨g, hg⟩ x
    obtain ⟨k, rfl⟩ := mem_lat.1 hg
    rw [lat_vadd]; simp only; rw [add_comm]; exact hper x k
  have hinvF : ∀ (g : lat D.M) (x : Fin n → ℝ), F (g +ᵥ x) = F x := by
    rintro ⟨g, hg⟩ x
    obtain ⟨k, rfl⟩ := mem_lat.1 hg
    rw [lat_vadd]; simp only; rw [add_comm, hF]; exact h.errF_add Babs x k
  have eBD : ∫ x in B, H x = ∫ x in Dstar D, H x := h.isFD_cell.setIntegral_eq h.isFD_Dstar hinvH
  have eDiff : ∫ x in B \ U, H x = ∫ x in Dstar D \ U, H x := by
    rw [setIntegral_sdiff hUm (intH B bB) hUB, setIntegral_sdiff hUm (intH _ bD) hUD, eBD]
  -- (b) split `D* − U`
  have eSplit : ∀ G : (Fin n → ℝ) → ℂ, (∀ s : Set (Fin n → ℝ), (∀ x ∈ s, ∀ j, |x j| ≤ D.κ + D.ρ) →
      IntegrableOn G s) → ∫ x in Dstar D \ U, G x = (∫ x in rest, G x) + ∑ J ∈ NE, ∫ x in Slab D J, G x := by
    intro G hG
    rw [hDU, setIntegral_union hdisj hSUm (hG _ bR) (hG _ bSU), hSU,
      integral_biUnion_finset NE (fun J _ => h.measurableSet_slab J) hpair (fun J _ => hG _ (bSl J))]
  have eSplitR : ∫ x in Dstar D \ U, F x = (∫ x in rest, F x) + ∑ J ∈ NE, ∫ x in Slab D J, F x := by
    rw [hDU, setIntegral_union hdisj hSUm (intF _ bR) (intF _ bSU), hSU,
      integral_biUnion_finset NE (fun J _ => h.measurableSet_slab J) hpair (fun J _ => intF _ (bSl J))]
  -- (c) the error terms
  have hrestB : rest ⊆ Babs := h.rest_sub hS
  have eRest : ∫ x in rest, ‖H x‖ = ∫ x in rest, F x := by
    refine setIntegral_congr_fun hrestm fun x hx => ?_
    simp only [hF, errF, h.wrapB_of_mem hx.1.1, Set.indicator_of_mem (hrestB hx)]
  have hFD : ∫ x in Dstar D, F x = ∫ x in Babs, ‖H x‖ := by
    rw [← h.isFD_cell.setIntegral_eq h.isFD_Dstar hinvF]
    have : ∫ x in B, F x = ∫ x in B, Babs.indicator (fun y => ‖H y‖) x :=
      setIntegral_congr_fun hBm' fun x hx => by simp only [hF, errF, h.wrapB_of_mem hx]
    rw [this, setIntegral_indicator hBm, Set.inter_eq_right.2 hBsub]
  have hFnn : ∀ x, 0 ≤ F x := fun x => errF_nonneg _ _ _ _
  have hErr : (∫ x in rest, ‖H x‖) + ∑ J ∈ NE, ∫ x in Slab D J, F x ≤ ∫ x in Babs, ‖H x‖ := by
    rw [eRest, ← eSplitR, ← hFD]
    exact setIntegral_mono_set (intF _ bD) (ae_of_all _ fun x => hFnn x)
      (Filter.Eventually.of_forall fun x hx => hx.1)
  -- (d) assemble
  have hslab : ∀ J ∈ NE, ‖∫ x in Slab D J, H x‖ ≤ (2 * D.κ) ^ J.card * L J.card + ∫ x in Slab D J, F x := by
    intro J hJ
    have hJne := (mem_filter.1 hJ).2
    exact h.slab_bound hμ hHm hC hper hBm (hL _) hJne fun lo hi w ht =>
      hT J lo hi w (card_pos.2 hJne) ht
  rw [eDiff, eSplit H intH]
  calc ‖(∫ x in rest, H x) + ∑ J ∈ NE, ∫ x in Slab D J, H x‖
      ≤ ‖∫ x in rest, H x‖ + ∑ J ∈ NE, ‖∫ x in Slab D J, H x‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ (∫ x in rest, ‖H x‖) + ∑ J ∈ NE, ((2 * D.κ) ^ J.card * L J.card + ∫ x in Slab D J, F x) :=
        add_le_add (norm_integral_le_integral_norm _) (sum_le_sum hslab)
    _ = ((∫ x in rest, ‖H x‖) + ∑ J ∈ NE, ∫ x in Slab D J, F x) +
          ∑ J ∈ NE, (2 * D.κ) ^ J.card * L J.card := by rw [sum_add_distrib]; ring
    _ ≤ (∫ x in Babs, ‖H x‖) + ∑ J ∈ NE, (2 * D.κ) ^ J.card * L J.card := add_le_add hErr le_rfl

end MD.Good

/-- **[IM] Theorem `MishaMagic`** (Appendix B). If `M` satisfies `(M_property)` and `ζ, ρ` are small enough
(depending only on `κ`; explicitly `ζ ≤ 1/(100κ⁴)`, `ρ ≤ 1/(10κ)`), `H` is bounded, measurable and
`𝓛`-periodic, `B_abs ⊆ B` contains every `x ∈ B` with `Σ_j |x_j| 1_{|x_j| > ρ/3} > ζnρ/3` (`(S_property)`), and
every tile integral is at most `L(|J|)`, then `|∫_{B − U_n(ρ)} H| ≤ ∫_{B_abs} |H| + Σ_{j=1}^n (2κn)^j L(j)`. -/
theorem mishaMagic (κ : ℝ) (hκ : 1 ≤ κ) : ∃ ζs > 0, ∃ ρs > 0, ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
    MProp κ M → ∀ ζ ρ : ℝ, 0 < ζ → ζ ≤ ζs → 0 < ρ → ρ ≤ ρs →
    ∀ H : (Fin n → ℝ) → ℂ, Measurable H → (∃ C, ∀ x, ‖H x‖ ≤ C) →
      (∀ x (k : Fin n → ℤ), H (x + M *ᵥ fun j => (k j : ℝ)) = H x) →
    ∀ Babs : Set (Fin n → ℝ), MeasurableSet Babs → Babs ⊆ cellB M →
      {x | x ∈ cellB M ∧ ζ * n * ρ / 3 < ∑ j, if ρ / 3 < |x j| then |x j| else 0} ⊆ Babs →
    ∀ L : ℕ → ℝ, (∀ j, 0 ≤ L j) →
      (∀ J lo hi w, 1 ≤ J.card → Tile M ρ Babs J lo hi w → ‖sliceInt H J lo hi w‖ ≤ L J.card) →
        ‖∫ x in cellB M \ Ucube n ρ, H x‖ ≤ (∫ x in Babs, ‖H x‖) + ∑ j ∈ Icc 1 n, (2 * κ * n) ^ j * L j := by
  have hκ0 : 0 < κ := by linarith
  refine ⟨1 / (100 * κ ^ 4), by positivity, 1 / (10 * κ), by positivity, ?_⟩
  intro n M hM ζ ρ hζ0 hζ hρ0 hρ H hHm ⟨C, hC⟩ hper Babs hBm hBsub hS L hL hT
  have hRHS : 0 ≤ (∫ x in Babs, ‖H x‖) + ∑ j ∈ Icc 1 n, (2 * κ * n) ^ j * L j :=
    add_nonneg (setIntegral_nonneg hBm fun _ _ => norm_nonneg _)
      (sum_nonneg fun j _ => mul_nonneg (pow_nonneg (by positivity) _) (hL j))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : cellB M \ Ucube 0 ρ = ∅ := by
      ext x; simp [Ucube]
    rw [this, Measure.restrict_empty, integral_zero_measure, norm_zero]
    exact hRHS
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let D : MD n := ⟨M, κ, ⨆ i, M i i, ζ, ρ⟩
  have hD : D.Good :=
    { mp := hM
      hκ := hκ
      hμ := fun i => le_ciSup (f := fun i => M i i) (Set.finite_range _).bddAbove i
      hμκ := ciSup_le fun i => (hM.diag i).2
      hn := hn
      hζ0 := hζ0
      hζ := hζ
      hρ0 := hρ0
      hρ := hρ }
  have := hD.misha_core (D := D) rfl hHm hC hper hBm hBsub hS hL hT
  exact this.trans (add_le_add le_rfl (sum_nonempty_le (2 * κ) (by positivity) L hL))

end MishaAux

end RegularSampling.IM
