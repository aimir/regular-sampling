/-
  [IM] (arXiv:2508.18731) §4.2, Lemma `thirdcut` (notes/im_explicit.md, Lemma CUT3 and Correction 4): near `0`, where at
  least `m − m^{1−ε/2}` coordinates satisfy `|θ_j| ≤ ηρ/2` and `Σ_{|θ_j| > ηρ} θ_j² > b m^{−σ}Λ^{−1}`, the integral of
  `|F_β|` is `O(m^{−p}) |J₀|`.
-/
import RegularSampling.Analysis.IMProof.Cuts
import RegularSampling.Analysis.IMProof.SubHost

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MeasureTheory

variable {m : ℕ}

/-- `Σ_{j ∈ M(x, t)} x_j²`, where `M(x, t) = {j : |x_j| > t}`. -/
noncomputable def sqOut (t : ℝ) (x : Fin m → ℝ) : ℝ := ∑ j, if t < |x j| then x j ^ 2 else 0

theorem measurable_sqOut (t : ℝ) : Measurable (sqOut t : (Fin m → ℝ) → ℝ) := by
  unfold sqOut
  refine Finset.measurable_sum _ fun j _ => ?_
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const

/-- [IM] Lemma `thirdcut`'s region `𝓑‴`: at least `m − g` coordinates with `|θ_j| ≤ t/2`, and
`Σ_{|θ_j| > t} θ_j² > cap` (`t = ηρ`, `g = m^{1−ε/2}`, `cap = b m^{−σ}Λ^{−1}`). -/
noncomputable def Bcut3 (m : ℕ) (t g cap : ℝ) : Set (Fin m → ℝ) :=
  FourierAux.box ∩ {θ | (m : ℝ) - g ≤ (univ.filter fun j => |θ j| ≤ t / 2).card ∧ cap < sqOut t θ}

theorem measurableSet_Bcut3 (t g cap : ℝ) : MeasurableSet (Bcut3 m t g cap) := by
  refine measurableSet_box.inter ?_
  rw [Set.setOf_and]
  refine MeasurableSet.inter ?_ (measurableSet_lt measurable_const (measurable_sqOut t))
  have hc : Measurable fun θ : Fin m → ℝ => ((univ.filter fun j => |θ j| ≤ t / 2).card : ℝ) :=
    measurable_from_nat.comp (measurable_card_filter _ fun j => measurableSet_le (by fun_prop) measurable_const)
  exact measurableSet_le measurable_const hc

theorem norm_Fbeta_le_one (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (θ : Fin m → ℝ) :
    ‖FourierAux.Fbeta G y β θ‖ ≤ 1 := by
  unfold FourierAux.Fbeta
  rw [norm_mul, norm_prod]
  have h2 : ‖Complex.exp (-(Complex.I * ∑ j, (y j : ℂ) * θ j))‖ = 1 := by
    have : -(Complex.I * ∑ j, (y j : ℂ) * θ j) = ((-(∑ j, (y j : ℝ) * θ j) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [h2, mul_one]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun q _ => ?_
  have hl := lam_mem β q.1 q.2
  have h := ElemAux.norm_factor_le hl.1.le hl.2.le (θ q.1 + θ q.2)
  have hc : (Complex.I * (↑(θ q.1) + ↑(θ q.2)) : ℂ) = Complex.I * ((θ q.1 + θ q.2 : ℝ) : ℂ) := by push_cast; ring
  rw [hc]
  refine h.trans (Real.exp_le_one_iff.mpr ?_)
  have := Real.cos_le_one (θ q.1 + θ q.2)
  have : 0 ≤ lam β q.1 q.2 * (1 - lam β q.1 q.2) := mul_nonneg hl.1.le (by linarith [hl.2])
  nlinarith

theorem Fbeta_add_two_pi (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (θ : Fin m → ℝ) (k : Fin m → ℤ) :
    FourierAux.Fbeta G y β (θ + fun j => (k j : ℝ) * (2 * Real.pi)) = FourierAux.Fbeta G y β θ := by
  have h1 : ∀ q : Fin m × Fin m, Complex.exp (Complex.I * ((((θ + fun j => (k j : ℝ) * (2 * Real.pi)) q.1 : ℝ) : ℂ) +
      (((θ + fun j => (k j : ℝ) * (2 * Real.pi)) q.2 : ℝ) : ℂ))) = Complex.exp (Complex.I * ((θ q.1 : ℂ) + θ q.2)) := by
    intro q
    have : Complex.I * ((((θ + fun j => (k j : ℝ) * (2 * Real.pi)) q.1 : ℝ) : ℂ) +
        (((θ + fun j => (k j : ℝ) * (2 * Real.pi)) q.2 : ℝ) : ℂ)) =
        Complex.I * ((θ q.1 : ℂ) + θ q.2) + ((k q.1 + k q.2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [Pi.add_apply]; push_cast; ring
    rw [this, Complex.exp_periodic.int_mul _ _]
  have h2 : Complex.exp (-(Complex.I * ∑ j, (y j : ℂ) * (((θ + fun j => (k j : ℝ) * (2 * Real.pi)) j : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * ∑ j, (y j : ℂ) * θ j)) := by
    have : -(Complex.I * ∑ j, (y j : ℂ) * (((θ + fun j => (k j : ℝ) * (2 * Real.pi)) j : ℝ) : ℂ)) =
        -(Complex.I * ∑ j, (y j : ℂ) * θ j) + ((-∑ j, (y j : ℤ) * k j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [Pi.add_apply]; push_cast
      rw [mul_sum, mul_sum, neg_mul, sum_mul, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_neg_distrib,
        ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_; ring
    rw [this, Complex.exp_periodic.int_mul _ _]
  simp only [FourierAux.Fbeta, h1, h2]

/-! ### The pointwise bound -/

theorem ec_symm_apply (S : Finset (Fin m)) {j : Fin m} (hj : j ∉ S) :
    ec S ((eS S).symm ⟨j, mem_compl.2 hj⟩) = j := by
  simp [ec]

/-- The edges of `G` inside `Sᶜ` are the images of the edges of the restricted host. -/
theorem edges_compl_eq (G : Host m) (S : Finset (Fin m)) :
    (FourierAux.edges G).filter (fun p => p.1 ∉ S ∧ p.2 ∉ S) =
      (FourierAux.edges (induceHost G (ec S))).map
        ⟨fun q => (ec S q.1, ec S q.2), fun q q' h => by
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (ec_injective S h.1) (ec_injective S h.2)⟩ := by
  ext p
  simp only [mem_filter, mem_map, FourierAux.mem_edges, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨hlt, hadj⟩, h1, h2⟩
    refine ⟨((eS S).symm ⟨p.1, mem_compl.2 h1⟩, (eS S).symm ⟨p.2, mem_compl.2 h2⟩), ⟨?_, ?_⟩, ?_⟩
    · have := (ec_strictMono S).lt_iff_lt (a := (eS S).symm ⟨p.1, mem_compl.2 h1⟩)
        (b := (eS S).symm ⟨p.2, mem_compl.2 h2⟩)
      rw [ec_symm_apply S h1, ec_symm_apply S h2] at this
      exact this.1 hlt
    · show G.adj (ec S _) (ec S _) = true
      rw [ec_symm_apply S h1, ec_symm_apply S h2]; exact hadj
    · show (ec S _, ec S _) = p
      rw [ec_symm_apply S h1, ec_symm_apply S h2]
  · rintro ⟨q, ⟨hlt, hadj⟩, rfl⟩
    exact ⟨⟨ec_strictMono S hlt, hadj⟩, ec_not_mem S _, ec_not_mem S _⟩

/-- One edge from a large coordinate `θ_j` (`t < |θ_j| ≤ π`) to a small one (`|θ_k| ≤ t/2`): the pair sum is at
distance `≥ |θ_j|/2` from `2πℤ`. -/
theorem pair_sep {t a b : ℝ} (ht : 0 ≤ t) (htπ : t ≤ Real.pi) (ha : t < |a|) (haπ : |a| ≤ Real.pi)
    (hb : |b| ≤ t / 2) : ∃ z : ℤ, |a + b - 2 * Real.pi * z| ≤ Real.pi ∧ |a| / 2 ≤ |a + b - 2 * Real.pi * z| := by
  have hπ := Real.pi_pos
  rcases le_or_gt 0 a with h0 | h0
  · rw [abs_of_nonneg h0] at ha haπ ⊢
    have hb' := abs_le.1 hb
    by_cases hx : a + b ≤ Real.pi
    · refine ⟨0, ?_, ?_⟩ <;> simp only [Int.cast_zero, mul_zero, sub_zero] <;>
        rw [abs_of_nonneg (by linarith)] <;> linarith
    · refine ⟨1, ?_, ?_⟩ <;> simp only [Int.cast_one, mul_one] <;>
        rw [abs_of_neg (by linarith)] <;> linarith
  · rw [abs_of_neg h0] at ha haπ ⊢
    have hb' := abs_le.1 hb
    by_cases hx : -Real.pi ≤ a + b
    · refine ⟨0, ?_, ?_⟩ <;> simp only [Int.cast_zero, mul_zero, sub_zero] <;>
        rw [abs_of_nonpos (by linarith)] <;> linarith
    · refine ⟨-1, ?_, ?_⟩ <;> simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, sub_neg_eq_add] <;>
        rw [abs_of_pos (by linarith)] <;> linarith

/-- **Pointwise bound on `𝓑‴`** (notes/im_explicit.md, CUT3 (1)): with `S = {j : |θ_j| > t}`, `U₁ = {j : |θ_j| ≤ t/2}`
and `φ = θ ∘ ec S`, `|F_β(θ)| ≤ exp(−(w_lo/(2π²))(|U₁| − 3) Σ_{j∈S} θ_j²) · exp(−φᵀQ'φ/2 + V(φ))`. -/
theorem norm_Fbeta_le_third (G : Host m) (hG : G.IsNearComplete 2) (y : Fin m → ℕ) (β θ : Fin m → ℝ)
    (S : Finset (Fin m)) {wlo t : ℝ} (hwlo0 : 0 ≤ wlo) (hw : ∀ j k, wlo ≤ lam β j k * (1 - lam β j k))
    (ht : 0 ≤ t) (htπ : t ≤ Real.pi) (hθ : θ ∈ FourierAux.box) (hS : ∀ j, j ∈ S ↔ t < |θ j|) :
    ‖FourierAux.Fbeta G y β θ‖ ≤
      Real.exp (-(wlo / (2 * Real.pi ^ 2) * (((univ.filter fun j => |θ j| ≤ t / 2).card : ℝ) - 3) *
        ∑ j ∈ S, θ j ^ 2)) *
      Real.exp (-(GaussAux.qf (Qw (induceHost G (ec S)) (β ∘ ec S)) (fun a => θ (ec S a))) / 2 +
        Vq (induceHost G (ec S)) (β ∘ ec S) (fun a => θ (ec S a))) := by
  classical
  set f : Fin m × Fin m → ℂ := fun p =>
    1 + (lam β p.1 p.2 : ℂ) * (Complex.exp (Complex.I * (θ p.1 + θ p.2)) - 1) with hf
  have hfe : ∀ p, f p = 1 + (lam β p.1 p.2 : ℂ) * (Complex.exp (Complex.I * ((θ p.1 + θ p.2 : ℝ) : ℂ)) - 1) :=
    fun p => by simp only [hf]; push_cast; ring_nf
  have hf1 : ∀ p, ‖f p‖ ≤ 1 := fun p => by
    have hl := lam_mem β p.1 p.2
    have h := ElemAux.norm_factor_le hl.1.le hl.2.le (θ p.1 + θ p.2)
    rw [hfe]
    refine h.trans ?_
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (mul_nonneg hl.1.le (by linarith [hl.2])) (by linarith [Real.cos_le_one (θ p.1 + θ p.2)])
  have hFe : ‖FourierAux.Fbeta G y β θ‖ = ∏ p ∈ FourierAux.edges G, ‖f p‖ := by
    unfold FourierAux.Fbeta
    rw [norm_mul, norm_prod]
    have h2 : ‖Complex.exp (-(Complex.I * ∑ j, (y j : ℂ) * θ j))‖ = 1 := by
      have : -(Complex.I * ∑ j, (y j : ℂ) * θ j) = ((-(∑ j, (y j : ℝ) * θ j) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h2, mul_one]
  set U₁ := univ.filter fun j => |θ j| ≤ t / 2 with hU₁
  set c := wlo / (2 * Real.pi ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  set sp : Fin m × Fin m → Fin m := fun p => if p.1 ∈ S then p.1 else p.2 with hsp
  set cross : Fin m × Fin m → Prop := fun p => (p.1 ∈ S ∧ p.2 ∈ U₁) ∨ (p.1 ∈ U₁ ∧ p.2 ∈ S) with hcross
  set E₁ := (FourierAux.edges G).filter (fun p => p.1 ∉ S ∧ p.2 ∉ S) with hE₁
  set E₂ := (FourierAux.edges G).filter cross with hE₂
  have hθπ : ∀ j, |θ j| ≤ Real.pi := fun j => abs_le.2 (hθ j (Set.mem_univ _))
  have hU₁S : ∀ j ∈ U₁, j ∉ S := fun j hj hjS => by
    have h1 := (mem_filter.1 hj).2
    have h2 := (hS j).1 hjS
    linarith
  -- the edges inside `Sᶜ`
  have hE₁b : ∏ p ∈ E₁, ‖f p‖ ≤ Real.exp (-(GaussAux.qf (Qw (induceHost G (ec S)) (β ∘ ec S))
      (fun a => θ (ec S a))) / 2 + Vq (induceHost G (ec S)) (β ∘ ec S) (fun a => θ (ec S a))) := by
    have hb : ∀ p, ‖f p‖ ≤ Real.exp (-(lam β p.1 p.2 * (1 - lam β p.1 p.2)) * (θ p.1 + θ p.2) ^ 2 / 2 +
        lam β p.1 p.2 * (1 - lam β p.1 p.2) * (θ p.1 + θ p.2) ^ 4 / 24) := fun p => by
      have hl := lam_mem β p.1 p.2
      rw [hfe]; exact ElemAux.boring_b hl.1.le hl.2.le _
    refine (prod_le_prod₀ (fun p _ => norm_nonneg _) (fun p _ => hb p)).trans (le_of_eq ?_)
    rw [hE₁, edges_compl_eq, prod_map, ← Real.exp_sum, qf_Qw, Vq]
    congr 1
    rw [neg_div, sum_div, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    show -(lam β (ec S q.1) (ec S q.2) * (1 - lam β (ec S q.1) (ec S q.2))) *
        (θ (ec S q.1) + θ (ec S q.2)) ^ 2 / 2 +
      lam β (ec S q.1) (ec S q.2) * (1 - lam β (ec S q.1) (ec S q.2)) * (θ (ec S q.1) + θ (ec S q.2)) ^ 4 / 24 =
      -(lam β (ec S q.1) (ec S q.2) * (1 - lam β (ec S q.1) (ec S q.2)) * (θ (ec S q.1) + θ (ec S q.2)) ^ 2 / 2) +
      lam β (ec S q.1) (ec S q.2) * (1 - lam β (ec S q.1) (ec S q.2)) * (θ (ec S q.1) + θ (ec S q.2)) ^ 4 / 24
    ring
  -- the edges from `S` to `U₁`
  have hpair : ∀ p ∈ E₂, ‖f p‖ ≤ Real.exp (-(c * θ (sp p) ^ 2)) := fun p hp => by
    rw [hE₂, mem_filter] at hp
    obtain ⟨-, hcr⟩ := hp
    have hl := lam_mem β p.1 p.2
    have hw0 : 0 ≤ lam β p.1 p.2 * (1 - lam β p.1 p.2) := mul_nonneg hl.1.le (by linarith [hl.2])
    obtain ⟨z, hz1, hz2⟩ : ∃ z : ℤ, |θ p.1 + θ p.2 - 2 * Real.pi * z| ≤ Real.pi ∧
        |θ (sp p)| / 2 ≤ |θ p.1 + θ p.2 - 2 * Real.pi * z| := by
      rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hsp1 : sp p = p.1 := by simp only [hsp, h1, if_true]
        rw [hsp1]
        exact pair_sep ht htπ ((hS _).1 h1) (hθπ _) (mem_filter.1 h2).2
      · have hsp1 : sp p = p.2 := by simp only [hsp, hU₁S _ h1, if_false]
        rw [hsp1]
        obtain ⟨z, hz⟩ := pair_sep ht htπ ((hS _).1 h2) (hθπ _) (mem_filter.1 h1).2
        exact ⟨z, by rw [add_comm]; exact hz⟩
    rw [hfe]
    refine (ElemAux.boring_a hl.1.le hl.2.le (θ p.1 + θ p.2) z hz1).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have hsq : θ (sp p) ^ 2 / 4 ≤ (θ p.1 + θ p.2 - 2 * Real.pi * z) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hz2 2
      rw [div_pow, sq_abs, sq_abs] at this
      linarith
    have hπ : 0 < 2 / Real.pi ^ 2 := by positivity
    calc c * θ (sp p) ^ 2 = 2 / Real.pi ^ 2 * wlo * (θ (sp p) ^ 2 / 4) := by
          rw [hc]; field_simp; ring
      _ ≤ 2 / Real.pi ^ 2 * (lam β p.1 p.2 * (1 - lam β p.1 p.2)) * (θ p.1 + θ p.2 - 2 * Real.pi * z) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hw p.1 p.2) hπ.le) hsq (by positivity) (mul_nonneg hπ.le hw0)
  have hcount : ((U₁.card : ℝ) - 3) * ∑ j ∈ S, θ j ^ 2 ≤ ∑ p ∈ E₂, θ (sp p) ^ 2 := by
    have hmaps : ∀ p ∈ E₂, sp p ∈ S := fun p hp => by
      rw [hE₂, mem_filter] at hp
      rcases hp.2 with ⟨h1, _⟩ | ⟨h1, h2⟩
      · simp only [hsp, h1, if_true]
      · simp only [hsp, hU₁S _ h1, if_false]; exact h2
    rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hfib : ∑ p ∈ E₂.filter (fun p => sp p = j), θ (sp p) ^ 2 =
        ((E₂.filter (fun p => sp p = j)).card : ℝ) * θ j ^ 2 := by
      rw [sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], sum_const, nsmul_eq_mul]
    rw [hfib]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    -- `#{p ∈ E₂ : sp p = j} ≥ #(U₁ ∩ N(j)) ≥ |U₁| − 3`
    set Nj := univ.filter fun k => G.adj j k = true with hNj
    have hNj : m ≤ Nj.card + 3 := hostDeg_ge G hG j
    have hinter : (U₁.card : ℝ) - 3 ≤ (U₁ ∩ Nj).card := by
      have h1 := card_union_add_card_inter U₁ Nj
      have h2 : (U₁ ∪ Nj).card ≤ m := (card_le_univ _).trans (by simp)
      have h3 : U₁.card ≤ (U₁ ∩ Nj).card + 3 := by omega
      have : (U₁.card : ℝ) ≤ (U₁ ∩ Nj).card + 3 := by exact_mod_cast h3
      linarith
    refine hinter.trans ?_
    have hjU : j ∉ U₁ := fun h => hU₁S j h hj
    set ord : Fin m → Fin m × Fin m := fun k => if j < k then (j, k) else (k, j) with hord
    have hinj : Set.InjOn ord (U₁ ∩ Nj : Finset (Fin m)) := fun k _ k' _ h => by
      simp only [hord] at h
      split_ifs at h <;> simp only [Prod.mk.injEq] at h
      · exact h.2
      · exact h.2.trans h.1
      · exact h.1.trans h.2
      · exact h.1
    have hmapsto : Set.MapsTo ord (U₁ ∩ Nj : Finset (Fin m)) (E₂.filter (fun p => sp p = j) : Finset _) :=
      fun k hk => by
        have hk' := mem_inter.1 hk
        have hkU : k ∈ U₁ := hk'.1
        have hkadj : G.adj j k = true := (mem_filter.1 hk'.2).2
        have hjk : j ≠ k := fun e => hjU (e ▸ hkU)
        have hkS : k ∉ S := hU₁S k hkU
        rw [Finset.mem_coe, mem_filter, hE₂, mem_filter, FourierAux.mem_edges]
        by_cases h : j < k
        · have e : ord k = (j, k) := if_pos h
          rw [e]
          refine ⟨⟨⟨h, hkadj⟩, Or.inl ⟨hj, hkU⟩⟩, ?_⟩
          simp [hsp, hj]
        · have h' : k < j := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hjk)
          have e : ord k = (k, j) := if_neg h
          rw [e]
          refine ⟨⟨⟨h', by rw [G.symm]; exact hkadj⟩, Or.inr ⟨hkU, hj⟩⟩, ?_⟩
          simp [hsp, hkS]
    exact_mod_cast card_le_card_of_injOn ord hmapsto hinj
  have hE₂b : ∏ p ∈ E₂, ‖f p‖ ≤ Real.exp (-(c * ((U₁.card : ℝ) - 3) * ∑ j ∈ S, θ j ^ 2)) := by
    calc ∏ p ∈ E₂, ‖f p‖ ≤ ∏ p ∈ E₂, Real.exp (-(c * θ (sp p) ^ 2)) :=
          prod_le_prod₀ (fun p _ => norm_nonneg _) hpair
      _ = Real.exp (-(c * ∑ p ∈ E₂, θ (sp p) ^ 2)) := by
          rw [← Real.exp_sum, mul_sum, ← sum_neg_distrib]
      _ ≤ Real.exp (-(c * ((U₁.card : ℝ) - 3) * ∑ j ∈ S, θ j ^ 2)) := by
          rw [Real.exp_le_exp, neg_le_neg_iff, mul_assoc]
          exact mul_le_mul_of_nonneg_left hcount hc0
  -- assemble
  have hsub : E₂ ⊆ (FourierAux.edges G).filter (fun p => ¬(p.1 ∉ S ∧ p.2 ∉ S)) := fun p hp => by
    rw [hE₂, mem_filter] at hp
    rw [mem_filter]
    refine ⟨hp.1, fun h => ?_⟩
    rcases hp.2 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h.1 h1
    · exact h.2 h2
  have hrest : ∏ p ∈ (FourierAux.edges G).filter (fun p => ¬(p.1 ∉ S ∧ p.2 ∉ S)), ‖f p‖ ≤ ∏ p ∈ E₂, ‖f p‖ := by
    rw [← prod_sdiff hsub]
    have h1 : ∏ p ∈ (FourierAux.edges G).filter (fun p => ¬(p.1 ∉ S ∧ p.2 ∉ S)) \ E₂, ‖f p‖ ≤ 1 :=
      prod_le_one₀ (fun p _ => norm_nonneg _) (fun p _ => hf1 p)
    calc (∏ p ∈ (FourierAux.edges G).filter (fun p => ¬(p.1 ∉ S ∧ p.2 ∉ S)) \ E₂, ‖f p‖) * ∏ p ∈ E₂, ‖f p‖
        ≤ 1 * ∏ p ∈ E₂, ‖f p‖ := mul_le_mul_of_nonneg_right h1 (prod_nonneg fun p _ => norm_nonneg _)
      _ = _ := one_mul _
  rw [hFe, ← prod_filter_mul_prod_filter_not (FourierAux.edges G) (fun p => p.1 ∉ S ∧ p.2 ∉ S), ← hE₁, mul_comm]
  exact mul_le_mul (hrest.trans hE₂b) hE₁b (prod_nonneg fun p _ => norm_nonneg _) (Real.exp_pos _).le

theorem sum_subtype_S (S : Finset (Fin m)) (θ : Fin m → ℝ) :
    ∑ i : {i : Fin m // ¬ i ∉ S}, θ i ^ 2 = ∑ j ∈ S, θ j ^ 2 := by
  rw [Finset.sum_subtype (p := fun i => ¬ i ∉ S) S (fun x => by simp)]

/-- **One set `S`** (notes/im_explicit.md, CUT3 (1)–(3)): on the part of `𝓑‴` where `{j : |θ_j| > t} = S`, `|F_β|` is
dominated by a product function whose integral is `e^{−κ(cap + |S|t²)/3} (3π/κ)^{|S|/2} e^{K/L}` times the restricted
Gaussian integral, which `gauss_compare` bounds by `∫ e^{−θᵀQθ/2}`. -/
theorem thirdcut_piece (G : Host m) (hG : G.IsNearComplete 2) (y : Fin m → ℕ) (β : Fin m → ℝ)
    (S : Finset (Fin m)) {wlo whi t g cap κ KQ L : ℝ} (hwlo : 0 < wlo)
    (hw : ∀ j k, wlo ≤ lam β j k * (1 - lam β j k) ∧ lam β j k * (1 - lam β j k) ≤ whi)
    (ht : 0 ≤ t) (htπ : t ≤ Real.pi) (hκ : 0 < κ) (hκle : κ ≤ wlo / (2 * Real.pi ^ 2) * ((m : ℝ) - g - 3))
    (hcap : 0 ≤ cap) (hN : 12 ≤ (Sᶜ).card)
    (hQ : ∫ φ in Set.univ.pi (fun _ : Fin (Sᶜ).card => Set.Icc (-t) t),
        Real.exp (-(GaussAux.qf (Qw (induceHost G (ec S)) (β ∘ ec S)) φ) / 2 + Vq (induceHost G (ec S)) (β ∘ ec S) φ) ≤
      Real.exp (KQ / L) * ∫ φ, GaussAux.gw (Qw (induceHost G (ec S)) (β ∘ ec S)) φ) :
    ∃ M : (Fin m → ℝ) → ENNReal, Measurable M ∧
      (∀ θ ∈ Bcut3 m t g cap, (∀ j, j ∈ S ↔ t < |θ j|) → ENNReal.ofReal ‖FourierAux.Fbeta G y β θ‖ ≤ M θ) ∧
      ∫⁻ θ, M θ ≤ ENNReal.ofReal (Real.exp (-(κ / 3 * (cap + S.card * t ^ 2))) * Real.sqrt (3 * Real.pi / κ) ^ S.card *
        (Real.exp (KQ / L) * (Real.exp (whi / wlo * S.card) * Real.sqrt (2 * whi * m / (2 * Real.pi)) ^ S.card *
          ∫ θ, GaussAux.gw (Qw G β) θ))) := by
  classical
  set N := (Sᶜ).card with hNdef
  set s := S.card with hsdef
  set Q' := Qw (induceHost G (ec S)) (β ∘ ec S) with hQ'
  set box : Set (Fin N → ℝ) := Set.univ.pi (fun _ : Fin N => Set.Icc (-t) t) with hbox
  set Gq : (Fin N → ℝ) → ℝ := fun φ => Real.exp (-(GaussAux.qf Q' φ) / 2 + Vq (induceHost G (ec S)) (β ∘ ec S) φ)
    with hGq
  set K₀ := Real.exp (-(κ / 3 * (cap + s * t ^ 2))) with hK₀
  set P : ({i : Fin m // ¬ i ∉ S} → ℝ) → ℝ := fun x => ∏ i, Real.exp (-(κ / 3 * x i ^ 2)) with hP
  set B : (Fin N → ℝ) → ℝ := box.indicator Gq with hB
  have hP0 : ∀ x, 0 ≤ P x := fun x => prod_nonneg fun i _ => (Real.exp_pos _).le
  have hB0 : ∀ φ, 0 ≤ B φ := fun φ => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) φ
  have hboxm : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hGqc : Continuous Gq := by simp only [hGq, Vq, GaussAux.qf]; fun_prop
  have hPm : Measurable P := Finset.measurable_prod _ fun i _ => by fun_prop
  have hBm : Measurable B := hGqc.measurable.indicator hboxm
  refine ⟨fun θ => ENNReal.ofReal K₀ * (ENNReal.ofReal (P (fun i => θ i)) * ENNReal.ofReal (B (fun a => θ (ec S a)))),
    ?_, fun θ hθ hS => ?_, ?_⟩
  · exact measurable_const.mul ((ENNReal.measurable_ofReal.comp (hPm.comp (measurable_pi_iff.mpr fun i =>
      measurable_pi_apply _))).mul (ENNReal.measurable_ofReal.comp (hBm.comp (measurable_pi_iff.mpr fun a =>
        measurable_pi_apply _))))
  · -- the pointwise bound
    beta_reduce
    obtain ⟨hbox3, hcnt, hsq⟩ := hθ
    have hwlo' : ∀ j k, wlo ≤ lam β j k * (1 - lam β j k) := fun j k => (hw j k).1
    have hF := norm_Fbeta_le_third G hG y β θ S hwlo.le hwlo' ht htπ hbox3 hS
    set U := ((univ.filter fun j => |θ j| ≤ t / 2).card : ℝ) with hU
    set Ss := ∑ j ∈ S, θ j ^ 2 with hSs
    have hS0 : 0 ≤ Ss := sum_nonneg fun j _ => sq_nonneg _
    have hsqS : sqOut t θ = Ss := by
      unfold sqOut
      rw [hSs, ← sum_filter]
      congr 1; ext j; simp [hS j]
    have hcapS : cap < Ss := hsqS ▸ hsq
    have hst : (s : ℝ) * t ^ 2 ≤ Ss := by
      have e : (s : ℝ) * t ^ 2 = ∑ _j ∈ S, t ^ 2 := by rw [sum_const, nsmul_eq_mul]
      rw [e, hSs]
      refine sum_le_sum fun j hj => ?_
      have := (hS j).1 hj
      have h2 := pow_le_pow_left₀ ht this.le 2
      rwa [sq_abs] at h2
    have hrate : κ * Ss ≤ wlo / (2 * Real.pi ^ 2) * (U - 3) * Ss := by
      refine mul_le_mul_of_nonneg_right (hκle.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) hS0
    have h1 : Real.exp (-(wlo / (2 * Real.pi ^ 2) * (U - 3) * Ss)) ≤ K₀ * P (fun i => θ i) := by
      simp only [hK₀, hP]
      rw [← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp]
      have e : ∑ i : {i : Fin m // ¬ i ∉ S}, -(κ / 3 * θ i ^ 2) = -(κ / 3 * Ss) := by
        rw [sum_neg_distrib, ← mul_sum, sum_subtype_S]
      rw [e]
      nlinarith
    have h2 : Gq (fun a => θ (ec S a)) = B (fun a => θ (ec S a)) := by
      rw [hB, Set.indicator_of_mem]
      intro a _
      have hna : ec S a ∉ S := ec_not_mem S a
      have := mt (hS (ec S a)).2 hna
      exact abs_le.1 (not_lt.1 this)
    have hF' : ‖FourierAux.Fbeta G y β θ‖ ≤ K₀ * P (fun i => θ i) * B (fun a => θ (ec S a)) := by
      refine hF.trans ?_
      rw [← h2]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    calc ENNReal.ofReal ‖FourierAux.Fbeta G y β θ‖ ≤ ENNReal.ofReal (K₀ * P (fun i => θ i) * B (fun a => θ (ec S a))) :=
          ENNReal.ofReal_le_ofReal hF'
      _ = _ := by
          rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (hP0 _)), ENNReal.ofReal_mul (Real.exp_pos _).le,
            mul_assoc]
  · -- the integral
    beta_reduce
    have hsplit := lintegral_split S (fun x => ENNReal.ofReal (P x)) (fun φ => ENNReal.ofReal (B φ))
      (ENNReal.measurable_ofReal.comp hPm) (ENNReal.measurable_ofReal.comp hBm)
    have hm : Measurable fun θ : Fin m → ℝ =>
        ENNReal.ofReal (P fun i => θ i) * ENNReal.ofReal (B fun a => θ (ec S a)) :=
      (ENNReal.measurable_ofReal.comp (hPm.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply _))).mul
        (ENNReal.measurable_ofReal.comp (hBm.comp (measurable_pi_iff.mpr fun a => measurable_pi_apply _)))
    rw [lintegral_const_mul _ hm, hsplit]
    have hPint : ∫⁻ x, ENNReal.ofReal (P x) = ENNReal.ofReal (Real.sqrt (3 * Real.pi / κ) ^ s) := by
      have hint : Integrable P :=
        Integrable.fintype_prod (f := fun _ u => Real.exp (-(κ / 3 * u ^ 2))) fun _ => by
          have := integrable_exp_neg_mul_sq (b := κ / 3) (by positivity)
          refine this.congr (Filter.Eventually.of_forall fun u => ?_)
          simp only; congr 1; ring
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hP0), hP,
        integral_fintype_prod_volume_eq_prod (fun _ u => Real.exp (-(κ / 3 * u ^ 2))), prod_const]
      have hcard : Fintype.card {i : Fin m // ¬ i ∉ S} = s := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp
      have h1d : ∫ u : ℝ, Real.exp (-(κ / 3 * u ^ 2)) = Real.sqrt (3 * Real.pi / κ) := by
        have := integral_gaussian (κ / 3)
        have e : (fun u : ℝ => Real.exp (-(κ / 3 * u ^ 2))) = fun u => Real.exp (-(κ / 3) * u ^ 2) := by
          funext u; congr 1; ring
        rw [e, this]; congr 1; field_simp
      rw [card_univ, hcard, h1d]
    have hBint : ∫⁻ φ, ENNReal.ofReal (B φ) = ENNReal.ofReal (∫ φ in box, Gq φ) := by
      have hint : Integrable B := by
        rw [hB, integrable_indicator_iff hboxm]
        exact hGqc.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hB0), hB,
        integral_indicator hboxm]
    have hK0 : 0 ≤ K₀ := (Real.exp_pos _).le
    rw [hPint, hBint, ← mul_assoc, ← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hGC := gauss_compare hG hwlo (fun j k => hw j k) S hN
    have hI0 : 0 ≤ ∫ φ in box, Gq φ := setIntegral_nonneg hboxm fun _ _ => (Real.exp_pos _).le
    have hpos : 0 ≤ K₀ * Real.sqrt (3 * Real.pi / κ) ^ s := by positivity
    calc K₀ * Real.sqrt (3 * Real.pi / κ) ^ s * ∫ φ in box, Gq φ
        ≤ K₀ * Real.sqrt (3 * Real.pi / κ) ^ s * (Real.exp (KQ / L) * ∫ φ, GaussAux.gw Q' φ) :=
          mul_le_mul_of_nonneg_left hQ hpos
      _ ≤ _ := by gcongr

/-- `Σ_{∅ ≠ S ⊆ [m]} x^{|S|} = (1 + x)^m − 1 ≤ 2mx` when `0 ≤ mx ≤ 1`. -/
theorem sum_pow_card_le {x : ℝ} (hx : 0 ≤ x) (hmx : (m : ℝ) * x ≤ 1) :
    ∑ S ∈ (univ : Finset (Finset (Fin m))).filter (fun S => S.Nonempty), x ^ S.card ≤ 2 * m * x := by
  classical
  have htot : ∑ S ∈ (univ : Finset (Fin m)).powerset, x ^ S.card = (x + 1) ^ m := by
    have := Finset.sum_pow_mul_eq_add_pow x 1 (univ : Finset (Fin m))
    simp only [one_pow, mul_one, card_univ, Fintype.card_fin] at this
    exact this
  have hsplit := sum_filter_add_sum_filter_not ((univ : Finset (Fin m)).powerset) (fun S => S.Nonempty)
    (fun S => x ^ S.card)
  have hempty : ∑ S ∈ (univ : Finset (Fin m)).powerset.filter (fun S => ¬ S.Nonempty), x ^ S.card = 1 := by
    have : (univ : Finset (Fin m)).powerset.filter (fun S => ¬ S.Nonempty) = {∅} := by
      ext S; simp [Finset.not_nonempty_iff_eq_empty]
    rw [this, sum_singleton, card_empty, pow_zero]
  have hU : (univ : Finset (Finset (Fin m))) = (univ : Finset (Fin m)).powerset := by ext; simp
  rw [hU]
  have hexp : (x + 1) ^ m ≤ Real.exp ((m : ℝ) * x) := by
    calc (x + 1) ^ m ≤ Real.exp x ^ m := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) m
      _ = Real.exp ((m : ℝ) * x) := by rw [← Real.exp_nat_mul]
  have hexp2 : Real.exp ((m : ℝ) * x) ≤ 1 + 2 * ((m : ℝ) * x) := by
    have hmx0 : 0 ≤ (m : ℝ) * x := by positivity
    have := Real.abs_exp_sub_one_sub_id_le (x := (m : ℝ) * x) (by rw [abs_of_nonneg hmx0]; exact hmx)
    have := (abs_le.1 this).2
    nlinarith
  linarith

/-- `A m^q e^{−c m^δ} ≤ 1` for large `m`. -/
theorem poly_exp_small (A q c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, A * (m : ℝ) ^ q * Real.exp (-(c * (m : ℝ) ^ δ)) ≤ 1 := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q / δ) c hc
  have h2 : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  have h4 := (h1.comp h2).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (|A| + 1) by positivity))
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 h4
  refine ⟨m₀, fun m hm => ?_⟩
  have h := hm₀ m hm
  simp only [Function.comp] at h
  rw [← Real.rpow_mul (Nat.cast_nonneg m), mul_div_cancel₀ q hδ.ne', neg_mul] at h
  have hpos : 0 ≤ (m : ℝ) ^ q * Real.exp (-(c * (m : ℝ) ^ δ)) := by positivity
  calc A * (m : ℝ) ^ q * Real.exp (-(c * (m : ℝ) ^ δ)) ≤ |A| * ((m : ℝ) ^ q * Real.exp (-(c * (m : ℝ) ^ δ))) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self A)
          (by positivity)) (Real.exp_pos _).le
    _ ≤ |A| * (1 / (|A| + 1)) := mul_le_mul_of_nonneg_left h.le (abs_nonneg _)
    _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith

/-- **Covering `𝓑‴` by the sets `S`**: each point of `𝓑‴` lies in the piece of its own `S = {j : |θ_j| > t}`, which is
nonempty and has at most `g` elements, so `∫_{𝓑‴} |F| ≤ Σ_S` (the bound of `thirdcut_piece`). -/
theorem thirdcut_cover (G : Host m) (hG : G.IsNearComplete 2) (y : Fin m → ℕ) (β : Fin m → ℝ)
    {wlo whi t g cap κ KQ L : ℝ} (hwlo : 0 < wlo)
    (hw : ∀ j k, wlo ≤ lam β j k * (1 - lam β j k) ∧ lam β j k * (1 - lam β j k) ≤ whi)
    (ht : 0 ≤ t) (htπ : t ≤ Real.pi) (hκ : 0 < κ) (hκle : κ ≤ wlo / (2 * Real.pi ^ 2) * ((m : ℝ) - g - 3))
    (hcap : 0 ≤ cap)
    (hN : ∀ S : Finset (Fin m), (S.card : ℝ) ≤ g → 12 ≤ (Sᶜ).card)
    (hQ : ∀ S : Finset (Fin m), (S.card : ℝ) ≤ g →
      ∫ φ in Set.univ.pi (fun _ : Fin (Sᶜ).card => Set.Icc (-t) t),
        Real.exp (-(GaussAux.qf (Qw (induceHost G (ec S)) (β ∘ ec S)) φ) / 2 + Vq (induceHost G (ec S)) (β ∘ ec S) φ) ≤
      Real.exp (KQ / L) * ∫ φ, GaussAux.gw (Qw (induceHost G (ec S)) (β ∘ ec S)) φ) :
    ∫⁻ θ in Bcut3 m t g cap, ENNReal.ofReal ‖FourierAux.Fbeta G y β θ‖ ≤
      ∑ S ∈ (univ : Finset (Finset (Fin m))).filter (fun S => S.Nonempty ∧ (S.card : ℝ) ≤ g),
        ENNReal.ofReal (Real.exp (-(κ / 3 * (cap + S.card * t ^ 2))) * Real.sqrt (3 * Real.pi / κ) ^ S.card *
          (Real.exp (KQ / L) * (Real.exp (whi / wlo * S.card) * Real.sqrt (2 * whi * m / (2 * Real.pi)) ^ S.card *
            ∫ θ, GaussAux.gw (Qw G β) θ))) := by
  classical
  set Sset := (univ : Finset (Finset (Fin m))).filter (fun S => S.Nonempty ∧ (S.card : ℝ) ≤ g) with hSset
  have hpiece : ∀ S ∈ Sset, ∃ Mf : (Fin m → ℝ) → ENNReal, Measurable Mf ∧
      (∀ θ ∈ Bcut3 m t g cap, (∀ j, j ∈ S ↔ t < |θ j|) → ENNReal.ofReal ‖FourierAux.Fbeta G y β θ‖ ≤ Mf θ) ∧
      ∫⁻ θ, Mf θ ≤ ENNReal.ofReal (Real.exp (-(κ / 3 * (cap + S.card * t ^ 2))) *
        Real.sqrt (3 * Real.pi / κ) ^ S.card * (Real.exp (KQ / L) * (Real.exp (whi / wlo * S.card) *
          Real.sqrt (2 * whi * m / (2 * Real.pi)) ^ S.card * ∫ θ, GaussAux.gw (Qw G β) θ))) := fun S hS => by
    have hg := (mem_filter.1 hS).2.2
    exact thirdcut_piece G hG y β S hwlo hw ht htπ hκ hκle hcap (hN S hg) (hQ S hg)
  choose! Mf hMm hMpt hMint using hpiece
  have hcover : ∀ θ ∈ Bcut3 m t g cap,
      ENNReal.ofReal ‖FourierAux.Fbeta G y β θ‖ ≤ ∑ S ∈ Sset, Mf S θ := fun θ hθ => by
    set S₀ := univ.filter fun j => t < |θ j| with hS₀
    have hS₀mem : S₀ ∈ Sset := by
      obtain ⟨_, hcnt, hsq⟩ := hθ
      rw [hSset, mem_filter]
      refine ⟨mem_univ _, ?_, ?_⟩
      · by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have h0 : sqOut t θ = 0 := by
          unfold sqOut
          refine sum_eq_zero fun j _ => if_neg fun h => ?_
          have : j ∈ S₀ := by rw [hS₀, mem_filter]; exact ⟨mem_univ _, h⟩
          rw [hne] at this; exact absurd this (Finset.notMem_empty j)
        linarith
      · have hsub : S₀ ⊆ (univ.filter fun j => |θ j| ≤ t / 2)ᶜ := fun j hj => by
          rw [mem_compl, mem_filter]
          rintro ⟨_, h⟩
          have := (mem_filter.1 hj).2
          linarith
        have h1 := card_le_card hsub
        rw [card_compl, Fintype.card_fin] at h1
        have h2 : ((univ.filter fun j => |θ j| ≤ t / 2).card) ≤ m := (card_le_univ _).trans (by simp)
        have h3 : (S₀.card : ℝ) ≤ (m : ℝ) - (univ.filter fun j => |θ j| ≤ t / 2).card := by
          have := (Nat.cast_le (α := ℝ)).2 h1
          rwa [Nat.cast_sub h2] at this
        linarith
    have hS₀iff : ∀ j, j ∈ S₀ ↔ t < |θ j| := fun j => by rw [hS₀, mem_filter]; simp
    exact (hMpt S₀ hS₀mem θ hθ hS₀iff).trans
      (single_le_sum (f := fun S => Mf S θ) (fun _ _ => zero_le) hS₀mem)
  calc ∫⁻ θ in Bcut3 m t g cap, ENNReal.ofReal ‖FourierAux.Fbeta G y β θ‖
      ≤ ∫⁻ θ in Bcut3 m t g cap, ∑ S ∈ Sset, Mf S θ :=
        setLIntegral_mono (Finset.measurable_sum _ fun S hS => hMm S hS) hcover
    _ ≤ ∫⁻ θ, ∑ S ∈ Sset, Mf S θ := setLIntegral_le_lintegral _ _
    _ = ∑ S ∈ Sset, ∫⁻ θ, Mf S θ := lintegral_finsetSum _ fun S hS => hMm S hS
    _ ≤ _ := sum_le_sum fun S hS => hMint S hS

/-- The bound of one set `S` in closed form: `E · ∫ e^{−θᵀQθ/2} · x^{|S|}` with `E = e^{−c₉ b m^{1−σ} + K/Λ}` and
`x = C₈ e^{−c₉ η² m^{2ε}}`, `c₉ = e^{−6C}/(12π²)`, `C₈ = √12 π e^{6C} e^{e^{12C}}`. -/
theorem thirdcut_bound_eq {Λ M e6 η ρ bb σ ε KQ Ig : ℝ} (hΛ : 0 < Λ) (hM : 0 < M) (he6 : 0 < e6)
    (hρ : Λ * M * ρ ^ 2 = M ^ (2 * ε)) (s : ℕ) :
    Real.exp (-(e6⁻¹ * Λ * M / (4 * Real.pi ^ 2) / 3 * (bb * M ^ (-σ) / Λ + s * (η * ρ) ^ 2))) *
        Real.sqrt (3 * Real.pi / (e6⁻¹ * Λ * M / (4 * Real.pi ^ 2))) ^ s *
        (Real.exp (KQ / Λ) * (Real.exp (e6 * Λ / (e6⁻¹ * Λ) * s) *
          Real.sqrt (2 * (e6 * Λ) * M / (2 * Real.pi)) ^ s * Ig)) =
      Real.exp (-(e6⁻¹ / (12 * Real.pi ^ 2) * bb * M ^ (1 - σ)) + KQ / Λ) * Ig *
        (Real.sqrt 12 * Real.pi * e6 * Real.exp (e6 ^ 2) *
          Real.exp (-(e6⁻¹ / (12 * Real.pi ^ 2) * η ^ 2 * M ^ (2 * ε)))) ^ s := by
  have hπ := Real.pi_pos
  set κ := e6⁻¹ * Λ * M / (4 * Real.pi ^ 2) with hκ
  have hκ0 : 0 < κ := by positivity
  have hsq : Real.sqrt (3 * Real.pi / κ) * Real.sqrt (2 * (e6 * Λ) * M / (2 * Real.pi)) =
      Real.sqrt 12 * Real.pi * e6 := by
    rw [← Real.sqrt_mul (by positivity)]
    have : 3 * Real.pi / κ * (2 * (e6 * Λ) * M / (2 * Real.pi)) = (Real.sqrt 12 * Real.pi * e6) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hκ]
      field_simp; ring
    rw [this, Real.sqrt_sq (by positivity)]
  have hMσ : M * M ^ (-σ) = M ^ (1 - σ) := by
    rw [sub_eq_add_neg, Real.rpow_add hM, Real.rpow_one]
  have hcapκ : κ / 3 * (bb * M ^ (-σ) / Λ) = e6⁻¹ / (12 * Real.pi ^ 2) * bb * M ^ (1 - σ) := by
    rw [← hMσ, hκ]; field_simp; ring
  have htκ : κ / 3 * (η * ρ) ^ 2 = e6⁻¹ / (12 * Real.pi ^ 2) * η ^ 2 * M ^ (2 * ε) := by
    rw [← hρ, hκ]; field_simp; ring
  have hratio : e6 * Λ / (e6⁻¹ * Λ) = e6 ^ 2 := by field_simp
  have e1 : Real.exp (-(κ / 3 * (bb * M ^ (-σ) / Λ + s * (η * ρ) ^ 2))) =
      Real.exp (-(e6⁻¹ / (12 * Real.pi ^ 2) * bb * M ^ (1 - σ))) *
        Real.exp (-(e6⁻¹ / (12 * Real.pi ^ 2) * η ^ 2 * M ^ (2 * ε))) ^ s := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
    rw [mul_add, hcapκ, show κ / 3 * (s * (η * ρ) ^ 2) = s * (κ / 3 * (η * ρ) ^ 2) by ring, htκ]; ring
  have e2 : Real.exp (e6 * Λ / (e6⁻¹ * Λ) * s) = Real.exp (e6 ^ 2) ^ s := by
    rw [hratio, mul_comm, Real.exp_nat_mul]
  rw [e1, e2, Real.exp_add, ← hsq]
  ring

/-- The quartic condition `c_Q Λ m (ηρ)⁴ ≤ 1` for large `m` (`ρ² = Λ^{−1} m^{−1+2ε}`, `Λ^{−1} ≤ m^{1−σ}/B`,
`ε ≤ σ/8`). -/
theorem quart_num {Λ M ρ η ε σ B cQ : ℝ} (hΛ : 0 < Λ) (hM : 1 ≤ M) (hB : 0 < B) (hcQ : 0 ≤ cQ)
    (hρ2 : ρ ^ 2 = Λ⁻¹ * M ^ (-1 + 2 * ε)) (hΛinv : Λ⁻¹ ≤ M ^ (1 - σ) / B) (hε8 : ε ≤ σ / 8)
    (h4 : cQ * η ^ 4 / B ≤ M ^ (σ / 2)) : cQ * Λ * M * (η * ρ) ^ 4 ≤ 1 := by
  have hMr : 0 < M := by linarith
  have e : Λ * M * (η * ρ) ^ 4 = η ^ 4 * (Λ⁻¹ * M ^ (-1 + 4 * ε)) := by
    have h4' : (η * ρ) ^ 4 = η ^ 4 * (ρ ^ 2) ^ 2 := by ring
    have e2 : (M ^ (-1 + 2 * ε)) ^ 2 = M ^ (-1 + 4 * ε) * M ^ (-1 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hMr.le, ← Real.rpow_add hMr]; congr 1; push_cast; ring
    rw [h4', hρ2, mul_pow, inv_pow, e2, Real.rpow_neg_one]
    field_simp
  have h2 : Λ⁻¹ * M ^ (-1 + 4 * ε) ≤ M ^ (-(σ / 2)) / B := by
    calc Λ⁻¹ * M ^ (-1 + 4 * ε) ≤ M ^ (1 - σ) / B * M ^ (-1 + 4 * ε) :=
          mul_le_mul_of_nonneg_right hΛinv (by positivity)
      _ = M ^ (4 * ε - σ) / B := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hMr]; congr 2; ring
      _ ≤ M ^ (-(σ / 2)) / B := by
          gcongr
          linarith
  have h3 : M ^ (-(σ / 2)) = (M ^ (σ / 2))⁻¹ := Real.rpow_neg hMr.le _
  have hpos : 0 < M ^ (σ / 2) := Real.rpow_pos_of_pos hMr _
  calc cQ * Λ * M * (η * ρ) ^ 4 = cQ * (Λ * M * (η * ρ) ^ 4) := by ring
    _ = cQ * (η ^ 4 * (Λ⁻¹ * M ^ (-1 + 4 * ε))) := by rw [e]
    _ ≤ cQ * (η ^ 4 * (M ^ (-(σ / 2)) / B)) := by gcongr
    _ = cQ * η ^ 4 / B * (M ^ (σ / 2))⁻¹ := by rw [h3]; ring
    _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hpos]; exact h4

/-- The last step of `thirdcut`: `E ∫gw (2mx) ≤ m^{−p} |J₀|`. -/
theorem thirdcut_final {E Ig J X Λ M x c₉ bb KQ Kc B p : ℝ} (hM : 0 < M) (hB : 0 < B) (hKQ : 0 ≤ KQ)
    (hX : 0 ≤ X) (hx : 0 ≤ x) (hIg : 0 ≤ Ig) (hJ : 0 ≤ J)
    (hE : E = Real.exp (-(c₉ * bb * X) + KQ / Λ)) (hKQ' : KQ / Λ ≤ KQ / B * X)
    (hbbc : KQ / B + Kc + 2 ≤ c₉ * bb) (hIgJ : Ig ≤ J * Real.exp (Kc * X + 1))
    (hfin : Real.exp 1 * (2 * M * x) ≤ M ^ (-p)) :
    E * Ig * (2 * M * x) ≤ 1 * M ^ (-p) * J := by
  have hEle : E ≤ Real.exp (-((Kc + 2) * X)) := by
    rw [hE, Real.exp_le_exp]; nlinarith
  have hpart : Real.exp (-((Kc + 2) * X)) * Real.exp (Kc * X + 1) ≤ Real.exp 1 := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
  have h2mx : 0 ≤ 2 * M * x := by positivity
  calc E * Ig * (2 * M * x) ≤ Real.exp (-((Kc + 2) * X)) * (J * Real.exp (Kc * X + 1)) * (2 * M * x) := by
        gcongr
    _ = (Real.exp (-((Kc + 2) * X)) * Real.exp (Kc * X + 1)) * (2 * M * x) * J := by ring
    _ ≤ Real.exp 1 * (2 * M * x) * J := by gcongr
    _ ≤ 1 * M ^ (-p) * J := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hfin hJ

/-- `e · 2mx ≤ m^{−p}` from `2e C₈ m^{p+1} e^{−c m^{2ε}} ≤ 1`. -/
theorem thirdcut_fin2 {M C₈ y p : ℝ} (hM : 0 < M) (hC₈ : 0 ≤ C₈) (hy : 0 ≤ y)
    (h : 2 * Real.exp 1 * C₈ * M ^ (p + 1) * y ≤ 1) : Real.exp 1 * (2 * M * (C₈ * y)) ≤ M ^ (-p) := by
  have hmp : 0 < M ^ p := Real.rpow_pos_of_pos hM _
  have e : M ^ (p + 1) = M * M ^ p := by rw [Real.rpow_add hM, Real.rpow_one, mul_comm]
  rw [e] at h
  rw [Real.rpow_neg hM.le, ← one_div, le_div_iff₀ hmp]
  nlinarith

section Leaves

variable (p : ℕ) (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C)
include hσ0 hσ1 hB hC

set_option linter.unusedSectionVars false in
/-- **`|J₀| ≥ e^{−K m^{1−σ}} ∫ e^{−θᵀQθ/2}`** (from `inbox` and [IM] Lemma `better`: `|κ_r| = O(m^{1−σ})` for `r ≥ 1`;
the constant `K` does not depend on the `GoodT` constant). -/
theorem J0_lower_sharp : ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ K : ℝ, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∀ m ≥ m₀,
    ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      ∀ T, GoodT (Qw G β) (bigLambda G y * m) K T →
        (∫ x, GaussAux.gw (Qw G β) x) * Real.exp (-(Kc * (m : ℝ) ^ (1 - σ) + 1)) ≤ ‖J0 G y β T (rho G y ε)‖ := by
  obtain ⟨m₁, Kb, hbet⟩ := better a b σ B C hσ0 hσ1 hB hC (ell0 1 σ) (ell0 1 σ - 2)
  refine ⟨(ell0 1 σ : ℝ) * |Kb|, by positivity, fun K => ?_⟩
  obtain ⟨ε₀, hε₀, hin⟩ := inbox 1 le_rfl a b σ B C K hσ0 hσ1 hB hC
  refine ⟨ε₀, hε₀, fun ε hε hεle => ?_⟩
  obtain ⟨m₄, c, hc⟩ := hin ε hε hεle
  obtain ⟨m₅, hm₅⟩ := exists_nat_gt |c|
  refine ⟨max (max m₁ m₄) (max m₅ 1), fun m hm G y β hcore T hT => ?_⟩
  have hmpos : 0 < m := by omega
  have hmr1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
  have hmr : (0 : ℝ) < m := by linarith
  obtain ⟨θ, hθ, hJ⟩ := hc m (by omega) G y β hcore T hT
  set Q := Qw G β with hQ
  have hcum : ‖cumSum G y β (ell0 1 σ) (ell0 1 σ - 2)‖ ≤ (ell0 1 σ : ℝ) * |Kb| * (m : ℝ) ^ (1 - σ) := by
    unfold cumSum
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ Icc 1 (ell0 1 σ - 2), ‖kappa G y β (ell0 1 σ) r / (r.factorial : ℂ)‖
        ≤ ∑ _r ∈ Icc 1 (ell0 1 σ - 2), |Kb| * (m : ℝ) ^ (1 - σ) := sum_le_sum fun r hr => by
          rw [norm_div, Complex.norm_natCast]
          have hk := hbet m (by omega) G y β hcore (ell0 1 σ) le_rfl r hr
          have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast r.factorial_pos
          have hr1 : 1 ≤ r := (mem_Icc.1 hr).1
          have hp : (m : ℝ) ^ (1 - σ * (((r + 1) / 2 : ℕ) : ℝ)) ≤ (m : ℝ) ^ (1 - σ) := by
            apply Real.rpow_le_rpow_of_exponent_le hmr1
            have : (1 : ℝ) ≤ (((r + 1) / 2 : ℕ) : ℝ) := by
              exact_mod_cast (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
            nlinarith
          calc ‖kappa G y β (ell0 1 σ) r‖ / r.factorial ≤ ‖kappa G y β (ell0 1 σ) r‖ :=
                div_le_self (norm_nonneg _) hfac
            _ ≤ Kb * (m : ℝ) ^ (1 - σ * (((r + 1) / 2 : ℕ) : ℝ)) := hk
            _ ≤ |Kb| * (m : ℝ) ^ (1 - σ) := by
                rcases le_or_gt 0 Kb with hK0 | hK0
                · rw [abs_of_nonneg hK0]; exact mul_le_mul_of_nonneg_left hp hK0
                · have : Kb * (m : ℝ) ^ (1 - σ * (((r + 1) / 2 : ℕ) : ℝ)) ≤ 0 :=
                    mul_nonpos_of_nonpos_of_nonneg hK0.le (by positivity)
                  have : 0 ≤ |Kb| * (m : ℝ) ^ (1 - σ) := by positivity
                  linarith
      _ = ((ell0 1 σ - 2 : ℕ) : ℝ) * (|Kb| * (m : ℝ) ^ (1 - σ)) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 2
      _ ≤ (ell0 1 σ : ℝ) * |Kb| * (m : ℝ) ^ (1 - σ) := by
          have : ((ell0 1 σ - 2 : ℕ) : ℝ) ≤ ell0 1 σ := by exact_mod_cast Nat.sub_le _ _
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right this (by positivity)
  have hθ' : ‖θ‖ ≤ 1 := by
    refine hθ.trans ?_
    have hm5 : |c| < m := lt_of_lt_of_le hm₅ (by exact_mod_cast (by omega : m₅ ≤ m))
    rw [Nat.cast_one, Real.rpow_neg_one]
    calc c * (m : ℝ)⁻¹ ≤ |c| * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
      _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hmr]; exact hm5.le
  unfold J0
  rw [hJ, norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp, Complex.norm_exp,
    Real.norm_of_nonneg (integral_nonneg fun x => (Real.exp_pos _).le : (0 : ℝ) ≤ ∫ x, GaussAux.gw Q x)]
  have hre1 : -‖cumSum G y β (ell0 1 σ) (ell0 1 σ - 2)‖ ≤ (cumSum G y β (ell0 1 σ) (ell0 1 σ - 2)).re :=
    (abs_le.mp (Complex.abs_re_le_norm _)).1
  have hre2 : -‖θ‖ ≤ θ.re := (abs_le.mp (Complex.abs_re_le_norm _)).1
  have he : Real.exp (-((ell0 1 σ : ℝ) * |Kb| * (m : ℝ) ^ (1 - σ) + 1)) ≤
      Real.exp (cumSum G y β (ell0 1 σ) (ell0 1 σ - 2)).re * Real.exp θ.re := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  calc (∫ x, GaussAux.gw Q x) * Real.exp (-((ell0 1 σ : ℝ) * |Kb| * (m : ℝ) ^ (1 - σ) + 1))
      ≤ (∫ x, GaussAux.gw Q x) * (Real.exp (cumSum G y β (ell0 1 σ) (ell0 1 σ - 2)).re * Real.exp θ.re) :=
        mul_le_mul_of_nonneg_left he (integral_nonneg fun x => (Real.exp_pos _).le)
    _ = _ := by ring

/-- **[IM] Lemma `thirdcut`** (notes/im_explicit.md, Lemma CUT3). -/
theorem thirdcut (η : ℝ) (hη : 0 < η) : ∃ b₀ > 0, ∀ bb ≥ b₀, BoxEv p a b σ B C fun {m} G y β T ε e =>
    ∫ t in Bcut3 m (η * rho G y ε) ((m : ℝ) ^ (1 - ε / 2)) (bb * (m : ℝ) ^ (-σ) / bigLambda G y),
      ‖FourierAux.Fbeta G y β t‖ ≤ e * ‖J0 G y β T (rho G y ε)‖ := by
  classical
  obtain ⟨Kc, hKc0, hJ⟩ := J0_lower_sharp a b σ B C hσ0 hσ1 hB hC
  obtain ⟨N₀, cQ, KQ, hcQ, hKQ, hquart⟩ := quartic_bound C
  obtain ⟨e6, he6⟩ : ∃ e6, e6 = Real.exp (6 * C) := ⟨_, rfl⟩
  have he6p : 0 < e6 := he6 ▸ Real.exp_pos _
  have he6m : Real.exp (-(6 * C)) = e6⁻¹ := by rw [he6, Real.exp_neg]
  obtain ⟨c₉, hc₉def⟩ : ∃ c₉, c₉ = e6⁻¹ / (12 * Real.pi ^ 2) := ⟨_, rfl⟩
  have hc₉ : 0 < c₉ := by rw [hc₉def]; positivity
  refine ⟨(KQ / B + Kc + 2) / c₉, by positivity, fun bb hbb K => ?_⟩
  have hbb0 : 0 < bb := lt_of_lt_of_le (by positivity) hbb
  have hbbc : KQ / B + Kc + 2 ≤ c₉ * bb := by
    rw [ge_iff_le, div_le_iff₀ hc₉] at hbb; linarith
  obtain ⟨ε₁, hε₁, hJK⟩ := hJ K
  obtain ⟨m₁, hwb⟩ := Qw_weight_bounds a b σ B C hσ0 hB hC
  obtain ⟨ε₂, hε₂, hρev⟩ := rho_eventually_le (a := a) (b := b) (C := C) hσ0 hB (Real.pi / η) (by positivity)
  refine ⟨min (min ε₁ ε₂) (σ / 8), by positivity, fun ε hε hεle => ?_⟩
  have hε1 : ε ≤ ε₁ := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ ε₂ := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε8 : ε ≤ σ / 8 := hεle.trans (min_le_right _ _)
  obtain ⟨m₂, hm₂⟩ := hJK ε hε hε1
  obtain ⟨m₃, hm₃⟩ := hρev ε hε hε2
  obtain ⟨C₈, hC₈⟩ : ∃ C₈, C₈ = Real.sqrt 12 * Real.pi * e6 * Real.exp (e6 ^ 2) := ⟨_, rfl⟩
  have hC₈0 : 0 < C₈ := by rw [hC₈]; positivity
  obtain ⟨m₄, hm₄⟩ := poly_exp_small (2 * Real.exp 1 * C₈) (p + 1) (c₉ * η ^ 2) (2 * ε) (by positivity)
    (by positivity)
  obtain ⟨m₅, hm₅⟩ := exists_rpow_ge (by linarith : 0 < ε / 2) (2 * ((max N₀ 12 : ℕ) : ℝ) + 8)
  obtain ⟨m₆, hm₆⟩ := exists_rpow_ge (by positivity : 0 < σ / 2) (cQ * η ^ 4 / B)
  refine ⟨max (max (max m₁ m₂) (max m₃ m₄)) (max (max m₅ m₆) 1), 1, fun m hm G y β hcore T hT => ?_⟩
  beta_reduce
  have hmpos : 0 < m := by omega
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
  have hmr : (0 : ℝ) < m := by linarith
  have hΛ := bigLambda_pos_of_core hcore hB hmpos
  have hΛinv : (bigLambda G y)⁻¹ ≤ (m : ℝ) ^ (1 - σ) / B := by
    rw [inv_le_comm₀ hΛ (by positivity), inv_div, div_eq_mul_inv, ← Real.rpow_neg hmr.le, neg_sub]
    exact hcore.lam
  have hJ0 := hm₂ m (by omega) G y β hcore T hT
  obtain ⟨hρ0, hρπ⟩ := hm₃ m (by omega) G y β hcore
  have hρ2 := rho_sq hΛ hmpos ε
  have ht0 : 0 ≤ η * rho G y ε := by positivity
  have htπ : η * rho G y ε ≤ Real.pi := by
    calc η * rho G y ε ≤ η * (Real.pi / η) := mul_le_mul_of_nonneg_left hρπ hη.le
      _ = Real.pi := by field_simp
  have hcap0 : 0 ≤ bb * (m : ℝ) ^ (-σ) / bigLambda G y := by positivity
  have hw : ∀ j k, e6⁻¹ * bigLambda G y ≤ lam β j k * (1 - lam β j k) ∧
      lam β j k * (1 - lam β j k) ≤ e6 * bigLambda G y := fun j k => by
    have := hwb m (by omega) G y β hcore j k
    rw [he6m, ← he6] at this; exact this
  -- numerics in `m`
  have hZ : 2 * ((max N₀ 12 : ℕ) : ℝ) + 8 ≤ (m : ℝ) ^ (ε / 2) := hm₅ m (by omega)
  have hM12 : (12 : ℝ) ≤ ((max N₀ 12 : ℕ) : ℝ) := by exact_mod_cast le_max_right N₀ 12
  have hgm : (m : ℝ) ^ (1 - ε / 2) * (m : ℝ) ^ (ε / 2) = m := by rw [← Real.rpow_add hmr]; norm_num
  have hg0 : 0 ≤ (m : ℝ) ^ (1 - ε / 2) := by positivity
  have hgZ : (m : ℝ) ^ (1 - ε / 2) * (2 * ((max N₀ 12 : ℕ) : ℝ) + 8) ≤ m := by
    calc (m : ℝ) ^ (1 - ε / 2) * (2 * ((max N₀ 12 : ℕ) : ℝ) + 8) ≤ (m : ℝ) ^ (1 - ε / 2) * (m : ℝ) ^ (ε / 2) :=
          mul_le_mul_of_nonneg_left hZ hg0
      _ = m := hgm
  have hmZ : (m : ℝ) ^ (ε / 2) ≤ m := by
    calc (m : ℝ) ^ (ε / 2) ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
      _ = m := Real.rpow_one _
  have hg32 : (m : ℝ) ^ (1 - ε / 2) * 32 ≤ m :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hg0) hgZ
  have hm32 : (32 : ℝ) ≤ m := by linarith
  have hg_half : (m : ℝ) ^ (1 - ε / 2) ≤ (m : ℝ) / 2 - 3 := by linarith
  have hmgM : ((max N₀ 12 : ℕ) : ℝ) ≤ m - (m : ℝ) ^ (1 - ε / 2) := by linarith
  have hquartc : cQ * bigLambda G y * m * (η * rho G y ε) ^ 4 ≤ 1 :=
    quart_num hΛ hm1 hB hcQ hρ2 hΛinv hε8 (hm₆ m (by omega))
  have he6i : 0 < e6⁻¹ := inv_pos.2 he6p
  have hκ0 : 0 < e6⁻¹ * bigLambda G y * m / (4 * Real.pi ^ 2) := by
    have := mul_pos (mul_pos he6i hΛ) hmr; positivity
  have hκle : e6⁻¹ * bigLambda G y * m / (4 * Real.pi ^ 2) ≤
      e6⁻¹ * bigLambda G y / (2 * Real.pi ^ 2) * ((m : ℝ) - (m : ℝ) ^ (1 - ε / 2) - 3) := by
    have : (m : ℝ) / 2 ≤ (m : ℝ) - (m : ℝ) ^ (1 - ε / 2) - 3 := by linarith
    calc e6⁻¹ * bigLambda G y * m / (4 * Real.pi ^ 2) = e6⁻¹ * bigLambda G y / (2 * Real.pi ^ 2) * ((m : ℝ) / 2) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by have := mul_pos he6i hΛ; positivity)
  have hNS : ∀ S : Finset (Fin m), (S.card : ℝ) ≤ (m : ℝ) ^ (1 - ε / 2) → max N₀ 12 ≤ (Sᶜ).card := fun S h => by
    rw [card_compl, Fintype.card_fin]
    have : ((max N₀ 12 : ℕ) : ℝ) ≤ ((m - S.card : ℕ) : ℝ) := by
      rw [Nat.cast_sub (card_le_univ S |>.trans (by simp))]; linarith
    exact_mod_cast this
  have hcov := thirdcut_cover G hcore.host y β (wlo := e6⁻¹ * bigLambda G y) (whi := e6 * bigLambda G y)
    (KQ := KQ) (L := bigLambda G y) (mul_pos he6i hΛ) hw ht0 htπ hκ0 hκle hcap0
    (fun S h => (le_max_right N₀ 12).trans (hNS S h))
    (fun S h => by
      have hN := hNS S h
      refine hquart (Sᶜ).card ((le_max_left N₀ 12).trans hN) (induceHost G (ec S)) (β ∘ ec S) (bigLambda G y)
        (η * rho G y ε) hΛ ht0 (induce_nearComplete G hcore.host (ec_strictMono S)) (fun j k => ?_) ?_
      · rw [he6m, ← he6]; exact hw _ _
      · have hNm : ((Sᶜ).card : ℝ) ≤ m := by exact_mod_cast (card_le_univ _).trans (by simp)
        calc cQ * bigLambda G y * (Sᶜ).card * (η * rho G y ε) ^ 4 ≤ cQ * bigLambda G y * m * (η * rho G y ε) ^ 4 := by
              gcongr
          _ ≤ 1 := hquartc)
  -- the per-coordinate factor and the sum over `S`
  have hmρ : bigLambda G y * m * rho G y ε ^ 2 = (m : ℝ) ^ (2 * ε) := by
    rw [hρ2]
    have : (m : ℝ) * (m : ℝ) ^ (-1 + 2 * ε) = (m : ℝ) ^ (2 * ε) := by
      have h := Real.rpow_add hmr 1 (-1 + 2 * ε)
      rw [Real.rpow_one, show (1 : ℝ) + (-1 + 2 * ε) = 2 * ε by ring] at h
      exact h.symm
    field_simp; linarith [this]
  obtain ⟨x, hx⟩ : ∃ x, x = C₈ * Real.exp (-(c₉ * η ^ 2 * (m : ℝ) ^ (2 * ε))) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  obtain ⟨Ig, hIg⟩ : ∃ Ig, Ig = ∫ θ, GaussAux.gw (Qw G β) θ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(c₉ * bb * (m : ℝ) ^ (1 - σ)) + KQ / bigLambda G y) := ⟨_, rfl⟩
  have hbound : ∀ S : Finset (Fin m),
      Real.exp (-(e6⁻¹ * bigLambda G y * m / (4 * Real.pi ^ 2) / 3 *
        (bb * (m : ℝ) ^ (-σ) / bigLambda G y + S.card * (η * rho G y ε) ^ 2))) *
        Real.sqrt (3 * Real.pi / (e6⁻¹ * bigLambda G y * m / (4 * Real.pi ^ 2))) ^ S.card *
        (Real.exp (KQ / bigLambda G y) * (Real.exp (e6 * bigLambda G y / (e6⁻¹ * bigLambda G y) * S.card) *
          Real.sqrt (2 * (e6 * bigLambda G y) * m / (2 * Real.pi)) ^ S.card * ∫ θ, GaussAux.gw (Qw G β) θ)) =
      E * Ig * x ^ S.card := fun S => by
    rw [thirdcut_bound_eq hΛ hmr he6p hmρ S.card, hE, hIg, hx, hC₈, hc₉def]
  have hmpp : (m : ℝ) ^ ((p : ℝ) + 1) = (m : ℝ) * (m : ℝ) ^ (p : ℝ) := by
    rw [Real.rpow_add hmr, Real.rpow_one, mul_comm]
  have hfinal : 2 * Real.exp 1 * C₈ * (m : ℝ) ^ ((p : ℝ) + 1) * Real.exp (-(c₉ * η ^ 2 * (m : ℝ) ^ (2 * ε))) ≤ 1 :=
    hm₄ m (by omega)
  have hmx : (m : ℝ) * x ≤ 1 := by
    have h1 : 1 ≤ 2 * Real.exp 1 * (m : ℝ) ^ (p : ℝ) := by
      have : 1 ≤ (m : ℝ) ^ (p : ℝ) := Real.one_le_rpow hm1 (Nat.cast_nonneg _)
      have : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      nlinarith
    calc (m : ℝ) * x ≤ 2 * Real.exp 1 * (m : ℝ) ^ (p : ℝ) * ((m : ℝ) * x) :=
          le_mul_of_one_le_left (by positivity) h1
      _ = 2 * Real.exp 1 * C₈ * (m : ℝ) ^ ((p : ℝ) + 1) * Real.exp (-(c₉ * η ^ 2 * (m : ℝ) ^ (2 * ε))) := by
          rw [hmpp, hx]; ring
      _ ≤ 1 := hfinal
  have hsumx : ∑ S ∈ (univ : Finset (Finset (Fin m))).filter (fun S => S.Nonempty ∧ (S.card : ℝ) ≤ (m : ℝ) ^ (1 - ε / 2)),
      x ^ S.card ≤ 2 * m * x :=
    (sum_le_sum_of_subset_of_nonneg (fun S hS => by
      rw [mem_filter] at hS ⊢; exact ⟨hS.1, hS.2.1⟩) fun _ _ _ => by positivity).trans (sum_pow_card_le hx0 hmx)
  have hE0 : 0 ≤ E := by rw [hE]; exact (Real.exp_pos _).le
  have hIg0 : 0 ≤ Ig := by rw [hIg]; exact integral_nonneg fun x => (Real.exp_pos _).le
  have hlint : ∫⁻ θ in Bcut3 m (η * rho G y ε) ((m : ℝ) ^ (1 - ε / 2)) (bb * (m : ℝ) ^ (-σ) / bigLambda G y),
      ENNReal.ofReal ‖FourierAux.Fbeta G y β θ‖ ≤ ENNReal.ofReal (E * Ig * (2 * m * x)) := by
    refine hcov.trans ?_
    simp only [hbound]
    rw [← ENNReal.ofReal_sum_of_nonneg fun S _ => by positivity, ← mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsumx (by positivity))
  have hB3box : Bcut3 m (η * rho G y ε) ((m : ℝ) ^ (1 - ε / 2)) (bb * (m : ℝ) ^ (-σ) / bigLambda G y) ⊆
      FourierAux.box := Set.inter_subset_left
  have hint := IntegrableOn.mono_set (integrableOn_Fbeta G y β).norm hB3box
  have hreal : ∫ θ in Bcut3 m (η * rho G y ε) ((m : ℝ) ^ (1 - ε / 2)) (bb * (m : ℝ) ^ (-σ) / bigLambda G y),
      ‖FourierAux.Fbeta G y β θ‖ ≤ E * Ig * (2 * m * x) := by
    have h := (ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => norm_nonneg _)).trans_le
      hlint
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  refine hreal.trans ?_
  -- `E ∫ gw ≤ e^{−(K_c + 2) m^{1−σ}} ∫ gw ≤ e^{1 − 2m^{1−σ}} |J₀|`
  have hKQ' : KQ / bigLambda G y ≤ KQ / B * (m : ℝ) ^ (1 - σ) := by
    have := mul_le_mul_of_nonneg_left hΛinv hKQ
    calc KQ / bigLambda G y = KQ * (bigLambda G y)⁻¹ := div_eq_mul_inv _ _
      _ ≤ KQ * ((m : ℝ) ^ (1 - σ) / B) := this
      _ = KQ / B * (m : ℝ) ^ (1 - σ) := by ring
  have hIgJ : Ig ≤ ‖J0 G y β T (rho G y ε)‖ * Real.exp (Kc * (m : ℝ) ^ (1 - σ) + 1) := by
    rw [hIg, ← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
    exact hJ0
  have hfin2 : Real.exp 1 * (2 * m * x) ≤ (m : ℝ) ^ (-(p : ℝ)) := by
    rw [hx]
    exact thirdcut_fin2 hmr hC₈0.le (Real.exp_pos _).le hfinal
  exact thirdcut_final hmr hB hKQ (by positivity) hx0 hIg0 (norm_nonneg _) hE hKQ' hbbc hIgJ hfin2

end Leaves

end MainAux

end RegularSampling.IM
