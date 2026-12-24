/-
  [IM] §4.3 (Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731), toward Corollary `Ibound`:
  the factorization (lambdatilde) of the edge factors through `λ̃ = λe^{iζ}/(1 + λ(e^{iζ} − 1))`, and the
  factorization `F_β(z + u) = F_β(z) · F̃_z(u)` of the integrand (notes/im_explicit.md, Step 5a, Lemma LT).
-/
import RegularSampling.Analysis.IMProof.ThirdCut

namespace RegularSampling.IM

namespace IBoundAux

open Finset Complex

variable {m : ℕ}

/-- `λ̃(ζ) = λ e^{iζ}/(1 + λ(e^{iζ} − 1))`. -/
noncomputable def lamTil (lam ζ : ℝ) : ℂ :=
  lam * exp (I * ζ) / (1 + lam * (exp (I * ζ) - 1))

/-- `|1 + λ(e^{iζ} − 1)| ≥ 1 − 2λ`. -/
theorem norm_denom_ge {lam : ℝ} (hl0 : 0 ≤ lam) (ζ : ℝ) : 1 - 2 * lam ≤ ‖1 + (lam : ℂ) * (exp (I * ζ) - 1)‖ := by
  have h1 : ‖exp (I * ζ) - 1‖ ≤ 2 := by
    have : ‖exp (I * ζ)‖ = 1 := by
      rw [show I * (ζ : ℂ) = (ζ : ℂ) * I from mul_comm _ _]; exact norm_exp_ofReal_mul_I ζ
    calc ‖exp (I * ζ) - 1‖ ≤ ‖exp (I * ζ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [this, norm_one]; norm_num
  have h2 : ‖(lam : ℂ) * (exp (I * ζ) - 1)‖ ≤ 2 * lam := by
    rw [norm_mul, Complex.norm_of_nonneg hl0]; nlinarith [norm_nonneg (exp (I * ζ) - 1)]
  have h3 := norm_sub_norm_le (1 : ℂ) (-((lam : ℂ) * (exp (I * ζ) - 1)))
  rw [sub_neg_eq_add, norm_neg, norm_one] at h3
  linarith

/-- **(lambdatilde)**: `1 + λ(e^{i(ζ+x)} − 1) = (1 + λ(e^{iζ} − 1))(1 + λ̃(e^{ix} − 1))`. -/
theorem edge_factor (lam ζ x : ℝ) (h : 1 + (lam : ℂ) * (exp (I * ζ) - 1) ≠ 0) :
    1 + (lam : ℂ) * (exp (I * (ζ + x : ℝ)) - 1) =
      (1 + (lam : ℂ) * (exp (I * ζ) - 1)) * (1 + lamTil lam ζ * (exp (I * x) - 1)) := by
  unfold lamTil
  have e : exp (I * ((ζ + x : ℝ) : ℂ)) = exp (I * ζ) * exp (I * x) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  rw [e]
  field_simp
  ring

/-- `|λ̃| ≤ 2λ` for `λ ≤ ¼`. -/
theorem norm_lamTil_le {lam : ℝ} (hl0 : 0 ≤ lam) (hl : lam ≤ 1 / 4) (ζ : ℝ) : ‖lamTil lam ζ‖ ≤ 2 * lam := by
  unfold lamTil
  have hd := norm_denom_ge hl0 ζ
  have hd' : (1 : ℝ) / 2 ≤ ‖1 + (lam : ℂ) * (exp (I * ζ) - 1)‖ := by linarith
  have hn : ‖exp (I * (ζ : ℂ))‖ = 1 := by
    rw [show I * (ζ : ℂ) = (ζ : ℂ) * I from mul_comm _ _]; exact norm_exp_ofReal_mul_I ζ
  rw [norm_div, norm_mul, hn, mul_one, Complex.norm_of_nonneg hl0, div_le_iff₀ (by linarith)]
  nlinarith

/-- The integrand after the shift by `z`: `F̃_z(u) = Π_e (1 + λ̃_e(e^{iu_e} − 1)) e^{−i Σ y_j u_j}`, with
`λ̃_e = λ̃(λ_e, z_e)` and `u_e = u_j + u_k`. -/
noncomputable def Ftil (G : Host m) (y : Fin m → ℕ) (β z u : Fin m → ℝ) : ℂ :=
  (∏ p ∈ FourierAux.edges G,
      (1 + lamTil (lam β p.1 p.2) (z p.1 + z p.2) * (exp (I * (u p.1 + u p.2)) - 1))) *
    exp (-(I * ∑ j, (y j : ℂ) * u j))

/-- **The factorization**: `F_β(z + u) = F_β(z) F̃_z(u)`, when no edge factor of `F_β(z)` vanishes. -/
theorem Fbeta_add (G : Host m) (y : Fin m → ℕ) (β z u : Fin m → ℝ)
    (h : ∀ p ∈ FourierAux.edges G,
      1 + (lam β p.1 p.2 : ℂ) * (exp (I * ((z p.1 + z p.2 : ℝ) : ℂ)) - 1) ≠ 0) :
    FourierAux.Fbeta G y β (z + u) = FourierAux.Fbeta G y β z * Ftil G y β z u := by
  unfold FourierAux.Fbeta Ftil
  have hprod : ∏ p ∈ FourierAux.edges G,
      (1 + (lam β p.1 p.2 : ℂ) * (exp (I * (((z + u) p.1 : ℝ) + ((z + u) p.2 : ℝ))) - 1)) =
      (∏ p ∈ FourierAux.edges G, (1 + (lam β p.1 p.2 : ℂ) * (exp (I * ((z p.1 : ℂ) + z p.2)) - 1))) *
        ∏ p ∈ FourierAux.edges G,
          (1 + lamTil (lam β p.1 p.2) (z p.1 + z p.2) * (exp (I * (u p.1 + u p.2)) - 1)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have := edge_factor (lam β p.1 p.2) (z p.1 + z p.2) (u p.1 + u p.2) (h p hp)
    have e1 : (I * (((z + u) p.1 : ℝ) + ((z + u) p.2 : ℝ)) : ℂ) =
        I * (((z p.1 + z p.2 : ℝ) + (u p.1 + u p.2 : ℝ) : ℝ) : ℂ) := by
      simp only [Pi.add_apply]; push_cast; ring
    have e2 : (I * ((z p.1 : ℂ) + z p.2)) = I * ((z p.1 + z p.2 : ℝ) : ℂ) := by push_cast; ring
    have e3 : (I * ((u p.1 : ℂ) + u p.2)) = I * ((u p.1 + u p.2 : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2, e3, this]
  have hexp : exp (-(I * ∑ j, (y j : ℂ) * ((z + u) j : ℝ))) =
      exp (-(I * ∑ j, (y j : ℂ) * z j)) * exp (-(I * ∑ j, (y j : ℂ) * u j)) := by
    rw [← Complex.exp_add]; congr 1
    simp only [Pi.add_apply]; push_cast
    rw [← neg_add, ← mul_add, ← sum_add_distrib]
    congr 2; refine sum_congr rfl fun j _ => by ring
  rw [hprod, hexp]
  ring

open MainAux Matrix

/-- The crossing edges alone: `|F_β(θ)| ≤ e^{−(w/(2π²))(#{|θ_j| ≤ t/2} − 3) Σ_{|θ_j| > t} θ_j²}` on the box. -/
theorem norm_Fbeta_le_cross (G : Host m) (hG : G.IsNearComplete 2) (y : Fin m → ℕ) (β θ : Fin m → ℝ)
    (S : Finset (Fin m)) {wlo t : ℝ} (hwlo0 : 0 ≤ wlo) (hw : ∀ j k, wlo ≤ lam β j k * (1 - lam β j k))
    (ht : 0 ≤ t) (htπ : t ≤ Real.pi) (hθ : θ ∈ FourierAux.box) (hS : ∀ j, j ∈ S ↔ t < |θ j|) :
    ‖FourierAux.Fbeta G y β θ‖ ≤
      Real.exp (-(wlo / (2 * Real.pi ^ 2) * (((univ.filter fun j => |θ j| ≤ t / 2).card : ℝ) - 3) *
        ∑ j ∈ S, θ j ^ 2)) := by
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
  have hE₁b : ∏ p ∈ E₁, ‖f p‖ ≤ 1 := prod_le_one₀ (fun p _ => norm_nonneg _) (fun p _ => hf1 p)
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
  calc (∏ p ∈ (FourierAux.edges G).filter (fun p => ¬(p.1 ∉ S ∧ p.2 ∉ S)), ‖f p‖) * ∏ p ∈ E₁, ‖f p‖
      ≤ Real.exp (-(c * ((U₁.card : ℝ) - 3) * ∑ j ∈ S, θ j ^ 2)) * 1 :=
        mul_le_mul (hrest.trans hE₂b) hE₁b (prod_nonneg fun p _ => norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [mul_one, hc]

end IBoundAux

end RegularSampling.IM
