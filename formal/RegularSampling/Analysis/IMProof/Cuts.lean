/-
  Shared estimates for [IM] Lemmas `firstcut`, `secondcut` (notes/im_explicit.md, Lemmas CUT1, CUT2):
  * `integral_gw_ge`: `∫ e^{−xᵀQx/2} ≥ (2π/R)^{m/2}` when the row sums of `|Q|` are `≤ R` (`xᵀQx ≤ R|x|²`);
  * `J0_lower`: `|J₀| ≥ (2π/R)^{m/2} e^{−K₁m}` from `inbox` (`J₀ = ∫ gw · e^{Σκ_r/r!} · e^{θ}`) and `better`
    (`|κ_r| = O(m^{1−σ})`);
  * `norm_Fbeta_le_of_pairs`: if `U` is a set of coordinates whose pairwise sums are at distance `≥ t` from `2πℤ`,
    `|F_β(θ)| ≤ exp(−(2/π²) w_lo t² ((|U|² − |U|)/2 − 2))` (all but two pairs are edges).
-/
import RegularSampling.Analysis.IMProof.Inbox
import RegularSampling.Analysis.IMProof.BoxingDefs
import RegularSampling.Analysis.IMProof.QwBounds

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MeasureTheory

variable {m : ℕ}

theorem qf_le_rowsum {Q : Matrix (Fin m) (Fin m) ℝ} (hsymm : ∀ j k, Q j k = Q k j) {R : ℝ}
    (hrow : ∀ j, ∑ k, |Q j k| ≤ R) (x : Fin m → ℝ) : GaussAux.qf Q x ≤ R * ∑ j, x j ^ 2 := by
  unfold GaussAux.qf
  simp only [dotProduct, mulVec, mul_sum]
  have h1 : ∀ j k, x j * (Q j k * x k) ≤ |Q j k| * (x j ^ 2 + x k ^ 2) / 2 := fun j k => by
    have : x j * (Q j k * x k) ≤ |Q j k| * (|x j| * |x k|) := by
      calc x j * (Q j k * x k) ≤ |x j * (Q j k * x k)| := le_abs_self _
        _ = |Q j k| * (|x j| * |x k|) := by rw [abs_mul, abs_mul]; ring
    have h2 : |x j| * |x k| ≤ (x j ^ 2 + x k ^ 2) / 2 := by
      nlinarith [sq_nonneg (|x j| - |x k|), sq_abs (x j), sq_abs (x k)]
    calc x j * (Q j k * x k) ≤ |Q j k| * (|x j| * |x k|) := this
      _ ≤ |Q j k| * ((x j ^ 2 + x k ^ 2) / 2) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = _ := by ring
  calc ∑ j, ∑ k, x j * (Q j k * x k) ≤ ∑ j, ∑ k, |Q j k| * (x j ^ 2 + x k ^ 2) / 2 :=
        sum_le_sum fun j _ => sum_le_sum fun k _ => h1 j k
    _ = (∑ j, ∑ k, |Q j k| * x j ^ 2 + ∑ j, ∑ k, |Q j k| * x k ^ 2) / 2 := by
        rw [← sum_add_distrib, sum_div]
        exact sum_congr rfl fun j _ => by rw [← sum_add_distrib, sum_div]; exact sum_congr rfl fun k _ => by ring
    _ = ∑ j, (∑ k, |Q j k|) * x j ^ 2 := by
        have e : ∑ j, ∑ k, |Q j k| * x k ^ 2 = ∑ j, ∑ k, |Q j k| * x j ^ 2 := by
          rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [hsymm]
        rw [e]; simp only [sum_mul]; ring
    _ ≤ ∑ j, R * x j ^ 2 := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hrow j) (sq_nonneg _)

/-- `∫ e^{−xᵀQx/2} ≥ (2π/R)^{m/2}` when the row sums of `|Q|` are `≤ R`. -/
theorem integral_gw_ge {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosDef) (hsymm : ∀ j k, Q j k = Q k j) {R : ℝ}
    (hR : 0 < R) (hrow : ∀ j, ∑ k, |Q j k| ≤ R) :
    Real.sqrt (2 * Real.pi / R) ^ m ≤ ∫ x, GaussAux.gw Q x := by
  have hgi : Integrable (GaussAux.gw Q) := by
    have := GaussAux.integrable_mono_gw hQ []
    simpa [GaussAux.mono] using this
  have hgt : Integrable (gwt (m := m) R) :=
    (Integrable.fintype_prod (μ := fun _ => (volume : Measure ℝ))
      (f := fun _ t => Real.exp (-(R * t ^ 2) / 2)) fun _ => integrable_gauss1 hR).congr
      (Filter.Eventually.of_forall fun x => (gwt_eq_prod R x).symm)
  have hval : ∫ x, gwt (m := m) R x = Real.sqrt (2 * Real.pi / R) ^ m := by
    have h := integral_gwt_mul_prod (m := m) R (fun _ _ => 1)
    simp only [prod_const_one, mul_one, prod_const, card_univ, Fintype.card_fin] at h
    rw [h]
    congr 1
    have hg := integral_gaussian (R / 2)
    have e : (fun t : ℝ => Real.exp (-(R * t ^ 2) / 2)) = fun t => Real.exp (-(R / 2) * t ^ 2) := by
      funext t; congr 1; ring
    rw [e, hg]
    congr 1; field_simp
  rw [← hval]
  refine integral_mono hgt hgi fun x => ?_
  unfold gwt GaussAux.gw
  rw [Real.exp_le_exp]
  have := qf_le_rowsum hsymm hrow x
  linarith

/-- **Lower bound on `|J₀|`**: `|J₀| ≥ (2π/(2e^{6C}Λm))^{m/2} e^{−K₁m}`. -/
theorem J0_lower (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) (K : ℝ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∃ K₁ : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ)
      (β : Fin m → ℝ), IMCore 2 a b σ B C G y β → ∀ T, GoodT (Qw G β) (bigLambda G y * m) K T →
        Real.sqrt (2 * Real.pi / (2 * Real.exp (6 * C) * bigLambda G y * m)) ^ m * Real.exp (-(K₁ * m)) ≤
          ‖J0 G y β T (rho G y ε)‖ := by
  obtain ⟨ε₀, hε₀, hin⟩ := inbox 1 le_rfl a b σ B C K hσ0 hσ1 hB hC
  obtain ⟨m₁, Kb, hbet⟩ := better a b σ B C hσ0 hσ1 hB hC (ell0 1 σ) (ell0 1 σ - 2)
  obtain ⟨m₂, hwb⟩ := Qw_weight_bounds a b σ B C hσ0 hB hC
  obtain ⟨m₃, hdb⟩ := Qw_diag_bounds a b σ B C hσ0 hB hC
  refine ⟨ε₀, hε₀, fun ε hε hεle => ?_⟩
  obtain ⟨m₄, c, hc⟩ := hin ε hε hεle
  refine ⟨max (max (max m₁ m₂) (max m₃ m₄)) 7, (ell0 1 σ : ℝ) * |Kb| + |c|,
    fun m hm G y β hcore T hT => ?_⟩
  have hmpos : 0 < m := by omega
  have hmr1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
  have hmr : (0 : ℝ) < m := by linarith
  obtain ⟨θ, hθ, hJ⟩ := hc m (by omega) G y β hcore T hT
  have hΛ := bigLambda_pos_of_core hcore hB hmpos
  set Λ := bigLambda G y with hΛdef
  set Q := Qw G β with hQ
  set e6 := Real.exp (6 * C) with he6
  have he6p : 0 < e6 := Real.exp_pos _
  have hw := hwb m (by omega) G y β hcore
  have hd := hdb m (by omega) G y β hcore
  -- `∫ gw ≥ √(2π/R)^m`
  set R := 2 * e6 * Λ * m with hR
  have hRpos : 0 < R := by positivity
  have hsymmQ : ∀ j k, Q j k = Q k j := fun j k => by
    have := (Qw_symm G β).apply j k
    simpa using this.symm
  have hrowQ : ∀ j, ∑ k, |Q j k| ≤ R := fun j => by
    rw [← Finset.add_sum_erase _ _ (mem_univ j)]
    have hjj : |Q j j| ≤ e6 * Λ * m := by
      have h2 := (hd j).2
      rw [div_le_iff₀ (mul_pos hΛ hmr)] at h2
      have hpos : 0 ≤ Q j j := by
        simp only [hQ, Qw, ↓reduceIte]
        exact sum_nonneg fun l _ => mul_nonneg (lam_mem β j l).1.le (by linarith [(lam_mem β j l).2])
      rw [abs_of_nonneg hpos]; linarith
    have hoff : ∑ k ∈ univ.erase j, |Q j k| ≤ e6 * Λ * m := by
      calc ∑ k ∈ univ.erase j, |Q j k| ≤ ∑ _k ∈ univ.erase j, e6 * Λ := sum_le_sum fun k hk => by
            have hjk : j ≠ k := Ne.symm (ne_of_mem_erase hk)
            simp only [hQ, Qw, hjk, ↓reduceIte]
            split_ifs
            · rw [abs_of_pos (mul_pos (lam_mem β j k).1 (by linarith [(lam_mem β j k).2]))]
              exact (hw j k).2
            · simp only [abs_zero]; positivity
        _ ≤ ∑ _k : Fin m, e6 * Λ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
        _ = e6 * Λ * m := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have : e6 * Λ * m + e6 * Λ * m = R := by rw [hR]; ring
    linarith
  have hgw := integral_gw_ge (Qw_posDef G β (by omega) hcore.host) hsymmQ hRpos hrowQ
  -- `|Σ κ_r/r!| ≤ ℓ₀ |K_b| m`
  have hcum : ‖cumSum G y β (ell0 1 σ) (ell0 1 σ - 2)‖ ≤ (ell0 1 σ : ℝ) * |Kb| * m := by
    unfold cumSum
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ Icc 1 (ell0 1 σ - 2), ‖kappa G y β (ell0 1 σ) r / (r.factorial : ℂ)‖
        ≤ ∑ _r ∈ Icc 1 (ell0 1 σ - 2), |Kb| * m := sum_le_sum fun r hr => by
          rw [norm_div, Complex.norm_natCast]
          have hk := hbet m (by omega) G y β hcore (ell0 1 σ) le_rfl r hr
          have hfac : (1 : ℝ) ≤ r.factorial := by exact_mod_cast r.factorial_pos
          have hp : (m : ℝ) ^ (1 - σ * (((r + 1) / 2 : ℕ) : ℝ)) ≤ m := by
            calc (m : ℝ) ^ (1 - σ * (((r + 1) / 2 : ℕ) : ℝ)) ≤ (m : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hmr1 (by nlinarith [Nat.cast_nonneg (α := ℝ) ((r + 1) / 2)])
              _ = m := Real.rpow_one _
          calc ‖kappa G y β (ell0 1 σ) r‖ / r.factorial ≤ ‖kappa G y β (ell0 1 σ) r‖ :=
                div_le_self (norm_nonneg _) hfac
            _ ≤ Kb * (m : ℝ) ^ (1 - σ * (((r + 1) / 2 : ℕ) : ℝ)) := hk
            _ ≤ |Kb| * m := by
                rcases le_or_gt 0 Kb with hK0 | hK0
                · rw [abs_of_nonneg hK0]; exact mul_le_mul_of_nonneg_left hp hK0
                · have : Kb * (m : ℝ) ^ (1 - σ * (((r + 1) / 2 : ℕ) : ℝ)) ≤ 0 :=
                    mul_nonpos_of_nonpos_of_nonneg hK0.le (by positivity)
                  have : 0 ≤ |Kb| * m := by positivity
                  linarith
      _ = ((ell0 1 σ - 2 : ℕ) : ℝ) * (|Kb| * m) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 2
      _ ≤ (ell0 1 σ : ℝ) * |Kb| * m := by
          have : ((ell0 1 σ - 2 : ℕ) : ℝ) ≤ ell0 1 σ := by exact_mod_cast Nat.sub_le _ _
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right this (by positivity)
  have hθ' : ‖θ‖ ≤ |c| * m := by
    refine hθ.trans ?_
    have h1 : (m : ℝ) ^ (-((1 : ℕ) : ℝ)) ≤ 1 := by
      rw [Nat.cast_one, Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ hmr1
    calc c * (m : ℝ) ^ (-((1 : ℕ) : ℝ)) ≤ |c| * 1 :=
          mul_le_mul (le_abs_self c) h1 (by positivity) (abs_nonneg c)
      _ ≤ |c| * m := mul_le_mul_of_nonneg_left hmr1 (abs_nonneg c)
  unfold J0
  rw [hJ, norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp, Complex.norm_exp,
    Real.norm_of_nonneg (integral_nonneg fun x => (Real.exp_pos _).le : (0 : ℝ) ≤ ∫ x, GaussAux.gw Q x)]
  have hre1 : -‖cumSum G y β (ell0 1 σ) (ell0 1 σ - 2)‖ ≤ (cumSum G y β (ell0 1 σ) (ell0 1 σ - 2)).re :=
    (abs_le.mp (Complex.abs_re_le_norm _)).1
  have hre2 : -‖θ‖ ≤ θ.re := (abs_le.mp (Complex.abs_re_le_norm _)).1
  have he : Real.exp (-(((ell0 1 σ : ℝ) * |Kb| + |c|) * m)) ≤
      Real.exp (cumSum G y β (ell0 1 σ) (ell0 1 σ - 2)).re * Real.exp θ.re := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith
  rw [mul_assoc]
  exact mul_le_mul hgw he (Real.exp_pos _).le (integral_nonneg fun x => (Real.exp_pos _).le)

/-- At least `(|U|² − |U|)/2` ordered pairs `j < k` in `U`. -/
theorem card_pairs_lt_ge (U : Finset (Fin m)) :
    ((U.card : ℝ) ^ 2 - U.card) / 2 ≤ ((U ×ˢ U).filter (fun p : Fin m × Fin m => p.1 < p.2)).card := by
  set P := (U ×ˢ U).filter (fun p : Fin m × Fin m => p.1 < p.2) with hP
  have hsub : U.offDiag ⊆ P ∪ P.image Prod.swap := by
    intro p hp
    rw [mem_offDiag] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    rcases lt_or_gt_of_ne h3 with h | h
    · exact mem_union_left _ (by simp [hP, h1, h2, h])
    · refine mem_union_right _ (mem_image.mpr ⟨p.swap, by simp [hP, h1, h2, h], Prod.swap_swap p⟩)
  have h1 := card_le_card hsub
  have h2 := card_union_le P (P.image Prod.swap)
  have h3 : (P.image Prod.swap).card ≤ P.card := card_image_le
  rw [offDiag_card] at h1
  have h4 : U.card * U.card - U.card ≤ 2 * P.card := by omega
  have h5 : ((U.card * U.card - U.card : ℕ) : ℝ) = (U.card : ℝ) ^ 2 - U.card := by
    rw [Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  have h6 : ((U.card * U.card - U.card : ℕ) : ℝ) ≤ 2 * P.card := by exact_mod_cast h4
  linarith

/-- **`|F_β|` from a set of coordinates with separated pair sums**: if every pair sum `θ_j + θ_k` (`j ≠ k ∈ U`) is at
distance `≥ t` from `2πℤ`, then `|F_β(θ)| ≤ exp(−(2/π²) w_lo t² ((|U|² − |U|)/2 − 2))`. -/
theorem norm_Fbeta_le_of_pairs (G : Host m) (hG : G.IsNearComplete 2) (y : Fin m → ℕ) (β θ : Fin m → ℝ)
    (U : Finset (Fin m)) {wlo t : ℝ} (hwlo0 : 0 ≤ wlo) (hw : ∀ j k, wlo ≤ lam β j k * (1 - lam β j k))
    (ht : 0 ≤ t) (hU : ∀ j ∈ U, ∀ k ∈ U, j ≠ k → ∃ z : ℤ, |θ j + θ k - 2 * Real.pi * z| ≤ Real.pi ∧
      t ≤ |θ j + θ k - 2 * Real.pi * z|) :
    ‖FourierAux.Fbeta G y β θ‖ ≤
      Real.exp (-(2 / Real.pi ^ 2 * wlo * t ^ 2 * (((U.card : ℝ) ^ 2 - U.card) / 2 - 2))) := by
  set f : Fin m × Fin m → ℂ := fun p =>
    1 + (lam β p.1 p.2 : ℂ) * (Complex.exp (Complex.I * (θ p.1 + θ p.2)) - 1) with hf
  have hf1 : ∀ p, ‖f p‖ ≤ 1 := fun p => by
    have hl := lam_mem β p.1 p.2
    have h := ElemAux.norm_factor_le hl.1.le hl.2.le (θ p.1 + θ p.2)
    refine (by simpa [hf] using h : ‖f p‖ ≤ _).trans ?_
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (mul_nonneg hl.1.le (by linarith [hl.2])) (by linarith [Real.cos_le_one (θ p.1 + θ p.2)])
  set c := 2 / Real.pi ^ 2 * wlo * t ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set EU := (FourierAux.edges G).filter (fun p => p.1 ∈ U ∧ p.2 ∈ U) with hEU
  have hfU : ∀ p ∈ EU, ‖f p‖ ≤ Real.exp (-c) := fun p hp => by
    rw [hEU, mem_filter] at hp
    obtain ⟨hpe, h1, h2⟩ := hp
    have hne : p.1 ≠ p.2 := (FourierAux.mem_edges.mp hpe).1.ne
    obtain ⟨z, hz1, hz2⟩ := hU p.1 h1 p.2 h2 hne
    have hl := lam_mem β p.1 p.2
    have hb := ElemAux.boring_a hl.1.le hl.2.le (θ p.1 + θ p.2) z hz1
    have e : f p = 1 + (lam β p.1 p.2 : ℂ) * (Complex.exp (Complex.I * ((θ p.1 + θ p.2 : ℝ) : ℂ)) - 1) := by
      simp only [hf]; push_cast; ring_nf
    rw [e]
    refine hb.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have hsq : t ^ 2 ≤ (θ p.1 + θ p.2 - 2 * Real.pi * z) ^ 2 := by
      rw [← sq_abs (θ p.1 + θ p.2 - 2 * Real.pi * z)]
      exact pow_le_pow_left₀ ht hz2 2
    have hπ : 0 < 2 / Real.pi ^ 2 := by positivity
    have hw0 : 0 ≤ lam β p.1 p.2 * (1 - lam β p.1 p.2) := mul_nonneg hl.1.le (by linarith [hl.2])
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hw p.1 p.2) hπ.le) hsq (sq_nonneg _) (mul_nonneg hπ.le hw0)
  have hFe : ‖FourierAux.Fbeta G y β θ‖ = ∏ p ∈ FourierAux.edges G, ‖f p‖ := by
    unfold FourierAux.Fbeta
    rw [norm_mul, norm_prod]
    have h2 : ‖Complex.exp (-(Complex.I * ∑ j, (y j : ℂ) * θ j))‖ = 1 := by
      have : -(Complex.I * ∑ j, (y j : ℂ) * θ j) = ((-(∑ j, (y j : ℝ) * θ j) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h2, mul_one]
  have hcard : ((U.card : ℝ) ^ 2 - U.card) / 2 - 2 ≤ EU.card := by
    set P := (U ×ˢ U).filter (fun p : Fin m × Fin m => p.1 < p.2) with hP
    set Ms := univ.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ G.adj p.1 p.2 = false) with hMs
    have hMs2 : Ms.card ≤ 2 := hG
    have hsub : P \ Ms ⊆ EU := by
      intro p hp
      rw [mem_sdiff, hP, mem_filter, mem_product] at hp
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp
      rw [hEU, mem_filter, FourierAux.mem_edges]
      refine ⟨⟨h3, ?_⟩, h1, h2⟩
      by_contra hadj
      exact h4 (by simp [hMs, h3, hadj])
    have h1 := card_le_card hsub
    have h2 := Finset.le_card_sdiff Ms P
    have h3 := card_pairs_lt_ge U
    have h4 : (P.card : ℝ) - 2 ≤ EU.card := by
      have : P.card - Ms.card ≤ EU.card := le_trans h2 h1
      have h5 : (P.card : ℝ) - Ms.card ≤ EU.card := by
        have := Nat.sub_le_iff_le_add.mp this
        have h6 : (P.card : ℝ) ≤ EU.card + Ms.card := by exact_mod_cast this
        linarith
      have h7 : (Ms.card : ℝ) ≤ 2 := by exact_mod_cast hMs2
      linarith
    linarith
  rw [hFe, ← prod_filter_mul_prod_filter_not (FourierAux.edges G) (fun p => p.1 ∈ U ∧ p.2 ∈ U)]
  have hrest : ∏ p ∈ (FourierAux.edges G).filter (fun p => ¬(p.1 ∈ U ∧ p.2 ∈ U)), ‖f p‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun p _ => norm_nonneg _) (fun p _ => hf1 p)
  have hEUb : ∏ p ∈ EU, ‖f p‖ ≤ Real.exp (-c) ^ EU.card := by
    calc ∏ p ∈ EU, ‖f p‖ ≤ ∏ _p ∈ EU, Real.exp (-c) :=
          Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) hfU
      _ = Real.exp (-c) ^ EU.card := prod_const _
  rw [← hEU]
  calc (∏ p ∈ EU, ‖f p‖) * ∏ p ∈ (FourierAux.edges G).filter (fun p => ¬(p.1 ∈ U ∧ p.2 ∈ U)), ‖f p‖
      ≤ Real.exp (-c) ^ EU.card * 1 :=
        mul_le_mul hEUb hrest (prod_nonneg fun p _ => norm_nonneg _) (by positivity)
    _ = Real.exp (-(c * EU.card)) := by rw [mul_one, ← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-(c * (((U.card : ℝ) ^ 2 - U.card) / 2 - 2))) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hcard hc0))

theorem volume_box_real : (volume : Measure (Fin m → ℝ)).real FourierAux.box = (2 * Real.pi) ^ m := by
  unfold FourierAux.box
  rw [measureReal_def, volume_pi_pi]
  simp only [Real.volume_Icc, prod_const, card_univ, Fintype.card_fin]
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

/-- `∫_S |F_β| ≤ (2π)^m e^{−X}` if `|F_β| ≤ e^{−X}` on `S ⊆ [−π, π]^m`. -/
theorem setIntegral_norm_Fbeta_le (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) {S : Set (Fin m → ℝ)}
    (hS : S ⊆ FourierAux.box) {X : ℝ} (hb : ∀ θ ∈ S, ‖FourierAux.Fbeta G y β θ‖ ≤ Real.exp (-X)) :
    ∫ t in S, ‖FourierAux.Fbeta G y β t‖ ≤ (2 * Real.pi) ^ m * Real.exp (-X) := by
  have hbox : volume (FourierAux.box : Set (Fin m → ℝ)) < ⊤ := by
    unfold FourierAux.box
    rw [volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => by simp
  have hSf : volume S < ⊤ := lt_of_le_of_lt (measure_mono hS) hbox
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) hSf
    (f := fun t => ‖FourierAux.Fbeta G y β t‖) (C := Real.exp (-X)) fun θ hθ => by
      rw [norm_norm]; exact hb θ hθ
  have hvol : (volume : Measure (Fin m → ℝ)).real S ≤ (2 * Real.pi) ^ m := by
    rw [← volume_box_real]
    exact measureReal_mono hS hbox.ne
  calc ∫ t in S, ‖FourierAux.Fbeta G y β t‖ ≤ ‖∫ t in S, ‖FourierAux.Fbeta G y β t‖‖ := le_abs_self _
    _ ≤ Real.exp (-X) * (volume : Measure (Fin m → ℝ)).real S := h
    _ ≤ Real.exp (-X) * (2 * Real.pi) ^ m := mul_le_mul_of_nonneg_left hvol (Real.exp_pos _).le
    _ = (2 * Real.pi) ^ m * Real.exp (-X) := mul_comm _ _

/-- **The final comparison** for the cuts: `(2π)^m e^{−X} ≤ m^{−p} (2π/R)^{m/2} e^{−K₁m}` once
`X ≥ m log 2π + (m/2) log(C₆m/2π) + K₁m + p log m` and `R ≤ C₆m`. -/
theorem cut_compare {m p : ℕ} (hm : 1 ≤ m) {I X J R K₁ C₆ : ℝ} (hI : I ≤ (2 * Real.pi) ^ m * Real.exp (-X))
    (hR : 0 < R) (hC₆ : 0 < C₆) (hRle : R ≤ C₆ * m)
    (hJ : Real.sqrt (2 * Real.pi / R) ^ m * Real.exp (-(K₁ * m)) ≤ J)
    (hX : m * Real.log (2 * Real.pi) + m / 2 * Real.log (C₆ * m / (2 * Real.pi)) + K₁ * m + p * Real.log m ≤ X) :
    I ≤ 1 * (m : ℝ) ^ (-(p : ℝ)) * J := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h2π : 0 < 2 * Real.pi := by positivity
  have h1 : (2 * Real.pi) ^ m * Real.exp (-X) = Real.exp (m * Real.log (2 * Real.pi) - X) := by
    rw [Real.exp_sub, Real.exp_neg, ← div_eq_mul_inv]
    congr 1
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h2π]
    ring_nf
  have h2 : Real.exp (-(m / 2 * Real.log (C₆ * m / (2 * Real.pi)))) ≤ Real.sqrt (2 * Real.pi / R) ^ m := by
    have hpos : 0 < 2 * Real.pi / R := by positivity
    have e : Real.sqrt (2 * Real.pi / R) ^ m = Real.exp (m / 2 * Real.log (2 * Real.pi / R)) := by
      rw [← Real.exp_log (pow_pos (Real.sqrt_pos.mpr hpos) m), Real.log_pow, Real.log_sqrt hpos.le]
      ring_nf
    rw [e, Real.exp_le_exp]
    have hlog : Real.log (2 * Real.pi / (C₆ * m)) ≤ Real.log (2 * Real.pi / R) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_left h2π.le hR hRle)
    have e2 : Real.log (2 * Real.pi / (C₆ * m)) = -Real.log (C₆ * m / (2 * Real.pi)) := by
      rw [← Real.log_inv, inv_div]
    rw [e2] at hlog
    have : (0 : ℝ) ≤ m / 2 := by positivity
    nlinarith
  have h3 : (m : ℝ) ^ (-(p : ℝ)) = Real.exp (-(p * Real.log m)) := by
    rw [Real.rpow_def_of_pos hmr]; ring_nf
  rw [one_mul, h3]
  calc I ≤ Real.exp (m * Real.log (2 * Real.pi) - X) := hI.trans (le_of_eq h1)
    _ ≤ Real.exp (-(p * Real.log m)) * (Real.exp (-(m / 2 * Real.log (C₆ * m / (2 * Real.pi)))) *
          Real.exp (-(K₁ * m))) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; linarith
    _ ≤ Real.exp (-(p * Real.log m)) * (Real.sqrt (2 * Real.pi / R) ^ m * Real.exp (-(K₁ * m))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ Real.exp (-(p * Real.log m)) * J := mul_le_mul_of_nonneg_left hJ (Real.exp_pos _).le

theorem eventually_le_rpow {a : ℝ} (ha : 0 < a) (L : ℝ) : ∃ m₀ : ℕ, ∀ m ≥ m₀, L ≤ (m : ℝ) ^ a := by
  obtain ⟨m₀, hm₀⟩ := eventually_rpow_le (a := -a) (by linarith) (c := 1 / (|L| + 1)) (by positivity)
  refine ⟨max m₀ 1, fun m hm => ?_⟩
  have hmr : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h := hm₀ m (by omega)
  rw [Real.rpow_neg hmr.le, inv_le_comm₀ (Real.rpow_pos_of_pos hmr _) (by positivity), one_div, inv_inv] at h
  linarith [le_abs_self L]

/-- **One sign in the middle ranges**: the coordinates with `t ≤ |θ_j| ≤ π − t` of the more frequent sign form a set
`U` with `cntMid ≤ 2|U|`, and the pair sums in `U` are at distance `≥ 2t` from `2πℤ`. -/
theorem exists_pairs_mid (θ : Fin m → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ U : Finset (Fin m), cntMid t θ ≤ 2 * U.card ∧ ∀ j ∈ U, ∀ k ∈ U, j ≠ k → ∃ z : ℤ,
      |θ j + θ k - 2 * Real.pi * z| ≤ Real.pi ∧ 2 * t ≤ |θ j + θ k - 2 * Real.pi * z| := by
  set Mid := univ.filter fun j => t ≤ |θ j| ∧ |θ j| ≤ Real.pi - t with hMid
  set Mp := Mid.filter fun j => 0 ≤ θ j with hMp
  set Mn := Mid.filter fun j => ¬ 0 ≤ θ j with hMn
  have hsplit : Mp.card + Mn.card = Mid.card := Finset.card_filter_add_card_filter_not _
  have hcnt : cntMid t θ = Mid.card := rfl
  by_cases hle : Mn.card ≤ Mp.card
  · refine ⟨Mp, by omega, fun j hj k hk _ => ?_⟩
    rw [hMp, mem_filter, hMid, mem_filter] at hj hk
    obtain ⟨⟨-, hj1, hj2⟩, hj0⟩ := hj
    obtain ⟨⟨-, hk1, hk2⟩, hk0⟩ := hk
    rw [abs_of_nonneg hj0] at hj1 hj2
    rw [abs_of_nonneg hk0] at hk1 hk2
    by_cases hx : θ j + θ k ≤ Real.pi
    · refine ⟨0, ?_, ?_⟩ <;> simp only [Int.cast_zero, mul_zero, sub_zero] <;>
        rw [abs_of_nonneg (by linarith)] <;> linarith
    · refine ⟨1, ?_, ?_⟩ <;> simp only [Int.cast_one, mul_one] <;>
        rw [abs_of_nonpos (by linarith [Real.pi_pos])] <;> linarith
  · refine ⟨Mn, by omega, fun j hj k hk _ => ?_⟩
    rw [hMn, mem_filter, hMid, mem_filter] at hj hk
    obtain ⟨⟨-, hj1, hj2⟩, hj0⟩ := hj
    obtain ⟨⟨-, hk1, hk2⟩, hk0⟩ := hk
    push Not at hj0 hk0
    rw [abs_of_neg hj0] at hj1 hj2
    rw [abs_of_neg hk0] at hk1 hk2
    by_cases hx : -Real.pi ≤ θ j + θ k
    · refine ⟨0, ?_, ?_⟩ <;> simp only [Int.cast_zero, mul_zero, sub_zero] <;>
        rw [abs_of_nonpos (by linarith)] <;> linarith
    · refine ⟨-1, ?_, ?_⟩ <;> simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, sub_neg_eq_add] <;>
        rw [abs_of_nonneg (by linarith [Real.pi_pos])] <;> linarith

/-- **`|F_β|` from two disjoint sets with separated cross sums**: `|F_β(θ)| ≤ exp(−(2/π²) w_lo t² (|U₁||U₂| − 2))`. -/
theorem norm_Fbeta_le_of_cross (G : Host m) (hG : G.IsNearComplete 2) (y : Fin m → ℕ) (β θ : Fin m → ℝ)
    (U₁ U₂ : Finset (Fin m)) (hdisj : Disjoint U₁ U₂) {wlo t : ℝ} (hwlo0 : 0 ≤ wlo)
    (hw : ∀ j k, wlo ≤ lam β j k * (1 - lam β j k)) (ht : 0 ≤ t)
    (hU : ∀ j ∈ U₁, ∀ k ∈ U₂, ∃ z : ℤ, |θ j + θ k - 2 * Real.pi * z| ≤ Real.pi ∧
      t ≤ |θ j + θ k - 2 * Real.pi * z|) :
    ‖FourierAux.Fbeta G y β θ‖ ≤
      Real.exp (-(2 / Real.pi ^ 2 * wlo * t ^ 2 * ((U₁.card : ℝ) * U₂.card - 2))) := by
  set f : Fin m × Fin m → ℂ := fun p =>
    1 + (lam β p.1 p.2 : ℂ) * (Complex.exp (Complex.I * (θ p.1 + θ p.2)) - 1) with hf
  have hf1 : ∀ p, ‖f p‖ ≤ 1 := fun p => by
    have hl := lam_mem β p.1 p.2
    have h := ElemAux.norm_factor_le hl.1.le hl.2.le (θ p.1 + θ p.2)
    refine (by simpa [hf] using h : ‖f p‖ ≤ _).trans ?_
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg (mul_nonneg hl.1.le (by linarith [hl.2])) (by linarith [Real.cos_le_one (θ p.1 + θ p.2)])
  set c := 2 / Real.pi ^ 2 * wlo * t ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set cross : Fin m × Fin m → Prop := fun p => (p.1 ∈ U₁ ∧ p.2 ∈ U₂) ∨ (p.1 ∈ U₂ ∧ p.2 ∈ U₁) with hcross
  set EU := (FourierAux.edges G).filter cross with hEU
  have hfU : ∀ p ∈ EU, ‖f p‖ ≤ Real.exp (-c) := fun p hp => by
    rw [hEU, mem_filter] at hp
    obtain ⟨-, hcr⟩ := hp
    have hl := lam_mem β p.1 p.2
    obtain ⟨z, hz1, hz2⟩ : ∃ z : ℤ, |θ p.1 + θ p.2 - 2 * Real.pi * z| ≤ Real.pi ∧
        t ≤ |θ p.1 + θ p.2 - 2 * Real.pi * z| := by
      rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hU p.1 h1 p.2 h2
      · obtain ⟨z, hz⟩ := hU p.2 h2 p.1 h1
        exact ⟨z, by rw [add_comm]; exact hz⟩
    have hb := ElemAux.boring_a hl.1.le hl.2.le (θ p.1 + θ p.2) z hz1
    have e : f p = 1 + (lam β p.1 p.2 : ℂ) * (Complex.exp (Complex.I * ((θ p.1 + θ p.2 : ℝ) : ℂ)) - 1) := by
      simp only [hf]; push_cast; ring_nf
    rw [e]
    refine hb.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    have hsq : t ^ 2 ≤ (θ p.1 + θ p.2 - 2 * Real.pi * z) ^ 2 := by
      rw [← sq_abs (θ p.1 + θ p.2 - 2 * Real.pi * z)]
      exact pow_le_pow_left₀ ht hz2 2
    have hπ : 0 < 2 / Real.pi ^ 2 := by positivity
    have hw0 : 0 ≤ lam β p.1 p.2 * (1 - lam β p.1 p.2) := mul_nonneg hl.1.le (by linarith [hl.2])
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hw p.1 p.2) hπ.le) hsq (sq_nonneg _) (mul_nonneg hπ.le hw0)
  have hFe : ‖FourierAux.Fbeta G y β θ‖ = ∏ p ∈ FourierAux.edges G, ‖f p‖ := by
    unfold FourierAux.Fbeta
    rw [norm_mul, norm_prod]
    have h2 : ‖Complex.exp (-(Complex.I * ∑ j, (y j : ℂ) * θ j))‖ = 1 := by
      have : -(Complex.I * ∑ j, (y j : ℂ) * θ j) = ((-(∑ j, (y j : ℝ) * θ j) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h2, mul_one]
  have hcard : (U₁.card : ℝ) * U₂.card - 2 ≤ EU.card := by
    set g : Fin m × Fin m → Fin m × Fin m := fun p => if p.1 < p.2 then p else p.swap with hg
    set P := (U₁ ×ˢ U₂).image g with hP
    have hPc : P.card = U₁.card * U₂.card := by
      rw [hP, card_image_of_injOn, card_product]
      intro p hp q hq hpq
      rw [coe_product, Set.mem_prod] at hp hq
      have hne : ∀ x ∈ U₁, ∀ x' ∈ U₂, x ≠ x' := fun x hx x' hx' h =>
        Finset.disjoint_left.mp hdisj hx (h ▸ hx')
      simp only [hg] at hpq
      split_ifs at hpq with h1 h2 h2
      · exact hpq
      · exfalso
        have e1 : p.1 = q.2 := congrArg Prod.fst hpq
        exact hne _ hp.1 _ hq.2 e1
      · exfalso
        have e1 : p.2 = q.1 := congrArg Prod.fst hpq
        exact hne _ hq.1 _ hp.2 e1.symm
      · exact Prod.ext (by simpa using congrArg Prod.snd hpq) (by simpa using congrArg Prod.fst hpq)
    set Ms := univ.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ G.adj p.1 p.2 = false) with hMs
    have hMs2 : Ms.card ≤ 2 := hG
    have hsub : P \ Ms ⊆ EU := by
      intro q hq
      rw [mem_sdiff, hP, mem_image] at hq
      obtain ⟨⟨p, hp, rfl⟩, hnot⟩ := hq
      rw [mem_product] at hp
      have hne : p.1 ≠ p.2 := fun h => Finset.disjoint_left.mp hdisj hp.1 (h ▸ hp.2)
      have hlt : (g p).1 < (g p).2 := by
        simp only [hg]; split_ifs with h
        · exact h
        · exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
      have hcr : cross (g p) := by
        simp only [hcross, hg]; split_ifs
        · exact Or.inl ⟨hp.1, hp.2⟩
        · exact Or.inr ⟨hp.2, hp.1⟩
      rw [hEU, mem_filter, FourierAux.mem_edges]
      refine ⟨⟨hlt, ?_⟩, hcr⟩
      by_contra hadj
      exact hnot (by simp [hMs, hlt, hadj])
    have h1 := card_le_card hsub
    have h2 := Finset.le_card_sdiff Ms P
    have h5 : (P.card : ℝ) - Ms.card ≤ EU.card := by
      have := Nat.sub_le_iff_le_add.mp (le_trans h2 h1)
      have h6 : (P.card : ℝ) ≤ EU.card + Ms.card := by exact_mod_cast this
      linarith
    have h7 : (Ms.card : ℝ) ≤ 2 := by exact_mod_cast hMs2
    rw [hPc] at h5
    push_cast at h5
    linarith
  rw [hFe, ← prod_filter_mul_prod_filter_not (FourierAux.edges G) cross]
  have hrest : ∏ p ∈ (FourierAux.edges G).filter (fun p => ¬ cross p), ‖f p‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun p _ => norm_nonneg _) (fun p _ => hf1 p)
  have hEUb : ∏ p ∈ EU, ‖f p‖ ≤ Real.exp (-c) ^ EU.card := by
    calc ∏ p ∈ EU, ‖f p‖ ≤ ∏ _p ∈ EU, Real.exp (-c) :=
          Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) hfU
      _ = Real.exp (-c) ^ EU.card := prod_const _
  rw [← hEU]
  calc (∏ p ∈ EU, ‖f p‖) * ∏ p ∈ (FourierAux.edges G).filter (fun p => ¬ cross p), ‖f p‖
      ≤ Real.exp (-c) ^ EU.card * 1 :=
        mul_le_mul hEUb hrest (prod_nonneg fun p _ => norm_nonneg _) (by positivity)
    _ = Real.exp (-(c * EU.card)) := by rw [mul_one, ← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-(c * ((U₁.card : ℝ) * U₂.card - 2))) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hcard hc0))

end MainAux

end RegularSampling.IM
