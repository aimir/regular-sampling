/-
  [IM] layer L10: the spine of the proofs of Theorems 1.2 and 1.4 (arXiv:2508.18731), for hosts `K_m` minus at most
  two edges.
  * `IMCore`: [IM] Assumptions 1.1 for these hosts. It is `IMHyp` without the density cap `λ ≤ 3/5`, which is
    SAR-FULL's restriction, not [IM]'s; dropping it lets §6 apply Theorem 1.2 to `G − uw`.
  * Leaf here: `boxing` ([IM] Theorem `boxingOK`, layers L7–L9). `cum_diff` (the cumulant sums for `y` and
    `y − e_u − e_w` differ by `O(1/(Λm))`, [IM] §6) is proved in `CumDiff.lean` from L4's `cumdiff`. `exists_goodT` is proved in `GoodT.lean`; `inbox`
    is proved in `Inbox.lean` from the six steps of [IM] §3.
  * `integral_F_asymp` (`∫_{[−π,π]^m} F_β = 2 ∫ e^{−θᵀQ_wθ/2} · exp(Σ_{r≤r₀} κ_r/r!) · e^θ`, `|θ| = O(m^{−p})`) is
    proved from `exists_goodT`, `inbox` and `boxing`.
  * `core_remove` (the hypotheses pass to `G − uw` with degrees `y` and `y − e_u − e_w`, [IM] §6) is proved in
    `Remove.lean`.
  * Proved here: Theorem 1.2 (`count_formula_main`) from L1 (`integral_bigM_Fbeta`), L3 (`integral_gw`) and
    `integral_F_asymp`; Theorem 1.4 (`edge_probability_main`) from Theorem 1.2 at `p = 1` on `G − uw`, the identity
    `N(G, y) = N(G − uw, y) + N(G − uw, y − e_u − e_w)`, and `cum_diff`.
-/
import RegularSampling.Analysis.IMProof.Core
import RegularSampling.Analysis.IMProof.Box
import RegularSampling.Analysis.IMProof.GoodT
import RegularSampling.Analysis.IMProof.Inbox
import RegularSampling.Analysis.IMProof.Boxing
import RegularSampling.Analysis.IMProof.CumDiff
import RegularSampling.Analysis.IMProof.Remove
import RegularSampling.Analysis.EdgeCount
import RegularSampling.Analysis.IMProof.Fourier
import RegularSampling.Analysis.IMProof.Gauss
import RegularSampling.Analysis.IMProof.Elementary

namespace RegularSampling.IM

namespace MainAux

open Finset MeasureTheory

variable {m : ℕ}

/-! ### Leaves -/

/-- **[IM] Theorem `boxingOK`** (layers L7–L9 and Lemma `F*lemma`): `∫_{[−π,π]^m} F_β = (2 + η) ∫_{𝓑₀} F_β` with
`|η| ≤ c m^{−p}` (the paper has `e^{−Ω(log² m)}`), for every good `T` and every small enough `ε`. -/
theorem boxing (p : ℕ) (hp : 1 ≤ p) (a b σ B C K : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ),
      IMCore 2 a b σ B C G y β → ∀ T, GoodT (Qw G β) (bigLambda G y * m) K T →
        ∃ η : ℂ, ‖η‖ ≤ c * (m : ℝ) ^ (-(p : ℝ)) ∧
          ∫ t in FourierAux.box, FourierAux.Fbeta G y β t = (2 + η) * ∫ t in B0 T (rho G y ε), FourierAux.Fbeta G y β t :=
  boxing_proof p hp a b σ B C K hσ0 hσ1 hB hC

/-- `∫_{[−π,π]^m} F_β = 2 · ∫ e^{−θᵀQ_wθ/2} dθ · exp(Σ_{r≤r₀} κ_r/r!) · e^θ` with `|θ| ≤ c m^{−p}`: Theorem `boxingOK`
with Theorem `inbox`. -/
theorem integral_F_asymp (p : ℕ) (hp : 1 ≤ p) (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B)
    (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      ∃ θ : ℂ, ‖θ‖ ≤ c * (m : ℝ) ^ (-(p : ℝ)) ∧
        ∫ t in FourierAux.box, FourierAux.Fbeta G y β t =
          2 * ((∫ x, GaussAux.gw (Qw G β) x : ℝ) : ℂ) * Complex.exp (cumSum G y β (ell0 p σ) (ell0 p σ - 2)) *
            Complex.exp θ := by
  obtain ⟨m₁, K, hT⟩ := exists_goodT a b σ B C hσ0 hσ1 hB hC
  obtain ⟨ε₁, hε₁, hin⟩ := inbox p hp a b σ B C K hσ0 hσ1 hB hC
  obtain ⟨ε₂, hε₂, hbx⟩ := boxing p hp a b σ B C K hσ0 hσ1 hB hC
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  obtain ⟨m₂, c₂, hin'⟩ := hin ε hε (min_le_left _ _)
  obtain ⟨m₃, c₃, hbx'⟩ := hbx ε hε (min_le_right _ _)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  obtain ⟨m₄, hm₄⟩ := exists_rpow_ge hp' (max c₃ 0)
  refine ⟨max (max m₁ m₂) (max m₃ (max m₄ 1)), c₂ + (3 / 4) * max c₃ 0, fun m hm G y β hcore => ?_⟩
  have hm1 : m₁ ≤ m := by omega
  have hm2 : m₂ ≤ m := by omega
  have hm3 : m₃ ≤ m := by omega
  have hm4 : m₄ ≤ m := by omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨T, hTg⟩ := hT m hm1 G y β hcore
  obtain ⟨θ, hθ, hI⟩ := hin' m hm2 G y β hcore T hTg
  obtain ⟨η, hη, hB0⟩ := hbx' m hm3 G y β hcore T hTg
  have hmp : 0 < (m : ℝ) ^ (-(p : ℝ)) := Real.rpow_pos_of_pos hmpos _
  have hη' : ‖η‖ ≤ max c₃ 0 * (m : ℝ) ^ (-(p : ℝ)) :=
    hη.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hmp.le)
  have hsmall : max c₃ 0 * (m : ℝ) ^ (-(p : ℝ)) ≤ 1 := by
    have h1 := hm₄ m hm4
    rw [Real.rpow_neg hmpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hmpos _)]
    exact h1
  have hz : ‖η / 2‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_ofNat]; linarith
  have hne : 1 + η / 2 ≠ 0 := by
    intro h
    have : η / 2 = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hz; norm_num at hz
  refine ⟨θ + Complex.log (1 + η / 2), ?_, ?_⟩
  · have hl := Complex.norm_log_one_add_half_le_self hz
    rw [norm_div, Complex.norm_ofNat] at hl
    calc ‖θ + Complex.log (1 + η / 2)‖ ≤ ‖θ‖ + ‖Complex.log (1 + η / 2)‖ := norm_add_le _ _
      _ ≤ c₂ * (m : ℝ) ^ (-(p : ℝ)) + 3 / 2 * (max c₃ 0 * (m : ℝ) ^ (-(p : ℝ)) / 2) := by linarith
      _ = (c₂ + 3 / 4 * max c₃ 0) * (m : ℝ) ^ (-(p : ℝ)) := by ring
  · rw [hB0, hI, Complex.exp_add, Complex.exp_log hne]
    ring

/-- **[IM] §6, hypotheses for `G − uw`.** For `m ≥ m₀`, if `IMHyp 1` holds for `(G, y, β)` and `uw ∈ G`, then `IMCore 2`
holds (with `a + 1`, `b + 2`, `B/2`) for `G − uw` with degrees `y` and `y − e_u − e_w`, at the same `β`, and
`Λ(G − uw, y) ≥ Λ(G, y)/2`. -/
theorem core_remove (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMHyp 1 a b σ B C G y β →
      ∀ u w : Fin m, G.adj u w = true →
        IMCore 2 (a + 1) (b + 2) σ (B / 2) C (G.remove u w) y β ∧
        IMCore 2 (a + 1) (b + 2) σ (B / 2) C (G.remove u w) (SwapAux.remSeq y u w) β ∧
        bigLambda G y / 2 ≤ bigLambda (G.remove u w) y :=
  core_remove_proof a b σ B C hσ0 hB hC

/-- **[IM] §6, cumulant difference.** Lowering `y_u` and `y_w` by one changes `R_{ℓ₀}` by `i(θ_u + θ_w)`, and the
cumulant sum by `O(1/(Λm))`. -/
theorem cum_diff (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      ∀ u w : Fin m, u ≠ w → IMCore 2 a b σ B C G (SwapAux.remSeq y u w) β →
        ‖cumSum G (SwapAux.remSeq y u w) β (ell0 1 σ) (ell0 1 σ - 2) - cumSum G y β (ell0 1 σ) (ell0 1 σ - 2)‖ ≤
          c / (bigLambda G y * m) :=
  cum_diff_proof a b σ B C hσ0 hσ1 hB hC

/-! ### Theorem 1.2 -/

theorem bigM_pos (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) : 0 < bigM G y β := by
  unfold bigM
  exact mul_pos (prod_pos fun _ _ => by positivity) (Real.exp_pos _)

/-- **[IM] Theorem 1.2** under `IMCore`, from `integral_F_asymp`, L1 and L3. -/
theorem count_formula_main (p : ℕ) (hp : 1 ≤ p) (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B)
    (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      ∃ θ : ℂ, ‖θ‖ ≤ c * (m : ℝ) ^ (-(p : ℝ)) ∧
        (count G y : ℂ) = formulaF G y β (ell0 p σ) (ell0 p σ - 2) * Complex.exp θ := by
  obtain ⟨m₀, c, h⟩ := integral_F_asymp p hp a b σ B C hσ0 hσ1 hB hC
  refine ⟨max m₀ 7, c, fun m hm G y β hcore => ?_⟩
  obtain ⟨θ, hθ, hI⟩ := h m (le_of_max_le_left hm) G y β hcore
  refine ⟨θ, hθ, ?_⟩
  have hpd := Qw_posDef G β (le_of_max_le_right hm) hcore.host
  have hL1 := FourierAux.integral_bigM_Fbeta G y β
  rw [integral_const_mul, hI, GaussAux.integral_gw hpd] at hL1
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have key : (2 * Real.pi) ^ ((m : ℝ) / 2) = (2 * Real.pi) ^ m * (2 * Real.pi) ^ (-(m : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h2π]; congr 1; ring
  rw [key] at hL1
  rw [formulaF_eq]
  generalize (2 * Real.pi) ^ (-(m : ℝ) / 2) = Bv at hL1 ⊢
  generalize (Qw G β).det ^ (-(1 : ℝ) / 2) = D at hL1 ⊢
  have hne : (2 * (Real.pi : ℂ)) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast h2π.ne')
  apply mul_left_cancel₀ hne
  rw [← hL1]
  push_cast
  ring

/-! ### Theorem 1.4: exact identities -/

open Classical in
/-- `N(G, y) = N(G − uw, y) + N(G − uw, y − e_u − e_w)` for an edge `uw`. -/
theorem count_split (G : Host m) (y : Fin m → ℕ) {u w : Fin m} (huw : u ≠ w) (hG : G.adj u w = true)
    (hu : 1 ≤ y u) (hw : 1 ≤ y w) :
    count G y = count (G.remove u w) y + count (G.remove u w) (SwapAux.remSeq y u w) := by
  rw [SwapAux.count_eq_card, ← Finset.card_filter_add_card_filter_not (fun A => A u w = true)]
  have h1 := SwapAux.card_filter_edge G y huw hG hu hw (fun _ => True) (fun _ => Iff.rfl)
  simp only [and_true, Finset.filter_true_of_mem (fun _ _ => trivial)] at h1
  rw [h1, add_comm, SwapAux.count_eq_card, SwapAux.count_eq_card]
  congr 2
  ext A
  simp only [Finset.mem_filter, SwapAux.mem_factors]
  constructor
  · rintro ⟨⟨hs, hsub, hdeg⟩, hA⟩
    refine ⟨hs, fun j k hjk => ?_, hdeg⟩
    simp only [Host.remove, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨hsub j k hjk, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hA hjk
    · exact hA (by rw [hs]; exact hjk)
  · rintro ⟨hs, hsub, hdeg⟩
    refine ⟨⟨hs, fun j k hjk => ?_, hdeg⟩, fun hA => ?_⟩
    · have := hsub j k hjk; simp only [Host.remove, Bool.and_eq_true] at this; exact this.1
    · have := hsub u w hA; simp [Host.remove] at this

theorem sum_remSeq_mul (y : Fin m → ℕ) (β : Fin m → ℝ) {u w : Fin m} (huw : u ≠ w) (hu : 1 ≤ y u)
    (hw : 1 ≤ y w) :
    ∑ j, (SwapAux.remSeq y u w j : ℝ) * β j = ∑ j, (y j : ℝ) * β j - β u - β w := by
  have h : ∀ j, (SwapAux.remSeq y u w j : ℝ) * β j =
      (y j : ℝ) * β j - (if j = u then β j else 0) - (if j = w then β j else 0) := by
    intro j
    unfold SwapAux.remSeq
    by_cases hju : j = u
    · subst hju; simp [huw, Nat.cast_sub hu]; ring
    · by_cases hjw : j = w
      · subst hjw; simp [hju, Nat.cast_sub hw]; ring
      · simp [hju, hjw]
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem bigM_remSeq (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) {u w : Fin m} (huw : u ≠ w)
    (hu : 1 ≤ y u) (hw : 1 ≤ y w) :
    bigM G (SwapAux.remSeq y u w) β = bigM G y β * Real.exp (β u + β w) := by
  unfold bigM
  rw [sum_remSeq_mul y β huw hu hw, mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem exp_eq_odds (x : ℝ) : Real.exp x * (1 - logistic x) = logistic x := by
  unfold logistic
  have : (0 : ℝ) < 1 + Real.exp x := by positivity
  field_simp; ring

theorem formulaF_remSeq (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) {u w : Fin m} (huw : u ≠ w)
    (hu : 1 ≤ y u) (hw : 1 ≤ y w) (ℓ₀ r₀ : ℕ) :
    formulaF G (SwapAux.remSeq y u w) β ℓ₀ r₀ = formulaF G y β ℓ₀ r₀ * (Real.exp (β u + β w) : ℝ) *
      Complex.exp (cumSum G (SwapAux.remSeq y u w) β ℓ₀ r₀ - cumSum G y β ℓ₀ r₀) := by
  rw [formulaF_eq, formulaF_eq, bigM_remSeq G y β huw hu hw, Complex.exp_sub]
  have : Complex.exp (cumSum G y β ℓ₀ r₀) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  push_cast
  ring

theorem formulaF_ne_zero (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (hpd : (Qw G β).PosDef) (ℓ₀ r₀ : ℕ) :
    formulaF G y β ℓ₀ r₀ ≠ 0 := by
  rw [formulaF_eq]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  have h1 := bigM_pos G y β
  have h2 : 0 < (2 * Real.pi) ^ (-(m : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have h3 : 0 < (Qw G β).det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hpd.det_pos _
  exact_mod_cast (by positivity : (0 : ℝ) < 2 * bigM G y β * (2 * Real.pi) ^ (-(m : ℝ) / 2) *
    (Qw G β).det ^ (-(1 : ℝ) / 2)).ne'

/-! ### Theorem 1.4 -/

theorem bigLambda_le (G : Host m) (y : Fin m → ℕ) : bigLambda G y ≤ 1 / 4 := by
  unfold bigLambda; nlinarith [sq_nonneg (density G y - 1 / 2)]

/-- `|P − λ| ≤ 2λ‖ξ‖` when `N'' = N' e^s e^ξ` with `e^s (1 − λ) = λ`, `N = N' + N''`, `N' > 0`, `‖ξ‖ ≤ 1`. -/
theorem ratio_bound {N' N'' lamv s : ℝ} {ξ : ℂ} (hN' : 0 < N') (hN'' : 0 ≤ N'') (hl : 0 ≤ lamv)
    (hs : Real.exp s * (1 - lamv) = lamv) (hrel : (N'' : ℂ) = N' * (Real.exp s : ℝ) * Complex.exp ξ)
    (hξ : ‖ξ‖ ≤ 1) : |N'' / (N' + N'') - lamv| ≤ 2 * lamv * ‖ξ‖ := by
  have hN : 0 < N' + N'' := by linarith
  have hnum : ((N'' * (1 - lamv) - lamv * N' : ℝ) : ℂ) = lamv * N' * (Complex.exp ξ - 1) := by
    push_cast
    rw [hrel]
    have : ((Real.exp s : ℝ) : ℂ) * (1 - lamv) = lamv := by exact_mod_cast hs
    linear_combination (N' : ℂ) * Complex.exp ξ * this
  have habs : |N'' * (1 - lamv) - lamv * N'| ≤ lamv * N' * (2 * ‖ξ‖) := by
    have h1 : ‖((N'' * (1 - lamv) - lamv * N' : ℝ) : ℂ)‖ = lamv * N' * ‖Complex.exp ξ - 1‖ := by
      rw [hnum, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hl,
        Real.norm_of_nonneg hN'.le]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, h1]
    exact mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hξ) (by positivity)
  have : N'' / (N' + N'') - lamv = (N'' * (1 - lamv) - lamv * N') / (N' + N'') := by
    field_simp; ring
  rw [this, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  calc |N'' * (1 - lamv) - lamv * N'| ≤ lamv * N' * (2 * ‖ξ‖) := habs
    _ ≤ 2 * lamv * ‖ξ‖ * (N' + N'') := by
      have := mul_nonneg (mul_nonneg hl (norm_nonneg ξ)) hN''
      nlinarith

/-- **[IM] Theorem 1.4**, from Theorem 1.2 at `p = 1` on `G − uw` ([IM] §6). -/
theorem edge_probability_main (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMHyp 1 a b σ B C G y β →
      ∀ u w : Fin m, G.adj u w = true →
        |(count (G.remove u w) (fun j => if j = u ∨ j = w then y j - 1 else y j) : ℝ) / count G y - lam β u w| ≤
          c * lam β u w / (bigLambda G y * m) := by
  obtain ⟨m₁, c₁, hF⟩ := count_formula_main 1 le_rfl (a + 1) (b + 2) σ (B / 2) C hσ0 hσ1 (by positivity) hC
  obtain ⟨m₂, hR⟩ := core_remove a b σ B C hσ0 hσ1 hB hC
  obtain ⟨m₃, cΔ, hD⟩ := cum_diff (a + 1) (b + 2) σ (B / 2) C hσ0 hσ1 (by positivity) hC
  set K : ℝ := 2 * max cΔ 0 + max c₁ 0 with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨m₄, hm₄⟩ := exists_rpow_ge hσ0 (K / B)
  refine ⟨max (max (max m₁ m₂) (max m₃ m₄)) 7, 2 * K, fun m hm G y β hyp u w huw => ?_⟩
  have hm1 : m₁ ≤ m := by omega
  have hm2 : m₂ ≤ m := by omega
  have hm3 : m₃ ≤ m := by omega
  have hm4 : m₄ ≤ m := by omega
  have hm5 : 7 ≤ m := by omega
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have huw' : u ≠ w := by rintro rfl; rw [G.loopless] at huw; exact Bool.false_ne_true huw
  have hu := hyp.pos u
  have hw := hyp.pos w
  obtain ⟨hc1, hc2, hΛ'⟩ := hR m hm2 G y β hyp u w huw
  set G' := G.remove u w with hG'
  set y'' := SwapAux.remSeq y u w with hy''
  change |(count G' y'' : ℝ) / count G y - lam β u w| ≤ _
  obtain ⟨θ', hθ', hN'⟩ := hF m hm1 G' y β hc1
  obtain ⟨θ'', hθ'', hN''⟩ := hF m hm1 G' y'' β hc2
  have hDb := hD m hm3 G' y β hc1 u w huw' hc2
  have hpd := Qw_posDef G' β hm5 hc1.host
  have hsplit := count_split G y huw' huw hu hw
  -- sizes
  have hΛ : B * (m : ℝ) ^ (σ - 1) ≤ bigLambda G y := hyp.lam
  have hmσ : (m : ℝ) ^ (σ - 1) * m = (m : ℝ) ^ σ := by
    rw [Real.rpow_sub_one hmpos.ne']; field_simp
  have hΛpos : 0 < bigLambda G y := lt_of_lt_of_le (by positivity) hΛ
  have hΛm : K ≤ bigLambda G y * m := by
    have h1 : B * (m : ℝ) ^ σ ≤ bigLambda G y * m := by
      rw [← hmσ, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hΛ hmpos.le
    have h2 : K ≤ B * (m : ℝ) ^ σ := by
      have := hm₄ m hm4; rw [div_le_iff₀ hB] at this; linarith
    linarith
  have hΛ'pos : 0 < bigLambda G' y := by linarith
  have hm1' : (m : ℝ) ^ (-((1 : ℕ) : ℝ)) = 1 / m := by
    rw [Nat.cast_one, Real.rpow_neg_one, one_div]
  rw [hm1'] at hθ' hθ''
  -- the log-odds error ξ
  set D := cumSum G' y'' β (ell0 1 σ) (ell0 1 σ - 2) - cumSum G' y β (ell0 1 σ) (ell0 1 σ - 2) with hDdef
  set ξ : ℂ := D + θ'' - θ' with hξdef
  have hξ : ‖ξ‖ ≤ K / (bigLambda G y * m) := by
    have e1 : ‖D‖ ≤ 2 * max cΔ 0 / (bigLambda G y * m) := by
      refine hDb.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : cΔ * (bigLambda G y * m) ≤ max cΔ 0 * (bigLambda G y * m) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : max cΔ 0 * (bigLambda G y * m) ≤ 2 * max cΔ 0 * (bigLambda G' y * m) := by
        have := mul_le_mul_of_nonneg_left hΛ' (le_max_right cΔ 0)
        nlinarith [le_max_right cΔ 0]
      linarith
    have e2 : ∀ t : ℂ, ‖t‖ ≤ c₁ * (1 / m) → ‖t‖ ≤ max c₁ 0 / 2 / (bigLambda G y * m) := by
      intro t ht
      refine ht.trans ?_
      have hq := bigLambda_le G y
      rw [mul_one_div, div_div, div_le_div_iff₀ hmpos (by positivity)]
      have h0 : 0 ≤ max c₁ 0 := le_max_right _ _
      have hA : 0 ≤ 2 * (bigLambda G y * m) := by positivity
      have h1 : c₁ * (2 * (bigLambda G y * m)) ≤ max c₁ 0 * (2 * (bigLambda G y * m)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hA
      have h2 : max c₁ 0 * (2 * (bigLambda G y * m)) ≤ max c₁ 0 * m :=
        mul_le_mul_of_nonneg_left (by nlinarith) h0
      linarith
    calc ‖ξ‖ ≤ ‖D‖ + ‖θ''‖ + ‖θ'‖ := by
          rw [hξdef]; exact (norm_sub_le _ _).trans (by linarith [norm_add_le D θ''])
      _ ≤ 2 * max cΔ 0 / (bigLambda G y * m) + max c₁ 0 / 2 / (bigLambda G y * m) +
          max c₁ 0 / 2 / (bigLambda G y * m) := by linarith [e2 θ'' hθ'', e2 θ' hθ']
      _ = K / (bigLambda G y * m) := by rw [hK]; ring
  have hξ1 : ‖ξ‖ ≤ 1 := hξ.trans (by rw [div_le_one (by positivity)]; exact hΛm)
  -- N'' = N' e^s e^ξ
  have hFne := formulaF_ne_zero G' y β hpd (ell0 1 σ) (ell0 1 σ - 2)
  have hrel : ((count G' y'' : ℝ) : ℂ) = (count G' y : ℝ) * (Real.exp (β u + β w) : ℝ) * Complex.exp ξ := by
    rw [Complex.ofReal_natCast, Complex.ofReal_natCast, hN'', formulaF_remSeq G' y β huw' hu hw, hN', hξdef,
      hDdef]
    simp only [Complex.exp_sub, Complex.exp_add]
    have : Complex.exp θ' ≠ 0 := Complex.exp_ne_zero _
    have : Complex.exp (cumSum G' y β (ell0 1 σ) (ell0 1 σ - 2)) ≠ 0 := Complex.exp_ne_zero _
    field_simp
    rfl
  have hN'pos : (0 : ℝ) < count G' y := by
    have : (count G' y : ℂ) ≠ 0 := by rw [hN']; exact mul_ne_zero hFne (Complex.exp_ne_zero _)
    have h0 : count G' y ≠ 0 := by exact_mod_cast this
    exact_mod_cast Nat.pos_of_ne_zero h0
  have hlam0 : 0 ≤ lam β u w := (div_pos (Real.exp_pos _) (by positivity)).le
  have hb := ratio_bound hN'pos (Nat.cast_nonneg _) hlam0 (exp_eq_odds (β u + β w)) hrel hξ1
  rw [hsplit, Nat.cast_add]
  refine hb.trans ?_
  calc 2 * lam β u w * ‖ξ‖ ≤ 2 * lam β u w * (K / (bigLambda G y * m)) :=
        mul_le_mul_of_nonneg_left hξ (by positivity)
    _ = 2 * K * lam β u w / (bigLambda G y * m) := by ring

end MainAux

end RegularSampling.IM
