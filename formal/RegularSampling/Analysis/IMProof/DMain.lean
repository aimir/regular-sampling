/-
  Daughter theorem, layer D4e: the induction of [Isaev, arXiv:2508.16952, Theorem T:decompositions]. With
  `λ_j = E^{[j,n)} exp(P − Σ_{r≤s} κ_{j,r}) − 1`: `λ_n = 0`, `1 + λ_j = E^j(e^{d_j}(1 + λ_{j+1}))` with
  `d_j = Σ_{r≤s} (κ_{j+1,r} − κ_{j,r})`, the tail estimate `‖E^j e^{d_j} − 1‖_γ ≤ 2 (4α)^{s+1}` (the coefficients of
  `exp(Σ_{r≤s} d_r z^r)` of order `≤ s` are killed by `E^j`), and the split of `λ_{j+1}` into `j`-free and
  `j`-restricted parts give `‖λ_0‖_γ ≤ e^{n(8α)^{s+1}} − 1`.
-/
import RegularSampling.Analysis.IMProof.DIncr
import RegularSampling.Analysis.IMProof.DExpSum

namespace RegularSampling.IM.DAlg

open MeasureTheory Finset Function DMob DExp PowerSeries

variable {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, Nonempty (Ω i)]
variable (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- Evaluation at `(U, x)`. -/
def evalA (U : Finset (Fin n)) (x : ∀ i, Ω i) : A Ω →ₐ[ℂ] ℂ where
  toFun X := X.1 U x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem expA_mem_free {k : Fin n} {X : A Ω} (hX : X ∈ free k) : expA X ∈ free k := fun t => by
  refine A.ext' fun U x => ?_
  have := congrArg (fun Y : A Ω => Y.1 U x) (hX t)
  simp only [R_apply] at this
  simp only [R_apply, expA_apply, this]

theorem coeff_polyA (Δ : (A Ω)⟦X⟧) (s q : ℕ) :
    coeff q (∑ r ∈ Icc 1 s, C (coeff r Δ) * X ^ r : (A Ω)⟦X⟧) = if q ∈ Icc 1 s then coeff q Δ else 0 := by
  simp only [map_sum, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]

/-- **The tail estimate** for one level. -/
theorem tail_bound (P : A Ω) {γ : ℝ} (hγ : 0 ≤ γ) {j : ℕ} (hj : j < n) {s : ℕ} {R : ℝ} (hR : 4 ≤ R)
    (hd : ∀ B, ∑ r ∈ range (B + 1), R ^ r * N γ (coeff r (kap μ P (j + 1) - kap μ P j)) ≤ 1 / 3) :
    N γ (E μ ⟨j, hj⟩ (expA (∑ r ∈ Icc 1 s, coeff r (kap μ P (j + 1) - kap μ P j))) - 1) ≤
      2 * (R⁻¹) ^ (s + 1) := by
  set k : Fin n := ⟨j, hj⟩
  set Δ := kap μ P (j + 1) - kap μ P j with hΔ
  have hΔ0 : constantCoeff Δ = 0 := by rw [hΔ, map_sub, constantCoeff_kap, constantCoeff_kap, sub_zero]
  set D : (A Ω)⟦X⟧ := ∑ r ∈ Icc 1 s, C (coeff r Δ) * X ^ r with hD
  have hD0 : constantCoeff D = 0 := constantCoeff_poly _ s
  set Pp := pexp (𝕜 := ℂ) D with hPp
  have hR0 : 0 < R := by linarith
  have hT := N_isMaj (Ω := Ω) hγ
  -- low coefficients are killed by `E^j`
  have hagree : Agree s D Δ := fun q hq => by
    rw [hD, coeff_polyA]
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · subst h0; simp [coeff_zero_eq_constantCoeff_apply, hΔ0]
    · rw [if_pos (by simp; omega)]
  have hEq : ∀ q ≤ s, E μ k (coeff q Pp) = if q = 0 then 1 else 0 := fun q hq => by
    rw [hPp, (Agree.pexp (𝕜 := ℂ) hD0 hΔ0 hagree) q hq,
      show E μ k (coeff q (pexp (𝕜 := ℂ) Δ)) = coeff q (cmap (E μ k) (pexp (𝕜 := ℂ) Δ)) from
        (coeff_cmap _ _ _).symm, E_pexp_incr μ P hj, coeff_one]
  have hsumE : E μ k (∑ q ∈ range (s + 1), coeff q Pp) = 1 := by
    rw [map_sum, sum_congr rfl fun q hq => hEq q (by simp at hq; omega), sum_ite_eq']; simp
  -- pointwise summation to the exponential
  set d := ∑ r ∈ Icc 1 s, coeff r Δ
  have hsum : ∀ U x, HasSum (fun q => (coeff q Pp).1 U x) ((expA d).1 U x) := fun U x => by
    have h1 : ∀ q, (coeff q Pp).1 U x = coeff q (pexp (𝕜 := ℂ)
        (∑ r ∈ Icc 1 s, C ((coeff r Δ).1 U x) * X ^ r : ℂ⟦X⟧)) := fun q => by
      have e := congrArg (coeff q) (map_pexp (𝕜 := ℂ) (evalA U x) D)
      rw [coeff_map] at e
      refine e.trans ?_
      congr 2
      simp only [hD, map_sum, map_mul, map_C, map_pow, map_X]
      rfl
    simp only [h1, expA_apply, d, A.sum_apply]
    exact (hasSum_pexp_poly (fun r => (coeff r Δ).1 U x) s).1
  -- the coefficient bound
  have hcoef : ∀ q, N γ (coeff q Pp) ≤ Real.exp (1 / 3) * (R⁻¹) ^ q := fun q => by
    have hevD : ev (N γ) R q D ≤ 1 / 3 := by
      refine le_trans (sum_le_sum fun r _ => ?_) (hd q)
      rw [hD, coeff_polyA]
      split_ifs
      · rfl
      · rw [hT.zero, mul_zero]; exact mul_nonneg (pow_nonneg hR0.le r) (N_nonneg _ _)
    have h1 : R ^ q * N γ (coeff q Pp) ≤ ev (N γ) R q Pp :=
      single_le_sum (f := fun q' => R ^ q' * N γ (coeff q' Pp))
        (fun q' _ => mul_nonneg (pow_nonneg hR0.le q') (N_nonneg _ _)) (self_mem_range_succ q)
    have h2 := (h1.trans (ev_pexp hT hR0.le hD0 q)).trans (Real.exp_le_exp.mpr hevD)
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hR0 q), mul_comm]
    exact h2
  -- the remainder after degree `s`
  set F : ℕ → A Ω := fun q => if q < s + 1 then 0 else coeff q Pp
  set G := expA d - ∑ q ∈ range (s + 1), coeff q Pp
  have hFG : ∀ U x, HasSum (fun q => (F q).1 U x) (G.1 U x) := fun U x => by
    have hfin : HasSum (fun q => if q ∈ range (s + 1) then (coeff q Pp).1 U x else 0)
        (∑ q ∈ range (s + 1), (coeff q Pp).1 U x) := by
      have h : HasSum (fun q => if q ∈ range (s + 1) then (coeff q Pp).1 U x else 0)
          (∑ q ∈ range (s + 1), if q ∈ range (s + 1) then (coeff q Pp).1 U x else 0) :=
        hasSum_sum_of_ne_finset_zero (fun q hq => by simp only [hq, if_false])
      rwa [sum_congr rfl fun q hq => if_pos hq] at h
    have := (hsum U x).sub hfin
    simp only [G, F, A.sub_apply, A.sum_apply]
    refine this.congr_fun fun q => ?_
    by_cases hq : q < s + 1
    · simp [hq]
    · simp [hq, mem_range]
  have hr : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hr0 : 0 ≤ R⁻¹ := inv_nonneg.mpr hR0.le
  have hFb : ∀ q, N γ (F q) ≤ if q < s + 1 then 0 else Real.exp (1 / 3) * (R⁻¹) ^ q := fun q => by
    simp only [F]; split_ifs
    · rw [hT.zero]
    · exact hcoef q
  have hgeo : Summable fun q => Real.exp (1 / 3) * (R⁻¹) ^ q :=
    (summable_geometric_of_lt_one hr0 hr).mul_left _
  have hFs : Summable fun q => N γ (F q) :=
    Summable.of_nonneg_of_le (fun q => N_nonneg _ _)
      (fun q => (hFb q).trans (by split_ifs <;> first | positivity | exact le_rfl)) hgeo
  have hlast : ∑' q, N γ (F q) ≤ Real.exp (1 / 3) * ((R⁻¹) ^ (s + 1) / (1 - R⁻¹)) := by
    refine Real.tsum_le_of_sum_range_le (fun q => N_nonneg _ _) fun m => ?_
    refine (sum_le_sum fun q _ => hFb q).trans ?_
    calc ∑ q ∈ range m, (if q < s + 1 then 0 else Real.exp (1 / 3) * (R⁻¹) ^ q)
        ≤ ∑ q ∈ Ico (s + 1) (max m (s + 1)), Real.exp (1 / 3) * (R⁻¹) ^ q := by
          have e : ∀ q, (if q < s + 1 then (0 : ℝ) else Real.exp (1 / 3) * (R⁻¹) ^ q) =
              if ¬(q < s + 1) then Real.exp (1 / 3) * (R⁻¹) ^ q else 0 := fun q => by
            split_ifs <;> simp_all
          rw [sum_congr rfl fun q _ => e q, ← sum_filter]
          refine sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun q _ _ => by positivity)
          simp only [mem_filter, mem_range, not_lt] at hq
          simp only [mem_Ico]; omega
      _ = Real.exp (1 / 3) * ∑ q ∈ Ico (s + 1) (max m (s + 1)), (R⁻¹) ^ q := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hr0 hr) (Real.exp_pos _).le
  have hE : E μ k (expA d) - 1 = E μ k G := by rw [map_sub, hsumE]
  rw [hE]
  refine (N_E_le μ hγ k G).trans ((N_le_tsum γ hFG hFs).trans (hlast.trans ?_))
  -- `e^{1/3} · r^{s+1}/(1 − r) ≤ 2 r^{s+1}` for `r ≤ 1/4`
  have he : Real.exp (1 / 3) ≤ 3 / 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := 1 / 3) (by norm_num)
    have := (le_abs_self _).trans this
    linarith
  have hr4 : R⁻¹ ≤ 1 / 4 := by rw [inv_le_comm₀ hR0 (by norm_num)]; linarith
  have hpow : 0 ≤ (R⁻¹) ^ (s + 1) := pow_nonneg hr0 _
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

/-! ### The induction -/

variable (P : A Ω) (s : ℕ)

/-- `S_j = Σ_{r=1}^s κ_{j,r}`. -/
noncomputable def Ssum (j : ℕ) : A Ω := ∑ r ∈ Icc 1 s, coeff r (kap μ P j)

/-- `λ_j = E^{[j,n)} exp(P − S_j) − 1`. -/
noncomputable def lam (j : ℕ) : A Ω := Eiter μ j (expA (P - Ssum μ P s j)) - 1

theorem Ssum_top (hs : 1 ≤ s) {j : ℕ} (hj : n ≤ j) : Ssum μ P s j = P := by
  rw [Ssum, kap_of_ge μ P hj]
  simp only [coeff_monomial_one]
  rw [sum_ite_eq']
  simp [hs]

theorem lam_top (hs : 1 ≤ s) : lam μ P s n = 0 := by
  rw [lam, Ssum_top μ P s hs le_rfl, Eiter_of_ge μ le_rfl, sub_self, expA_zero]
  simp

theorem Ssum_free (j : ℕ) : ∀ k : Fin n, j ≤ k.val → Ssum μ P s j ∈ free k := fun k hk =>
  (free k).sum_mem fun r _ => kap_free μ P j k hk r

theorem Ssum_sub (j : ℕ) :
    Ssum μ P s (j + 1) - Ssum μ P s j = ∑ r ∈ Icc 1 s, coeff r (kap μ P (j + 1) - kap μ P j) := by
  rw [Ssum, Ssum, ← sum_sub_distrib]; simp only [map_sub]

/-- `1 + λ_j = E^j(e^{d_j}(1 + λ_{j+1}))`. -/
theorem lam_rec {j : ℕ} (hj : j < n) :
    1 + lam μ P s j = E μ ⟨j, hj⟩ (expA (Ssum μ P s (j + 1) - Ssum μ P s j) * (1 + lam μ P s (j + 1))) := by
  have hfree : ∀ k : Fin n, j + 1 ≤ k.val → expA (Ssum μ P s (j + 1) - Ssum μ P s j) ∈ free k :=
    fun k hk => expA_mem_free ((free k).sub_mem (Ssum_free μ P s (j + 1) k hk) (Ssum_free μ P s j k (by omega)))
  have e1 : ∀ m, 1 + lam μ P s m = Eiter μ m (expA (P - Ssum μ P s m)) := fun m => by
    rw [lam, add_sub_cancel]
  have e2 : P - Ssum μ P s j = (Ssum μ P s (j + 1) - Ssum μ P s j) + (P - Ssum μ P s (j + 1)) := by abel
  rw [e1, e1, Eiter_of_lt μ hj, LinearMap.comp_apply, e2, expA_add, Eiter_mul_left μ (j + 1) hfree]

/-- One step of the induction: `‖E^k(e^d(1 + L)) − 1‖ ≤ (1 + ‖L‖) ‖E^k e^d − 1‖ + ‖L‖` if `‖d‖ ≤ γ`. -/
theorem lam_step {γ : ℝ} (hγ : 0 ≤ γ) (k : Fin n) (L d : A Ω) (hd : N γ d ≤ γ) :
    N γ (E μ k (expA d * (1 + L)) - 1) ≤ (1 + N γ L) * N γ (E μ k (expA d) - 1) + N γ L := by
  set L1 := freePart k L
  set L2 := L - L1
  have h1 : (1 : A Ω) + L1 ∈ free k := (free k).add_mem (free k).one_mem (freePart_mem k L)
  have e1 : E μ k (expA d * (1 + L)) - 1 =
      (1 + L1) * (E μ k (expA d) - 1) + L1 + E μ k (L2 * expA d) := by
    have : expA d * (1 + L) = (1 + L1) * expA d + L2 * expA d := by simp only [L2]; ring
    rw [this, map_add, E_mul_left μ h1]; ring
  have hsplit := N_split γ k L
  have hL1 : N γ L1 ≤ N γ L := by have := N_nonneg γ L2; linarith
  have hres := N_E_res μ (γ := γ) k (res_mul (resPart_res k L) (expA d))
  have hmul : N γ (L2 * expA d) ≤ N γ L2 * Real.exp γ :=
    (N_mul hγ _ _).trans (mul_le_mul_of_nonneg_left ((N_expA hγ d).trans (Real.exp_le_exp.mpr hd))
      (N_nonneg _ _))
  have h3 : N γ (E μ k (L2 * expA d)) ≤ N γ L2 := by
    refine hres.trans ?_
    calc Real.exp (-γ) * N γ (L2 * expA d) ≤ Real.exp (-γ) * (N γ L2 * Real.exp γ) :=
          mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
      _ = N γ L2 := by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h4 : N γ ((1 + L1) * (E μ k (expA d) - 1)) ≤ (1 + N γ L) * N γ (E μ k (expA d) - 1) := by
    refine (N_mul hγ _ _).trans (mul_le_mul_of_nonneg_right ?_ (N_nonneg _ _))
    exact (N_add γ _ _).trans (by rw [N_one]; linarith)
  rw [e1]
  refine (N_add γ _ _).trans ?_
  refine (add_le_add ((N_add γ _ _).trans (add_le_add h4 le_rfl)) h3).trans ?_
  linarith

theorem lam_bound {γ : ℝ} (hγ : 0 ≤ γ) (hs : 1 ≤ s) {η : ℝ} (hη : 0 ≤ η)
    (hlev : ∀ (j : ℕ) (hj : j < n), N γ (Ssum μ P s (j + 1) - Ssum μ P s j) ≤ γ ∧
      N γ (E μ ⟨j, hj⟩ (expA (Ssum μ P s (j + 1) - Ssum μ P s j)) - 1) ≤ Real.exp η - 1)
    (j : ℕ) (hjn : j ≤ n) : N γ (lam μ P s j) ≤ Real.exp ((n - j : ℕ) * η) - 1 := by
  by_cases hj : j < n
  · have ih := lam_bound hγ hs hη hlev (j + 1) hj
    have hrec := lam_rec μ P s hj
    have hl : lam μ P s j = E μ ⟨j, hj⟩ (expA (Ssum μ P s (j + 1) - Ssum μ P s j) * (1 + lam μ P s (j + 1))) - 1 := by
      rw [← hrec]; ring
    rw [hl]
    obtain ⟨hd, he⟩ := hlev j hj
    refine (lam_step μ hγ _ _ _ hd).trans ?_
    have hL0 := N_nonneg γ (lam μ P s (j + 1))
    have hm : ((n - j : ℕ) : ℝ) * η = ((n - (j + 1) : ℕ) : ℝ) * η + η := by
      rw [show n - j = n - (j + 1) + 1 by omega]; push_cast; ring
    rw [hm, Real.exp_add]
    have hε0 : 0 ≤ N γ (E μ ⟨j, hj⟩ (expA (Ssum μ P s (j + 1) - Ssum μ P s j)) - 1) := N_nonneg _ _
    nlinarith [Real.exp_pos (((n - (j + 1) : ℕ) : ℝ) * η)]
  · have : j = n := by omega
    subst this
    rw [lam_top μ P s hs]
    simp [N, supm, mc, mob]
termination_by n - j

/-- **The decomposition theorem** (Theorem `T:decompositions` of [Isaev, arXiv:2508.16952], with the bound
`e^{n(8α)^{s+1}} − 1`): if `Σ_{W ∋ i} Γ_{W,α}(P) ≤ α/2` for every `i`, with `0 < α ≤ 1/16`, then
`‖λ_0‖_α ≤ e^{n(8α)^{s+1}} − 1`. -/
theorem lam_zero_bound (hs : 1 ≤ s) {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 16)
    (hP : ∀ i : Fin n, ∑ W ∈ univ.filter (i ∈ ·), Gam a W P ≤ a / 2) :
    N a (lam μ P s 0) ≤ Real.exp (n * (8 * a) ^ (s + 1)) - 1 := by
  set R := (4 * a)⁻¹ with hRdef
  have hR4 : 4 ≤ R := by
    rw [hRdef, le_inv_comm₀ (by norm_num) (by positivity)]; linarith
  have hR0 : 0 ≤ R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hPR : ∀ i : Fin n, R * ∑ W ∈ univ.filter (i ∈ ·), Gam a W P ≤ 1 / 8 := fun i => by
    calc R * ∑ W ∈ univ.filter (i ∈ ·), Gam a W P ≤ R * (a / 2) := mul_le_mul_of_nonneg_left (hP i) hR0
      _ = 1 / 8 := by rw [hRdef]; field_simp; ring
  have hZ := Zf_bound μ a P ha0.le hR0 hPR
  have hη : 0 ≤ (8 * a) ^ (s + 1) := by positivity
  have key := lam_bound μ P s ha0.le hs hη (fun j hj => by
    obtain ⟨hB, h1⟩ := incr_bounds μ a P ha0.le hR0 hZ hj
    have hd0 : ∀ r, 0 ≤ N a (coeff r (kap μ P (j + 1) - kap μ P j)) := fun r => N_nonneg _ _
    have hsum := incr_sum_le hR1 _ hd0 hB s
    have hG : Gam a {(⟨j, hj⟩ : Fin n)} P ≤ a / 2 := by
      refine le_trans ?_ (hP ⟨j, hj⟩)
      exact single_le_sum (f := fun W => Gam a W P) (fun W _ => Gam_nonneg _ _ _) (by simp)
    have hR2 : (R ^ 2)⁻¹ = 16 * a ^ 2 := by rw [hRdef]; field_simp; ring
    rw [Ssum_sub]
    refine ⟨?_, ?_⟩
    · refine (N_sum a _ _).trans (hsum.trans ?_)
      rw [hR2]
      nlinarith
    · refine (tail_bound μ P ha0.le hj hR4 hB).trans ?_
      have h1 : R⁻¹ = 4 * a := by rw [hRdef, inv_inv]
      rw [h1]
      have h2 : 2 * (4 * a) ^ (s + 1) ≤ (8 * a) ^ (s + 1) := by
        have e : (8 * a) ^ (s + 1) = 2 ^ (s + 1) * (4 * a) ^ (s + 1) := by rw [← mul_pow]; ring
        rw [e]
        have : (2 : ℝ) ≤ 2 ^ (s + 1) := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (s + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        exact mul_le_mul_of_nonneg_right this (by positivity)
      linarith [Real.add_one_le_exp ((8 * a) ^ (s + 1))]) 0 (Nat.zero_le n)
  simpa using key

end RegularSampling.IM.DAlg
