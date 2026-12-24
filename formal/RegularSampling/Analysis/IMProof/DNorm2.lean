/-
  Daughter theorem, layer D2d: the split of a decomposition into its `k`-free and `k`-restricted parts (additive
  for the norm), lower semicontinuity of the norm along pointwise convergent series, `‖e^X‖_γ ≤ e^{‖X‖_γ}`, and the
  contraction of `R^k_t`.
-/
import RegularSampling.Analysis.IMProof.DNorm

namespace RegularSampling.IM.DAlg

open MeasureTheory Finset Function DMob

variable {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]

/-! ### The split -/

theorem isGood_erase (k : Fin n) (X : A Ω) : IsGood (fun U x => X.1 (U.erase k) x) := by
  obtain ⟨C, -, hC⟩ := X.exists_bound
  exact ⟨fun U => X.measurable _, ⟨C, fun U x => hC _ _⟩, fun U x x' h => X.loc fun i hi => h i (mem_of_mem_erase hi)⟩

/-- The `k`-free part `X(U ∖ {k})`. -/
def freePart (k : Fin n) (X : A Ω) : A Ω := ⟨fun U x => X.1 (U.erase k) x, isGood_erase k X⟩

theorem freePart_mem (k : Fin n) (X : A Ω) : freePart k X ∈ free k :=
  mem_free_of_insert fun U x => by simp only [freePart, erase_insert_eq_erase]

theorem mc_freePart (k : Fin n) (X : A Ω) (V : Finset (Fin n)) (x : ∀ i, Ω i) :
    mc (freePart k X) V x = if k ∈ V then 0 else mc X V x :=
  mob_erase (fun W => X.1 W x) k V

theorem mc_resPart (k : Fin n) (X : A Ω) (V : Finset (Fin n)) (x : ∀ i, Ω i) :
    mc (X - freePart k X) V x = if k ∈ V then mc X V x else 0 := by
  rw [mc_sub, mc_freePart]; split_ifs <;> simp

theorem resPart_res (k : Fin n) (X : A Ω) : ∀ V, k ∉ V → ∀ x, mc (X - freePart k X) V x = 0 :=
  fun V hV x => by rw [mc_resPart, if_neg hV]

/-- A product with a `k`-restricted factor is `k`-restricted. -/
theorem res_mul {k : Fin n} {X : A Ω} (hX : ∀ V, k ∉ V → ∀ x, mc X V x = 0) (Y : A Ω) :
    ∀ V, k ∉ V → ∀ x, mc (X * Y) V x = 0 := fun V hV x => by
  rw [mc_mul]
  refine sum_eq_zero fun V₁ _ => sum_eq_zero fun V₂ _ => ?_
  split_ifs with h
  · rw [hX V₁ (fun hk => hV (h ▸ mem_union_left _ hk)) x, zero_mul]
  · rfl

variable [∀ i, Nonempty (Ω i)]

theorem N_split (γ : ℝ) (k : Fin n) (X : A Ω) : N γ (freePart k X) + N γ (X - freePart k X) = N γ X := by
  unfold N
  rw [← sum_add_distrib]
  refine sum_congr rfl fun V _ => ?_
  rw [← mul_add]
  congr 1
  unfold supm
  simp only [mc_freePart, mc_resPart]
  split_ifs <;> simp

/-! ### Lower semicontinuity -/

theorem supm_le_tsum {F : ℕ → A Ω} {G : A Ω} (hF : ∀ U x, HasSum (fun q => (F q).1 U x) (G.1 U x))
    (V : Finset (Fin n)) (hs : Summable fun q => supm (F q) V) : supm G V ≤ ∑' q, supm (F q) V :=
  supm_le fun x => by
    have h : HasSum (fun q => mc (F q) V x) (mc G V x) := by
      unfold mc mob
      have : ∀ q, ∑ W ∈ V.powerset, (-1 : ℂ) ^ (V \ W).card * (F q).1 W x =
          ∑ W ∈ V.powerset, (-1 : ℂ) ^ (V \ W).card * (F q).1 W x := fun q => rfl
      exact hasSum_sum fun W _ => (hF W x).mul_left _
    have hn : ∀ q, ‖mc (F q) V x‖ ≤ supm (F q) V := fun q => le_supm _ _ _
    exact h.norm_le_of_bounded hs.hasSum hn

/-- `‖Σ_q F_q‖_γ ≤ Σ_q ‖F_q‖_γ` for pointwise convergent series. -/
theorem N_le_tsum (γ : ℝ) {F : ℕ → A Ω} {G : A Ω} (hF : ∀ U x, HasSum (fun q => (F q).1 U x) (G.1 U x))
    (hs : Summable fun q => N γ (F q)) : N γ G ≤ ∑' q, N γ (F q) := by
  have hsV : ∀ V, Summable fun q => supm (F q) V := fun V => by
    refine Summable.of_nonneg_of_le (fun q => supm_nonneg _ _) (fun q => ?_) (hs.mul_left (Real.exp (γ * V.card))⁻¹)
    have := single_le_sum (f := fun V => Real.exp (γ * V.card) * supm (F q) V)
      (fun V _ => mul_nonneg (Real.exp_pos _).le (supm_nonneg _ V)) (mem_univ V)
    rw [← inv_mul_cancel_left₀ (Real.exp_pos (γ * V.card)).ne' (supm (F q) V)]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  unfold N
  rw [Summable.tsum_finsetSum fun V _ => (hsV V).mul_left _]
  exact sum_le_sum fun V _ => by
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (supm_le_tsum hF V (hsV V)) (Real.exp_pos _).le

/-! ### The exponential -/

theorem isGood_exp (X : A Ω) : IsGood (fun U x => Complex.exp (X.1 U x)) := by
  obtain ⟨C, -, hC⟩ := X.exists_bound
  refine ⟨fun U => (X.measurable U).cexp, ⟨Real.exp C, fun U x => ?_⟩, fun U x x' h => by simp only; rw [X.loc h]⟩
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hC U x))

/-- The pointwise exponential `e^X`. -/
noncomputable def expA (X : A Ω) : A Ω := ⟨fun U x => Complex.exp (X.1 U x), isGood_exp X⟩

@[simp] theorem expA_apply (X : A Ω) (U : Finset (Fin n)) (x : ∀ i, Ω i) :
    (expA X).1 U x = Complex.exp (X.1 U x) := rfl

theorem expA_add (X Y : A Ω) : expA (X + Y) = expA X * expA Y :=
  A.ext' fun U x => by simp [Complex.exp_add]

theorem expA_zero : expA (0 : A Ω) = 1 := A.ext' fun U x => by simp

theorem N_pow {γ : ℝ} (hγ : 0 ≤ γ) (X : A Ω) (k : ℕ) : N γ (X ^ k) ≤ N γ X ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, N_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (N_mul hγ _ _).trans (mul_le_mul_of_nonneg_right ih (N_nonneg γ X))

/-- `‖e^X‖_γ ≤ e^{‖X‖_γ}`. -/
theorem N_expA {γ : ℝ} (hγ : 0 ≤ γ) (X : A Ω) : N γ (expA X) ≤ Real.exp (N γ X) := by
  have hF : ∀ U x, HasSum (fun q => (((q.factorial : ℂ)⁻¹) • X ^ q).1 U x) ((expA X).1 U x) := fun U x => by
    simp only [A.smul_apply, A.pow_apply, expA_apply]
    have := NormedSpace.expSeries_div_hasSum_exp (X.1 U x)
    rw [← Complex.exp_eq_exp_ℂ] at this
    refine this.congr_fun fun q => ?_
    simp [div_eq_inv_mul]
  have hb : ∀ q, N γ (((q.factorial : ℂ)⁻¹) • X ^ q) ≤ N γ X ^ q / q.factorial := fun q => by
    refine (N_smul γ _ _).trans ?_
    rw [norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (N_pow hγ X q) (by positivity)
  have hr := Real.summable_pow_div_factorial (N γ X)
  have hs : Summable fun q => N γ (((q.factorial : ℂ)⁻¹) • X ^ q) :=
    Summable.of_nonneg_of_le (fun q => N_nonneg _ _) hb hr
  refine (N_le_tsum γ hF hs).trans ((Summable.tsum_le_tsum hb hs hr).trans (le_of_eq ?_))
  have := NormedSpace.expSeries_div_hasSum_exp (N γ X)
  rw [← Real.exp_eq_exp_ℝ] at this
  exact this.tsum_eq

/-! ### Replacement maps contract -/

theorem supm_R_le (k : Fin n) (t : Ω k) (X : A Ω) {V : Finset (Fin n)} (hk : k ∉ V) :
    supm (R k t X) V ≤ supm X (insert k V) + supm X V :=
  supm_le fun x => by
    rw [mc_R t X hk]; exact (norm_add_le _ _).trans (add_le_add (le_supm _ _ _) (le_supm _ _ _))

theorem N_R_le {γ : ℝ} (hγ : 0 ≤ γ) (k : Fin n) (t : Ω k) (X : A Ω) : N γ (R k t X) ≤ N γ X := by
  unfold N
  rw [sum_split_insert k, sum_split_insert k (fun V => Real.exp (γ * V.card) * supm X V)]
  refine sum_le_sum fun V hV => ?_
  simp only [mem_filter, mem_univ, true_and] at hV
  have hz : supm (R k t X) (insert k V) = 0 := by
    unfold supm; simp [mc_free (R_mem_free k t X) (mem_insert_self k V)]
  rw [hz, mul_zero, add_zero]
  have h1 : Real.exp (γ * V.card) ≤ Real.exp (γ * (insert k V).card) := by
    rw [Real.exp_le_exp, card_insert_of_notMem hV]; push_cast; nlinarith
  calc Real.exp (γ * V.card) * supm (R k t X) V ≤ Real.exp (γ * V.card) * (supm X (insert k V) + supm X V) :=
        mul_le_mul_of_nonneg_left (supm_R_le k t X hV) (Real.exp_pos _).le
    _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_right h1 (supm_nonneg X (insert k V)), supm_nonneg X V]

end RegularSampling.IM.DAlg
