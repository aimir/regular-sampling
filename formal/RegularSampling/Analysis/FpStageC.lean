/-
  Certified numerics, stage C: the exponent `Σ_{r=1}^{r₀} κ_r / r!` from approximate moments.

  Both moment sequences are bounded by `M^s` with `M = max 1 (T K_c (r₀ℓ₀)! (4K + 1)^{ℓ₀})` (`momF_le_MB`), so the
  cumulant Lipschitz bound (`cumulant_lip`) turns the moment errors of stage B into an error bound for the exponent
  (`stageC`). The approximate exponent uses the real parts of the approximate moments.
-/
import RegularSampling.Analysis.FpStageB

namespace RegularSampling.Num

open Finset Matrix IM IM.MVAux IM.BetaIter IM.CumAux IM.ElemAux

variable {m : ℕ}

/-- The moment bound `M`. -/
noncomputable def MB (m ℓ₀ r : ℕ) (Kc K : ℝ) : ℝ :=
  max 1 ((termIdx m ℓ₀).card * Kc * (r * ℓ₀).factorial * (4 * K + 1) ^ ℓ₀)

theorem one_le_MB (m ℓ₀ r : ℕ) (Kc K : ℝ) : 1 ≤ MB m ℓ₀ r Kc K := le_max_left _ _

theorem momF_le_MB (S : Matrix (Fin m) (Fin m) ℝ) (c : ℕ × (Fin m × Fin m) → ℂ) (ℓ₀ r : ℕ) (K Kc : ℝ)
    (hK0 : 0 ≤ K) (hKc : 0 ≤ Kc) (hS : ∀ j k, |S j k| ≤ K) (hc : ∀ t, ‖c t‖ ≤ Kc) (s : ℕ) (hs : s ∈ Icc 1 r) :
    ‖momF S c ℓ₀ s‖ ≤ MB m ℓ₀ r Kc K ^ s := by
  obtain ⟨hs1, hsr⟩ := mem_Icc.1 hs
  refine (momF_bound S c ℓ₀ s K Kc hK0 hKc hS hc).trans ?_
  have hK1 : 1 ≤ 4 * K + 1 := by linarith
  have hf1 : (1 : ℝ) ≤ (r * ℓ₀).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hf : ((s * ℓ₀).factorial : ℝ) ≤ ((r * ℓ₀).factorial : ℝ) ^ s := by
    calc ((s * ℓ₀).factorial : ℝ) ≤ (r * ℓ₀).factorial := by
          exact_mod_cast Nat.factorial_le (Nat.mul_le_mul_right _ hsr)
      _ ≤ ((r * ℓ₀).factorial : ℝ) ^ s := le_self_pow₀ hf1 (by omega)
  calc ((termIdx m ℓ₀).card : ℝ) ^ s * (Kc ^ s * ((s * ℓ₀).factorial * (4 * K + 1) ^ (s * ℓ₀)))
      ≤ ((termIdx m ℓ₀).card : ℝ) ^ s * (Kc ^ s * (((r * ℓ₀).factorial : ℝ) ^ s * ((4 * K + 1) ^ ℓ₀) ^ s)) := by
        rw [← pow_mul, mul_comm ℓ₀ s]
        gcongr
    _ = ((termIdx m ℓ₀).card * Kc * (r * ℓ₀).factorial * (4 * K + 1) ^ ℓ₀) ^ s := by
        rw [mul_pow, mul_pow, mul_pow]; ring
    _ ≤ MB m ℓ₀ r Kc K ^ s := by
        gcongr
        exact le_max_right _ _

/-! ### Cumulants -/

/-- The constant of the cumulant Lipschitz bound at order `r`. -/
noncomputable def cumC (r : ℕ) : ℝ := (cumulant_lip r).choose

theorem cumulant_close (r : ℕ) (μ μ' : ℕ → ℂ) (M δ : ℝ) (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (h1 : ∀ s ∈ Icc 1 r, ‖μ s‖ ≤ M ^ s) (h2 : ∀ s ∈ Icc 1 r, ‖μ' s‖ ≤ M ^ s)
    (h3 : ∀ s ∈ Icc 1 r, ‖μ s - μ' s‖ ≤ δ * M ^ s) :
    ‖cumulant μ r - cumulant μ' r‖ ≤ cumC r * δ * M ^ r :=
  (cumulant_lip r).choose_spec μ μ' M δ hM hδ h1 h2 h3

/-- **The exponent from close moments.** -/
theorem expo_close (r₀ : ℕ) (μ μ' : ℕ → ℂ) (M δ : ℝ) (hM : 1 ≤ M) (hδ : 0 ≤ δ)
    (h1 : ∀ s ∈ Icc 1 r₀, ‖μ s‖ ≤ M ^ s) (h2 : ∀ s ∈ Icc 1 r₀, ‖μ' s‖ ≤ M ^ s)
    (h3 : ∀ s ∈ Icc 1 r₀, ‖μ s - μ' s‖ ≤ δ * M ^ s) :
    |∑ r ∈ Icc 1 r₀, (cumulant μ r).re / r.factorial - ∑ r ∈ Icc 1 r₀, (cumulant μ' r).re / r.factorial| ≤
      ∑ r ∈ Icc 1 r₀, cumC r * δ * M ^ r := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  have hr' := (mem_Icc.1 hr).2
  have sub : ∀ s ∈ Icc 1 r, s ∈ Icc 1 r₀ := fun s hs => mem_Icc.2 ⟨(mem_Icc.1 hs).1, (mem_Icc.1 hs).2.trans hr'⟩
  have hc := cumulant_close r μ μ' M δ hM hδ (fun s hs => h1 s (sub s hs)) (fun s hs => h2 s (sub s hs))
    (fun s hs => h3 s (sub s hs))
  have hf : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < r.factorial), div_le_iff₀ (by positivity)]
  calc |(cumulant μ r).re - (cumulant μ' r).re| = |(cumulant μ r - cumulant μ' r).re| := by rw [Complex.sub_re]
    _ ≤ ‖cumulant μ r - cumulant μ' r‖ := Complex.abs_re_le_norm _
    _ ≤ cumC r * δ * M ^ r := hc
    _ ≤ cumC r * δ * M ^ r * r.factorial := le_mul_of_one_le_right (le_trans (norm_nonneg _) hc) hf

/-! ### Stage C -/

/-- The entry bound `K` used for both covariance matrices. -/
noncomputable def KB (C : ℝ) (m : ℕ) (εS : ℝ) : ℝ := rS C m + rT C m + εS

/-- The moment error of stage B at order `s`. -/
noncomputable def momErr (m ℓ₀ : ℕ) (C ε εS : ℝ) (s : ℕ) : ℝ :=
  ((termIdx m ℓ₀).card : ℝ) ^ s *
    (KcB ℓ₀ ^ s * ((s * ℓ₀).factorial * (s * ℓ₀ : ℕ) * (4 * KB C m εS + 1) ^ (s * ℓ₀) * (4 * epsCov C m ε εS)) +
      s * KcB ℓ₀ ^ (s - 1) * (LcB ℓ₀ * ε) * ((s * ℓ₀).factorial * (4 * KB C m εS + 1) ^ (s * ℓ₀)))

/-- The approximate exponent: cumulants of the real parts of the approximate moments. -/
noncomputable def expoT (Ŝ : Matrix (Fin m) (Fin m) ℝ) (lt : Fin m → Fin m → ℝ) (ℓ₀ r₀ : ℕ) : ℝ :=
  ∑ r ∈ Icc 1 r₀, (cumulant (fun s => ((momF Ŝ (cT ℓ₀ lt) ℓ₀ s).re : ℂ)) r).re / r.factorial

/-- **Stage C.** The exponent at `β*` is within `Σ_r c_r δ M^r` of the approximate exponent, where `δ` is the sum of
the moment errors of stage B. -/
theorem stageC (hm : 7 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) (ℓ₀ r₀ : ℕ) (lt : Fin m → Fin m → ℝ) (ε : ℝ)
    (hsym : ∀ j k, lt j k = lt k j) (h01 : ∀ j k, 0 < lt j k ∧ lt j k < 1)
    (hlt : ∀ j k, |lt j k - logistic (betaStar y j + betaStar y k)| ≤ ε) (hε : ε ≤ wLo C m / 2)
    (Ŝ : Matrix (Fin m) (Fin m) ℝ) (εS : ℝ)
    (hŜ : ∀ j k, |Ŝ j k - (slap (fun j k => lt j k * (1 - lt j k)))⁻¹ j k| ≤ εS) :
    |expoR y (betaStar y) ℓ₀ r₀ - expoT Ŝ lt ℓ₀ r₀| ≤
      ∑ r ∈ Icc 1 r₀, cumC r * (∑ s ∈ Icc 1 r₀, momErr m ℓ₀ C ε εS s) * MB m ℓ₀ r₀ (KcB ℓ₀) (KB C m εS) ^ r := by
  have hm6 : 6 ≤ m := by omega
  have hεS : 0 ≤ εS := (abs_nonneg _).trans (hŜ ⟨0, by omega⟩ ⟨0, by omega⟩)
  obtain ⟨-, -, hrs, hrt, -⟩ := stageA hm6 ht lt ε hsym (fun j k => ⟨(h01 j k).1.le, (h01 j k).2.le⟩) hlt hε
  have hrS := rS_nonneg C (show 2 ≤ m by omega)
  have hrT := rT_nonneg C (show 2 ≤ m by omega)
  have hK0 : 0 ≤ KB C m εS := by unfold KB; linarith
  set M := MB m ℓ₀ r₀ (KcB ℓ₀) (KB C m εS)
  have hM := one_le_MB m ℓ₀ r₀ (KcB ℓ₀) (KB C m εS)
  set μ := muR y (betaStar y) ℓ₀
  set μ' : ℕ → ℂ := fun s => ((momF Ŝ (cT ℓ₀ lt) ℓ₀ s).re : ℂ)
  have hμre : ∀ s, μ s = ((μ s).re : ℂ) := fun s =>
    Complex.ext (by simp) (by simpa using muR_im hm y (betaStar y) ℓ₀ ht.1 s)
  -- bounds on the moments
  have hSs : ∀ j k, |(slap (fun j k => logisticDeriv (betaStar y j + betaStar y k)))⁻¹ j k| ≤ KB C m εS :=
    fun j k => by have := entry_le_rowsum _ _ hrs j k; unfold KB rS at *; linarith
  have hSt : ∀ j k, |Ŝ j k| ≤ KB C m εS := fun j k => by
    have h1 := entry_le_rowsum _ _ hrt j k
    have h2 := hŜ j k
    rw [abs_le] at h1 h2
    rw [abs_le]
    unfold KB rT at *
    constructor <;> linarith
  have h1 : ∀ s ∈ Icc 1 r₀, ‖μ s‖ ≤ M ^ s := fun s hs => by
    show ‖muR y (betaStar y) ℓ₀ s‖ ≤ M ^ s
    rw [muR_eq_momF hm y (betaStar y) ℓ₀ ht.1 s]
    exact momF_le_MB _ _ ℓ₀ r₀ _ _ hK0 (KcB_nonneg ℓ₀) hSs
      (cT_le ℓ₀ _ (fun j k => ⟨logistic_pos' _, logistic_lt_one _⟩)) s hs
  have h2 : ∀ s ∈ Icc 1 r₀, ‖μ' s‖ ≤ M ^ s := fun s hs => by
    show ‖((momF Ŝ (cT ℓ₀ lt) ℓ₀ s).re : ℂ)‖ ≤ M ^ s
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans
      (momF_le_MB _ _ ℓ₀ r₀ _ _ hK0 (KcB_nonneg ℓ₀) hSt (cT_le ℓ₀ lt h01) s hs)
  -- the moment errors
  have hE : ∀ s ∈ Icc 1 r₀, 0 ≤ momErr m ℓ₀ C ε εS s := fun s _ =>
    (norm_nonneg _).trans (stageB hm ht ℓ₀ lt ε hsym h01 hlt hε Ŝ εS hŜ s)
  have hδ0 : 0 ≤ ∑ s ∈ Icc 1 r₀, momErr m ℓ₀ C ε εS s := sum_nonneg hE
  have h3 : ∀ s ∈ Icc 1 r₀, ‖μ s - μ' s‖ ≤ (∑ s ∈ Icc 1 r₀, momErr m ℓ₀ C ε εS s) * M ^ s := fun s hs => by
    have hB := stageB hm ht ℓ₀ lt ε hsym h01 hlt hε Ŝ εS hŜ s
    have hre : ‖μ s - μ' s‖ ≤ ‖μ s - momF Ŝ (cT ℓ₀ lt) ℓ₀ s‖ := by
      show ‖μ s - ((momF Ŝ (cT ℓ₀ lt) ℓ₀ s).re : ℂ)‖ ≤ _
      rw [hμre s, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_re]
      have := Complex.abs_re_le_norm (((μ s).re : ℂ) - momF Ŝ (cT ℓ₀ lt) ℓ₀ s)
      simpa using this
    refine hre.trans (hB.trans ?_)
    calc momErr m ℓ₀ C ε εS s ≤ ∑ s ∈ Icc 1 r₀, momErr m ℓ₀ C ε εS s := single_le_sum hE hs
      _ ≤ (∑ s ∈ Icc 1 r₀, momErr m ℓ₀ C ε εS s) * M ^ s := le_mul_of_one_le_right hδ0 (one_le_pow₀ hM)
  have := expo_close r₀ μ μ' M _ hM hδ0 h1 h2 h3
  unfold expoR expoT
  exact this

end RegularSampling.Num
