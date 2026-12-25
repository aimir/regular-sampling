/-
  Certified numerics, stage B: the moments `μ_s = E[R(Y)^s]` from approximate inputs.

  At a solution `β*` of a tame sequence, `μ_s = momF S* c* ℓ₀ s` with `S* = Q_w(β*)⁻¹` and the Taylor coefficients
  `c*(ℓ, jk) = c_ℓ(λ*_jk)` (`muR_eq_momF`). Replacing `S*` by any matrix `Ŝ` with entries within `ε_S` of `S*`, and the
  logistic values by `λ̃ ∈ (0, 1)` within `ε_λ`, moves `μ_s` by at most an explicit multiple of `ε_S + ε_λ`
  (`stageB`); both moment sequences are bounded by `momF_bound`.
-/
import RegularSampling.Analysis.FpStageA
import RegularSampling.Analysis.FpForm
import RegularSampling.Analysis.MomPert

namespace RegularSampling.Num

open Finset Matrix IM IM.MVAux IM.BetaIter IM.CumAux IM.ElemAux

variable {m : ℕ}

/-! ### Bounds for the moment formula -/

theorem momF_bound (S : Matrix (Fin m) (Fin m) ℝ) (c : ℕ × (Fin m × Fin m) → ℂ) (ℓ₀ s : ℕ) (K Kc : ℝ)
    (hK0 : 0 ≤ K) (hKc : 0 ≤ Kc) (hS : ∀ j k, |S j k| ≤ K) (hc : ∀ t, ‖c t‖ ≤ Kc) :
    ‖momF S c ℓ₀ s‖ ≤ ((termIdx m ℓ₀).card : ℝ) ^ s * (Kc ^ s * ((s * ℓ₀).factorial * (4 * K + 1) ^ (s * ℓ₀))) := by
  classical
  unfold momF
  refine (norm_sum_le _ _).trans ?_
  have hcard : ((Fintype.piFinset (fun _ : Fin s => termIdx m ℓ₀)).card : ℝ) = ((termIdx m ℓ₀).card : ℝ) ^ s := by
    rw [Fintype.card_piFinset]; simp
  rw [← hcard, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun f hf => ?_
  have hle : ∀ i, (f i).1 ≤ ℓ₀ := fun i =>
    (mem_Icc.1 (mem_product.1 (Fintype.mem_piFinset.1 hf i)).1).2
  have hZ : (slotsOf ℓ₀ s f).card ≤ s * ℓ₀ := by
    rw [card_slotsOf ℓ₀ s f hle]
    calc ∑ i, (f i).1 ≤ ∑ _i : Fin s, ℓ₀ := sum_le_sum fun i _ => hle i
      _ = s * ℓ₀ := by simp
  have hK1 : 1 ≤ 4 * K + 1 := by linarith
  have hW := wickF_bound S (bOf ℓ₀ s f) (4 * K) (by linarith) (covL_bOf_le S K hK0 hS ℓ₀ s f) (slotsOf ℓ₀ s f)
  have hWb : ‖wickF S (bOf ℓ₀ s f) (slotsOf ℓ₀ s f)‖ ≤ (s * ℓ₀).factorial * (4 * K + 1) ^ (s * ℓ₀) := by
    refine hW.trans ?_
    gcongr
  rw [norm_mul]
  exact mul_le_mul (norm_prod_le' _ Kc fun i => hc _) hWb (norm_nonneg _) (by positivity)

theorem momF_congr (S : Matrix (Fin m) (Fin m) ℝ) (c c' : ℕ × (Fin m × Fin m) → ℂ) (ℓ₀ s : ℕ)
    (h : ∀ t ∈ termIdx m ℓ₀, c t = c' t) : momF S c ℓ₀ s = momF S c' ℓ₀ s := by
  unfold momF
  refine sum_congr rfl fun f hf => ?_
  congr 1
  exact prod_congr rfl fun i _ => h _ (Fintype.mem_piFinset.1 hf i)

/-! ### Truncated Taylor coefficients -/

/-- The coefficients `c_ℓ(λ_jk)` for `1 ≤ ℓ ≤ ℓ₀` (zero otherwise). -/
noncomputable def cT (ℓ₀ : ℕ) (lt : Fin m → Fin m → ℝ) (t : ℕ × (Fin m × Fin m)) : ℂ :=
  if 1 ≤ t.1 ∧ t.1 ≤ ℓ₀ then taylorCoeff t.1 (lt t.2.1 t.2.2) else 0

/-- A bound for the coefficients `|c_ℓ(λ)|`, `1 ≤ ℓ ≤ ℓ₀`. -/
noncomputable def KcB (ℓ₀ : ℕ) : ℝ := ∑ n ∈ range ℓ₀, cabs (bp n) / (n + 1).factorial

/-- A Lipschitz constant for the coefficients `c_ℓ(λ)`, `1 ≤ ℓ ≤ ℓ₀`. -/
noncomputable def LcB (ℓ₀ : ℕ) : ℝ := ∑ n ∈ range ℓ₀, clip (bp n) / (n + 1).factorial

theorem KcB_nonneg (ℓ₀ : ℕ) : 0 ≤ KcB ℓ₀ :=
  sum_nonneg fun n _ => div_nonneg (cabs_nonneg _) (by positivity)

theorem LcB_nonneg (ℓ₀ : ℕ) : 0 ≤ LcB ℓ₀ :=
  sum_nonneg fun n _ => div_nonneg (clip_nonneg _) (by positivity)

theorem cT_le (ℓ₀ : ℕ) (lt : Fin m → Fin m → ℝ) (hlt : ∀ j k, 0 < lt j k ∧ lt j k < 1)
    (t : ℕ × (Fin m × Fin m)) : ‖cT ℓ₀ lt t‖ ≤ KcB ℓ₀ := by
  unfold cT
  split_ifs with h
  · obtain ⟨n, hn⟩ : ∃ n, t.1 = n + 1 := ⟨t.1 - 1, by omega⟩
    rw [hn]
    refine (taylorCoeff_le (hlt _ _).1 (hlt _ _).2 n).trans ?_
    exact single_le_sum (f := fun n => cabs (bp n) / ((n + 1).factorial : ℝ))
      (fun n _ => div_nonneg (cabs_nonneg _) (by positivity)) (mem_range.2 (by omega))
  · simpa using KcB_nonneg ℓ₀

theorem cT_lip (ℓ₀ : ℕ) (lt lt' : Fin m → Fin m → ℝ) (hlt : ∀ j k, 0 < lt j k ∧ lt j k < 1)
    (hlt' : ∀ j k, 0 < lt' j k ∧ lt' j k < 1) (ε : ℝ) (hd : ∀ j k, |lt j k - lt' j k| ≤ ε)
    (t : ℕ × (Fin m × Fin m)) : ‖cT ℓ₀ lt t - cT ℓ₀ lt' t‖ ≤ LcB ℓ₀ * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hd t.2.1 t.2.2)
  unfold cT
  split_ifs with h
  · obtain ⟨n, hn⟩ : ∃ n, t.1 = n + 1 := ⟨t.1 - 1, by omega⟩
    rw [hn]
    refine (taylorCoeff_lip (hlt _ _).1 (hlt _ _).2 (hlt' _ _).1 (hlt' _ _).2 n).trans ?_
    refine mul_le_mul ?_ (hd _ _) (abs_nonneg _) (LcB_nonneg ℓ₀)
    exact single_le_sum (f := fun n => clip (bp n) / ((n + 1).factorial : ℝ))
      (fun n _ => div_nonneg (clip_nonneg _) (by positivity)) (mem_range.2 (by omega))
  · simpa using mul_nonneg (LcB_nonneg ℓ₀) hε

/-! ### The exact moments as a moment formula -/

theorem slap_congr (w w' : Fin m → Fin m → ℝ) (h : ∀ j k, j ≠ k → w j k = w' j k) : slap w = slap w' := by
  ext j k
  unfold slap
  split_ifs with hjk
  · exact sum_congr rfl fun l hl => h j l (Ne.symm (ne_of_mem_erase hl))
  · exact h j k hjk

theorem Qw_complete (β : Fin m → ℝ) :
    Qw (completeHost m) β = slap (fun j k => logisticDeriv (β j + β k)) := by
  rw [MainAux.Qw_eq_slap]
  refine slap_congr _ _ fun j k hjk => ?_
  simp [completeHost, hjk, lam, logisticDeriv]

theorem muR_eq_momF (hm : 7 ≤ m) (y : Fin m → ℕ) (β : Fin m → ℝ) (ℓ₀ : ℕ)
    (hδ : ∀ j, delta (completeHost m) y β j = 0) (s : ℕ) :
    muR y β ℓ₀ s = momF (slap (fun j k => logisticDeriv (β j + β k)))⁻¹
      (cT ℓ₀ (fun j k => logistic (β j + β k))) ℓ₀ s := by
  unfold muR
  rw [gaussExp_polyR_pow (MainAux.Qw_posDef _ β hm (completeHost_nearComplete 2)).inv y β ℓ₀ s hδ, Qw_complete]
  refine sum_congr rfl fun f hf => ?_
  congr 1
  refine prod_congr rfl fun i _ => ?_
  have hi := Fintype.mem_piFinset.1 hf i
  unfold termIdx at hi
  have h3 := mem_Icc.1 (mem_product.1 hi).1
  unfold cT
  rw [if_pos ⟨by omega, h3.2⟩]
  rfl

/-! ### Stage B -/

/-- The bound `r*` on the inverse row sums at `β*`. -/
noncomputable def rS (C : ℝ) (m : ℕ) : ℝ := xi (4 * wLo C m) / (((m : ℝ) - 1) * wLo C m)

/-- The bound `r̃` on the inverse row sums of the approximate matrix. -/
noncomputable def rT (C : ℝ) (m : ℕ) : ℝ := xi (2 * wLo C m) / (((m : ℝ) - 1) * (wLo C m / 2))

theorem rS_nonneg (C : ℝ) {m : ℕ} (hm : 2 ≤ m) : 0 ≤ rS C m := by
  have h := wLo_pos C hm
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  unfold rS xi
  have : 0 < (m : ℝ) - 1 := by linarith
  positivity

theorem rT_nonneg (C : ℝ) {m : ℕ} (hm : 2 ≤ m) : 0 ≤ rT C m := by
  have h := wLo_pos C hm
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  unfold rT xi
  have : 0 < (m : ℝ) - 1 := by linarith
  positivity

theorem entry_le_rowsum (A : Matrix (Fin m) (Fin m) ℝ) (r : ℝ) (h : ∀ j, ∑ k, |A j k| ≤ r) (j k : Fin m) :
    |A j k| ≤ r :=
  (single_le_sum (f := fun k => |A j k|) (fun _ _ => abs_nonneg _) (mem_univ k)).trans (h j)

/-- The entrywise error of the approximate covariance: stage A plus the rounding `ε_S`. -/
noncomputable def epsCov (C : ℝ) (m : ℕ) (ε εS : ℝ) : ℝ := rT C m * (((m : ℝ) - 1) * ε) * rS C m + εS

/-- **Stage B.** With `λ̃ ∈ (0, 1)` within `ε ≤ w̲/2` of `λ*` and `Ŝ` within `ε_S` of `Q_w(λ̃)⁻¹`, the moment formula
at `(Ŝ, c(λ̃))` is within an explicit bound of the exact moment `μ_s`. -/
theorem stageB (hm : 7 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) (ℓ₀ : ℕ) (lt : Fin m → Fin m → ℝ) (ε : ℝ)
    (hsym : ∀ j k, lt j k = lt k j) (h01 : ∀ j k, 0 < lt j k ∧ lt j k < 1)
    (hlt : ∀ j k, |lt j k - logistic (betaStar y j + betaStar y k)| ≤ ε) (hε : ε ≤ wLo C m / 2)
    (Ŝ : Matrix (Fin m) (Fin m) ℝ) (εS : ℝ)
    (hŜ : ∀ j k, |Ŝ j k - (slap (fun j k => lt j k * (1 - lt j k)))⁻¹ j k| ≤ εS) (s : ℕ) :
    ‖muR y (betaStar y) ℓ₀ s - momF Ŝ (cT ℓ₀ lt) ℓ₀ s‖ ≤ ((termIdx m ℓ₀).card : ℝ) ^ s *
      (KcB ℓ₀ ^ s * ((s * ℓ₀).factorial * (s * ℓ₀ : ℕ) * (4 * (rS C m + rT C m + εS) + 1) ^ (s * ℓ₀) *
          (4 * epsCov C m ε εS)) +
        s * KcB ℓ₀ ^ (s - 1) * (LcB ℓ₀ * ε) *
          ((s * ℓ₀).factorial * (4 * (rS C m + rT C m + εS) + 1) ^ (s * ℓ₀))) := by
  have hm6 : 6 ≤ m := by omega
  have hεS : 0 ≤ εS := (abs_nonneg _).trans (hŜ ⟨0, by omega⟩ ⟨0, by omega⟩)
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hlt ⟨0, by omega⟩ ⟨0, by omega⟩)
  obtain ⟨-, -, hrs, hrt, hdiff⟩ := stageA hm6 ht lt ε hsym (fun j k => ⟨(h01 j k).1.le, (h01 j k).2.le⟩) hlt hε
  have hrS := rS_nonneg C (show 2 ≤ m by omega)
  have hrT := rT_nonneg C (show 2 ≤ m by omega)
  rw [muR_eq_momF hm y (betaStar y) ℓ₀ ht.1 s]
  set Ss := (slap (fun j k => logisticDeriv (betaStar y j + betaStar y k)))⁻¹
  set St := (slap (fun j k => lt j k * (1 - lt j k)))⁻¹
  have hK0 : 0 ≤ rS C m + rT C m + εS := by linarith
  refine momF_pert Ss Ŝ _ _ ℓ₀ s (rS C m + rT C m + εS) (epsCov C m ε εS) (KcB ℓ₀) (LcB ℓ₀ * ε) hK0
    (by
      have : (0 : ℝ) ≤ (m : ℝ) - 1 := by
        have : (7 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      unfold epsCov
      exact add_nonneg (mul_nonneg (mul_nonneg hrT (mul_nonneg this hε0)) hrS) hεS) (KcB_nonneg ℓ₀) (mul_nonneg (LcB_nonneg ℓ₀) hε0)
    (fun j k => ?_) (fun j k => ?_) (fun j k => ?_) (fun t => ?_) (fun t => ?_) (fun t => ?_)
  · have := entry_le_rowsum Ss _ hrs j k
    unfold rS; linarith
  · have h1 := entry_le_rowsum St _ hrt j k
    have h2 := hŜ j k
    rw [abs_le] at h1 h2
    rw [abs_le]
    unfold rT at *
    constructor <;> linarith
  · have h1 := hdiff j k
    have h2 := hŜ j k
    have e : Ss j k - Ŝ j k = -(St j k - Ss j k) - (Ŝ j k - St j k) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    unfold epsCov rS rT
    linarith
  · exact cT_le ℓ₀ _ (fun j k => ⟨logistic_pos' _, logistic_lt_one _⟩) t
  · exact cT_le ℓ₀ lt h01 t
  · have := cT_lip ℓ₀ _ lt (fun j k => ⟨logistic_pos' _, logistic_lt_one _⟩) h01 ε
      (fun j k => by rw [abs_sub_comm]; exact hlt j k) t
    exact this

end RegularSampling.Num
