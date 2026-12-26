/-
  Certified numerics on the machine: the `F_p` program's output is `F_p` (math bridge).

  The machine chain of `FpIn` is the integer algorithm `FpAlg` at `L = p₀ m + c₁ + m + 6` (`FpIn.Lf`): the β*
  parameters and iterate (`fpBP_eq`, `fpU_eq`), the weights (`fpAW_eq`, `fpBW_eq`), the logistic values (`fpA_eq`),
  the bordering (`bord_congr`, `fpB_eq`), the moments (`numMu_eq_M`), the exponent (`fpNE_eq`, `fpDE_eq`). Hence
  `M̃`, `e^{expo}` and `det · (2π)^m` are the fractions `Mn/Md`, `En/Ed`, `Vn/Vd`, and `fpMach_lerr` gives
  **`lerr (Fn/Fd) F ≤ 2^{−p}`** (`fpProg_lerr`).
-/
import RegularSampling.Machine.RM.FpProg

namespace RegularSampling

namespace RM

namespace HL

open Num Finset IM IM.CumAux

/-! ### The bordering only reads the leading block -/

theorem bstep_congr {N N' : ℕ → ℕ → ℤ} {k : ℕ} (h : ∀ j ≤ k, ∀ i ≤ k, N j i = N' j i) (D : ℤ)
    (Ad : ℕ → ℕ → ℤ) : Border.bstep N k D Ad = Border.bstep N' k D Ad := by
  have hcol : ∀ f : ℕ → ℤ, ∑ j ∈ range k, f j * N j k = ∑ j ∈ range k, f j * N' j k := fun f =>
    sum_congr rfl fun j hj => by rw [h j (by have := mem_range.1 hj; omega) k le_rfl]
  have hrow : ∀ f : ℕ → ℤ, ∑ i ∈ range k, N k i * f i = ∑ i ∈ range k, N' k i * f i := fun f =>
    sum_congr rfl fun i hi => by rw [h k le_rfl i (by have := mem_range.1 hi; omega)]
  simp only [Border.bstep, hcol, hrow, h k le_rfl k le_rfl]

theorem bord_congr {N N' : ℕ → ℕ → ℤ} {m : ℕ} (h : ∀ j < m, ∀ k < m, N j k = N' j k) :
    ∀ k ≤ m, Border.bord N k = Border.bord N' k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [Border.bord, Border.bord, bord_congr h k (by omega)]
    exact bstep_congr (fun j hj i hi => h j (by omega) i (by omega)) _ _

/-! ### The machine chain is `FpAlg` -/

namespace FpIn

variable (I : FpIn)

/-- The extra working precision of `FpAlg`. -/
def Lf : ℕ := I.p₀ * I.m + I.c₁ + I.m + 6

/-- The residual degrees as a function on `Fin m`. -/
def yF : Fin I.m → ℕ := yOf I.n I.d I.E I.A

theorem pL : I.p + I.Lf = I.Pp := by unfold Lf Pp j' fpJ; omega

theorem fpBP_eq : fpBP (m := I.m) I.c₀ I.Lf I.p = I.P := by
  unfold fpBP P coinP cbP; rw [I.pL]; rfl

theorem fpU_eq (j : Fin I.m) : fpU I.c₀ I.Lf I.yF I.p j = I.ub j := by
  rw [I.ub_lt j.isLt]; unfold fpU; rw [I.fpBP_eq, I.pL]; rfl

theorem fpAW_eq (j : Fin I.m) : fpAW I.c₀ I.Lf I.yF I.p j = I.w j := by
  unfold fpAW aW; rw [I.fpU_eq, I.fpBP_eq]; rfl

theorem fpBW_eq : fpBW (m := I.m) I.c₀ I.Lf I.p = I.bW := by
  unfold fpBW Num.bW; rw [I.fpBP_eq]; rfl

theorem fpA_eq (j k : Fin I.m) : fpA I.c₀ I.Lf I.yF I.p j k = I.a j k := by
  unfold fpA aL; rw [I.fpAW_eq, I.fpAW_eq, I.fpBW_eq, I.pL]; rfl

theorem fpB_eq : fpB I.c₀ I.Lf I.yF I.p = Border.bord I.Nm I.m := by
  unfold fpB
  refine bord_congr (fun j hj k hk => ?_) I.m le_rfl
  rw [NI_eq _ (fpA I.c₀ I.Lf I.yF I.p) I.a (fun j k hj hk => (I.fpA_eq ⟨j, hj⟩ ⟨k, hk⟩).symm) hj hk, I.pL]; rfl

theorem fpD_eq : fpD I.c₀ I.Lf I.yF I.p = I.D := by unfold fpD; rw [I.fpB_eq]; rfl

theorem fpAdj_eq (j k : Fin I.m) : fpAdj I.c₀ I.Lf I.yF I.p j k = I.Ad j k := by unfold fpAdj; rw [I.fpB_eq]; rfl

theorem numMu_eq (hm : 0 < I.m) (hℓ : 3 ≤ I.ℓ₀) (s : ℕ) :
    numMu (fpAdj I.c₀ I.Lf I.yF I.p) (fpD I.c₀ I.Lf I.yF I.p) (I.p + I.Lf) (fpA I.c₀ I.Lf I.yF I.p) I.ℓ₀ s =
      I.mu s := by
  rw [numMu_eq_M hm hℓ s _ I.Ad (fun j k hj hk => (I.fpAdj_eq ⟨j, hj⟩ ⟨k, hk⟩).symm) _ _ _ I.a
    (fun j k hj hk => (I.fpA_eq ⟨j, hj⟩ ⟨k, hk⟩).symm), I.fpD_eq, I.pL]; rfl

theorem fpNE_eq (hm : 0 < I.m) (hℓ : 3 ≤ I.ℓ₀) : fpNE I.c₀ I.Lf I.ℓ₀ I.r₀ I.yF I.p = I.NE := by
  unfold fpNE numE
  rw [show numMu (fpAdj I.c₀ I.Lf I.yF I.p) (fpD I.c₀ I.Lf I.yF I.p) (I.p + I.Lf) (fpA I.c₀ I.Lf I.yF I.p) I.ℓ₀ =
    I.mu from funext (I.numMu_eq hm hℓ), I.fpD_eq]; rfl

theorem fpDE_eq : fpDE I.c₀ I.Lf I.ℓ₀ I.r₀ I.yF I.p = I.DE := by unfold fpDE; rw [I.fpD_eq]; rfl

end FpIn

/-! ### The output fraction -/

/-- **The `F_p` program's output approximates `F_p` within log-error `2^{−p}`.** -/
theorem fpProg_lerr (I : FpIn) (hm : 7 ≤ I.m) {C : ℝ} (ht : Tame C I.yF) (hC : C + 2 ≤ I.c₀) (hℓ : Even I.ℓ₀)
    (hℓ3 : 3 ≤ I.ℓ₀) (hL : 2 * Kall C I.m I.ℓ₀ I.r₀ ≤ 2 ^ I.Lf) :
    lerr ((I.Fn : ℝ) / I.Fd) (formulaF (completeHost I.m) I.yF (betaStar I.yF) I.ℓ₀ I.r₀).re ≤ (1 / 2) ^ I.p := by
  have hm0 : 0 < I.m := by omega
  obtain ⟨hε, hL1⟩ := Kall_eps hm hL I.p
  obtain ⟨hV0, -⟩ := fpV_pos hm ht hC I.Lf I.p hε hL1
  -- `det · (2π)^m`
  have hd : (0 : ℚ) < ((4 ^ I.Pp * pdN I.Pp) ^ I.m : ℕ) := by
    have := pdN_pos I.Pp; positivity
  have hVeq := fpV_eq (m := I.m) I.c₀ I.Lf I.yF I.p hL1
  rw [I.fpD_eq, I.pL] at hVeq
  have hnum : 0 < I.D * (2 * pnZ I.Pp) ^ I.m := by
    have h1 : (0 : ℚ) < ((I.D * (2 * pnZ I.Pp) ^ I.m : ℤ) : ℚ) := by
      have := mul_pos hV0 hd
      rwa [hVeq, div_mul_cancel₀ _ hd.ne'] at this
    exact_mod_cast h1
  have hVn : (I.Vn : ℤ) = I.D * (2 * pnZ I.Pp) ^ I.m := Int.toNat_of_nonneg hnum.le
  have hV : ((I.Vn : ℕ) : ℚ) / (I.Vd : ℕ) = fpV I.c₀ I.Lf I.yF I.p := by
    rw [hVeq]; congr 1; exact_mod_cast hVn
  have hVn0 : 0 < I.Vn := by have : (0 : ℤ) < I.Vn := by rw [hVn]; exact hnum
                             exact_mod_cast this
  have hVd0 : 0 < I.Vd := by unfold FpIn.Vd; have := pdN_pos I.Pp; positivity
  -- `M̃`
  have hbW : 0 < I.bW := by rw [← I.fpBW_eq]; exact fpBW_pos _ _ _
  have hw : ∀ j < I.m, 0 < I.w j := fun j hj => by rw [← I.fpAW_eq ⟨j, hj⟩]; exact fpAW_pos _ _ _ _ _
  have hM : ((I.Mn : ℕ) : ℚ) / (I.Md : ℕ) =
      MtilQ I.yF (fun j => (fpAW I.c₀ I.Lf I.yF I.p j : ℚ) / fpBW (m := I.m) I.c₀ I.Lf I.p) := by
    have hy : I.yF = fun j : Fin I.m => I.y j := funext fun j => by rw [I.y_lt j.isLt]; rfl
    have hwf : (fun j => (fpAW I.c₀ I.Lf I.yF I.p j : ℚ) / fpBW (m := I.m) I.c₀ I.Lf I.p) =
        (fun j : Fin I.m => (I.w j : ℚ) / I.bW) := funext fun j => by rw [I.fpAW_eq, I.fpBW_eq]
    unfold FpIn.Mn FpIn.Md
    rw [hwf, hy, mtil_eq I.w I.y hbW]
  -- `e^{expo}`
  have hE : ((I.En : ℕ) : ℚ) / (I.Ed : ℕ) = fpE I.c₀ I.Lf I.ℓ₀ I.r₀ I.yF I.p := by
    rw [fpE_eq, I.fpNE_eq hm0 hℓ3, I.fpDE_eq]; rfl
  exact fpMach_lerr hm ht hC hℓ I.r₀ I.Lf hL I.p (mdN_pos hbW hw) (eEd_pos _ _ _) hVn0 hVd0 hM hE hV

end HL

end RM

end RegularSampling
