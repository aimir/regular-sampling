/-
  Certified numerics on the machine: the size of the `F_p` exponent (math).

  The exponent at `β*` is bounded by `Σ_r c_r M^r` (`expoR_abs_le`: `expo_close` against the zero moments, whose
  cumulants vanish), and the computed exponent `numE/denE` is within `1` of it at the working precision
  (`fp_expo`, `Kall`), so the number of Taylor terms of the exponential is `6(|numE|/denE + 1) + p + 10` with
  `|numE|/denE ≤ XE C m ℓ₀ r₀` (`fpNE_div_le`).
-/
import RegularSampling.Machine.RM.FpBound

namespace RegularSampling

namespace RM

namespace HL

open Num Finset IM IM.CumAux IM.ElemAux IM.BetaIter

theorem cumulant_zero : ∀ r, cumulant (fun _ => (0 : ℂ)) r = 0
  | 0 => by rw [cumulant]
  | r + 1 => by rw [cumulant]; simp

variable {m : ℕ}

/-- The bound on the exponent. -/
noncomputable def expoB (C : ℝ) (m ℓ₀ r₀ : ℕ) : ℝ := ∑ r ∈ Icc 1 r₀, cumC r * MB m ℓ₀ r₀ (KcB ℓ₀) (KB C m 0) ^ r

/-- **The exponent is bounded.** -/
theorem expoR_abs_le (hm : 7 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) (ℓ₀ r₀ : ℕ) :
    |expoR y (betaStar y) ℓ₀ r₀| ≤ expoB C m ℓ₀ r₀ := by
  have hwl := wLo_pos C (show 2 ≤ m by omega)
  have hrT := rT_nonneg C (show 2 ≤ m by omega)
  have hrS := rS_nonneg C (show 2 ≤ m by omega)
  have hK0 : 0 ≤ KB C m 0 := by unfold KB; linarith
  set M := MB m ℓ₀ r₀ (KcB ℓ₀) (KB C m 0)
  have hM := one_le_MB m ℓ₀ r₀ (KcB ℓ₀) (KB C m 0)
  obtain ⟨-, -, hrs, -, -⟩ := stageA (show 6 ≤ m by omega) ht (fun j k => logistic (betaStar y j + betaStar y k)) 0
    (fun j k => by rw [add_comm]) (fun j k => ⟨(logistic_pos' _).le, (logistic_lt_one _).le⟩) (fun j k => by simp)
    (by positivity)
  have hSs : ∀ j k, |(slap (fun j k => logisticDeriv (betaStar y j + betaStar y k)))⁻¹ j k| ≤ KB C m 0 :=
    fun j k => by have := entry_le_rowsum _ _ hrs j k; unfold KB rS at *; linarith
  have h1 : ∀ s ∈ Icc 1 r₀, ‖muR y (betaStar y) ℓ₀ s‖ ≤ M ^ s := fun s hs => by
    rw [muR_eq_momF hm y (betaStar y) ℓ₀ ht.1 s]
    exact momF_le_MB _ _ ℓ₀ r₀ _ _ hK0 (KcB_nonneg ℓ₀) hSs
      (cT_le ℓ₀ _ (fun j k => ⟨logistic_pos' _, logistic_lt_one _⟩)) s hs
  have h := expo_close r₀ (muR y (betaStar y) ℓ₀) (fun _ => 0) M 1 hM zero_le_one h1
    (fun s _ => by simp only [norm_zero]; positivity) (fun s hs => by simpa using h1 s hs)
  simp only [cumulant_zero, Complex.zero_re, zero_div, sum_const_zero, sub_zero, mul_one] at h
  unfold expoR expoB; exact h

/-- **The computed exponent is bounded.** -/
theorem fpNE_div_le (hm : 7 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) {c₀ : ℕ} (hC : C + 2 ≤ c₀) {ℓ₀ : ℕ}
    (hℓ : Even ℓ₀) (r₀ L : ℕ) (hL : 2 * Kall C m ℓ₀ r₀ ≤ 2 ^ L) (p : ℕ) :
    |(fpNE c₀ L ℓ₀ r₀ y p : ℝ) / (fpDE c₀ L ℓ₀ r₀ y p : ℝ)| ≤ expoB C m ℓ₀ r₀ + 1 := by
  obtain ⟨hε, -⟩ := Kall_eps hm hL p
  have he := fp_expo hm ht hC L ℓ₀ r₀ p hℓ hε
  have hb := expoR_abs_le hm ht ℓ₀ r₀
  have hδ : 2 * (1 / 2 : ℝ) ^ (p + L) * KC1 C m ℓ₀ r₀ ≤ 1 := by
    have hwl := wLo_pos C (show 2 ≤ m by omega)
    have hrS := rS_nonneg C (show 2 ≤ m by omega)
    have hK : 2 * |KC1 C m ℓ₀ r₀| ≤ Kall C m ℓ₀ r₀ := by
      unfold Kall
      have : 0 ≤ 2 / wLo C m := by positivity
      have : (0 : ℝ) ≤ (m : ℝ) * m * m * rS C m := by positivity
      nlinarith
    have hpos : (0 : ℝ) < 2 ^ (p + L) := by positivity
    have hL' : (2 : ℝ) ^ L ≤ 2 ^ (p + L) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hKC : KC1 C m ℓ₀ r₀ ≤ |KC1 C m ℓ₀ r₀| := le_abs_self _
    rw [one_div_pow, mul_one_div, div_mul_eq_mul_div, div_le_one hpos]
    linarith
  calc |(fpNE c₀ L ℓ₀ r₀ y p : ℝ) / (fpDE c₀ L ℓ₀ r₀ y p : ℝ)|
      ≤ |expoR y (betaStar y) ℓ₀ r₀| + |expoR y (betaStar y) ℓ₀ r₀ - (fpNE c₀ L ℓ₀ r₀ y p : ℝ) / fpDE c₀ L ℓ₀ r₀ y p| := by
        have := abs_sub_abs_le_abs_sub ((fpNE c₀ L ℓ₀ r₀ y p : ℝ) / fpDE c₀ L ℓ₀ r₀ y p) (expoR y (betaStar y) ℓ₀ r₀)
        rw [abs_sub_comm] at this; linarith
    _ ≤ expoB C m ℓ₀ r₀ + 1 := add_le_add hb (he.trans hδ)

/-- The integer bound on `|numE|/denE`. -/
noncomputable def XE (C : ℝ) (m ℓ₀ r₀ : ℕ) : ℕ := ⌈expoB C m ℓ₀ r₀⌉₊ + 1

theorem fpNE_natDiv_le (hm : 7 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) {c₀ : ℕ} (hC : C + 2 ≤ c₀) {ℓ₀ : ℕ}
    (hℓ : Even ℓ₀) (r₀ L : ℕ) (hL : 2 * Kall C m ℓ₀ r₀ ≤ 2 ^ L) (p : ℕ) :
    (fpNE c₀ L ℓ₀ r₀ y p).natAbs / (fpDE c₀ L ℓ₀ r₀ y p).toNat ≤ XE C m ℓ₀ r₀ := by
  obtain ⟨hε, -⟩ := Kall_eps hm hL p
  have hDE : 0 < fpDE c₀ L ℓ₀ r₀ y p := fpDE_pos hm ht hC L ℓ₀ r₀ p (by
    have hwl := wLo_pos C (show 2 ≤ m by omega); linarith)
  have h := fpNE_div_le hm ht hC hℓ r₀ L hL p
  set a := (fpNE c₀ L ℓ₀ r₀ y p).natAbs
  set b := (fpDE c₀ L ℓ₀ r₀ y p).toNat
  have hb : (b : ℤ) = fpDE c₀ L ℓ₀ r₀ y p := Int.toNat_of_nonneg hDE.le
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show (0 : ℤ) < b by rw [hb]; exact hDE)
  have ha' : (a : ℝ) = |(fpNE c₀ L ℓ₀ r₀ y p : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hb' : (b : ℝ) = (fpDE c₀ L ℓ₀ r₀ y p : ℝ) := by
    have : ((b : ℤ) : ℝ) = (fpDE c₀ L ℓ₀ r₀ y p : ℝ) := by rw [hb]
    rwa [Int.cast_natCast] at this
  have ha : (a : ℝ) / b ≤ expoB C m ℓ₀ r₀ + 1 := by
    rw [ha', hb', ← abs_of_pos (show (0 : ℝ) < fpDE c₀ L ℓ₀ r₀ y p by rw [← hb']; exact hb0), ← abs_div]
    exact h
  have hdiv : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := Nat.cast_div_le
  have := (hdiv.trans ha).trans (add_le_add (Nat.le_ceil _) le_rfl)
  unfold XE
  exact_mod_cast this

end HL

end RM

end RegularSampling
