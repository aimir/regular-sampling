/-
  Daughter theorem, layer D1: exponential and logarithm of formal power series over a commutative algebra `A` over a
  field `𝕜` of characteristic zero, defined by their series (`pexp x = Σ_k x^k/k!` for `x(0) = 0`,
  `plog m = Σ_{p≥1} (−1)^{p−1}(m−1)^p/p` for `m(0) = 1`), with the identities used for conditional cumulants:
  `pexp (x + y) = pexp x · pexp y`, `pexp (plog m) = m`, `plog (pexp x) = x`, dependence on low coefficients,
  compatibility with algebra maps and with operators that are linear over a subalgebra. See `DAUGHTER_PLAN.md`.
-/
import Mathlib

namespace RegularSampling.IM.DExp

open PowerSeries Finset

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {A : Type*} [CommRing A] [Algebra 𝕜 A]

/-! ### Agreement of low coefficients -/

/-- `F` and `G` agree in the coefficients of index `≤ q`. -/
def Agree (q : ℕ) (F G : A⟦X⟧) : Prop := ∀ i ≤ q, coeff i F = coeff i G

theorem Agree.mono {q q' : ℕ} {F G : A⟦X⟧} (h : Agree q F G) (hq : q' ≤ q) : Agree q' F G :=
  fun i hi => h i (hi.trans hq)

theorem Agree.add {q : ℕ} {F G F' G' : A⟦X⟧} (h : Agree q F G) (h' : Agree q F' G') : Agree q (F + F') (G + G') :=
  fun i hi => by simp only [map_add, h i hi, h' i hi]

theorem Agree.neg {q : ℕ} {F G : A⟦X⟧} (h : Agree q F G) : Agree q (-F) (-G) :=
  fun i hi => by simp only [map_neg, h i hi]

theorem Agree.sub {q : ℕ} {F G F' G' : A⟦X⟧} (h : Agree q F G) (h' : Agree q F' G') : Agree q (F - F') (G - G') :=
  fun i hi => by simp only [map_sub, h i hi, h' i hi]

theorem Agree.mul {q : ℕ} {F G F' G' : A⟦X⟧} (h : Agree q F G) (h' : Agree q F' G') : Agree q (F * F') (G * G') :=
  fun i hi => by
    rw [coeff_mul, coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    have := mem_antidiagonal.mp hp
    rw [h p.1 (by omega), h' p.2 (by omega)]

theorem Agree.pow {q : ℕ} {F G : A⟦X⟧} (h : Agree q F G) (k : ℕ) : Agree q (F ^ k) (G ^ k) := by
  induction k with
  | zero => exact fun i _ => rfl
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h

/-- If `u(0) = 0`, the coefficient `q` of `u F` only sees the coefficients `< q` of `F`. -/
theorem coeff_mul_of_agree {u F G : A⟦X⟧} (hu : constantCoeff u = 0) {q : ℕ} (h : Agree (q - 1) F G) :
    coeff q (u * F) = coeff q (u * G) := by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have := mem_antidiagonal.mp hp
  rcases Nat.eq_zero_or_pos p.1 with h0 | h0
  · rw [h0, coeff_zero_eq_constantCoeff_apply, hu, zero_mul, zero_mul]
  · rw [h p.2 (by omega)]

/-- Powers of a series without constant term vanish below their order. -/
theorem coeff_pow_eq_zero {x : A⟦X⟧} (hx : constantCoeff x = 0) {q k : ℕ} (h : q < k) : coeff q (x ^ k) = 0 := by
  obtain ⟨y, hy⟩ := X_dvd_iff.mpr hx
  rw [hy, mul_pow, coeff_X_pow_mul', if_neg (by omega)]

theorem constantCoeff_pow_eq_zero {x : A⟦X⟧} (hx : constantCoeff x = 0) {k : ℕ} (hk : 1 ≤ k) :
    constantCoeff (x ^ k) = 0 := by
  rw [map_pow, hx, zero_pow (by omega)]

/-! ### `z d/dz` -/

/-- The derivation `z d/dz`: coefficient `q` is multiplied by `q`. -/
noncomputable def zD (F : A⟦X⟧) : A⟦X⟧ := mk fun q => (q : A) * coeff q F

@[simp] theorem coeff_zD (F : A⟦X⟧) (q : ℕ) : coeff q (zD F) = (q : A) * coeff q F := coeff_mk _ _

theorem constantCoeff_zD (F : A⟦X⟧) : constantCoeff (zD F) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_zD]; simp

theorem zD_add (F G : A⟦X⟧) : zD (F + G) = zD F + zD G := by ext q; simp [mul_add]

theorem zD_sub (F G : A⟦X⟧) : zD (F - G) = zD F - zD G := by ext q; simp [mul_sub]

theorem zD_neg (F : A⟦X⟧) : zD (-F) = -zD F := by ext q; simp

theorem zD_smul (c : 𝕜) (F : A⟦X⟧) : zD (c • F) = c • zD F := by
  ext q; simp [mul_smul_comm]

theorem zD_one : zD (1 : A⟦X⟧) = 0 := by
  ext q; simp only [coeff_zD, coeff_one, map_zero]; split_ifs with h <;> simp [h]

theorem zD_mul (F G : A⟦X⟧) : zD (F * G) = zD F * G + F * zD G := by
  ext q
  simp only [coeff_zD, map_add, coeff_mul, mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h := mem_antidiagonal.mp hp
  rw [show (q : A) = (p.1 : A) + (p.2 : A) by rw [← h]; push_cast; ring]
  ring

theorem zD_pow (F : A⟦X⟧) (k : ℕ) : zD (F ^ (k + 1)) = ((k + 1 : ℕ) : A⟦X⟧) * F ^ k * zD F := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, zD_mul, ih]; push_cast; ring

theorem Agree.zD {q : ℕ} {F G : A⟦X⟧} (h : Agree q F G) : Agree q (zD F) (zD G) :=
  fun i hi => by simp [h i hi]

variable (𝕜) in
include 𝕜 in
/-- Uniqueness for `z F' = u F` with `u(0) = 0`. -/
theorem ode_unique {u : A⟦X⟧} (hu : constantCoeff u = 0) {F G : A⟦X⟧} (hF : zD F = u * F) (hG : zD G = u * G)
    (h0 : constantCoeff F = constantCoeff G) : F = G := by
  ext q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq; simpa using h0
    · have e : (q : A) * coeff q F = (q : A) * coeff q G := by
        rw [← coeff_zD, ← coeff_zD, hF, hG]
        exact coeff_mul_of_agree hu fun i hi => ih i (by omega)
      have hq' : (q : 𝕜) ≠ 0 := by exact_mod_cast hq.ne'
      have hc : ∀ a : A, a = (q : 𝕜)⁻¹ • ((q : A) * a) := fun a => by
        rw [show (q : A) = algebraMap 𝕜 A q by simp, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hq', one_smul]
      rw [hc (coeff q F), hc (coeff q G), e]

/-! ### Exponential -/

/-- `exp x = Σ_k x^k/k!` (for `x(0) = 0`), coefficient by coefficient. -/
noncomputable def pexp (x : A⟦X⟧) : A⟦X⟧ :=
  mk fun q => ∑ k ∈ range (q + 1), ((k.factorial : 𝕜)⁻¹) • coeff q (x ^ k)

/-- The partial sum `Σ_{k ≤ N} x^k/k!`. -/
noncomputable def expPart (x : A⟦X⟧) (N : ℕ) : A⟦X⟧ := ∑ k ∈ range (N + 1), ((k.factorial : 𝕜)⁻¹) • x ^ k

variable (𝕜) in
theorem coeff_pexp_eq {x : A⟦X⟧} (hx : constantCoeff x = 0) {q N : ℕ} (hN : q ≤ N) :
    coeff q (pexp (𝕜 := 𝕜) x) = coeff q (expPart (𝕜 := 𝕜) x N) := by
  rw [pexp, coeff_mk, expPart, map_sum]
  simp only [coeff_smul]
  have hsub : range (q + 1) ⊆ range (N + 1) := range_subset_range.mpr (by omega)
  rw [← sum_subset hsub]
  intro k hk hk'
  rw [coeff_pow_eq_zero hx (by simp at hk hk'; omega), smul_zero]

theorem pexp_agree {x : A⟦X⟧} (hx : constantCoeff x = 0) {q N : ℕ} (hN : q ≤ N) :
    Agree q (pexp (𝕜 := 𝕜) x) (expPart (𝕜 := 𝕜) x N) :=
  fun i hi => coeff_pexp_eq 𝕜 hx (hi.trans hN)

theorem constantCoeff_pexp (x : A⟦X⟧) : constantCoeff (pexp (𝕜 := 𝕜) x) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, pexp, coeff_mk]; simp

theorem zD_expPart (x : A⟦X⟧) (N : ℕ) :
    zD (expPart (𝕜 := 𝕜) x (N + 1)) = zD x * expPart (𝕜 := 𝕜) x N := by
  rw [expPart, sum_range_succ']
  have hz : ∀ (c : 𝕜) (F : A⟦X⟧), zD (c • F) = c • zD F := zD_smul
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → A⟦X⟧), zD (∑ k ∈ s, f k) = ∑ k ∈ s, zD (f k) := fun s f => by
    induction s using Finset.induction_on with
    | empty => ext q; simp
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, zD_add, ih]
  rw [zD_add, hsum, expPart, mul_sum]
  simp only [hz, zD_pow, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, zD_one, add_zero]
  refine sum_congr rfl fun k _ => ?_
  have : ((k + 1 : ℕ) : 𝕜)⁻¹ • (((k + 1 : ℕ) : A⟦X⟧) * x ^ k * zD x) = x ^ k * zD x := by
    have hk : ((k + 1 : ℕ) : 𝕜) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [show ((k + 1 : ℕ) : A⟦X⟧) = algebraMap 𝕜 A⟦X⟧ ((k + 1 : ℕ) : 𝕜) by simp, mul_assoc, ← Algebra.smul_def,
      smul_smul, inv_mul_cancel₀ hk, one_smul]
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_smul, smul_comm _ ((k.factorial : 𝕜)⁻¹), this,
    mul_smul_comm, mul_comm (zD x)]

theorem zD_pexp {x : A⟦X⟧} (hx : constantCoeff x = 0) : zD (pexp (𝕜 := 𝕜) x) = zD x * pexp (𝕜 := 𝕜) x := by
  ext q
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq; simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_zD]
  · obtain ⟨N, rfl⟩ : ∃ N, q = N + 1 := ⟨q - 1, by omega⟩
    rw [(pexp_agree (𝕜 := 𝕜) hx le_rfl).zD (N + 1) le_rfl, zD_expPart]
    refine coeff_mul_of_agree (constantCoeff_zD x) ?_
    intro i hi
    exact (coeff_pexp_eq 𝕜 hx (by omega : i ≤ N)).symm

theorem pexp_add {x y : A⟦X⟧} (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) :
    pexp (𝕜 := 𝕜) (x + y) = pexp (𝕜 := 𝕜) x * pexp (𝕜 := 𝕜) y := by
  have hxy : constantCoeff (x + y) = 0 := by rw [map_add, hx, hy, add_zero]
  refine ode_unique 𝕜 (u := zD (x + y)) (constantCoeff_zD _) (zD_pexp hxy) ?_ ?_
  · rw [zD_mul, zD_pexp hx, zD_pexp hy, zD_add]; ring
  · rw [map_mul, constantCoeff_pexp, constantCoeff_pexp, constantCoeff_pexp, mul_one]

theorem pexp_zero : pexp (𝕜 := 𝕜) (0 : A⟦X⟧) = 1 := by
  refine ode_unique 𝕜 (u := 0) (map_zero _) ?_ ?_ ?_
  · rw [zD_pexp (map_zero _)]; simp [show zD (0 : A⟦X⟧) = 0 by ext; simp]
  · rw [zD_one, zero_mul]
  · rw [constantCoeff_pexp, map_one]

theorem isUnit_pexp (x : A⟦X⟧) : IsUnit (pexp (𝕜 := 𝕜) x) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_pexp]; exact isUnit_one

theorem pexp_injective {x y : A⟦X⟧} (hx : constantCoeff x = 0) (hy : constantCoeff y = 0)
    (h : pexp (𝕜 := 𝕜) x = pexp (𝕜 := 𝕜) y) : x = y := by
  have e : zD x * pexp (𝕜 := 𝕜) x = zD y * pexp (𝕜 := 𝕜) x := by rw [← zD_pexp hx, h, zD_pexp hy]
  have e2 : zD x = zD y := (isUnit_pexp (𝕜 := 𝕜) x).mul_left_injective e
  ext q
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq; rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hx, hy]
  · have e3 : (q : A) * coeff q x = (q : A) * coeff q y := by rw [← coeff_zD, ← coeff_zD, e2]
    have hq' : (q : 𝕜) ≠ 0 := by exact_mod_cast hq.ne'
    have hc : ∀ a : A, a = (q : 𝕜)⁻¹ • ((q : A) * a) := fun a => by
      rw [show (q : A) = algebraMap 𝕜 A q by simp, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hq', one_smul]
    rw [hc (coeff q x), hc (coeff q y), e3]

theorem Agree.pexp {q : ℕ} {x y : A⟦X⟧} (hx : constantCoeff x = 0) (hy : constantCoeff y = 0) (h : Agree q x y) :
    Agree q (pexp (𝕜 := 𝕜) x) (pexp (𝕜 := 𝕜) y) := fun i hi => by
  rw [coeff_pexp_eq 𝕜 hx le_rfl, coeff_pexp_eq 𝕜 hy le_rfl, expPart, expPart, map_sum, map_sum]
  simp only [coeff_smul]
  exact sum_congr rfl fun k _ => by rw [(h.pow k) i hi]

/-! ### Logarithm -/

/-- `log m = Σ_{p ≥ 1} (−1)^{p−1} (m − 1)^p / p` (for `m(0) = 1`), coefficient by coefficient. -/
noncomputable def plog (m : A⟦X⟧) : A⟦X⟧ :=
  mk fun q => ∑ p ∈ range (q + 1), (if p = 0 then (0 : 𝕜) else (-1) ^ (p - 1) / p) • coeff q ((m - 1) ^ p)

/-- The partial sum `Σ_{1 ≤ p ≤ N} (−1)^{p−1} u^p / p`. -/
noncomputable def logPart (u : A⟦X⟧) (N : ℕ) : A⟦X⟧ :=
  ∑ p ∈ range (N + 1), (if p = 0 then (0 : 𝕜) else (-1) ^ (p - 1) / p) • u ^ p

variable (𝕜) in
theorem coeff_plog_eq {m : A⟦X⟧} (hm : constantCoeff m = 1) {q N : ℕ} (hN : q ≤ N) :
    coeff q (plog (𝕜 := 𝕜) m) = coeff q (logPart (𝕜 := 𝕜) (m - 1) N) := by
  have hu : constantCoeff (m - 1) = 0 := by rw [map_sub, hm, map_one, sub_self]
  rw [plog, coeff_mk, logPart, map_sum]
  simp only [coeff_smul]
  have hsub : range (q + 1) ⊆ range (N + 1) := range_subset_range.mpr (by omega)
  rw [← sum_subset hsub]
  intro k hk hk'
  rw [coeff_pow_eq_zero hu (by simp at hk hk'; omega), smul_zero]

theorem plog_agree {m : A⟦X⟧} (hm : constantCoeff m = 1) {q N : ℕ} (hN : q ≤ N) :
    Agree q (plog (𝕜 := 𝕜) m) (logPart (𝕜 := 𝕜) (m - 1) N) :=
  fun i hi => coeff_plog_eq 𝕜 hm (hi.trans hN)

theorem constantCoeff_plog (m : A⟦X⟧) : constantCoeff (plog (𝕜 := 𝕜) m) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, plog, coeff_mk]; simp

theorem zD_logPart (u : A⟦X⟧) (N : ℕ) :
    zD (logPart (𝕜 := 𝕜) u N) = zD u * ∑ p ∈ range N, (-u) ^ p := by
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → A⟦X⟧), zD (∑ k ∈ s, f k) = ∑ k ∈ s, zD (f k) := fun s f => by
    induction s using Finset.induction_on with
    | empty => ext q; simp
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, zD_add, ih]
  rw [logPart, hsum, sum_range_succ', mul_sum]
  simp only [if_pos, zero_smul, zD_smul, if_neg (Nat.succ_ne_zero _), zD_pow]
  simp only [show zD (0 : A⟦X⟧) = 0 by ext; simp, add_zero]
  refine sum_congr rfl fun k _ => ?_
  have hk : ((k + 1 : ℕ) : 𝕜) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [show ((k + 1 : ℕ) : A⟦X⟧) = algebraMap 𝕜 A⟦X⟧ ((k + 1 : ℕ) : 𝕜) by simp, mul_assoc, ← Algebra.smul_def,
    smul_smul, Nat.add_sub_cancel, div_mul_cancel₀ _ hk, Algebra.smul_def, map_pow, map_neg, map_one, neg_pow u]
  ring

theorem zD_plog {m : A⟦X⟧} (hm : constantCoeff m = 1) : zD m = zD (plog (𝕜 := 𝕜) m) * m := by
  have hu : constantCoeff (m - 1) = 0 := by rw [map_sub, hm, map_one, sub_self]
  ext q
  -- `zD(logPart u q) · m = zD u · (1 − (−u)^q)`
  have e1 : coeff q (zD (plog (𝕜 := 𝕜) m) * m) = coeff q (zD (logPart (𝕜 := 𝕜) (m - 1) q) * m) :=
    ((plog_agree (𝕜 := 𝕜) hm le_rfl).zD.mul (fun _ _ => rfl)) q le_rfl
  rw [e1, zD_logPart]
  have e2 : zD (m - 1) * (∑ p ∈ range q, (-(m - 1)) ^ p) * m = zD m - zD m * (-(m - 1)) ^ q := by
    have hg := geom_sum_mul (-(m - 1)) q
    have hm' : m = -(-(m - 1) - 1) := by ring
    rw [zD_sub, zD_one, sub_zero]
    calc zD m * (∑ p ∈ range q, (-(m - 1)) ^ p) * m
        = zD m * ((∑ p ∈ range q, (-(m - 1)) ^ p) * -(-(m - 1) - 1)) := by rw [mul_assoc, ← hm']
      _ = zD m - zD m * (-(m - 1)) ^ q := by rw [mul_neg, hg]; ring
  rw [e2, map_sub]
  have hz : coeff q (zD m * (-(m - 1)) ^ q) = 0 := by
    obtain ⟨y, hy⟩ := X_dvd_iff.mpr (constantCoeff_zD m)
    obtain ⟨v, hv⟩ := X_dvd_iff.mpr (show constantCoeff (-(m - 1)) = 0 by rw [map_neg, hu, neg_zero])
    rw [hy, hv, mul_pow, show X * y * (X ^ q * v ^ q) = X ^ (q + 1) * (y * v ^ q) by ring, coeff_X_pow_mul',
      if_neg (by omega)]
  rw [hz, sub_zero]

theorem pexp_plog {m : A⟦X⟧} (hm : constantCoeff m = 1) : pexp (𝕜 := 𝕜) (plog (𝕜 := 𝕜) m) = m :=
  ode_unique 𝕜 (u := zD (plog (𝕜 := 𝕜) m)) (constantCoeff_zD _) (zD_pexp (constantCoeff_plog m)) (zD_plog hm)
    (by rw [constantCoeff_pexp, hm])

theorem plog_pexp {x : A⟦X⟧} (hx : constantCoeff x = 0) : plog (𝕜 := 𝕜) (pexp (𝕜 := 𝕜) x) = x :=
  pexp_injective (𝕜 := 𝕜) (constantCoeff_plog _) hx (pexp_plog (constantCoeff_pexp x))

theorem Agree.plog {q : ℕ} {m m' : A⟦X⟧} (hm : constantCoeff m = 1) (hm' : constantCoeff m' = 1)
    (h : Agree q m m') : Agree q (plog (𝕜 := 𝕜) m) (plog (𝕜 := 𝕜) m') := fun i hi => by
  rw [coeff_plog_eq 𝕜 hm le_rfl, coeff_plog_eq 𝕜 hm' le_rfl, logPart, logPart, map_sum, map_sum]
  simp only [coeff_smul]
  exact sum_congr rfl fun k _ => by rw [((h.sub (fun _ _ => rfl : Agree q (1 : A⟦X⟧) 1)).pow k) i hi]

theorem pexp_neg_mul {x : A⟦X⟧} (hx : constantCoeff x = 0) : pexp (𝕜 := 𝕜) (-x) * pexp (𝕜 := 𝕜) x = 1 := by
  rw [← pexp_add (by rw [map_neg, hx, neg_zero]) hx, neg_add_cancel, pexp_zero]

/-! ### Algebra maps and subalgebras -/

section Maps

variable {B : Type*} [CommRing B] [Algebra 𝕜 B]

theorem map_pexp (φ : A →ₐ[𝕜] B) (x : A⟦X⟧) :
    map φ.toRingHom (pexp (𝕜 := 𝕜) x) = pexp (𝕜 := 𝕜) (map φ.toRingHom x) := by
  ext q
  simp only [pexp, coeff_map, coeff_mk, map_sum, ← map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul]

theorem map_plog (φ : A →ₐ[𝕜] B) (m : A⟦X⟧) :
    map φ.toRingHom (plog (𝕜 := 𝕜) m) = plog (𝕜 := 𝕜) (map φ.toRingHom m) := by
  ext q
  simp only [plog, coeff_map, coeff_mk, map_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul]
  refine sum_congr rfl fun p _ => ?_
  rw [← map_one (map (φ : A →+* B)), ← map_sub, ← map_pow, coeff_map]; rfl

theorem coeff_pow_mem (S : Subalgebra 𝕜 A) {x : A⟦X⟧} (hx : ∀ i, coeff i x ∈ S) (k q : ℕ) :
    coeff q (x ^ k) ∈ S := by
  induction k generalizing q with
  | zero => rw [pow_zero, coeff_one]; split_ifs <;> simp [S.one_mem, S.zero_mem]
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    exact S.sum_mem fun p _ => S.mul_mem (ih _) (hx _)

theorem coeff_pexp_mem (S : Subalgebra 𝕜 A) {x : A⟦X⟧} (hx : ∀ i, coeff i x ∈ S) (q : ℕ) :
    coeff q (pexp (𝕜 := 𝕜) x) ∈ S := by
  rw [pexp, coeff_mk]
  exact S.sum_mem fun k _ => S.smul_mem (coeff_pow_mem S hx k q) _

theorem coeff_plog_mem (S : Subalgebra 𝕜 A) {m : A⟦X⟧} (hm : ∀ i, coeff i m ∈ S) (q : ℕ) :
    coeff q (plog (𝕜 := 𝕜) m) ∈ S := by
  rw [plog, coeff_mk]
  refine S.sum_mem fun p _ => S.smul_mem (coeff_pow_mem S (fun i => ?_) p q) _
  rw [map_sub, coeff_one]
  exact S.sub_mem (hm i) (by split_ifs <;> simp [S.one_mem, S.zero_mem])

end Maps

/-! ### Operators applied coefficientwise -/

/-- Apply `L` to every coefficient. -/
noncomputable def cmap (L : A → A) (F : A⟦X⟧) : A⟦X⟧ := mk fun q => L (coeff q F)

@[simp] theorem coeff_cmap (L : A → A) (F : A⟦X⟧) (q : ℕ) : coeff q (cmap L F) = L (coeff q F) := coeff_mk _ _

theorem cmap_add (L : A →ₗ[𝕜] A) (F G : A⟦X⟧) : cmap L (F + G) = cmap L F + cmap L G := by
  ext q; simp

theorem cmap_sub (L : A →ₗ[𝕜] A) (F G : A⟦X⟧) : cmap L (F - G) = cmap L F - cmap L G := by
  ext q; simp

theorem cmap_one (L : A →ₗ[𝕜] A) (h1 : L 1 = 1) : cmap L (1 : A⟦X⟧) = 1 := by
  ext q; simp only [coeff_cmap, coeff_one]; split_ifs <;> simp [h1]

theorem constantCoeff_cmap (L : A → A) (F : A⟦X⟧) : constantCoeff (cmap L F) = L (constantCoeff F) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_cmap, coeff_zero_eq_constantCoeff_apply]

/-- `L(a F) = a L(F)` when every coefficient of `a` is an `L`-scalar. -/
theorem cmap_mul_left (L : A →ₗ[𝕜] A) {a : A⟦X⟧} (ha : ∀ i b, L (coeff i a * b) = coeff i a * L b) (F : A⟦X⟧) :
    cmap L (a * F) = a * cmap L F := by
  ext q
  simp only [coeff_cmap, coeff_mul, map_sum]
  exact sum_congr rfl fun p _ => ha _ _

theorem Agree.cmap {q : ℕ} {F G : A⟦X⟧} (L : A → A) (h : Agree q F G) : Agree q (cmap L F) (cmap L G) :=
  fun i hi => by simp [h i hi]

end RegularSampling.IM.DExp
