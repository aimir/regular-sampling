/-
  Daughter theorem, layer D3b: majorants. For a functional `T` on a commutative `ℂ`-algebra that is subadditive,
  submultiplicative and homogeneous (`IsMaj`), and a companion `Ti` obeying the product rule
  `Ti(ab) ≤ Ti(a) T(b) + T(a) Ti(b)` (`IsDer`), the partial evaluations
  `ev T R B x = Σ_{q ≤ B} R^q T(x_q)` of power series are submultiplicative, and bound the exponential and the
  logarithm: with `y = ev T R (B−1) h`, `μ = e^y − 1 − y < 1`, for `δ = log L(e^h)` (`L` a contraction that kills `h`)
  `ev T R B δ ≤ μ/(1 − μ)` and `ev Ti R B δ ≤ (e^y − 1) ev Ti R (B−1) h / (1 − μ)`.
-/
import RegularSampling.Analysis.IMProof.DExp

namespace RegularSampling.IM.DExp

open PowerSeries Finset

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- Subadditive, submultiplicative, homogeneous, `T 1 ≤ 1`. -/
structure IsMaj (T : A → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ T a
  add : ∀ a b, T (a + b) ≤ T a + T b
  mul : ∀ a b, T (a * b) ≤ T a * T b
  smul : ∀ (c : ℂ) a, T (c • a) ≤ ‖c‖ * T a
  one : T 1 ≤ 1

/-- The product rule bound for `Ti` relative to `T`. -/
structure IsDer (T Ti : A → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ Ti a
  add : ∀ a b, Ti (a + b) ≤ Ti a + Ti b
  mul : ∀ a b, Ti (a * b) ≤ Ti a * T b + T a * Ti b
  smul : ∀ (c : ℂ) a, Ti (c • a) ≤ ‖c‖ * Ti a
  one : Ti 1 ≤ 0

section General

variable {T : A → ℝ}

theorem IsMaj.zero (hT : IsMaj T) : T 0 = 0 :=
  le_antisymm (by simpa using hT.smul 0 0) (hT.nonneg 0)

theorem IsMaj.sum (hT : IsMaj T) {κ : Type*} (s : Finset κ) (f : κ → A) : T (∑ a ∈ s, f a) ≤ ∑ a ∈ s, T (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hT.zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact (hT.add _ _).trans (add_le_add le_rfl ih)

theorem IsMaj.neg (hT : IsMaj T) (a : A) : T (-a) ≤ T a := by
  have := hT.smul (-1) a; simpa using this

theorem IsMaj.sub (hT : IsMaj T) (a b : A) : T (a - b) ≤ T a + T b := by
  rw [sub_eq_add_neg]; exact (hT.add _ _).trans (add_le_add le_rfl (hT.neg b))

theorem IsDer.zero {Ti : A → ℝ} (hTi : IsDer T Ti) : Ti 0 = 0 :=
  le_antisymm (by simpa using hTi.smul 0 0) (hTi.nonneg 0)

theorem IsDer.sum {Ti : A → ℝ} (hTi : IsDer T Ti) {κ : Type*} (s : Finset κ) (f : κ → A) :
    Ti (∑ a ∈ s, f a) ≤ ∑ a ∈ s, Ti (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hTi.zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact (hTi.add _ _).trans (add_le_add le_rfl ih)

theorem IsDer.neg {Ti : A → ℝ} (hTi : IsDer T Ti) (a : A) : Ti (-a) ≤ Ti a := by
  have := hTi.smul (-1) a; simpa using this

theorem IsDer.sub {Ti : A → ℝ} (hTi : IsDer T Ti) (a b : A) : Ti (a - b) ≤ Ti a + Ti b := by
  rw [sub_eq_add_neg]; exact (hTi.add _ _).trans (add_le_add le_rfl (hTi.neg b))

end General

/-- The partial evaluation `Σ_{q ≤ B} R^q T(x_q)`. -/
noncomputable def ev (T : A → ℝ) (R : ℝ) (B : ℕ) (x : A⟦X⟧) : ℝ := ∑ q ∈ range (B + 1), R ^ q * T (coeff q x)

theorem cauchy_le {a b : ℕ → ℝ} (ha : ∀ q, 0 ≤ a q) (hb : ∀ q, 0 ≤ b q) (B : ℕ) :
    ∑ q ∈ range (B + 1), ∑ p ∈ antidiagonal q, a p.1 * b p.2 ≤
      (∑ q ∈ range (B + 1), a q) * ∑ q ∈ range (B + 1), b q := by
  simp only [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * b j), Nat.succ_eq_add_one]
  rw [sum_range_diag_flip (B + 1) (fun i j => a i * b j), sum_mul_sum]
  refine sum_le_sum fun m _ => sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
    fun k _ _ => mul_nonneg (ha m) (hb k)

section Ev

variable {T Ti : A → ℝ} {R : ℝ}

theorem ev_nonneg (hT : ∀ a, 0 ≤ T a) (hR : 0 ≤ R) (B : ℕ) (x : A⟦X⟧) : 0 ≤ ev T R B x :=
  sum_nonneg fun q _ => mul_nonneg (pow_nonneg hR q) (hT _)

theorem ev_mono (hT : ∀ a, 0 ≤ T a) (hR : 0 ≤ R) {B B' : ℕ} (h : B ≤ B') (x : A⟦X⟧) : ev T R B x ≤ ev T R B' x :=
  sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun q _ _ => mul_nonneg (pow_nonneg hR q) (hT _)

theorem ev_congr {B : ℕ} {x y : A⟦X⟧} (h : Agree B x y) : ev T R B x = ev T R B y :=
  sum_congr rfl fun q hq => by rw [h q (by simp at hq; omega)]

theorem ev_add (hT : IsMaj T) (hR : 0 ≤ R) (B : ℕ) (x y : A⟦X⟧) : ev T R B (x + y) ≤ ev T R B x + ev T R B y := by
  unfold ev; rw [← sum_add_distrib]
  exact sum_le_sum fun q _ => by rw [map_add, ← mul_add]; exact mul_le_mul_of_nonneg_left (hT.add _ _) (pow_nonneg hR q)

theorem ev_sub (hT : IsMaj T) (hR : 0 ≤ R) (B : ℕ) (x y : A⟦X⟧) : ev T R B (x - y) ≤ ev T R B x + ev T R B y := by
  unfold ev; rw [← sum_add_distrib]
  exact sum_le_sum fun q _ => by rw [map_sub, ← mul_add]; exact mul_le_mul_of_nonneg_left (hT.sub _ _) (pow_nonneg hR q)

theorem ev_smul (hT : IsMaj T) (hR : 0 ≤ R) (B : ℕ) (c : ℂ) (x : A⟦X⟧) : ev T R B (c • x) ≤ ‖c‖ * ev T R B x := by
  unfold ev; rw [mul_sum]
  exact sum_le_sum fun q _ => by
    rw [coeff_smul, mul_left_comm]; exact mul_le_mul_of_nonneg_left (hT.smul _ _) (pow_nonneg hR q)

theorem ev_sum (hT : IsMaj T) (hR : 0 ≤ R) (B : ℕ) {κ : Type*} (s : Finset κ) (f : κ → A⟦X⟧) :
    ev T R B (∑ a ∈ s, f a) ≤ ∑ a ∈ s, ev T R B (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev, hT.zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact (ev_add hT hR B _ _).trans (add_le_add le_rfl ih)

theorem ev_one (hT : IsMaj T) (B : ℕ) : ev T R B (1 : A⟦X⟧) ≤ 1 := by
  unfold ev
  rw [sum_range_succ']
  simp only [coeff_one, if_neg (Nat.succ_ne_zero _), hT.zero, mul_zero, sum_const_zero, zero_add, pow_zero,
    one_mul, if_true]
  exact hT.one

theorem ev_mul (hT : IsMaj T) (hR : 0 ≤ R) (B : ℕ) (x y : A⟦X⟧) : ev T R B (x * y) ≤ ev T R B x * ev T R B y := by
  unfold ev
  calc ∑ q ∈ range (B + 1), R ^ q * T (coeff q (x * y))
      ≤ ∑ q ∈ range (B + 1), ∑ p ∈ antidiagonal q, (R ^ p.1 * T (coeff p.1 x)) * (R ^ p.2 * T (coeff p.2 y)) := by
        refine sum_le_sum fun q _ => ?_
        rw [coeff_mul]
        refine (mul_le_mul_of_nonneg_left ((hT.sum _ _).trans (sum_le_sum fun p _ => hT.mul _ _))
          (pow_nonneg hR q)).trans (le_of_eq ?_)
        rw [mul_sum]
        refine sum_congr rfl fun p hp => ?_
        rw [← mem_antidiagonal.mp hp, pow_add]; ring
    _ ≤ _ := cauchy_le (a := fun q => R ^ q * T (coeff q x)) (b := fun q => R ^ q * T (coeff q y))
        (fun q => mul_nonneg (pow_nonneg hR q) (hT.nonneg _))
        (fun q => mul_nonneg (pow_nonneg hR q) (hT.nonneg _)) B

theorem ev_mul_der (hT : IsMaj T) (hTi : IsDer T Ti) (hR : 0 ≤ R) (B : ℕ) (x y : A⟦X⟧) :
    ev Ti R B (x * y) ≤ ev Ti R B x * ev T R B y + ev T R B x * ev Ti R B y := by
  unfold ev
  calc ∑ q ∈ range (B + 1), R ^ q * Ti (coeff q (x * y))
      ≤ ∑ q ∈ range (B + 1), (∑ p ∈ antidiagonal q, (R ^ p.1 * Ti (coeff p.1 x)) * (R ^ p.2 * T (coeff p.2 y)) +
          ∑ p ∈ antidiagonal q, (R ^ p.1 * T (coeff p.1 x)) * (R ^ p.2 * Ti (coeff p.2 y))) := by
        refine sum_le_sum fun q _ => ?_
        rw [coeff_mul, ← sum_add_distrib]
        refine (mul_le_mul_of_nonneg_left ((hTi.sum _ _).trans (sum_le_sum fun p _ => hTi.mul _ _))
          (pow_nonneg hR q)).trans (le_of_eq ?_)
        rw [mul_sum]
        refine sum_congr rfl fun p hp => ?_
        rw [← mem_antidiagonal.mp hp, pow_add]; ring
    _ ≤ _ := by
        rw [sum_add_distrib]
        exact add_le_add (cauchy_le (a := fun q => R ^ q * Ti (coeff q x)) (b := fun q => R ^ q * T (coeff q y))
          (fun q => mul_nonneg (pow_nonneg hR q) (hTi.nonneg _))
          (fun q => mul_nonneg (pow_nonneg hR q) (hT.nonneg _)) B)
          (cauchy_le (a := fun q => R ^ q * T (coeff q x)) (b := fun q => R ^ q * Ti (coeff q y))
          (fun q => mul_nonneg (pow_nonneg hR q) (hT.nonneg _))
          (fun q => mul_nonneg (pow_nonneg hR q) (hTi.nonneg _)) B)

theorem ev_pow (hT : IsMaj T) (hR : 0 ≤ R) (B : ℕ) (x : A⟦X⟧) (k : ℕ) : ev T R B (x ^ k) ≤ ev T R B x ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact ev_one hT B
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (ev_mul hT hR B _ _).trans (mul_le_mul_of_nonneg_right ih (ev_nonneg hT.nonneg hR B x))

theorem ev_pow_der (hT : IsMaj T) (hTi : IsDer T Ti) (hR : 0 ≤ R) (B : ℕ) (x : A⟦X⟧) (k : ℕ) :
    ev Ti R B (x ^ k) ≤ k * ev T R B x ^ (k - 1) * ev Ti R B x := by
  induction k with
  | zero =>
    simp only [pow_zero, CharP.cast_eq_zero, zero_mul]
    unfold ev
    rw [sum_range_succ']
    simp only [coeff_one, if_neg (Nat.succ_ne_zero _), hTi.zero, mul_zero, sum_const_zero, zero_add, pow_zero,
      one_mul, if_true]
    exact hTi.one
  | succ k ih =>
    have hy := ev_nonneg hT.nonneg hR B x
    have hyi := ev_nonneg hTi.nonneg hR B x
    rw [pow_succ]
    refine (ev_mul_der hT hTi hR B _ _).trans ?_
    have h1 := ev_pow hT hR B x k
    calc ev Ti R B (x ^ k) * ev T R B x + ev T R B (x ^ k) * ev Ti R B x
        ≤ (k * ev T R B x ^ (k - 1) * ev Ti R B x) * ev T R B x + ev T R B x ^ k * ev Ti R B x :=
          add_le_add (mul_le_mul_of_nonneg_right ih hy) (mul_le_mul_of_nonneg_right h1 hyi)
      _ = (k + 1 : ℕ) * ev T R B x ^ (k + 1 - 1) * ev Ti R B x := by
          rcases k with _ | k
          · simp
          · simp only [Nat.add_sub_cancel]; push_cast; ring

end Ev

/-! ### Truncation -/

/-- The truncation `Σ_{q < B} x_q z^q`. -/
noncomputable def truncPS (B : ℕ) (x : A⟦X⟧) : A⟦X⟧ := mk fun q => if q < B then coeff q x else 0

theorem agree_pow_trunc {x : A⟦X⟧} (hx : constantCoeff x = 0) {k : ℕ} (hk : 2 ≤ k) (B : ℕ) :
    Agree B (x ^ k) (truncPS B x ^ k) := by
  set t := truncPS B x with ht
  have htc : constantCoeff t = 0 := by
    rw [ht, truncPS, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    split_ifs
    · rw [coeff_zero_eq_constantCoeff_apply, hx]
    · rfl
  have hr : X ^ B ∣ x - t := by
    rw [X_pow_dvd_iff]
    intro q hq
    rw [map_sub, ht, truncPS, coeff_mk, if_pos hq, sub_self]
  have hS : X ∣ ∑ i ∈ range k, x ^ i * t ^ (k - 1 - i) := by
    rw [X_dvd_iff, map_sum]
    refine sum_eq_zero fun i hi => ?_
    simp only [mem_range] at hi
    rw [map_mul]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [constantCoeff_pow_eq_zero htc (by omega), mul_zero]
    · rw [constantCoeff_pow_eq_zero hx (by omega), zero_mul]
  have e := geom_sum₂_mul x t k
  obtain ⟨a, ha⟩ := hr
  obtain ⟨b, hb⟩ := hS
  intro q hq
  have : x ^ k - t ^ k = X ^ (B + 1) * (b * a) := by rw [← e, hb, ha]; ring
  have h0 : coeff q (x ^ k - t ^ k) = 0 := by rw [this, coeff_X_pow_mul', if_neg (by omega)]
  rw [map_sub, sub_eq_zero] at h0
  exact h0

section Trunc

variable {T Ti : A → ℝ} {R : ℝ}

theorem ev_trunc (h0 : T 0 = 0) {B : ℕ} (hB : 1 ≤ B) (x : A⟦X⟧) :
    ev T R B (truncPS B x) = ev T R (B - 1) x := by
  · unfold ev
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    rw [sum_range_succ, Nat.add_sub_cancel]
    simp only [truncPS, coeff_mk, lt_irrefl, if_false, h0, mul_zero, add_zero]
    exact sum_congr rfl fun q hq => by rw [if_pos (by simp at hq; omega)]

theorem evD_add (hTi : IsDer T Ti) (hR : 0 ≤ R) (B : ℕ) (x y : A⟦X⟧) :
    ev Ti R B (x + y) ≤ ev Ti R B x + ev Ti R B y := by
  unfold ev; rw [← sum_add_distrib]
  exact sum_le_sum fun q _ => by rw [map_add, ← mul_add]; exact mul_le_mul_of_nonneg_left (hTi.add _ _) (pow_nonneg hR q)

theorem evD_smul (hTi : IsDer T Ti) (hR : 0 ≤ R) (B : ℕ) (c : ℂ) (x : A⟦X⟧) :
    ev Ti R B (c • x) ≤ ‖c‖ * ev Ti R B x := by
  unfold ev; rw [mul_sum]
  exact sum_le_sum fun q _ => by
    rw [coeff_smul, mul_left_comm]; exact mul_le_mul_of_nonneg_left (hTi.smul _ _) (pow_nonneg hR q)

theorem evD_sum (hTi : IsDer T Ti) (hR : 0 ≤ R) (B : ℕ) {κ : Type*} (s : Finset κ) (f : κ → A⟦X⟧) :
    ev Ti R B (∑ a ∈ s, f a) ≤ ∑ a ∈ s, ev Ti R B (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev, hTi.zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact (evD_add hTi hR B _ _).trans (add_le_add le_rfl ih)

theorem ev_pow_trunc (hT : IsMaj T) (hR : 0 ≤ R) {h : A⟦X⟧} (hh : constantCoeff h = 0) {B : ℕ} (hB : 1 ≤ B)
    {k : ℕ} (hk : 2 ≤ k) : ev T R B (h ^ k) ≤ ev T R (B - 1) h ^ k := by
  rw [ev_congr (agree_pow_trunc hh hk B), ← ev_trunc hT.zero hB h]
  exact ev_pow hT hR B _ k

theorem ev_pow_trunc_der (hT : IsMaj T) (hTi : IsDer T Ti) (hR : 0 ≤ R) {h : A⟦X⟧} (hh : constantCoeff h = 0)
    {B : ℕ} (hB : 1 ≤ B) {k : ℕ} (hk : 2 ≤ k) :
    ev Ti R B (h ^ k) ≤ k * ev T R (B - 1) h ^ (k - 1) * ev Ti R (B - 1) h := by
  rw [ev_congr (agree_pow_trunc hh hk B), ← ev_trunc hT.zero hB h, ← ev_trunc hTi.zero hB h]
  exact ev_pow_der hT hTi hR B _ k

/-! ### Exponential and logarithm -/

theorem expPart_sub (h : A⟦X⟧) {B : ℕ} (hB : 1 ≤ B) :
    expPart (𝕜 := ℂ) h B - 1 - h = ∑ k ∈ range (B - 1), (((k + 2).factorial : ℂ)⁻¹) • h ^ (k + 2) := by
  obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  rw [expPart, sum_range_succ', sum_range_succ', Nat.add_sub_cancel]
  simp

theorem pexp_sub_agree {h : A⟦X⟧} (hh : constantCoeff h = 0) {B : ℕ} (hB : 1 ≤ B) :
    Agree B (pexp (𝕜 := ℂ) h - 1 - h) (∑ k ∈ range (B - 1), (((k + 2).factorial : ℂ)⁻¹) • h ^ (k + 2)) := by
  rw [← expPart_sub h hB]
  exact ((pexp_agree hh le_rfl).sub (fun _ _ => rfl)).sub (fun _ _ => rfl)

theorem norm_inv_factorial (k : ℕ) : ‖((k.factorial : ℂ)⁻¹)‖ = ((k.factorial : ℝ))⁻¹ := by
  rw [norm_inv, Complex.norm_natCast]

theorem sum_exp_tail {y : ℝ} (hy : 0 ≤ y) (B : ℕ) :
    ∑ k ∈ range (B - 1), y ^ (k + 2) / ((k + 2).factorial : ℝ) ≤ Real.exp y - 1 - y := by
  have h := Real.sum_le_exp_of_nonneg hy (B - 1 + 2)
  rw [sum_range_succ', sum_range_succ'] at h
  simp at h
  linarith

theorem sum_exp_tail' {y : ℝ} (hy : 0 ≤ y) (B : ℕ) :
    ∑ k ∈ range (B - 1), y ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp y - 1 := by
  have h := Real.sum_le_exp_of_nonneg hy (B - 1 + 1)
  rw [sum_range_succ'] at h
  simp at h
  linarith

/-- `ev_B(e^h − 1 − h) ≤ e^y − 1 − y`, `y = ev_{B−1} h`. -/
theorem ev_pexp_sub (hT : IsMaj T) (hR : 0 ≤ R) {h : A⟦X⟧} (hh : constantCoeff h = 0) {B : ℕ} (hB : 1 ≤ B) :
    ev T R B (pexp (𝕜 := ℂ) h - 1 - h) ≤ Real.exp (ev T R (B - 1) h) - 1 - ev T R (B - 1) h := by
  have hy := ev_nonneg hT.nonneg hR (B - 1) h
  rw [ev_congr (pexp_sub_agree hh hB)]
  refine (ev_sum hT hR B _ _).trans ((sum_le_sum fun k _ => ?_).trans (sum_exp_tail hy B))
  refine (ev_smul hT hR B _ _).trans ?_
  rw [norm_inv_factorial, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (ev_pow_trunc hT hR hh hB (by omega)) (by positivity)

/-- `ev^i_B(e^h − 1 − h) ≤ (e^y − 1) y_i`. -/
theorem ev_pexp_sub_der (hT : IsMaj T) (hTi : IsDer T Ti) (hR : 0 ≤ R) {h : A⟦X⟧} (hh : constantCoeff h = 0)
    {B : ℕ} (hB : 1 ≤ B) :
    ev Ti R B (pexp (𝕜 := ℂ) h - 1 - h) ≤ (Real.exp (ev T R (B - 1) h) - 1) * ev Ti R (B - 1) h := by
  have hy := ev_nonneg hT.nonneg hR (B - 1) h
  have hyi := ev_nonneg hTi.nonneg hR (B - 1) h
  rw [ev_congr (pexp_sub_agree hh hB)]
  have ht := mul_le_mul_of_nonneg_right (sum_exp_tail' hy B) hyi
  rw [sum_mul] at ht
  refine (evD_sum hTi hR B _ _).trans ((sum_le_sum fun k _ => ?_).trans ht)
  refine (evD_smul hTi hR B _ _).trans ?_
  rw [norm_inv_factorial]
  refine (mul_le_mul_of_nonneg_left (ev_pow_trunc_der hT hTi hR hh hB (by omega)) (by positivity)).trans
    (le_of_eq ?_)
  rw [show k + 2 - 1 = k + 1 by omega, show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ (k + 1)]
  push_cast
  field_simp

theorem norm_logCoeff (p : ℕ) :
    ‖(if p = 0 then (0 : ℂ) else (-1) ^ (p - 1) / p)‖ = if p = 0 then 0 else ((p : ℝ))⁻¹ := by
  split_ifs <;> simp

theorem geom_tail_le {μ : ℝ} (h0 : 0 ≤ μ) (h1 : μ < 1) (B : ℕ) : ∑ p ∈ range B, μ ^ p ≤ 1 / (1 - μ) := by
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := B) h0 h1
  rwa [← range_eq_Ico, pow_zero] at this

/-- `ev_B(log m) ≤ μ/(1 − μ)`, `μ = ev_B(m − 1) < 1`. -/
theorem ev_plog (hT : IsMaj T) (hR : 0 ≤ R) {m : A⟦X⟧} (hm : constantCoeff m = 1) (B : ℕ)
    (hμ : ev T R B (m - 1) < 1) : ev T R B (plog (𝕜 := ℂ) m) ≤ ev T R B (m - 1) / (1 - ev T R B (m - 1)) := by
  have hμ0 := ev_nonneg hT.nonneg hR B (m - 1)
  rw [ev_congr (plog_agree hm le_rfl), logPart]
  refine (ev_sum hT hR B _ _).trans ?_
  calc ∑ p ∈ range (B + 1), ev T R B ((if p = 0 then (0 : ℂ) else (-1) ^ (p - 1) / p) • (m - 1) ^ p)
      ≤ ∑ p ∈ range (B + 1), (if p = 0 then 0 else ev T R B (m - 1) ^ p) := sum_le_sum fun p _ => by
        refine (ev_smul hT hR B _ _).trans ?_
        rw [norm_logCoeff]
        split_ifs with hp
        · simp
        · have h1 : ((p : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp)
          calc ((p : ℝ))⁻¹ * ev T R B ((m - 1) ^ p) ≤ 1 * ev T R B (m - 1) ^ p :=
                mul_le_mul h1 (ev_pow hT hR B _ p) (ev_nonneg hT.nonneg hR B _) zero_le_one
            _ = _ := one_mul _
    _ = ev T R B (m - 1) * ∑ p ∈ range B, ev T R B (m - 1) ^ p := by
        rw [sum_range_succ', mul_sum]; simp [pow_succ, mul_comm]
    _ ≤ ev T R B (m - 1) * (1 / (1 - ev T R B (m - 1))) := mul_le_mul_of_nonneg_left (geom_tail_le hμ0 hμ B) hμ0
    _ = _ := by rw [mul_one_div]

/-- `ev^i_B(log m) ≤ ev^i_B(m − 1)/(1 − μ)`. -/
theorem ev_plog_der (hT : IsMaj T) (hTi : IsDer T Ti) (hR : 0 ≤ R) {m : A⟦X⟧} (hm : constantCoeff m = 1)
    (B : ℕ) (hμ : ev T R B (m - 1) < 1) :
    ev Ti R B (plog (𝕜 := ℂ) m) ≤ ev Ti R B (m - 1) / (1 - ev T R B (m - 1)) := by
  have hμ0 := ev_nonneg hT.nonneg hR B (m - 1)
  have hμi := ev_nonneg hTi.nonneg hR B (m - 1)
  rw [ev_congr (plog_agree hm le_rfl), logPart]
  refine (evD_sum hTi hR B _ _).trans ?_
  calc ∑ p ∈ range (B + 1), ev Ti R B ((if p = 0 then (0 : ℂ) else (-1) ^ (p - 1) / p) • (m - 1) ^ p)
      ≤ ∑ p ∈ range (B + 1), (if p = 0 then 0 else ev T R B (m - 1) ^ (p - 1) * ev Ti R B (m - 1)) :=
        sum_le_sum fun p _ => by
          refine (evD_smul hTi hR B _ _).trans ?_
          rw [norm_logCoeff]
          split_ifs with hp
          · simp
          · have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
            calc ((p : ℝ))⁻¹ * ev Ti R B ((m - 1) ^ p)
                ≤ ((p : ℝ))⁻¹ * (p * ev T R B (m - 1) ^ (p - 1) * ev Ti R B (m - 1)) :=
                  mul_le_mul_of_nonneg_left (ev_pow_der hT hTi hR B _ p) (by positivity)
              _ = _ := by field_simp
    _ = (∑ p ∈ range B, ev T R B (m - 1) ^ p) * ev Ti R B (m - 1) := by
        rw [sum_range_succ', sum_mul]; simp
    _ ≤ (1 / (1 - ev T R B (m - 1))) * ev Ti R B (m - 1) :=
        mul_le_mul_of_nonneg_right (geom_tail_le hμ0 hμ B) hμi
    _ = _ := by rw [one_div_mul_eq_div]

/-- **The increment majorant.** For a contraction `L` with `L 1 = 1` killing the coefficients of `h`,
`δ = log L(e^h)` satisfies `ev_B δ ≤ μ/(1−μ)` and `ev^i_B δ ≤ (e^y − 1) y_i/(1 − μ)`, where `y = ev_{B−1} h`,
`y_i = ev^i_{B−1} h`, `μ = e^y − 1 − y < 1`. -/
theorem delta_maj (hT : IsMaj T) (hTi : IsDer T Ti) (hR : 0 ≤ R) (L : A →ₗ[ℂ] A) (hLT : ∀ a, T (L a) ≤ T a)
    (hLTi : ∀ a, Ti (L a) ≤ Ti a) (hL1 : L 1 = 1) {h : A⟦X⟧} (hh : constantCoeff h = 0)
    (hLh : ∀ q, L (coeff q h) = 0) {B : ℕ} (hB : 1 ≤ B)
    (hμ : Real.exp (ev T R (B - 1) h) - 1 - ev T R (B - 1) h < 1) :
    ev T R B (plog (𝕜 := ℂ) (cmap L (pexp (𝕜 := ℂ) h))) ≤
        (Real.exp (ev T R (B - 1) h) - 1 - ev T R (B - 1) h) /
          (1 - (Real.exp (ev T R (B - 1) h) - 1 - ev T R (B - 1) h)) ∧
      ev Ti R B (plog (𝕜 := ℂ) (cmap L (pexp (𝕜 := ℂ) h))) ≤
        (Real.exp (ev T R (B - 1) h) - 1) * ev Ti R (B - 1) h /
          (1 - (Real.exp (ev T R (B - 1) h) - 1 - ev T R (B - 1) h)) := by
  set y := ev T R (B - 1) h with hy
  set μb := Real.exp y - 1 - y with hμb
  have hy0 : 0 ≤ y := ev_nonneg hT.nonneg hR _ _
  have hμb0 : 0 ≤ μb := by have := Real.add_one_le_exp y; linarith
  set m := cmap L (pexp (𝕜 := ℂ) h) with hmdef
  have hm : constantCoeff m = 1 := by rw [hmdef, constantCoeff_cmap, constantCoeff_pexp, hL1]
  have hLh' : cmap L h = 0 := by ext q; rw [coeff_cmap, hLh, map_zero]
  have hm1 : m - 1 = cmap L (pexp (𝕜 := ℂ) h - 1 - h) := by
    rw [cmap_sub (𝕜 := ℂ), cmap_sub (𝕜 := ℂ), cmap_one (𝕜 := ℂ) L hL1, hLh', sub_zero]
  have hcT : ∀ (Tf : A → ℝ), (∀ a, Tf (L a) ≤ Tf a) → ∀ u : A⟦X⟧, ev Tf R B (cmap L u) ≤ ev Tf R B u :=
    fun Tf hf u => sum_le_sum fun q _ => by
      rw [coeff_cmap]; exact mul_le_mul_of_nonneg_left (hf _) (pow_nonneg hR q)
  have hμle : ev T R B (m - 1) ≤ μb := by
    rw [hm1]; exact (hcT T hLT _).trans (ev_pexp_sub hT hR hh hB)
  have hμile : ev Ti R B (m - 1) ≤ (Real.exp y - 1) * ev Ti R (B - 1) h := by
    rw [hm1]; exact (hcT Ti hLTi _).trans (ev_pexp_sub_der hT hTi hR hh hB)
  have hμ0 := ev_nonneg hT.nonneg hR B (m - 1)
  have hlt : ev T R B (m - 1) < 1 := hμle.trans_lt hμ
  have hpos : 0 < 1 - μb := by linarith
  have hden : 1 - μb ≤ 1 - ev T R B (m - 1) := by linarith
  refine ⟨(ev_plog hT hR hm B hlt).trans ?_, (ev_plog_der hT hTi hR hm B hlt).trans ?_⟩
  · rw [div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · exact div_le_div₀ (mul_nonneg (by linarith [Real.add_one_le_exp y]) (ev_nonneg hTi.nonneg hR _ _))
      hμile hpos hden

/-- `ev_B(e^x) ≤ e^{ev_B x}`. -/
theorem ev_pexp (hT : IsMaj T) (hR : 0 ≤ R) {x : A⟦X⟧} (hx : constantCoeff x = 0) (B : ℕ) :
    ev T R B (pexp (𝕜 := ℂ) x) ≤ Real.exp (ev T R B x) := by
  rw [ev_congr (pexp_agree hx le_rfl), expPart]
  refine (ev_sum hT hR B _ _).trans ((sum_le_sum fun k _ => ?_).trans
    (Real.sum_le_exp_of_nonneg (ev_nonneg hT.nonneg hR B x) (B + 1)))
  refine (ev_smul hT hR B _ _).trans ?_
  rw [norm_inv_factorial, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (ev_pow hT hR B x k) (by positivity)

end Trunc

end RegularSampling.IM.DExp
