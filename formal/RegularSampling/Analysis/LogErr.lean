/-
  Certified numerics: the log-error calculus.

  For positive reals, `lerr a b = |log a − log b|` adds under products and quotients (`lerr_mul`, `lerr_div`), is
  bounded by the largest term under sums of positive terms (`lerr_sum`), and gives elementary symmetric polynomials of
  positive weights within `k δ` when every weight is within `δ` (`lerr_esymm`). It converts to and from absolute errors
  (`abs_sub_le_of_lerr`, `lerr_le_of_abs_sub`).
-/
import Mathlib

namespace RegularSampling.Num

open Finset

/-- The log-error of two positive reals. -/
noncomputable def lerr (a b : ℝ) : ℝ := |Real.log a - Real.log b|

theorem lerr_nonneg (a b : ℝ) : 0 ≤ lerr a b := abs_nonneg _

theorem lerr_comm (a b : ℝ) : lerr a b = lerr b a := abs_sub_comm _ _

theorem lerr_self (a : ℝ) : lerr a a = 0 := by simp [lerr]

theorem lerr_trans (a b c : ℝ) : lerr a c ≤ lerr a b + lerr b c := abs_sub_le _ _ _

theorem lerr_mul {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    lerr (a * c) (b * d) ≤ lerr a b + lerr c d := by
  unfold lerr
  rw [Real.log_mul ha.ne' hc.ne', Real.log_mul hb.ne' hd.ne']
  calc |Real.log a + Real.log c - (Real.log b + Real.log d)| =
      |(Real.log a - Real.log b) + (Real.log c - Real.log d)| := by ring_nf
    _ ≤ _ := abs_add_le _ _

theorem lerr_inv {a b : ℝ} : lerr a⁻¹ b⁻¹ = lerr a b := by
  unfold lerr
  rw [Real.log_inv, Real.log_inv, ← abs_neg]; ring_nf

theorem lerr_div {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    lerr (a / c) (b / d) ≤ lerr a b + lerr c d := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  refine (lerr_mul ha hb (inv_pos.2 hc) (inv_pos.2 hd)).trans ?_
  rw [lerr_inv]

theorem lerr_exp (x y : ℝ) : lerr (Real.exp x) (Real.exp y) = |x - y| := by
  simp [lerr]

theorem lerr_pow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) : lerr (a ^ k) (b ^ k) = k * lerr a b := by
  unfold lerr
  rw [Real.log_pow, Real.log_pow, ← mul_sub, abs_mul, Nat.abs_cast]

/-- Two-sided multiplicative bounds from a log-error bound. -/
theorem le_exp_mul_of_lerr {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (h : lerr a b ≤ δ) : a ≤ Real.exp δ * b := by
  unfold lerr at h
  have h1 : Real.log a ≤ δ + Real.log b := by have := (abs_le.1 h).2; linarith
  calc a = Real.exp (Real.log a) := (Real.exp_log ha).symm
    _ ≤ Real.exp (δ + Real.log b) := Real.exp_le_exp.2 h1
    _ = Real.exp δ * b := by rw [Real.exp_add, Real.exp_log hb]

theorem lerr_of_le_exp_mul {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : a ≤ Real.exp δ * b)
    (h2 : b ≤ Real.exp δ * a) : lerr a b ≤ δ := by
  unfold lerr
  have l1 : Real.log a ≤ δ + Real.log b := by
    have := Real.log_le_log ha h1
    rwa [Real.log_mul (Real.exp_pos δ).ne' hb.ne', Real.log_exp] at this
  have l2 : Real.log b ≤ δ + Real.log a := by
    have := Real.log_le_log hb h2
    rwa [Real.log_mul (Real.exp_pos δ).ne' ha.ne', Real.log_exp] at this
  rw [abs_le]; constructor <;> linarith

/-- **Sums of positive terms.** -/
theorem lerr_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i)
    (hg : ∀ i ∈ s, 0 < g i) (δ : ℝ) (h : ∀ i ∈ s, lerr (f i) (g i) ≤ δ) :
    lerr (∑ i ∈ s, f i) (∑ i ∈ s, g i) ≤ δ := by
  have hF : 0 < ∑ i ∈ s, f i := sum_pos hf hs
  have hG : 0 < ∑ i ∈ s, g i := sum_pos hg hs
  refine lerr_of_le_exp_mul hF hG ?_ ?_
  · rw [mul_sum]
    exact sum_le_sum fun i hi => le_exp_mul_of_lerr (hf i hi) (hg i hi) (h i hi)
  · rw [mul_sum]
    exact sum_le_sum fun i hi => le_exp_mul_of_lerr (hg i hi) (hf i hi) (by rw [lerr_comm]; exact h i hi)

/-- **Products of positive terms.** -/
theorem lerr_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) (hg : ∀ i ∈ s, 0 < g i) :
    lerr (∏ i ∈ s, f i) (∏ i ∈ s, g i) ≤ ∑ i ∈ s, lerr (f i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lerr_self]
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj]
    have hfs : ∀ i ∈ s, 0 < f i := fun i hi => hf i (mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, 0 < g i := fun i hi => hg i (mem_insert_of_mem hi)
    refine (lerr_mul (hf j (mem_insert_self _ _)) (hg j (mem_insert_self _ _)) (prod_pos hfs) (prod_pos hgs)).trans ?_
    exact add_le_add le_rfl (ih hfs hgs)

/-- **Elementary symmetric polynomials of positive weights.** -/
theorem lerr_esymm {ι : Type*} (T : Finset ι) (f g : ι → ℝ) (hf : ∀ i ∈ T, 0 < f i) (hg : ∀ i ∈ T, 0 < g i)
    (δ : ℝ) (h : ∀ i ∈ T, lerr (f i) (g i) ≤ δ) (k : ℕ) (hk : k ≤ T.card) :
    lerr ((T.val.map f).esymm k) ((T.val.map g).esymm k) ≤ k * δ := by
  rw [Finset.esymm_map_val, Finset.esymm_map_val]
  have hne : (T.powersetCard k).Nonempty := Finset.powersetCard_nonempty.2 hk
  refine lerr_sum _ hne _ _ (fun t ht => prod_pos fun i hi => hf i ((mem_powersetCard.1 ht).1 hi))
    (fun t ht => prod_pos fun i hi => hg i ((mem_powersetCard.1 ht).1 hi)) _ fun t ht => ?_
  have hsub := (mem_powersetCard.1 ht).1
  have hcard := (mem_powersetCard.1 ht).2
  refine (lerr_prod t f g (fun i hi => hf i (hsub hi)) (fun i hi => hg i (hsub hi))).trans ?_
  calc ∑ i ∈ t, lerr (f i) (g i) ≤ ∑ _i ∈ t, δ := sum_le_sum fun i hi => h i (hsub hi)
    _ = k * δ := by rw [sum_const, hcard, nsmul_eq_mul]

theorem esymm_pos {ι : Type*} (T : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ T, 0 < f i) (k : ℕ) (hk : k ≤ T.card) :
    0 < (T.val.map f).esymm k := by
  rw [Finset.esymm_map_val]
  exact sum_pos (fun t ht => prod_pos fun i hi => hf i ((mem_powersetCard.1 ht).1 hi))
    (Finset.powersetCard_nonempty.2 hk)

/-! ### Conversions -/

theorem exp_sub_one_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : Real.exp δ - 1 ≤ 2 * δ := by
  have := Real.exp_bound' h0 h1 (n := 1) (by norm_num)
  simp at this
  linarith

/-- From a log-error to an absolute error. -/
theorem abs_sub_le_of_lerr {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) (h : lerr a b ≤ δ) (hδ1 : δ ≤ 1) :
    |a - b| ≤ 2 * δ * b := by
  have hδ0 : 0 ≤ δ := (lerr_nonneg a b).trans h
  have h1 := le_exp_mul_of_lerr ha hb h
  have h2 := le_exp_mul_of_lerr (δ := δ) hb ha (by rw [lerr_comm]; exact h)
  have he := exp_sub_one_le hδ0 hδ1
  have hb' : b ≤ Real.exp δ * a := h2
  rw [abs_le]; constructor
  · -- b − a ≤ (e^δ − 1) a ≤ (e^δ − 1) e^δ b … use b ≤ e^δ a ⇒ a ≥ e^{−δ} b ≥ (1 − δ) b
    have h3 : (1 - δ) * b ≤ a := by
      have := Real.one_sub_le_exp_neg δ
      have h4 : Real.exp (-δ) * b ≤ a := by
        rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos δ)]; linarith
      nlinarith
    nlinarith
  · nlinarith

/-- From an absolute error to a log-error. -/
theorem lerr_le_of_abs_sub {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (h : |a - b| ≤ ε * b) (hε : ε ≤ 1 / 2) :
    lerr a b ≤ 2 * ε := by
  have hε0 : 0 ≤ ε := by
    have := abs_nonneg (a - b)
    by_contra hc; push_neg at hc; nlinarith
  rw [abs_le] at h
  refine lerr_of_le_exp_mul ha hb ?_ ?_
  · have := Real.add_one_le_exp (2 * ε)
    nlinarith
  · have := Real.add_one_le_exp (2 * ε)
    -- b ≤ a/(1 − ε) ≤ (1 + 2ε) a for ε ≤ 1/2
    have h1 : (1 - ε) * b ≤ a := by linarith
    nlinarith

end RegularSampling.Num
