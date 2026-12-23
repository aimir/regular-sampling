/-
  Lemma QINV (full_proof.md II.2): the inverse of a weighted signless Laplacian `Q = D + W` of `K_m`.
  Proof: `Q = D(I + P)` with `P = D⁻¹W` row-stochastic and reversible for `π ∝ D`. The `π`-average of
  `(I + P)x = b` gives the mean of `x`; the rest `y` solves `y = b′ − Py` with `π`-mean zero, and Dobrushin's
  coefficient `≤ 1 − α′` (rows overlap in mass `≥ α′ = (m − 2)α/(m − 1)`) makes `Σ_t (−1)^t P^t b′` converge,
  so `‖(I + P)⁻¹‖_∞ ≤ 1/2 + 2/α′ ≤ Ξ(α) = 1 + 2/α + 3/α²` (for `m ≥ 6`).
-/
import Mathlib

namespace RegularSampling.IM

open Finset Matrix

variable {m : ℕ}

/-- The weighted signless Laplacian of `K_m` with weights `w`: `Q_jk = w_jk` (`j ≠ k`), `Q_jj = Σ_{l ≠ j} w_jl`. -/
def slap (w : Fin m → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun j k => if j = k then ∑ l ∈ Finset.univ.erase j, w j l else w j k

/-- QINV's constant `Ξ(α) = 1 + 2/α + 3/α²` (for `m ≥ 6`). -/
noncomputable def xi (α : ℝ) : ℝ := 1 + 2 / α + 3 / α ^ 2


namespace QinvAux


/-- weighted degree -/
noncomputable def Dg (w : Fin m → Fin m → ℝ) (j : Fin m) : ℝ := ∑ l ∈ univ.erase j, w j l

/-- transition matrix `P = D⁻¹ W` -/
noncomputable def Pm (w : Fin m → Fin m → ℝ) (j k : Fin m) : ℝ := if j = k then 0 else w j k / Dg w j

/-- `P z` -/
noncomputable def Pv (w : Fin m → Fin m → ℝ) (z : Fin m → ℝ) (j : Fin m) : ℝ := ∑ k, Pm w j k * z k

/-- iterates `P^t z` -/
noncomputable def Pit (w : Fin m → Fin m → ℝ) : ℕ → (Fin m → ℝ) → Fin m → ℝ
  | 0, z => z
  | t + 1, z => Pv w (Pit w t z)

section
variable (w : Fin m → Fin m → ℝ) (wmin wmax : ℝ) (hmin : 0 < wmin)
  (hsymm : ∀ j k, w j k = w k j) (hw : ∀ j k, j ≠ k → wmin ≤ w j k ∧ w j k ≤ wmax)
include hmin hw

omit hmin in
theorem Dg_ge (hm : 2 ≤ m) (j : Fin m) : ((m : ℝ) - 1) * wmin ≤ Dg w j := by
  unfold Dg
  have hc : ((univ.erase j).card : ℝ) = (m : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]; push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
  rw [← hc, ← nsmul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun l hl => (hw j l (Ne.symm (ne_of_mem_erase hl))).1

omit hmin in
theorem Dg_le (hm : 2 ≤ m) (j : Fin m) : Dg w j ≤ ((m : ℝ) - 1) * wmax := by
  unfold Dg
  have hc : ((univ.erase j).card : ℝ) = (m : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]; push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
  rw [← hc, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun l hl => (hw j l (Ne.symm (ne_of_mem_erase hl))).2

theorem Dg_pos (hm : 2 ≤ m) (j : Fin m) : 0 < Dg w j := by
  have := Dg_ge w wmin wmax hw hm j
  have h1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  exact lt_of_lt_of_le (mul_pos h1 hmin) this

theorem Pm_nonneg (hm : 2 ≤ m) (j k : Fin m) : 0 ≤ Pm w j k := by
  unfold Pm; split_ifs with h
  · exact le_rfl
  · exact div_nonneg (hmin.le.trans (hw j k h).1) (Dg_pos w wmin wmax hmin hw hm j).le

theorem Pm_row (hm : 2 ≤ m) (j : Fin m) : ∑ k, Pm w j k = 1 := by
  unfold Pm
  rw [← sum_erase_add _ _ (mem_univ j), if_pos rfl, add_zero]
  rw [sum_congr rfl fun k hk => if_neg (Ne.symm (ne_of_mem_erase hk)), ← sum_div]
  exact div_self (Dg_pos w wmin wmax hmin hw hm j).ne'

include hsymm in
theorem Pm_rev (hm : 2 ≤ m) (j k : Fin m) : Dg w j * Pm w j k = if j = k then 0 else w k j := by
  unfold Pm; split_ifs with h
  · ring
  · rw [mul_div_cancel₀ _ (Dg_pos w wmin wmax hmin hw hm j).ne', hsymm]

include hsymm in
/-- `π P = π` with `π_k ∝ D_k` (reversibility). -/
theorem pi_inv (hm : 2 ≤ m) (k : Fin m) : ∑ j, Dg w j * Pm w j k = Dg w k := by
  simp_rw [Pm_rev w wmin wmax hmin hsymm hw hm]
  rw [← sum_erase_add _ _ (mem_univ k), if_pos rfl, add_zero, Dg]
  exact sum_congr rfl fun j hj => if_neg (ne_of_mem_erase hj)

theorem Pv_const (hm : 2 ≤ m) (c : ℝ) (j : Fin m) : Pv w (fun _ => c) j = c := by
  unfold Pv; rw [← sum_mul, Pm_row w wmin wmax hmin hw hm, one_mul]

omit hmin hw in
theorem Pv_sub (z z' : Fin m → ℝ) (j : Fin m) : Pv w (z - z') j = Pv w z j - Pv w z' j := by
  unfold Pv; simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]

/-- **Dobrushin.** If all pairs of rows overlap in mass `≥ α′`, then `P` contracts oscillation by `1 − α′`. -/
theorem dobrushin (hm : 2 ≤ m) (α' : ℝ) (hα : ∀ j j', j ≠ j' → α' ≤ ∑ k, min (Pm w j k) (Pm w j' k))
    (hα1 : α' ≤ 1) (z : Fin m → ℝ) (r : ℝ) (hz : ∀ j j', z j - z j' ≤ r) (j j' : Fin m) :
    Pv w z j - Pv w z j' ≤ (1 - α') * r := by
  classical
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨kM, -, hkM⟩ := exists_max_image univ z hne
  obtain ⟨kL, -, hkL⟩ := exists_min_image univ z hne
  have hr : z kM - z kL ≤ r := hz kM kL
  have hr0 : 0 ≤ z kM - z kL := by linarith [hkM kL (mem_univ _)]
  by_cases hjj : j = j'
  · subst hjj; simp only [sub_self]
    have : 0 ≤ r := le_trans hr0 hr
    nlinarith
  set μ : Fin m → ℝ := fun k => min (Pm w j k) (Pm w j' k) with hμ
  set s : ℝ := ∑ k, μ k with hs
  have hsα : α' ≤ s := hα j j' hjj
  have h1 : ∑ k, Pm w j k * z k ≤ ∑ k, μ k * z k + (1 - s) * z kM := by
    have : ∑ k, Pm w j k * z k = ∑ k, μ k * z k + ∑ k, (Pm w j k - μ k) * z k := by
      rw [← sum_add_distrib]; congr 1; ext k; ring
    rw [this]
    have h2 : ∑ k, (Pm w j k - μ k) * z k ≤ ∑ k, (Pm w j k - μ k) * z kM :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hkM k (mem_univ _)) (by simp [hμ])
    have h3 : ∑ k, (Pm w j k - μ k) * z kM = (1 - s) * z kM := by
      rw [← sum_mul, sum_sub_distrib, Pm_row w wmin wmax hmin hw hm]
    linarith
  have h1' : ∑ k, μ k * z k + (1 - s) * z kL ≤ ∑ k, Pm w j' k * z k := by
    have : ∑ k, Pm w j' k * z k = ∑ k, μ k * z k + ∑ k, (Pm w j' k - μ k) * z k := by
      rw [← sum_add_distrib]; congr 1; ext k; ring
    rw [this]
    have h2 : ∑ k, (Pm w j' k - μ k) * z kL ≤ ∑ k, (Pm w j' k - μ k) * z k :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hkL k (mem_univ _)) (by simp [hμ])
    have h3 : ∑ k, (Pm w j' k - μ k) * z kL = (1 - s) * z kL := by
      rw [← sum_mul, sum_sub_distrib, Pm_row w wmin wmax hmin hw hm]
    linarith
  unfold Pv
  have hs1 : s ≤ 1 := by
    calc s ≤ ∑ k, Pm w j k := sum_le_sum fun k _ => min_le_left _ _
      _ = 1 := Pm_row w wmin wmax hmin hw hm j
  calc ∑ k, Pm w j k * z k - ∑ k, Pm w j' k * z k ≤ (1 - s) * (z kM - z kL) := by nlinarith
    _ ≤ (1 - α') * (z kM - z kL) := mul_le_mul_of_nonneg_right (by linarith) hr0
    _ ≤ (1 - α') * r := mul_le_mul_of_nonneg_left hr (by linarith)

omit hmin hw in
theorem Pit_sub (t : ℕ) (z z' : Fin m → ℝ) : Pit w t (z - z') = Pit w t z - Pit w t z' := by
  induction t with
  | zero => rfl
  | succ t ih => funext j; simp only [Pit, ih, Pv_sub, Pi.sub_apply]

omit hmin hw in
theorem Pit_Pv (t : ℕ) (z : Fin m → ℝ) : Pit w t (Pv w z) = Pit w (t + 1) z := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Pit] at ih ⊢; rw [ih]

include hsymm in
/-- `P` preserves the `π`-weighted sum. -/
theorem sum_Dg_Pv (hm : 2 ≤ m) (z : Fin m → ℝ) : ∑ k, Dg w k * Pv w z k = ∑ k, Dg w k * z k := by
  unfold Pv
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← pi_inv w wmin wmax hmin hsymm hw hm l, sum_mul]
  exact sum_congr rfl fun k _ => by ring

include hsymm in
theorem sum_Dg_Pit (hm : 2 ≤ m) (t : ℕ) (z : Fin m → ℝ) : ∑ k, Dg w k * Pit w t z k = ∑ k, Dg w k * z k := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Pit]; rw [sum_Dg_Pv w wmin wmax hmin hsymm hw hm, ih]

/-- A vector with zero `π`-mean is bounded by its oscillation. -/
theorem abs_le_of_mean_zero (hm : 2 ≤ m) (z : Fin m → ℝ) (r : ℝ) (hz : ∀ j j', z j - z j' ≤ r)
    (h0 : ∑ k, Dg w k * z k = 0) (j : Fin m) : |z j| ≤ r := by
  have hS : 0 < ∑ k, Dg w k := sum_pos (fun k _ => Dg_pos w wmin wmax hmin hw hm k) ⟨⟨0, by omega⟩, mem_univ _⟩
  have e : (∑ k, Dg w k) * z j = ∑ k, Dg w k * (z j - z k) := by
    rw [sum_mul]; simp_rw [mul_sub]; rw [sum_sub_distrib, h0, sub_zero]
  have h1 : ∑ k, Dg w k * (z j - z k) ≤ ∑ k, Dg w k * r :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hz j k) (Dg_pos w wmin wmax hmin hw hm k).le
  have h2 : ∑ k, Dg w k * (-r) ≤ ∑ k, Dg w k * (z j - z k) :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by linarith [hz k j]) (Dg_pos w wmin wmax hmin hw hm k).le
  rw [← sum_mul] at h1 h2
  rw [abs_le]; constructor <;> nlinarith

/-- Iterates contract the oscillation geometrically. -/
theorem osc_Pit (hm : 2 ≤ m) (α' : ℝ) (hα : ∀ j j', j ≠ j' → α' ≤ ∑ k, min (Pm w j k) (Pm w j' k))
    (hα1 : α' ≤ 1) (z : Fin m → ℝ) (r : ℝ) (hz : ∀ j j', z j - z j' ≤ r) (t : ℕ) :
    ∀ j j', Pit w t z j - Pit w t z j' ≤ (1 - α') ^ t * r := by
  induction t with
  | zero => intro j j'; simp only [Pit, pow_zero, one_mul]; exact hz j j'
  | succ t ih =>
    intro j j'
    have := dobrushin w wmin wmax hmin hw hm α' hα hα1 (Pit w t z) _ ih j j'
    simp only [Pit]; rw [pow_succ]; linarith [show (1 - α') * ((1 - α') ^ t * r) = (1 - α') ^ t * (1 - α') * r by ring]

include hsymm in
/-- **The a priori bound** for `(I + P) x = b`: `‖x‖_∞ ≤ (1/2 + 2/α′) ‖b‖_∞`. -/
theorem apriori (hm : 2 ≤ m) (α' : ℝ) (hα0 : 0 < α')
    (hα : ∀ j j', j ≠ j' → α' ≤ ∑ k, min (Pm w j k) (Pm w j' k)) (hα1 : α' ≤ 1)
    (x b : Fin m → ℝ) (B : ℝ) (hb : ∀ k, |b k| ≤ B) (heq : ∀ j, x j + Pv w x j = b j) (j : Fin m) :
    |x j| ≤ B / 2 + 2 * B / α' := by
  have hpos := Dg_pos w wmin wmax hmin hw hm
  have hS : 0 < ∑ k, Dg w k := sum_pos (fun k _ => hpos k) ⟨⟨0, by omega⟩, mem_univ _⟩
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hb j)
  have hmean : ∑ k, Dg w k * x k = (∑ k, Dg w k * b k) / 2 := by
    have : ∑ k, Dg w k * b k = ∑ k, Dg w k * x k + ∑ k, Dg w k * Pv w x k := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by rw [← heq k]; ring
    rw [sum_Dg_Pv w wmin wmax hmin hsymm hw hm] at this; linarith
  set c := (∑ k, Dg w k * x k) / ∑ k, Dg w k with hc
  set y : Fin m → ℝ := fun k => x k - c with hy
  set b' : Fin m → ℝ := fun k => b k - 2 * c with hb'
  have hPy : ∀ k, Pv w y k = Pv w x k - c := by
    intro k
    have h1 : y = x - (fun _ => c) := rfl
    rw [h1, Pv_sub, Pv_const w wmin wmax hmin hw hm]
  have hyfun : y = b' - Pv w y := by
    funext k
    rw [Pi.sub_apply, hPy k]
    show x k - c = (b k - 2 * c) - (Pv w x k - c)
    rw [← heq k]; ring
  have hy0 : ∑ k, Dg w k * y k = 0 := by
    simp only [hy, mul_sub, sum_sub_distrib, ← sum_mul, hc]; field_simp; ring
  have hb0 : ∑ k, Dg w k * b' k = 0 := by
    simp only [hb', mul_sub, sum_sub_distrib]
    rw [show ∑ k, Dg w k * (2 * c) = 2 * c * ∑ k, Dg w k by rw [mul_sum]; exact sum_congr rfl fun k _ => by ring]
    rw [hc]; field_simp; linarith
  have htele : ∀ t, Pit w t y = Pit w t b' - Pit w (t + 1) y := fun t => by
    conv_lhs => rw [hyfun]
    rw [Pit_sub, Pit_Pv]
  have hsum : ∀ T, |y j| ≤ ∑ t ∈ range T, |Pit w t b' j| + |Pit w T y j| := by
    intro T
    induction T with
    | zero => simp [Pit]
    | succ T ih =>
      have h1 : |Pit w T y j| ≤ |Pit w T b' j| + |Pit w (T + 1) y j| := by
        rw [htele T, Pi.sub_apply]; exact abs_sub _ _
      rw [sum_range_succ]; linarith
  -- oscillation bounds
  have hob : ∀ j j', b' j - b' j' ≤ 2 * B := fun j j' => by
    simp only [hb']; linarith [(abs_le.1 (hb j)).2, (abs_le.1 (hb j')).1]
  set ry := 2 * ∑ k, |y k| with hry
  have hoy : ∀ j j', y j - y j' ≤ ry := fun j j' => by
    have h1 : |y j| ≤ ∑ k, |y k| := single_le_sum (f := fun k => |y k|) (fun k _ => abs_nonneg _) (mem_univ j)
    have h2 : |y j'| ≤ ∑ k, |y k| := single_le_sum (f := fun k => |y k|) (fun k _ => abs_nonneg _) (mem_univ j')
    linarith [le_abs_self (y j), neg_abs_le (y j')]
  have hbt : ∀ t, |Pit w t b' j| ≤ (1 - α') ^ t * (2 * B) := fun t =>
    abs_le_of_mean_zero w wmin wmax hmin hw hm _ _ (osc_Pit w wmin wmax hmin hw hm α' hα hα1 b' _ hob t)
      (by rw [sum_Dg_Pit w wmin wmax hmin hsymm hw hm]; exact hb0) j
  have hyt : ∀ T, |Pit w T y j| ≤ (1 - α') ^ T * ry := fun T =>
    abs_le_of_mean_zero w wmin wmax hmin hw hm _ _ (osc_Pit w wmin wmax hmin hw hm α' hα hα1 y _ hoy T)
      (by rw [sum_Dg_Pit w wmin wmax hmin hsymm hw hm]; exact hy0) j
  have hq0 : 0 ≤ 1 - α' := by linarith
  have hgeo : ∀ T, ∑ t ∈ range T, (1 - α') ^ t ≤ 1 / α' := fun T => by
    have h := geom_sum_mul (1 - α') T
    rw [le_div_iff₀ hα0]
    have : 0 ≤ (1 - α') ^ T := pow_nonneg hq0 T
    nlinarith
  have hbound : ∀ T, |y j| ≤ 2 * B / α' + (1 - α') ^ T * ry := fun T => by
    have h1 := hsum T
    have h2 : ∑ t ∈ range T, |Pit w t b' j| ≤ (∑ t ∈ range T, (1 - α') ^ t) * (2 * B) := by
      rw [sum_mul]; exact sum_le_sum fun t _ => hbt t
    have h3 : (∑ t ∈ range T, (1 - α') ^ t) * (2 * B) ≤ 1 / α' * (2 * B) :=
      mul_le_mul_of_nonneg_right (hgeo T) (by linarith)
    have h4 := hyt T
    have : 1 / α' * (2 * B) = 2 * B / α' := by ring
    linarith
  have hlim : Filter.Tendsto (fun T : ℕ => 2 * B / α' + (1 - α') ^ T * ry) Filter.atTop
      (nhds (2 * B / α' + 0 * ry)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 (by linarith)).mul_const ry)
  have hyj : |y j| ≤ 2 * B / α' := by
    have := ge_of_tendsto' hlim hbound
    simpa using this
  have hcb : |c| ≤ B / 2 := by
    rw [hc, hmean, abs_div, abs_div, abs_of_pos hS, abs_two]
    have : |∑ k, Dg w k * b k| ≤ B * ∑ k, Dg w k := by
      calc |∑ k, Dg w k * b k| ≤ ∑ k, |Dg w k * b k| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ k, Dg w k * B := sum_le_sum fun k _ => by
            rw [abs_mul, abs_of_pos (hpos k)]; exact mul_le_mul_of_nonneg_left (hb k) (hpos k).le
        _ = B * ∑ k, Dg w k := by rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [div_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hx : x j = y j + c := by simp [hy]
  rw [hx]
  calc |y j + c| ≤ |y j| + |c| := abs_add_le _ _
    _ ≤ B / 2 + 2 * B / α' := by linarith

/-- Rows of `P` overlap in mass `≥ α′ = (m − 2)α/(m − 1)`, `α = w_min/w_max`. -/
theorem overlap (hm : 3 ≤ m) (hwmax : 0 < wmax) (j j' : Fin m) (hjj : j ≠ j') :
    ((m : ℝ) - 2) * (wmin / wmax) / ((m : ℝ) - 1) ≤ ∑ k, min (Pm w j k) (Pm w j' k) := by
  have hm2 : 2 ≤ m := by omega
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hlow : ∀ i k, i ≠ k → wmin / (((m : ℝ) - 1) * wmax) ≤ Pm w i k := by
    intro i k hik
    unfold Pm; rw [if_neg hik]
    exact div_le_div₀ (hmin.le.trans (hw i k hik).1) (hw i k hik).1 (Dg_pos w wmin wmax hmin hw hm2 i)
      (Dg_le w wmin wmax hw hm2 i)
  set T := (univ.erase j).erase j'
  have hT : (T.card : ℝ) = (m : ℝ) - 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hjj, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
    push_cast [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 1 ≤ m - 1)]; ring
  calc ((m : ℝ) - 2) * (wmin / wmax) / ((m : ℝ) - 1) = T.card • (wmin / (((m : ℝ) - 1) * wmax)) := by
        rw [nsmul_eq_mul, hT]; field_simp
    _ ≤ ∑ k ∈ T, min (Pm w j k) (Pm w j' k) := card_nsmul_le_sum _ _ _ fun k hk => by
        have hk1 : k ≠ j' := ne_of_mem_erase hk
        have hk2 : k ≠ j := ne_of_mem_erase (mem_of_mem_erase hk)
        exact le_min (hlow j k (Ne.symm hk2)) (hlow j' k (Ne.symm hk1))
    _ ≤ ∑ k, min (Pm w j k) (Pm w j' k) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ =>
        le_min (Pm_nonneg w wmin wmax hmin hw hm2 j k) (Pm_nonneg w wmin wmax hmin hw hm2 j' k)

end

theorem slap_mulVec (w : Fin m → Fin m → ℝ) (hpos : ∀ j, 0 < Dg w j) (x : Fin m → ℝ) (j : Fin m) :
    (slap w *ᵥ x) j = Dg w j * (x j + Pv w x j) := by
  have hD := (hpos j).ne'
  simp only [Matrix.mulVec, dotProduct, slap, Pv, Pm]
  have e1 : ∀ k, (if j = k then ∑ l ∈ univ.erase j, w j l else w j k) * x k =
      (if j = k then Dg w j * x k else 0) + (if j = k then 0 else w j k) * x k := by
    intro k; split_ifs <;> simp [Dg]
  have e2 : ∀ k, Dg w j * ((if j = k then 0 else w j k / Dg w j) * x k) = (if j = k then 0 else w j k) * x k := by
    intro k; split_ifs <;> first | simp | field_simp
  rw [sum_congr rfl fun k _ => e1 k, sum_add_distrib, sum_ite_eq, mul_add, mul_sum, sum_congr rfl fun k _ => e2 k]
  simp

/-- **QINV.** -/
theorem qinv_main (hm : 6 ≤ m) (w : Fin m → Fin m → ℝ) (wmin wmax : ℝ) (hmin : 0 < wmin)
    (hsymm : ∀ j k, w j k = w k j) (hw : ∀ j k, j ≠ k → wmin ≤ w j k ∧ w j k ≤ wmax) :
    IsUnit (slap w).det ∧
      ∀ j, ∑ k, |(slap w)⁻¹ j k| ≤ xi (wmin / wmax) / (((m : ℝ) - 1) * wmin) := by
  have hm2 : 2 ≤ m := by omega
  have hmr : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hpos := Dg_pos w wmin wmax hmin hw hm2
  have hwle : wmin ≤ wmax := by
    have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp
    exact (hw _ _ h01).1.trans (hw _ _ h01).2
  have hwmax : 0 < wmax := lt_of_lt_of_le hmin hwle
  set α := wmin / wmax with hα
  have hα0 : 0 < α := div_pos hmin hwmax
  have hα1 : α ≤ 1 := by rw [hα, div_le_one hwmax]; exact hwle
  set α' := ((m : ℝ) - 2) * α / ((m : ℝ) - 1) with hα'
  have hα'0 : 0 < α' := by rw [hα']; apply div_pos (mul_pos (by linarith) hα0) hm1
  have hα'1 : α' ≤ 1 := by
    rw [hα', div_le_one hm1]; nlinarith
  have hov : ∀ j j', j ≠ j' → α' ≤ ∑ k, min (Pm w j k) (Pm w j' k) :=
    fun j j' h => overlap w wmin wmax hmin hw (by omega) hwmax j j' h
  set C := 1 / 2 + 2 / α' with hC
  -- the bound for any solution
  have hsol : ∀ x : Fin m → ℝ, ∀ Bc : ℝ, (∀ k, |(slap w *ᵥ x) k| ≤ Bc) →
      ∀ j, |x j| ≤ C * (Bc / (((m : ℝ) - 1) * wmin)) := by
    intro x Bc hBc j
    set b : Fin m → ℝ := fun k => (slap w *ᵥ x) k / Dg w k with hbdef
    have heq : ∀ j, x j + Pv w x j = b j := fun j => by
      rw [hbdef]; simp only; rw [slap_mulVec w hpos x j]; field_simp [(hpos j).ne']
    have hb : ∀ k, |b k| ≤ Bc / (((m : ℝ) - 1) * wmin) := fun k => by
      rw [hbdef]; simp only
      rw [abs_div, abs_of_pos (hpos k)]
      have hBc0 : 0 ≤ Bc := le_trans (abs_nonneg _) (hBc k)
      calc |(slap w *ᵥ x) k| / Dg w k ≤ Bc / Dg w k := div_le_div_of_nonneg_right (hBc k) (hpos k).le
        _ ≤ Bc / (((m : ℝ) - 1) * wmin) :=
          div_le_div_of_nonneg_left hBc0 (mul_pos hm1 hmin) (Dg_ge w wmin wmax hw hm2 k)
    have := apriori w wmin wmax hmin hsymm hw hm2 α' hα'0 hov hα'1 x b _ hb heq j
    rw [hC]; linarith [show (1 / 2 + 2 / α') * (Bc / (((m : ℝ) - 1) * wmin)) =
      Bc / (((m : ℝ) - 1) * wmin) / 2 + 2 * (Bc / (((m : ℝ) - 1) * wmin)) / α' by ring]
  -- invertibility
  have hinj : Function.Injective (slap w).mulVec := by
    intro x x' hxx
    have h0 : ∀ k, |(slap w *ᵥ (x - x')) k| ≤ 0 := fun k => by
      rw [Matrix.mulVec_sub, hxx, sub_self]; simp
    funext j
    have := hsol (x - x') 0 h0 j
    rw [zero_div, mul_zero, abs_nonpos_iff, Pi.sub_apply, sub_eq_zero] at this
    exact this
  have hunit : IsUnit (slap w) := Matrix.mulVec_injective_iff_isUnit.1 hinj
  have hdet : IsUnit (slap w).det := (Matrix.isUnit_iff_isUnit_det _).1 hunit
  refine ⟨hdet, fun j => ?_⟩
  -- the row sums
  set M := (slap w)⁻¹ with hM
  set c : Fin m → ℝ := fun k => if 0 ≤ M j k then 1 else -1 with hcdef
  have hc1 : ∀ k, |c k| ≤ 1 := fun k => by rw [hcdef]; simp only; split_ifs <;> simp
  have hx : slap w *ᵥ (M *ᵥ c) = c := by
    rw [Matrix.mulVec_mulVec, hM, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hrow : (M *ᵥ c) j = ∑ k, |M j k| := by
    simp only [Matrix.mulVec, dotProduct, hcdef]
    refine sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
  have hb := hsol (M *ᵥ c) 1 (fun k => by rw [hx]; exact hc1 k) j
  rw [hrow, abs_of_nonneg (sum_nonneg fun k _ => abs_nonneg _)] at hb
  refine hb.trans ?_
  -- `C ≤ Ξ(α)`
  have hCxi : C ≤ xi α := by
    rw [hC, xi, hα']
    have hfrac : ((m : ℝ) - 1) / ((m : ℝ) - 2) ≤ 5 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have e : 2 / (((m : ℝ) - 2) * α / ((m : ℝ) - 1)) = 2 * (((m : ℝ) - 1) / ((m : ℝ) - 2)) / α := by
      field_simp
    rw [e]
    have hu : 1 ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
    have h1 : 2 * (((m : ℝ) - 1) / ((m : ℝ) - 2)) / α ≤ 5 / 2 * (1 / α) := by
      rw [div_eq_mul_one_div]; nlinarith [one_div_pos.2 hα0]
    have h2 : 2 / α = 2 * (1 / α) := by ring
    have h3 : 3 / α ^ 2 = 3 * (1 / α) ^ 2 := by ring
    rw [h2, h3]; nlinarith
  have hden : 0 < ((m : ℝ) - 1) * wmin := mul_pos hm1 hmin
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right hCxi hden.le

end QinvAux

end RegularSampling.IM
