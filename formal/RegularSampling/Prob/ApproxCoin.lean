/-
  A coin of real bias from integer approximations: the form in which a machine flips `realCoin x c`.

  `approxCoin A c` compares a uniform real `U`, read one fair bit at a time, with `x`, using at level `k` an integer
  `A k` within `1` of `2^k x`: with `U ∈ [u, u + 1) / 2^k`, it answers `true` if `u + 2 ≤ A k` (then `U < x`), `false`
  if `A k + 1 ≤ u` (then `U ≥ x`), and reads another bit otherwise. At most two prefixes per level are undecided, so
  the expected number of rounds is bounded. `approxCoin_dist`: its law is that of `realCoin x c`;
  `approxCoin_cost_le`: its cost is within a constant of `realCoin x c`'s.
-/
import RegularSampling.Prob.Factory

namespace RegularSampling

open scoped ENNReal

namespace Rand

/-- One round at level `k` with prefix `u`. -/
noncomputable def approxBody (A : ℕ → ℤ) (c : ℕ) (s : ℕ × ℕ) : Rand ((ℕ × ℕ) ⊕ Bool) :=
  .bind (.work c (c + s.1)) fun _ =>
    if (s.2 : ℤ) + 2 ≤ A s.1 then .pure (.inr true)
    else if A s.1 + 1 ≤ (s.2 : ℤ) then .pure (.inr false)
    else .bind .coin fun b => .pure (.inl (s.1 + 1, 2 * s.2 + b.toNat))

/-- **The approximation coin**: Bernoulli(x) by lazy comparison with approximations `A k ≈ 2^k x`. -/
noncomputable def approxCoin (A : ℕ → ℤ) (c : ℕ) : Rand Bool := .iter ((0 : ℕ), (0 : ℕ)) (approxBody A c)

section Approx

variable (A : ℕ → ℤ) (c : ℕ)

/-- The prefix `u` at level `k` is undecided. -/
def Undec (k u : ℕ) : Prop := ¬ ((u : ℤ) + 2 ≤ A k) ∧ ¬ (A k + 1 ≤ (u : ℤ))

instance (k u : ℕ) : Decidable (Undec A k u) := by unfold Undec; infer_instance

/-- The one-step law. -/
noncomputable def apD : ℕ × ℕ → (ℕ × ℕ) ⊕ Bool → ℝ≥0∞ := fun s z => (approxBody A c s).dist z

open Classical in
theorem apD_eq (k u : ℕ) (z : (ℕ × ℕ) ⊕ Bool) :
    apD A c (k, u) z =
      if (u : ℤ) + 2 ≤ A k then (if Sum.inr true = z then 1 else 0)
      else if A k + 1 ≤ (u : ℤ) then (if Sum.inr false = z then 1 else 0)
      else 2⁻¹ * (if Sum.inl (k + 1, 2 * u) = z then 1 else 0) +
        2⁻¹ * (if Sum.inl (k + 1, 2 * u + 1) = z then 1 else 0) := by
  classical
  simp only [apD, approxBody, dist_bind_work]
  by_cases h1 : (u : ℤ) + 2 ≤ A k
  · simp only [if_pos h1, dist_pure]
    split_ifs <;> rfl
  · simp only [if_neg h1]
    by_cases h2 : A k + 1 ≤ (u : ℤ)
    · simp only [if_pos h2, dist_pure]
      split_ifs <;> rfl
    · simp only [if_neg h2, dist_bind, tsum_bool, dist_coin, dist_pure, Bool.toNat_false, Bool.toNat_true,
        add_zero]
      split_ifs <;> rfl

/-- Expected weighted number of undecided-path descendants at depth `N`. -/
def reach : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 1
  | k, u, N + 1 => if Undec A k u then reach (k + 1) (2 * u) N + reach (k + 1) (2 * u + 1) N else 0

/-- Undecided prefixes at depth `N` below `(k, u)`. -/
def undecCount (k u N : ℕ) : ℕ := ∑ w ∈ Finset.range (2 ^ N), if Undec A (k + N) (2 ^ N * u + w) then 1 else 0

theorem undecCount_succ (k u N : ℕ) :
    undecCount A (k + 1) (2 * u) N + undecCount A (k + 1) (2 * u + 1) N = undecCount A k u (N + 1) := by
  unfold undecCount
  rw [show 2 ^ (N + 1) = 2 ^ N + 2 ^ N by ring, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [show k + 1 + N = k + (N + 1) by ring, show 2 ^ N * (2 * u) = (2 ^ N + 2 ^ N) * u by ring]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [show k + 1 + N = k + (N + 1) by ring, show 2 ^ N * (2 * u + 1) + w = (2 ^ N + 2 ^ N) * u + (2 ^ N + w) by
      ring]

/-- At most two prefixes per level are undecided. -/
theorem undecCount_le_two (k u N : ℕ) : undecCount A k u N ≤ 2 := by
  classical
  unfold undecCount
  set a := A (k + N)
  have h : ∀ w ∈ Finset.range (2 ^ N), (if Undec A (k + N) (2 ^ N * u + w) then 1 else 0) ≤
      (if ((2 ^ N * u + w : ℕ) : ℤ) = a - 1 then 1 else 0) + (if ((2 ^ N * u + w : ℕ) : ℤ) = a then 1 else 0) := by
    intro w _
    by_cases hu : Undec A (k + N) (2 ^ N * u + w)
    · have hu' := hu
      obtain ⟨h1, h2⟩ := hu
      push Not at h1 h2
      have : ((2 ^ N * u + w : ℕ) : ℤ) = a - 1 ∨ ((2 ^ N * u + w : ℕ) : ℤ) = a := by omega
      rcases this with h | h <;> simp [hu', h]
    · simp [hu]
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_add_distrib]
  have h1 : ∀ t : ℤ, ∑ w ∈ Finset.range (2 ^ N), (if ((2 ^ N * u + w : ℕ) : ℤ) = t then 1 else 0) ≤ 1 := by
    intro t
    rw [Finset.sum_boole]
    refine Finset.card_le_one.2 fun x hx y hy => ?_
    simp only [Finset.mem_filter] at hx hy
    have := hx.2.trans hy.2.symm
    push_cast at this
    omega
  have := h1 (a - 1); have := h1 a
  omega

theorem reach_succ_le (N : ℕ) : ∀ k u, reach A k u (N + 1) ≤ 2 * undecCount A k u N := by
  induction N with
  | zero =>
    intro k u
    simp only [reach, undecCount, pow_zero, Finset.range_one, Finset.sum_singleton, one_mul, add_zero]
    split_ifs <;> simp
  | succ N ih =>
    intro k u
    rw [reach]
    split_ifs
    · rw [← undecCount_succ]
      have := ih (k + 1) (2 * u); have := ih (k + 1) (2 * u + 1)
      omega
    · exact Nat.zero_le _

theorem reach_le_four (k u N : ℕ) : reach A k u N ≤ 4 := by
  rcases N with _ | N
  · simp [reach]
  · have := reach_succ_le A N k u; have := undecCount_le_two A k u N; omega

theorem tsum_apD (k u : ℕ) (F : (ℕ × ℕ) ⊕ Bool → ℝ≥0∞) :
    ∑' z, apD A c (k, u) z * F z =
      if (u : ℤ) + 2 ≤ A k then F (.inr true)
      else if A k + 1 ≤ (u : ℤ) then F (.inr false)
      else 2⁻¹ * F (.inl (k + 1, 2 * u)) + 2⁻¹ * F (.inl (k + 1, 2 * u + 1)) := by
  simp only [apD, approxBody]
  rw [tsum_dist_bind_mul, tsum_unit, dist_work, one_mul]
  split_ifs
  · exact tsum_dist_pure_mul _ _
  · exact tsum_dist_pure_mul _ _
  · rw [tsum_dist_bind_mul, tsum_bool, dist_coin, dist_coin, tsum_dist_pure_mul, tsum_dist_pure_mul]
    simp only [Bool.toNat_false, Bool.toNat_true, add_zero]

theorem undec_iff (k u : ℕ) : Undec A k u ↔ ¬ ((u : ℤ) + 2 ≤ A k) ∧ ¬ (A k + 1 ≤ (u : ℤ)) := Iff.rfl

/-- The probability of still running after `N` rounds is at most `2^{−N} · reach`. -/
theorem runAux_apD_le (N : ℕ) : ∀ k u, runAux (apD A c) N (k, u) ≤ (2⁻¹ : ℝ≥0∞) ^ N * reach A k u N := by
  induction N with
  | zero => intro k u; simp [runAux, reach]
  | succ N ih =>
    intro k u
    rw [runAux, tsum_apD]
    split_ifs with h1 h2
    · simp
    · simp
    · have hU : Undec A k u := ⟨h1, h2⟩
      simp only [Sum.elim_inl, reach, if_pos hU]
      calc 2⁻¹ * runAux (apD A c) N (k + 1, 2 * u) + 2⁻¹ * runAux (apD A c) N (k + 1, 2 * u + 1)
          ≤ 2⁻¹ * ((2⁻¹ : ℝ≥0∞) ^ N * reach A (k + 1) (2 * u) N) +
            2⁻¹ * ((2⁻¹ : ℝ≥0∞) ^ N * reach A (k + 1) (2 * u + 1) N) := by gcongr <;> exact ih _ _
        _ = (2⁻¹ : ℝ≥0∞) ^ (N + 1) * ((reach A (k + 1) (2 * u) N + reach A (k + 1) (2 * u + 1) N : ℕ) : ℝ≥0∞) := by
            push_cast; ring

/-- The comparison stops almost surely. -/
theorem apD_terminates (s : ℕ × ℕ) : ⨅ N, runAux (apD A c) N s = 0 := by
  refine iInf_runAux_eq_zero (apD A c) 3 ((2⁻¹ : ℝ≥0∞) ^ 3 * 4) ?_ (fun s => ?_) s
  · have : (2⁻¹ : ℝ≥0∞) ^ 3 * 4 = 2⁻¹ := by
      rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, mul_assoc,
        ← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow, mul_one]
    rw [this]; exact ENNReal.inv_lt_one.2 (by norm_num)
  · obtain ⟨k, u⟩ := s
    refine (runAux_apD_le A c 3 k u).trans ?_
    gcongr
    exact_mod_cast reach_le_four A k u 3

/-- Clamping to `[0, 1]`. -/
noncomputable def cl (y : ℝ) : ℝ := max 0 (min 1 y)

theorem cl_nonneg (y : ℝ) : 0 ≤ cl y := le_max_left _ _
theorem cl_le_one (y : ℝ) : cl y ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cl_of_nonpos {y : ℝ} (h : y ≤ 0) : cl y = 0 := by
  unfold cl; exact max_eq_left ((min_le_right _ _).trans h)
theorem cl_of_one_le {y : ℝ} (h : 1 ≤ y) : cl y = 1 := by
  unfold cl; rw [min_eq_left h]; exact max_eq_right zero_le_one
theorem cl_of_mem {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : cl y = y := by
  unfold cl; rw [min_eq_right h1]; exact max_eq_right h0

theorem cl_half (y : ℝ) : cl (2 * y) + cl (2 * y - 1) = 2 * cl y := by
  rcases le_total y 0 with h | h
  · rw [cl_of_nonpos (by linarith), cl_of_nonpos (by linarith), cl_of_nonpos h]; ring
  rcases le_total y (1 / 2) with h' | h'
  · rw [cl_of_mem (by linarith) (by linarith), cl_of_nonpos (by linarith), cl_of_mem h (by linarith)]; ring
  rcases le_total y 1 with h'' | h''
  · rw [cl_of_one_le (by linarith), cl_of_mem (by linarith) (by linarith), cl_of_mem h h'']; ring
  · rw [cl_of_one_le (by linarith), cl_of_one_le (by linarith), cl_of_one_le h'']; ring

/-- The law from a prefix: `P(true) = clamp(2^k x − u)`. -/
noncomputable def apV (x : ℝ) (s : ℕ × ℕ) (b : Bool) : ℝ≥0∞ :=
  if b then ENNReal.ofReal (cl (2 ^ s.1 * x - s.2)) else ENNReal.ofReal (1 - cl (2 ^ s.1 * x - s.2))

theorem half_ofReal_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2⁻¹ * ENNReal.ofReal a + 2⁻¹ * ENNReal.ofReal b = ENNReal.ofReal ((a + b) / 2) := by
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

theorem apV_harmonic (x : ℝ) (hA : ∀ k, |(A k : ℝ) - 2 ^ k * x| ≤ 1) (s : ℕ × ℕ) (b : Bool) :
    stepOp (apD A c) (apV x) s b = apV x s b := by
  classical
  obtain ⟨k, u⟩ := s
  have hk := abs_le.1 (hA k)
  unfold stepOp
  rw [tsum_apD]
  split_ifs with h1 h2
  · -- `U < x`: the clamp is `1`
    have h1' : ((u : ℤ) + 2 : ℝ) ≤ (A k : ℝ) := by exact_mod_cast h1
    have hc : cl (2 ^ k * x - u) = 1 := cl_of_one_le (by push_cast at h1'; linarith)
    simp only [Sum.elim_inr, apV, hc]
    cases b <;> simp
  · have h2' : ((A k : ℤ) + 1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast h2
    have hc : cl (2 ^ k * x - u) = 0 := cl_of_nonpos (by push_cast at h2'; linarith)
    simp only [Sum.elim_inr, apV, hc]
    cases b <;> simp
  · simp only [Sum.elim_inl, apV]
    have e1 : (2 : ℝ) ^ (k + 1) * x - ((2 * u : ℕ) : ℝ) = 2 * (2 ^ k * x - u) := by push_cast; ring
    have e2 : (2 : ℝ) ^ (k + 1) * x - ((2 * u + 1 : ℕ) : ℝ) = 2 * (2 ^ k * x - u) - 1 := by push_cast; ring
    have hh := cl_half (2 ^ k * x - u)
    have a0 := cl_nonneg (2 * (2 ^ k * x - u)); have a1 := cl_le_one (2 * (2 ^ k * x - u))
    have b0 := cl_nonneg (2 * (2 ^ k * x - u) - 1); have b1 := cl_le_one (2 * (2 ^ k * x - u) - 1)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, e1, e2]
      rw [half_ofReal_add _ _ (by linarith) (by linarith)]
      congr 1; linarith
    · simp only [↓reduceIte, e1, e2]
      rw [half_ofReal_add _ _ a0 b0]
      congr 1; linarith

/-- **The law of the approximation coin**: Bernoulli(clamp x). -/
theorem approxCoin_dist (x : ℝ) (hA : ∀ k, |(A k : ℝ) - 2 ^ k * x| ≤ 1) (b : Bool) :
    (approxCoin A c).dist b = apV x (0, 0) b := by
  rw [approxCoin, dist_iter]
  have hle : ∀ s b, apV x s b ≤ 1 := by
    intro s b
    cases b <;> simp only [apV, Bool.false_eq_true, ↓reduceIte] <;>
      exact ENNReal.ofReal_le_one.2 (by linarith [cl_nonneg (2 ^ s.1 * x - s.2), cl_le_one (2 ^ s.1 * x - s.2)])
  exact le_antisymm
    (iterLim_le_of_super _ (apV x) (fun s b => (apV_harmonic A c x hA s b).le) _ b)
    (le_iterLim_of_sub _ (apV x) 1 ENNReal.one_ne_top hle (fun s b => (apV_harmonic A c x hA s b).ge) _
      (apD_terminates A c _) b)

/-- The approximation coin has the law of `realCoin x c`. -/
theorem approxCoin_dist_eq (x : ℝ) (hA : ∀ k, |(A k : ℝ) - 2 ^ k * x| ≤ 1) (b : Bool) :
    (approxCoin A c).dist b = (realCoin x c).dist b := by
  rw [approxCoin_dist A c x hA b]
  simp only [apV, pow_zero, one_mul, Nat.cast_zero, sub_zero]
  by_cases h0 : x ≤ 0
  · have hc : cl x = 0 := cl_of_nonpos h0
    rw [realCoin, dist_bind_work, realCoin0, if_pos h0, hc, dist_pure]
    cases b <;> simp
  by_cases h1 : 1 ≤ x
  · have hc : cl x = 1 := cl_of_one_le h1
    rw [realCoin, dist_bind_work, realCoin0, if_neg h0, if_pos h1, hc, dist_pure]
    cases b <;> simp
  push Not at h0 h1
  have hc : cl x = x := cl_of_mem h0.le h1.le
  have hr := realCoin_dist x h0.le h1.le c
  rw [hc]
  cases b
  · exact hr.2.symm
  · exact hr.1.symm

/-! #### Cost -/

theorem approxBody_cost_le (e : ℕ) (s : ℕ × ℕ) :
    (approxBody A c s).cost e ≤ ((c * (c + s.1 + 1) ^ e + 1 : ℕ) : ℝ≥0∞) := by
  rw [approxBody, cost_bind_work]
  push_cast
  gcongr
  split_ifs
  · rw [cost_pure]; exact zero_le
  · rw [cost_pure]; exact zero_le
  · rw [cost_bind, cost_coin, tsum_bool]; simp [cost_pure]

/-- The potential: expected cost from `(k, u)`, bounded through `reach`. -/
noncomputable def apPhi (e : ℕ) (s : ℕ × ℕ) : ℝ≥0∞ :=
  ∑' N, (2⁻¹ : ℝ≥0∞) ^ N * (reach A s.1 s.2 N : ℝ≥0∞) * ((c * (c + (s.1 + N) + 1) ^ e + 1 : ℕ) : ℝ≥0∞)

theorem apPhi_super (e : ℕ) (s : ℕ × ℕ) :
    costOp (apD A c) (fun s => (approxBody A c s).cost e) (apPhi A c e) s ≤ apPhi A c e s := by
  obtain ⟨k, u⟩ := s
  have h0 : ((c * (c + k + 1) ^ e + 1 : ℕ) : ℝ≥0∞) ≤ apPhi A c e (k, u) := by
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 0)
    simp [reach]
  unfold costOp
  rw [tsum_apD]
  split_ifs with h1 h2
  · simp only [Sum.elim_inr, add_zero]; exact (approxBody_cost_le A c e _).trans h0
  · simp only [Sum.elim_inr, add_zero]; exact (approxBody_cost_le A c e _).trans h0
  · have hU : Undec A k u := ⟨h1, h2⟩
    simp only [Sum.elim_inl]
    have hsplit := tsum_eq_zero_add' (f := fun N => (2⁻¹ : ℝ≥0∞) ^ N * (reach A k u N : ℝ≥0∞) *
      ((c * (c + (k + N) + 1) ^ e + 1 : ℕ) : ℝ≥0∞)) CompleteLattice.summable
    rw [show apPhi A c e (k, u) = _ from hsplit]
    refine add_le_add (α := ℝ≥0∞) ?_ ?_
    · exact (approxBody_cost_le A c e (k, u)).trans (le_of_eq (by simp [reach]))
    unfold apPhi
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine le_of_eq (tsum_congr fun N => ?_)
    simp only [reach, if_pos hU]
    rw [show k + 1 + N = k + (N + 1) by ring]
    push_cast; ring

/-- **The cost of the approximation coin**, whatever the approximations: within `8 Σ_j 2^{−j} (j + 1)^e` of the
first round's declared work. -/
theorem approxCoin_cost_le (e : ℕ) :
    (approxCoin A c).cost e ≤
      8 * (∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j * (((j + 1 : ℕ) : ℝ≥0∞) ^ e)) * ((c * (c + 1) ^ e : ℕ) + 1) := by
  rw [approxCoin, cost_iter]
  refine (iterCost_le_of_super (apD A c) _ (apPhi A c e) (apPhi_super A c e) _).trans ?_
  unfold apPhi
  set S := ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j * (((j + 1 : ℕ) : ℝ≥0∞) ^ e)
  have hC : ∀ N, c * (c + (0 + N) + 1) ^ e + 1 ≤ (c + 1) ^ (e + 1) * (N + 1) ^ e := by
    intro N
    have h1 : c + (0 + N) + 1 ≤ (c + 1) * (N + 1) := by nlinarith
    have h2 : (c + (0 + N) + 1) ^ e ≤ (c + 1) ^ e * (N + 1) ^ e := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left h1 e
    have h3 : 1 ≤ (c + 1) ^ e * (N + 1) ^ e := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc c * (c + (0 + N) + 1) ^ e + 1 ≤ c * ((c + 1) ^ e * (N + 1) ^ e) + (c + 1) ^ e * (N + 1) ^ e := by gcongr
      _ = (c + 1) ^ (e + 1) * (N + 1) ^ e := by ring
  have hc2 : (c + 1) ^ (e + 1) ≤ 2 * (c * (c + 1) ^ e + 1) := by
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · rw [pow_succ]; nlinarith [Nat.one_le_pow e (c + 1) (by omega)]
  calc ∑' N, (2⁻¹ : ℝ≥0∞) ^ N * (reach A (0, 0).1 (0, 0).2 N : ℝ≥0∞) *
        ((c * (c + ((0, 0).1 + N) + 1) ^ e + 1 : ℕ) : ℝ≥0∞)
      ≤ ∑' N : ℕ, (2⁻¹ : ℝ≥0∞) ^ N * 4 * (((c + 1) ^ (e + 1) * (N + 1) ^ e : ℕ) : ℝ≥0∞) := by
        refine ENNReal.tsum_le_tsum fun N => ?_
        gcongr
        · exact_mod_cast reach_le_four A _ _ N
        · exact_mod_cast hC N
    _ = 4 * (((c + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) * S := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun N => ?_
        push_cast; ring
    _ ≤ 4 * ((2 * (c * (c + 1) ^ e + 1) : ℕ) : ℝ≥0∞) * S := by gcongr
    _ = 8 * S * ((c * (c + 1) ^ e : ℕ) + 1) := by push_cast; ring

/-- The approximation coin costs within a constant of `realCoin x c`. -/
theorem approxCoin_cost_le_realCoin (e : ℕ) (x : ℝ) :
    (approxCoin A c).cost e ≤
      8 * (∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j * (((j + 1 : ℕ) : ℝ≥0∞) ^ e)) * ((realCoin x c).cost e + 1) :=
  (approxCoin_cost_le A c e).trans (by gcongr; exact realCoin_cost_ge e x c)

end Approx

end Rand

end RegularSampling
