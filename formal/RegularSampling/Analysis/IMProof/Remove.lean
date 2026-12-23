/-
  [IM] §6: the hypotheses of Theorem 1.2 pass from `(G, y)` to `G − uw` with degrees `y` and `y − e_u − e_w`
  (`core_remove`).
  * `G − uw`: neighbourhoods, degrees, near-completeness, and the shifts `δ' = δ − λ_uw (e_u + e_w)`,
    `δ'' = δ + (1 − λ_uw)(e_u + e_w)`.
  * Under `IMCore 2`, `lambdarange` holds for `m ≥ m₀`; so `2 ≤ y_u ≤ g_u − 1`, and `Λ` moves by at most `8/m²`.
-/
import RegularSampling.Analysis.IMProof.Core
import RegularSampling.Analysis.IMProof.Elementary
import RegularSampling.Analysis.EdgeCount

namespace RegularSampling.IM

namespace MainAux

open Finset

variable {m : ℕ}

/-! ### The graph `G − uw` -/

theorem remove_adj_iff' (G : Host m) (u w j k : Fin m) :
    (G.remove u w).adj j k = true ↔ G.adj j k = true ∧ ¬((j = u ∧ k = w) ∨ (j = w ∧ k = u)) := by
  simp only [Host.remove, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]

theorem filter_remove' (G : Host m) {u w : Fin m} (huw : u ≠ w) (j : Fin m) :
    (univ.filter fun k => (G.remove u w).adj j k = true) =
      if j = u then (univ.filter fun k => G.adj j k = true).erase w
      else if j = w then (univ.filter fun k => G.adj j k = true).erase u
      else univ.filter fun k => G.adj j k = true := by
  ext k
  simp only [mem_filter, mem_univ, true_and, remove_adj_iff']
  by_cases hju : j = u
  · subst hju; simp [mem_erase, huw, and_comm]
  · by_cases hjw : j = w
    · subst hjw; simp [mem_erase, hju, and_comm]
    · simp [hju, hjw]

theorem mem_nbr (G : Host m) {u w : Fin m} (hG : G.adj u w = true) :
    w ∈ univ.filter (fun k => G.adj u k = true) ∧ u ∈ univ.filter (fun k => G.adj w k = true) := by
  simp [hG, G.symm w u]

theorem hostDeg_remove' (G : Host m) {u w : Fin m} (huw : u ≠ w) (hG : G.adj u w = true) (j : Fin m) :
    (hostDeg (G.remove u w) j : ℝ) = hostDeg G j - (if j = u ∨ j = w then 1 else 0) := by
  unfold hostDeg
  rw [filter_remove' G huw j]
  obtain ⟨h1, h2⟩ := mem_nbr G hG
  by_cases hju : j = u
  · subst hju; simp [card_erase_of_mem h1, Nat.cast_sub (card_pos.2 ⟨w, h1⟩)]
  · by_cases hjw : j = w
    · subst hjw; simp [hju, card_erase_of_mem h2, Nat.cast_sub (card_pos.2 ⟨u, h2⟩)]
    · simp [hju, hjw]

theorem nbr_sum_remove (G : Host m) {u w : Fin m} (huw : u ≠ w) (hG : G.adj u w = true) (f : Fin m → ℝ) (j : Fin m) :
    ∑ k ∈ univ.filter (fun k => (G.remove u w).adj j k = true), f k =
      ∑ k ∈ univ.filter (fun k => G.adj j k = true), f k - (if j = u then f w else 0) - (if j = w then f u else 0) := by
  rw [filter_remove' G huw j]
  obtain ⟨h1, h2⟩ := mem_nbr G hG
  by_cases hju : j = u
  · subst hju; simp [huw, sum_erase_eq_sub h1]
  · by_cases hjw : j = w
    · subst hjw; simp [hju, sum_erase_eq_sub h2]
    · simp [hju, hjw]

theorem lam_symm' (β : Fin m → ℝ) (j k : Fin m) : lam β j k = lam β k j := by
  unfold lam; rw [add_comm]

theorem delta_remove_y (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) {u w : Fin m} (huw : u ≠ w)
    (hG : G.adj u w = true) (j : Fin m) :
    delta (G.remove u w) y β j = delta G y β j - (if j = u ∨ j = w then lam β u w else 0) := by
  unfold delta
  rw [nbr_sum_remove G huw hG (lam β j) j]
  by_cases hju : j = u
  · subst hju; simp [huw]; ring
  · by_cases hjw : j = w
    · subst hjw; simp [hju, lam_symm' β j u]; ring
    · simp [hju, hjw]

theorem delta_remove_y'' (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) {u w : Fin m} (huw : u ≠ w)
    (hG : G.adj u w = true) (hu : 1 ≤ y u) (hw : 1 ≤ y w) (j : Fin m) :
    delta (G.remove u w) (SwapAux.remSeq y u w) β j =
      delta G y β j + (if j = u ∨ j = w then 1 - lam β u w else 0) := by
  have h := delta_remove_y G y β huw hG j
  unfold delta at h ⊢
  unfold SwapAux.remSeq
  by_cases hj : j = u ∨ j = w
  · have hy : 1 ≤ y j := by rcases hj with rfl | rfl <;> assumption
    simp only [hj, ite_true] at h ⊢
    rw [Nat.cast_sub hy]; push_cast; linarith
  · simp only [hj, ite_false] at h ⊢; linarith

theorem nearComplete_remove' (G : Host m) {u w : Fin m} (hG1 : G.IsNearComplete 1) :
    (G.remove u w).IsNearComplete 2 := by
  unfold Host.IsNearComplete at *
  set M := univ.filter fun p : Fin m × Fin m => p.1 < p.2 ∧ G.adj p.1 p.2 = false
  have hsub : (univ.filter fun p : Fin m × Fin m => p.1 < p.2 ∧ (G.remove u w).adj p.1 p.2 = false) ⊆
      insert (u, w) (insert (w, u) M) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨hlt, hadj⟩ := hp
    by_cases h : G.adj p.1 p.2 = true
    · have : (p.1 = u ∧ p.2 = w) ∨ (p.1 = w ∧ p.2 = u) := by
        by_contra hc
        have := (remove_adj_iff' G u w p.1 p.2).2 ⟨h, hc⟩
        rw [hadj] at this; exact Bool.false_ne_true this
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_insert.2 (Or.inl (Prod.ext h1 h2))
      · exact mem_insert.2 (Or.inr (mem_insert.2 (Or.inl (Prod.ext h1 h2))))
    · simp only [Bool.not_eq_true] at h
      exact mem_insert.2 (Or.inr (mem_insert.2 (Or.inr (by simp [M, hlt, h]))))
  -- at most one of (u, w), (w, u) has p.1 < p.2
  have hsub2 : (univ.filter fun p : Fin m × Fin m => p.1 < p.2 ∧ (G.remove u w).adj p.1 p.2 = false) ⊆
      insert (if u < w then (u, w) else (w, u)) M := by
    intro p hp
    have hlt : p.1 < p.2 := (mem_filter.1 hp).2.1
    rcases mem_insert.1 (hsub hp) with h | h
    · subst h; simp [hlt]
    · rcases mem_insert.1 h with h | h
      · subst h; simp at hlt; simp [not_lt.2 hlt.le]
      · exact mem_insert_of_mem h
  calc _ ≤ (insert (if u < w then (u, w) else (w, u)) M).card := card_le_card hsub2
    _ ≤ M.card + 1 := card_insert_le _ _
    _ ≤ 2 := by omega

/-- In `K_m` minus at most two edges every vertex has degree at least `m − 3`. -/
theorem hostDeg_ge (G : Host m) (hG : G.IsNearComplete 2) (j : Fin m) : m ≤ hostDeg G j + 3 := by
  set M := univ.filter fun p : Fin m × Fin m => p.1 < p.2 ∧ G.adj p.1 p.2 = false
  have hM : M.card ≤ 2 := hG
  have hsub : (univ.filter fun k => G.adj j k = false) ⊆
      insert j (M.image fun p => if p.1 = j then p.2 else p.1) := by
    intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk
    by_cases hkj : k = j
    · exact mem_insert.2 (Or.inl hkj)
    · refine mem_insert_of_mem (mem_image.2 ?_)
      rcases lt_or_gt_of_ne hkj with h | h
      · exact ⟨(k, j), by simp [M, h, G.symm k j, hk], by simp [hkj]⟩
      · exact ⟨(j, k), by simp [M, h, hk], by simp⟩
  have h1 : (univ.filter fun k => G.adj j k = false).card ≤ 3 := by
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (M.image fun p => if p.1 = j then p.2 else p.1).card + 1 := card_insert_le _ _
      _ ≤ M.card + 1 := by gcongr; exact card_image_le
      _ ≤ 3 := by omega
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun k => G.adj j k = true)
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h2
  unfold hostDeg
  omega

/-! ### `lambdarange` under `IMCore` -/

theorem density_nonneg (G : Host m) (y : Fin m → ℕ) : 0 ≤ density G y := by
  unfold density; positivity

theorem density_le_one (G : Host m) (y : Fin m → ℕ) (h : ∀ j, y j ≤ hostDeg G j) : density G y ≤ 1 := by
  unfold density
  exact div_le_one_of_le₀ (sum_le_sum fun j _ => by exact_mod_cast h j) (by positivity)

theorem bigLambda_le_density (G : Host m) (y : Fin m → ℕ) (h : ∀ j, y j ≤ hostDeg G j) :
    bigLambda G y ≤ density G y ∧ bigLambda G y ≤ 1 - density G y := by
  have h0 := density_nonneg G y
  have h1 := density_le_one G y h
  unfold bigLambda
  constructor <;> nlinarith

theorem rpow_sub_one_eq {σ : ℝ} {m : ℕ} (hm : 0 < m) : (m : ℝ) ^ (σ - 1) = (m : ℝ) ^ σ / m :=
  Real.rpow_sub_one (by exact_mod_cast hm.ne') σ

theorem sum_hostDeg_ge (G : Host m) (hG : G.IsNearComplete 2) : (m : ℝ) * ((m : ℝ) - 3) ≤ ∑ j, (hostDeg G j : ℝ) := by
  have h : ∀ j, (m : ℝ) - 3 ≤ hostDeg G j := fun j => by
    have := hostDeg_ge G hG j
    have : (m : ℝ) ≤ hostDeg G j + 3 := by exact_mod_cast this
    linarith
  calc (m : ℝ) * ((m : ℝ) - 3) = ∑ _j : Fin m, ((m : ℝ) - 3) := by simp [mul_sub]
    _ ≤ _ := sum_le_sum fun j _ => h j

/-- **`lambdarange` under `IMCore 2`** for `m ≥ m₀`: `e^{−3C} λ ≤ λ_jk ≤ e^{3C} λ` and
`e^{−3C} (1 − λ) ≤ 1 − λ_jk ≤ e^{3C} (1 − λ)`. -/
theorem lam_bounds (a b σ B C : ℝ) (hσ0 : 0 < σ) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β → ∀ j k,
      Real.exp (-(3 * C)) * density G y ≤ lam β j k ∧ lam β j k ≤ Real.exp (3 * C) * density G y ∧
        Real.exp (-(3 * C)) * (1 - density G y) ≤ 1 - lam β j k ∧
          1 - lam β j k ≤ Real.exp (3 * C) * (1 - density G y) := by
  have hc : 0 < 1 - Real.exp (-C) := by
    have : Real.exp (-C) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  obtain ⟨m₁, hm₁⟩ := exists_rpow_ge hσ0 (2 * b / ((1 - Real.exp (-C)) * B))
  refine ⟨max m₁ 6, fun m hm G y β hcore j k => ?_⟩
  have hm6 : 6 ≤ m := le_of_max_le_right hm
  have hmR : (6 : ℝ) ≤ m := by exact_mod_cast hm6
  have hmpos : (0 : ℝ) < m := by linarith
  have hb : 0 ≤ b := le_trans (sum_nonneg fun j _ => abs_nonneg _) hcore.delta_one
  have hsum := sum_hostDeg_ge G hcore.host
  rw [ElemAux.sum_hostDeg] at hsum
  have hE2 : (m : ℝ) ^ 2 / 2 ≤ 2 * (FourierAux.edges G).card := by nlinarith
  have hEpos : (0 : ℝ) < (FourierAux.edges G).card := by nlinarith
  have hE : (FourierAux.edges G).Nonempty := by
    rw [← card_pos]; exact_mod_cast hEpos
  obtain ⟨hΛl, hΛu⟩ := bigLambda_le_density G y hcore.le_host
  have hΛ := hcore.lam
  rw [rpow_sub_one_eq (by omega : 0 < m)] at hΛ
  have hmσ := hm₁ m (le_of_max_le_left hm)
  -- the edge average is within `ε₀ = 2b/m²` of `λ`
  set ε₀ := 2 * b / (m : ℝ) ^ 2
  have havg : |(∑ p ∈ FourierAux.edges G, lam β p.1 p.2) / (FourierAux.edges G).card - density G y| ≤ ε₀ := by
    rw [ElemAux.edge_average G y β hE, add_sub_cancel_left, abs_div,
      abs_of_pos (by linarith : (0 : ℝ) < 2 * (FourierAux.edges G).card)]
    have h1 : |∑ j, delta G y β j| ≤ b := (abs_sum_le_sum_abs _ _).trans hcore.delta_one
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have h2 : |∑ j, delta G y β j| * (m : ℝ) ^ 2 ≤ b * (m : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : b * (m : ℝ) ^ 2 ≤ b * (4 * (FourierAux.edges G).card) :=
      mul_le_mul_of_nonneg_left (by linarith) hb
    linarith
  have hkey : ε₀ ≤ (1 - Real.exp (-C)) * bigLambda G y := by
    have hcB : 0 < (1 - Real.exp (-C)) * B := mul_pos hc hB
    have h1 : 2 * b ≤ (1 - Real.exp (-C)) * B * (m : ℝ) ^ σ := by
      have := mul_le_mul_of_nonneg_left hmσ hcB.le
      rwa [mul_div_cancel₀ _ hcB.ne'] at this
    have h2 : (1 - Real.exp (-C)) * (B * ((m : ℝ) ^ σ / m)) ≤ (1 - Real.exp (-C)) * bigLambda G y :=
      mul_le_mul_of_nonneg_left hΛ hc.le
    have h3 : 2 * b / m ≤ (1 - Real.exp (-C)) * (B * ((m : ℝ) ^ σ / m)) := by
      rw [show (1 - Real.exp (-C)) * (B * ((m : ℝ) ^ σ / m)) = (1 - Real.exp (-C)) * B * (m : ℝ) ^ σ / m by ring]
      exact div_le_div_of_nonneg_right h1 hmpos.le
    have h4 : ε₀ ≤ 2 * b / m := by
      simp only [ε₀]
      rw [div_le_div_iff₀ (by positivity) hmpos]
      have : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by linarith)
    linarith
  have hε : ε₀ ≤ (1 - Real.exp (-C)) * density G y := hkey.trans (mul_le_mul_of_nonneg_left hΛl hc.le)
  have hε' : ε₀ ≤ (1 - Real.exp (-C)) * (1 - density G y) := hkey.trans (mul_le_mul_of_nonneg_left hΛu hc.le)
  exact ElemAux.lambdarange G y β hC.le hcore.spread hE (density_nonneg G y)
    (density_le_one G y hcore.le_host) havg hε hε' j k

/-- For `m ≥ m₀`, every degree satisfies `2 ≤ y_v` and `y_v + 2 ≤ g_v`. -/
theorem deg_bounds (a b σ B C : ℝ) (hσ0 : 0 < σ) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β → ∀ v,
      2 ≤ y v ∧ y v + 2 ≤ hostDeg G v := by
  obtain ⟨m₁, hlb⟩ := lam_bounds a b σ B C hσ0 hB hC
  obtain ⟨m₂, hm₂⟩ := exists_rpow_ge hσ0 (2 * (a + 2) * Real.exp (3 * C) / B)
  refine ⟨max (max m₁ m₂) 6, fun m hm G y β hcore v => ?_⟩
  have hm1 : m₁ ≤ m := by omega
  have hm2 : m₂ ≤ m := by omega
  have hm6 : 6 ≤ m := by omega
  have hmR : (6 : ℝ) ≤ m := by exact_mod_cast hm6
  have hmpos : (0 : ℝ) < m := by linarith
  have ha : 0 ≤ a := (abs_nonneg _).trans (hcore.delta_inf v)
  set N := univ.filter (fun k => G.adj v k = true) with hNdef
  have hcard : (m : ℝ) - 3 ≤ N.card := by
    have := hostDeg_ge G hcore.host v
    have : (m : ℝ) ≤ N.card + 3 := by exact_mod_cast this
    linarith
  have hg : (hostDeg G v : ℝ) = N.card := rfl
  have hy : (y v : ℝ) = ∑ k ∈ N, lam β v k - delta G y β v := by unfold delta; ring
  have hgy : (hostDeg G v : ℝ) - y v = ∑ k ∈ N, (1 - lam β v k) + delta G y β v := by
    rw [hy, hg, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]; ring
  have hδ := hcore.delta_inf v
  obtain ⟨hΛl, hΛu⟩ := bigLambda_le_density G y hcore.le_host
  have hΛ := hcore.lam
  rw [rpow_sub_one_eq (by omega : 0 < m)] at hΛ
  have he := Real.exp_pos (-(3 * C))
  have hΛ0 : 0 ≤ bigLambda G y := le_trans (by positivity) hΛ
  have hd0 := density_nonneg G y
  have hd1 : 0 ≤ 1 - density G y := by linarith [density_le_one G y hcore.le_host]
  -- `(m − 3) e^{−3C} Λ ≥ a + 2`
  have hbig : a + 2 ≤ ((m : ℝ) - 3) * (Real.exp (-(3 * C)) * bigLambda G y) := by
    have h1 : 2 * (a + 2) ≤ Real.exp (-(3 * C)) * B * (m : ℝ) ^ σ := by
      have := mul_le_mul_of_nonneg_left (hm₂ m hm2) (mul_pos he hB).le
      have e : Real.exp (-(3 * C)) * B * (2 * (a + 2) * Real.exp (3 * C) / B) = 2 * (a + 2) := by
        rw [Real.exp_neg]; field_simp
      linarith
    have h2 : Real.exp (-(3 * C)) * (B * ((m : ℝ) ^ σ / m)) ≤ Real.exp (-(3 * C)) * bigLambda G y :=
      mul_le_mul_of_nonneg_left hΛ he.le
    have h3 : ((m : ℝ) - 3) * (Real.exp (-(3 * C)) * (B * ((m : ℝ) ^ σ / m))) =
        ((m : ℝ) - 3) / m * (Real.exp (-(3 * C)) * B * (m : ℝ) ^ σ) := by ring
    have h4 : (1 : ℝ) / 2 ≤ ((m : ℝ) - 3) / m := by rw [div_le_div_iff₀ (by norm_num) hmpos]; linarith
    have h5 : a + 2 ≤ ((m : ℝ) - 3) / m * (Real.exp (-(3 * C)) * B * (m : ℝ) ^ σ) := by
      nlinarith
    calc a + 2 ≤ _ := h5
      _ = _ := h3.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by linarith)
  have hl : ((m : ℝ) - 3) * (Real.exp (-(3 * C)) * bigLambda G y) ≤ ∑ k ∈ N, lam β v k := by
    have h1 : (N.card : ℝ) * (Real.exp (-(3 * C)) * density G y) ≤ ∑ k ∈ N, lam β v k := by
      have := card_nsmul_le_sum N (lam β v) (Real.exp (-(3 * C)) * density G y)
        (fun k _ => (hlb m hm1 G y β hcore v k).1)
      rwa [nsmul_eq_mul] at this
    have h2 : ((m : ℝ) - 3) * (Real.exp (-(3 * C)) * bigLambda G y) ≤
        (N.card : ℝ) * (Real.exp (-(3 * C)) * density G y) :=
      mul_le_mul hcard (mul_le_mul_of_nonneg_left hΛl he.le) (mul_nonneg he.le hΛ0) (by positivity)
    linarith
  have hl' : ((m : ℝ) - 3) * (Real.exp (-(3 * C)) * bigLambda G y) ≤ ∑ k ∈ N, (1 - lam β v k) := by
    have h1 : (N.card : ℝ) * (Real.exp (-(3 * C)) * (1 - density G y)) ≤ ∑ k ∈ N, (1 - lam β v k) := by
      have := card_nsmul_le_sum N (fun k => 1 - lam β v k) (Real.exp (-(3 * C)) * (1 - density G y))
        (fun k _ => (hlb m hm1 G y β hcore v k).2.2.1)
      rwa [nsmul_eq_mul] at this
    have h2 : ((m : ℝ) - 3) * (Real.exp (-(3 * C)) * bigLambda G y) ≤
        (N.card : ℝ) * (Real.exp (-(3 * C)) * (1 - density G y)) :=
      mul_le_mul hcard (mul_le_mul_of_nonneg_left hΛu he.le) (mul_nonneg he.le hΛ0) (by positivity)
    linarith
  have hδ' := abs_le.1 hδ
  constructor
  · have : (2 : ℝ) ≤ y v := by linarith
    exact_mod_cast this
  · have : (y v : ℝ) + 2 ≤ hostDeg G v := by linarith
    exact_mod_cast this

/-- `x ↦ x(1 − x)` is 1-Lipschitz on `[0, 1]`. -/
theorem quad_lip {x x' : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (h0' : 0 ≤ x') (h1' : x' ≤ 1) :
    x * (1 - x) - |x' - x| ≤ x' * (1 - x') := by
  have e : x' * (1 - x') - x * (1 - x) = (x' - x) * (1 - x - x') := by ring
  have hb : |1 - x - x'| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have : |(x' - x) * (1 - x - x')| ≤ |x' - x| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hb
  have := neg_abs_le ((x' - x) * (1 - x - x'))
  linarith

theorem sum_pair_ind {u w : Fin m} (huw : u ≠ w) (c : ℝ) :
    ∑ j, (if j = u ∨ j = w then c else 0) = 2 * c := by
  have : ∀ j : Fin m, (if j = u ∨ j = w then c else 0) = (if j = u then c else 0) + (if j = w then c else 0) := by
    intro j
    by_cases h1 : j = u
    · subst h1; simp [huw]
    · by_cases h2 : j = w
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp_rw [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]; ring

theorem remSeq_cast (y : Fin m → ℕ) {u w : Fin m} (hu : 1 ≤ y u) (hw : 1 ≤ y w) (j : Fin m) :
    (SwapAux.remSeq y u w j : ℝ) = y j - (if j = u ∨ j = w then 1 else 0) := by
  unfold SwapAux.remSeq
  by_cases hj : j = u ∨ j = w
  · have : 1 ≤ y j := by rcases hj with rfl | rfl <;> assumption
    simp [hj, Nat.cast_sub this]
  · simp [hj]

/-- **[IM] §6, hypotheses for `G − uw`** (proof of the leaf `core_remove`). -/
theorem core_remove_proof (a b σ B C : ℝ) (hσ0 : 0 < σ) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMHyp 1 a b σ B C G y β →
      ∀ u w : Fin m, G.adj u w = true →
        IMCore 2 (a + 1) (b + 2) σ (B / 2) C (G.remove u w) y β ∧
        IMCore 2 (a + 1) (b + 2) σ (B / 2) C (G.remove u w) (SwapAux.remSeq y u w) β ∧
        bigLambda G y / 2 ≤ bigLambda (G.remove u w) y := by
  obtain ⟨m₁, hdb⟩ := deg_bounds a b σ B C hσ0 hB hC
  obtain ⟨m₂, hm₂⟩ := exists_rpow_ge hσ0 (16 / B)
  refine ⟨max (max m₁ m₂) 6, fun m hm G y β hyp u w hG => ?_⟩
  have hm1 : m₁ ≤ m := by omega
  have hm2 : m₂ ≤ m := by omega
  have hm6 : 6 ≤ m := by omega
  have hmR : (6 : ℝ) ≤ m := by exact_mod_cast hm6
  have hmpos : (0 : ℝ) < m := by linarith
  have hcore1 := IMHyp.core hyp
  have hcore : IMCore 2 a b σ B C G y β :=
    { hcore1 with host := le_trans hcore1.host (by norm_num) }
  have huw : u ≠ w := by rintro rfl; rw [G.loopless] at hG; exact Bool.false_ne_true hG
  obtain ⟨hu2, hug⟩ := hdb m hm1 G y β hcore u
  obtain ⟨hw2, hwg⟩ := hdb m hm1 G y β hcore w
  set G' := G.remove u w with hG'
  set y'' := SwapAux.remSeq y u w with hy''
  have hdeg' : ∀ j, (hostDeg G' j : ℝ) = hostDeg G j - (if j = u ∨ j = w then 1 else 0) :=
    hostDeg_remove' G huw hG
  have hlamuw : 0 ≤ lam β u w ∧ lam β u w ≤ 1 := by
    unfold lam logistic
    have := Real.exp_pos (β u + β w)
    exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  -- degrees of `G'`
  have hle : ∀ j, y j ≤ hostDeg G' j := by
    intro j
    have h := hdeg' j
    have : (y j : ℝ) ≤ hostDeg G' j := by
      rw [h]
      by_cases hj : j = u ∨ j = w
      · have : y j + 2 ≤ hostDeg G j := by rcases hj with rfl | rfl <;> assumption
        have : (y j : ℝ) + 2 ≤ hostDeg G j := by exact_mod_cast this
        simp only [hj, ite_true]; linarith
      · simp only [hj, ite_false, sub_zero]; exact_mod_cast hcore.le_host j
    exact_mod_cast this
  have hle'' : ∀ j, y'' j ≤ hostDeg G' j := by
    intro j
    have h := hdeg' j
    have : (y'' j : ℝ) ≤ hostDeg G' j := by
      rw [h, hy'', remSeq_cast y (by omega) (by omega)]
      have := hcore.le_host j
      have : (y j : ℝ) ≤ hostDeg G j := by exact_mod_cast this
      linarith
    exact_mod_cast this
  -- sums
  set S := ∑ j, (y j : ℝ) with hS
  set N := ∑ j, (hostDeg G j : ℝ) with hN
  have hN' : ∑ j, (hostDeg G' j : ℝ) = N - 2 := by
    simp_rw [hdeg', sum_sub_distrib, sum_pair_ind huw]; ring
  have hS'' : ∑ j, (y'' j : ℝ) = S - 2 := by
    simp_rw [hy'', remSeq_cast y (by omega : 1 ≤ y u) (by omega : 1 ≤ y w), sum_sub_distrib, sum_pair_ind huw]
    ring
  have hNm := sum_hostDeg_ge G hcore.host
  have hSN : S ≤ N - 2 := by
    rw [← hN']; exact sum_le_sum fun j _ => by exact_mod_cast hle j
  have hS4 : (4 : ℝ) ≤ S := by
    have h1 : (y u : ℝ) + y w ≤ S := by
      have := sum_le_sum_of_subset_of_nonneg (f := fun j => (y j : ℝ))
        (show ({u, w} : Finset (Fin m)) ⊆ univ from subset_univ _) (fun _ _ _ => by positivity)
      rwa [sum_pair huw] at this
    have : (2 : ℝ) ≤ y u := by exact_mod_cast hu2
    have : (2 : ℝ) ≤ y w := by exact_mod_cast hw2
    linarith
  have hN2 : (m : ℝ) ^ 2 / 4 ≤ N - 2 := by nlinarith
  have hN2pos : 0 < N - 2 := by nlinarith
  have hNpos : 0 < N := by linarith
  have hd : density G y = S / N := rfl
  have hd' : density G' y = S / (N - 2) := by unfold density; rw [hN']
  have hd'' : density G' y'' = (S - 2) / (N - 2) := by unfold density; rw [hN', hS'']
  -- the densities move by at most `2/(N − 2) ≤ 8/m²`
  have hshift1 : |S / (N - 2) - S / N| ≤ 2 / (N - 2) := by
    rw [div_sub_div _ _ hN2pos.ne' hNpos.ne', abs_div, abs_of_pos (mul_pos hN2pos hNpos),
      div_le_div_iff₀ (mul_pos hN2pos hNpos) hN2pos, show S * N - (N - 2) * S = 2 * S by ring,
      abs_of_nonneg (by linarith)]
    nlinarith
  have hshift2 : |(S - 2) / (N - 2) - S / N| ≤ 2 / (N - 2) := by
    rw [div_sub_div _ _ hN2pos.ne' hNpos.ne', abs_div, abs_of_pos (mul_pos hN2pos hNpos),
      div_le_div_iff₀ (mul_pos hN2pos hNpos) hN2pos, show (S - 2) * N - (N - 2) * S = -(2 * (N - S)) by ring,
      abs_neg, abs_of_nonneg (by linarith)]
    nlinarith
  have hΛ := hcore.lam
  rw [rpow_sub_one_eq (by omega : 0 < m)] at hΛ
  have hsmall : 2 / (N - 2) ≤ bigLambda G y / 2 := by
    have h1 : 2 / (N - 2) ≤ 8 / (m : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hN2pos (by positivity)]; nlinarith
    have h2 : 16 ≤ B * (m : ℝ) ^ σ := by
      have := mul_le_mul_of_nonneg_left (hm₂ m hm2) hB.le
      rwa [mul_div_cancel₀ _ hB.ne'] at this
    have h3 : 8 / (m : ℝ) ^ 2 ≤ B * ((m : ℝ) ^ σ / m) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num), show B * ((m : ℝ) ^ σ / m) * (m : ℝ) ^ 2 =
        B * (m : ℝ) ^ σ * m by field_simp]
      nlinarith
    linarith
  have hd0 : 0 ≤ S / N := by positivity
  have hd1 : S / N ≤ 1 := by rw [div_le_one hNpos]; linarith
  have e0 : bigLambda G y = S / N * (1 - S / N) := by unfold bigLambda; rw [hd]
  have hΛ1 : bigLambda G y / 2 ≤ bigLambda G' y := by
    have := quad_lip hd0 hd1 (by positivity : 0 ≤ S / (N - 2)) (by rw [div_le_one hN2pos]; linarith)
    have e2 : bigLambda G' y = S / (N - 2) * (1 - S / (N - 2)) := by unfold bigLambda; rw [hd']
    rw [e2]; rw [e0] at hsmall ⊢; linarith
  have hΛ2 : bigLambda G y / 2 ≤ bigLambda G' y'' := by
    have := quad_lip hd0 hd1 (div_nonneg (by linarith) hN2pos.le : 0 ≤ (S - 2) / (N - 2))
      (by rw [div_le_one hN2pos]; linarith)
    have e2 : bigLambda G' y'' = (S - 2) / (N - 2) * (1 - (S - 2) / (N - 2)) := by unfold bigLambda; rw [hd'']
    rw [e2]; rw [e0] at hsmall ⊢; linarith
  have hlamB : B / 2 * (m : ℝ) ^ (σ - 1) ≤ bigLambda G y / 2 := by
    have := hcore.lam; linarith
  -- deltas
  have hδ' : ∀ j, delta G' y β j = delta G y β j - (if j = u ∨ j = w then lam β u w else 0) :=
    delta_remove_y G y β huw hG
  have hδ'' : ∀ j, delta G' y'' β j = delta G y β j + (if j = u ∨ j = w then 1 - lam β u w else 0) :=
    delta_remove_y'' G y β huw hG (by omega) (by omega)
  have hind : ∀ j, (if j = u ∨ j = w then lam β u w else 0) ≤ 1 ∧ 0 ≤ (if j = u ∨ j = w then lam β u w else 0) :=
    fun j => by split_ifs <;> constructor <;> linarith [hlamuw.1, hlamuw.2]
  have hind' : ∀ j, (if j = u ∨ j = w then 1 - lam β u w else 0) ≤ 1 ∧
      0 ≤ (if j = u ∨ j = w then 1 - lam β u w else 0) :=
    fun j => by split_ifs <;> constructor <;> linarith [hlamuw.1, hlamuw.2]
  refine ⟨⟨hcore.pos, hcore.even, hle, nearComplete_remove' G hyp.host, hcore.spread, fun j => ?_, ?_,
    hlamB.trans hΛ1⟩, ⟨fun j => ?_, ?_, hle'', nearComplete_remove' G hyp.host, hcore.spread, fun j => ?_, ?_,
    hlamB.trans hΛ2⟩, hΛ1⟩
  · rw [hδ']
    have := hcore.delta_inf j
    have := hind j
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hind j).2]; linarith)
  · simp_rw [hδ']
    calc ∑ j, |delta G y β j - (if j = u ∨ j = w then lam β u w else 0)|
        ≤ ∑ j, (|delta G y β j| + (if j = u ∨ j = w then lam β u w else 0)) :=
          sum_le_sum fun j _ => (abs_sub _ _).trans (by rw [abs_of_nonneg (hind j).2])
      _ = ∑ j, |delta G y β j| + 2 * lam β u w := by rw [sum_add_distrib, sum_pair_ind huw]
      _ ≤ b + 2 := by linarith [hcore.delta_one, hlamuw.2]
  · simp only [hy'', SwapAux.remSeq]
    have := hcore.pos j
    split_ifs with hj
    · rcases hj with rfl | rfl <;> omega
    · exact this
  · have h1 : ∑ j, y'' j + 2 = ∑ j, y j := by
      have : (∑ j, (y'' j : ℝ)) + 2 = ∑ j, (y j : ℝ) := by rw [hS'']; ring
      exact_mod_cast this
    have h2 := hcore.even
    rw [← h1] at h2
    exact (Nat.even_add.1 h2).2 even_two
  · rw [hδ'']
    have := hcore.delta_inf j
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (hind' j).2]; linarith [(hind' j).1])
  · simp_rw [hδ'']
    calc ∑ j, |delta G y β j + (if j = u ∨ j = w then 1 - lam β u w else 0)|
        ≤ ∑ j, (|delta G y β j| + (if j = u ∨ j = w then 1 - lam β u w else 0)) :=
          sum_le_sum fun j _ => (abs_add_le _ _).trans (by rw [abs_of_nonneg (hind' j).2])
      _ = ∑ j, |delta G y β j| + 2 * (1 - lam β u w) := by rw [sum_add_distrib, sum_pair_ind huw]
      _ ≤ b + 2 := by linarith [hcore.delta_one, hlamuw.1]

end MainAux

end RegularSampling.IM
