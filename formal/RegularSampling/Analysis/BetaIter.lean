/-
  The β-model solution by averaged coordinate iteration (certified numerics for the formula leaf).

  For a coordinate `j` and a vector `β`, the coordinate map of Chatterjee, Diaconis and Sly solves
  `Σ_{k ≠ j} λ(b + β_k) = y_j` for `b`. With `η = β − β*`, the mean value theorem gives
  `b − β*_j = −Σ_k ω_k η_k` for probability weights `ω` vanishing at `j` and bounded below by `w̲/((m−1) w̄)`
  (`coord_mv`, with an additive error when `b` solves the equation only approximately). Two such averages differ by at
  most `(1 − (m−2) a) osc(η)` (Dobrushin, `avg_diff_le`). Hence the averaged update `(β + b)/2` keeps the deviation
  within half the oscillation and contracts the oscillation by `1 − α/2`, `α = (m−2) w̲/((m−1) w̄)` (`avg_step`), and
  the iteration converges linearly in the sup norm (`iter_conv`).

  Reference: S. Chatterjee, P. Diaconis, A. Sly, *Random graphs with a given degree sequence*, Ann. Appl. Probab. 21
  (2011) 1400–1435, https://arxiv.org/abs/1005.1136 (the coordinate map `φ`).
-/
import RegularSampling.Analysis.TameDefs

namespace RegularSampling.IM

open Finset MVAux

variable {m : ℕ}

namespace BetaIter

theorem mem_Icc_of_convex {A Bw s d τ : ℝ} (hs : s ∈ Set.Icc A Bw) (hsd : s + d ∈ Set.Icc A Bw)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : s + τ * d ∈ Set.Icc A Bw := by
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨h3, h4⟩ := hsd
  obtain ⟨t0, t1⟩ := hτ
  constructor
  · nlinarith [mul_nonneg t0 (sub_nonneg.2 t1)]
  · nlinarith [mul_nonneg t0 (sub_nonneg.2 t1)]

/-- **Coordinate mean value.** If `b` solves the `j`-th equation up to `r`, then `b − β*_j` is minus a weighted
average of `β − β*`, up to `r/((m − 1) w̲)`. -/
theorem coord_mv (β βs : Fin m → ℝ) (j : Fin m) (b r A Bw wlo whi : ℝ) (hm : 2 ≤ m) (hwlo : 0 < wlo)
    (hW : ∀ x ∈ Set.Icc A Bw, wlo ≤ logisticDeriv x ∧ logisticDeriv x ≤ whi)
    (h1 : ∀ k, k ≠ j → βs j + βs k ∈ Set.Icc A Bw) (h2 : ∀ k, k ≠ j → b + β k ∈ Set.Icc A Bw)
    (hr : |∑ k ∈ univ.erase j, logistic (b + β k) - ∑ k ∈ univ.erase j, logistic (βs j + βs k)| ≤ r) :
    ∃ ω : Fin m → ℝ, (∀ k, 0 ≤ ω k) ∧ ω j = 0 ∧ ∑ k, ω k = 1 ∧
      (∀ k, k ≠ j → wlo / (((m : ℝ) - 1) * whi) ≤ ω k) ∧
      |(b - βs j) + ∑ k, ω k * (β k - βs k)| ≤ r / (((m : ℝ) - 1) * wlo) := by
  classical
  set c : Fin m → ℝ := fun k => if k = j then 0 else sec (βs j + βs k) ((b + β k) - (βs j + βs k)) with hc
  have hcb : ∀ k, k ≠ j → wlo ≤ c k ∧ c k ≤ whi := by
    intro k hk
    simp only [hc, if_neg hk]
    obtain ⟨τ, hτ, he⟩ := sec_eq (βs j + βs k) ((b + β k) - (βs j + βs k))
    rw [he]
    exact hW _ (mem_Icc_of_convex (h1 k hk) (by rw [add_sub_cancel]; exact h2 k hk) hτ)
  have hcj : c j = 0 := by simp [hc]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hcard : ((univ.erase j).card : ℝ) = (m : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.cast_sub (by omega)]; simp
  have hsum : ∑ k, c k = ∑ k ∈ univ.erase j, c k := by
    rw [← add_sum_erase _ _ (mem_univ j), hcj, zero_add]
  set S := ∑ k, c k with hS
  have hSlo : ((m : ℝ) - 1) * wlo ≤ S := by
    rw [hsum, ← hcard, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun k hk => (hcb k (ne_of_mem_erase hk)).1
  have hShi : S ≤ ((m : ℝ) - 1) * whi := by
    rw [hsum, ← hcard, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun k hk => (hcb k (ne_of_mem_erase hk)).2
  have hSpos : 0 < S := lt_of_lt_of_le (by positivity) hSlo
  have hk0 : ∃ k, k ≠ j := by
    by_contra h
    simp only [not_exists, not_not] at h
    have := Fintype.card_le_one_iff.2 (fun a b => (h a).trans (h b).symm)
    simp at this; omega
  obtain ⟨k0, hk0⟩ := hk0
  have hwhi : 0 < whi := hwlo.trans_le ((hcb k0 hk0).1.trans (hcb k0 hk0).2)
  refine ⟨fun k => c k / S, fun k => ?_, by simp [hcj], ?_, fun k hk => ?_, ?_⟩
  · show 0 ≤ c k / S
    by_cases hk : k = j
    · rw [hk, hcj, zero_div]
    · exact div_nonneg ((hwlo.le).trans (hcb k hk).1) hSpos.le
  · rw [← sum_div, div_self hSpos.ne']
  · show wlo / (((m : ℝ) - 1) * whi) ≤ c k / S
    rw [div_le_div_iff₀ (by positivity) hSpos]
    calc wlo * S ≤ wlo * (((m : ℝ) - 1) * whi) := mul_le_mul_of_nonneg_left hShi hwlo.le
      _ = ((m : ℝ) - 1) * whi * wlo := by ring
      _ ≤ ((m : ℝ) - 1) * whi * c k := mul_le_mul_of_nonneg_left (hcb k hk).1 (by positivity)
      _ = c k * (((m : ℝ) - 1) * whi) := by ring
  · -- the identity: the residual is `S` times the quantity
    have e1 : ∀ k ∈ univ.erase j, logistic (b + β k) - logistic (βs j + βs k) =
        c k * ((b - βs j) + (β k - βs k)) := by
      intro k hk
      have hk' := ne_of_mem_erase hk
      have := sec_mul (βs j + βs k) ((b + β k) - (βs j + βs k))
      rw [add_sub_cancel] at this
      rw [this]; simp only [hc, if_neg hk']; ring
    have e2 : ∑ k ∈ univ.erase j, c k * ((b - βs j) + (β k - βs k)) =
        ∑ k, c k * ((b - βs j) + (β k - βs k)) := by
      rw [← add_sum_erase _ _ (mem_univ j), hcj, zero_mul, zero_add]
    have e3 : ∑ k, c k * ((b - βs j) + (β k - βs k)) = S * ((b - βs j) + ∑ k, c k / S * (β k - βs k)) := by
      calc ∑ k, c k * ((b - βs j) + (β k - βs k)) = (∑ k, c k) * (b - βs j) + ∑ k, c k * (β k - βs k) := by
            rw [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
        _ = S * ((b - βs j) + ∑ k, c k / S * (β k - βs k)) := by
            rw [← hS, mul_add, mul_sum]
            congr 1
            refine sum_congr rfl fun k _ => ?_
            field_simp
    have hid : ∑ k ∈ univ.erase j, logistic (b + β k) - ∑ k ∈ univ.erase j, logistic (βs j + βs k) =
        S * ((b - βs j) + ∑ k, c k / S * (β k - βs k)) := by
      rw [← sum_sub_distrib, sum_congr rfl e1, e2, e3]
    rw [hid, abs_mul, abs_of_pos hSpos] at hr
    rw [le_div_iff₀ (by positivity)]
    calc |(b - βs j) + ∑ k, c k / S * (β k - βs k)| * (((m : ℝ) - 1) * wlo)
        ≤ |(b - βs j) + ∑ k, c k / S * (β k - βs k)| * S := mul_le_mul_of_nonneg_left hSlo (abs_nonneg _)
      _ = S * |(b - βs j) + ∑ k, c k / S * (β k - βs k)| := mul_comm _ _
      _ ≤ r := hr

/-- **Dobrushin.** Two averages with weights at least `a` off `{j, j'}` differ by at most `(1 − (m−2) a)` times the
oscillation. -/
theorem avg_diff_le (ω ω' η : Fin m → ℝ) (j j' : Fin m) (a lo hi : ℝ)
    (hω : ∀ k, 0 ≤ ω k) (hω' : ∀ k, 0 ≤ ω' k) (h1 : ∑ k, ω k = 1) (h1' : ∑ k, ω' k = 1)
    (ha : ∀ k, k ≠ j → k ≠ j' → a ≤ ω k ∧ a ≤ ω' k) (ha0 : 0 ≤ a)
    (hη : ∀ k, lo ≤ η k ∧ η k ≤ hi) :
    ∑ k, ω k * η k - ∑ k, ω' k * η k ≤ (1 - ((m : ℝ) - 2) * a) * (hi - lo) := by
  classical
  have hlh : lo ≤ hi := (hη j).1.trans (hη j).2
  set μ : Fin m → ℝ := fun k => min (ω k) (ω' k) with hμ
  have e1 : ∑ k, ω k * η k - ∑ k, ω' k * η k = ∑ k, (ω k - μ k) * η k - ∑ k, (ω' k - μ k) * η k := by
    simp only [sub_mul, sum_sub_distrib]; ring
  have u1 : ∑ k, (ω k - μ k) * η k ≤ hi * (1 - ∑ k, μ k) := by
    rw [← h1, ← sum_sub_distrib, mul_sum]
    exact sum_le_sum fun k _ => by
      rw [mul_comm hi]
      exact mul_le_mul_of_nonneg_left (hη k).2 (sub_nonneg.2 (min_le_left _ _))
  have u2 : lo * (1 - ∑ k, μ k) ≤ ∑ k, (ω' k - μ k) * η k := by
    rw [← h1', ← sum_sub_distrib, mul_sum]
    exact sum_le_sum fun k _ => by
      rw [mul_comm lo]
      exact mul_le_mul_of_nonneg_left (hη k).1 (sub_nonneg.2 (min_le_right _ _))
  have hμsum : ((m : ℝ) - 2) * a ≤ ∑ k, μ k := by
    have hsub : ∑ k ∈ (univ.erase j).erase j', μ k ≤ ∑ k, μ k :=
      sum_le_sum_of_subset_of_nonneg (fun k hk => mem_univ k) fun k _ _ => le_min (hω k) (hω' k)
    have hlow : ((((univ : Finset (Fin m)).erase j).erase j').card : ℝ) * a ≤ ∑ k ∈ (univ.erase j).erase j', μ k := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun k hk => ?_
      have hk1 := ne_of_mem_erase hk
      have hk2 := ne_of_mem_erase (mem_of_mem_erase hk)
      exact le_min (ha k hk2 hk1).1 (ha k hk2 hk1).2
    have hc : (m : ℝ) - 2 ≤ ((((univ : Finset (Fin m)).erase j).erase j').card : ℝ) := by
      have h1 := card_sub_one_le_card_erase (s := (univ : Finset (Fin m)).erase j) (a := j')
      have h2 := card_sub_one_le_card_erase (s := (univ : Finset (Fin m))) (a := j)
      rw [card_univ, Fintype.card_fin] at h2
      have : m - 2 ≤ (((univ : Finset (Fin m)).erase j).erase j').card := by omega
      have h3 : ((m - 2 : ℕ) : ℝ) ≤ ((((univ : Finset (Fin m)).erase j).erase j').card : ℝ) := by
        exact_mod_cast this
      have h4 : (m : ℝ) - 2 ≤ ((m - 2 : ℕ) : ℝ) := by
        rcases Nat.lt_or_ge m 2 with hm | hm
        · have : ((m - 2 : ℕ) : ℝ) = 0 := by simp; omega
          rw [this]; have : (m : ℝ) < 2 := by exact_mod_cast hm
          linarith
        · rw [Nat.cast_sub hm]; simp
      linarith
    calc ((m : ℝ) - 2) * a ≤ ((((univ : Finset (Fin m)).erase j).erase j').card : ℝ) * a :=
          mul_le_mul_of_nonneg_right hc ha0
      _ ≤ _ := hlow
      _ ≤ _ := hsub
  rw [e1]
  have hmu1 : ∑ k, μ k ≤ 1 := by rw [← h1]; exact sum_le_sum fun k _ => min_le_left _ _
  nlinarith [mul_le_mul_of_nonneg_left hμsum (sub_nonneg.2 hlh)]

theorem avg_mem (ω η : Fin m → ℝ) (lo hi : ℝ) (hω : ∀ k, 0 ≤ ω k) (h1 : ∑ k, ω k = 1)
    (hη : ∀ k, lo ≤ η k ∧ η k ≤ hi) : lo ≤ ∑ k, ω k * η k ∧ ∑ k, ω k * η k ≤ hi := by
  constructor
  · calc lo = ∑ k, ω k * lo := by rw [← sum_mul, h1, one_mul]
      _ ≤ ∑ k, ω k * η k := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hη k).1 (hω k)
  · calc ∑ k, ω k * η k ≤ ∑ k, ω k * hi := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hη k).2 (hω k)
      _ = hi := by rw [← sum_mul, h1, one_mul]

/-- **One averaged step.** The new deviation is within half the oscillation, and the oscillation contracts by
`1 − α/2`, up to the error `ρ = r/((m − 1) w̲)` of the coordinate solutions. -/
theorem avg_step (β βs b : Fin m → ℝ) (o r A Bw wlo whi : ℝ) (hm : 3 ≤ m) (hwlo : 0 < wlo)
    (hW : ∀ x ∈ Set.Icc A Bw, wlo ≤ logisticDeriv x ∧ logisticDeriv x ≤ whi)
    (h1 : ∀ j k, k ≠ j → βs j + βs k ∈ Set.Icc A Bw) (h2 : ∀ j k, k ≠ j → b j + β k ∈ Set.Icc A Bw)
    (hr : ∀ j, |∑ k ∈ univ.erase j, logistic (b j + β k) - ∑ k ∈ univ.erase j, logistic (βs j + βs k)| ≤ r)
    (ho : ∀ j j', (β j - βs j) - (β j' - βs j') ≤ o) :
    (∀ j, |(β j + b j) / 2 - βs j| ≤ o / 2 + r / (((m : ℝ) - 1) * wlo) / 2) ∧
    ∀ j j', ((β j + b j) / 2 - βs j) - ((β j' + b j') / 2 - βs j') ≤
      (1 - ((m : ℝ) - 2) * (wlo / (((m : ℝ) - 1) * whi)) / 2) * o + r / (((m : ℝ) - 1) * wlo) := by
  classical
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨jlo, -, hjlo⟩ := exists_min_image univ (fun k => β k - βs k) hne
  obtain ⟨jhi, -, hjhi⟩ := exists_max_image univ (fun k => β k - βs k) hne
  set lo := β jlo - βs jlo
  set hi := β jhi - βs jhi
  have hη : ∀ k, lo ≤ β k - βs k ∧ β k - βs k ≤ hi := fun k => ⟨hjlo k (mem_univ _), hjhi k (mem_univ _)⟩
  have hlh : hi - lo ≤ o := ho jhi jlo
  have hm2 : 2 ≤ m := by omega
  have hmv := fun j => coord_mv β βs j (b j) r A Bw wlo whi hm2 hwlo hW (h1 j) (h2 j) (hr j)
  choose ω hω0 hωj hω1 hωa hωe using hmv
  set ρ := r / (((m : ℝ) - 1) * wlo) with hρ
  set a := wlo / (((m : ℝ) - 1) * whi) with ha
  have hA := fun j => avg_mem (ω j) (fun k => β k - βs k) lo hi (hω0 j) (hω1 j) hη
  have key : ∀ j, (β j + b j) / 2 - βs j =
      ((β j - βs j) - ∑ k, ω j k * (β k - βs k) + ((b j - βs j) + ∑ k, ω j k * (β k - βs k))) / 2 := by
    intro j; ring
  -- the window is nonempty, so `w̲ ≤ w̄`, and `(m − 2) a ≤ 1`
  have hk1 : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  have hwlh : wlo ≤ whi := (hW _ (h1 ⟨0, by omega⟩ ⟨1, by omega⟩ hk1)).1.trans (hW _ (h1 _ _ hk1)).2
  have hwhi : 0 < whi := hwlo.trans_le hwlh
  have hm1 : (2 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have ha0 : 0 ≤ a := by positivity
  have hma : ((m : ℝ) - 2) * a ≤ 1 := by
    rw [ha, mul_div_assoc', div_le_one (by positivity)]
    nlinarith
  refine ⟨fun j => ?_, fun j j' => ?_⟩
  · rw [key]
    have e := hωe j
    have hA1 := hA j
    have hηj := hη j
    rw [abs_le] at e ⊢
    constructor <;> nlinarith
  · rw [key, key]
    have e := hωe j
    have e' := hωe j'
    have hd := avg_diff_le (ω j') (ω j) (fun k => β k - βs k) j' j a lo hi (hω0 j') (hω0 j) (hω1 j') (hω1 j)
      (fun k hk hk' => ⟨hωa j' k hk, hωa j k hk'⟩) ha0 hη
    have hηj := hη j
    have hηj' := hη j'
    rw [abs_le] at e e'
    have hcoef : 0 ≤ 1 - ((m : ℝ) - 2) * a / 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hlh hcoef]

/-- **Linear convergence of the averaged iteration** in the sup norm. -/
theorem iter_conv (βs : Fin m → ℝ) (βt bt : ℕ → Fin m → ℝ) (o0 r A Bw wlo whi : ℝ) (hm : 3 ≤ m)
    (hwlo : 0 < wlo) (hW : ∀ x ∈ Set.Icc A Bw, wlo ≤ logisticDeriv x ∧ logisticDeriv x ≤ whi)
    (h1 : ∀ j k, k ≠ j → βs j + βs k ∈ Set.Icc A Bw) (h2 : ∀ t j k, k ≠ j → bt t j + βt t k ∈ Set.Icc A Bw)
    (hr : ∀ t j, |∑ k ∈ univ.erase j, logistic (bt t j + βt t k) - ∑ k ∈ univ.erase j, logistic (βs j + βs k)| ≤ r)
    (hstep : ∀ t j, βt (t + 1) j = (βt t j + bt t j) / 2)
    (h0 : ∀ j j', (βt 0 j - βs j) - (βt 0 j' - βs j') ≤ o0) :
    ∀ t, (∀ j j', (βt t j - βs j) - (βt t j' - βs j') ≤
        (1 - ((m : ℝ) - 2) * (wlo / (((m : ℝ) - 1) * whi)) / 2) ^ t * o0 +
          r / (((m : ℝ) - 1) * wlo) / (((m : ℝ) - 2) * (wlo / (((m : ℝ) - 1) * whi)) / 2)) ∧
      ∀ j, |βt (t + 1) j - βs j| ≤
        ((1 - ((m : ℝ) - 2) * (wlo / (((m : ℝ) - 1) * whi)) / 2) ^ t * o0 +
          r / (((m : ℝ) - 1) * wlo) / (((m : ℝ) - 2) * (wlo / (((m : ℝ) - 1) * whi)) / 2)) / 2 +
          r / (((m : ℝ) - 1) * wlo) / 2 := by
  set c := 1 - ((m : ℝ) - 2) * (wlo / (((m : ℝ) - 1) * whi)) / 2 with hc
  set ρ := r / (((m : ℝ) - 1) * wlo) with hρ
  have hk1 : (⟨1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  have hwlh : wlo ≤ whi := (hW _ (h1 ⟨0, by omega⟩ ⟨1, by omega⟩ hk1)).1.trans (hW _ (h1 _ _ hk1)).2
  have hwhi : 0 < whi := hwlo.trans_le hwlh
  have hm1 : (2 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hα : 0 < ((m : ℝ) - 2) * (wlo / (((m : ℝ) - 1) * whi)) / 2 := by
    have : (1 : ℝ) ≤ (m : ℝ) - 2 := by linarith
    positivity
  have h1c : 1 - c = ((m : ℝ) - 2) * (wlo / (((m : ℝ) - 1) * whi)) / 2 := by rw [hc]; ring
  intro t
  induction t with
  | zero =>
    have hs := avg_step (βt 0) βs (bt 0) o0 r A Bw wlo whi hm hwlo hW h1 (h2 0) (hr 0) h0
    rw [← hρ] at hs
    have hrr : 0 ≤ ρ / (1 - c) := by
      rw [h1c]
      have : 0 ≤ r := (abs_nonneg _).trans (hr 0 ⟨0, by omega⟩)
      positivity
    refine ⟨fun j j' => by rw [pow_zero, one_mul, ← h1c]; linarith [h0 j j'], fun j => ?_⟩
    rw [hstep, pow_zero, one_mul]
    refine (hs.1 j).trans ?_
    rw [← h1c]; linarith
  | succ t ih =>
    have hs := avg_step (βt t) βs (bt t) (c ^ t * o0 + ρ / (1 - c)) r A Bw wlo whi hm hwlo hW h1 (h2 t) (hr t)
      (by rw [← h1c] at ih; exact ih.1)
    have hosc : ∀ j j', (βt (t + 1) j - βs j) - (βt (t + 1) j' - βs j') ≤ c ^ (t + 1) * o0 + ρ / (1 - c) := by
      intro j j'
      rw [hstep, hstep]
      refine (hs.2 j j').trans (le_of_eq ?_)
      have hne : (1 - c) ≠ 0 := by rw [h1c]; exact hα.ne'
      rw [← hc, ← hρ]
      field_simp
      ring
    refine ⟨fun j j' => by rw [← h1c]; exact hosc j j', fun j => ?_⟩
    have hs2 := avg_step (βt (t + 1)) βs (bt (t + 1)) (c ^ (t + 1) * o0 + ρ / (1 - c)) r A Bw wlo whi hm hwlo hW
      h1 (h2 (t + 1)) (hr (t + 1)) hosc
    rw [hstep, ← h1c]
    exact hs2.1 j

/-! ### The logistic function: bounds, monotonicity, Lipschitz -/

theorem logisticDeriv_le_quarter (x : ℝ) : logisticDeriv x ≤ 1 / 4 := by
  rw [logisticDeriv_eq, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1 - Real.exp x)]

theorem exp_neg_abs_le_logisticDeriv (x : ℝ) : Real.exp (-|x|) / 4 ≤ logisticDeriv x := by
  rw [logisticDeriv_eq, div_le_div_iff₀ (by norm_num) (by positivity)]
  have he := Real.exp_pos x
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have h3 : 0 < Real.exp (-x) := Real.exp_pos _
    nlinarith [mul_le_mul_of_nonneg_left h1 h3.le]
  · rw [abs_of_nonpos hx, neg_neg]
    have h1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 hx
    have h2 : (1 + Real.exp x) ^ 2 ≤ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 he.le]

theorem logistic_mono' {x y : ℝ} (h : x ≤ y) : logistic x ≤ logistic y := by
  have := sec_mul x (y - x)
  rw [add_sub_cancel] at this
  have h2 := sec_pos x (y - x)
  nlinarith

theorem logistic_lip {x y : ℝ} (h : x ≤ y) : logistic y - logistic x ≤ (y - x) / 4 := by
  have := sec_mul x (y - x)
  rw [add_sub_cancel] at this
  obtain ⟨τ, -, he⟩ := sec_eq x (y - x)
  have h2 := logisticDeriv_le_quarter (x + τ * (y - x))
  rw [← he] at h2
  rw [this]; nlinarith

/-- The `j`-th coordinate sum `Σ_{k ≠ j} λ(b + β_k)`. -/
noncomputable def gco (β : Fin m → ℝ) (j : Fin m) (b : ℝ) : ℝ := ∑ k ∈ univ.erase j, logistic (b + β k)

theorem gco_mono (β : Fin m → ℝ) (j : Fin m) {b b' : ℝ} (h : b ≤ b') : gco β j b ≤ gco β j b' :=
  sum_le_sum fun k _ => logistic_mono' (by linarith)

theorem gco_lip (β : Fin m → ℝ) (j : Fin m) {b b' : ℝ} (h : b ≤ b') :
    gco β j b' - gco β j b ≤ ((m : ℝ) - 1) * ((b' - b) / 4) := by
  unfold gco
  rw [← sum_sub_distrib]
  have hcard : ((univ.erase j).card : ℝ) = (m : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have : 1 ≤ m := j.pos
    rw [Nat.cast_sub this]; simp
  rw [← hcard, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun k _ => by
    have := logistic_lip (show b + β k ≤ b' + β k by linarith)
    linarith

theorem gco_mono_vec {β β' : Fin m → ℝ} (j : Fin m) (b : ℝ) (h : ∀ k, β k ≤ β' k) : gco β j b ≤ gco β' j b :=
  sum_le_sum fun k _ => logistic_mono' (by linarith [h k])

/-! ### Bisection with an approximate comparator -/

/-- Bisection on `[l, u]`: `q` halvings, keeping the left half when the comparator says yes. -/
noncomputable def bis (cmp : ℝ → Bool) : ℕ → ℝ → ℝ → ℝ × ℝ
  | 0, l, u => (l, u)
  | q + 1, l, u => if cmp ((l + u) / 2) then bis cmp q l ((l + u) / 2) else bis cmp q ((l + u) / 2) u

/-- **Bisection invariant.** With a comparator that is right whenever `g` is more than `ε` away from `y`, the final
interval has width `(u − l)/2^q` and `g` is within `ε` of `y` from the correct side at its ends. -/
theorem bis_spec (cmp : ℝ → Bool) (g : ℝ → ℝ) (y ε : ℝ)
    (hcmp : ∀ x, (cmp x = true → y - ε ≤ g x) ∧ (cmp x = false → g x ≤ y + ε)) :
    ∀ q l u, l ≤ u → g l ≤ y + ε → y - ε ≤ g u →
      (bis cmp q l u).1 ≤ (bis cmp q l u).2 ∧ (bis cmp q l u).2 - (bis cmp q l u).1 = (u - l) / 2 ^ q ∧
      l ≤ (bis cmp q l u).1 ∧ (bis cmp q l u).2 ≤ u ∧
      g (bis cmp q l u).1 ≤ y + ε ∧ y - ε ≤ g (bis cmp q l u).2
  | 0, l, u, hlu, hl, hu => by simp only [bis]; exact ⟨hlu, by simp, le_rfl, le_rfl, hl, hu⟩
  | q + 1, l, u, hlu, hl, hu => by
    simp only [bis]
    split_ifs with hc
    · have h := bis_spec cmp g y ε hcmp q l ((l + u) / 2) (by linarith) hl ((hcmp _).1 hc)
      refine ⟨h.1, by rw [h.2.1, pow_succ]; field_simp; ring, h.2.2.1, by linarith [h.2.2.2.1], h.2.2.2.2⟩
    · have hc' : cmp ((l + u) / 2) = false := by simpa using hc
      have h := bis_spec cmp g y ε hcmp q ((l + u) / 2) u (by linarith) ((hcmp _).2 hc') hu
      refine ⟨h.1, by rw [h.2.1, pow_succ]; field_simp; ring, by linarith [h.2.2.1], h.2.2.2.1, h.2.2.2.2⟩

/-- **The coordinate solution from bisection**: the left end `b` of the final interval solves the coordinate
equation up to `ε + (m − 1)(u − l)/(4 · 2^q)`. -/
theorem bis_resid (β : Fin m → ℝ) (j : Fin m) (cmp : ℝ → Bool) (y ε : ℝ)
    (hcmp : ∀ x, (cmp x = true → y - ε ≤ gco β j x) ∧ (cmp x = false → gco β j x ≤ y + ε))
    (q : ℕ) (l u : ℝ) (hlu : l ≤ u) (hl : gco β j l ≤ y + ε) (hu : y - ε ≤ gco β j u) :
    |gco β j (bis cmp q l u).1 - y| ≤ ε + ((m : ℝ) - 1) * ((u - l) / 2 ^ q / 4) := by
  obtain ⟨h1, h2, -, -, h5, h6⟩ := bis_spec cmp (gco β j) y ε hcmp q l u hlu hl hu
  have hlip := gco_lip β j h1
  rw [h2] at hlip
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast j.pos
  have hw : 0 ≤ ((m : ℝ) - 1) * ((u - l) / 2 ^ q / 4) :=
    mul_nonneg (by linarith) (div_nonneg (div_nonneg (by linarith) (by positivity)) (by norm_num))
  rw [abs_le]
  constructor <;> linarith

/-! ### The iteration on a box -/

/-- **Convergence of the boxed iteration.** All iterates and coordinate solutions lie in `[L, U]`; `β*` lies `D`
inside it; each coordinate solution solves its equation up to `r` whenever the root is bracketed by `[L, U]`. Then
the deviation after `t + 1` steps is at most `c^t R + ρ/(2(1 − c)) + ρ/2`, with `c = 1 − α/2`. -/
theorem box_conv (βs : Fin m → ℝ) (βt bt : ℕ → Fin m → ℝ) (L U Lw Uw D R r : ℝ) (hm : 3 ≤ m) (hr0 : 0 ≤ r)
    (hin : ∀ j, L + D ≤ βs j ∧ βs j ≤ U - D) (hLw : Lw ≤ L) (hUw : U ≤ Uw)
    (hβ : ∀ t j, βt t j ∈ Set.Icc Lw Uw) (hb : ∀ t j, bt t j ∈ Set.Icc Lw Uw)
    (h0 : ∀ j, |βt 0 j - βs j| ≤ R)
    (hstep : ∀ t j, βt (t + 1) j = (βt t j + bt t j) / 2)
    (hbis : ∀ t j, gco (βt t) j L ≤ gco βs j (βs j) → gco βs j (βs j) ≤ gco (βt t) j U →
      |gco (βt t) j (bt t j) - gco βs j (βs j)| ≤ r)
    (hDR : R + r / (((m : ℝ) - 1) * (Real.exp (-(2 * max |Lw| |Uw|)) / 4)) /
        (((m : ℝ) - 2) * ((Real.exp (-(2 * max |Lw| |Uw|)) / 4) / (((m : ℝ) - 1) * (1 / 4))) / 2) / 2 +
        r / (((m : ℝ) - 1) * (Real.exp (-(2 * max |Lw| |Uw|)) / 4)) / 2 ≤ D) :
    ∀ t, ∀ j, |βt (t + 1) j - βs j| ≤
      (1 - ((m : ℝ) - 2) * ((Real.exp (-(2 * max |Lw| |Uw|)) / 4) / (((m : ℝ) - 1) * (1 / 4))) / 2) ^ t * R +
        r / (((m : ℝ) - 1) * (Real.exp (-(2 * max |Lw| |Uw|)) / 4)) /
          (((m : ℝ) - 2) * ((Real.exp (-(2 * max |Lw| |Uw|)) / 4) / (((m : ℝ) - 1) * (1 / 4))) / 2) / 2 +
        r / (((m : ℝ) - 1) * (Real.exp (-(2 * max |Lw| |Uw|)) / 4)) / 2 := by
  set M := 2 * max |Lw| |Uw| with hM
  set wlo := Real.exp (-M) / 4 with hwlo
  set whi : ℝ := 1 / 4 with hwhi
  set c := 1 - ((m : ℝ) - 2) * (wlo / (((m : ℝ) - 1) * whi)) / 2 with hc
  set ρ := r / (((m : ℝ) - 1) * wlo) with hρ
  have hwlo0 : 0 < wlo := by positivity
  have hW : ∀ x ∈ Set.Icc (2 * Lw) (2 * Uw), wlo ≤ logisticDeriv x ∧ logisticDeriv x ≤ whi := by
    intro x hx
    refine ⟨(div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (by norm_num)).trans
      (exp_neg_abs_le_logisticDeriv x), logisticDeriv_le_quarter x⟩
    rw [neg_le_neg_iff, hM]
    have h1 : |x| ≤ max |2 * Lw| |2 * Uw| := abs_le_max_abs_abs hx.1 hx.2
    rw [abs_mul, abs_mul, abs_two, ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] at h1
    exact h1
  have hm1 : (2 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hα : 0 < ((m : ℝ) - 2) * (wlo / (((m : ℝ) - 1) * whi)) / 2 := by
    have : (1 : ℝ) ≤ (m : ℝ) - 2 := by linarith
    positivity
  have h1c : 1 - c = ((m : ℝ) - 2) * (wlo / (((m : ℝ) - 1) * whi)) / 2 := by rw [hc]; ring
  have hc1 : c ≤ 1 := by linarith
  have hc0 : 0 ≤ c := by
    have hwlh : wlo ≤ whi := by
      rw [hwlo, hwhi]
      have : Real.exp (-M) ≤ 1 :=
        Real.exp_le_one_iff.2 (by rw [hM]; have := le_max_left |Lw| |Uw|; linarith [abs_nonneg Lw])
      linarith
    have : wlo / (((m : ℝ) - 1) * whi) ≤ 1 / ((m : ℝ) - 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2 : ((m : ℝ) - 2) * (wlo / (((m : ℝ) - 1) * whi)) ≤ 1 := by
      calc ((m : ℝ) - 2) * (wlo / (((m : ℝ) - 1) * whi)) ≤ ((m : ℝ) - 2) * (1 / ((m : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left this (by linarith)
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
    rw [hc]; linarith
  have hρ0 : 0 ≤ ρ := by positivity
  have hρc : 0 ≤ ρ / (1 - c) := by rw [h1c]; positivity
  rw [← h1c] at hDR ⊢
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (h0 ⟨0, by omega⟩)
  have hRD : R ≤ D := by linarith
  have hD0 : 0 ≤ D := hR0.trans hRD
  have h1' : ∀ j k, k ≠ j → βs j + βs k ∈ Set.Icc (2 * Lw) (2 * Uw) := fun j k _ =>
    ⟨by linarith [(hin j).1, (hin k).1], by linarith [(hin j).2, (hin k).2]⟩

  have h2' : ∀ t j k, k ≠ j → bt t j + βt t k ∈ Set.Icc (2 * Lw) (2 * Uw) := fun t j k _ =>
    ⟨by linarith [(hb t j).1, (hβ t k).1], by linarith [(hb t j).2, (hβ t k).2]⟩
  -- the root is bracketed while the deviation is at most `D`
  have hbr : ∀ t, (∀ k, |βt t k - βs k| ≤ D) → ∀ j,
      |∑ k ∈ univ.erase j, logistic (bt t j + βt t k) - ∑ k ∈ univ.erase j, logistic (βs j + βs k)| ≤ r := by
    intro t hd j
    have hlo : gco (βt t) j L ≤ gco βs j (βs j) := by
      refine (gco_mono (βt t) j (show L ≤ βs j - D by linarith [(hin j).1])).trans ?_
      refine (gco_mono_vec (β' := fun k => βs k + D) j _ fun k => by linarith [(abs_le.1 (hd k)).2]).trans
        (le_of_eq ?_)
      unfold gco; exact sum_congr rfl fun k _ => by ring_nf
    have hhi : gco βs j (βs j) ≤ gco (βt t) j U := by
      refine le_trans (le_of_eq ?_) ((gco_mono_vec (β := fun k => βs k - D) j (βs j + D)
        fun k => by linarith [(abs_le.1 (hd k)).1]).trans (gco_mono (βt t) j (by linarith [(hin j).2])))
      unfold gco; exact sum_congr rfl fun k _ => by ring_nf
    exact hbis t j hlo hhi
  have inv : ∀ t, (∀ j j', (βt t j - βs j) - (βt t j' - βs j') ≤ c ^ t * (2 * R) + ρ / (1 - c)) ∧
      ∀ k, |βt t k - βs k| ≤ D := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun j j' => ?_, fun k => (h0 k).trans hRD⟩
      have := h0 j; have := h0 j'
      rw [abs_le] at *
      rw [pow_zero, one_mul]; linarith
    | succ t ih =>
      have hs := avg_step (βt t) βs (bt t) (c ^ t * (2 * R) + ρ / (1 - c)) r (2 * Lw) (2 * Uw) wlo whi hm hwlo0 hW
        h1' (h2' t) (hbr t ih.2) ih.1
      rw [← hρ, ← hc] at hs
      have hct : c ^ t ≤ 1 := pow_le_one₀ hc0 hc1
      have hne : 1 - c ≠ 0 := by rw [h1c]; exact hα.ne'
      refine ⟨fun j j' => ?_, fun k => ?_⟩
      · rw [hstep, hstep]
        refine (hs.2 j j').trans (le_of_eq ?_)
        field_simp
        ring
      · rw [hstep]
        refine (hs.1 k).trans ?_
        nlinarith [mul_le_mul_of_nonneg_right hct (show 0 ≤ 2 * R by linarith)]
  intro t j
  have hs := avg_step (βt t) βs (bt t) (c ^ t * (2 * R) + ρ / (1 - c)) r (2 * Lw) (2 * Uw) wlo whi hm hwlo0 hW
    h1' (h2' t) (hbr t (inv t).2) (inv t).1
  rw [← hρ, ← hc] at hs
  rw [hstep]
  refine (hs.1 j).trans (le_of_eq ?_)
  ring

/-! ### A priori bounds on `β*` -/

theorem logistic_lt_one (x : ℝ) : logistic x < 1 := by
  rw [logistic_eq, div_lt_one (by positivity)]; linarith

theorem card_erase_real (j : Fin m) : ((univ.erase j).card : ℝ) = (m : ℝ) - 1 := by
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have : 1 ≤ m := j.pos
  rw [Nat.cast_sub this]; simp

/-- **`β*` is within `(log(m − 1) + C)/2` of `0`** for `C`-tame sequences. -/
theorem betaStar_abs_le (hm : 3 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) (j : Fin m) :
    |betaStar y j| ≤ (Real.log ((m : ℝ) - 1) + C) / 2 := by
  classical
  obtain ⟨hd, hsp⟩ := ht
  set βs := betaStar y with hβs
  have hF : ∀ j, degMap βs j = y j := fun j => by have := hd j; rw [delta_complete'] at this; linarith
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨jM, -, hjM⟩ := exists_max_image univ βs hne
  obtain ⟨jm, -, hjm⟩ := exists_min_image univ βs hne
  have hm1 : (2 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  -- every degree is in `[1, m − 2]`
  have hy : ∀ j, (1 : ℝ) ≤ y j ∧ (y j : ℝ) ≤ (m : ℝ) - 2 := by
    intro j
    have hpos : (0 : ℝ) < y j := by
      rw [← hF j]; unfold degMap
      exact sum_pos (fun k _ => logistic_pos' _) ⟨⟨if j.val = 0 then 1 else 0, by split_ifs <;> omega⟩,
        mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp only at this; split_ifs at this <;> omega,
          mem_univ _⟩⟩
    have hlt : (y j : ℝ) < (m : ℝ) - 1 := by
      rw [← hF j, ← card_erase_real j]; unfold degMap
      rw [← nsmul_one, ← sum_const]
      exact sum_lt_sum_of_nonempty ⟨⟨if j.val = 0 then 1 else 0, by split_ifs <;> omega⟩,
        mem_erase.2 ⟨fun h => by have := congrArg Fin.val h; simp only at this; split_ifs at this <;> omega,
          mem_univ _⟩⟩ fun k _ => logistic_lt_one _
    have h1 : 1 ≤ y j := by exact_mod_cast (show (0 : ℝ) < y j from hpos)
    have h2 : y j + 1 < m := by
      have : ((y j + 1 : ℕ) : ℝ) < m := by push_cast; linarith
      exact_mod_cast this
    exact ⟨by exact_mod_cast h1, by
      have : ((y j : ℕ) : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast (show y j ≤ m - 2 by omega)
      rw [Nat.cast_sub (by omega)] at this; simpa using this⟩
  have hspread : βs jM - βs jm ≤ C := (abs_le.1 (hsp jM jm)).2
  have hlog : Real.log ((m : ℝ) - 2) ≤ Real.log ((m : ℝ) - 1) := Real.log_le_log (by linarith) (by linarith)
  -- the maximum
  have hMax : 2 * βs jM - C ≤ Real.log ((m : ℝ) - 1) := by
    set x := 2 * βs jM - C
    have hsum : ((m : ℝ) - 1) * logistic x ≤ y jM := by
      rw [← hF jM, ← card_erase_real jM, ← nsmul_eq_mul, ← sum_const]; unfold degMap
      exact sum_le_sum fun k _ => logistic_mono' (by linarith [hjm k (mem_univ _)])
    have hex : Real.exp x ≤ (m : ℝ) - 2 := by
      have h := hsum.trans (hy jM).2
      rw [logistic_eq, mul_div_assoc', div_le_iff₀ (by positivity)] at h
      nlinarith [Real.exp_pos x]
    calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
      _ ≤ Real.log ((m : ℝ) - 2) := Real.log_le_log (Real.exp_pos x) hex
      _ ≤ _ := hlog
  -- the minimum
  have hMin : -Real.log ((m : ℝ) - 1) ≤ 2 * βs jm + C := by
    set x := 2 * βs jm + C
    have hsum : (y jm : ℝ) ≤ ((m : ℝ) - 1) * logistic x := by
      rw [← hF jm, ← card_erase_real jm, ← nsmul_eq_mul, ← sum_const]; unfold degMap
      exact sum_le_sum fun k _ => logistic_mono' (by linarith [hjM k (mem_univ _)])
    have hex : Real.exp (-x) ≤ (m : ℝ) - 2 := by
      have h := (hy jm).1.trans hsum
      rw [logistic_eq, mul_div_assoc', le_div_iff₀ (by positivity)] at h
      have e1 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos x, Real.exp_pos (-x)]
    have : -x ≤ Real.log ((m : ℝ) - 2) := by
      calc -x = Real.log (Real.exp (-x)) := (Real.log_exp _).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos _) hex
    linarith
  have hC : 0 ≤ C := (abs_nonneg _).trans (hsp jM jm)
  rw [abs_le]
  constructor
  · have := hjm j (mem_univ _); linarith
  · have := hjM j (mem_univ _); linarith

end BetaIter

end RegularSampling.IM
