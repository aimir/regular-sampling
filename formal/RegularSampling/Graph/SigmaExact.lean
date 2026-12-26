/-
  The per-state output probabilities of FB and FB′ as explicit recursions over the strata.

  In FB only the stratum `j + 1` feeds stratum `j` (`blo (some (j+1)) (some j) = b̲_D(j)`), so
  `σ(j) = 1/|states| + σ(j + 1) b̲_D(j)/(4 (j+1) M²)` for `j < J` and `σ(J) = 1/|states|` (`sigma_fb`). In FB′,
  `σ(ℓ, j) = [initial]/|states| + σ(ℓ + 1, j) b̲_L(ℓ, j)/(2(ℓ+1)M²) + [ℓ = 0] σ(0, j + 1) b̲_D(j)/(4(j+1)M²)`
  (`sigma_fbp`).
-/
import RegularSampling.Graph.Switchings

namespace RegularSampling

namespace DegSeq

open Finset

variable {n : ℕ} (D : DegSeq n)

/-- The FB recursion from the top stratum: `sigFBk k = σ(J − k)`. -/
noncomputable def sigFBk : ℕ → ℚ
  | 0 => 1 / (D.pairings.card : ℚ)
  | k + 1 => 1 / (D.pairings.card : ℚ) +
      sigFBk k * D.bloD (D.capJ - (k + 1)) / (4 * (D.capJ - k : ℕ) * D.M ^ 2 : ℕ)

theorem sigma_fb_eq (j : ℕ) (hj : j ≤ D.capJ) :
    D.fbSystem.sigma (some j) = 1 / (D.pairings.card : ℚ) +
      (if j + 1 ≤ D.capJ then D.fbSystem.sigma (some (j + 1)) * D.bloD j / (4 * (j + 1) * D.M ^ 2 : ℕ) else 0) := by
  classical
  rw [SwitchSystem.sigma]
  have hinit : D.fbSystem.initial (some j) = true := by simp [fbSystem, hj]
  rw [if_pos hinit]
  congr 1
  rw [Finset.sum_attach (D.fbSystem.strata.filter fun t => D.fbSystem.rank (some j) < D.fbSystem.rank t ∧
    D.fbSystem.final t = false) (fun t => D.fbSystem.sigma t * D.fbSystem.blo t (some j) / D.fbSystem.fbar t)]
  have hstr : D.fbSystem.strata = (Finset.range (D.capJ + 1)).image some := rfl
  have hmem : ∀ t, t ∈ D.fbSystem.strata.filter (fun t => D.fbSystem.rank (some j) < D.fbSystem.rank t ∧
      D.fbSystem.final t = false) → ∃ i, i ≤ D.capJ ∧ t = some i := fun t ht => by
    rw [Finset.mem_filter, hstr, Finset.mem_image] at ht
    obtain ⟨⟨i, hi, rfl⟩, -⟩ := ht
    exact ⟨i, by rw [Finset.mem_range] at hi; omega, rfl⟩
  have hblo : ∀ i, D.fbSystem.blo (some i) (some j) = if j + 1 = i then D.bloD j else 0 := fun i => rfl
  split_ifs with hj1
  · rw [Finset.sum_eq_single (some (j + 1))]
    · rw [hblo, if_pos rfl]; rfl
    · intro t ht hne
      obtain ⟨i, -, rfl⟩ := hmem t ht
      have : j + 1 ≠ i := fun h => hne (by rw [h])
      rw [hblo, if_neg this, Nat.cast_zero, mul_zero, zero_div]
    · intro h
      exfalso; apply h
      rw [Finset.mem_filter, hstr, Finset.mem_image]
      refine ⟨⟨j + 1, Finset.mem_range.2 (by omega), rfl⟩, ?_, ?_⟩
      · show j < j + 1; omega
      · simp [fbSystem]
  · refine Finset.sum_eq_zero fun t ht => ?_
    obtain ⟨i, hi, rfl⟩ := hmem t ht
    have : j + 1 ≠ i := by omega
    rw [hblo, if_neg this, Nat.cast_zero, mul_zero, zero_div]

theorem sigma_fb_top (k : ℕ) (hk : k ≤ D.capJ) : D.fbSystem.sigma (some (D.capJ - k)) = D.sigFBk k := by
  induction k with
  | zero =>
    rw [sigma_fb_eq D _ (by omega), if_neg (by omega), add_zero]; rfl
  | succ k ih =>
    rw [sigma_fb_eq D _ (by omega), if_pos (by omega), show D.capJ - (k + 1) + 1 = D.capJ - k by omega,
      ih (by omega)]
    simp only [sigFBk]

/-- **`c_FB` in closed form.** -/
theorem cFB_eq : D.cFB = D.sigFBk D.capJ * ∏ j ∈ D.R, ((D.y j).factorial : ℚ) := by
  unfold cFB
  rw [← sigma_fb_top D D.capJ le_rfl, Nat.sub_self]

/-! ### FB′ -/

theorem sigma_fbp_eq (l j : ℕ) (hl : l ≤ D.capL) (hj : j ≤ D.capJ) :
    D.fbpSystem.sigma (some (l, j)) = 1 / (D.pairings.card : ℚ) +
      ((if l + 1 ≤ D.capL then D.fbpSystem.sigma (some (l + 1, j)) * D.bloL l j / (2 * (l + 1) * D.M ^ 2 : ℕ)
        else 0) +
       (if l = 0 ∧ j + 1 ≤ D.capJ then D.fbpSystem.sigma (some (0, j + 1)) * D.bloD j / (4 * (j + 1) * D.M ^ 2 : ℕ)
        else 0)) := by
  classical
  rw [SwitchSystem.sigma]
  have hinit : D.fbpSystem.initial (some (l, j)) = true := by simp [fbpSystem, hl, hj]
  rw [if_pos hinit]
  congr 1
  rw [Finset.sum_attach (D.fbpSystem.strata.filter fun t => D.fbpSystem.rank (some (l, j)) < D.fbpSystem.rank t ∧
    D.fbpSystem.final t = false) (fun t => D.fbpSystem.sigma t * D.fbpSystem.blo t (some (l, j)) / D.fbpSystem.fbar t)]
  set T := D.fbpSystem.strata.filter fun t => D.fbpSystem.rank (some (l, j)) < D.fbpSystem.rank t ∧
    D.fbpSystem.final t = false with hT
  have hstr : D.fbpSystem.strata = ((Finset.range (D.capL + 1)) ×ˢ (Finset.range (D.capJ + 1))).image some := rfl
  have hmemT : ∀ l₂ j₂, some (l₂, j₂) ∈ T ↔ l₂ ≤ D.capL ∧ j₂ ≤ D.capJ ∧ l + j < l₂ + j₂ ∧ (l₂, j₂) ≠ (0, 0) := by
    intro l₂ j₂
    rw [hT, Finset.mem_filter, hstr, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨a, b⟩, hab, he⟩, hr, hf⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
      refine ⟨by omega, by omega, hr, fun h => ?_⟩
      simp [fbpSystem, h] at hf
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨(l₂, j₂), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩, rfl⟩,
        h3, ?_⟩
      simp [fbpSystem, h4]
  have hT_some : ∀ t ∈ T, ∃ l₂ j₂, t = some (l₂, j₂) := fun t ht => by
    rw [hT, Finset.mem_filter, hstr, Finset.mem_image] at ht
    obtain ⟨⟨⟨a, b⟩, -, rfl⟩, -⟩ := ht
    exact ⟨a, b, rfl⟩
  have hsplit : ∀ t ∈ T, D.fbpSystem.sigma t * D.fbpSystem.blo t (some (l, j)) / D.fbpSystem.fbar t =
      (if t = some (l + 1, j) then D.fbpSystem.sigma (some (l + 1, j)) * D.bloL l j / (2 * (l + 1) * D.M ^ 2 : ℕ)
        else 0) +
      (if t = some (0, j + 1) ∧ l = 0 then D.fbpSystem.sigma (some (0, j + 1)) * D.bloD j / (4 * (j + 1) * D.M ^ 2 : ℕ)
        else 0) := by
    intro t ht
    obtain ⟨l₂, j₂, rfl⟩ := hT_some t ht
    have hblo : D.fbpSystem.blo (some (l₂, j₂)) (some (l, j)) =
        if 0 < l₂ ∧ l + 1 = l₂ ∧ j = j₂ then D.bloL l j₂
        else if l₂ = 0 ∧ l = 0 ∧ j + 1 = j₂ then D.bloD j else 0 := rfl
    have hfbar : D.fbpSystem.fbar (some (l₂, j₂)) = if 0 < l₂ then 2 * l₂ * D.M ^ 2 else 4 * j₂ * D.M ^ 2 := rfl
    rw [hblo, hfbar]
    by_cases h1 : 0 < l₂ ∧ l + 1 = l₂ ∧ j = j₂
    · obtain ⟨hl₂, rfl, rfl⟩ := h1
      rw [if_pos ⟨hl₂, rfl, rfl⟩, if_pos hl₂, if_pos rfl, if_neg (by simp)]
      simp
    · rw [if_neg h1]
      by_cases h2 : l₂ = 0 ∧ l = 0 ∧ j + 1 = j₂
      · obtain ⟨rfl, rfl, rfl⟩ := h2
        rw [if_pos ⟨rfl, rfl, rfl⟩, if_neg (lt_irrefl 0), if_neg (by simp), if_pos ⟨rfl, rfl⟩]
        simp
      · rw [if_neg h2, Nat.cast_zero, mul_zero, zero_div]
        rw [if_neg (fun h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h1 ⟨by omega, h.1.symm, h.2.symm⟩),
          if_neg (fun h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h2 ⟨h.1.1, h.2, h.1.2.symm⟩)]
        simp
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_ite_eq']
    by_cases hl1 : l + 1 ≤ D.capL
    · rw [if_pos ((hmemT _ _).2 ⟨hl1, hj, by omega, by simp⟩), if_pos hl1]
    · rw [if_neg (fun h => hl1 ((hmemT _ _).1 h).1), if_neg hl1]
  · by_cases hc : l = 0 ∧ j + 1 ≤ D.capJ
    · obtain ⟨rfl, hj1⟩ := hc
      rw [if_pos ⟨rfl, hj1⟩]
      simp only [and_true]
      rw [Finset.sum_ite_eq', if_pos ((hmemT _ _).2 ⟨Nat.zero_le _, hj1, by omega, by simp⟩)]
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hc ⟨rfl, ((hmemT _ _).1 ht).2.1⟩

/-- The FB′ table: `σ(ℓ, j)` for `ℓ ≤ L₀`, `j ≤ J`. -/
noncomputable def sigP (l j : ℕ) : ℚ :=
  if l ≤ D.capL ∧ j ≤ D.capJ then
    1 / (D.pairings.card : ℚ) +
      ((if l + 1 ≤ D.capL then sigP (l + 1) j * D.bloL l j / (2 * (l + 1) * D.M ^ 2 : ℕ) else 0) +
       (if l = 0 ∧ j + 1 ≤ D.capJ then sigP 0 (j + 1) * D.bloD j / (4 * (j + 1) * D.M ^ 2 : ℕ) else 0))
  else 0
termination_by (D.capL + 1 - l) + (D.capJ + 1 - j)
decreasing_by all_goals omega

theorem sigma_fbp_table : ∀ N l j, (D.capL + 1 - l) + (D.capJ + 1 - j) ≤ N → l ≤ D.capL → j ≤ D.capJ →
    D.fbpSystem.sigma (some (l, j)) = D.sigP l j := by
  intro N
  induction N with
  | zero => intro l j h hl hj; omega
  | succ N ih =>
    intro l j h hl hj
    rw [sigma_fbp_eq D l j hl hj, sigP, if_pos (show l ≤ D.capL ∧ j ≤ D.capJ from ⟨hl, hj⟩)]
    have e1 : (if l + 1 ≤ D.capL then D.fbpSystem.sigma (some (l + 1, j)) * D.bloL l j / (2 * (l + 1) * D.M ^ 2 : ℕ)
        else 0) = (if l + 1 ≤ D.capL then D.sigP (l + 1) j * D.bloL l j / (2 * (l + 1) * D.M ^ 2 : ℕ) else 0) := by
      by_cases h1 : l + 1 ≤ D.capL
      · rw [if_pos h1, if_pos h1, ih (l + 1) j (by omega) h1 hj]
      · rw [if_neg h1, if_neg h1]
    have e2 : (if l = 0 ∧ j + 1 ≤ D.capJ then
        D.fbpSystem.sigma (some (0, j + 1)) * D.bloD j / (4 * (j + 1) * D.M ^ 2 : ℕ) else 0) =
        (if l = 0 ∧ j + 1 ≤ D.capJ then D.sigP 0 (j + 1) * D.bloD j / (4 * (j + 1) * D.M ^ 2 : ℕ) else 0) := by
      by_cases h2 : l = 0 ∧ j + 1 ≤ D.capJ
      · rw [if_pos h2, if_pos h2, ih 0 (j + 1) (by omega) (Nat.zero_le _) h2.2]
      · rw [if_neg h2, if_neg h2]
    rw [e1, e2]

/-- **`c_FB′` in closed form.** -/
theorem cFBp_eq : D.cFBp = D.sigP 0 0 * ∏ j ∈ D.R, ((D.y j).factorial : ℚ) := by
  unfold cFBp
  rw [sigma_fbp_table D _ 0 0 le_rfl (Nat.zero_le _) (Nat.zero_le _)]

end DegSeq

end RegularSampling
