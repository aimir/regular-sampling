/-
  The cumulant comparison of [IM] Lemma `cumdifference` (Isaev–McKay, arXiv:2508.18731,
  https://arxiv.org/abs/2508.18731) in abstract form: change of forms (`cumdiff_forms`), then change of coefficients
  (`cumdiff_coef_lin`). With coefficient bounds `C_ℓ = s_ℓ/n` (`s₁, s₂, s₃` for degree `1`, `2`, `≥ 3`),
  `s_max ≥ 1, s₁, s₂, s₃` and `s_odd ≥ s₁, s₃`, and `L¹` sizes `L₁, L₂, L₃` of the coefficient changes:
    `|κ_r − κ̃_r| ≤ K₁ s_max^r |J| + K₂ r s_max^{r−1}(L₂ + L₃ + L₁ s_odd)`.
  The factor `s_odd` (not `s_max`) for `L₁` uses that a degree vector with even sum containing a `1` contains another
  odd entry ([IM]'s parity remark).
-/
import RegularSampling.Analysis.IMProof.TileCov

namespace RegularSampling.IM

namespace IBoundAux

open Finset Matrix MainAux CumAux

/-- The scaled coefficient bounds by degree. -/
def sOf (s1 s2 s3 : ℝ) (ℓ : ℕ) : ℝ := if ℓ = 1 then s1 else if ℓ = 2 then s2 else s3

theorem sOf_nonneg {s1 s2 s3 : ℝ} (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) (h3 : 0 ≤ s3) (ℓ : ℕ) : 0 ≤ sOf s1 s2 s3 ℓ := by
  unfold sOf; split_ifs <;> assumption

theorem sOf_pos {s1 s2 s3 : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) (h3 : 0 < s3) (ℓ : ℕ) : 0 < sOf s1 s2 s3 ℓ := by
  unfold sOf; split_ifs <;> assumption

theorem sOf_le {s1 s2 s3 smax : ℝ} (h1 : s1 ≤ smax) (h2 : s2 ≤ smax) (h3 : s3 ≤ smax) (ℓ : ℕ) :
    sOf s1 s2 s3 ℓ ≤ smax := by
  unfold sOf; split_ifs <;> assumption

theorem sOf_odd {s1 s2 s3 sodd : ℝ} (h1 : s1 ≤ sodd) (h3 : s3 ≤ sodd) {ℓ : ℕ} (hℓ : Odd ℓ) :
    sOf s1 s2 s3 ℓ ≤ sodd := by
  unfold sOf
  split_ifs with ha hb
  · exact h1
  · subst hb; exact absurd hℓ (by decide)
  · exact h3

/-- In a degree vector with even sum, an entry `1` forces another odd entry. -/
theorem exists_odd_other {r : ℕ} (ℓv : Fin r → ℕ) (he : Even (∑ i, ℓv i)) {k : Fin r} (hk : ℓv k = 1) :
    ∃ i, i ≠ k ∧ Odd (ℓv i) := by
  by_contra h
  push_neg at h
  have h2 : Even (∑ i ∈ univ.erase k, ℓv i) :=
    Finset.even_sum _ fun i hi => h i (ne_of_mem_erase hi)
  rw [← add_sum_erase _ _ (mem_univ k), hk] at he
  exact (Nat.not_even_iff_odd.2 (Even.one_add h2)) he

theorem prod_le_smax {ι : Type*} (s : Finset ι) (f : ι → ℝ) {smax : ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ smax) : ∏ i ∈ s, f i ≤ smax ^ s.card := by
  calc ∏ i ∈ s, f i ≤ ∏ _i ∈ s, smax := prod_le_prod₀ h0 h1
    _ = smax ^ s.card := prod_const _

/-- **`ProdBound` for the change of coefficients.** -/
theorem prodBound_coef {r : ℕ} (hr : 1 ≤ r) (L : ℕ) {n : ℕ} (hn : 1 ≤ n) {s1 s2 s3 smax sodd L1 L2 L3 : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3) (hsmax1 : 1 ≤ smax) (h1 : s1 ≤ smax) (h2 : s2 ≤ smax)
    (h3 : s3 ≤ smax) (ho1 : s1 ≤ sodd) (ho3 : s3 ≤ sodd) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2) (hL3 : 0 ≤ L3) :
    ProdBound r L (fun ℓ => sOf s1 s2 s3 ℓ / n)
      (fun ℓv => ∑ i, sOf L1 L2 L3 (ℓv i) / (n * sOf s1 s2 s3 (ℓv i)))
      (r * smax ^ (r - 1) * (L2 + L3 + L1 * sodd) / (n : ℝ) ^ (r + 1)) := by
  intro ℓv _ heven
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsp : ∀ ℓ, 0 < sOf s1 s2 s3 ℓ := sOf_pos hs1 hs2 hs3
  have hs0 : ∀ ℓ, 0 ≤ sOf s1 s2 s3 ℓ := fun ℓ => (hsp ℓ).le
  have hsm : ∀ ℓ, sOf s1 s2 s3 ℓ ≤ smax := sOf_le h1 h2 h3
  have hsmax0 : 0 ≤ smax := by linarith
  have hsodd0 : 0 ≤ sodd := by linarith
  -- rewrite as `n^{−(r+1)} Σ_k L(ℓ_k) Π_{i≠k} s(ℓ_i)`
  have hterm : ∀ k : Fin r, (∏ i, sOf s1 s2 s3 (ℓv i) / n) * (sOf L1 L2 L3 (ℓv k) / (n * sOf s1 s2 s3 (ℓv k))) =
      sOf L1 L2 L3 (ℓv k) * (∏ i ∈ univ.erase k, sOf s1 s2 s3 (ℓv i)) / (n : ℝ) ^ (r + 1) := fun k => by
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, ← mul_prod_erase _ _ (mem_univ k)]
    have := hsp (ℓv k)
    field_simp
    ring
  -- each term
  have hbound : ∀ k : Fin r, sOf L1 L2 L3 (ℓv k) * (∏ i ∈ univ.erase k, sOf s1 s2 s3 (ℓv i)) ≤
      smax ^ (r - 1) * (L2 + L3 + L1 * sodd) := fun k => by
    have hcard : (univ.erase k).card = r - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have hP : ∏ i ∈ univ.erase k, sOf s1 s2 s3 (ℓv i) ≤ smax ^ (r - 1) := by
      rw [← hcard]; exact prod_le_smax _ _ (fun i _ => hs0 _) (fun i _ => hsm _)
    have hP0 : 0 ≤ ∏ i ∈ univ.erase k, sOf s1 s2 s3 (ℓv i) := prod_nonneg fun i _ => hs0 _
    have hpow0 : 0 ≤ smax ^ (r - 1) := pow_nonneg hsmax0 _
    by_cases hk1 : ℓv k = 1
    · -- another odd entry
      have e1 : sOf L1 L2 L3 (ℓv k) = L1 := by simp [sOf, hk1]
      obtain ⟨i₀, hi₀, hodd⟩ := exists_odd_other ℓv heven hk1
      have hi₀m : i₀ ∈ univ.erase k := mem_erase.2 ⟨hi₀, mem_univ _⟩
      rw [e1, ← mul_prod_erase _ _ hi₀m]
      have hcard2 : ((univ.erase k).erase i₀).card = r - 1 - 1 := by rw [card_erase_of_mem hi₀m, hcard]
      have hQ : ∏ i ∈ (univ.erase k).erase i₀, sOf s1 s2 s3 (ℓv i) ≤ smax ^ (r - 1 - 1) := by
        rw [← hcard2]; exact prod_le_smax _ _ (fun i _ => hs0 _) (fun i _ => hsm _)
      have hQ0 : 0 ≤ ∏ i ∈ (univ.erase k).erase i₀, sOf s1 s2 s3 (ℓv i) := prod_nonneg fun i _ => hs0 _
      have hodd' := sOf_odd (s2 := s2) ho1 ho3 hodd
      have hpow : smax ^ (r - 1 - 1) ≤ smax ^ (r - 1) := pow_le_pow_right₀ hsmax1 (by omega)
      calc L1 * (sOf s1 s2 s3 (ℓv i₀) * ∏ i ∈ (univ.erase k).erase i₀, sOf s1 s2 s3 (ℓv i))
          ≤ L1 * (sodd * smax ^ (r - 1)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hodd' (hQ.trans hpow) hQ0 hsodd0) hL1
        _ ≤ smax ^ (r - 1) * (L2 + L3 + L1 * sodd) := by nlinarith [mul_nonneg hpow0 hL2, mul_nonneg hpow0 hL3]
    · by_cases hk2 : ℓv k = 2
      · have e2 : sOf L1 L2 L3 (ℓv k) = L2 := by simp [sOf, hk2]
        rw [e2]
        nlinarith [mul_le_mul_of_nonneg_left hP hL2, mul_nonneg hpow0 hL3, mul_nonneg hpow0 (mul_nonneg hL1 hsodd0)]
      · have e3 : sOf L1 L2 L3 (ℓv k) = L3 := by simp [sOf, hk1, hk2]
        rw [e3]
        nlinarith [mul_le_mul_of_nonneg_left hP hL3, mul_nonneg hpow0 hL2, mul_nonneg hpow0 (mul_nonneg hL1 hsodd0)]
  rw [mul_sum, sum_congr rfl fun k _ => hterm k, ← sum_div]
  rw [div_le_div_iff_of_pos_right (by positivity)]
  calc ∑ k : Fin r, sOf L1 L2 L3 (ℓv k) * ∏ i ∈ univ.erase k, sOf s1 s2 s3 (ℓv i)
      ≤ ∑ _k : Fin r, smax ^ (r - 1) * (L2 + L3 + L1 * sodd) := sum_le_sum fun k _ => hbound k
    _ = r * smax ^ (r - 1) * (L2 + L3 + L1 * sodd) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **`ProdBound` for the change of forms.** -/
theorem prodBound_forms {r : ℕ} (L : ℕ) {n : ℕ} (hn : 1 ≤ n) {s1 s2 s3 smax : ℝ} (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (hs3 : 0 ≤ s3) (h1 : s1 ≤ smax) (h2 : s2 ≤ smax) (h3 : s3 ≤ smax) :
    ProdBound r L (fun ℓ => sOf s1 s2 s3 ℓ / n) (fun _ => 1) (smax ^ r / (n : ℝ) ^ r) := by
  intro ℓv _ _
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mul_one, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have := prod_le_smax univ (fun i => sOf s1 s2 s3 (ℓv i)) (fun i _ => sOf_nonneg hs1 hs2 hs3 _)
    (fun i _ => sOf_le h1 h2 h3 _)
  rwa [card_univ, Fintype.card_fin] at this

/-- **The cumulant comparison.** -/
theorem tile_cmp (r ℓhat : ℕ) (hr : 1 ≤ r) (hℓ : 2 ≤ ℓhat) (A : ℝ) :
    ∃ K₁ K₂ : ℝ, ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (b b' : Fin n × Fin n → Fin n → ℂ)
      (c c' : ℕ → Fin n → Fin n → ℂ) (J : Finset (Fin n)) (s1 s2 s3 smax sodd L1 L2 L3 : ℝ),
      1 ≤ n → S.PosDef → 0 ≤ A →
      (∀ p q, ‖covL S (b p) (b q)‖ ≤ A * gK p q) → (∀ p q, ‖covL S (b' p) (b' q)‖ ≤ A * gK p q) →
      (∀ p q, ‖covL S (b p) (b q) - covL S (b' p) (b' q)‖ ≤ A * gK p q *
        ((if p.1 ∈ J then 1 else 0) + (if p.2 ∈ J then 1 else 0) + (if q.1 ∈ J then 1 else 0) +
          (if q.2 ∈ J then 1 else 0) + J.card / n)) →
      0 < s1 → 0 < s2 → 0 < s3 → 1 ≤ smax → s1 ≤ smax → s2 ≤ smax → s3 ≤ smax → s1 ≤ sodd → s3 ≤ sodd →
      CoefBounds ℓhat c (fun ℓ => sOf s1 s2 s3 ℓ / n) → CoefBounds ℓhat c' (fun ℓ => sOf s1 s2 s3 ℓ / n) →
      ∑ j, ‖c 1 j j - c' 1 j j‖ ≤ L1 → ∑ j, ‖c 2 j j - c' 2 j j‖ ≤ L2 →
      ∑ j, ∑ k ∈ univ.filter (j < ·), ‖c 2 j k - c' 2 j k‖ ≤ L2 →
      (∀ ℓ ∈ Icc 3 ℓhat, ∑ j, ∑ k ∈ univ.filter (j < ·), ‖c ℓ j k - c' ℓ j k‖ ≤ L3) → 0 ≤ L3 →
        ‖kappaPoly S (linPoly b ℓhat c) r - kappaPoly S (linPoly b' ℓhat c') r‖ ≤
          K₁ * smax ^ r * J.card + K₂ * (r * smax ^ (r - 1) * (L2 + L3 + L1 * sodd)) := by
  obtain ⟨K₁, hK₁⟩ := cumdiff_forms r ℓhat hr A
  obtain ⟨K₂, hK₂⟩ := cumdiff_coef_lin r ℓhat hr hℓ A
  refine ⟨K₁, K₂, fun n S b b' c c' J s1 s2 s3 smax sodd L1 L2 L3 hn hS hA hcb hcb' hcd hs1 hs2 hs3 hsmax1
    h1 h2 h3 ho1 ho3 hc hc' hd1 hd2 hd2' hd3 hL3 => ?_⟩
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hL1 : 0 ≤ L1 := (sum_nonneg fun _ _ => norm_nonneg _).trans hd1
  have hL2 : 0 ≤ L2 := (sum_nonneg fun _ _ => norm_nonneg _).trans hd2
  have hCb : ∀ ℓ, 0 ≤ sOf s1 s2 s3 ℓ / n := fun ℓ =>
    div_nonneg (sOf_nonneg hs1.le hs2.le hs3.le ℓ) hnr.le
  -- the forms
  have eF := hK₁ n S b b' c (fun ℓ => sOf s1 s2 s3 ℓ / n) (smax ^ r / (n : ℝ) ^ r) J hn hS hA hcb hcb' hcd hCb hc
    (prodBound_forms (max ℓhat 2) hn hs1.le hs2.le hs3.le h1 h2 h3)
  -- the coefficients
  set μ : ℕ → ℝ := fun ℓ => sOf L1 L2 L3 ℓ / (n * sOf s1 s2 s3 ℓ) with hμ
  have hμ0 : ∀ ℓ, 0 ≤ μ ℓ := fun ℓ =>
    div_nonneg (sOf_nonneg hL1 hL2 hL3 ℓ) (mul_nonneg hnr.le (sOf_nonneg hs1.le hs2.le hs3.le ℓ))
  have hμe : ∀ ℓ, μ ℓ * (n : ℝ) ^ 2 * (sOf s1 s2 s3 ℓ / n) = sOf L1 L2 L3 ℓ := fun ℓ => by
    have := sOf_pos hs1 hs2 hs3 ℓ
    simp only [hμ]; field_simp
  have eC := hK₂ n S b' c c' (fun ℓ => sOf s1 s2 s3 ℓ / n) μ
    (r * smax ^ (r - 1) * (L2 + L3 + L1 * sodd) / (n : ℝ) ^ (r + 1)) hn hS hA hcb' hCb hμ0 hc hc'
    (by rw [hμe 1]; simpa [sOf] using hd1) (by rw [hμe 2]; simpa [sOf] using hd2)
    (fun ℓ hl => by
      rw [hμe ℓ]
      rcases (mem_Icc.1 hl) with ⟨hl2, hl3⟩
      by_cases h2' : ℓ = 2
      · subst h2'; simpa [sOf] using hd2'
      · have := hd3 ℓ (mem_Icc.2 ⟨by omega, hl3⟩)
        simpa [sOf, show ℓ ≠ 1 by omega, h2'] using this)
    (prodBound_coef hr (max ℓhat 2) hn hs1 hs2 hs3 hsmax1 h1 h2 h3 ho1 ho3 hL1 hL2 hL3)
  calc ‖kappaPoly S (linPoly b ℓhat c) r - kappaPoly S (linPoly b' ℓhat c') r‖
      ≤ ‖kappaPoly S (linPoly b ℓhat c) r - kappaPoly S (linPoly b' ℓhat c) r‖ +
          ‖kappaPoly S (linPoly b' ℓhat c) r - kappaPoly S (linPoly b' ℓhat c') r‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ K₁ * (n : ℝ) ^ (r + 1) * (smax ^ r / (n : ℝ) ^ r) * (J.card / n) +
          K₂ * (n : ℝ) ^ (r + 1) * (r * smax ^ (r - 1) * (L2 + L3 + L1 * sodd) / (n : ℝ) ^ (r + 1)) :=
        add_le_add eF eC
    _ = K₁ * smax ^ r * J.card + K₂ * (r * smax ^ (r - 1) * (L2 + L3 + L1 * sodd)) := by
        field_simp
        ring

end IBoundAux

end RegularSampling.IM
