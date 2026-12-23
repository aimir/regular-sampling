/-
  JOINT-λ (full_proof.md IV.4): many vertices of `R_m` deviating together is rare. Same-sign reduction to `k₀`
  vertices `J`, the identity `Σ_{j∈J} y_j(m) = Σ_j X_j` with `X_j` the weighted count of row `j`'s new neighbours
  (weight 2 for later rows of `J`), then RD (`rd_main`) and the product-law MGF.
-/
import RegularSampling.Full.KFold

namespace RegularSampling

namespace Rare

open Finset RegNode RowDom FullParams

variable {n : ℕ}

/-! ### The weighted row count -/

/-- `X_j(N) = |N ∩ (R_m ∖ J)| + 2 |N ∩ {i ∈ J : j < i}|`. -/
def Xw (m : ℕ) (J : Finset (Fin n)) (j : Fin n) (N : Finset (Fin n)) : ℕ :=
  (N ∩ (suffix n m \ J)).card + 2 * (N ∩ J.filter (j < ·)).card

theorem sum_later_eq (J : Finset (Fin n)) (G : Fin n → Fin n → Bool) (hs : ∀ i j, G i j = G j i) :
    ∑ j ∈ J, (nbhd G j ∩ J.filter (j < ·)).card = ∑ j ∈ J, (nbhd G j ∩ J.filter (· < j)).card := by
  classical
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := J) (t := J)
    (r := fun a b => a < b ∧ G a b = true)
  convert h using 2 with a _ b _
  · congr 1; ext x; simp only [nbhd, mem_inter, mem_filter, mem_univ, true_and, bipartiteAbove]; tauto
  · congr 1; ext x; simp only [nbhd, mem_inter, mem_filter, mem_univ, true_and, bipartiteBelow]
    rw [hs b x]; tauto

theorem sum_card_later (J : Finset (Fin n)) :
    2 * ∑ j ∈ J, (J.filter (j < ·)).card = J.card * (J.card - 1) := by
  classical
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := J) (t := J) (r := fun a b => a < b)
  have h1 : ∑ j ∈ J, (J.filter (j < ·)).card = ∑ j ∈ J, (J.filter (· < j)).card := h
  have h2 : ∀ j ∈ J, (J.filter (· < j)).card + (J.filter (j < ·)).card = J.card - 1 := by
    intro j hj
    rw [← card_erase_of_mem hj, ← card_union_of_disjoint]
    · congr 1; ext x
      simp only [mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
        · exact ⟨ne_of_lt h, hx⟩
        · exact ⟨ne_of_gt h, hx⟩
      · rintro ⟨hne, hx⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    · exact disjoint_filter.2 fun x _ h1 h2 => lt_asymm h1 h2
  calc 2 * ∑ j ∈ J, (J.filter (j < ·)).card
      = ∑ j ∈ J, ((J.filter (· < j)).card + (J.filter (j < ·)).card) := by
        rw [sum_add_distrib, ← h1]; ring
    _ = ∑ j ∈ J, (J.card - 1) := sum_congr rfl h2
    _ = J.card * (J.card - 1) := by rw [sum_const, smul_eq_mul]

/-- `Σ_{j ∈ J} y_j(m) = Σ_{j ∈ J} X_j(N(j))` for `J ⊆ R_m`: an edge inside `J` is counted twice, at the earlier
endpoint. -/
theorem sum_yk_eq {d m : ℕ} {G : Fin n → Fin n → Bool} (hG : G ∈ regAdj n d) {J : Finset (Fin n)}
    (hJ : J ⊆ suffix n m) : ∑ j ∈ J, yk G j m = ∑ j ∈ J, Xw m J j (nbhd G j) := by
  classical
  have hG' : IsRegAdj n d G := by simpa [regAdj] using hG
  have hsplit : ∀ j ∈ J, yk G j m = (nbhd G j ∩ (suffix n m \ J)).card +
      (nbhd G j ∩ J.filter (· < j)).card + (nbhd G j ∩ J.filter (j < ·)).card := by
    intro j hj
    rw [yk_eq_nbhd]
    have he : (suffix n m).erase j = ((suffix n m \ J) ∪ J.filter (· < j)) ∪ J.filter (j < ·) := by
      ext x
      simp only [mem_erase, mem_union, mem_sdiff, mem_filter]
      constructor
      · rintro ⟨hne, hx⟩
        by_cases hxJ : x ∈ J
        · rcases lt_or_gt_of_ne hne with h | h
          · exact Or.inl (Or.inr ⟨hxJ, h⟩)
          · exact Or.inr ⟨hxJ, h⟩
        · exact Or.inl (Or.inl ⟨hx, hxJ⟩)
      · rintro ((⟨hx, hxJ⟩ | ⟨hxJ, h⟩) | ⟨hxJ, h⟩)
        · exact ⟨fun e => hxJ (e ▸ hj), hx⟩
        · exact ⟨ne_of_lt h, hJ hxJ⟩
        · exact ⟨ne_of_gt h, hJ hxJ⟩
    have dAB : Disjoint (suffix n m \ J) (J.filter (· < j)) :=
      disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx).2 (mem_filter.1 hx').1
    have dAC : Disjoint (suffix n m \ J) (J.filter (j < ·)) :=
      disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx).2 (mem_filter.1 hx').1
    have dBC : Disjoint (J.filter (· < j)) (J.filter (j < ·)) :=
      disjoint_left.2 fun x hx hx' => lt_asymm (mem_filter.1 hx).2 (mem_filter.1 hx').2
    rw [he, inter_union_distrib_left, inter_union_distrib_left,
      card_union_of_disjoint (Disjoint.mono (union_subset_union inter_subset_right inter_subset_right)
        inter_subset_right (disjoint_union_left.2 ⟨dAC, dBC⟩)),
      card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right dAB)]
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib, ← sum_later_eq J G hG'.1]
  unfold Xw
  rw [sum_add_distrib, ← mul_sum]; ring

/-! ### One row -/

/-- **The MGF of one row's weighted count** under the product law at a node exposing `j ∈ J ⊆ R_m`. -/
theorem joint_row {d s m : ℕ} {J : Finset (Fin n)} {j : Fin n} (hms : m ≤ s) (hJ : J ⊆ suffix n m) (hj : j ∈ J)
    {w : RegNode n} (hres : w.residual = suffix n s \ J.filter (· < j)) (θ : ℝ) :
    prodE (w.residual.erase j) (pEdge d w j) (fun S => Real.exp (θ * Xw m J j (S ∪ eRow w j))) ≤
      Real.exp (∑ i ∈ suffix n m \ J, pEdge d w j i * (Real.exp θ - 1) +
        ∑ i ∈ J.filter (j < ·), pEdge d w j i * (Real.exp (2 * θ) - 1)) := by
  classical
  have hms' := suffix_mono (n := n) hms
  have h₁ : suffix n m \ J ⊆ w.residual.erase j := fun i hi => by
    obtain ⟨him, hiJ⟩ := mem_sdiff.1 hi
    rw [hres]
    exact mem_erase.2 ⟨fun e => hiJ (e ▸ hj), mem_sdiff.2 ⟨hms' him, fun h => hiJ (mem_filter.1 h).1⟩⟩
  have h₂ : J.filter (j < ·) ⊆ w.residual.erase j := fun i hi => by
    obtain ⟨hiJ, hji⟩ := mem_filter.1 hi
    rw [hres]
    exact mem_erase.2 ⟨ne_of_gt hji, mem_sdiff.2 ⟨hms' (hJ hiJ), fun h => lt_asymm hji (mem_filter.1 h).2⟩⟩
  have hd : Disjoint (suffix n m \ J) (J.filter (j < ·)) :=
    disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx).2 (mem_filter.1 hx').1
  have hp01 : ∀ i ∈ w.residual.erase j, 0 ≤ pEdge d w j i ∧ pEdge d w j i ≤ 1 := fun i _ =>
    ⟨(logistic_pos _).le, (logistic_lt_one _).le⟩
  -- the exposed part of the row does not meet `T₁ ∪ T₂`
  have hE : ∀ T ⊆ w.residual.erase j, ∀ S, (S ∪ eRow w j) ∩ T = S ∩ T := by
    intro T hT S
    ext x
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hx | hx, hxT⟩
      · exact ⟨hx, hxT⟩
      · exfalso
        have h1 : x ∈ w.E := (mem_filter.1 hx).1
        have h2 := (mem_erase.1 (hT hxT)).2
        simp [RegNode.residual, h1] at h2
    · rintro ⟨hx, hxT⟩; exact ⟨Or.inl hx, hxT⟩
  have hle : ∀ S ⊆ w.residual.erase j, Real.exp (θ * Xw m J j (S ∪ eRow w j)) ≤
      Real.exp (θ * (S ∩ (suffix n m \ J)).card + 2 * θ * (S ∩ J.filter (j < ·)).card) := by
    intro S _
    unfold Xw
    rw [hE _ h₁, hE _ h₂]
    push_cast; ring_nf; exact le_rfl
  exact (prodE_mono hp01 hle).trans (prodE_two h₁ h₂ hd hp01 θ (2 * θ))

/-! ### One set `J` -/

theorem card_suffix_sdiff {m : ℕ} (hmn : m ≤ n) {J : Finset (Fin n)} (hJ : J ⊆ suffix n m) :
    ((suffix n m \ J).card : ℝ) = (m : ℝ) - J.card := by
  rw [card_sdiff_of_subset hJ, card_suffix hmn]
  have : J.card ≤ m := by rw [← card_suffix hmn]; exact card_le_card hJ
  push_cast [this]; ring

theorem sum_later_real (J : Finset (Fin n)) :
    ∑ j ∈ J, ((J.filter (j < ·)).card : ℝ) = (J.card : ℝ) * ((J.card : ℝ) - 1) / 2 := by
  have h := sum_card_later J
  rcases Nat.eq_zero_or_pos J.card with h0 | h0
  · rw [card_eq_zero.1 h0]; simp
  · have : ((2 * ∑ j ∈ J, (J.filter (j < ·)).card : ℕ) : ℝ) = ((J.card * (J.card - 1) : ℕ) : ℝ) := by rw [h]
    push_cast [show 1 ≤ J.card from h0] at this
    linarith

open Classical in
/-- **JOINT, one set, upper deviations** (Markov with `e^{θ Σ X_j}` and RD). -/
theorem joint_J_pos {σ B K₃ ε η₁ : ℝ} {m₀ : ℕ} (hRD : RDConcl σ B K₃ ε η₁ m₀) {d m s : ℕ}
    (h2 : 2 * d ≤ n - 1) (hm : m₀ ≤ m) (hms : m ≤ s) (hsn : s ≤ n) (hBm : B * (m : ℝ) ^ σ ≤ Dk n d m)
    {J : Finset (Fin n)} (hJm : J ⊆ suffix n m) (hJc : (J.card : ℝ) ≤ η₁ * Dk n d s)
    {θ : ℝ} (hθ : 0 ≤ θ) (a : ℝ) :
    (cnt n d (fun A => Typ d η₁ s A ∧ a ≤ ∑ j ∈ J, (yk A j m : ℝ)) : ℝ) ≤
      (2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1)) ^ J.card *
        Real.exp (-(θ * a) + (1 + ε) * lamR n d * ((J.card : ℝ) * ((m : ℝ) - J.card) * (Real.exp θ - 1) +
          (J.card : ℝ) * ((J.card : ℝ) - 1) / 2 * (Real.exp (2 * θ) - 1))) * (regAdj n d).card := by
  set Cs := 2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1) with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  have hmn : m ≤ n := hms.trans hsn
  have hJs : J ⊆ suffix n s := hJm.trans (suffix_mono hms)
  set f : Fin n → Finset (Fin n) → ℝ := fun j N => Real.exp (θ * Xw m J j N) with hf
  set b : Fin n → ℝ := fun j => Cs * Real.exp ((1 + ε) * lamR n d *
    (((m : ℝ) - J.card) * (Real.exp θ - 1) + (J.filter (j < ·)).card * (Real.exp (2 * θ) - 1))) with hb
  have hmain := hRD n d h2 m s hm hms hsn hBm J hJs hJc f b (fun _ _ => (Real.exp_pos _).le)
    (fun _ => by simp only [hb]; positivity) (fun j hj w hres hpE => by
      have hr := joint_row (d := d) hms hJm hj hres θ
      have hup1 := sum_exp_upper (T := suffix n m \ J) (p := pEdge d w j) (phi := (1 + ε) * lamR n d)
        (fun i hi => (hpE i (by
          obtain ⟨him, hiJ⟩ := mem_sdiff.1 hi
          rw [hres]
          exact mem_erase.2 ⟨fun e => hiJ (e ▸ hj),
            mem_sdiff.2 ⟨suffix_mono hms him, fun h => hiJ (mem_filter.1 h).1⟩⟩)).2.1) hθ
      have hup2 := sum_exp_upper (T := J.filter (j < ·)) (p := pEdge d w j) (phi := (1 + ε) * lamR n d)
        (fun i hi => (hpE i (by
          obtain ⟨hiJ, hji⟩ := mem_filter.1 hi
          rw [hres]
          exact mem_erase.2 ⟨ne_of_gt hji,
            mem_sdiff.2 ⟨suffix_mono hms (hJm hiJ), fun h => lt_asymm hji (mem_filter.1 h).2⟩⟩)).2.1)
        (by linarith : (0 : ℝ) ≤ 2 * θ)
      rw [card_suffix_sdiff hmn hJm] at hup1
      calc Cs * prodE (w.residual.erase j) (pEdge d w j) (fun S => f j (S ∪ eRow w j))
          ≤ Cs * Real.exp ((1 + ε) * lamR n d * ((m : ℝ) - J.card) * (Real.exp θ - 1) +
              (1 + ε) * lamR n d * (J.filter (j < ·)).card * (Real.exp (2 * θ) - 1)) :=
            mul_le_mul_of_nonneg_left (hr.trans (Real.exp_le_exp.2 (by linarith))) hCs0
        _ = b j := by simp only [hb]; congr 2; ring)
  have hN : (0 : ℝ) ≤ (regAdj n d).card := by positivity
  rw [cnt_eq_sum]
  calc ∑ G ∈ regAdj n d, (if Typ d η₁ s G ∧ a ≤ ∑ j ∈ J, (yk G j m : ℝ) then (1 : ℝ) else 0)
      ≤ ∑ G ∈ regAdj n d, Real.exp (-(θ * a)) * (if Typ d η₁ s G then ∏ j ∈ J, f j (nbhd G j) else 0) := by
        refine sum_le_sum fun G hG => ?_
        have hsum : ∑ j ∈ J, (yk G j m : ℝ) = ∑ j ∈ J, (Xw m J j (nbhd G j) : ℝ) := by
          exact_mod_cast sum_yk_eq hG hJm
        have hprod : Real.exp (-(θ * a)) * ∏ j ∈ J, f j (nbhd G j) =
            Real.exp (θ * (∑ j ∈ J, (Xw m J j (nbhd G j) : ℝ) - a)) := by
          simp only [hf]; rw [← Real.exp_sum, ← Real.exp_add, ← mul_sum]; congr 1; ring
        by_cases hT : Typ d η₁ s G
        · rw [if_pos hT, hprod]
          split_ifs with h
          · exact Real.one_le_exp (mul_nonneg hθ (by linarith [h.2]))
          · exact (Real.exp_pos _).le
        · rw [if_neg hT, if_neg fun h => hT h.1, mul_zero]
    _ = Real.exp (-(θ * a)) * ∑ G ∈ regAdj n d, (if Typ d η₁ s G then ∏ j ∈ J, f j (nbhd G j) else 0) := by
        rw [mul_sum]
    _ ≤ Real.exp (-(θ * a)) * ((∏ j ∈ J, b j) * (regAdj n d).card) :=
        mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le
    _ = _ := by
        simp only [hb]
        rw [prod_mul_distrib, prod_const, ← Real.exp_sum]
        have hs : ∑ j ∈ J, (1 + ε) * lamR n d * (((m : ℝ) - J.card) * (Real.exp θ - 1) +
            ((J.filter (j < ·)).card : ℝ) * (Real.exp (2 * θ) - 1)) =
            (1 + ε) * lamR n d * ((J.card : ℝ) * ((m : ℝ) - J.card) * (Real.exp θ - 1) +
              (J.card : ℝ) * ((J.card : ℝ) - 1) / 2 * (Real.exp (2 * θ) - 1)) := by
          rw [← mul_sum, sum_add_distrib, sum_const, ← sum_mul, sum_later_real, nsmul_eq_mul]; ring
        rw [hs, Real.exp_add]; ring

open Classical in
/-- **JOINT, one set, lower deviations** (Markov with `e^{−θ Σ X_j}` and RD). -/
theorem joint_J_neg {σ B K₃ ε η₁ : ℝ} {m₀ : ℕ} (hRD : RDConcl σ B K₃ ε η₁ m₀) {d m s : ℕ}
    (h2 : 2 * d ≤ n - 1) (hm : m₀ ≤ m) (hms : m ≤ s) (hsn : s ≤ n) (hBm : B * (m : ℝ) ^ σ ≤ Dk n d m)
    {J : Finset (Fin n)} (hJm : J ⊆ suffix n m) (hJc : (J.card : ℝ) ≤ η₁ * Dk n d s)
    {θ : ℝ} (hθ : 0 ≤ θ) (a : ℝ) :
    (cnt n d (fun A => Typ d η₁ s A ∧ ∑ j ∈ J, (yk A j m : ℝ) ≤ a) : ℝ) ≤
      (2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1)) ^ J.card *
        Real.exp (θ * a + (1 - ε) * lamR n d * ((J.card : ℝ) * ((m : ℝ) - J.card) * (Real.exp (-θ) - 1) +
          (J.card : ℝ) * ((J.card : ℝ) - 1) / 2 * (Real.exp (2 * -θ) - 1))) * (regAdj n d).card := by
  set Cs := 2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1) with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  have hmn : m ≤ n := hms.trans hsn
  have hJs : J ⊆ suffix n s := hJm.trans (suffix_mono hms)
  set f : Fin n → Finset (Fin n) → ℝ := fun j N => Real.exp (-θ * Xw m J j N) with hf
  set b : Fin n → ℝ := fun j => Cs * Real.exp ((1 - ε) * lamR n d *
    (((m : ℝ) - J.card) * (Real.exp (-θ) - 1) + (J.filter (j < ·)).card * (Real.exp (2 * -θ) - 1))) with hb
  have hmain := hRD n d h2 m s hm hms hsn hBm J hJs hJc f b (fun _ _ => (Real.exp_pos _).le)
    (fun _ => by simp only [hb]; positivity) (fun j hj w hres hpE => by
      have hr := joint_row (d := d) hms hJm hj hres (-θ)
      have hup1 := sum_exp_lower (T := suffix n m \ J) (p := pEdge d w j) (plo := (1 - ε) * lamR n d)
        (fun i hi => (hpE i (by
          obtain ⟨him, hiJ⟩ := mem_sdiff.1 hi
          rw [hres]
          exact mem_erase.2 ⟨fun e => hiJ (e ▸ hj),
            mem_sdiff.2 ⟨suffix_mono hms him, fun h => hiJ (mem_filter.1 h).1⟩⟩)).1) (by linarith : -θ ≤ 0)
      have hup2 := sum_exp_lower (T := J.filter (j < ·)) (p := pEdge d w j) (plo := (1 - ε) * lamR n d)
        (fun i hi => (hpE i (by
          obtain ⟨hiJ, hji⟩ := mem_filter.1 hi
          rw [hres]
          exact mem_erase.2 ⟨ne_of_gt hji,
            mem_sdiff.2 ⟨suffix_mono hms (hJm hiJ), fun h => lt_asymm hji (mem_filter.1 h).2⟩⟩)).1)
        (by linarith : 2 * -θ ≤ 0)
      rw [card_suffix_sdiff hmn hJm] at hup1
      calc Cs * prodE (w.residual.erase j) (pEdge d w j) (fun S => f j (S ∪ eRow w j))
          ≤ Cs * Real.exp ((1 - ε) * lamR n d * ((m : ℝ) - J.card) * (Real.exp (-θ) - 1) +
              (1 - ε) * lamR n d * (J.filter (j < ·)).card * (Real.exp (2 * -θ) - 1)) :=
            mul_le_mul_of_nonneg_left (hr.trans (Real.exp_le_exp.2 (by linarith))) hCs0
        _ = b j := by simp only [hb]; congr 2; ring)
  have hN : (0 : ℝ) ≤ (regAdj n d).card := by positivity
  rw [cnt_eq_sum]
  calc ∑ G ∈ regAdj n d, (if Typ d η₁ s G ∧ ∑ j ∈ J, (yk G j m : ℝ) ≤ a then (1 : ℝ) else 0)
      ≤ ∑ G ∈ regAdj n d, Real.exp (θ * a) * (if Typ d η₁ s G then ∏ j ∈ J, f j (nbhd G j) else 0) := by
        refine sum_le_sum fun G hG => ?_
        have hsum : ∑ j ∈ J, (yk G j m : ℝ) = ∑ j ∈ J, (Xw m J j (nbhd G j) : ℝ) := by
          exact_mod_cast sum_yk_eq hG hJm
        have hprod : Real.exp (θ * a) * ∏ j ∈ J, f j (nbhd G j) =
            Real.exp (θ * (a - ∑ j ∈ J, (Xw m J j (nbhd G j) : ℝ))) := by
          simp only [hf]; rw [← Real.exp_sum, ← Real.exp_add, ← mul_sum]; congr 1; ring
        by_cases hT : Typ d η₁ s G
        · rw [if_pos hT, hprod]
          split_ifs with h
          · exact Real.one_le_exp (mul_nonneg hθ (by linarith [h.2]))
          · exact (Real.exp_pos _).le
        · rw [if_neg hT, if_neg fun h => hT h.1, mul_zero]
    _ = Real.exp (θ * a) * ∑ G ∈ regAdj n d, (if Typ d η₁ s G then ∏ j ∈ J, f j (nbhd G j) else 0) := by
        rw [mul_sum]
    _ ≤ Real.exp (θ * a) * ((∏ j ∈ J, b j) * (regAdj n d).card) :=
        mul_le_mul_of_nonneg_left hmain (Real.exp_pos _).le
    _ = _ := by
        simp only [hb]
        rw [prod_mul_distrib, prod_const, ← Real.exp_sum]
        have hs : ∑ j ∈ J, (1 - ε) * lamR n d * (((m : ℝ) - J.card) * (Real.exp (-θ) - 1) +
            ((J.filter (j < ·)).card : ℝ) * (Real.exp (2 * -θ) - 1)) =
            (1 - ε) * lamR n d * ((J.card : ℝ) * ((m : ℝ) - J.card) * (Real.exp (-θ) - 1) +
              (J.card : ℝ) * ((J.card : ℝ) - 1) / 2 * (Real.exp (2 * -θ) - 1)) := by
          rw [← mul_sum, sum_add_distrib, sum_const, ← sum_mul, sum_later_real, nsmul_eq_mul]; ring
        rw [hs, Real.exp_add]; ring

/-! ### Arithmetic -/

theorem exp_sub_one_le {x : ℝ} (hx : |x| ≤ 1) : Real.exp x - 1 ≤ x + x ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le hx
  rw [abs_le] at this; linarith [this.2]

theorem joint_exp_pos {l D k m η : ℝ} (hl : 0 ≤ l) (hD : D = l * (m - 1)) (hD0 : 0 ≤ D) (hk0 : 0 ≤ k) (hkm : k ≤ m)
    (hkk : 0 ≤ k * (k - 1)) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    -(η / 8 * (k * (1 + η) * D)) + (1 + η / 8) * l * (k * (m - k) * (Real.exp (η / 8) - 1) +
      k * (k - 1) / 2 * (Real.exp (2 * (η / 8)) - 1)) ≤ -(k * η ^ 2 * D / 40) := by
  have e1 := exp_sub_one_le (x := η / 8) (by rw [abs_of_pos (by positivity)]; linarith)
  have e2 := exp_sub_one_le (x := 2 * (η / 8)) (by rw [abs_of_pos (by positivity)]; linarith)
  set θ := η / 8 with hθ
  have hθ0 : 0 < θ := by positivity
  have hkmk : 0 ≤ k * (m - k) := mul_nonneg hk0 (by linarith)
  -- the bracket is at most `(θ + 2θ²) k (m − 1)`
  have hbr : k * (m - k) * (Real.exp θ - 1) + k * (k - 1) / 2 * (Real.exp (2 * θ) - 1) ≤
      (θ + 2 * θ ^ 2) * (k * (m - 1)) := by
    have h1 : k * (m - k) * (Real.exp θ - 1) ≤ k * (m - k) * (θ + 2 * θ ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hkmk
    have h2 : k * (k - 1) / 2 * (Real.exp (2 * θ) - 1) ≤ k * (k - 1) / 2 * (2 * θ + (2 * θ) ^ 2) :=
      mul_le_mul_of_nonneg_left e2 (by linarith)
    nlinarith
  have hkD : 0 ≤ k * D := mul_nonneg hk0 hD0
  calc -(θ * (k * (1 + η) * D)) + (1 + θ) * l * (k * (m - k) * (Real.exp θ - 1) +
        k * (k - 1) / 2 * (Real.exp (2 * θ) - 1))
      ≤ -(θ * (k * (1 + η) * D)) + (1 + θ) * l * ((θ + 2 * θ ^ 2) * (k * (m - 1))) := by
        gcongr
    _ = θ * (k * D) * (-η + θ + 2 * θ + 2 * θ ^ 2) := by rw [hD]; ring
    _ ≤ θ * (k * D) * (-(19 / 32) * η) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hθ]; nlinarith
    _ = -(19 / 256) * (k * η ^ 2 * D) := by rw [hθ]; ring
    _ ≤ -(k * η ^ 2 * D / 40) := by nlinarith [sq_nonneg η]

theorem joint_exp_neg {l D k m η : ℝ} (hl : 0 ≤ l) (hD : D = l * (m - 1)) (hD0 : 0 ≤ D) (hk0 : 0 ≤ k) (hkm : k ≤ m)
    (hkk : 0 ≤ k * (k - 1)) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    η / 8 * (k * (1 - η) * D) + (1 - η / 8) * l * (k * (m - k) * (Real.exp (-(η / 8)) - 1) +
      k * (k - 1) / 2 * (Real.exp (2 * -(η / 8)) - 1)) ≤ -(k * η ^ 2 * D / 40) := by
  have e1 := exp_sub_one_le (x := -(η / 8)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  have e2 := exp_sub_one_le (x := 2 * -(η / 8)) (by rw [abs_of_neg (by nlinarith)]; linarith)
  set θ := η / 8 with hθ
  have hθ0 : 0 < θ := by positivity
  have hkmk : 0 ≤ k * (m - k) := mul_nonneg hk0 (by linarith)
  have hbr : k * (m - k) * (Real.exp (-θ) - 1) + k * (k - 1) / 2 * (Real.exp (2 * -θ) - 1) ≤
      (-θ + 2 * θ ^ 2) * (k * (m - 1)) := by
    have h1 : k * (m - k) * (Real.exp (-θ) - 1) ≤ k * (m - k) * (-θ + 2 * θ ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hkmk
    have h2 : k * (k - 1) / 2 * (Real.exp (2 * -θ) - 1) ≤ k * (k - 1) / 2 * (2 * -θ + (2 * -θ) ^ 2) :=
      mul_le_mul_of_nonneg_left e2 (by linarith)
    nlinarith
  have hkD : 0 ≤ k * D := mul_nonneg hk0 hD0
  have h1e : 0 ≤ (1 - θ) * l := mul_nonneg (by rw [hθ]; linarith) hl
  calc θ * (k * (1 - η) * D) + (1 - θ) * l * (k * (m - k) * (Real.exp (-θ) - 1) +
        k * (k - 1) / 2 * (Real.exp (2 * -θ) - 1))
      ≤ θ * (k * (1 - η) * D) + (1 - θ) * l * ((-θ + 2 * θ ^ 2) * (k * (m - 1))) := by
        gcongr
    _ = θ * (k * D) * (-η + θ + 2 * θ - 2 * θ ^ 2) := by rw [hD]; ring
    _ ≤ θ * (k * D) * (-(5 / 8) * η) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hθ]; nlinarith
    _ = -(5 / 64) * (k * η ^ 2 * D) := by rw [hθ]; ring
    _ ≤ -(k * η ^ 2 * D / 40) := by nlinarith [sq_nonneg η]

/-- `C(m, k) ≤ (em/k)^k`. -/
theorem choose_le_exp (m k : ℕ) (hk : 1 ≤ k) : (m.choose k : ℝ) ≤ (Real.exp 1 * m / k) ^ k := by
  have h1 := Nat.choose_le_pow_div (α := ℝ) k m
  have h2 := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (by positivity) k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  refine h1.trans ?_
  rw [div_le_iff₀ hf, div_pow, mul_pow, ← Real.exp_natCast_mul, mul_one]
  rw [div_le_iff₀ hf] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) ^ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 hm0]

/-! ### Same-sign reduction and JOINT-λ -/

/-- **Same-sign reduction.** If at least `δm/4` vertices of `R_m` deviate by more than `ηD`, then some `k₀`-subset
`J ⊆ R_m` (`k₀ ≤ ⌈δm/8⌉`) has `Σ_J y_j ≥ k₀(1 + η)D` or `Σ_J y_j ≤ k₀(1 − η)D`. -/
theorem joint_reduce {m : ℕ} {η δ D : ℝ} (k₀ : ℕ) (hk : k₀ ≤ ⌈δ * m / 8⌉₊) (G : Fin n → Fin n → Bool)
    (hev : δ * m / 4 ≤ (((suffix n m).filter fun j => η * D < |(yk G j m : ℝ) - D|).card : ℝ)) :
    ∃ J ∈ (suffix n m).powersetCard k₀, (k₀ * (1 + η) * D ≤ ∑ j ∈ J, (yk G j m : ℝ)) ∨
      (∑ j ∈ J, (yk G j m : ℝ) ≤ k₀ * (1 - η) * D) := by
  classical
  set X := (suffix n m).filter fun j => η * D < |(yk G j m : ℝ) - D| with hX
  set Xp := X.filter fun j => D < (yk G j m : ℝ)
  set Xn := X.filter fun j => ¬ D < (yk G j m : ℝ)
  have hc : (Xp.card : ℝ) + Xn.card = X.card := by exact_mod_cast card_filter_add_card_filter_not _
  have hsub : ∀ J ⊆ X, J ⊆ suffix n m := fun J hJ => hJ.trans (filter_subset _ _)
  by_cases hp : δ * m / 8 ≤ (Xp.card : ℝ)
  · obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq (hk.trans (Nat.ceil_le.2 hp))
    refine ⟨J, mem_powersetCard.2 ⟨hsub J (hJ.trans (filter_subset _ _)), hJc⟩, Or.inl ?_⟩
    have : ∀ j ∈ J, (1 + η) * D ≤ (yk G j m : ℝ) := by
      intro j hj
      have h1 := mem_filter.1 (hJ hj)
      have h2 := (mem_filter.1 h1.1).2
      rw [abs_of_pos (by linarith [h1.2])] at h2; linarith
    calc (k₀ : ℝ) * (1 + η) * D = ∑ j ∈ J, (1 + η) * D := by rw [sum_const, hJc, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum this
  · have hn : δ * m / 8 ≤ (Xn.card : ℝ) := by linarith
    obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq (hk.trans (Nat.ceil_le.2 hn))
    refine ⟨J, mem_powersetCard.2 ⟨hsub J (hJ.trans (filter_subset _ _)), hJc⟩, Or.inr ?_⟩
    have : ∀ j ∈ J, (yk G j m : ℝ) ≤ (1 - η) * D := by
      intro j hj
      have h1 := mem_filter.1 (hJ hj)
      have h2 := (mem_filter.1 h1.1).2
      push Not at h1
      rw [abs_of_nonpos (by linarith [h1.2])] at h2; linarith
    calc ∑ j ∈ J, (yk G j m : ℝ) ≤ ∑ j ∈ J, (1 - η) * D := sum_le_sum this
      _ = (k₀ : ℝ) * (1 - η) * D := by rw [sum_const, hJc, nsmul_eq_mul]; ring

/-- JOINT for one set `J` and both signs. -/
theorem joint_one_J {σ B K₃ η η₁ : ℝ} {m₀ : ℕ} (hm₀ : RDConcl σ B K₃ (η / 8) η₁ m₀) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {d m s : ℕ} (h2 : 2 * d ≤ n - 1) (hm : m₀ ≤ m) (hms : m ≤ s) (hsn : s ≤ n) (hBm : B * (m : ℝ) ^ σ ≤ Dk n d m)
    (hm1 : 1 ≤ m) {k₀ : ℕ} (hk1 : 1 ≤ k₀) (hkη : (k₀ : ℝ) ≤ η₁ * Dk n d s)
    {J : Finset (Fin n)} (hJ : J ∈ (suffix n m).powersetCard k₀) :
    (cnt n d (fun A => Typ d η₁ s A ∧ (k₀ : ℝ) * (1 + η) * Dk n d m ≤ ∑ j ∈ J, (yk A j m : ℝ)) : ℝ) +
      (cnt n d (fun A => Typ d η₁ s A ∧ ∑ j ∈ J, (yk A j m : ℝ) ≤ (k₀ : ℝ) * (1 - η) * Dk n d m) : ℝ) ≤
      2 * ((2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1)) ^ k₀ *
        Real.exp (-((k₀ : ℝ) * η ^ 2 * Dk n d m / 40)) * (regAdj n d).card) := by
  set Cs := 2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1) with hCs
  have hN0 : (0 : ℝ) ≤ (regAdj n d).card := by positivity
  have hCs0 : 0 ≤ Cs := by positivity
  have hl := lamR_nonneg n d
  have hD : Dk n d m = lamR n d * ((m : ℝ) - 1) := by rw [Dk_eq_lam, Nat.cast_sub hm1]; simp
  have hD0 : 0 ≤ Dk n d m := Dk_nonneg n d m
  obtain ⟨hJm, hJc⟩ := mem_powersetCard.1 hJ
  have hkm : (k₀ : ℝ) ≤ m := by
    have : k₀ ≤ m := by rw [← hJc, ← card_suffix (hms.trans hsn)]; exact card_le_card hJm
    exact_mod_cast this
  have hJc' : (J.card : ℝ) ≤ η₁ * Dk n d s := by rw [hJc]; exact hkη
  have hkk : (0 : ℝ) ≤ (k₀ : ℝ) * ((k₀ : ℝ) - 1) := by
    have : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk1
    nlinarith
  have hp := joint_J_pos hm₀ h2 hm hms hsn hBm hJm hJc' (θ := η / 8) (by positivity)
    ((k₀ : ℝ) * (1 + η) * Dk n d m)
  have hn := joint_J_neg hm₀ h2 hm hms hsn hBm hJm hJc' (θ := η / 8) (by positivity)
    ((k₀ : ℝ) * (1 - η) * Dk n d m)
  rw [hJc] at hp hn
  have ep := joint_exp_pos hl hD hD0 (by positivity) hkm hkk hη0 hη1
  have en := joint_exp_neg hl hD hD0 (by positivity) hkm hkk hη0 hη1
  have hCk : 0 ≤ Cs ^ k₀ := pow_nonneg hCs0 _
  have fp : Cs ^ k₀ * Real.exp (-(η / 8 * ((k₀ : ℝ) * (1 + η) * Dk n d m)) + (1 + η / 8) * lamR n d *
      ((k₀ : ℝ) * ((m : ℝ) - k₀) * (Real.exp (η / 8) - 1) +
        (k₀ : ℝ) * ((k₀ : ℝ) - 1) / 2 * (Real.exp (2 * (η / 8)) - 1))) * (regAdj n d).card ≤
      Cs ^ k₀ * Real.exp (-((k₀ : ℝ) * η ^ 2 * Dk n d m / 40)) * (regAdj n d).card :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ep) hCk) hN0
  have fn : Cs ^ k₀ * Real.exp (η / 8 * ((k₀ : ℝ) * (1 - η) * Dk n d m) + (1 - η / 8) * lamR n d *
      ((k₀ : ℝ) * ((m : ℝ) - k₀) * (Real.exp (-(η / 8)) - 1) +
        (k₀ : ℝ) * ((k₀ : ℝ) - 1) / 2 * (Real.exp (2 * -(η / 8)) - 1))) * (regAdj n d).card ≤
      Cs ^ k₀ * Real.exp (-((k₀ : ℝ) * η ^ 2 * Dk n d m / 40)) * (regAdj n d).card :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 en) hCk) hN0
  linarith [hp.trans fp, hn.trans fn]

open Classical in
/-- The union over `J` and the two signs, pointwise. -/
theorem joint_pointwise {d m s : ℕ} {η δ η₁ : ℝ} (k₀ : ℕ) (hk : k₀ ≤ ⌈δ * m / 8⌉₊)
    (G : Fin n → Fin n → Bool) :
    (if Typ d η₁ s G ∧ δ * m / 4 ≤
        (((suffix n m).filter fun j => η * Dk n d m < |(yk G j m : ℝ) - Dk n d m|).card : ℝ) then (1 : ℝ) else 0) ≤
      ∑ J ∈ (suffix n m).powersetCard k₀,
        ((if Typ d η₁ s G ∧ (k₀ : ℝ) * (1 + η) * Dk n d m ≤ ∑ j ∈ J, (yk G j m : ℝ) then (1 : ℝ) else 0) +
        (if Typ d η₁ s G ∧ ∑ j ∈ J, (yk G j m : ℝ) ≤ (k₀ : ℝ) * (1 - η) * Dk n d m then (1 : ℝ) else 0)) := by
  have hnn : ∀ J ∈ (suffix n m).powersetCard k₀, (0 : ℝ) ≤
      (if Typ d η₁ s G ∧ (k₀ : ℝ) * (1 + η) * Dk n d m ≤ ∑ j ∈ J, (yk G j m : ℝ) then (1 : ℝ) else 0) +
      (if Typ d η₁ s G ∧ ∑ j ∈ J, (yk G j m : ℝ) ≤ (k₀ : ℝ) * (1 - η) * Dk n d m then (1 : ℝ) else 0) :=
    fun J _ => by split_ifs <;> norm_num
  by_cases hE : Typ d η₁ s G ∧ δ * m / 4 ≤
      (((suffix n m).filter fun j => η * Dk n d m < |(yk G j m : ℝ) - Dk n d m|).card : ℝ)
  · rw [if_pos hE]
    obtain ⟨J, hJ, hJs⟩ := joint_reduce k₀ hk G hE.2
    refine le_trans ?_ (single_le_sum hnn hJ)
    rcases hJs with h | h
    · rw [if_pos (show Typ d η₁ s G ∧ (k₀ : ℝ) * (1 + η) * Dk n d m ≤ ∑ j ∈ J, (yk G j m : ℝ) from ⟨hE.1, h⟩)]
      split_ifs <;> norm_num
    · rw [if_pos (show Typ d η₁ s G ∧ ∑ j ∈ J, (yk G j m : ℝ) ≤ (k₀ : ℝ) * (1 - η) * Dk n d m from ⟨hE.1, h⟩)]
      split_ifs <;> norm_num
  · rw [if_neg hE]; exact sum_nonneg hnn

open Classical in
/-- **JOINT-λ (IV.4)**, proved from RD (`rd_main`): same-sign reduction, the weighted-count identity, and the
product-law MGF with `θ = η/8`. -/
theorem joint_main (σ B η δ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hδ : 0 < δ) :
    ∃ η₁s : ℝ, 0 < η₁s ∧ ∀ η₁, 0 < η₁ → η₁ ≤ η₁s → ∃ K₃ : ℝ, ∃ m₀ : ℕ,
      ∀ n d, 2 * d ≤ n - 1 → ∀ m s, m₀ ≤ m → m ≤ s → s ≤ n → B * (m : ℝ) ^ σ ≤ Dk n d m →
        (cnt n d (fun A => Typ d η₁ s A ∧
            δ * m / 4 ≤ (((suffix n m).filter fun j => η * Dk n d m < |(yk A j m : ℝ) - Dk n d m|).card : ℝ)) : ℝ) ≤
          2 * (Real.exp 1 * m / (min ⌈δ * m / 8⌉₊ ⌊η₁ * Dk n d s⌋₊ : ℕ)) ^ (min ⌈δ * m / 8⌉₊ ⌊η₁ * Dk n d s⌋₊) *
            (2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1)) ^ (min ⌈δ * m / 8⌉₊ ⌊η₁ * Dk n d s⌋₊) *
            Real.exp (-((min ⌈δ * m / 8⌉₊ ⌊η₁ * Dk n d s⌋₊ : ℕ) * η ^ 2 * Dk n d m / 40)) * (regAdj n d).card := by
  obtain ⟨K₃, hK⟩ := rd_main σ B hσ0 hσ1 hB
  obtain ⟨η₁s, hη₁s, hmain⟩ := hK (η / 8) (by positivity)
  refine ⟨η₁s, hη₁s, fun η₁ hη0' hη => ?_⟩
  obtain ⟨m₀, hm₀⟩ := hmain η₁ hη0' hη
  refine ⟨K₃, m₀, fun n d h2 m s hm hms hsn hBm => ?_⟩
  set k₀ := min ⌈δ * m / 8⌉₊ ⌊η₁ * Dk n d s⌋₊ with hk₀
  set Cs := 2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1) with hCs
  have hN0 : (0 : ℝ) ≤ (regAdj n d).card := by positivity
  rcases Nat.eq_zero_or_pos k₀ with h0 | hpos
  · rw [h0]
    have := cnt_le n d (fun A => Typ d η₁ s A ∧
      δ * m / 4 ≤ (((suffix n m).filter fun j => η * Dk n d m < |(yk A j m : ℝ) - Dk n d m|).card : ℝ))
    simp only [pow_zero, Nat.cast_zero, zero_mul, zero_div, neg_zero, Real.exp_zero, mul_one]
    linarith
  have hk1 : 1 ≤ k₀ := hpos
  have hm1 : 1 ≤ m := by
    have h := Nat.ceil_pos.1 (lt_of_lt_of_le hpos (min_le_left _ _))
    have : (0 : ℝ) < m := by
      by_contra hc; push Not at hc
      have : δ * m / 8 ≤ 0 := by nlinarith
      linarith
    exact_mod_cast this
  have hkη : (k₀ : ℝ) ≤ η₁ * Dk n d s :=
    (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg hη0'.le (Dk_nonneg n d s)))
  rw [cnt_eq_sum]
  calc _ ≤ ∑ G ∈ regAdj n d, ∑ J ∈ (suffix n m).powersetCard k₀,
          ((if Typ d η₁ s G ∧ (k₀ : ℝ) * (1 + η) * Dk n d m ≤ ∑ j ∈ J, (yk G j m : ℝ) then (1 : ℝ) else 0) +
          (if Typ d η₁ s G ∧ ∑ j ∈ J, (yk G j m : ℝ) ≤ (k₀ : ℝ) * (1 - η) * Dk n d m then (1 : ℝ) else 0)) :=
        sum_le_sum fun G _ => joint_pointwise k₀ (min_le_left _ _) G
    _ = ∑ J ∈ (suffix n m).powersetCard k₀,
          ((cnt n d (fun A => Typ d η₁ s A ∧ (k₀ : ℝ) * (1 + η) * Dk n d m ≤ ∑ j ∈ J, (yk A j m : ℝ)) : ℝ) +
          (cnt n d (fun A => Typ d η₁ s A ∧ ∑ j ∈ J, (yk A j m : ℝ) ≤ (k₀ : ℝ) * (1 - η) * Dk n d m) : ℝ)) := by
        rw [sum_comm]
        refine sum_congr rfl fun J _ => ?_
        rw [cnt_eq_sum, cnt_eq_sum, sum_add_distrib]
    _ ≤ ∑ J ∈ (suffix n m).powersetCard k₀,
          2 * (Cs ^ k₀ * Real.exp (-((k₀ : ℝ) * η ^ 2 * Dk n d m / 40)) * (regAdj n d).card) :=
        sum_le_sum fun J hJ => joint_one_J hm₀ hη0 hη1 h2 hm hms hsn hBm hm1 hk1 hkη hJ
    _ = (m.choose k₀ : ℝ) * (2 * (Cs ^ k₀ * Real.exp (-((k₀ : ℝ) * η ^ 2 * Dk n d m / 40)) *
          (regAdj n d).card)) := by
        rw [sum_const, card_powersetCard, card_suffix (hms.trans hsn), nsmul_eq_mul]
    _ ≤ (Real.exp 1 * m / k₀) ^ k₀ * (2 * (Cs ^ k₀ * Real.exp (-((k₀ : ℝ) * η ^ 2 * Dk n d m / 40)) *
          (regAdj n d).card)) :=
        mul_le_mul_of_nonneg_right (choose_le_exp m k₀ hk1) (by positivity)
    _ = _ := by ring

end Rare

end RegularSampling
