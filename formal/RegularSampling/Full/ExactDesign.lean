/-
  V.3 (ii)–(iii) for SAR-FULL: superadditivity (E1), the envelope at formula and HAND-OFF children (E2/E3), and the
  FB-fallback coins (E4), at every visitable node, from II.1 (`im1_tame`), TILT and FB-SUCC′. This proves the leaf
  `exact_of_design` of `Full/Split.lean`.
-/
import RegularSampling.Full.FormulaNode

namespace RegularSampling

namespace ExactDesign

open Finset RegNode FullParams

open scoped ENNReal

variable {n : ℕ}

/-! ### A severe or Z2 child has a near-severe or near-Z2 parent -/

/-- One exposure step in terms of the parent's `D = λM`: if the child (`y − s` over `λ(M − 1)`) is severe, the
parent is within `c_K / D` of severe. -/
theorem sev_step {lam ε K M y s : ℚ} (hl0 : 0 < lam) (hl : lam ≤ 1 / 2) (hM : 2 ≤ M) (hs : s = 0 ∨ s = 1)
    (hε : 0 < ε) (hK : 2 ≤ K) (hy : s ≤ y) :
    ((y - s) / (lam * (M - 1)) < ε / 2 → y / (lam * M) < ε / 2 + (2 + 4 * K) / (lam * M)) ∧
    (2 * K < (y - s) / (lam * (M - 1)) → 2 * K - (2 + 4 * K) / (lam * M) < y / (lam * M)) ∧
    (((M - 1) - (y - s)) / ((1 - lam) * (M - 1)) < ε / 2 →
      (M - y) / ((1 - lam) * M) < ε / 2 + (2 + 4 * K) / (lam * M)) := by
  have hM1 : 0 < M - 1 := by linarith
  have hM0 : 0 < M := by linarith
  have hD : 0 < lam * M := mul_pos hl0 hM0
  have hD' : 0 < lam * (M - 1) := mul_pos hl0 hM1
  have hl1 : 0 < 1 - lam := by linarith
  have hs0 : 0 ≤ s := by rcases hs with rfl | rfl <;> norm_num
  have hs1 : s ≤ 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [div_lt_iff₀ hD'] at h
    rw [div_lt_iff₀ hD, add_mul, div_mul_cancel₀ _ hD.ne']
    have : ε / 2 * (lam * (M - 1)) ≤ ε / 2 * (lam * M) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
    linarith
  · rw [lt_div_iff₀ hD'] at h
    rw [lt_div_iff₀ hD, sub_mul, div_mul_cancel₀ _ hD.ne']
    have : 2 * K * lam ≤ 2 + 4 * K := by nlinarith
    nlinarith
  · rw [div_lt_iff₀ (mul_pos hl1 hM1)] at h
    rw [div_lt_iff₀ (mul_pos hl1 hM0), add_mul]
    have e : (2 + 4 * K) / (lam * M) * ((1 - lam) * M) = (2 + 4 * K) * (1 - lam) / lam := by
      field_simp
    rw [e]
    have h1 : 1 ≤ (2 + 4 * K) * (1 - lam) / lam := by
      rw [le_div_iff₀ hl0]; nlinarith
    have h2 : ε / 2 * ((1 - lam) * (M - 1)) ≤ ε / 2 * ((1 - lam) * M) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
    linarith

section Child

variable {d : ℕ} {v : RegNode n} {u : Fin n} {S : Finset (Fin n)}

theorem child_cm (hu : u ∈ v.residual) (hm : 2 ≤ v.m) :
    ((((v.expose u S).m - 1 : ℕ) : ℚ)) = ((v.m - 1 : ℕ) : ℚ) - 1 := by
  rw [m_expose hu, Nat.cast_sub (by omega : 1 ≤ v.m - 1)]; simp

theorem child_resDeg (hu : u ∈ v.residual) (hS : S ⊆ v.cands d u) {j : Fin n} (hj : j ∈ (v.expose u S).residual) :
    j ∈ v.residual ∧ j ≠ u ∧ ((v.expose u S).resDeg d j : ℚ) = v.resDeg d j - (if j ∈ S then 1 else 0) ∧
      ((if j ∈ S then (1 : ℚ) else 0) = 0 ∨ (if j ∈ S then (1 : ℚ) else 0) = 1) ∧
      (if j ∈ S then (1 : ℚ) else 0) ≤ v.resDeg d j := by
  rw [residual_expose hu] at hj
  obtain ⟨hju, hjr⟩ := mem_erase.1 hj
  refine ⟨hjr, hju, resDeg_expose hu hjr hju hS, by split_ifs <;> simp, ?_⟩
  split_ifs with hjS
  · have := (mem_cands.1 (hS hjS)).2.2; exact_mod_cast this
  · positivity

/-- A severe vertex of a child was near-severe in the parent. -/
theorem nearSevere_of_child (Θ : FullParams) (h2 : 2 * d ≤ n - 1) (hu : u ∈ v.residual) (hS : S ⊆ v.cands d u)
    (hm : 3 ≤ v.m) (hl0 : 0 < lam n d) (hε : 0 < Θ.ε) (hK : 2 ≤ Θ.K) {j : Fin n}
    (hj : j ∈ (v.expose u S).residual) (hsev : Θ.severe d (v.expose u S) j = true) : Θ.nearSevere d v j = true := by
  obtain ⟨-, -, hy, hs, hsy⟩ := child_resDeg hu hS hj
  have hl := (lam_bounds h2).2
  have hM : (2 : ℚ) ≤ ((v.m - 1 : ℕ) : ℚ) := by exact_mod_cast (show 2 ≤ v.m - 1 by omega)
  obtain ⟨a, b, c⟩ := sev_step (y := (v.resDeg d j : ℚ)) hl0 hl hM hs hε hK hsy
  have hcm := child_cm (S := S) hu (by omega)
  unfold severe at hsev
  unfold nearSevere
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hsev ⊢
  unfold ratio coratio Dm Dbar at hsev ⊢
  rw [hcm, hy] at hsev
  rcases hsev with (h | h) | h
  · exact Or.inl (Or.inl (a h))
  · exact Or.inl (Or.inr (b h))
  · exact Or.inr (c h)

/-- The deviants of a child (at `η_Z D′`) deviated in the parent by more than `η_Z D − 2`. -/
theorem deviants_child_subset (h2 : 2 * d ≤ n - 1) (hu : u ∈ v.residual) (hS : S ⊆ v.cands d u) (hm : 2 ≤ v.m) {η : ℚ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    deviants d (v.expose u S) η 0 ⊆ deviants d v η 2 := by
  intro j hj
  simp only [deviants, mem_filter, sub_zero] at hj ⊢
  obtain ⟨hjr, -, hy, hs, -⟩ := child_resDeg hu hS hj.1
  refine ⟨hjr, ?_⟩
  have hl := lam_bounds h2
  have hDc : Dm d (v.expose u S) = Dm d v - lam n d := by
    unfold Dm; rw [child_cm hu hm]; ring
  have h := hj.2
  rw [hy, hDc] at h
  have hs01 : 0 ≤ (if j ∈ S then (1 : ℚ) else 0) ∧ (if j ∈ S then (1 : ℚ) else 0) ≤ 1 := by
    rcases hs with h' | h' <;> (rw [h']; norm_num)
  have e : (v.resDeg d j : ℚ) - (if j ∈ S then 1 else 0) - (Dm d v - lam n d) =
      ((v.resDeg d j : ℚ) - Dm d v) + (lam n d - if j ∈ S then 1 else 0) := by ring
  rw [e] at h
  have h3 := abs_add_le ((v.resDeg d j : ℚ) - Dm d v) (lam n d - if j ∈ S then 1 else 0)
  have h4 : |lam n d - if j ∈ S then (1 : ℚ) else 0| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hl.1, hl.2, hs01.1, hs01.2]
  have h5 : η * lam n d ≤ 1 / 2 := by nlinarith [hl.1, hl.2]
  nlinarith

/-- **`mayFB` is a superset condition**: if exposing `u` with `S` gives an FB-fallback child, then `v` may have an
FB-fallback child. -/
theorem mayFB_of_child (Θ : FullParams) (h2 : 2 * d ≤ n - 1) (hu : u ∈ v.residual) (hS : S ⊆ v.cands d u)
    (hm : 3 ≤ v.m) (hl0 : 0 < lam n d) (hε : 0 < Θ.ε) (hK : 2 ≤ Θ.K) (hη0 : 0 ≤ Θ.ηZ) (hη1 : Θ.ηZ ≤ 1)
    (hfb : Θ.nodeType d (v.expose u S) = .fbFallback) : Θ.mayFB d v u = true := by
  classical
  have hfacts : ((∃ j ∈ (v.expose u S).residual, Θ.severe d (v.expose u S) j = true) ∨
      Θ.z2 d (v.expose u S) = true) ∧ ¬ (Θ.Cstar ^ 2 * (v.expose u S).m ≤ Dm d (v.expose u S) ^ 2) := by
    unfold nodeType at hfb
    split_ifs at hfb with h1 h2' h3
    simp_all
  obtain ⟨hsz, hC⟩ := hfacts
  unfold mayFB
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · push Not at hC
    have e1 : Dm d (v.expose u S) = lam n d * ((v.m - 2 : ℕ) : ℚ) := by
      unfold Dm; rw [child_cm hu (by omega), Nat.cast_sub (by omega : 2 ≤ v.m), Nat.cast_sub (by omega : 1 ≤ v.m)]; ring
    have e2 : (((v.expose u S).m : ℕ) : ℚ) = ((v.m - 1 : ℕ) : ℚ) := by rw [m_expose hu]
    rw [e1, e2] at hC; exact hC
  · rcases hsz with ⟨j, hj, hsev⟩ | hz
    · left
      obtain ⟨hjr, hju, -⟩ := child_resDeg hu hS hj
      exact ⟨j, mem_erase.2 ⟨hju, hjr⟩, nearSevere_of_child Θ h2 hu hS hm hl0 hε hK hj hsev⟩
    · right
      unfold z2 at hz; unfold nearZ2
      simp only [decide_eq_true_eq] at hz ⊢
      have hsub := card_le_card (deviants_child_subset (S := S) h2 hu hS (by omega) hη0 hη1)
      have e2 : (((v.expose u S).m : ℕ) : ℚ) = ((v.m - 1 : ℕ) : ℚ) := by rw [m_expose hu]
      rw [e2] at hz
      calc Θ.δZ * ((v.m - 1 : ℕ) : ℚ) ≤ ((deviants d (v.expose u S) Θ.ηZ 0).card : ℚ) := hz
        _ ≤ ((deviants d v Θ.ηZ 2).card : ℚ) := by exact_mod_cast hsub

end Child

/-! ### FB-SUCC′'s hypotheses from a ratio band -/

/-- If every degree of `D` lies in `[a D_p, b D_p]` with `a D_p ≥ 2`, then `a D_p ≤ D̄ ≤ b D_p`, `Δ ≤ (b/a) D̄` and
`M₂ ≥ (a / 2b) M D̄`. -/
theorem degseq_band (D : DegSeq n) (Dp a b : ℝ) (hR : 0 < D.R.card) (ha : 0 < a) (hab : a ≤ b)
    (hDp2 : 2 ≤ a * Dp) (hband : ∀ j ∈ D.R, a * Dp ≤ (D.y j : ℝ) ∧ (D.y j : ℝ) ≤ b * Dp) :
    a * Dp ≤ D.avgDeg ∧ D.avgDeg ≤ b * Dp ∧ (D.maxDeg : ℝ) ≤ b / a * D.avgDeg ∧
      a / (2 * b) * D.M * D.avgDeg ≤ D.M2 := by
  classical
  have hRr : (0 : ℝ) < D.R.card := by exact_mod_cast hR
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hDp : 0 < Dp := by
    by_contra h; push Not at h; nlinarith
  have hM : (D.M : ℝ) = ∑ j ∈ D.R, (D.y j : ℝ) := by rw [DegSeq.M_eq_sum (D := D)]; push_cast; rfl
  have hlo : (D.R.card : ℝ) * (a * Dp) ≤ D.M := by
    rw [hM]
    have := sum_le_sum fun j hj => (hband j hj).1
    simpa [sum_const, nsmul_eq_mul] using this
  have hhi : (D.M : ℝ) ≤ D.R.card * (b * Dp) := by
    rw [hM]
    have := sum_le_sum fun j hj => (hband j hj).2
    simpa [sum_const, nsmul_eq_mul] using this
  have havg_lo : a * Dp ≤ D.avgDeg := by
    unfold DegSeq.avgDeg; rw [le_div_iff₀ hRr]; linarith
  have havg_hi : D.avgDeg ≤ b * Dp := by
    unfold DegSeq.avgDeg; rw [div_le_iff₀ hRr]; linarith
  refine ⟨havg_lo, havg_hi, ?_, ?_⟩
  · obtain ⟨j, hj, hjmax⟩ := Finset.exists_mem_eq_sup D.R (card_pos.1 hR) D.y
    unfold DegSeq.maxDeg; rw [hjmax]
    have h1 := (hband j hj).2
    have h2 : b * Dp ≤ b / a * D.avgDeg := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      have := mul_le_mul_of_nonneg_left havg_lo hb.le
      linarith
    linarith
  · have hM2 : (D.M2 : ℝ) = ∑ j ∈ D.R, (D.y j : ℝ) * ((D.y j : ℝ) - 1) := by
      unfold DegSeq.M2; push_cast
      refine sum_congr rfl fun j hj => ?_
      have : 1 ≤ D.y j := by
        have := (hband j hj).1
        exact_mod_cast (show (1 : ℝ) ≤ D.y j by linarith)
      rw [Nat.cast_sub this]; push_cast; ring
    have hterm : ∀ j ∈ D.R, (D.y j : ℝ) * (a * Dp / 2) ≤ (D.y j : ℝ) * ((D.y j : ℝ) - 1) := fun j hj => by
      have := (hband j hj).1
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have h1 : (D.M : ℝ) * (a * Dp / 2) ≤ D.M2 := by
      rw [hM2, hM, sum_mul]; exact sum_le_sum hterm
    have h2 : a / (2 * b) * D.avgDeg ≤ a * Dp / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_left havg_hi ha.le
      nlinarith
    have h3 : (0 : ℝ) ≤ D.M := Nat.cast_nonneg _
    calc a / (2 * b) * D.M * D.avgDeg = D.M * (a / (2 * b) * D.avgDeg) := by ring
      _ ≤ D.M * (a * Dp / 2) := mul_le_mul_of_nonneg_left h2 h3
      _ ≤ D.M2 := h1

/-! ### `K_m` -/

/-- The factor of `K_m` at `k`. -/
def kfac1 (Θ : FullParams) (k : ℕ) : ℚ :=
  (1 + 1 / (k : ℚ) ^ 2) * (1 + Θ.cp / (k : ℚ) ^ 3) / (1 - Θ.cp / ((k - 1 : ℕ) : ℚ) ^ 3)

theorem Kfac_succ (Θ : FullParams) {k : ℕ} (hk : Θ.m₁ ≤ k) : Θ.Kfac (k + 1) = Θ.Kfac k * kfac1 Θ (k + 1) := by
  unfold Kfac kfac1; rw [prod_Ioc_succ_top hk]

theorem kfac1_ge_one (Θ : FullParams) (hcp : 0 ≤ Θ.cp) (hm1 : 1 ≤ Θ.m₁) (hcube : 2 * Θ.cp ≤ (Θ.m₁ : ℚ) ^ 3)
    {k : ℕ} (hk : Θ.m₁ < k) : 1 ≤ kfac1 Θ k ∧ Θ.cp / ((k - 1 : ℕ) : ℚ) ^ 3 ≤ 1 / 2 := by
  have hk1 : (Θ.m₁ : ℚ) ≤ ((k - 1 : ℕ) : ℚ) := by exact_mod_cast (show Θ.m₁ ≤ k - 1 by omega)
  have hm0 : (0 : ℚ) < Θ.m₁ := by exact_mod_cast hm1
  have hpos : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) ^ 3 := pow_pos (lt_of_lt_of_le hm0 hk1) 3
  have hx : Θ.cp / ((k - 1 : ℕ) : ℚ) ^ 3 ≤ 1 / 2 := by
    rw [div_le_iff₀ hpos]
    have : (Θ.m₁ : ℚ) ^ 3 ≤ ((k - 1 : ℕ) : ℚ) ^ 3 := pow_le_pow_left₀ hm0.le hk1 3
    linarith
  refine ⟨?_, hx⟩
  unfold kfac1
  have hx0 : 0 ≤ Θ.cp / ((k - 1 : ℕ) : ℚ) ^ 3 := div_nonneg hcp hpos.le
  rw [le_div_iff₀ (by linarith)]
  have h1' : 0 ≤ 1 / (k : ℚ) ^ 2 := by positivity
  have h2' : 0 ≤ Θ.cp / (k : ℚ) ^ 3 := div_nonneg hcp (by positivity)
  have h1 : 1 ≤ 1 + 1 / (k : ℚ) ^ 2 := by linarith
  have h2 : 1 ≤ 1 + Θ.cp / (k : ℚ) ^ 3 := by linarith
  have : 1 ≤ (1 + 1 / (k : ℚ) ^ 2) * (1 + Θ.cp / (k : ℚ) ^ 3) := one_le_mul_of_one_le_of_one_le h1 h2
  linarith

theorem Kfac_ge_one (Θ : FullParams) (hcp : 0 ≤ Θ.cp) (hm1 : 1 ≤ Θ.m₁) (hcube : 2 * Θ.cp ≤ (Θ.m₁ : ℚ) ^ 3)
    (m : ℕ) : 1 ≤ Θ.Kfac m := by
  unfold Kfac
  refine one_le_prod₀ fun k hk => ?_
  have := (kfac1_ge_one Θ hcp hm1 hcube (mem_Ioc.1 hk).1).1
  unfold kfac1 at this; exact this

/-! ### II.1 at a node -/

theorem card_completions_graphs {d : ℕ} {v : RegNode n} (hv : v.Consistent d) :
    (v.completions d).card = (resDS d v).graphs.card := by
  obtain ⟨h1, h2⟩ := completions_eq_fill d v hv
  rw [h1, card_image_of_injOn h2]; rfl

theorem Fp_eq (d : ℕ) (v : RegNode n) : Fp d v = IM.FpSeq 3 (1 / 8) (resSeq d v) := rfl

/-- `im1_tame` at a node: `F > 0` and `F (1 − c_p/m³) ≤ N ≤ F (1 + c_p/m³)`. -/
theorem im1_node {B C cIM cp : ℝ} {mIM : ℕ}
    (him : ∀ m ≥ mIM, ∀ y : Fin m → ℕ, IM.IIone (1 / 8) B C y →
      0 < IM.FpSeq 3 (1 / 8) y ∧
        |(IM.count (IM.completeHost m) y : ℝ) - IM.FpSeq 3 (1 / 8) y| ≤
          cIM * (m : ℝ) ^ (-((3 : ℕ) : ℝ)) * IM.FpSeq 3 (1 / 8) y)
    {d : ℕ} {w : RegNode n} (hw : w.Consistent d) (hm : mIM ≤ w.m) (hm1 : 1 ≤ w.m)
    (hII : IM.IIone (1 / 8) B C (resSeq d w)) (hcp : cIM ≤ cp) :
    0 < Fp d w ∧ Fp d w * (1 - cp / (w.m : ℝ) ^ 3) ≤ (w.completions d).card ∧
      ((w.completions d).card : ℝ) ≤ (1 + cp / (w.m : ℝ) ^ 3) * Fp d w := by
  obtain ⟨hF, hN⟩ := him w.m hm (resSeq d w) hII
  rw [← Fp_eq] at hF hN
  rw [NodeCount.card_completions d w hw]
  have hmr : (0 : ℝ) < w.m := by exact_mod_cast hm1
  have hr : (w.m : ℝ) ^ (-((3 : ℕ) : ℝ)) = 1 / (w.m : ℝ) ^ 3 := by
    rw [Real.rpow_neg hmr.le, Real.rpow_natCast, one_div]
  rw [hr] at hN
  have h3 : cIM * (1 / (w.m : ℝ) ^ 3) * Fp d w ≤ cp / (w.m : ℝ) ^ 3 * Fp d w := by
    rw [mul_one_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcp (by positivity)) hF.le
  rw [abs_le] at hN
  refine ⟨hF, ?_, ?_⟩ <;> nlinarith [hN.1, hN.2]

/-! ### The upper bound at a child -/

/-- **`U` at a child** (V.3 (ii)): `U(c) ≤ Γ K / (1 − x) · N(c)` for every node type, given `F (1 − x) ≤ N` at formula
nodes (II.1) and FB′'s success probability `≥ 1/3` at HAND-OFF nodes (FB-SUCC′ (b)). -/
theorem child_U_le (Θ : FullParams) {d : ℕ} (c : RegNode n) (hc : c.Consistent d) {Kc x : ℝ}
    (hΓ : 3 ≤ (Θ.Γ : ℝ)) (hK : (Θ.Kfac c.m : ℝ) = Kc) (hK1 : 1 ≤ Kc) (hx0 : 0 ≤ x) (hx : x < 1)
    (hform : (Θ.nodeType d c).isFormula = true → Fp d c * (1 - x) ≤ (c.completions d).card)
    (hho : Θ.nodeType d c = .handoff → 1 / 3 ≤ ((resDS d c).cFBp : ℝ) * (resDS d c).graphs.card) :
    Θ.Ureal d c ≤ Θ.Γ * Kc / (1 - x) * (c.completions d).card := by
  have hx1 : 0 < 1 - x := by linarith
  have hN0 : (0 : ℝ) ≤ (c.completions d).card := Nat.cast_nonneg _
  have hΦ : 3 ≤ (Θ.Γ : ℝ) * Kc / (1 - x) := by
    rw [le_div_iff₀ hx1]
    have h1 : (3 : ℝ) * (1 - x) ≤ 3 := by linarith
    have h2 : (3 : ℝ) ≤ Θ.Γ * Kc := by nlinarith
    linarith
  have hN : ((c.completions d).card : ℝ) ≤ Θ.Γ * Kc / (1 - x) * (c.completions d).card := by nlinarith
  unfold Ureal
  split
  · exact hN
  · exact hN
  · exact hN
  · rename_i heq
    split_ifs with h0
    · positivity
    · have hgr := hho heq
      rw [← card_completions_graphs hc] at hgr
      have hc0 : (0 : ℝ) < (resDS d c).cFBp := by
        rcases lt_or_ge (0 : ℝ) ((resDS d c).cFBp : ℝ) with h | h
        · exact h
        · exfalso; nlinarith
      rw [div_le_iff₀ hc0]
      nlinarith
  · rename_i heq
    have hF := hform (by rw [heq]; rfl)
    refine max_le (by positivity) ?_
    rw [hK]
    have hF' : Fp d c ≤ (c.completions d).card / (1 - x) := by rw [le_div_iff₀ hx1]; linarith
    have hΓ0 : 0 ≤ (Θ.Γ : ℝ) * Kc := by nlinarith
    calc (Θ.Γ : ℝ) * Fp d c * Kc = (Θ.Γ * Kc) * Fp d c := by ring
      _ ≤ (Θ.Γ * Kc) * ((c.completions d).card / (1 - x)) := mul_le_mul_of_nonneg_left hF' hΓ0
      _ = _ := by ring
  · rename_i heq
    have hF := hform (by rw [heq]; rfl)
    refine max_le (by positivity) ?_
    rw [hK]
    have hF' : Fp d c ≤ (c.completions d).card / (1 - x) := by rw [le_div_iff₀ hx1]; linarith
    have hΓ0 : 0 ≤ (Θ.Γ : ℝ) * Kc := by nlinarith
    calc (Θ.Γ : ℝ) * Fp d c * Kc = (Θ.Γ * Kc) * Fp d c := by ring
      _ ≤ (Θ.Γ * Kc) * ((c.completions d).card / (1 - x)) := mul_le_mul_of_nonneg_left hF' hΓ0
      _ = _ := by ring

/-! ### The switching samplers have positive per-graph probability -/

theorem sigma_ge_init {X ζ τ : Type} (S : SwitchSystem X ζ τ) (t : τ) (ht : S.initial t = true) :
    1 / (S.states.card : ℚ) ≤ S.sigma t := by
  rw [SwitchSystem.sigma]; simp only [ht, ↓reduceIte]
  have : 0 ≤ ∑ t' ∈ (S.strata.filter (fun t' => S.rank t < S.rank t' ∧ S.final t' = false)).attach,
      S.sigma t'.1 * S.blo t'.1 t / S.fbar t'.1 :=
    Finset.sum_nonneg fun t' _ => div_nonneg (mul_nonneg (S.sigma_nonneg _) (by positivity)) (by positivity)
  linarith

theorem cFB_pos (D : DegSeq n) (hgr : D.graphs.Nonempty) : 0 < D.cFB := by
  have hp : (0 : ℚ) < D.pairings.card := by exact_mod_cast DegSeq.pairings_pos hgr
  have h := sigma_ge_init D.fbSystem (some 0) (by simp [DegSeq.fbSystem])
  have h1 : 0 < D.fbSystem.sigma (some 0) := lt_of_lt_of_le (by simp [DegSeq.fbSystem]; exact Finset.card_pos.1 (by exact_mod_cast hp)) h
  exact mul_pos h1 (Finset.prod_pos fun _ _ => by positivity)

theorem cFBp_pos (D : DegSeq n) (hgr : D.graphs.Nonempty) : 0 < D.cFBp := by
  have hp : (0 : ℚ) < D.pairings.card := by exact_mod_cast DegSeq.pairings_pos hgr
  have h := sigma_ge_init D.fbpSystem (some (0, 0)) (by simp [DegSeq.fbpSystem])
  have h1 : 0 < D.fbpSystem.sigma (some (0, 0)) := lt_of_lt_of_le (by simp [DegSeq.fbpSystem]; exact Finset.card_pos.1 (by exact_mod_cast hp)) h
  exact mul_pos h1 (Finset.prod_pos fun _ _ => by positivity)

/-! ### Proposal, envelope and node-type facts -/

section Facts

variable (Θ : FullParams) {d : ℕ} {v : RegNode n}

theorem qBeta_nonneg (u : Fin n) (S : Finset (Fin n)) : 0 ≤ qBeta d v u S := by
  unfold qBeta
  refine div_nonneg (prod_nonneg fun j _ => (Real.exp_pos _).le) ?_
  unfold Multiset.esymm
  refine Multiset.sum_nonneg fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  refine Multiset.prod_nonneg fun a ha => ?_
  have h1 := Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 ha
  have h2 : ∃ j ∈ v.cands d u, weight d v j = a := by simpa using h1
  obtain ⟨j, -, rfl⟩ := h2
  exact (Real.exp_pos _).le

theorem qp_ge (u : Fin n) {S : Finset (Fin n)} (hS : S ∈ v.nbhds d u) : 19 / 20 * qBeta d v u S ≤ qp d v u S := by
  unfold qp; simp only [hS, ↓reduceIte]
  have : (0 : ℝ) ≤ 1 / 20 / ((v.nbhds d u).card : ℝ) := by positivity
  unfold qBeta at *; linarith

theorem qp_nonneg (u : Fin n) (S : Finset (Fin n)) : 0 ≤ qp d v u S := by
  unfold qp; split_ifs with hS
  · have := qBeta_nonneg (d := d) (v := v) u S
    unfold qBeta at this
    have : (0 : ℝ) ≤ 1 / 20 / ((v.nbhds d u).card : ℝ) := by positivity
    positivity
  · exact le_rfl

theorem Btilde_ge (u : Fin n) (hB : 0 ≤ Θ.Bstar) : Θ.Bstar ≤ Θ.Btilde d v u := by
  unfold Btilde; split_ifs
  · exact le_mul_of_one_le_right hB (one_le_pow₀ (by norm_num))
  · exact le_rfl

theorem handoff_facts {c : RegNode n} (h : Θ.nodeType d c = .handoff) (hE : c.E.Nonempty) :
    Dm d c ^ 8 < (6 * Θ.B) ^ 8 * c.m := by
  unfold nodeType at h
  split_ifs at h with h1 h2
  rename_i h3
  rcases h3 with h3 | h3
  · exact h3
  · exact absurd h3.1 (Finset.ne_empty_iff_nonempty.2 hE)

theorem fbFallback_facts {c : RegNode n} (h : Θ.nodeType d c = .fbFallback) :
    ¬ (Θ.Cstar ^ 2 * c.m ≤ Dm d c ^ 2) := by
  unfold nodeType at h
  split_ifs at h with h1 h2
  rename_i h3
  exact h3

theorem Ureal_formula {w : RegNode n} (h : (Θ.nodeType d w).isFormula = true) :
    Θ.Ureal d w = max 0 ((Θ.Γ : ℝ) * Fp d w * (Θ.Kfac w.m : ℝ)) := by
  unfold Ureal
  rw [Θ.nodeType_of_formula h]
  split_ifs <;> rfl

end Facts

/-! ### Children of a formula node -/

/-- Every residual degree of a child of a formula node lies in `[ε/4, 4K] · D′`. -/
theorem child_band (Θ : FullParams) {d : ℕ} (h2 : 2 * d ≤ n - 1) (hε : 0 < Θ.ε) {v : RegNode n}
    (hform : (Θ.nodeType d v).isFormula = true) {c : RegNode n} (hc : c ∈ (Θ.tree n d).children v)
    (hDc : 0 < Dm d c) (hcK : (2 + 4 * Θ.K) / Dm d c ≤ Θ.ε / 4) :
    ∀ j ∈ c.residual, Θ.ε / 4 * Dm d c ≤ (c.resDeg d j : ℚ) ∧ (c.resDeg d j : ℚ) ≤ 4 * Θ.K * Dm d c := by
  intro j hj
  obtain ⟨hjv, -, hr, -⟩ := Θ.step_bounds hε h2 hform hc hDc hj
  obtain ⟨a, b, -⟩ := Θ.nonsevere_facts (Θ.severe_false_of_formula hform hjv)
  rw [abs_le] at hr
  have h1 : Θ.ε / 4 ≤ ratio d c j := by linarith
  have h2' : ratio d c j ≤ 4 * Θ.K := by linarith
  unfold ratio at h1 h2'
  rw [le_div_iff₀ hDc] at h1; rw [div_le_iff₀ hDc] at h2'
  exact ⟨h1, h2'⟩

/-- `D̄³ ≤ η m` at a HAND-OFF child: `D̄ ≤ 4K D′` and `D′⁸ < (6B)⁸ m`, with `m⁵ ≥ (24KB)²⁴/η⁸`. -/
theorem cube_bound {a Dp K B η M : ℝ} (ha0 : 0 ≤ a) (hK : 0 ≤ K) (hη : 0 < η)
    (hM : 1 ≤ M) (ha : a ≤ 4 * K * Dp) (h8 : Dp ^ 8 ≤ (6 * B) ^ 8 * M) (hT : (24 * K * B) ^ 24 / η ^ 8 ≤ M ^ 5) :
    a ^ 3 ≤ η * M := by
  have hM0 : 0 ≤ M := by linarith
  have h1 : (a ^ 3) ^ 8 ≤ (4 * K * Dp) ^ 24 := by
    rw [← pow_mul]; exact pow_le_pow_left₀ ha0 ha 24
  have h2 : (4 * K * Dp) ^ 24 ≤ (4 * K) ^ 24 * ((6 * B) ^ 8 * M) ^ 3 := by
    rw [mul_pow, show (24 : ℕ) = 8 * 3 from rfl, pow_mul Dp]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h8 3) (by positivity)
  have h3 : (4 * K) ^ 24 * ((6 * B) ^ 8 * M) ^ 3 = (24 * K * B) ^ 24 * M ^ 3 := by ring
  have h4 : (24 * K * B) ^ 24 ≤ η ^ 8 * M ^ 5 := by
    rw [div_le_iff₀ (by positivity)] at hT; linarith
  have h5 : (24 * K * B) ^ 24 * M ^ 3 ≤ (η * M) ^ 8 := by
    calc (24 * K * B) ^ 24 * M ^ 3 ≤ η ^ 8 * M ^ 5 * M ^ 3 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (η * M) ^ 8 := by ring
  have h6 : (a ^ 3) ^ 8 ≤ (η * M) ^ 8 := by linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h6

/-! ### V.3 at a formula node -/

set_option maxHeartbeats 4000000 in
/-- **(E1)–(E4) at a formula node**, from II.1 (`him`), TILT (`htilt`), FB-SUCC′ (b) (`hfbp`) and (a) (`hfb`) with
`K₁ = 16K/ε`, `κ = ε/(32K)`, `C_D = 4K C_*`, above the thresholds on `c_p`, `Γ`, `B*`, `C_env` and `m`. -/
theorem formula_exact (Θ : FullParams) (hD : Design Θ.ε Θ.K Θ.ηZ Θ.δZ Θ.B) {mIM : ℕ} {cIM : ℝ}
    (him : ∀ m ≥ mIM, ∀ y : Fin m → ℕ, IM.IIone (1 / 8) Θ.B (2 * tameC1 Θ.ε Θ.K + 2) y →
      0 < IM.FpSeq 3 (1 / 8) y ∧ |(IM.count (IM.completeHost m) y : ℝ) - IM.FpSeq 3 (1 / 8) y| ≤
        cIM * (m : ℝ) ^ (-((3 : ℕ) : ℝ)) * IM.FpSeq 3 (1 / 8) y)
    {mT : ℕ} {K₃ : ℝ}
    (htilt : ∀ (v : RegNode n) (d : ℕ), v.Consistent d → mT ≤ v.m →
      IM.IIone (1 / 8) Θ.B (2 * tameC1 Θ.ε Θ.K + 2) (resSeq d v) →
      ∀ u ∈ v.residual, (∀ S ∈ v.nbhds d u, IM.IIone (1 / 8) Θ.B (2 * tameC1 Θ.ε Θ.K + 2) (resSeq d (v.expose u S))) →
        ∀ S ∈ v.nbhds d u, (((v.expose u S).completions d).card : ℝ) ≤
          Real.exp K₃ * qBeta d v u S * (v.completions d).card)
    {ηH : ℝ} {mH : ℕ}
    (hfbp : ∀ (D : DegSeq n), D.graphs.Nonempty → mH ≤ D.R.card → 1 ≤ D.avgDeg →
      (D.maxDeg : ℝ) ≤ 4 * Θ.K / (Θ.ε / 4) * D.avgDeg → Θ.ε / 4 / (2 * (4 * Θ.K)) * D.M * D.avgDeg ≤ D.M2 →
        D.avgDeg ^ 3 ≤ ηH * D.R.card → (1 : ℝ) / 3 ≤ D.cFBp * D.graphs.card)
    {CF : ℝ} {mF : ℕ}
    (hfb : ∀ (D : DegSeq n), D.graphs.Nonempty → mF ≤ D.R.card → 1 ≤ D.avgDeg →
      (D.maxDeg : ℝ) ≤ 4 * Θ.K / (Θ.ε / 4) * D.avgDeg → Θ.ε / 4 / (2 * (4 * Θ.K)) * D.M * D.avgDeg ≤ D.M2 →
        D.avgDeg ^ 2 ≤ (4 * Θ.K * Θ.Cstar) ^ 2 * D.R.card → Real.exp (-(CF * D.avgDeg)) ≤ D.cFB * D.graphs.card)
    (hηH : 0 < ηH) (hCF : 0 ≤ CF)
    (hcp : cIM ≤ Θ.cp) (hcp0 : 0 ≤ Θ.cp) (hm1 : 1 ≤ Θ.m₁) (hcube : 2 * Θ.cp ≤ (Θ.m₁ : ℚ) ^ 3)
    (hΓ : 3 ≤ Θ.Γ) (hBs2 : 2 ≤ Θ.Bstar) (hBsK : 20 / 19 * Real.exp K₃ ≤ Θ.Bstar)
    (hCenv : 4 * (Θ.K : ℝ) * CF ≤ Θ.Cenv)
    {d : ℕ} (h2 : 2 * d ≤ n - 1) (hnd : Even (n * d)) {v : RegNode n} (hv : v.Consistent d)
    (hform : (Θ.nodeType d v).isFormula = true)
    (hmIM : mIM + 1 ≤ v.m) (hmT : mT ≤ v.m) (hmH : mH + 1 ≤ v.m) (hmF : mF + 1 ≤ v.m)
    (hm64 : 64 / (Θ.ε : ℝ) + 2 ≤ v.m)
    (hX : 2 / (Θ.ηZ : ℝ) + 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε + 1 ≤ 6 * (Θ.B : ℝ) * (v.m : ℝ) ^ ((1 : ℝ) / 8))
    (hT5 : (24 * (Θ.K : ℝ) * Θ.B) ^ 24 / ηH ^ 8 ≤ ((v.m - 1 : ℕ) : ℝ) ^ 5) :
    Θ.ExactConds n d v ∧ Θ.Ureal d v ≤ 2 * Θ.Γ * Θ.Kfac v.m * (v.completions d).card ∧
      ∀ h : v.residual.Nonempty, ∀ S ∈ v.nbhds d (exposed (Θ.rule d) v h),
        Θ.Ureal d (v.expose (exposed (Θ.rule d) v h) S) ≤
          (Θ.Γ : ℝ) * Θ.Kfac (v.m - 1) / (1 - (Θ.cp : ℝ) / ((v.m - 1 : ℕ) : ℝ) ^ 3) *
            ((v.expose (exposed (Θ.rule d) v h) S).completions d).card := by
  classical
  -- design constants
  have hεq : 0 < Θ.ε := hD.ε_pos
  have hε : (0 : ℝ) < Θ.ε := by exact_mod_cast hεq
  have hKq : 2 ≤ Θ.K := hD.K_ge
  have hK : (2 : ℝ) ≤ Θ.K := by exact_mod_cast hKq
  have hη0q : 0 < Θ.ηZ := hD.ηZ_pos
  have hη1q : Θ.ηZ ≤ 1 := by have := hD.ηT_le; linarith
  have hB0 : (0 : ℝ) < Θ.B := by exact_mod_cast hD.B_pos
  have hε8 : (Θ.ε : ℝ) ≤ 1 / 8 := by
    have h := (Rat.cast_le (K := ℝ)).2 hD.ε_le; push_cast at h; exact h
  have hΓr : (3 : ℝ) ≤ Θ.Γ := by exact_mod_cast hΓ
  have hcpr : cIM ≤ (Θ.cp : ℝ) := hcp
  have hcp0r : (0 : ℝ) ≤ Θ.cp := by exact_mod_cast hcp0
  -- the node
  obtain ⟨hm0, hpow⟩ := Rare.formula_facts Θ d hform
  have hm1v : Θ.m₁ < v.m := lt_of_le_of_lt (le_max_left _ _) hm0
  have hm3 : 3 ≤ v.m := by
    have : (3 : ℝ) ≤ v.m := by
      have : (8 : ℝ) ≤ 64 / (Θ.ε : ℝ) := by
        rw [le_div_iff₀ hε]; have := hD.ε_le; have : (Θ.ε : ℝ) ≤ 1 / 8 := by
          have h := (Rat.cast_le (K := ℝ)).2 hD.ε_le; push_cast at h; exact h
        linarith
      linarith
    exact_mod_cast this
  obtain ⟨hIIv, hIIc⟩ := FormulaNode.formula_IIone Θ hD h2 hnd hv hform hm64 hX
  obtain ⟨hFv, hNv_lo, hNv_hi⟩ := im1_node him hv (by omega) (by omega) hIIv hcpr
  -- `x_m = c_p/m³` and `x_{m−1}`
  have hxv : (Θ.cp : ℝ) / (v.m : ℝ) ^ 3 ≤ 1 / 2 := by
    have h := (kfac1_ge_one Θ hcp0 hm1 hcube (k := v.m + 1) (by omega)).2
    rw [show v.m + 1 - 1 = v.m by omega] at h
    have h' := (Rat.cast_le (K := ℝ)).2 h; push_cast at h'; exact h'
  have hxc : (Θ.cp : ℝ) / ((v.m - 1 : ℕ) : ℝ) ^ 3 ≤ 1 / 2 := by
    have h := (kfac1_ge_one Θ hcp0 hm1 hcube (k := v.m) hm1v).2
    have h' := (Rat.cast_le (K := ℝ)).2 h; push_cast at h'; exact h'
  have hmr1 : (1 : ℝ) ≤ ((v.m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ v.m - 1 by omega)
  have hxv0 : 0 ≤ (Θ.cp : ℝ) / (v.m : ℝ) ^ 3 := by positivity
  have hxc0 : 0 ≤ (Θ.cp : ℝ) / ((v.m - 1 : ℕ) : ℝ) ^ 3 := div_nonneg hcp0r (by positivity)
  -- `K_m`
  have hKsucc : (Θ.Kfac v.m : ℝ) = (Θ.Kfac (v.m - 1) : ℝ) * ((1 + 1 / (v.m : ℝ) ^ 2) *
      (1 + (Θ.cp : ℝ) / (v.m : ℝ) ^ 3) / (1 - (Θ.cp : ℝ) / ((v.m - 1 : ℕ) : ℝ) ^ 3)) := by
    have h := Kfac_succ Θ (k := v.m - 1) (by omega)
    rw [show v.m - 1 + 1 = v.m by omega] at h
    rw [h]; unfold kfac1; push_cast; rfl
  have hKc1 : (1 : ℝ) ≤ Θ.Kfac (v.m - 1) := by exact_mod_cast Kfac_ge_one Θ hcp0 hm1 hcube _
  have hKm1 : (1 : ℝ) ≤ Θ.Kfac v.m := by exact_mod_cast Kfac_ge_one Θ hcp0 hm1 hcube _
  -- `U(v)`
  have hUv : Θ.Ureal d v = Θ.Γ * Fp d v * Θ.Kfac v.m := by
    rw [Ureal_formula Θ hform]; exact max_eq_right (by positivity)
  have hUvpos : 0 < Θ.Ureal d v := by rw [hUv]; positivity
  have hNvpos : (0 : ℝ) < (v.completions d).card := by
    have : 0 < Fp d v * (1 - (Θ.cp : ℝ) / (v.m : ℝ) ^ 3) := mul_pos hFv (by linarith)
    linarith
  have hNvU : ((v.completions d).card : ℝ) ≤ Θ.Ureal d v := by
    rw [hUv]
    have h1 : (1 + (Θ.cp : ℝ) / (v.m : ℝ) ^ 3) * Fp d v ≤ 3 * Fp d v := by nlinarith
    have h2 : (3 : ℝ) ≤ Θ.Γ * Θ.Kfac v.m := by nlinarith
    nlinarith
  -- `D` at the node
  have hDv : 0 < Dm d v := by
    have hm' : (1 : ℝ) ≤ (v.m : ℝ) ^ ((1 : ℝ) / 8) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ v.m by omega))
      (by norm_num)
    have hD6 : 6 * (Θ.B : ℝ) * (v.m : ℝ) ^ ((1 : ℝ) / 8) ≤ (Dm d v : ℝ) := by
      refine Rare.eighth_of_pow hB0.le ?_ (by exact_mod_cast hpow)
      have : 0 ≤ Dm d v := mul_nonneg (lam_bounds h2).1 (Nat.cast_nonneg _)
      exact_mod_cast this
    have hXp : 0 < 2 / (Θ.ηZ : ℝ) + 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε + 1 := by positivity
    exact_mod_cast (lt_of_lt_of_le hXp (hX.trans hD6))
  have hXv : 2 / (Θ.ηZ : ℝ) + 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε + 1 ≤ (Dm d v : ℝ) := by
    refine hX.trans (Rare.eighth_of_pow hB0.le (by exact_mod_cast hDv.le) (by exact_mod_cast hpow))
  have hlam : 0 < lam n d := by
    by_contra hl; push Not at hl
    have : Dm d v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hl (Nat.cast_nonneg _)
    linarith
  have hlam2 : lam n d ≤ 1 / 2 := (lam_bounds h2).2
  -- the step
  have hmain : ∀ h : v.residual.Nonempty, 2 ≤ Θ.Btilde d v (exposed (Θ.rule d) v h) ∧
      ∑ S ∈ v.nbhds d (exposed (Θ.rule d) v h), Θ.Ureal d (v.expose (exposed (Θ.rule d) v h) S) ≤
        (1 - (slack v : ℝ)) * Θ.Ureal d v ∧
      (∀ S ∈ v.nbhds d (exposed (Θ.rule d) v h),
        Θ.nodeType d (v.expose (exposed (Θ.rule d) v h) S) ≠ .fbFallback →
        Θ.Ureal d (v.expose (exposed (Θ.rule d) v h) S) ≤
          qp d v (exposed (Θ.rule d) v h) S * Θ.Ureal d v * Θ.Btilde d v (exposed (Θ.rule d) v h)) ∧
      (∀ S ∈ v.nbhds d (exposed (Θ.rule d) v h),
        Θ.nodeType d (v.expose (exposed (Θ.rule d) v h) S) = .fbFallback →
        0 < ((v.expose (exposed (Θ.rule d) v h) S).completions d).card →
          0 < (resDS d (v.expose (exposed (Θ.rule d) v h) S)).cFB ∧
          1 ≤ ((resDS d (v.expose (exposed (Θ.rule d) v h) S)).cFB : ℝ) * qp d v (exposed (Θ.rule d) v h) S *
            Θ.Ureal d v * Θ.Btilde d v (exposed (Θ.rule d) v h)) ∧
      (∀ S ∈ v.nbhds d (exposed (Θ.rule d) v h),
        Θ.Ureal d (v.expose (exposed (Θ.rule d) v h) S) ≤
          (Θ.Γ : ℝ) * Θ.Kfac (v.m - 1) / (1 - (Θ.cp : ℝ) / ((v.m - 1 : ℕ) : ℝ) ^ 3) *
            ((v.expose (exposed (Θ.rule d) v h) S).completions d).card) := by
    intro h
    set u := exposed (Θ.rule d) v h with hu_def
    have hu : u ∈ v.residual := exposed_mem (Θ.rule d) v h
    have hBt : (2 : ℚ) ≤ Θ.Btilde d v u := hBs2.trans (Btilde_ge Θ u (by linarith))
    -- per-child facts
    have hcm : ∀ S, (v.expose u S).m = v.m - 1 := fun S => m_expose hu
    have hDc : ∀ S, Dm d (v.expose u S) = Dm d v - lam n d := fun S => by
      unfold Dm; rw [child_cm hu (by omega)]; ring
    have hDcpos : ∀ S, 0 < Dm d (v.expose u S) := fun S => by
      rw [hDc]
      have : (1 : ℝ) ≤ (Dm d v : ℝ) := by
        have : 0 ≤ 2 / (Θ.ηZ : ℝ) + 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε := by positivity
        linarith
      have : (1 : ℚ) ≤ Dm d v := by exact_mod_cast this
      linarith
    have hDcr : ∀ S, ((Dm d (v.expose u S) : ℚ) : ℝ) = (Dm d v : ℝ) - (lam n d : ℝ) := fun S => by
      rw [hDc]; push_cast; ring
    have hlamr : (lam n d : ℝ) ≤ 1 / 2 := by
      have h := (Rat.cast_le (K := ℝ)).2 hlam2; push_cast at h; exact h
    have hcKr : ∀ S, (2 + 4 * (Θ.K : ℝ)) / (Dm d (v.expose u S) : ℝ) ≤ Θ.ε / 4 := fun S => by
      have hpos : (0 : ℝ) < (Dm d (v.expose u S) : ℝ) := by exact_mod_cast hDcpos S
      rw [div_le_iff₀ hpos, hDcr]
      have h1 : 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε * (Θ.ε / 4) = 2 + 4 * Θ.K := by field_simp
      have h3 : 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε + 1 / 2 ≤ (Dm d v : ℝ) - lam n d := by
        have : 0 ≤ 2 / (Θ.ηZ : ℝ) := by positivity
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ Θ.ε / 4 by positivity)
      have e : (4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε + 1 / 2) * (Θ.ε / 4) =
          4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε * (Θ.ε / 4) + Θ.ε / 8 := by ring
      rw [e, h1] at h4
      linarith
    have hDc8 : ∀ S, (8 : ℝ) / Θ.ε ≤ (Dm d (v.expose u S) : ℝ) := fun S => by
      rw [hDcr]
      have h1 : (8 : ℝ) / Θ.ε ≤ 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε := by
        apply div_le_div_of_nonneg_right _ hε.le; linarith
      have : 0 ≤ 2 / (Θ.ηZ : ℝ) := by positivity
      linarith
    have hband : ∀ S ∈ v.nbhds d u, ∀ j ∈ (resDS d (v.expose u S)).R,
        (Θ.ε : ℝ) / 4 * (Dm d (v.expose u S) : ℝ) ≤ ((resDS d (v.expose u S)).y j : ℝ) ∧
        ((resDS d (v.expose u S)).y j : ℝ) ≤ 4 * Θ.K * (Dm d (v.expose u S) : ℝ) := fun S hS j hj => by
      have hcK : (2 + 4 * Θ.K) / Dm d (v.expose u S) ≤ Θ.ε / 4 := by
        have := hcKr S; exact_mod_cast this
      obtain ⟨a, b⟩ := child_band Θ h2 hεq hform (Θ.expose_mem_children d v h S hS) (hDcpos S) hcK j hj
      exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
    have hdeg : ∀ S ∈ v.nbhds d u, _ := fun S hS =>
      degseq_band (resDS d (v.expose u S)) (Dm d (v.expose u S) : ℝ) (Θ.ε / 4) (4 * Θ.K)
        (by show 0 < (v.expose u S).m; rw [hcm]; omega) (by positivity) (by linarith)
        (by have := hDc8 S; rw [div_le_iff₀ hε] at this; linarith) (hband S hS)
    have hcch : ∀ S ∈ v.nbhds d u, v.expose u S ∈ (Θ.tree n d).children v := fun S hS =>
      Θ.expose_mem_children d v h S hS
    have hcv : ∀ S ∈ v.nbhds d u, (v.expose u S).Consistent d := fun S hS =>
      consistent_child d (Θ.rule d) v hv _ (hcch S hS)
    have hcmr : ∀ S, ((v.expose u S).m : ℝ) = ((v.m - 1 : ℕ) : ℝ) := fun S => by rw [hcm]
    have him1c : ∀ S ∈ v.nbhds d u, 0 < Fp d (v.expose u S) ∧
        Fp d (v.expose u S) * (1 - (Θ.cp : ℝ) / ((v.m - 1 : ℕ) : ℝ) ^ 3) ≤ ((v.expose u S).completions d).card :=
      fun S hS => by
        obtain ⟨a, b, -⟩ := im1_node him (hcv S hS) (by rw [hcm]; omega) (by rw [hcm]; omega) (hIIc h S hS) hcpr
        rw [hcmr] at b; exact ⟨a, b⟩
    have hNcpos : ∀ S ∈ v.nbhds d u, (0 : ℝ) < ((v.expose u S).completions d).card := fun S hS => by
      obtain ⟨a, b⟩ := him1c S hS
      have : 0 < Fp d (v.expose u S) * (1 - (Θ.cp : ℝ) / ((v.m - 1 : ℕ) : ℝ) ^ 3) := mul_pos a (by linarith)
      linarith
    have hgr : ∀ S ∈ v.nbhds d u, (resDS d (v.expose u S)).graphs.Nonempty := fun S hS => by
      have h1 := hNcpos S hS
      rw [card_completions_graphs (hcv S hS)] at h1
      exact card_pos.1 (by exact_mod_cast h1)
    have hRc : ∀ S, ((resDS d (v.expose u S)).R.card : ℝ) = ((v.m - 1 : ℕ) : ℝ) := fun S => hcmr S
    -- `U(c) ≤ Φ N(c)`
    set Φ := (Θ.Γ : ℝ) * Θ.Kfac (v.m - 1) / (1 - (Θ.cp : ℝ) / ((v.m - 1 : ℕ) : ℝ) ^ 3) with hΦ
    have hUc : ∀ S ∈ v.nbhds d u, Θ.Ureal d (v.expose u S) ≤ Φ * ((v.expose u S).completions d).card :=
      fun S hS => by
        refine child_U_le Θ (v.expose u S) (hcv S hS) hΓr (by rw [hcm]) hKc1 hxc0 (by linarith)
          (fun _ => (him1c S hS).2) (fun hho => ?_)
        obtain ⟨d1, d2, d3, d4⟩ := hdeg S hS
        have hE : (v.expose u S).E.Nonempty := ⟨u, by rw [expose_E]; exact mem_insert_self _ _⟩
        have h8 := handoff_facts Θ hho hE
        have h8r : ((Dm d (v.expose u S) : ℚ) : ℝ) ^ 8 ≤ (6 * (Θ.B : ℝ)) ^ 8 * ((v.m - 1 : ℕ) : ℝ) := by
          rw [← hcmr]; exact_mod_cast h8.le
        refine hfbp _ (hgr S hS) (by show mH ≤ (v.expose u S).m; rw [hcm]; omega)
          (by have := hDc8 S; rw [div_le_iff₀ hε] at this; linarith) d3 d4 ?_
        rw [hRc]
        exact cube_bound (by unfold DegSeq.avgDeg; positivity) (by linarith) hηH hmr1 d2 h8r hT5
    -- TILT
    have hTc : ∀ S ∈ v.nbhds d u, (((v.expose u S).completions d).card : ℝ) ≤
        Real.exp K₃ * qBeta d v u S * (v.completions d).card :=
      htilt v d hv hmT hIIv u hu (fun S hS => hIIc h S hS)
    -- `Φ N(v) ≤ U(v) / (1 + m⁻²)`
    have hy : ((slack v : ℚ) : ℝ) = 1 / (2 * (v.m : ℝ) ^ 2) := by unfold slack; push_cast; ring
    have hmr : (3 : ℝ) ≤ v.m := by exact_mod_cast hm3
    have hx1 : 0 < 1 - (Θ.cp : ℝ) / ((v.m - 1 : ℕ) : ℝ) ^ 3 := by linarith
    have hΦ0 : 0 ≤ Φ := by rw [hΦ]; positivity
    have hΦN : Φ * (v.completions d).card ≤ Θ.Ureal d v / (1 + 1 / (v.m : ℝ) ^ 2) := by
      calc Φ * (v.completions d).card ≤ Φ * ((1 + (Θ.cp : ℝ) / (v.m : ℝ) ^ 3) * Fp d v) :=
            mul_le_mul_of_nonneg_left hNv_hi hΦ0
        _ = Θ.Ureal d v / (1 + 1 / (v.m : ℝ) ^ 2) := by
            rw [hUv, hKsucc, hΦ]; field_simp
    have hΦN' : Φ * (v.completions d).card ≤ Θ.Ureal d v := by
      refine hΦN.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ Θ.Ureal d v * (1 / (v.m : ℝ) ^ 2) := by positivity
      linarith
    have hsumN : ∑ S ∈ v.nbhds d u, (((v.expose u S).completions d).card : ℝ) = (v.completions d).card := by
      have := RowDom.sum_split d hu (fun _ => (1 : ℝ))
      simpa using this.symm
    refine ⟨hBt, ?_, ?_, ?_, hUc⟩
    · -- (E1)
      calc ∑ S ∈ v.nbhds d u, Θ.Ureal d (v.expose u S)
          ≤ ∑ S ∈ v.nbhds d u, Φ * ((v.expose u S).completions d).card := sum_le_sum hUc
        _ = Φ * (v.completions d).card := by rw [← mul_sum, hsumN]
        _ ≤ Θ.Ureal d v / (1 + 1 / (v.m : ℝ) ^ 2) := hΦN
        _ ≤ (1 - (slack v : ℝ)) * Θ.Ureal d v := by
            rw [hy, div_le_iff₀ (by positivity)]
            have hz0 : 0 ≤ 1 / (v.m : ℝ) ^ 2 := by positivity
            have hz1 : 1 / (v.m : ℝ) ^ 2 ≤ 1 := by
              rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
            have e : (1 - 1 / (2 * (v.m : ℝ) ^ 2)) * Θ.Ureal d v * (1 + 1 / (v.m : ℝ) ^ 2) =
                Θ.Ureal d v + Θ.Ureal d v * (1 / (v.m : ℝ) ^ 2) * (1 - 1 / (v.m : ℝ) ^ 2) / 2 := by
              field_simp; ring
            rw [e]
            have : 0 ≤ Θ.Ureal d v * (1 / (v.m : ℝ) ^ 2) * (1 - 1 / (v.m : ℝ) ^ 2) / 2 := by
              apply div_nonneg _ (by norm_num)
              exact mul_nonneg (mul_nonneg hUvpos.le hz0) (by linarith)
            linarith
    · -- (E2), (E3)
      intro S hS _
      have hq := qp_ge (d := d) (v := v) u hS
      have hq0 := qBeta_nonneg (d := d) (v := v) u S
      have hqp0 := qp_nonneg (d := d) (v := v) u S
      have hBtr : (Θ.Bstar : ℝ) ≤ (Θ.Btilde d v u : ℝ) := by exact_mod_cast Btilde_ge Θ u (by linarith)
      calc Θ.Ureal d (v.expose u S) ≤ Φ * ((v.expose u S).completions d).card := hUc S hS
        _ ≤ Φ * (Real.exp K₃ * qBeta d v u S * (v.completions d).card) :=
            mul_le_mul_of_nonneg_left (hTc S hS) hΦ0
        _ = Real.exp K₃ * qBeta d v u S * (Φ * (v.completions d).card) := by ring
        _ ≤ Real.exp K₃ * qBeta d v u S * Θ.Ureal d v :=
            mul_le_mul_of_nonneg_left hΦN' (by positivity)
        _ ≤ Real.exp K₃ * (20 / 19 * qp d v u S) * Θ.Ureal d v := by
            gcongr; linarith
        _ = 20 / 19 * Real.exp K₃ * (qp d v u S * Θ.Ureal d v) := by ring
        _ ≤ Θ.Bstar * (qp d v u S * Θ.Ureal d v) := mul_le_mul_of_nonneg_right hBsK (by positivity)
        _ ≤ Θ.Btilde d v u * (qp d v u S * Θ.Ureal d v) := mul_le_mul_of_nonneg_right hBtr (by positivity)
        _ = qp d v u S * Θ.Ureal d v * Θ.Btilde d v u := by ring
    · -- (E4)
      intro S hS hfbc _
      have hS' : S ⊆ v.cands d u := (mem_powersetCard.1 hS).1
      refine ⟨cFB_pos _ (hgr S hS), ?_⟩
      obtain ⟨d1, d2, d3, d4⟩ := hdeg S hS
      set avg := (resDS d (v.expose u S)).avgDeg with havg
      set Dp := ((Dm d (v.expose u S) : ℚ) : ℝ) with hDp
      have hC := fbFallback_facts Θ hfbc
      push Not at hC
      have hCr : Dp ^ 2 ≤ (Θ.Cstar : ℝ) ^ 2 * ((v.m - 1 : ℕ) : ℝ) := by
        rw [← hcmr, hDp]; exact_mod_cast hC.le
      have havg0 : 0 ≤ avg := by rw [havg]; unfold DegSeq.avgDeg; positivity
      have hDp0 : 0 ≤ Dp := by rw [hDp]; exact_mod_cast (hDcpos S).le
      have havg2 : avg ^ 2 ≤ (4 * Θ.K * Θ.Cstar) ^ 2 * ((resDS d (v.expose u S)).R.card : ℝ) := by
        rw [hRc]
        have h1 : avg ^ 2 ≤ (4 * Θ.K * Dp) ^ 2 := pow_le_pow_left₀ havg0 d2 2
        have h2 : (4 * (Θ.K : ℝ) * Dp) ^ 2 = 16 * (Θ.K : ℝ) ^ 2 * Dp ^ 2 := by ring
        have h3 : (4 * (Θ.K : ℝ) * Θ.Cstar) ^ 2 * ((v.m - 1 : ℕ) : ℝ) =
            16 * (Θ.K : ℝ) ^ 2 * ((Θ.Cstar : ℝ) ^ 2 * ((v.m - 1 : ℕ) : ℝ)) := by ring
        have h4 := mul_le_mul_of_nonneg_left hCr (show (0 : ℝ) ≤ 16 * (Θ.K : ℝ) ^ 2 by positivity)
        linarith
      have hsucc := hfb _ (hgr S hS) (by show mF ≤ (v.expose u S).m; rw [hcm]; omega)
        (by have := hDc8 S; rw [div_le_iff₀ hε] at this; linarith) d3 d4 havg2
      rw [← card_completions_graphs (hcv S hS)] at hsucc
      have hmay := mayFB_of_child Θ h2 hu hS' hm3 hlam hεq hKq hη0q.le hη1q hfbc
      have hBt_eq : Θ.Btilde d v u = Θ.Bstar * 3 ^ ⌈Θ.Cenv * Dm d v⌉₊ := by
        unfold Btilde; simp [hmay]
      set k := ⌈Θ.Cenv * Dm d v⌉₊ with hk
      have hexp : Real.exp (CF * avg) ≤ (3 : ℝ) ^ k := by
        have hDpv : Dp ≤ (Dm d v : ℝ) := by
          rw [hDp, hDcr]; have : (0 : ℝ) ≤ (lam n d : ℝ) := by exact_mod_cast (lam_bounds h2).1
          linarith
        have h1 : CF * avg ≤ (Θ.Cenv : ℝ) * (Dm d v : ℝ) := by
          have a1 : CF * avg ≤ CF * (4 * Θ.K * Dp) := mul_le_mul_of_nonneg_left d2 hCF
          have a2 : CF * (4 * Θ.K * Dp) ≤ CF * (4 * Θ.K * (Dm d v : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDpv (by positivity)) hCF
          have a3 : CF * (4 * Θ.K * (Dm d v : ℝ)) ≤ (Θ.Cenv : ℝ) * (Dm d v : ℝ) := by
            have := mul_le_mul_of_nonneg_right hCenv (show (0 : ℝ) ≤ (Dm d v : ℝ) by exact_mod_cast hDv.le)
            linarith
          linarith
        have h2' : (Θ.Cenv : ℝ) * (Dm d v : ℝ) ≤ (k : ℝ) := by
          have := Nat.le_ceil (Θ.Cenv * Dm d v)
          have h' := (Rat.cast_le (K := ℝ)).2 this; push_cast at h'; exact h'
        calc Real.exp (CF * avg) ≤ Real.exp (k : ℝ) := Real.exp_le_exp.2 (h1.trans h2')
          _ = Real.exp 1 ^ k := by rw [← Real.exp_natCast_mul, mul_one]
          _ ≤ (3 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos 1).le
              (Real.exp_one_lt_d9.le.trans (by norm_num)) k
      have hq := qp_ge (d := d) (v := v) u hS
      have hq0 := qBeta_nonneg (d := d) (v := v) u S
      have hqp0 := qp_nonneg (d := d) (v := v) u S
      have hcFB0 : (0 : ℝ) ≤ (resDS d (v.expose u S)).cFB := by exact_mod_cast DegSeq.cFB_nonneg _
      have hA : Real.exp (-(CF * avg)) ≤
          ((resDS d (v.expose u S)).cFB : ℝ) * (20 / 19 * Real.exp K₃) * (qp d v u S * Θ.Ureal d v) := by
        refine hsucc.trans ?_
        have b1 := hTc S hS
        have b2 : Real.exp K₃ * qBeta d v u S * (v.completions d).card ≤
            Real.exp K₃ * qBeta d v u S * Θ.Ureal d v :=
          mul_le_mul_of_nonneg_left hNvU (by positivity)
        have b3 : Real.exp K₃ * qBeta d v u S * Θ.Ureal d v ≤
            20 / 19 * Real.exp K₃ * (qp d v u S * Θ.Ureal d v) := by
          have : qBeta d v u S ≤ 20 / 19 * qp d v u S := by linarith
          have := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.exp K₃ * Θ.Ureal d v by positivity)
          nlinarith
        have b4 := mul_le_mul_of_nonneg_left (b1.trans (b2.trans b3)) hcFB0
        calc _ ≤ _ := b4
          _ = _ := by ring
      have hBt' : 20 / 19 * Real.exp K₃ * Real.exp (CF * avg) ≤ (Θ.Btilde d v u : ℝ) := by
        rw [hBt_eq]; push_cast
        have hBs0 : (0 : ℝ) ≤ Θ.Bstar := by exact_mod_cast (by linarith : (0 : ℚ) ≤ Θ.Bstar)
        exact mul_le_mul hBsK hexp (Real.exp_pos _).le hBs0
      have hP : 0 ≤ ((resDS d (v.expose u S)).cFB : ℝ) * (qp d v u S * Θ.Ureal d v) := by positivity
      calc (1 : ℝ) = Real.exp (-(CF * avg)) * Real.exp (CF * avg) := by rw [← Real.exp_add]; simp
        _ ≤ ((resDS d (v.expose u S)).cFB : ℝ) * (20 / 19 * Real.exp K₃) * (qp d v u S * Θ.Ureal d v) *
              Real.exp (CF * avg) := mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le
        _ = ((resDS d (v.expose u S)).cFB : ℝ) * (qp d v u S * Θ.Ureal d v) *
              (20 / 19 * Real.exp K₃ * Real.exp (CF * avg)) := by ring
        _ ≤ ((resDS d (v.expose u S)).cFB : ℝ) * (qp d v u S * Θ.Ureal d v) * Θ.Btilde d v u :=
            mul_le_mul_of_nonneg_left hBt' hP
        _ = _ := by ring
  have hiff : 0 < (v.completions d).card ↔ 0 < Θ.Ureal d v :=
    ⟨fun _ => hUvpos, fun _ => by exact_mod_cast hNvpos⟩
  have ht : Θ.nodeType d v = .outOfBand ∨ Θ.nodeType d v = .tame := by
    rw [Θ.nodeType_of_formula hform]; split_ifs <;> simp
  have hUv2 : Θ.Ureal d v ≤ 2 * Θ.Γ * Θ.Kfac v.m * (v.completions d).card := by
    rw [hUv]
    have hF2 : Fp d v ≤ 2 * (v.completions d).card := by nlinarith
    have : (0 : ℝ) ≤ Θ.Γ * Θ.Kfac v.m := by positivity
    calc (Θ.Γ : ℝ) * Fp d v * Θ.Kfac v.m = (Θ.Γ * Θ.Kfac v.m) * Fp d v := by ring
      _ ≤ (Θ.Γ * Θ.Kfac v.m) * (2 * (v.completions d).card) := mul_le_mul_of_nonneg_left hF2 this
      _ = _ := by ring
  refine ⟨?_, hUv2, fun h => (hmain h).2.2.2.2⟩
  unfold ExactConds
  rcases ht with ht | ht <;> rw [ht] <;>
    exact ⟨hiff, fun _ h => ⟨(hmain h).1, (hmain h).2.1, (hmain h).2.2.1, (hmain h).2.2.2.1⟩⟩

/-! ### Bounds for the visit leaf -/

theorem kfac1_le (Θ : FullParams) (hcp : 0 ≤ Θ.cp) (hm1 : 1 ≤ Θ.m₁) (hcube : 2 * Θ.cp ≤ (Θ.m₁ : ℚ) ^ 3)
    {k : ℕ} (hk : Θ.m₁ < k) :
    (kfac1 Θ k : ℝ) ≤ Real.exp ((1 + 3 * (Θ.cp : ℝ)) / ((k - 1 : ℕ) : ℝ) ^ 2) := by
  have hx := (kfac1_ge_one Θ hcp hm1 hcube hk).2
  have hxr : (Θ.cp : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 3 ≤ 1 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).2 hx; push_cast at h; exact h
  set j := ((k - 1 : ℕ) : ℝ) with hj
  have hj1 : (1 : ℝ) ≤ j := by rw [hj]; exact_mod_cast (show 1 ≤ k - 1 by omega)
  have hkj : (k : ℝ) = j + 1 := by rw [hj, Nat.cast_sub (by omega : 1 ≤ k)]; ring
  have hcpr : (0 : ℝ) ≤ Θ.cp := by exact_mod_cast hcp
  have hj2 : 0 < j ^ 2 := by positivity
  have hj3 : 0 < j ^ 3 := by positivity
  set x := (Θ.cp : ℝ) / j ^ 3 with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hxj : x ≤ (Θ.cp : ℝ) / j ^ 2 := div_le_div_of_nonneg_left hcpr hj2
    (by nlinarith [pow_le_pow_right₀ hj1 (show 2 ≤ 3 by norm_num)])
  have e1 : 1 + 1 / (k : ℝ) ^ 2 ≤ Real.exp (1 / j ^ 2) := by
    have a := Real.add_one_le_exp (1 / (k : ℝ) ^ 2)
    have b : 1 / (k : ℝ) ^ 2 ≤ 1 / j ^ 2 := by
      rw [hkj]; exact one_div_le_one_div_of_le hj2 (by nlinarith)
    have c := Real.exp_le_exp.2 b
    linarith
  have e2 : 1 + (Θ.cp : ℝ) / (k : ℝ) ^ 3 ≤ Real.exp ((Θ.cp : ℝ) / j ^ 2) := by
    have a := Real.add_one_le_exp ((Θ.cp : ℝ) / (k : ℝ) ^ 3)
    have b : (Θ.cp : ℝ) / (k : ℝ) ^ 3 ≤ (Θ.cp : ℝ) / j ^ 2 := by
      rw [hkj]
      apply div_le_div_of_nonneg_left hcpr hj2
      have h1 : j ^ 2 ≤ j ^ 3 := pow_le_pow_right₀ hj1 (by norm_num)
      have h2 : j ^ 3 ≤ (j + 1) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      linarith
    have c := Real.exp_le_exp.2 b
    linarith
  have e3 : 1 / (1 - x) ≤ Real.exp (2 * ((Θ.cp : ℝ) / j ^ 2)) := by
    have h1 : 1 / (1 - x) ≤ 1 + 2 * x := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have a := Real.add_one_le_exp (2 * x)
    have c := Real.exp_le_exp.2 (show 2 * x ≤ 2 * ((Θ.cp : ℝ) / j ^ 2) by linarith)
    linarith
  have hk' : (kfac1 Θ k : ℝ) = (1 + 1 / (k : ℝ) ^ 2) * (1 + (Θ.cp : ℝ) / (k : ℝ) ^ 3) * (1 / (1 - x)) := by
    unfold kfac1; push_cast; rw [hxdef, hj]; ring
  rw [hk']
  have hsplit : Real.exp ((1 + 3 * (Θ.cp : ℝ)) / j ^ 2) =
      Real.exp (1 / j ^ 2) * Real.exp ((Θ.cp : ℝ) / j ^ 2) * Real.exp (2 * ((Θ.cp : ℝ) / j ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hsplit]
  have p1 : 0 ≤ 1 + 1 / (k : ℝ) ^ 2 := by positivity
  have p2 : 0 ≤ 1 + (Θ.cp : ℝ) / (k : ℝ) ^ 3 := by positivity
  have p3 : 0 ≤ 1 / (1 - x) := by have : 0 < 1 - x := by linarith
                                  positivity
  exact mul_le_mul (mul_le_mul e1 e2 p2 (Real.exp_pos _).le) e3 p3 (by positivity)

theorem sum_inv_sq_shift (a m : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Ioc a m, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
  classical
  have hinj : Set.InjOn (fun k : ℕ => k - 1) (Ioc a m) := by
    intro x hx y hy hxy
    simp only [coe_Ioc, Set.mem_Ioc] at hx hy
    simp only at hxy; omega
  rw [← sum_image (f := fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2) hinj]
  have hsub : (Ioc a m).image (fun k : ℕ => k - 1) ⊆ Ioo 0 m := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hj
    rw [mem_Ioc] at hk; rw [mem_Ioo]; omega
  calc ∑ j ∈ (Ioc a m).image (fun k : ℕ => k - 1), (1 : ℝ) / (j : ℝ) ^ 2
      ≤ ∑ j ∈ Ioo 0 m, (1 : ℝ) / (j : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ j ∈ Ioo 0 m, ((j : ℝ) ^ 2)⁻¹ := by simp [one_div]
    _ ≤ 2 / ((0 : ℕ) + 1) := sum_Ioo_inv_sq_le 0 m
    _ = 2 := by norm_num

/-- `K_m ≤ K_∞ ≤ e^{2(1 + 3c_p)}`. -/
theorem Kfac_le (Θ : FullParams) (hcp : 0 ≤ Θ.cp) (hm1 : 1 ≤ Θ.m₁) (hcube : 2 * Θ.cp ≤ (Θ.m₁ : ℚ) ^ 3)
    (m : ℕ) : (Θ.Kfac m : ℝ) ≤ Real.exp (2 * (1 + 3 * (Θ.cp : ℝ))) := by
  have hcpr : (0 : ℝ) ≤ Θ.cp := by exact_mod_cast hcp
  have h1 : (Θ.Kfac m : ℝ) ≤ ∏ k ∈ Ioc Θ.m₁ m, Real.exp ((1 + 3 * (Θ.cp : ℝ)) / ((k - 1 : ℕ) : ℝ) ^ 2) := by
    unfold Kfac; push_cast
    refine prod_le_prod₀ (fun k hk => ?_) (fun k hk => ?_)
    · have := (kfac1_ge_one Θ hcp hm1 hcube (mem_Ioc.1 hk).1).1
      have h' : (0 : ℝ) ≤ (kfac1 Θ k : ℝ) := by exact_mod_cast (zero_le_one.trans this)
      unfold kfac1 at h'; push_cast at h'; exact h'
    · have := kfac1_le Θ hcp hm1 hcube (mem_Ioc.1 hk).1
      unfold kfac1 at this; push_cast at this; exact this
  rw [← Real.exp_sum] at h1
  refine h1.trans (Real.exp_le_exp.2 ?_)
  have hs : ∑ k ∈ Ioc Θ.m₁ m, (1 + 3 * (Θ.cp : ℝ)) / ((k - 1 : ℕ) : ℝ) ^ 2 =
      (1 + 3 * (Θ.cp : ℝ)) * ∑ k ∈ Ioc Θ.m₁ m, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  rw [hs]
  have := sum_inv_sq_shift Θ.m₁ m hm1
  have h0 : 0 ≤ 1 + 3 * (Θ.cp : ℝ) := by linarith
  have := mul_le_mul_of_nonneg_left this h0
  linarith

/-- If every degree is at most `1`, every pairing is simple, so FB′ outputs each graph with probability
`c ≥ 1 / N`. -/
theorem cFBp_graphs_ge_one (D : DegSeq n) (hy : ∀ j ∈ D.R, D.y j ≤ 1) (hgr : D.graphs.Nonempty) :
    1 ≤ (D.cFBp : ℝ) * D.graphs.card := by
  classical
  -- the owner map is injective
  have hnd : D.ownerList.Nodup := by
    unfold DegSeq.ownerList
    refine List.nodup_flatMap.2 ⟨fun j hj => ?_, ?_⟩
    · have : D.y j ≤ 1 := hy j (by simpa using hj)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [h]
    · refine List.Pairwise.imp (fun {a b} hab => ?_) (Finset.sort_nodup D.R fun x1 x2 => x1 ≤ x2)
      show List.Disjoint (List.replicate (D.y a) a) (List.replicate (D.y b) b)
      rw [List.disjoint_left]
      intro x hx hx'
      rw [List.eq_of_mem_replicate hx] at hx'
      exact hab (List.eq_of_mem_replicate hx')
  have hinj : Function.Injective D.owner := fun p q h => by
    unfold DegSeq.owner at h
    exact (List.Nodup.get_inj_iff hnd).1 h
  -- every pairing is in stratum `some 0`
  have hall : D.fbStratum 0 = D.pairings := by
    ext π
    rw [DegSeq.mem_fbStratum]
    refine ⟨fun h => h.1, fun hπ => ⟨hπ, ?_⟩⟩
    have hπ' := (Finset.mem_filter.1 hπ).2
    have hloops : D.loops π = 0 := by
      unfold DegSeq.loops
      have : (Finset.univ.filter fun p => D.owner p = D.owner (π p)) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; exact (hπ' p).2 (hinj h).symm
      rw [this]; simp
    have hmult : ∀ u w, D.mult π u w ≤ 1 := by
      intro u w
      unfold DegSeq.mult
      calc (Finset.univ.filter fun p => D.owner p = u ∧ D.owner (π p) = w).card
          ≤ (Finset.univ.filter fun p => D.owner p = u).card := card_le_card (fun p hp => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.1)
        _ ≤ 1 := by
            rw [Finset.card_le_one]
            intro a ha b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact hinj (ha.trans hb.symm)
    have hdoubles : D.doubles π = 0 := by
      unfold DegSeq.doubles
      rw [Finset.card_eq_zero]
      ext uv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      intro _ h; have := hmult uv.1 uv.2; omega
    show (if D.loops π = 0 ∧ ∀ u w, D.mult π u w ≤ 2 then some (D.doubles π) else none) = some 0
    have hc : D.loops π = 0 ∧ ∀ u w, D.mult π u w ≤ 2 := ⟨hloops, fun u w => (hmult u w).trans (by norm_num)⟩
    rw [if_pos hc, hdoubles]
  have hp : (0 : ℚ) < D.pairings.card := by exact_mod_cast DegSeq.pairings_pos hgr
  have hσ := sigma_ge_init D.fbpSystem (some (0, 0)) (by simp [DegSeq.fbpSystem])
  have hst : D.fbpSystem.states = D.pairings := rfl
  rw [hst] at hσ
  rw [DegSeq.fbp_success_eq, DegSeq.fbpStratum_zero, hall]
  have hσr : (1 : ℝ) / D.pairings.card ≤ (D.fbpSystem.sigma (some (0, 0)) : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 hσ; push_cast at h; exact h
  have hpr : (0 : ℝ) < D.pairings.card := by exact_mod_cast hp
  rw [div_le_iff₀ hpr] at hσr
  linarith

/-! ### The leaf `exact_of_design` -/

theorem rpow_eighth_ge {X B : ℝ} (hX : 0 ≤ X) (hB : 0 < B) {m : ℕ} (hm : (X / (6 * B)) ^ 8 ≤ m) :
    X ≤ 6 * B * (m : ℝ) ^ ((1 : ℝ) / 8) := by
  have h0 : 0 ≤ X / (6 * B) := by positivity
  have h1 : ((X / (6 * B)) ^ 8) ^ ((1 : ℝ) / 8) ≤ (m : ℝ) ^ ((1 : ℝ) / 8) :=
    Real.rpow_le_rpow (by positivity) hm (by norm_num)
  have h2 : ((X / (6 * B)) ^ 8) ^ ((1 : ℝ) / 8) = X / (6 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
  rw [h2, div_le_iff₀ (by positivity)] at h1
  linarith

/-- The visit-bound constant `a(Θ) = 2Γ e^{2(1 + 3c_p)}`. -/
noncomputable def visitConst (Θ : FullParams) : ℝ := 2 * Θ.Γ * Real.exp (2 * (1 + 3 * (Θ.cp : ℝ)))

/-- `D̄³ ≤ η n` at a HAND-OFF root: `d⁴ ≤ n` or `d < 6B n^{1/8}`. -/
theorem root_cube {d n : ℕ} {η B : ℝ} (hη : 0 < η) (hn1 : (1 : ℝ) ≤ n) (hn4 : 1 / η ^ 4 ≤ n)
    (hn5 : (6 * B) ^ 24 / η ^ 8 ≤ (n : ℝ) ^ 5) (h : d ^ 4 ≤ n ∨ (d : ℝ) ^ 8 < (6 * B) ^ 8 * n) :
    (d : ℝ) ^ 3 ≤ η * n := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rcases h with h | h
  · have h4 : (d : ℝ) ^ 4 ≤ n := by exact_mod_cast h
    rcases le_or_gt (d : ℝ) (1 / η) with hd | hd
    · have h1 : (d : ℝ) ^ 3 ≤ (1 / η) ^ 3 := pow_le_pow_left₀ hd0 hd 3
      have h2 : (1 / η) ^ 3 ≤ η * n := by
        have e : (1 / η) ^ 3 = 1 / η ^ 4 * η := by field_simp
        rw [e]
        have : 1 / η ^ 4 * η ≤ n * η := mul_le_mul_of_nonneg_right hn4 hη.le
        linarith
      linarith
    · have hd1 : 1 < η * d := by rwa [div_lt_iff₀ hη, mul_comm] at hd
      have h3 : (d : ℝ) ^ 3 * 1 ≤ (d : ℝ) ^ 3 * (η * d) := mul_le_mul_of_nonneg_left hd1.le (by positivity)
      have e : (d : ℝ) ^ 3 * (η * d) = η * d ^ 4 := by ring
      have h5 : η * (d : ℝ) ^ 4 ≤ η * n := mul_le_mul_of_nonneg_left h4 hη.le
      linarith
  · exact cube_bound (a := (d : ℝ)) (Dp := d) (K := 1 / 4) (B := B) (M := n) hd0 (by norm_num) hη hn1
      (by linarith) h.le (by rw [show 24 * (1 / 4 : ℝ) * B = 6 * B by ring]; exact hn5)

set_option maxHeartbeats 4000000 in
/-- **V.3 and the visit bound**: thresholds above which every visitable node satisfies (E1)–(E4) and
`U ≤ a(Θ) N`. -/
theorem design_core (ε K ηZ δZ B Cstar : ℚ) (hD : Design ε K ηZ δZ B) (hC : 0 < Cstar) :
    ∃ cp Bstar Cenv : ℚ, ∃ m₁ : ℕ, ∀ Θ : FullParams, Θ.HasDesign ε K ηZ δZ B Cstar → Θ.Above cp Bstar Cenv m₁ →
      ∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty →
        ∀ v, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v →
          Θ.ExactConds n d v ∧ Θ.Ureal d v ≤ visitConst Θ * (v.completions d).card := by
  classical
  have hε : (0 : ℝ) < ε := by exact_mod_cast hD.ε_pos
  have hε8 : (ε : ℝ) ≤ 1 / 8 := by
    have h := (Rat.cast_le (K := ℝ)).2 hD.ε_le; push_cast at h; exact h
  have hK : (2 : ℝ) ≤ K := by exact_mod_cast hD.K_ge
  have hB : (0 : ℝ) < B := by exact_mod_cast hD.B_pos
  have hηZ : (0 : ℝ) < ηZ := by exact_mod_cast hD.ηZ_pos
  have hCs : (0 : ℝ) < Cstar := by exact_mod_cast hC
  obtain ⟨-, hC0⟩ := FormulaNode.tameC1_nonneg hD
  set C := 2 * tameC1 ε K + 2 with hCdef
  have hCpos : 0 < C := by rw [hCdef]; linarith
  -- the literature constants
  obtain ⟨mIM, cIM, him⟩ := IM.im1_tame 3 (by norm_num) (1 / 8) B C (by norm_num) (by norm_num) hB hCpos
  obtain ⟨mT, K₃, htilt⟩ := tilt (1 / 8) B C (by norm_num) (by norm_num) hB hCpos
  set K₁ : ℝ := 4 * K / (ε / 4) with hK₁
  set κ : ℝ := ε / 4 / (2 * (4 * K)) with hκ
  have hK₁1 : 1 ≤ K₁ := by rw [hK₁, le_div_iff₀ (by positivity)]; linarith
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one (by positivity)]; linarith
  have hκ2 : κ ≤ 1 / 2 := by rw [hκ, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨ηH, hηH, mH, hfbp⟩ := DegSeq.fbp_succ K₁ κ hK₁1 hκ0 hκ1
  obtain ⟨CF₀, mF, hfb₀⟩ := DegSeq.fb_succ K₁ κ (4 * K * Cstar) hK₁1 hκ0 hκ1 (by positivity)
  set CF := max CF₀ 0 with hCF
  have hCF0 : 0 ≤ CF := le_max_right _ _
  -- thresholds
  set X : ℝ := 2 / (ηZ : ℝ) + 4 * (2 + 4 * (K : ℝ)) / ε + 1 with hX
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  set T5 : ℝ := (24 * (K : ℝ) * B) ^ 24 / ηH ^ 8 with hT5
  obtain ⟨thr, hthr⟩ : ∃ thr : ℕ, thr = max (mIM + 1) (max mT (max (mH + 1) (max (mF + 1)
      (max ⌈64 / (ε : ℝ) + 2⌉₊ (max (⌈(X / (6 * B)) ^ 8⌉₊ + 1) (max (⌈T5⌉₊ + 2)
        (max (⌈1 / ηH ^ 4⌉₊ + 1) (⌈(6 * (B : ℝ)) ^ 24 / ηH ^ 8⌉₊ + 1)))))))) := ⟨_, rfl⟩
  have hthr1 : mIM + 1 ≤ thr := by rw [hthr]; exact le_max_left _ _
  have hthr2 : mT ≤ thr := by rw [hthr]; exact le_max_of_le_right (le_max_left _ _)
  have hthr3 : mH + 1 ≤ thr := by rw [hthr]; exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hthr4 : mF + 1 ≤ thr := by
    rw [hthr]; exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hthr5 : ⌈64 / (ε : ℝ) + 2⌉₊ ≤ thr := by
    rw [hthr]; exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_left _ _))))
  have hthr6 : ⌈(X / (6 * B)) ^ 8⌉₊ + 1 ≤ thr := by
    rw [hthr]; exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _)))))
  have hthr7 : ⌈T5⌉₊ + 2 ≤ thr := by
    rw [hthr]; exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))))
  have hthr8 : ⌈1 / ηH ^ 4⌉₊ + 1 ≤ thr := by
    rw [hthr]; exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))))))
  have hthr9 : ⌈(6 * (B : ℝ)) ^ 24 / ηH ^ 8⌉₊ + 1 ≤ thr := by
    rw [hthr]; exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))))))
  refine ⟨⌈cIM⌉₊ + 1, ⌈20 / 19 * Real.exp K₃⌉₊ + 2, ⌈4 * (K : ℝ) * CF⌉₊, thr, ?_⟩
  intro Θ hdes hab n d h2 hne
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hdes
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hab
  obtain ⟨G, hG⟩ := hne
  have hnd : Even (n * d) := RowDom.even_nd hG
  have hcp1 : (1 : ℚ) ≤ Θ.cp := by
    have : (1 : ℚ) ≤ ⌈cIM⌉₊ + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    linarith
  have hcp0 : (0 : ℚ) ≤ Θ.cp := by linarith
  have hm1 : 1 ≤ Θ.m₁ := by
    by_contra h; push Not at h
    have h0 : Θ.m₁ = 0 := by omega
    rw [h0] at a6; push_cast at a6; linarith
  have hΓ3 : (3 : ℝ) ≤ Θ.Γ := by exact_mod_cast a4
  have hΓ0 : (0 : ℝ) ≤ Θ.Γ := by linarith
  have hEc : (1 : ℝ) ≤ Real.exp (2 * (1 + 3 * (Θ.cp : ℝ))) := Real.one_le_exp (by
    have : (0 : ℝ) ≤ Θ.cp := by exact_mod_cast hcp0
    linarith)
  have ha3 : 3 ≤ visitConst Θ := by
    unfold visitConst
    have : (3 : ℝ) ≤ Θ.Γ := by exact_mod_cast a4
    nlinarith
  -- formula nodes
  have hFE : ∀ w, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) w → (Θ.nodeType d w).isFormula = true →
      Θ.ExactConds n d w ∧ Θ.Ureal d w ≤ 2 * Θ.Γ * Θ.Kfac w.m * (w.completions d).card ∧
      ∀ h : w.residual.Nonempty, ∀ S ∈ w.nbhds d (exposed (Θ.rule d) w h),
        Θ.Ureal d (w.expose (exposed (Θ.rule d) w h) S) ≤
          (Θ.Γ : ℝ) * Θ.Kfac (w.m - 1) / (1 - (Θ.cp : ℝ) / ((w.m - 1 : ℕ) : ℝ) ^ 3) *
            ((w.expose (exposed (Θ.rule d) w h) S).completions d).card := by
    intro w hw hf
    have hw' := Θ.visitable_consistent d hw
    obtain ⟨hm0, -⟩ := Rare.formula_facts Θ d hf
    have hm1v : Θ.m₁ < w.m := lt_of_le_of_lt (le_max_left _ _) hm0
    have hvm : ∀ t, t ≤ thr → t ≤ w.m := fun t ht => by omega
    have hD' : Design Θ.ε Θ.K Θ.ηZ Θ.δZ Θ.B := by rw [e1, e2, e3, e4, e5]; exact hD
    refine (formula_exact Θ hD' (mIM := mIM) (cIM := cIM) (by rw [e1, e2, e5]; exact him)
      (mT := mT) (K₃ := K₃) (fun v d => by rw [e1, e2, e5]; exact htilt n d v)
      (ηH := ηH) (mH := mH) (by rw [e1, e2]; exact hfbp n)
      (CF := CF) (mF := mF) ?_ hηH hCF0 ?_ (by linarith) hm1 a6 a4 ?_ ?_ ?_ h2 hnd hw' hf
      (hvm _ hthr1)
      (hvm _ hthr2)
      (hvm _ hthr3)
      (hvm _ hthr4) ?_ ?_ ?_)
    · intro D hgr hmF h1 h2' h3 h4
      rw [e1, e2, e6] at *
      have := hfb₀ n D hgr hmF h1 h2' h3 h4
      have hav : 0 ≤ D.avgDeg := by unfold DegSeq.avgDeg; positivity
      refine le_trans (Real.exp_le_exp.2 ?_) this
      have := mul_le_mul_of_nonneg_right (le_max_left CF₀ 0) hav
      linarith
    · have : (cIM : ℝ) ≤ (⌈cIM⌉₊ : ℝ) := Nat.le_ceil cIM
      have h' : ((⌈cIM⌉₊ + 1 : ℚ) : ℝ) ≤ (Θ.cp : ℝ) := by exact_mod_cast a1
      push_cast at h'; linarith
    · have : (2 : ℚ) ≤ ⌈20 / 19 * Real.exp K₃⌉₊ + 2 := by
        have : (0 : ℚ) ≤ ⌈20 / 19 * Real.exp K₃⌉₊ := Nat.cast_nonneg _
        linarith
      linarith
    · have h1 : 20 / 19 * Real.exp K₃ ≤ (⌈20 / 19 * Real.exp K₃⌉₊ : ℝ) := Nat.le_ceil _
      have h' : ((⌈20 / 19 * Real.exp K₃⌉₊ + 2 : ℚ) : ℝ) ≤ (Θ.Bstar : ℝ) := by exact_mod_cast a2
      push_cast at h'; linarith
    · have h1 : 4 * (K : ℝ) * CF ≤ (⌈4 * (K : ℝ) * CF⌉₊ : ℝ) := Nat.le_ceil _
      have h' : ((⌈4 * (K : ℝ) * CF⌉₊ : ℚ) : ℝ) ≤ (Θ.Cenv : ℝ) := by exact_mod_cast a3
      push_cast at h'; rw [e2]; linarith
    · have h1 : 64 / (ε : ℝ) + 2 ≤ (⌈64 / (ε : ℝ) + 2⌉₊ : ℝ) := Nat.le_ceil _
      have h2' : ⌈64 / (ε : ℝ) + 2⌉₊ ≤ w.m := hvm _ hthr5
      have h3 : (⌈64 / (ε : ℝ) + 2⌉₊ : ℝ) ≤ w.m := by exact_mod_cast h2'
      rw [e1]; linarith
    · have h1 : (X / (6 * B)) ^ 8 ≤ (⌈(X / (6 * B)) ^ 8⌉₊ : ℝ) := Nat.le_ceil _
      have h2' : ⌈(X / (6 * B)) ^ 8⌉₊ + 1 ≤ w.m :=
        hvm _ hthr6
      have h3 : (⌈(X / (6 * B)) ^ 8⌉₊ : ℝ) ≤ w.m := by exact_mod_cast (by omega : ⌈(X / (6 * B)) ^ 8⌉₊ ≤ w.m)
      rw [e1, e2, e3, e5]
      exact rpow_eighth_ge hX0 hB (by linarith)
    · have h1 : T5 ≤ (⌈T5⌉₊ : ℝ) := Nat.le_ceil _
      have h2' : ⌈T5⌉₊ + 2 ≤ w.m := hvm _ hthr7
      have h3 : (⌈T5⌉₊ : ℝ) + 1 ≤ ((w.m - 1 : ℕ) : ℝ) := by
        have : ⌈T5⌉₊ + 1 ≤ w.m - 1 := by omega
        exact_mod_cast this
      have h4 : (1 : ℝ) ≤ ((w.m - 1 : ℕ) : ℝ) := by
        have : (0 : ℝ) ≤ (⌈T5⌉₊ : ℝ) := Nat.cast_nonneg _
        linarith
      have h5 : ((w.m - 1 : ℕ) : ℝ) ≤ ((w.m - 1 : ℕ) : ℝ) ^ 5 := by
        calc ((w.m - 1 : ℕ) : ℝ) = ((w.m - 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ ((w.m - 1 : ℕ) : ℝ) ^ 5 := pow_le_pow_right₀ h4 (by norm_num)
      rw [e2, e5]; linarith
  intro v hvis
  have hv := Θ.visitable_consistent d hvis
  refine ⟨?_, ?_⟩
  · by_cases hf : (Θ.nodeType d v).isFormula = true
    · exact (hFE v hvis hf).1
    · -- terminal nodes
      unfold ExactConds
      split
      · trivial
      · trivial
      · intro hN
        rw [card_completions_graphs hv] at hN
        exact cFB_pos _ (card_pos.1 hN)
      · intro hN
        rw [card_completions_graphs hv] at hN
        exact cFBp_pos _ (card_pos.1 hN)
      · rename_i heq; exact absurd (by rw [heq]; rfl) hf
      · rename_i heq; exact absurd (by rw [heq]; rfl) hf

  · cases hvis with
    | root =>
      have hv0 := RegNode.consistent_root (n := n) d
      have hN0 : (0 : ℝ) ≤ ((RegNode.root n).completions d).card := Nat.cast_nonneg _
      by_cases hf : (Θ.nodeType d (RegNode.root n)).isFormula = true
      · obtain ⟨-, hU, -⟩ := hFE _ Visitable.root hf
        refine hU.trans (mul_le_mul_of_nonneg_right ?_ hN0)
        unfold visitConst
        have := Kfac_le Θ hcp0 hm1 a6 (RegNode.root n).m
        have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 * Θ.Γ by positivity)
        linarith
      · have hNle : ((RegNode.root n).completions d).card ≤ visitConst Θ * ((RegNode.root n).completions d).card :=
          le_mul_of_one_le_left hN0 (by linarith)
        unfold Ureal
        split
        · exact hNle
        · exact hNle
        · exact hNle
        · rename_i heq
          split_ifs with h0
          · positivity
          · -- a HAND-OFF root: `1/c ≤ 3N`
            have hgr : (resDS d (RegNode.root n)).graphs.Nonempty := by
              rw [← card_pos, ← card_completions_graphs hv0, completions_root]; exact card_pos.2 ⟨G, hG⟩
            have hres : ∀ j, (RegNode.root n).resDeg d j = d := fun j => by
              simp [RegNode.resDeg, RegNode.root]
            have hm : (RegNode.root n).m = n := by simp [RegNode.m, RegNode.residual, RegNode.root]
            have h3 : (1 : ℝ) / 3 ≤ ((resDS d (RegNode.root n)).cFBp : ℝ) * (resDS d (RegNode.root n)).graphs.card := by
              rcases le_or_gt d 1 with hd | hd
              · have := cFBp_graphs_ge_one (resDS d (RegNode.root n)) (fun j _ => by
                  show (RegNode.root n).resDeg d j ≤ 1; rw [hres]; exact hd) hgr
                linarith
              · -- FB-SUCC′ (b) at the root
                obtain ⟨hb1, -, hH⟩ : ¬ (RegNode.root n).m ≤ Θ.m0 n ∧ True ∧
                    (Dm d (RegNode.root n) ^ 8 < (6 * Θ.B) ^ 8 * (RegNode.root n).m ∨
                      ((RegNode.root n).E = ∅ ∧ d ^ 4 ≤ n)) := by
                  unfold nodeType at heq
                  split_ifs at heq with q1 q2
                  rename_i q3
                  exact ⟨q1, trivial, q3⟩
                rw [hm] at hb1
                have hnm1 : Θ.m₁ < n := lt_of_le_of_lt (le_max_left _ _) (not_le.1 hb1)
                have hnthr : thr ≤ n := by omega
                have hn2 : 2 ≤ n := by omega
                have hDroot : Dm d (RegNode.root n) = d := by
                  unfold Dm lam; rw [hm]
                  have : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < n - 1 by omega)
                  field_simp
                obtain ⟨b1, b2, b3, b4⟩ := degseq_band (resDS d (RegNode.root n)) (d : ℝ) 1 1
                  (by show 0 < (RegNode.root n).m; rw [hm]; omega) one_pos le_rfl
                  (by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                      linarith)
                  (fun j _ => by
                    show 1 * (d : ℝ) ≤ ((RegNode.root n).resDeg d j : ℝ) ∧ ((RegNode.root n).resDeg d j : ℝ) ≤ 1 * d
                    rw [hres]; simp)
                have havg : (resDS d (RegNode.root n)).avgDeg = d := by linarith
                have hRn : ((resDS d (RegNode.root n)).R.card : ℝ) = n := by
                  show ((RegNode.root n).m : ℝ) = n; rw [hm]
                refine hfbp n _ hgr (by show mH ≤ (RegNode.root n).m; rw [hm]; omega)
                  (by rw [havg]; exact_mod_cast hd.le) ?_ ?_ ?_
                · rw [havg] at b3 ⊢; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
                  rw [div_one, one_mul] at b3; nlinarith
                · have hM0 : (0 : ℝ) ≤ (resDS d (RegNode.root n)).M := Nat.cast_nonneg _
                  have hav0 : (0 : ℝ) ≤ (resDS d (RegNode.root n)).avgDeg := by rw [havg]; positivity
                  have : κ * (resDS d (RegNode.root n)).M * (resDS d (RegNode.root n)).avgDeg ≤
                      1 / (2 * 1) * (resDS d (RegNode.root n)).M * (resDS d (RegNode.root n)).avgDeg := by
                    have := mul_nonneg hM0 hav0
                    nlinarith
                  linarith
                · rw [havg, hRn]
                  have hn4 : 1 / ηH ^ 4 ≤ (n : ℝ) := by
                    have h1 := Nat.le_ceil (1 / ηH ^ 4)
                    have h2 : (⌈1 / ηH ^ 4⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast (hthr8.trans hnthr)
                    linarith
                  have hn5 : (6 * (B : ℝ)) ^ 24 / ηH ^ 8 ≤ (n : ℝ) ^ 5 := by
                    have h1 := Nat.le_ceil ((6 * (B : ℝ)) ^ 24 / ηH ^ 8)
                    have h2 : (⌈(6 * (B : ℝ)) ^ 24 / ηH ^ 8⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast (hthr9.trans hnthr)
                    have h3 : (n : ℝ) ≤ (n : ℝ) ^ 5 := by
                      have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
                      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
                        _ ≤ (n : ℝ) ^ 5 := pow_le_pow_right₀ this (by norm_num)
                    linarith
                  refine root_cube hηH (by exact_mod_cast (show 1 ≤ n by omega)) hn4 hn5 ?_
                  rcases hH with hH | hH
                  · right
                    rw [hDroot, hm, e5] at hH
                    exact_mod_cast hH
                  · left; exact hH.2
            have hc0 : (0 : ℝ) < (resDS d (RegNode.root n)).cFBp := by
              rcases lt_or_ge (0 : ℝ) ((resDS d (RegNode.root n)).cFBp : ℝ) with h | h
              · exact h
              · exfalso
                have : ((resDS d (RegNode.root n)).cFBp : ℝ) * (resDS d (RegNode.root n)).graphs.card ≤ 0 :=
                  mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)
                linarith
            rw [div_le_iff₀ hc0, card_completions_graphs hv0]
            have : (3 : ℝ) * (resDS d (RegNode.root n)).graphs.card ≤
                visitConst Θ * (resDS d (RegNode.root n)).graphs.card :=
              mul_le_mul_of_nonneg_right ha3 (Nat.cast_nonneg _)
            nlinarith
        · rename_i heq; exact absurd (by rw [heq]; rfl) hf
        · rename_i heq; exact absurd (by rw [heq]; rfl) hf
    | @child w _ hw hterm hc =>
      have hfw := Θ.isFormula_of_not_terminal hterm
      obtain ⟨-, -, hch⟩ := hFE w hw hfw
      have hc' : v ∈ RegNode.children d (Θ.rule d) w := hc
      unfold RegNode.children at hc'
      split_ifs at hc' with hne'
      · obtain ⟨S, hS, rfl⟩ := mem_image.1 hc'
        refine (hch hne' S hS).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
        obtain ⟨hm0, -⟩ := Rare.formula_facts Θ d hfw
        have hm1w : Θ.m₁ < w.m := lt_of_le_of_lt (le_max_left _ _) hm0
        have hx := (kfac1_ge_one Θ hcp0 hm1 a6 hm1w).2
        have hxr : (Θ.cp : ℝ) / ((w.m - 1 : ℕ) : ℝ) ^ 3 ≤ 1 / 2 := by
          have h := (Rat.cast_le (K := ℝ)).2 hx; push_cast at h; exact h
        have hK := Kfac_le Θ hcp0 hm1 a6 (w.m - 1)
        unfold visitConst
        rw [div_le_iff₀ (by linarith)]
        have h1 : (Θ.Γ : ℝ) * Θ.Kfac (w.m - 1) ≤ Θ.Γ * Real.exp (2 * (1 + 3 * (Θ.cp : ℝ))) :=
          mul_le_mul_of_nonneg_left hK hΓ0
        have h2 : 0 ≤ (Θ.Γ : ℝ) * Real.exp (2 * (1 + 3 * (Θ.cp : ℝ))) := by positivity
        nlinarith
      · simp at hc'

/-- **Exactness (V.3)**: the leaf `exact_of_design` of `Full/Split.lean`. -/
theorem exact_of_design_main (ε K ηZ δZ B Cstar : ℚ) (hD : Design ε K ηZ δZ B) (hC : 0 < Cstar) :
    ∃ cp Bstar Cenv : ℚ, ∃ m₁ : ℕ, ∀ Θ : FullParams, Θ.HasDesign ε K ηZ δZ B Cstar → Θ.Above cp Bstar Cenv m₁ →
      ∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty →
        ∀ v, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → Θ.ExactConds n d v := by
  obtain ⟨cp, Bs, Ce, m₁, h⟩ := design_core ε K ηZ δZ B Cstar hD hC
  exact ⟨cp, Bs, Ce, m₁, fun Θ h1 h2 n d h3 h4 v h5 => (h Θ h1 h2 n d h3 h4 v h5).1⟩

/-- **Visit bound (V.3 (ii))**: the leaf `visit_of_design` of `Full/Split.lean`, with `A = 2Γ e^{2(1 + 3c_p)}`. -/
theorem visit_of_design_main (ε K ηZ δZ B Cstar : ℚ) (hD : Design ε K ηZ δZ B) (hC : 0 < Cstar) :
    ∃ cp Bstar Cenv : ℚ, ∃ m₁ : ℕ, ∀ Θ : FullParams, Θ.HasDesign ε K ηZ δZ B Cstar → Θ.Above cp Bstar Cenv m₁ →
      ∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty →
        ∀ v, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v →
          Θ.U n d v ≤ A * ((v.completions d).card : ℝ≥0∞) := by
  obtain ⟨cp, Bs, Ce, m₁, h⟩ := design_core ε K ηZ δZ B Cstar hD hC
  refine ⟨cp, Bs, Ce, m₁, fun Θ h1 h2 => ⟨ENNReal.ofReal (visitConst Θ), ENNReal.ofReal_lt_top,
    fun n d h3 h4 v h5 => ?_⟩⟩
  have hU := (h Θ h1 h2 n d h3 h4 v h5).2
  unfold U
  calc ENNReal.ofReal (Θ.Ureal d v) ≤ ENNReal.ofReal (visitConst Θ * (v.completions d).card) :=
        ENNReal.ofReal_le_ofReal hU
    _ = ENNReal.ofReal (visitConst Θ) * ((v.completions d).card : ℝ≥0∞) := by
        rw [ENNReal.ofReal_mul' (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end ExactDesign

end RegularSampling
