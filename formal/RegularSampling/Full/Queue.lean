/-
  Lemma QUEUE (full_proof.md IV.5), deterministic: along a SAR-FULL path, ratios and co-ratios move by at most
  `c_K / D` per exposure, OUT-OF-BAND nodes expose an out-of-band vertex, and so a near-severe vertex at stage `m`
  forces `T′ + 1` extreme vertices `T′` stages higher.
-/
import RegularSampling.Full.Algorithm

namespace RegularSampling

open scoped ENNReal

/-! ### Paths in an exposure tree -/

/-- A path from `w` to `v` starts with a child of `w` (unless it is empty). -/
theorem Visitable.head {ν β : Type} [DecidableEq β] {T : ExpTree ν β} {P : NodePrograms ν β} {w v : ν}
    (h : Visitable T P w v) : w = v ∨ ∃ c ∈ T.children w, P.isTerminal w = false ∧ Visitable T P c v := by
  induction h with
  | root => exact Or.inl rfl
  | child hu hnt hc ih =>
    rcases ih with rfl | ⟨c', hc', hnt', hv'⟩
    · exact Or.inr ⟨_, hc, hnt, Visitable.root⟩
    · exact Or.inr ⟨c', hc', hnt', Visitable.child hv' hnt hc⟩

namespace RegNode

variable {n : ℕ} {v : RegNode n} {u : Fin n} {S : Finset (Fin n)}

theorem residual_expose (_hu : u ∈ v.residual) : (v.expose u S).residual = v.residual.erase u := by
  ext j
  simp only [residual, expose, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
  tauto

theorem m_expose (hu : u ∈ v.residual) : (v.expose u S).m = v.m - 1 := by
  rw [m, residual_expose hu, Finset.card_erase_of_mem hu]; rfl

/-- Exposing `u` with neighbourhood `S ⊆ cands` lowers the residual degree of each other residual vertex `j` by
`[j ∈ S]`. -/
theorem resDeg_expose {d : ℕ} (hu : u ∈ v.residual) {j : Fin n} (hj : j ∈ v.residual) (hju : j ≠ u)
    (hS : S ⊆ v.cands d u) :
    ((v.expose u S).resDeg d j : ℚ) = v.resDeg d j - if j ∈ S then 1 else 0 := by
  classical
  have huE : u ∉ v.E := by simpa [residual] using hu
  have hjE : j ∉ v.E := by simpa [residual] using hj
  have hfil : ((v.expose u S).E.filter fun i => (v.expose u S).A i j = true) =
      if j ∈ S then insert u (v.E.filter fun i => v.A i j = true) else v.E.filter fun i => v.A i j = true := by
    rw [expose_E, Finset.filter_insert, expose_A_u hjE hju]
    have hE : (v.E.filter fun i => (v.expose u S).A i j = true) = v.E.filter fun i => v.A i j = true :=
      Finset.filter_congr fun i hi => by rw [expose_A_of_mem huE (Or.inl hi)]
    by_cases hjS : j ∈ S <;> simp [hjS, hE]
  unfold resDeg
  rw [hfil]
  by_cases hjS : j ∈ S
  · have hpos : 0 < v.resDeg d j := (mem_cands.1 (hS hjS)).2.2
    unfold resDeg at hpos
    rw [if_pos hjS, if_pos hjS, Finset.card_insert_of_notMem (by simp [huE])]
    have hle : (v.E.filter fun i => v.A i j = true).card + 1 ≤ d := by omega
    push_cast [Nat.cast_sub hle, Nat.cast_sub (by omega : (v.E.filter fun i => v.A i j = true).card ≤ d)]
    ring
  · rw [if_neg hjS, if_neg hjS]; ring

end RegNode

namespace FullParams

/-! ### One exposure moves a ratio by at most `c_K / D` -/

theorem ratio_step_bound {lam Dc y s K : ℚ} (hl0 : 0 ≤ lam) (hl : lam ≤ 1 / 2) (hDc : 0 < Dc) (hs : s = 0 ∨ s = 1)
    (hy : 0 ≤ y) (hr : y / (Dc + lam) ≤ 2 * K) :
    |(y - s) / Dc - y / (Dc + lam)| ≤ (2 + 4 * K) / Dc := by
  have hDu : 0 < Dc + lam := by linarith
  have e : (y - s) / Dc - y / (Dc + lam) = (lam * (y / (Dc + lam)) - s) / Dc := by
    field_simp; ring
  have hr0 : 0 ≤ y / (Dc + lam) := div_nonneg hy hDu.le
  have hK : 0 ≤ K := by linarith
  rw [e, abs_div, abs_of_pos hDc]
  apply div_le_div_of_nonneg_right _ hDc.le
  have h1 : lam * (y / (Dc + lam)) ≤ K := by nlinarith
  have h2 : 0 ≤ lam * (y / (Dc + lam)) := mul_nonneg hl0 hr0
  rw [abs_le]; rcases hs with rfl | rfl <;> constructor <;> linarith

theorem coratio_step_bound {lam M y s : ℚ} (hl : lam ≤ 1 / 2) (hM : 1 < M) (hs : s = 0 ∨ s = 1)
    (hy0 : 0 ≤ y) (hyM : y ≤ M) :
    |((M - 1) - (y - s)) / ((1 - lam) * (M - 1)) - (M - y) / ((1 - lam) * M)| ≤ 1 / ((1 - lam) * (M - 1)) := by
  have h1 : 0 < 1 - lam := by linarith
  have hM1 : 0 < M - 1 := by linarith
  have hM0 : 0 < M := by linarith
  have e : ((M - 1) - (y - s)) / ((1 - lam) * (M - 1)) - (M - y) / ((1 - lam) * M) =
      ((M - y) / M - (1 - s)) / ((1 - lam) * (M - 1)) := by
    field_simp; ring
  have hq0 : 0 ≤ (M - y) / M := div_nonneg (by linarith) hM0.le
  have hq1 : (M - y) / M ≤ 1 := by rw [div_le_one hM0]; linarith
  rw [e, abs_div, abs_of_pos (mul_pos h1 hM1)]
  apply div_le_div_of_nonneg_right _ (mul_pos h1 hM1).le
  rw [abs_le]; rcases hs with rfl | rfl <;> constructor <;> linarith

theorem lam_bounds {n d : ℕ} (h2 : 2 * d ≤ n - 1) : 0 ≤ lam n d ∧ lam n d ≤ 1 / 2 := by
  unfold lam
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos (n - 1) with h | h
  · have : d = 0 := by omega
    subst this; simp
  · rw [div_le_iff₀ (by exact_mod_cast h)]
    have : (2 * d : ℚ) ≤ ((n - 1 : ℕ) : ℚ) := by exact_mod_cast h2
    linarith

/-! ### Formula and OUT-OF-BAND nodes -/

variable (Θ : FullParams) {n : ℕ} {d : ℕ}

theorem severe_false_of_formula {u : RegNode n} (h : (Θ.nodeType d u).isFormula = true) {j : Fin n}
    (hj : j ∈ u.residual) : Θ.severe d u j = false := by
  by_contra hs
  have hs' : Θ.severe d u j = true := by simpa using hs
  unfold nodeType at h
  by_cases hb : u.m ≤ Θ.m0 n
  · rw [if_pos hb] at h; simp [NodeType.isFormula] at h
  · rw [if_neg hb, if_pos (Or.inl ⟨j, hj, hs'⟩)] at h
    split_ifs at h <;> simp [NodeType.isFormula] at h

theorem nodeType_of_formula {u : RegNode n} (h : (Θ.nodeType d u).isFormula = true) :
    Θ.nodeType d u = if ∃ j ∈ u.residual, Θ.inBand d u j = false then .outOfBand else .tame := by
  unfold nodeType at h ⊢
  split_ifs at h ⊢ <;> simp_all [NodeType.isFormula]

/-- Non-severe vertices have positive ratio and co-ratio, ratio `≤ 2K`, and `y_j ≤ m − 1`. -/
theorem nonsevere_facts {u : RegNode n} {j : Fin n} (hs : Θ.severe d u j = false) :
    Θ.ε / 2 ≤ ratio d u j ∧ ratio d u j ≤ 2 * Θ.K ∧ Θ.ε / 2 ≤ coratio d u j := by
  unfold severe at hs
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at hs
  exact ⟨hs.1.1, hs.1.2, hs.2⟩

/-- At an OUT-OF-BAND node the exposed vertex has the largest score. -/
theorem score_le_exposed {u : RegNode n} (ht : Θ.nodeType d u = .outOfBand) (h : u.residual.Nonempty) :
    ∀ k ∈ u.residual, Θ.score d u k ≤ Θ.score d u (RegNode.exposed (Θ.rule d) u h) := by
  classical
  obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image u.residual (Θ.score d u) h
  set best := u.residual.filter fun j => ∀ k ∈ u.residual, Θ.score d u k ≤ Θ.score d u j with hbest
  have hne : best.Nonempty := ⟨b, by rw [hbest, Finset.mem_filter]; exact ⟨hb, hbmax⟩⟩
  have hrule : Θ.rule d u = some (best.min' hne) := by
    unfold rule; rw [if_pos ht]; simp only [hbest]; rw [dif_pos hne]
  have hmem : best.min' hne ∈ u.residual ∧ ∀ k ∈ u.residual, Θ.score d u k ≤ Θ.score d u (best.min' hne) :=
    Finset.mem_filter.1 (Finset.min'_mem _ _)
  have hex : RegNode.exposed (Θ.rule d) u h = best.min' hne := by
    unfold RegNode.exposed; rw [hrule]; simp only; rw [if_pos hmem.1]
  rw [hex]; exact hmem.2

theorem one_lt_score_iff {r rb ε K : ℚ} (hr : 0 < r) (hrb : 0 < rb) (hK : 0 < K) :
    1 < max (max (ε / r) (r / K)) (ε / rb) ↔ (r < ε ∨ K < r ∨ rb < ε) := by
  rw [lt_max_iff, lt_max_iff, one_lt_div hr, one_lt_div hK, one_lt_div hrb]
  tauto

/-- **One step.** Exposing at a formula node moves each remaining vertex's ratio and co-ratio by at most
`c_K / D_c` (`c_K = 2 + 4K`, `D_c = D` at the child). -/
theorem step_bounds (hε : 0 < Θ.ε) {w c : RegNode n} (h2 : 2 * d ≤ n - 1) (hw : (Θ.nodeType d w).isFormula = true)
    (hc : c ∈ (Θ.tree n d).children w) (hDc : 0 < Dm d c) {i : Fin n} (hi : i ∈ c.residual) :
    i ∈ w.residual ∧ c.m = w.m - 1 ∧
      |ratio d c i - ratio d w i| ≤ (2 + 4 * Θ.K) / Dm d c ∧
      |coratio d c i - coratio d w i| ≤ (2 + 4 * Θ.K) / Dm d c := by
  classical
  have hc' : c ∈ RegNode.children d (Θ.rule d) w := hc
  unfold RegNode.children at hc'
  split_ifs at hc' with hne
  · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hc'
    have hxw := RegNode.exposed_mem (Θ.rule d) w hne
    set x := RegNode.exposed (Θ.rule d) w hne with hx
    rw [RegNode.residual_expose hxw, Finset.mem_erase] at hi
    obtain ⟨hix, hiw⟩ := hi
    have hSc : S ⊆ w.cands d x := (Finset.mem_powersetCard.1 hS).1
    have hres := RegNode.resDeg_expose hxw hiw hix hSc
    have hm := RegNode.m_expose (S := S) hxw
    obtain ⟨hl0, hl⟩ := lam_bounds h2
    obtain ⟨hr1, hr2, hr3⟩ := nonsevere_facts Θ (severe_false_of_formula Θ hw hiw)
    refine ⟨hiw, hm, ?_, ?_⟩ <;>
    · -- the stage arithmetic
      have hDc' := hDc
      unfold Dm at hDc'
      have hpos : (0 : ℚ) < (((w.expose x S).m - 1 : ℕ) : ℚ) := by
        by_contra hneg; push Not at hneg
        have : lam n d * (((w.expose x S).m - 1 : ℕ) : ℚ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl0 hneg
        linarith
      have hc2 : 2 ≤ (w.expose x S).m := by
        have : 0 < (w.expose x S).m - 1 := by exact_mod_cast hpos
        omega
      have hcm : (((w.expose x S).m - 1 : ℕ) : ℚ) = ((w.m - 1 : ℕ) : ℚ) - 1 := by
        rw [hm]
        have : w.m - 1 - 1 + 1 = w.m - 1 := by omega
        rw [← this]; push_cast; ring
      have hM : (1 : ℚ) < ((w.m - 1 : ℕ) : ℚ) := by linarith
      have hlpos : 0 < lam n d := by
        rcases hl0.lt_or_eq with h | h
        · exact h
        · rw [← h, zero_mul] at hDc'; exact absurd hDc' (lt_irrefl 0)
      have hs : (if i ∈ S then (1 : ℚ) else 0) = 0 ∨ (if i ∈ S then (1 : ℚ) else 0) = 1 := by
        split_ifs <;> simp
      first
      | -- ratio
        unfold ratio
        have hDw : Dm d w = Dm d (w.expose x S) + lam n d := by
          unfold Dm; rw [hcm]; ring
        rw [hres, hDw]
        refine ratio_step_bound hl0 hl hDc hs (Nat.cast_nonneg _) ?_
        rw [← hDw]; exact hr2
      | -- co-ratio
        unfold coratio Dbar at hr3 ⊢
        rw [hres, hcm]
        have hyM : ((w.resDeg d i : ℕ) : ℚ) ≤ ((w.m - 1 : ℕ) : ℚ) := by
          have hden : 0 < (1 - lam n d) * ((w.m - 1 : ℕ) : ℚ) := by
            apply mul_pos <;> linarith
          have : 0 < ((((w.m - 1 : ℕ) : ℚ)) - w.resDeg d i) / ((1 - lam n d) * ((w.m - 1 : ℕ) : ℚ)) := by
            linarith
          have := (div_pos_iff_of_pos_right hden).1 this
          linarith
        refine (coratio_step_bound hl hM hs (Nat.cast_nonneg _) hyM).trans ?_
        unfold Dm; rw [hcm]
        have hM1 : 0 < ((w.m - 1 : ℕ) : ℚ) - 1 := by linarith
        rw [div_le_div_iff₀ (by apply mul_pos <;> linarith) (by positivity)]
        have hK0 : 0 ≤ Θ.K := by linarith
        have h1 : 1 ≤ (2 + 4 * Θ.K) * (1 - lam n d) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h1 hM1.le, mul_le_mul_of_nonneg_right hl hM1.le]
  · simp at hc'

theorem child_residual {u c : RegNode n} (hc : c ∈ (Θ.tree n d).children u) :
    ∃ x ∈ u.residual, c.residual = u.residual.erase x := by
  classical
  have hc' : c ∈ RegNode.children d (Θ.rule d) u := hc
  unfold RegNode.children at hc'
  split_ifs at hc' with hne
  · obtain ⟨S, -, rfl⟩ := Finset.mem_image.1 hc'
    have hxw := RegNode.exposed_mem (Θ.rule d) u hne
    exact ⟨_, hxw, RegNode.residual_expose hxw⟩
  · simp at hc'

theorem m_le_of_visitable {w v : RegNode n} (h : Visitable (Θ.tree n d) (Θ.programs n d) w v) : v.m ≤ w.m := by
  induction h with
  | root => exact le_rfl
  | child _ _ hc ih =>
    obtain ⟨x, hx, he⟩ := child_residual Θ hc
    unfold RegNode.m at ih ⊢
    rw [he, Finset.card_erase_of_mem hx]
    omega

theorem isFormula_of_not_terminal {u : RegNode n} (h : (Θ.programs n d).isTerminal u = false) :
    (Θ.nodeType d u).isFormula = true := by
  simpa [programs] using h

theorem Dm_mono {u v : RegNode n} (h2 : 2 * d ≤ n - 1) (h : v.m ≤ u.m) : Dm d v ≤ Dm d u := by
  unfold Dm
  have : ((v.m - 1 : ℕ) : ℚ) ≤ ((u.m - 1 : ℕ) : ℚ) := by exact_mod_cast Nat.sub_le_sub_right h 1
  exact mul_le_mul_of_nonneg_left this (lam_bounds h2).1

/-- At a formula node with an out-of-band vertex, the exposed vertex (the one missing from a child) is out of band. -/
theorem exposed_oob (hε : 0 < Θ.ε) (hK : 0 < Θ.K) {w c : RegNode n} (hform : (Θ.nodeType d w).isFormula = true)
    (hc : c ∈ (Θ.tree n d).children w) {x : Fin n} (hx : x ∈ w.residual) (he : c.residual = w.residual.erase x)
    {j : Fin n} (hjw : j ∈ w.residual)
    (hjoob : ratio d w j < Θ.ε ∨ Θ.K < ratio d w j ∨ coratio d w j < Θ.ε) :
    ratio d w x < Θ.ε ∨ Θ.K < ratio d w x ∨ coratio d w x < Θ.ε := by
  classical
  obtain ⟨hj1, -, hj3⟩ := nonsevere_facts Θ (severe_false_of_formula Θ hform hjw)
  obtain ⟨hy1, -, hy3⟩ := nonsevere_facts Θ (severe_false_of_formula Θ hform hx)
  have hoob : Θ.nodeType d w = .outOfBand := by
    rw [nodeType_of_formula Θ hform, if_pos]
    refine ⟨j, hjw, ?_⟩
    unfold inBand
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le]
    rcases hjoob with h | h | h
    · left; left; exact h
    · left; right; exact h
    · right; exact h
  have hne : w.residual.Nonempty := ⟨j, hjw⟩
  have hxe : x = RegNode.exposed (Θ.rule d) w hne := by
    have hc' : c ∈ RegNode.children d (Θ.rule d) w := hc
    unfold RegNode.children at hc'
    rw [dif_pos hne] at hc'
    obtain ⟨S, -, rfl⟩ := Finset.mem_image.1 hc'
    have hxw := RegNode.exposed_mem (Θ.rule d) w hne
    rw [RegNode.residual_expose hxw] at he
    by_contra hneq
    have h1 : RegNode.exposed (Θ.rule d) w hne ∈ w.residual.erase x := by
      rw [Finset.mem_erase]; exact ⟨fun h' => hneq h'.symm, hxw⟩
    rw [← he, Finset.mem_erase] at h1
    exact h1.1 rfl
  have hsc := score_le_exposed Θ hoob hne j hjw
  rw [← hxe] at hsc
  have hj1' : 0 < ratio d w j := by linarith
  have hj3' : 0 < coratio d w j := by linarith
  have hy1' : 0 < ratio d w x := by linarith
  have hy3' : 0 < coratio d w x := by linarith
  have hjs : 1 < Θ.score d w j := (one_lt_score_iff hj1' hj3' hK).2 hjoob
  exact (one_lt_score_iff hy1' hy3' hK).1 (lt_of_lt_of_le hjs hsc)

/-- **The induction behind QUEUE.** Going up `k ≤ T′` stages from `v` along the path: the residual sets are nested
with `k` exposed vertices in between, every remaining ratio moved by at most `k c_K / D`, and every vertex exposed in
between was out of band when exposed (so it is out of band up to `k c_K / D` at the top). -/
theorem queue_aux (hε : 0 < Θ.ε) (hε8 : Θ.ε ≤ 1 / 8) (hK : 2 ≤ Θ.K) (h2 : 2 * d ≤ n - 1) (v : RegNode n)
    (j : Fin n) (hj : j ∈ v.residual) (hns : Θ.nearSevere d v j = true) (hD : 0 < Dm d v) (T' : ℕ)
    (hT' : (T' : ℚ) * ((2 + 4 * Θ.K) / Dm d v) ≤ Θ.ε / 2 - 2 * ((2 + 4 * Θ.K) / Dm d v)) :
    ∀ k : ℕ, k ≤ T' → ∀ w, Visitable (Θ.tree n d) (Θ.programs n d) w v → w.m = v.m + k →
      v.residual ⊆ w.residual ∧ (w.residual \ v.residual).card = k ∧
      (∀ i ∈ v.residual, |ratio d w i - ratio d v i| ≤ k * ((2 + 4 * Θ.K) / Dm d v) ∧
        |coratio d w i - coratio d v i| ≤ k * ((2 + 4 * Θ.K) / Dm d v)) ∧
      ∀ x ∈ w.residual \ v.residual, ratio d w x < Θ.ε + k * ((2 + 4 * Θ.K) / Dm d v) ∨
        Θ.K - k * ((2 + 4 * Θ.K) / Dm d v) < ratio d w x ∨
        coratio d w x < Θ.ε + k * ((2 + 4 * Θ.K) / Dm d v) := by
  classical
  set δ := (2 + 4 * Θ.K) / Dm d v with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; apply div_nonneg <;> linarith
  have hns' := hns
  unfold nearSevere at hns'
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hns'
  rw [← hδ] at hns'
  intro k
  induction k with
  | zero =>
    intro _ w hw hm
    rcases Visitable.head hw with rfl | ⟨c, hc, -, hcv⟩
    · refine ⟨subset_rfl, by simp, fun i _ => by simp, fun x hx => by simp at hx⟩
    · exfalso
      have h1 := m_le_of_visitable Θ hcv
      obtain ⟨x, hx, he⟩ := child_residual Θ hc
      have : c.m + 1 = w.m := by
        unfold RegNode.m; rw [he, Finset.card_erase_of_mem hx]
        have : 0 < w.residual.card := Finset.card_pos.2 ⟨x, hx⟩
        omega
      omega
  | succ k ih =>
    intro hk w hw hm
    rcases Visitable.head hw with rfl | ⟨c, hc, hnt, hcv⟩
    · omega
    have hform := isFormula_of_not_terminal Θ hnt
    obtain ⟨x, hx, he⟩ := child_residual Θ hc
    have hcm : c.m = v.m + k := by
      have : c.m + 1 = w.m := by
        unfold RegNode.m; rw [he, Finset.card_erase_of_mem hx]
        have : 0 < w.residual.card := Finset.card_pos.2 ⟨x, hx⟩
        omega
      omega
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih (by omega) c hcv hcm
    have hDc : Dm d v ≤ Dm d c := Dm_mono h2 (by omega)
    have hstep : ∀ i ∈ c.residual, i ∈ w.residual ∧ |ratio d c i - ratio d w i| ≤ δ ∧
        |coratio d c i - coratio d w i| ≤ δ := by
      intro i hi
      obtain ⟨hiw, -, h1, h3⟩ := step_bounds Θ hε h2 hform hc (lt_of_lt_of_le hD hDc) hi
      have hle : (2 + 4 * Θ.K) / Dm d c ≤ δ := by
        rw [hδ]; exact div_le_div_of_nonneg_left (by linarith) hD hDc
      exact ⟨hiw, h1.trans hle, h3.trans hle⟩
    have hxv : x ∉ v.residual := fun h => by
      have := ih1 h; rw [he] at this; simp at this
    have hsd : w.residual \ v.residual = insert x (c.residual \ v.residual) := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_insert, he, Finset.mem_erase]
      constructor
      · rintro ⟨hy, hyv⟩
        by_cases hyx : y = x
        · exact Or.inl hyx
        · exact Or.inr ⟨⟨hyx, hy⟩, hyv⟩
      · rintro (hyx | ⟨⟨_, hy⟩, hyv⟩)
        · rw [hyx]; exact ⟨hx, hxv⟩
        · exact ⟨hy, hyv⟩
    have hkδ : 0 ≤ (k : ℚ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ0
    -- (ii) at `w`
    have h3 : ∀ i ∈ v.residual, |ratio d w i - ratio d v i| ≤ ((k + 1 : ℕ) : ℚ) * δ ∧
        |coratio d w i - coratio d v i| ≤ ((k + 1 : ℕ) : ℚ) * δ := by
      intro i hi
      obtain ⟨-, s1, s2⟩ := hstep i (ih1 hi)
      obtain ⟨t1, t2⟩ := ih3 i hi
      push_cast
      constructor
      · calc |ratio d w i - ratio d v i| ≤ |ratio d c i - ratio d w i| + |ratio d c i - ratio d v i| := by
              rw [abs_sub_comm (ratio d c i)]; exact abs_sub_le _ _ _
          _ ≤ (k + 1) * δ := by linarith
      · calc |coratio d w i - coratio d v i| ≤ |coratio d c i - coratio d w i| + |coratio d c i - coratio d v i| := by
              rw [abs_sub_comm (coratio d c i)]; exact abs_sub_le _ _ _
          _ ≤ (k + 1) * δ := by linarith
    refine ⟨fun i hi => (hstep i (ih1 hi)).1, ?_, h3, ?_⟩
    · rw [hsd, Finset.card_insert_of_notMem (by simp [he]), ih2]
    · intro y hy
      rw [hsd, Finset.mem_insert] at hy
      push_cast
      rcases hy with hyx | hy
      · -- `y` is the vertex exposed at `w`: out of band, because `j` is
        rw [hyx]
        have hjw : j ∈ w.residual := (hstep j (ih1 hj)).1
        obtain ⟨r1, r2⟩ := h3 j hj
        push_cast at r1 r2
        rw [abs_le] at r1 r2
        have hk1 : ((k : ℚ) + 1) * δ ≤ T' * δ := by
          apply mul_le_mul_of_nonneg_right _ hδ0; exact_mod_cast hk
        have hjoob : ratio d w j < Θ.ε ∨ Θ.K < ratio d w j ∨ coratio d w j < Θ.ε := by
          rcases hns' with (h | h) | h
          · left; linarith
          · right; left; linarith
          · right; right; linarith
        rcases exposed_oob Θ hε (by linarith) hform hc hx he hjw hjoob with h | h | h
        · left; linarith
        · right; left; linarith
        · right; right; linarith
      · obtain ⟨hyc, -⟩ := Finset.mem_sdiff.1 hy
        obtain ⟨-, s1, s2⟩ := hstep y hyc
        rw [abs_le] at s1 s2
        rcases ih4 y hy with h | h | h
        · left; linarith
        · right; left; linarith
        · right; right; linarith

end FullParams

namespace Rare

open FullParams

/-- **QUEUE (IV.5).** Let `w` lie above `v` on a SAR-FULL path (every node from `w` down to `v`'s parent is a
formula node), `T′ = w.m − v.m`. If some residual vertex of `v` is near-severe, `D ≥ 12 c_K/ε` at `v` and
`T′ = ⌊(ε/2) D / c_K⌋ − 2` (`c_K = 2 + 4K`), then at `w` at least `T′ + 1` residual vertices are
`(3ε/2, 2K/3)`-extreme: the `T′` vertices exposed in between (each had score `> 1`, so was out of band), and `j`. -/
theorem queue_main (Θ : FullParams) (hε0 : 0 < Θ.ε) (hε : Θ.ε ≤ 1 / 8) (hK : 2 ≤ Θ.K) (n d : ℕ) (h2 : 2 * d ≤ n - 1)
    (w v : RegNode n) (hwv : Visitable (Θ.tree n d) (Θ.programs n d) w v)
    (j : Fin n) (hj : j ∈ v.residual) (hns : Θ.nearSevere d v j = true)
    (hD : 12 * (2 + 4 * Θ.K) / Θ.ε ≤ Dm d v) (T' : ℕ)
    (hT' : (T' : ℤ) = ⌊Θ.ε / 2 * Dm d v / (2 + 4 * Θ.K)⌋ - 2) (hm : w.m = v.m + T') :
    T' + 1 ≤ (w.residual.filter fun i => ratio d w i < 3 * Θ.ε / 2 ∨ 2 * Θ.K / 3 < ratio d w i ∨
      coratio d w i < 3 * Θ.ε / 2).card := by
  classical
  set δ := (2 + 4 * Θ.K) / Dm d v with hδ
  have hcK : 0 < 2 + 4 * Θ.K := by linarith
  have hD0 : 0 < Dm d v := lt_of_lt_of_le (by positivity) hD
  have hδ0 : 0 < δ := div_pos hcK hD0
  have hT'le : (T' : ℚ) * δ ≤ Θ.ε / 2 - 2 * δ := by
    have h1 : ((T' : ℤ) : ℚ) ≤ Θ.ε / 2 * Dm d v / (2 + 4 * Θ.K) - 2 := by
      rw [hT']; push_cast
      linarith [Int.floor_le (Θ.ε / 2 * Dm d v / (2 + 4 * Θ.K))]
    push_cast at h1
    calc (T' : ℚ) * δ ≤ (Θ.ε / 2 * Dm d v / (2 + 4 * Θ.K) - 2) * δ := mul_le_mul_of_nonneg_right h1 hδ0.le
      _ = Θ.ε / 2 - 2 * δ := by rw [hδ]; field_simp
  obtain ⟨i1, i2, i3, i4⟩ := queue_aux Θ hε0 hε hK h2 v j hj hns hD0 T' hT'le T' le_rfl w hwv hm
  rw [← hδ] at i3 i4
  have hsub : insert j (w.residual \ v.residual) ⊆ w.residual.filter fun i => ratio d w i < 3 * Θ.ε / 2 ∨
      2 * Θ.K / 3 < ratio d w i ∨ coratio d w i < 3 * Θ.ε / 2 := by
    intro y hy
    rw [Finset.mem_insert] at hy
    rw [Finset.mem_filter]
    rcases hy with rfl | hy
    · refine ⟨i1 hj, ?_⟩
      obtain ⟨r1, r2⟩ := i3 y hj
      rw [abs_le] at r1 r2
      have hns' := hns
      unfold nearSevere at hns'
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hns'
      rw [← hδ] at hns'
      rcases hns' with (h | h) | h
      · left; linarith
      · right; left; linarith
      · right; right; linarith
    · refine ⟨(Finset.mem_sdiff.1 hy).1, ?_⟩
      rcases i4 y hy with h | h | h
      · left; linarith
      · right; left; linarith
      · right; right; linarith
  have hjn : j ∉ w.residual \ v.residual := fun h => (Finset.mem_sdiff.1 h).2 hj
  calc T' + 1 = (insert j (w.residual \ v.residual)).card := by rw [Finset.card_insert_of_notMem hjn, i2]
    _ ≤ _ := Finset.card_le_card hsub

end Rare

end RegularSampling
