/-
  The corollary (Q), (Z) of ORDER (full_proof.md IV.6): near-severe and near-Z2 formula nodes at stage `m` are rare.
  Deterministic part: QUEUE gives `T′ + 1` extreme vertices `T′` stages higher; under the cap they are extreme at a
  fixed suffix (KFOLD-λ). A near-Z2 node gives many deviating vertices at a fixed suffix (JOINT-λ).
-/
import RegularSampling.Full.OrderProb

namespace RegularSampling

namespace Rare

open Finset RegNode FullParams

variable {n : ℕ}

/-! ### Relaxation with general thresholds -/

theorem relaxed_gen {l mu xi yu e a b η₁ : ℝ} (hl0 : 0 < l) (hl : l ≤ 1 / 2) (hmu : 1 < mu) (hxi0 : 0 ≤ xi)
    (hxi : xi ≤ η₁ * (l * (mu - 1))) (he0 : 0 ≤ e) (he : e ≤ xi) (hη0 : 0 ≤ η₁) (hη1 : η₁ ≤ 1) (hb : 0 ≤ b)
    (ha : 0 ≤ a) (hoob : yu / (l * (mu - 1)) < a ∨ b < yu / (l * (mu - 1)) ∨ ((mu - 1) - yu) / ((1 - l) * (mu - 1)) < a) :
    (yu + e) / (l * (mu - 1 + xi)) < a + η₁ ∨ b - η₁ * b < (yu + e) / (l * (mu - 1 + xi)) ∨
      ((mu - 1 + xi) - (yu + e)) / ((1 - l) * (mu - 1 + xi)) < a + η₁ := by
  have hm1 : 0 < mu - 1 := by linarith
  have hDu : 0 < l * (mu - 1) := mul_pos hl0 hm1
  have hDk : 0 < l * (mu - 1 + xi) := mul_pos hl0 (by linarith)
  have h1l : 0 < 1 - l := by linarith
  have hDbk : 0 < (1 - l) * (mu - 1 + xi) := mul_pos h1l (by linarith)
  have hlx : l * xi ≤ η₁ * (l * (mu - 1)) := by nlinarith
  rcases hoob with h | h | h
  · left
    rw [div_lt_iff₀ hDu] at h
    rw [div_lt_iff₀ hDk]
    have h1 : (a + η₁) * (l * (mu - 1)) ≤ (a + η₁) * (l * (mu - 1 + xi)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    nlinarith
  · right; left
    rw [lt_div_iff₀ hDu] at h
    rw [lt_div_iff₀ hDk]
    have h1 : (b - η₁ * b) * (l * xi) ≤ (b - η₁ * b) * (η₁ * (l * (mu - 1))) :=
      mul_le_mul_of_nonneg_left hlx (by nlinarith)
    have h3 : (b - η₁ * b) * (l * (mu - 1 + xi)) = (b - η₁ * b) * (l * (mu - 1)) + (b - η₁ * b) * (l * xi) := by
      ring
    have h4 : 0 ≤ η₁ ^ 2 * b * (l * (mu - 1)) := by positivity
    nlinarith
  · right; right
    rw [div_lt_iff₀ (mul_pos h1l hm1)] at h
    rw [div_lt_iff₀ hDbk]
    have h5 : l * (mu - 1) ≤ (1 - l) * (mu - 1) := by nlinarith
    have h6 : η₁ * (l * (mu - 1)) ≤ η₁ * ((1 - l) * (mu - 1 + xi)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hη0
    have h7 : a * ((1 - l) * (mu - 1)) ≤ a * ((1 - l) * (mu - 1 + xi)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) ha
    nlinarith

/-- **Relaxed event at a node, general thresholds.** Under the cap, `(a, b)`-out-of-band at `u` gives
`(a + η₁, b − η₁ b)`-extreme at the fixed suffix `R_{m_u + |X_u|}`. -/
theorem extreme_relax {d : ℕ} {η₁ : ℝ} {a b : ℚ} (hη0 : 0 ≤ η₁) (hη1 : η₁ ≤ 1) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (h2 : 2 * d ≤ n - 1) (hl0 : 0 < lamR n d) {u : RegNode n} (hum : 2 ≤ u.m)
    {G : Fin n → Fin n → Bool} (hG : G ∈ u.completions d) {x : Fin n} (hx : x ∈ u.residual)
    (hcap : ((outOfOrder u).card : ℝ) ≤ η₁ * Dk n d u.m)
    (hoob : ratio d u x < a ∨ b < ratio d u x ∨ coratio d u x < a) :
    Extreme d ((a : ℝ) + η₁) ((b : ℝ) - η₁ * b) G x (u.m + (outOfOrder u).card) := by
  have hne : u.residual.Nonempty := ⟨x, hx⟩
  have hyk := yk_outOfOrder hG hne hx
  set xi := (outOfOrder u).card with hxi
  set e := (nbhd G x ∩ outOfOrder u).card with he
  have hexi : e ≤ xi := card_le_card inter_subset_right
  have hu1 : 1 ≤ u.m := by omega
  have hk1 : ((u.m + xi - 1 : ℕ) : ℝ) = (u.m : ℝ) - 1 + xi := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hu1' : ((u.m - 1 : ℕ) : ℝ) = (u.m : ℝ) - 1 := by rw [Nat.cast_sub hu1]; simp
  have hcap' : (xi : ℝ) ≤ η₁ * (lamR n d * ((u.m : ℝ) - 1)) := by
    rw [Dk_eq_lam, hu1'] at hcap; exact hcap
  have hr : ((ratio d u x : ℚ) : ℝ) = (u.resDeg d x : ℝ) / (lamR n d * ((u.m : ℝ) - 1)) := by
    unfold ratio Dm; push_cast; rw [hu1']
  have hrb : ((coratio d u x : ℚ) : ℝ) = (((u.m : ℝ) - 1) - u.resDeg d x) / ((1 - lamR n d) * ((u.m : ℝ) - 1)) := by
    unfold coratio Dbar; push_cast; rw [hu1']
  have hoob' : (u.resDeg d x : ℝ) / (lamR n d * ((u.m : ℝ) - 1)) < a ∨
      (b : ℝ) < (u.resDeg d x : ℝ) / (lamR n d * ((u.m : ℝ) - 1)) ∨
      (((u.m : ℝ) - 1) - u.resDeg d x) / ((1 - lamR n d) * ((u.m : ℝ) - 1)) < a := by
    rw [← hr, ← hrb]
    rcases hoob with h | h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (Or.inl (by exact_mod_cast h))
    · exact Or.inr (Or.inr (by exact_mod_cast h))
  have hum' : (2 : ℝ) ≤ u.m := by exact_mod_cast hum
  have := relaxed_gen hl0 (lamR_le_half h2) (by linarith) (Nat.cast_nonneg xi) hcap' (Nat.cast_nonneg e)
    (by exact_mod_cast hexi) hη0 hη1 (by exact_mod_cast hb) (by exact_mod_cast ha) hoob'
  unfold Extreme rk rbk Dk Dbk
  rw [hyk, hk1]; push_cast
  exact this

theorem extreme_mono {d : ℕ} {θlo θhi θlo' θhi' : ℝ} (hlo : θlo ≤ θlo') (hhi : θhi' ≤ θhi)
    {A : Fin n → Fin n → Bool} {j : Fin n} {k : ℕ} (h : Extreme d θlo θhi A j k) : Extreme d θlo' θhi' A j k := by
  unfold Extreme at h ⊢
  rcases h with h | h | h
  · exact Or.inl (lt_of_lt_of_le h hlo)
  · exact Or.inr (Or.inl (lt_of_le_of_lt hhi h))
  · exact Or.inr (Or.inr (lt_of_lt_of_le h hlo))

/-! ### Ancestors on the path -/

theorem ancestor_at (Θ : FullParams) (d : ℕ) {v : RegNode n}
    (h : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v) :
    ∀ t, v.m + t ≤ n → ∃ w, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) w ∧
      Visitable (Θ.tree n d) (Θ.programs n d) w v ∧ w.m = v.m + t := by
  induction h with
  | root =>
    intro t ht
    have : (RegNode.root n).m = n := by simp [RegNode.m, RegNode.residual, RegNode.root]
    refine ⟨RegNode.root n, Visitable.root, Visitable.root, ?_⟩
    omega
  | @child p c hv hnt hc ih =>
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · exact ⟨c, Visitable.child hv hnt hc, Visitable.root, by simp⟩
    · obtain ⟨y, hy, he⟩ := child_residual Θ hc
      have hcm : c.m + 1 = p.m := by
        unfold RegNode.m; rw [he, card_erase_of_mem hy]
        have : 0 < p.residual.card := card_pos.2 ⟨y, hy⟩
        omega
      obtain ⟨w, hw, hwp, hwm⟩ := ih (t - 1) (by omega)
      exact ⟨w, hw, Visitable.child hwp hnt hc, by omega⟩

/-! ### (Q), deterministic part -/

section Q

variable (Θ : FullParams) (d : ℕ)

theorem root_ratio (h2 : 2 * d ≤ n - 1) (hd : 0 < d) (j : Fin n) :
    ratio d (RegNode.root n) j = 1 ∧ coratio d (RegNode.root n) j = 1 := by
  have hm : (RegNode.root n).m = n := by simp [RegNode.m, RegNode.residual, RegNode.root]
  have hres : (RegNode.root n).resDeg d j = d := by simp [RegNode.resDeg, RegNode.root]
  have hn1 : 0 < n - 1 := by omega
  have hn1' : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by exact_mod_cast hn1
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hnd : (d : ℚ) < ((n - 1 : ℕ) : ℚ) := by exact_mod_cast (show d < n - 1 by omega)
  unfold ratio coratio Dm Dbar lam
  rw [hm, hres]
  constructor
  · field_simp
  · rw [div_eq_one_iff_eq]
    · field_simp
    · have : (1 - (d : ℚ) / ((n - 1 : ℕ) : ℚ)) * ((n - 1 : ℕ) : ℚ) = ((n - 1 : ℕ) : ℚ) - d := by
        field_simp
      rw [this]; linarith

theorem floor_window {ε D cK : ℚ} (hε : 0 < ε) (hcK : 0 < cK) (hD : 12 * cK / ε ≤ D) :
    ∃ T' : ℕ, (T' : ℤ) = ⌊ε / 2 * D / cK⌋ - 2 ∧ (T' : ℚ) * (cK / D) ≤ ε / 2 - 2 * (cK / D) ∧
      ε / 2 * D / cK - 3 ≤ T' := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hx : 6 ≤ ε / 2 * D / cK := by
    rw [le_div_iff₀ hcK]; rw [div_le_iff₀ hε] at hD; linarith
  have hfl : (6 : ℤ) ≤ ⌊ε / 2 * D / cK⌋ := Int.le_floor.2 (by exact_mod_cast hx)
  refine ⟨(⌊ε / 2 * D / cK⌋ - 2).toNat, by omega, ?_, ?_⟩
  · have h1 : (((⌊ε / 2 * D / cK⌋ - 2).toNat : ℕ) : ℚ) ≤ ε / 2 * D / cK - 2 := by
      have : (((⌊ε / 2 * D / cK⌋ - 2).toNat : ℕ) : ℤ) = ⌊ε / 2 * D / cK⌋ - 2 := by omega
      have h' : ((((⌊ε / 2 * D / cK⌋ - 2).toNat : ℕ) : ℤ) : ℚ) = ((⌊ε / 2 * D / cK⌋ - 2 : ℤ) : ℚ) := by
        rw [this]
      push_cast at h'
      rw [h']; linarith [Int.floor_le (ε / 2 * D / cK)]
    have hδ : 0 ≤ cK / D := by positivity
    calc (((⌊ε / 2 * D / cK⌋ - 2).toNat : ℕ) : ℚ) * (cK / D) ≤ (ε / 2 * D / cK - 2) * (cK / D) :=
          mul_le_mul_of_nonneg_right h1 hδ
      _ = ε / 2 - 2 * (cK / D) := by field_simp
  · have : (((⌊ε / 2 * D / cK⌋ - 2).toNat : ℕ) : ℤ) = ⌊ε / 2 * D / cK⌋ - 2 := by omega
    have h' : ((((⌊ε / 2 * D / cK⌋ - 2).toNat : ℕ) : ℤ) : ℚ) = ((⌊ε / 2 * D / cK⌋ - 2 : ℤ) : ℚ) := by
      rw [this]
    push_cast at h'
    rw [h']; linarith [Int.lt_floor_add_one (ε / 2 * D / cK)]

/-- **The window fits below the root**: a near-severe vertex at `v` needs more than `T′` steps from the root, where
every ratio is `1`. -/
theorem window_fits (hε : 0 < Θ.ε) (hε8 : Θ.ε ≤ 1 / 8) (hK : 2 ≤ Θ.K) (h2 : 2 * d ≤ n - 1) {v : RegNode n}
    (hv : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v) {j : Fin n} (hj : j ∈ v.residual)
    (hns : Θ.nearSevere d v j = true) (hD : 12 * (2 + 4 * Θ.K) / Θ.ε ≤ Dm d v) {T' : ℕ}
    (hT' : (T' : ℚ) * ((2 + 4 * Θ.K) / Dm d v) ≤ Θ.ε / 2 - 2 * ((2 + 4 * Θ.K) / Dm d v)) :
    v.m + T' ≤ n := by
  by_contra hcon
  push Not at hcon
  have hcK : 0 < 2 + 4 * Θ.K := by linarith
  have hD0 : 0 < Dm d v := lt_of_lt_of_le (by positivity) hD
  set δ := (2 + 4 * Θ.K) / Dm d v with hδ
  have hδ0 : 0 < δ := by positivity
  have hvn : v.m ≤ n := m_le_n v
  have hrm : (RegNode.root n).m = n := by simp [RegNode.m, RegNode.residual, RegNode.root]
  obtain ⟨-, -, hdrift, -⟩ := queue_aux Θ hε hε8 hK h2 v j hj hns hD0 T' hT' (n - v.m) (by omega)
    (RegNode.root n) hv (by rw [hrm]; omega)
  obtain ⟨hr, hc⟩ := hdrift j hj
  -- `d > 0`, since `D > 0`
  have hd : 0 < d := by
    by_contra h0; push Not at h0
    have : d = 0 := by omega
    subst this
    simp [Dm, lam] at hD0
  obtain ⟨hr1, hc1⟩ := root_ratio d h2 hd j
  rw [hr1] at hr; rw [hc1] at hc
  have hk : ((n - v.m : ℕ) : ℚ) * δ ≤ Θ.ε / 2 - 2 * δ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show n - v.m ≤ T' by omega)) hδ0.le) hT'
  rw [abs_le] at hr hc
  unfold nearSevere at hns
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hns
  rw [← hδ] at hns
  rcases hns with (h | h) | h
  · linarith
  · linarith
  · linarith


/-- **(Q), deterministic part.** Under the cap `𝒢_m`, a near-severe vertex at a node `v` of the path gives, at some
stage `k ∈ [m, 3m]`, at least `T′ + 1` vertices `(25ε/16, 2K/3 − 1/16)`-extreme at the fixed suffix `R_k`, where
`T′ ≥ (ε/2) D/c_K − 3`. -/
theorem near_det_Q (hε : 0 < Θ.ε) (hε8 : Θ.ε ≤ 1 / 8) (hK : 2 ≤ Θ.K) (h2 : 2 * d ≤ n - 1)
    (hl0 : 0 < lamR n d) {η₁ : ℝ} (hη0 : 0 ≤ η₁) (hη1 : η₁ ≤ (Θ.ε : ℝ) / 16) (hηK : η₁ * Θ.K ≤ 1 / 16)
    {G : Fin n → Fin n → Bool} {v : RegNode n} (hv : OnPath Θ n d G v) {j : Fin n} (hj : j ∈ v.residual)
    (hns : Θ.nearSevere d v j = true) (hD : 12 * (2 + 4 * Θ.K) / Θ.ε ≤ Dm d v)
    (hOG : OrderGood Θ n d η₁ v.m G) :
    ∃ T' : ℕ, Θ.ε / 2 * Dm d v / (2 + 4 * Θ.K) - 3 ≤ T' ∧ ∃ k, v.m ≤ k ∧ k ≤ 3 * v.m ∧ k ≤ n ∧
      ∃ Q : Finset (Fin n), T' + 1 ≤ Q.card ∧
        ∀ x ∈ Q, x ∈ suffix n k ∧ Extreme d (25 * (Θ.ε : ℝ) / 16) (2 * (Θ.K : ℝ) / 3 - 1 / 16) G x k := by
  have hcK : 0 < 2 + 4 * Θ.K := by linarith
  have hD0 : 0 < Dm d v := lt_of_lt_of_le (by positivity) hD
  obtain ⟨T', hT'z, hT'q, hT'lo⟩ := floor_window hε hcK hD
  have hfit := window_fits Θ d hε hε8 hK h2 hv.1 hj hns hD hT'q
  obtain ⟨w, hw, hwv, hwm⟩ := ancestor_at Θ d hv.1 T' hfit
  have hq := queue_main Θ hε hε8 hK n d h2 w v hwv j hj hns hD T' hT'z hwm
  have hGw : G ∈ w.completions d := completions_visitable_subset Θ d hwv hv.2
  have hcap := hOG w ⟨hw, hGw⟩ (by omega)
  -- `T′ ≤ m`
  have hvm2 : 2 ≤ v.m := by
    by_contra h; push Not at h
    have : (v.m - 1 : ℕ) = 0 := by omega
    simp [Dm, this] at hD0
  have hT'm : T' ≤ v.m := by
    have hlq : lam n d ≤ 1 / 2 := (lam_bounds h2).2
    have hDle : Dm d v ≤ ((v.m : ℕ) : ℚ) := by
      unfold Dm
      have : ((v.m - 1 : ℕ) : ℚ) ≤ v.m := by exact_mod_cast Nat.sub_le _ _
      have := (lam_bounds h2).1
      nlinarith
    have : (T' : ℚ) ≤ v.m := by
      have h1 : Θ.ε / 2 * Dm d v / (2 + 4 * Θ.K) ≤ Dm d v := by
        rw [div_le_iff₀ hcK]; nlinarith
      have : (T' : ℚ) ≤ Θ.ε / 2 * Dm d v / (2 + 4 * Θ.K) - 2 := by
        have h' : ((T' : ℤ) : ℚ) = ((⌊Θ.ε / 2 * Dm d v / (2 + 4 * Θ.K)⌋ - 2 : ℤ) : ℚ) := by rw [hT'z]
        push_cast at h'; rw [h']; linarith [Int.floor_le (Θ.ε / 2 * Dm d v / (2 + 4 * Θ.K))]
      linarith
    exact_mod_cast this
  have hwm2 : 2 ≤ w.m := by omega
  -- the out-of-order set of `w` is small
  have hε8' : (Θ.ε : ℝ) ≤ 1 / 8 := by
    have := (Rat.cast_le (K := ℝ)).2 hε8; push_cast at this; exact this
  have hXw : (outOfOrder w).card ≤ v.m := by
    have hDw : Dk n d w.m ≤ w.m := by
      rw [Dk_eq_lam]
      have : ((w.m - 1 : ℕ) : ℝ) ≤ w.m := by exact_mod_cast Nat.sub_le _ _
      have := lamR_le_half h2
      nlinarith [lamR_nonneg n d]
    have h1 : η₁ ≤ 1 / 128 := hη1.trans (by linarith)
    have hwv2 : (w.m : ℝ) ≤ 2 * v.m := by exact_mod_cast (show w.m ≤ 2 * v.m by omega)
    have : ((outOfOrder w).card : ℝ) ≤ v.m := by nlinarith [Dk_nonneg n d w.m]
    exact_mod_cast this
  have hwne : w.residual.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : w.m = 0 := by unfold RegNode.m; rw [h]; rfl
    omega
  refine ⟨T', hT'lo, w.m + (outOfOrder w).card, by omega, by omega, m_add_outOfOrder_le hwne,
    w.residual.filter fun i => ratio d w i < 3 * Θ.ε / 2 ∨ 2 * Θ.K / 3 < ratio d w i ∨
      coratio d w i < 3 * Θ.ε / 2, hq, fun x hx => ?_⟩
  obtain ⟨hxw, hxo⟩ := mem_filter.1 hx
  refine ⟨by rw [(suffix_outOfOrder hwne).1]; exact mem_union_left _ hxw, ?_⟩
  have hε' : (0 : ℝ) < Θ.ε := by exact_mod_cast hε
  have hK' : (2 : ℝ) ≤ Θ.K := by exact_mod_cast hK
  have h1 : η₁ ≤ 1 := hη1.trans (by linarith)
  have hrel := extreme_relax hη0 h1 (b := 2 * Θ.K / 3) (a := 3 * Θ.ε / 2) (by positivity) (by positivity) h2 hl0
    hwm2 hGw hxw hcap hxo
  refine extreme_mono ?_ ?_ hrel
  · push_cast; linarith
  · push_cast; nlinarith

end Q

/-! ### (Z), deterministic part -/

/-- **(Z), deterministic part.** Under the cap, a near-Z2 node at stage `m` gives, at the fixed suffix `R_k` with
`k = m + |X| ≤ 2m`, at least `δ_Z k/4` vertices with `|y_j(k) − D_k| > (η_Z/2) D_k`. -/
theorem near_det_Z (Θ : FullParams) (d : ℕ) (h2 : 2 * d ≤ n - 1) {η₁ : ℝ} (hη0 : 0 ≤ η₁)
    (hηZ : η₁ ≤ (Θ.ηZ : ℝ) / 16) (hηZ0 : 0 < Θ.ηZ) (hηZ1 : Θ.ηZ ≤ 1) (hδZ : 0 < Θ.δZ)
    {G : Fin n → Fin n → Bool} {v : RegNode n} (hv : OnPath Θ n d G v) (hm2 : 2 ≤ v.m)
    (hZ : Θ.nearZ2 d v = true) (hOG : OrderGood Θ n d η₁ v.m G) (hDbig : 5 ≤ (Θ.ηZ : ℝ) * Dk n d v.m) :
    ∃ k, v.m ≤ k ∧ k ≤ 2 * v.m ∧ k ≤ n ∧ (Θ.δZ : ℝ) * k / 4 ≤
      (((suffix n k).filter fun j => (Θ.ηZ : ℝ) / 2 * Dk n d k < |(yk G j k : ℝ) - Dk n d k|).card : ℝ) := by
  classical
  have hcap := hOG v hv le_rfl
  have hne : v.residual.Nonempty := card_pos.1 (by unfold RegNode.m at hm2; omega)
  obtain ⟨hsuf, hdisj⟩ := suffix_outOfOrder hne
  set ξ := (outOfOrder v).card with hξ
  set k := v.m + ξ with hk
  have hl := lamR_le_half h2
  have hl0 := lamR_nonneg n d
  have hηZ' : (Θ.ηZ : ℝ) ≤ 1 := by have := (Rat.cast_le (K := ℝ)).2 hηZ1; push_cast at this; exact this
  have hηZ0' : (0 : ℝ) < Θ.ηZ := by exact_mod_cast hηZ0
  have hu1' : ((v.m - 1 : ℕ) : ℝ) = (v.m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hD : Dk n d v.m = lamR n d * ((v.m : ℝ) - 1) := by rw [Dk_eq_lam, hu1']
  have hDk : Dk n d k = Dk n d v.m + lamR n d * ξ := by
    rw [Dk_eq_lam, hD, hk, Nat.cast_sub (by omega)]; push_cast; ring
  have hDv0 : 0 ≤ Dk n d v.m := Dk_nonneg n d v.m
  have hξD : (ξ : ℝ) ≤ η₁ * Dk n d v.m := hcap
  have hξm : ξ ≤ v.m := by
    have hDle : Dk n d v.m ≤ v.m := by rw [hD]; nlinarith
    have : (ξ : ℝ) ≤ v.m := by
      have : η₁ ≤ 1 := hηZ.trans (by linarith)
      nlinarith
    exact_mod_cast this
  refine ⟨k, by omega, by omega, m_add_outOfOrder_le hne, ?_⟩
  -- the deviants of `v` are deviating at `R_k`
  have hsub : deviants d v Θ.ηZ 2 ⊆ (suffix n k).filter fun j =>
      (Θ.ηZ : ℝ) / 2 * Dk n d k < |(yk G j k : ℝ) - Dk n d k| := by
    intro j hj
    obtain ⟨hjr, hjd⟩ := mem_filter.1 hj
    refine mem_filter.2 ⟨by rw [hk, hsuf]; exact mem_union_left _ hjr, ?_⟩
    have hy := yk_outOfOrder hv.2 hne hjr
    have hdev : (Θ.ηZ : ℝ) * Dk n d v.m - 2 < |(v.resDeg d j : ℝ) - Dk n d v.m| := by
      have hDm : ((Dm d v : ℚ) : ℝ) = Dk n d v.m := by unfold Dm Dk; push_cast; ring
      have := (Rat.cast_lt (K := ℝ)).2 hjd
      push_cast at this
      rw [hDm] at this; exact this
    set e := (nbhd G j ∩ outOfOrder v).card
    have he : (e : ℝ) ≤ ξ := by exact_mod_cast card_le_card inter_subset_right
    have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    rw [hy, hDk]; push_cast
    have hlξ : lamR n d * ξ ≤ ξ := by nlinarith
    have hlξ0 : 0 ≤ lamR n d * ξ := mul_nonneg hl0 (Nat.cast_nonneg _)
    have htri : |(v.resDeg d j : ℝ) - Dk n d v.m| ≤
        |(v.resDeg d j : ℝ) + e - (Dk n d v.m + lamR n d * ξ)| + ξ := by
      have := abs_sub_abs_le_abs_sub ((v.resDeg d j : ℝ) + e - (Dk n d v.m + lamR n d * ξ))
        ((v.resDeg d j : ℝ) - Dk n d v.m)
      have h3 : |((v.resDeg d j : ℝ) + e - (Dk n d v.m + lamR n d * ξ)) - ((v.resDeg d j : ℝ) - Dk n d v.m)| ≤ ξ := by
        rw [abs_le]; constructor <;> linarith
      have := abs_sub_abs_le_abs_sub ((v.resDeg d j : ℝ) - Dk n d v.m)
        ((v.resDeg d j : ℝ) + e - (Dk n d v.m + lamR n d * ξ))
      rw [abs_sub_comm] at h3
      linarith
    have hξη : (ξ : ℝ) ≤ (Θ.ηZ : ℝ) / 16 * Dk n d v.m := hξD.trans (mul_le_mul_of_nonneg_right hηZ hDv0)
    have hlast : (Θ.ηZ : ℝ) / 2 * (Dk n d v.m + lamR n d * ξ) ≤ (Θ.ηZ : ℝ) * Dk n d v.m - 2 - ξ := by
      have : lamR n d * ξ ≤ (Θ.ηZ : ℝ) / 32 * Dk n d v.m := by nlinarith
      nlinarith
    linarith
  have hcard := card_le_card hsub
  have hZ' : (Θ.δZ : ℝ) * ((v.m - 1 : ℕ) : ℝ) ≤ ((deviants d v Θ.ηZ 2).card : ℝ) := by
    unfold nearZ2 at hZ
    have h0 := of_decide_eq_true hZ
    exact_mod_cast h0
  have hδ0 : (0 : ℝ) < Θ.δZ := by exact_mod_cast hδZ
  have hkm : (k : ℝ) ≤ 2 * v.m := by exact_mod_cast (show k ≤ 2 * v.m by omega)
  have hm2' : (2 : ℝ) ≤ v.m := by exact_mod_cast hm2
  calc (Θ.δZ : ℝ) * k / 4 ≤ (Θ.δZ : ℝ) * ((v.m : ℝ) - 1) := by nlinarith
    _ = (Θ.δZ : ℝ) * ((v.m - 1 : ℕ) : ℝ) := by rw [hu1']
    _ ≤ _ := hZ'.trans (by exact_mod_cast hcard)

/-! ### Facts at formula nodes -/

theorem formula_facts (Θ : FullParams) (d : ℕ) {v : RegNode n} (h : (Θ.nodeType d v).isFormula = true) :
    Θ.m0 n < v.m ∧ (6 * Θ.B) ^ 8 * v.m ≤ Dm d v ^ 8 := by
  unfold nodeType at h
  split_ifs at h with h1 h2 h3 <;> simp_all [NodeType.isFormula]
  all_goals (constructor <;> [omega; skip])
  all_goals (push Not at h3; exact h3.1)

theorem eighth_of_pow {B D : ℝ} {m : ℕ} (hB : 0 ≤ B) (hD : 0 ≤ D) (h : (6 * B) ^ 8 * m ≤ D ^ 8) :
    6 * B * (m : ℝ) ^ ((1 : ℝ) / 8) ≤ D := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h8 : (6 * B * (m : ℝ) ^ ((1 : ℝ) / 8)) ^ 8 = (6 * B) ^ 8 * m := by
    rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ ((1 : ℝ) / 8)) 8, ← Real.rpow_mul hm]; norm_num
  rw [← h8] at h
  exact (pow_le_pow_iff_left₀ (by positivity) hD (by norm_num)).1 h

/-! ### The probabilistic parts -/

/-- (Q) at one stage `k`: KFOLD for every `k′`-subset of `R_k`, all extreme at `k`. -/
theorem Q_part {d m s k k' : ℕ} {η₁ θlo θhi h₁ Cs : ℝ} (hCs : 0 ≤ Cs) (hh₁ : 0 ≤ h₁)
    (hKF : ∀ J : Finset (Fin n), J ⊆ suffix n s → (J.card : ℝ) ≤ η₁ * Dk n d s → (J.card : ℝ) ≤ Dk n d m / 64 →
      ∀ kj : Fin n → ℕ, (∀ j ∈ J, m ≤ kj j ∧ kj j ≤ s ∧ j ∈ suffix n (kj j)) →
        (cnt n d (fun A => Typ d η₁ s A ∧ ∀ j ∈ J, Extreme d θlo θhi A j (kj j)) : ℝ) ≤
          (∏ j ∈ J, 3 * Cs * Real.exp (-(h₁ * Dk n d (kj j)))) * (regAdj n d).card)
    (hmk : m ≤ k) (hks : k ≤ s) (hk'1 : (k' : ℝ) ≤ η₁ * Dk n d s) (hk'2 : (k' : ℝ) ≤ Dk n d m / 64) :
    ∑ J ∈ (suffix n k).powersetCard k',
        (cnt n d (fun A => Typ d η₁ s A ∧ ∀ j ∈ J, Extreme d θlo θhi A j k) : ℝ) ≤
      ((k : ℝ) * (3 * Cs * Real.exp (-(h₁ * Dk n d m)))) ^ k' * (regAdj n d).card := by
  have hN : (0 : ℝ) ≤ (regAdj n d).card := by positivity
  have hterm : ∀ J ∈ (suffix n k).powersetCard k',
      (cnt n d (fun A => Typ d η₁ s A ∧ ∀ j ∈ J, Extreme d θlo θhi A j k) : ℝ) ≤
        (3 * Cs * Real.exp (-(h₁ * Dk n d m))) ^ k' * (regAdj n d).card := by
    intro J hJ
    obtain ⟨hJk, hJc⟩ := mem_powersetCard.1 hJ
    have := hKF J (hJk.trans (suffix_mono hks)) (by rw [hJc]; exact hk'1) (by rw [hJc]; exact hk'2)
      (fun _ => k) (fun j hj => ⟨hmk, hks, hJk hj⟩)
    refine this.trans (mul_le_mul_of_nonneg_right ?_ hN)
    rw [← hJc, ← prod_const]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => ?_
    gcongr
    exact Dk_mono hmk
  calc _ ≤ ∑ _J ∈ (suffix n k).powersetCard k', (3 * Cs * Real.exp (-(h₁ * Dk n d m))) ^ k' *
        (regAdj n d).card := sum_le_sum hterm
    _ = ((suffix n k).card.choose k' : ℝ) * ((3 * Cs * Real.exp (-(h₁ * Dk n d m))) ^ k' * (regAdj n d).card) := by
        rw [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ (k : ℝ) ^ k' * ((3 * Cs * Real.exp (-(h₁ * Dk n d m))) ^ k' * (regAdj n d).card) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 : (suffix n k).card ≤ k := by
          have := card_le_card (show suffix n k ⊆ suffix n (min k n) from fun i hi => by
            simp only [suffix, mem_filter, mem_univ, true_and] at hi ⊢; omega)
          rw [card_suffix (min_le_right _ _)] at this; omega
        calc (((suffix n k).card.choose k' : ℕ) : ℝ) ≤ (((suffix n k).card ^ k' : ℕ) : ℝ) := by
              exact_mod_cast Nat.choose_le_pow _ _
          _ ≤ (k : ℝ) ^ k' := by push_cast; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h1) k'
    _ = _ := by rw [mul_pow]; ring

/-- Numerics of a `k′`-th power with a polynomial base. -/
theorem pow_exp_bound {P h D Dm c : ℝ} {k' : ℕ} (hP0 : 0 ≤ P) (hP : P ≤ Real.exp (h * D / 2))
    (hk : c * D ≤ k') (hc : 0 ≤ c) (hh : 0 ≤ h) (hD0 : 0 ≤ Dm) (hDm : Dm ≤ D) :
    (P * Real.exp (-(h * D))) ^ k' ≤ Real.exp (-(h * c / 2 * Dm ^ 2)) := by
  have hbase : P * Real.exp (-(h * D)) ≤ Real.exp (-(h * D / 2)) := by
    calc P * Real.exp (-(h * D)) ≤ Real.exp (h * D / 2) * Real.exp (-(h * D)) :=
          mul_le_mul_of_nonneg_right hP (Real.exp_pos _).le
      _ = Real.exp (-(h * D / 2)) := by rw [← Real.exp_add]; ring_nf
  calc (P * Real.exp (-(h * D))) ^ k' ≤ Real.exp (-(h * D / 2)) ^ k' :=
        pow_le_pow_left₀ (by positivity) hbase k'
    _ = Real.exp (k' * -(h * D / 2)) := by rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp (-(h * c / 2 * Dm ^ 2)) := by
        apply Real.exp_le_exp.2
        have h1 : h * D / 2 * (c * D) ≤ h * D / 2 * k' :=
          mul_le_mul_of_nonneg_left hk (by have : 0 ≤ D := hD0.trans hDm; positivity)
        have h2 : h * c / 2 * Dm ^ 2 ≤ h * c / 2 * D ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD0 hDm 2) (by positivity)
        nlinarith

open Classical in
/-- The four terms of the union bound for (Q) and (Z) at stage `m`. -/
noncomputable def nearTerm (Θ : FullParams) (d : ℕ) (η₁ θlo θhi δ η : ℝ) (m s k' : ℕ)
    (G : Fin n → Fin n → Bool) : ℝ :=
  (if ¬ OrderGood Θ n d η₁ m G then 1 else 0) + (if ¬ Typ d η₁ s G then 1 else 0) +
    ∑ k ∈ Icc m (min (3 * m) n), ((∑ J ∈ (suffix n k).powersetCard k',
        if Typ d η₁ s G ∧ ∀ j ∈ J, Extreme d θlo θhi G j k then (1 : ℝ) else 0) +
      if Typ d η₁ s G ∧ δ * k / 4 ≤
        (((suffix n k).filter fun j => η * Dk n d k < |(yk G j k : ℝ) - Dk n d k|).card : ℝ) then 1 else 0)

theorem nearTerm_nonneg (Θ : FullParams) (d : ℕ) (η₁ θlo θhi δ η : ℝ) (m s k' : ℕ) (G : Fin n → Fin n → Bool) :
    0 ≤ nearTerm Θ d η₁ θlo θhi δ η m s k' G := by
  unfold nearTerm
  refine add_nonneg (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
    (sum_nonneg fun _ _ => add_nonneg (sum_nonneg fun _ _ => ?_) ?_) <;> split_ifs <;> norm_num

open Classical in
/-- **(Q) and (Z), pointwise.** -/
theorem near_pointwise (Θ : FullParams) (d : ℕ) (hε : 0 < Θ.ε) (hε8 : Θ.ε ≤ 1 / 8) (hK : 2 ≤ Θ.K)
    (hηZ0 : 0 < Θ.ηZ) (hηZ1 : Θ.ηZ ≤ 1) (hδZ : 0 < Θ.δZ) (h2 : 2 * d ≤ n - 1) (hl0 : 0 < lamR n d)
    {η₁ : ℝ} (hη0 : 0 ≤ η₁) (hη1 : η₁ ≤ (Θ.ε : ℝ) / 16) (hηK : η₁ * Θ.K ≤ 1 / 16) (hηZ : η₁ ≤ (Θ.ηZ : ℝ) / 16)
    {m s k' : ℕ} (hm2 : 2 ≤ m) (hDQ : 12 * (2 + 4 * Θ.K) / Θ.ε ≤ lam n d * ((m - 1 : ℕ) : ℚ))
    (hDZ : 5 ≤ (Θ.ηZ : ℝ) * Dk n d m)
    (hk' : (k' : ℚ) ≤ Θ.ε / 2 * (lam n d * ((m - 1 : ℕ) : ℚ)) / (2 + 4 * Θ.K) - 2)
    (G : Fin n → Fin n → Bool) :
    (if ∃ v, OnPath Θ n d G v ∧ v.m = m ∧ (Θ.nodeType d v).isFormula = true ∧
        ((∃ j ∈ v.residual, Θ.nearSevere d v j = true) ∨ Θ.nearZ2 d v = true) then (1 : ℝ) else 0) ≤
      nearTerm Θ d η₁ (25 * (Θ.ε : ℝ) / 16) (2 * (Θ.K : ℝ) / 3 - 1 / 16) Θ.δZ ((Θ.ηZ : ℝ) / 2) m s k' G := by
  have hnn := nearTerm_nonneg Θ d η₁ (25 * (Θ.ε : ℝ) / 16) (2 * (Θ.K : ℝ) / 3 - 1 / 16) Θ.δZ ((Θ.ηZ : ℝ) / 2)
    m s k' G
  split_ifs with hE
  swap; · exact hnn
  obtain ⟨v, hv, hvm, hform, hnear⟩ := hE
  unfold nearTerm
  -- the four parts are nonnegative
  have p1 : (0 : ℝ) ≤ if ¬ OrderGood Θ n d η₁ m G then 1 else 0 := by split_ifs <;> norm_num
  have p2 : (0 : ℝ) ≤ if ¬ Typ d η₁ s G then 1 else 0 := by split_ifs <;> norm_num
  have p3 : ∀ k ∈ Icc m (min (3 * m) n), (0 : ℝ) ≤ (∑ J ∈ (suffix n k).powersetCard k',
        if Typ d η₁ s G ∧ ∀ j ∈ J, Extreme d (25 * (Θ.ε : ℝ) / 16) (2 * (Θ.K : ℝ) / 3 - 1 / 16) G j k
          then (1 : ℝ) else 0) +
      (if Typ d η₁ s G ∧ (Θ.δZ : ℝ) * k / 4 ≤
        (((suffix n k).filter fun j => (Θ.ηZ : ℝ) / 2 * Dk n d k < |(yk G j k : ℝ) - Dk n d k|).card : ℝ)
          then 1 else 0) :=
    fun k _ => add_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  have hsum := sum_nonneg p3
  by_cases hOG : OrderGood Θ n d η₁ m G
  swap
  · rw [if_pos hOG]; linarith
  by_cases hT : Typ d η₁ s G
  swap
  · rw [if_pos hT]; linarith
  rw [if_neg (not_not.2 hOG), if_neg (not_not.2 hT)]
  subst hvm
  have hDm : Dm d v = lam n d * ((v.m - 1 : ℕ) : ℚ) := rfl
  rcases hnear with ⟨j, hj, hns⟩ | hZ
  · obtain ⟨T', hT'lo, k, hk1, hk2, hkn, Q, hQc, hQ⟩ :=
      near_det_Q Θ d hε hε8 hK h2 hl0 hη0 hη1 hηK hv hj hns (by rw [hDm]; exact hDQ) hOG
    have hk'Q : k' ≤ Q.card := by
      have : (k' : ℚ) ≤ T' + 1 := by rw [hDm] at hT'lo; linarith
      have : k' ≤ T' + 1 := by exact_mod_cast this
      omega
    obtain ⟨J, hJQ, hJc⟩ := exists_subset_card_eq hk'Q
    have hJ : J ∈ (suffix n k).powersetCard k' := mem_powersetCard.2 ⟨fun x hx => (hQ x (hJQ hx)).1, hJc⟩
    have hkI : k ∈ Icc v.m (min (3 * v.m) n) := mem_Icc.2 ⟨hk1, le_min hk2 hkn⟩
    have hone : (1 : ℝ) ≤ ∑ J ∈ (suffix n k).powersetCard k',
        if Typ d η₁ s G ∧ ∀ j ∈ J, Extreme d (25 * (Θ.ε : ℝ) / 16) (2 * (Θ.K : ℝ) / 3 - 1 / 16) G j k
          then (1 : ℝ) else 0 := by
      refine le_trans ?_ (single_le_sum (fun _ _ => by split_ifs <;> norm_num) hJ)
      rw [if_pos ⟨hT, fun x hx => (hQ x (hJQ hx)).2⟩]
    have := single_le_sum p3 hkI
    have h0 : (0 : ℝ) ≤ if Typ d η₁ s G ∧ (Θ.δZ : ℝ) * k / 4 ≤
        (((suffix n k).filter fun j => (Θ.ηZ : ℝ) / 2 * Dk n d k < |(yk G j k : ℝ) - Dk n d k|).card : ℝ)
          then 1 else 0 := by split_ifs <;> norm_num
    linarith
  · obtain ⟨k, hk1, hk2, hkn, hcard⟩ := near_det_Z Θ d h2 hη0 hηZ hηZ0 hηZ1 hδZ hv hm2 hZ hOG hDZ
    have hkI : k ∈ Icc v.m (min (3 * v.m) n) := mem_Icc.2 ⟨hk1, le_min (by omega) hkn⟩
    have hone : (1 : ℝ) ≤ if Typ d η₁ s G ∧ (Θ.δZ : ℝ) * k / 4 ≤
        (((suffix n k).filter fun j => (Θ.ηZ : ℝ) / 2 * Dk n d k < |(yk G j k : ℝ) - Dk n d k|).card : ℝ)
          then 1 else 0 := by rw [if_pos ⟨hT, hcard⟩]
    have := single_le_sum p3 hkI
    have h0 : (0 : ℝ) ≤ ∑ J ∈ (suffix n k).powersetCard k',
        if Typ d η₁ s G ∧ ∀ j ∈ J, Extreme d (25 * (Θ.ε : ℝ) / 16) (2 * (Θ.K : ℝ) / 3 - 1 / 16) G j k
          then (1 : ℝ) else 0 := sum_nonneg fun _ _ => by split_ifs <;> norm_num
    linarith

/-! ### Summing the terms -/

open Classical in
theorem nearTerm_sum (Θ : FullParams) (d : ℕ) (η₁ θlo θhi δ η : ℝ) (m s k' : ℕ) :
    ∑ G ∈ regAdj n d, nearTerm Θ d η₁ θlo θhi δ η m s k' G =
      (cnt n d (fun A => ¬ OrderGood Θ n d η₁ m A) : ℝ) + (cnt n d (fun A => ¬ Typ d η₁ s A) : ℝ) +
        ∑ k ∈ Icc m (min (3 * m) n), ((∑ J ∈ (suffix n k).powersetCard k',
            (cnt n d (fun A => Typ d η₁ s A ∧ ∀ j ∈ J, Extreme d θlo θhi A j k) : ℝ)) +
          (cnt n d (fun A => Typ d η₁ s A ∧ δ * k / 4 ≤
            (((suffix n k).filter fun j => η * Dk n d k < |(yk A j k : ℝ) - Dk n d k|).card : ℝ)) : ℝ)) := by
  unfold nearTerm
  rw [sum_add_distrib, sum_add_distrib, cnt_eq_sum, cnt_eq_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [sum_add_distrib, sum_comm, cnt_eq_sum]
  congr 1
  exact sum_congr rfl fun J _ => (cnt_eq_sum _ _ _).symm

/-- Numerics of the JOINT term: `2 (ek/k₀)^{k₀} C_s^{k₀} e^{−k₀η²D_k/40} ≤ 2(e^{−(δη²/640) m D} + e^{−(η₁η²/160) D²})`
when `e k C_s ≤ e^{η² D/80}`, `D ≤ D_k` and `k₀ ≥ min(δm/8, η₁D/2)`. -/
theorem near_Z_num {k k₀ : ℕ} {Cs η δ η₁ D Dk' m : ℝ} (hk₀ : 1 ≤ k₀) (hCs : 0 ≤ Cs) (hk : (0 : ℝ) ≤ k)
    (hP : Real.exp 1 * k * Cs ≤ Real.exp (η ^ 2 * D / 80)) (hD0 : 0 ≤ D) (hDk : D ≤ Dk')
    (hk₀lo : min (δ * m / 8) (η₁ * D / 2) ≤ k₀) (hδ : 0 ≤ δ) (hm : 0 ≤ m) (hη₁ : 0 ≤ η₁) :
    2 * (Real.exp 1 * k / k₀) ^ k₀ * Cs ^ k₀ * Real.exp (-(k₀ * η ^ 2 * Dk' / 40)) ≤
      2 * (Real.exp (-(δ * η ^ 2 / 640 * m * D)) + Real.exp (-(η₁ * η ^ 2 / 160 * D ^ 2))) := by
  have hk₀r : (1 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  have h1 : (Real.exp 1 * k / k₀) ^ k₀ ≤ (Real.exp 1 * k) ^ k₀ :=
    pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) hk₀r) k₀
  have h2 : (Real.exp 1 * k) ^ k₀ * Cs ^ k₀ * Real.exp (-(k₀ * η ^ 2 * Dk' / 40)) ≤
      Real.exp (-(k₀ * (η ^ 2 * D / 80))) := by
    have hb : Real.exp 1 * k * Cs * Real.exp (-(η ^ 2 * Dk' / 40)) ≤ Real.exp (-(η ^ 2 * D / 80)) := by
      calc Real.exp 1 * k * Cs * Real.exp (-(η ^ 2 * Dk' / 40))
          ≤ Real.exp (η ^ 2 * D / 80) * Real.exp (-(η ^ 2 * D / 40)) := by
            gcongr
      _ = Real.exp (-(η ^ 2 * D / 80)) := by rw [← Real.exp_add]; ring_nf
    have heq : (Real.exp 1 * k) ^ k₀ * Cs ^ k₀ * Real.exp (-(k₀ * η ^ 2 * Dk' / 40)) =
        (Real.exp 1 * k * Cs * Real.exp (-(η ^ 2 * Dk' / 40))) ^ k₀ := by
      rw [mul_pow (Real.exp 1 * k * Cs), mul_pow (Real.exp 1 * k), ← Real.exp_natCast_mul]
      ring_nf
    rw [heq]
    calc _ ≤ Real.exp (-(η ^ 2 * D / 80)) ^ k₀ := pow_le_pow_left₀ (by positivity) hb k₀
      _ = Real.exp (-(k₀ * (η ^ 2 * D / 80))) := by rw [← Real.exp_natCast_mul]; ring_nf
  have h3 : Real.exp (-(k₀ * (η ^ 2 * D / 80))) ≤
      Real.exp (-(δ * η ^ 2 / 640 * m * D)) + Real.exp (-(η₁ * η ^ 2 / 160 * D ^ 2)) := by
    have hpos1 := Real.exp_pos (-(δ * η ^ 2 / 640 * m * D))
    have hpos2 := Real.exp_pos (-(η₁ * η ^ 2 / 160 * D ^ 2))
    have hηD : 0 ≤ η ^ 2 * D / 80 := by positivity
    rcases le_total (δ * m / 8) (η₁ * D / 2) with h | h
    · rw [min_eq_left h] at hk₀lo
      have : Real.exp (-(k₀ * (η ^ 2 * D / 80))) ≤ Real.exp (-(δ * η ^ 2 / 640 * m * D)) := by
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_right hk₀lo hηD
        nlinarith
      linarith
    · rw [min_eq_right h] at hk₀lo
      have : Real.exp (-(k₀ * (η ^ 2 * D / 80))) ≤ Real.exp (-(η₁ * η ^ 2 / 160 * D ^ 2)) := by
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_right hk₀lo hηD
        nlinarith
      linarith
  have hCk : 0 ≤ Cs ^ k₀ * Real.exp (-(k₀ * η ^ 2 * Dk' / 40)) := by positivity
  calc 2 * (Real.exp 1 * k / k₀) ^ k₀ * Cs ^ k₀ * Real.exp (-(k₀ * η ^ 2 * Dk' / 40))
      = 2 * ((Real.exp 1 * k / k₀) ^ k₀ * (Cs ^ k₀ * Real.exp (-(k₀ * η ^ 2 * Dk' / 40)))) := by ring
    _ ≤ 2 * ((Real.exp 1 * k) ^ k₀ * (Cs ^ k₀ * Real.exp (-(k₀ * η ^ 2 * Dk' / 40)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hCk) (by norm_num)
    _ = 2 * ((Real.exp 1 * k) ^ k₀ * Cs ^ k₀ * Real.exp (-(k₀ * η ^ 2 * Dk' / 40))) := by ring
    _ ≤ 2 * Real.exp (-(k₀ * (η ^ 2 * D / 80))) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ ≤ _ := by linarith

open Classical in
/-- **Summing the union bound.** With per-part bounds `X₀` (ORDER), `X₁` (typicality), `X₂` ((Q) at one stage) and
`X₃` ((Z) at one stage), the near event has count `≤ (X₀ + X₁ + (2m + 1)(X₂ + X₃)) N`. -/
theorem near_sum_bound (Θ : FullParams) (d : ℕ) (hε : 0 < Θ.ε) (hε8 : Θ.ε ≤ 1 / 8) (hK : 2 ≤ Θ.K)
    (hηZ0 : 0 < Θ.ηZ) (hηZ1 : Θ.ηZ ≤ 1) (hδZ : 0 < Θ.δZ) (h2 : 2 * d ≤ n - 1) (hl0 : 0 < lamR n d)
    {η₁ : ℝ} (hη0 : 0 ≤ η₁) (hη1 : η₁ ≤ (Θ.ε : ℝ) / 16) (hηK : η₁ * Θ.K ≤ 1 / 16) (hηZ : η₁ ≤ (Θ.ηZ : ℝ) / 16)
    {m s k' : ℕ} (hm2 : 2 ≤ m) (hDQ : 12 * (2 + 4 * Θ.K) / Θ.ε ≤ lam n d * ((m - 1 : ℕ) : ℚ))
    (hDZ : 5 ≤ (Θ.ηZ : ℝ) * Dk n d m)
    (hk' : (k' : ℚ) ≤ Θ.ε / 2 * (lam n d * ((m - 1 : ℕ) : ℚ)) / (2 + 4 * Θ.K) - 2)
    {X₀ X₁ X₂ X₃ : ℝ} (hX₂ : 0 ≤ X₂) (hX₃ : 0 ≤ X₃)
    (h0 : (cnt n d (fun A => ¬ OrderGood Θ n d η₁ m A) : ℝ) ≤ X₀ * (regAdj n d).card)
    (h1 : (cnt n d (fun A => ¬ Typ d η₁ s A) : ℝ) ≤ X₁ * (regAdj n d).card)
    (hQ : ∀ k ∈ Icc m (min (3 * m) n), ∑ J ∈ (suffix n k).powersetCard k',
        (cnt n d (fun A => Typ d η₁ s A ∧ ∀ j ∈ J,
          Extreme d (25 * (Θ.ε : ℝ) / 16) (2 * (Θ.K : ℝ) / 3 - 1 / 16) A j k) : ℝ) ≤ X₂ * (regAdj n d).card)
    (hZ : ∀ k ∈ Icc m (min (3 * m) n), (cnt n d (fun A => Typ d η₁ s A ∧ (Θ.δZ : ℝ) * k / 4 ≤
        (((suffix n k).filter fun j => (Θ.ηZ : ℝ) / 2 * Dk n d k < |(yk A j k : ℝ) - Dk n d k|).card : ℝ)) : ℝ) ≤
          X₃ * (regAdj n d).card) :
    (cnt n d (fun A => ∃ v, OnPath Θ n d A v ∧ v.m = m ∧ (Θ.nodeType d v).isFormula = true ∧
        ((∃ j ∈ v.residual, Θ.nearSevere d v j = true) ∨ Θ.nearZ2 d v = true)) : ℝ) ≤
      (X₀ + X₁ + (2 * m + 1) * (X₂ + X₃)) * (regAdj n d).card := by
  have hN : (0 : ℝ) ≤ (regAdj n d).card := by positivity
  rw [cnt_eq_sum]
  calc _ ≤ ∑ G ∈ regAdj n d, nearTerm Θ d η₁ (25 * (Θ.ε : ℝ) / 16) (2 * (Θ.K : ℝ) / 3 - 1 / 16) Θ.δZ
        ((Θ.ηZ : ℝ) / 2) m s k' G :=
        sum_le_sum fun G _ => near_pointwise Θ d hε hε8 hK hηZ0 hηZ1 hδZ h2 hl0 hη0 hη1 hηK hηZ hm2 hDQ hDZ hk' G
    _ = _ := nearTerm_sum Θ d η₁ _ _ _ _ m s k'
    _ ≤ X₀ * (regAdj n d).card + X₁ * (regAdj n d).card +
        ∑ _k ∈ Icc m (min (3 * m) n), (X₂ * (regAdj n d).card + X₃ * (regAdj n d).card) := by
        gcongr with k hk
        · exact hQ k hk
        · exact hZ k hk
    _ ≤ _ := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
        have hc : ((min (3 * m) n + 1 - m : ℕ) : ℝ) ≤ 2 * m + 1 := by
          exact_mod_cast (show min (3 * m) n + 1 - m ≤ 2 * m + 1 by omega)
        have : ((min (3 * m) n + 1 - m : ℕ) : ℝ) * (X₂ * (regAdj n d).card + X₃ * (regAdj n d).card) ≤
            (2 * m + 1) * (X₂ * (regAdj n d).card + X₃ * (regAdj n d).card) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        nlinarith

/-- The final arithmetic of (Q), (Z). -/
theorem near_final_ineq {a m n D c c₁ r₂ r₃ r₄ : ℝ} (hm : 3 ≤ m) (hn : 2 ≤ n) (hD : 0 ≤ D)
    (hc₁ : c ≤ c₁) (hr₂ : c ≤ r₂) (hr₃ : c ≤ r₃) (hr₄ : c ≤ r₄) :
    Real.exp (-(a * m)) + n * Real.exp (-(c₁ * D ^ 2)) + Real.exp (-(a * m)) / (2 * n) +
        (2 * m + 1) * (Real.exp (-(r₂ * D ^ 2)) +
          2 * (Real.exp (-(r₃ * m * D)) + Real.exp (-(r₄ * D ^ 2)))) ≤
      (m + 1) ^ 2 * (Real.exp (-(a * m)) + n * Real.exp (-(c * D ^ 2)) + Real.exp (-(c * m * D))) := by
  have hD2 : 0 ≤ D ^ 2 := sq_nonneg D
  have hmD : 0 ≤ m * D := by positivity
  have e1 : Real.exp (-(c₁ * D ^ 2)) ≤ Real.exp (-(c * D ^ 2)) := Real.exp_le_exp.2 (by nlinarith)
  have e2 : Real.exp (-(r₂ * D ^ 2)) ≤ Real.exp (-(c * D ^ 2)) := Real.exp_le_exp.2 (by nlinarith)
  have e3 : Real.exp (-(r₃ * m * D)) ≤ Real.exp (-(c * m * D)) := Real.exp_le_exp.2 (by nlinarith)
  have e4 : Real.exp (-(r₄ * D ^ 2)) ≤ Real.exp (-(c * D ^ 2)) := Real.exp_le_exp.2 (by nlinarith)
  set A := Real.exp (-(a * m))
  set Bd := Real.exp (-(c * D ^ 2))
  set Cd := Real.exp (-(c * m * D))
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hB : 0 ≤ Bd := (Real.exp_pos _).le
  have hC : 0 ≤ Cd := (Real.exp_pos _).le
  have hn0 : 0 < n := by linarith
  have hA2 : A / (2 * n) ≤ A := div_le_self hA (by linarith)
  have hm1 : (4 : ℝ) ≤ (m + 1) ^ 2 := by nlinarith
  have k1 : 2 * A ≤ (m + 1) ^ 2 * A := by nlinarith
  have k2 : n + 3 * (2 * m + 1) ≤ (m + 1) ^ 2 * n := by nlinarith
  have k3 : 2 * (2 * m + 1) ≤ (m + 1) ^ 2 := by nlinarith
  have hm0 : 0 ≤ 2 * m + 1 := by linarith
  calc A + n * Real.exp (-(c₁ * D ^ 2)) + A / (2 * n) +
        (2 * m + 1) * (Real.exp (-(r₂ * D ^ 2)) + 2 * (Real.exp (-(r₃ * m * D)) + Real.exp (-(r₄ * D ^ 2))))
      ≤ A + n * Bd + A + (2 * m + 1) * (Bd + 2 * (Cd + Bd)) := by
        have := mul_le_mul_of_nonneg_left e1 hn0.le
        have : (2 * m + 1) * (Real.exp (-(r₂ * D ^ 2)) + 2 * (Real.exp (-(r₃ * m * D)) +
            Real.exp (-(r₄ * D ^ 2)))) ≤ (2 * m + 1) * (Bd + 2 * (Cd + Bd)) :=
          mul_le_mul_of_nonneg_left (by linarith) hm0
        linarith
    _ = 2 * A + (n + 3 * (2 * m + 1)) * Bd + 2 * (2 * m + 1) * Cd := by ring
    _ ≤ (m + 1) ^ 2 * A + (m + 1) ^ 2 * n * Bd + (m + 1) ^ 2 * Cd := by
        have := mul_le_mul_of_nonneg_right k2 hB
        have := mul_le_mul_of_nonneg_right k3 hC
        linarith
    _ = _ := by ring

/-- (Q) at one stage, with the numerics: `≤ e^{−(h₁ c₃/2) D_m²}`. -/
theorem Q_stage {d m s k k' : ℕ} {η₁ θlo θhi h₁ K₃ c₃ : ℝ} (hh₁ : 0 < h₁)
    (hKF : ∀ J : Finset (Fin n), J ⊆ suffix n s → (J.card : ℝ) ≤ η₁ * Dk n d s → (J.card : ℝ) ≤ Dk n d m / 64 →
      ∀ kj : Fin n → ℕ, (∀ j ∈ J, m ≤ kj j ∧ kj j ≤ s ∧ j ∈ suffix n (kj j)) →
        (cnt n d (fun A => Typ d η₁ s A ∧ ∀ j ∈ J, Extreme d θlo θhi A j (kj j)) : ℝ) ≤
          (∏ j ∈ J, 3 * (2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1)) * Real.exp (-(h₁ * Dk n d (kj j)))) *
            (regAdj n d).card)
    (hmk : m ≤ k) (hks : k ≤ s) (hk'1 : (k' : ℝ) ≤ η₁ * Dk n d s) (hk'2 : (k' : ℝ) ≤ Dk n d m / 64)
    (hc₃ : 0 ≤ c₃) (hk'3 : c₃ * Dk n d m ≤ k')
    (hP : 3 * k * (2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1)) ≤ Real.exp (h₁ * Dk n d m / 2)) :
    ∑ J ∈ (suffix n k).powersetCard k',
        (cnt n d (fun A => Typ d η₁ s A ∧ ∀ j ∈ J, Extreme d θlo θhi A j k) : ℝ) ≤
      Real.exp (-(h₁ * c₃ / 2 * Dk n d m ^ 2)) * (regAdj n d).card := by
  set Cs := 2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1) with hCs
  have hKF' : ∀ J : Finset (Fin n), J ⊆ suffix n s → (J.card : ℝ) ≤ η₁ * Dk n d s →
      (J.card : ℝ) ≤ Dk n d m / 64 → ∀ kj : Fin n → ℕ, (∀ j ∈ J, m ≤ kj j ∧ kj j ≤ s ∧ j ∈ suffix n (kj j)) →
        (cnt n d (fun A => Typ d η₁ s A ∧ ∀ j ∈ J, Extreme d θlo θhi A j (kj j)) : ℝ) ≤
          (∏ j ∈ J, 3 * Cs * Real.exp (-(h₁ * Dk n d (kj j)))) * (regAdj n d).card := fun J h1 h2 h3 kj h4 => by
    have := hKF J h1 h2 h3 kj h4
    simpa only [mul_assoc] using this
  refine (Q_part (by positivity) hh₁.le hKF' hmk hks hk'1 hk'2).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have heq : (k : ℝ) * (3 * Cs * Real.exp (-(h₁ * Dk n d m))) = (3 * k * Cs) * Real.exp (-(h₁ * Dk n d m)) := by ring
  rw [heq]
  exact pow_exp_bound (by positivity) hP hk'3 hc₃ hh₁.le (Dk_nonneg n d m) le_rfl

theorem k_le_s {d m k : ℕ} {L : ℝ} (h2 : 2 * d ≤ n - 1) (hl0 : 0 < lamR n d) (hL3 : 3 ≤ L)
    (hk2 : k ≤ min (3 * m) n) : k ≤ min n ⌈L * m / lamR n d⌉₊ := by
  refine le_min (hk2.trans (min_le_right _ _)) ?_
  have hl1 : lamR n d ≤ 1 := (lamR_le_half h2).trans (by norm_num)
  have hk3 : (k : ℝ) ≤ 3 * m := by exact_mod_cast hk2.trans (min_le_left _ _)
  have : (k : ℝ) ≤ L * m / lamR n d := by
    rw [le_div_iff₀ hl0]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  exact_mod_cast this.trans (Nat.le_ceil _)

theorem Cs_le {d m s : ℕ} {K₃ L : ℝ} (h2 : 2 * d ≤ n - 1) (hm1 : 1 ≤ m) (hms : m ≤ s)
    (hsR : (s : ℝ) ≤ 2 * L * (m : ℝ) ^ 2) (hDsle : Dk n d s ≤ s) :
    2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1) ≤ 20 * Real.exp K₃ * L * (m : ℝ) ^ 2 := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hm1.trans hms
  have hsq : Real.sqrt (Dk n d s) ≤ s := by
    calc Real.sqrt (Dk n d s) ≤ Real.sqrt s := Real.sqrt_le_sqrt hDsle
      _ ≤ s := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have := Real.exp_pos K₃
  nlinarith

/-- (Q) at all stages `k ∈ [m, min(3m, n)]`. -/
theorem near_Q_all {d m s k' : ℕ} {η₁ θlo θhi h₁ K₃ L c₃ : ℝ} (hh₁ : 0 < h₁) (h2 : 2 * d ≤ n - 1)
    (hl0 : 0 < lamR n d) (hL3 : 3 ≤ L) (hm1 : 1 ≤ m) (hs : s = min n ⌈L * m / lamR n d⌉₊) (hms : m ≤ s)
    (hsR : (s : ℝ) ≤ 2 * L * (m : ℝ) ^ 2) (hDsle : Dk n d s ≤ s)
    (hKF : ∀ J : Finset (Fin n), J ⊆ suffix n s → (J.card : ℝ) ≤ η₁ * Dk n d s → (J.card : ℝ) ≤ Dk n d m / 64 →
      ∀ kj : Fin n → ℕ, (∀ j ∈ J, m ≤ kj j ∧ kj j ≤ s ∧ j ∈ suffix n (kj j)) →
        (cnt n d (fun A => Typ d η₁ s A ∧ ∀ j ∈ J, Extreme d θlo θhi A j (kj j)) : ℝ) ≤
          (∏ j ∈ J, 3 * (2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1)) * Real.exp (-(h₁ * Dk n d (kj j)))) *
            (regAdj n d).card)
    (hk'1 : (k' : ℝ) ≤ η₁ * Dk n d s) (hk'2 : (k' : ℝ) ≤ Dk n d m / 64) (hc₃ : 0 ≤ c₃)
    (hk'3 : c₃ * Dk n d m ≤ k')
    (hPQ : 180 * Real.exp K₃ * L * (m : ℝ) ^ 6 ≤ Real.exp (h₁ * Dk n d m / 2)) :
    ∀ k ∈ Icc m (min (3 * m) n), ∑ J ∈ (suffix n k).powersetCard k',
        (cnt n d (fun A => Typ d η₁ s A ∧ ∀ j ∈ J, Extreme d θlo θhi A j k) : ℝ) ≤
      Real.exp (-(h₁ * c₃ / 2 * Dk n d m ^ 2)) * (regAdj n d).card := by
  intro k hk
  obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
  have hks : k ≤ s := by rw [hs]; exact k_le_s h2 hl0 hL3 hk2
  have hCs := Cs_le (K₃ := K₃) h2 hm1 hms hsR hDsle
  have hk3 : (k : ℝ) ≤ 3 * m := by exact_mod_cast hk2.trans (min_le_left _ _)
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm36 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 6 := pow_le_pow_right₀ hm1' (by norm_num)
  have hP : 3 * k * (2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1)) ≤ Real.exp (h₁ * Dk n d m / 2) := by
    have := Real.exp_pos K₃
    calc 3 * k * (2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1))
        ≤ 3 * (3 * m) * (20 * Real.exp K₃ * L * (m : ℝ) ^ 2) := by gcongr
      _ = 180 * Real.exp K₃ * L * (m : ℝ) ^ 3 := by ring
      _ ≤ 180 * Real.exp K₃ * L * (m : ℝ) ^ 6 := by gcongr
      _ ≤ _ := hPQ
  exact Q_stage hh₁ hKF hk1 hks hk'1 hk'2 hc₃ hk'3 hP

/-- (Z) at all stages `k ∈ [m, min(3m, n)]`, from JOINT at `(k, s)`. -/
theorem near_Z_all {d m s : ℕ} {η₁ K₃ L δ η B : ℝ} (h2 : 2 * d ≤ n - 1) (hl0 : 0 < lamR n d) (hL3 : 3 ≤ L)
    (hm2 : 2 ≤ m) (hs : s = min n ⌈L * m / lamR n d⌉₊) (hms : m ≤ s) (hsn : s ≤ n)
    (hsR : (s : ℝ) ≤ 2 * L * (m : ℝ) ^ 2) (hDsle : Dk n d s ≤ s) (hδ : 0 ≤ δ) (hη₁ : 0 ≤ η₁) (hB : 0 ≤ B)
    (hηD : 2 ≤ η₁ * Dk n d m) (hBm : 6 * B * (m : ℝ) ^ ((1 : ℝ) / 8) ≤ Dk n d m)
    (hJ : ∀ k, m ≤ k → k ≤ s → 6 * B * (k : ℝ) ^ ((1 : ℝ) / 8) ≤ Dk n d k →
      (cnt n d (fun A => Typ d η₁ s A ∧
          δ * k / 4 ≤ (((suffix n k).filter fun j => η * Dk n d k < |(yk A j k : ℝ) - Dk n d k|).card : ℝ)) : ℝ) ≤
        2 * (Real.exp 1 * k / (min ⌈δ * k / 8⌉₊ ⌊η₁ * Dk n d s⌋₊ : ℕ)) ^ (min ⌈δ * k / 8⌉₊ ⌊η₁ * Dk n d s⌋₊) *
          (2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1)) ^ (min ⌈δ * k / 8⌉₊ ⌊η₁ * Dk n d s⌋₊) *
          Real.exp (-((min ⌈δ * k / 8⌉₊ ⌊η₁ * Dk n d s⌋₊ : ℕ) * η ^ 2 * Dk n d k / 40)) * (regAdj n d).card)
    (hPZ : 180 * Real.exp K₃ * L * (m : ℝ) ^ 6 ≤ Real.exp (η ^ 2 * Dk n d m / 80)) (hδpos : 0 < δ) :
    ∀ k ∈ Icc m (min (3 * m) n), (cnt n d (fun A => Typ d η₁ s A ∧
        δ * k / 4 ≤ (((suffix n k).filter fun j => η * Dk n d k < |(yk A j k : ℝ) - Dk n d k|).card : ℝ)) : ℝ) ≤
      2 * (Real.exp (-(δ * η ^ 2 / 640 * m * Dk n d m)) + Real.exp (-(η₁ * η ^ 2 / 160 * Dk n d m ^ 2))) *
        (regAdj n d).card := by
  intro k hk
  obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
  have hks : k ≤ s := by rw [hs]; exact k_le_s h2 hl0 hL3 hk2
  have hBk := eighth_le_D hB hm2 hk1 hBm
  refine (hJ k hk1 hks hBk).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  set k₀ := min ⌈δ * k / 8⌉₊ ⌊η₁ * Dk n d s⌋₊ with hk₀
  have hDmk : Dk n d m ≤ Dk n d k := Dk_mono hk1
  have hDms : Dk n d m ≤ Dk n d s := Dk_mono hms
  have hk1' : (m : ℝ) ≤ k := by exact_mod_cast hk1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hk₀1 : 1 ≤ k₀ := by
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    refine le_min (Nat.one_le_iff_ne_zero.2 fun h => ?_) ?_
    · rw [Nat.ceil_eq_zero] at h
      have : 0 < δ * k / 8 := div_pos (mul_pos hδpos hkpos) (by norm_num)
      linarith
    · rw [Nat.one_le_floor_iff]; nlinarith
  have hk₀lo : min (δ * m / 8) (η₁ * Dk n d m / 2) ≤ k₀ := by
    rw [hk₀]; push_cast
    refine le_min ?_ ?_
    · calc min (δ * m / 8) (η₁ * Dk n d m / 2) ≤ δ * m / 8 := min_le_left _ _
        _ ≤ δ * k / 8 := by gcongr
        _ ≤ ⌈δ * k / 8⌉₊ := Nat.le_ceil _
    · calc min (δ * m / 8) (η₁ * Dk n d m / 2) ≤ η₁ * Dk n d m / 2 := min_le_right _ _
        _ ≤ η₁ * Dk n d s - 1 := by nlinarith
        _ ≤ ⌊η₁ * Dk n d s⌋₊ := by have := Nat.lt_floor_add_one (η₁ * Dk n d s); linarith
  have hCs := Cs_le (K₃ := K₃) h2 (by omega) hms hsR hDsle
  have hk3 : (k : ℝ) ≤ 3 * m := by exact_mod_cast hk2.trans (min_le_left _ _)
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm36 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 6 := pow_le_pow_right₀ hm1' (by norm_num)
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hP : Real.exp 1 * k * (2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1)) ≤
      Real.exp (η ^ 2 * Dk n d m / 80) := by
    have := Real.exp_pos K₃
    calc Real.exp 1 * k * (2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1))
        ≤ 3 * (3 * m) * (20 * Real.exp K₃ * L * (m : ℝ) ^ 2) := by gcongr
      _ = 180 * Real.exp K₃ * L * (m : ℝ) ^ 3 := by ring
      _ ≤ 180 * Real.exp K₃ * L * (m : ℝ) ^ 6 := by gcongr
      _ ≤ _ := hPZ
  exact near_Z_num hk₀1 (by positivity) (Nat.cast_nonneg k) hP (Dk_nonneg n d m) hDmk hk₀lo hδ hm0.le hη₁


open Classical in
/-- The bound for one stage `m`, once all its numeric facts and the instances of ORDER, KFOLD-λ, JOINT-λ are given. -/
theorem near_core (Θ : FullParams) (d : ℕ) {m s : ℕ} {η₁ h₁ K₃k K₃j L c₁ c₃ c a : ℝ}
    (hε : 0 < Θ.ε) (hε8 : Θ.ε ≤ 1 / 8) (hK : 2 ≤ Θ.K) (hηZ0 : 0 < Θ.ηZ) (hηZ1 : Θ.ηZ ≤ 1) (hδZ : 0 < Θ.δZ)
    (hB0 : 0 < (Θ.B : ℝ)) (h2 : 2 * d ≤ n - 1) (hl0 : 0 < lamR n d)
    (hη0 : 0 < η₁) (hη1 : η₁ ≤ (Θ.ε : ℝ) / 16) (hηK : η₁ * Θ.K ≤ 1 / 16) (hηZ : η₁ ≤ (Θ.ηZ : ℝ) / 16)
    (hη64 : η₁ ≤ 1 / 64) (hh₁ : 0 < h₁) (ha : 0 < a) (hL1 : 1 ≤ L) (hL3 : 3 ≤ L) (hL2 : a + 3 ≤ η₁ ^ 2 * L / 3)
    (hm4 : 4 ≤ m) (hmn : m ≤ n) (hlog : 3 * (Nat.log 2 n + 1) ≤ m)
    (hBm : 6 * (Θ.B : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 8) ≤ Dk n d m)
    (hD12 : 12 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε ≤ Dk n d m) (hDZ5 : 5 ≤ (Θ.ηZ : ℝ) * Dk n d m) (hD1 : 1 ≤ Dk n d m)
    (hηD : 2 ≤ η₁ * Dk n d m) (hεD : 2 ≤ (Θ.ε : ℝ) * Dk n d m / (4 * (2 + 4 * (Θ.K : ℝ))))
    (hPQ : 180 * Real.exp K₃k * L * (m : ℝ) ^ 6 ≤ Real.exp (h₁ * Dk n d m / 2))
    (hPZ : 180 * Real.exp K₃j * L * (m : ℝ) ^ 6 ≤ Real.exp (((Θ.ηZ : ℝ) / 2) ^ 2 * Dk n d m / 80))
    (hc₃0 : 0 < c₃) (hc₃1 : c₃ ≤ (Θ.ε : ℝ) / (8 * (2 + 4 * (Θ.K : ℝ)))) (hc₃2 : c₃ ≤ η₁ / 2)
    (hcc₁ : c ≤ c₁) (hcQ : c ≤ h₁ * c₃ / 2) (hcZ1 : c ≤ (Θ.δZ : ℝ) * ((Θ.ηZ : ℝ) / 2) ^ 2 / 640)
    (hcZ2 : c ≤ η₁ * ((Θ.ηZ : ℝ) / 2) ^ 2 / 160)
    (hs : s = min n ⌈L * m / lamR n d⌉₊)
    (hOrd : (cnt n d (fun A => ¬ OrderGood Θ n d η₁ m A) : ℝ) ≤
      (Real.exp (-(a * m)) + n * Real.exp (-(c₁ * Dk n d m ^ 2))) * (regAdj n d).card)
    (hKF : ∀ J : Finset (Fin n), J ⊆ suffix n s → (J.card : ℝ) ≤ η₁ * Dk n d s → (J.card : ℝ) ≤ Dk n d m / 64 →
      ∀ kj : Fin n → ℕ, (∀ j ∈ J, m ≤ kj j ∧ kj j ≤ s ∧ j ∈ suffix n (kj j)) →
        (cnt n d (fun A => Typ d η₁ s A ∧ ∀ j ∈ J,
          Extreme d (25 * (Θ.ε : ℝ) / 16) (2 * (Θ.K : ℝ) / 3 - 1 / 16) A j (kj j)) : ℝ) ≤
          (∏ j ∈ J, 3 * (2 * Real.exp K₃k * (4 * Real.sqrt (Dk n d s) + 1)) * Real.exp (-(h₁ * Dk n d (kj j)))) *
            (regAdj n d).card)
    (hJ : ∀ k, m ≤ k → k ≤ s → 6 * (Θ.B : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 8) ≤ Dk n d k →
      (cnt n d (fun A => Typ d η₁ s A ∧ (Θ.δZ : ℝ) * k / 4 ≤
          (((suffix n k).filter fun j => (Θ.ηZ : ℝ) / 2 * Dk n d k < |(yk A j k : ℝ) - Dk n d k|).card : ℝ)) : ℝ) ≤
        2 * (Real.exp 1 * k / (min ⌈(Θ.δZ : ℝ) * k / 8⌉₊ ⌊η₁ * Dk n d s⌋₊ : ℕ)) ^
            (min ⌈(Θ.δZ : ℝ) * k / 8⌉₊ ⌊η₁ * Dk n d s⌋₊) *
          (2 * Real.exp K₃j * (4 * Real.sqrt (Dk n d s) + 1)) ^ (min ⌈(Θ.δZ : ℝ) * k / 8⌉₊ ⌊η₁ * Dk n d s⌋₊) *
          Real.exp (-((min ⌈(Θ.δZ : ℝ) * k / 8⌉₊ ⌊η₁ * Dk n d s⌋₊ : ℕ) * ((Θ.ηZ : ℝ) / 2) ^ 2 * Dk n d k / 40)) *
            (regAdj n d).card) :
    (cnt n d (fun A => ∃ v, OnPath Θ n d A v ∧ v.m = m ∧ (Θ.nodeType d v).isFormula = true ∧
        ((∃ j ∈ v.residual, Θ.nearSevere d v j = true) ∨ Θ.nearZ2 d v = true)) : ℝ) ≤
      ((m : ℝ) + 1) ^ 2 * (Real.exp (-(a * m)) + n * Real.exp (-(c * Dk n d m ^ 2)) +
        Real.exp (-(c * m * Dk n d m))) * (regAdj n d).card := by
  have hN0 : (0 : ℝ) ≤ (regAdj n d).card := by positivity
  have hm2 : 2 ≤ m := by omega
  obtain ⟨hms, hsn, hsR, hDsle, hlarge⟩ := stage_facts h2 hl0 hL1 hm2 le_rfl hmn hs hD1
  have hnexp := n_le_exp hlog
  have hη1' : η₁ ≤ 1 := by linarith
  have h1 := stage_A h2 hη0 hη1' ha hL2 hm2 le_rfl hmn hnexp hsn hlarge
  set D := Dk n d m with hDdef
  set k' := min ⌊(Θ.ε : ℝ) * D / (4 * (2 + 4 * (Θ.K : ℝ)))⌋₊ ⌊η₁ * D⌋₊ with hk'
  have hcK0 : (0 : ℝ) < 2 + 4 * (Θ.K : ℝ) := by
    have : (2 : ℝ) ≤ Θ.K := by exact_mod_cast hK
    linarith
  have hε0 : (0 : ℝ) < Θ.ε := by exact_mod_cast hε
  have hk'η : (k' : ℝ) ≤ η₁ * D := (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  have hk'ε : (k' : ℝ) ≤ (Θ.ε : ℝ) * D / (4 * (2 + 4 * (Θ.K : ℝ))) :=
    (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (by positivity))
  have hk'lo : c₃ * D ≤ k' := by
    have h1' : (Θ.ε : ℝ) * D / (4 * (2 + 4 * (Θ.K : ℝ))) / 2 ≤ ⌊(Θ.ε : ℝ) * D / (4 * (2 + 4 * (Θ.K : ℝ)))⌋₊ := by
      have := Nat.lt_floor_add_one ((Θ.ε : ℝ) * D / (4 * (2 + 4 * (Θ.K : ℝ)))); linarith
    have h2' : η₁ * D / 2 ≤ ⌊η₁ * D⌋₊ := by have := Nat.lt_floor_add_one (η₁ * D); linarith
    rw [hk']; push_cast
    refine le_min ?_ ?_
    · calc c₃ * D ≤ (Θ.ε : ℝ) / (8 * (2 + 4 * (Θ.K : ℝ))) * D := mul_le_mul_of_nonneg_right hc₃1 (by linarith)
        _ = (Θ.ε : ℝ) * D / (4 * (2 + 4 * (Θ.K : ℝ))) / 2 := by field_simp; ring
        _ ≤ _ := h1'
    · calc c₃ * D ≤ η₁ / 2 * D := mul_le_mul_of_nonneg_right hc₃2 (by linarith)
        _ = η₁ * D / 2 := by ring
        _ ≤ _ := h2'
  have hDmDs : D ≤ Dk n d s := Dk_mono hms
  have hQ := near_Q_all hh₁ h2 hl0 hL3 (by omega) hs hms hsR hDsle hKF (hk'η.trans (by nlinarith))
    (hk'η.trans (by nlinarith)) hc₃0.le hk'lo hPQ
  have hZ := near_Z_all h2 hl0 hL3 hm2 hs hms hsn hsR hDsle (by positivity) hη0.le hB0.le hηD hBm hJ hPZ
    (by exact_mod_cast hδZ)
  -- the rational forms of the QUEUE conditions
  have hDq : ((lam n d * ((m - 1 : ℕ) : ℚ) : ℚ) : ℝ) = D := by rw [hDdef]; unfold Dk; push_cast; ring
  have hDQ : 12 * (2 + 4 * Θ.K) / Θ.ε ≤ lam n d * ((m - 1 : ℕ) : ℚ) := by
    have : ((12 * (2 + 4 * Θ.K) / Θ.ε : ℚ) : ℝ) ≤ ((lam n d * ((m - 1 : ℕ) : ℚ) : ℚ) : ℝ) := by
      rw [hDq]; push_cast; exact hD12
    exact_mod_cast this
  have hk'q : (k' : ℚ) ≤ Θ.ε / 2 * (lam n d * ((m - 1 : ℕ) : ℚ)) / (2 + 4 * Θ.K) - 2 := by
    have : ((k' : ℚ) : ℝ) ≤ ((Θ.ε / 2 * (lam n d * ((m - 1 : ℕ) : ℚ)) / (2 + 4 * Θ.K) - 2 : ℚ) : ℝ) := by
      push_cast
      rw [show ((lam n d : ℚ) : ℝ) * ((m - 1 : ℕ) : ℝ) = D from rfl]
      have : (Θ.ε : ℝ) * D / (4 * (2 + 4 * (Θ.K : ℝ))) = (Θ.ε : ℝ) / 2 * D / (2 + 4 * (Θ.K : ℝ)) / 2 := by
        field_simp; ring
      rw [this] at hk'ε hεD
      push_cast at hk'ε ⊢
      linarith
    exact_mod_cast this
  have hbound := near_sum_bound Θ d hε hε8 hK hηZ0 hηZ1 hδZ h2 hl0 hη0.le hη1 hηK hηZ hm2 hDQ hDZ5 hk'q
    (X₀ := Real.exp (-(a * m)) + n * Real.exp (-(c₁ * D ^ 2)))
    (X₁ := Real.exp (-(a * m)) / (2 * n)) (X₂ := Real.exp (-(h₁ * c₃ / 2 * D ^ 2)))
    (X₃ := 2 * (Real.exp (-((Θ.δZ : ℝ) * ((Θ.ηZ : ℝ) / 2) ^ 2 / 640 * m * D)) +
      Real.exp (-(η₁ * ((Θ.ηZ : ℝ) / 2) ^ 2 / 160 * D ^ 2))))
    (by positivity) (by positivity) hOrd h1 hQ hZ
  refine hbound.trans (mul_le_mul_of_nonneg_right ?_ hN0)
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have := near_final_ineq (a := a) (D := D) hm3 hn2 (by linarith) hcc₁ hcQ hcZ1 hcZ2
  convert this using 2 <;> ring

open Classical in
/-- **(Q) and (Z) (IV.6, corollary)**, proved from QUEUE, ORDER, KFOLD-λ and JOINT-λ. -/
theorem near_rare_main (ε K ηZ δZ B : ℚ) (hD : Design ε K ηZ δZ B) (a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ,
      ∀ Θ : FullParams, Θ.ε = ε → Θ.K = K → Θ.ηZ = ηZ → Θ.δZ = δZ → Θ.B = B → m₀ ≤ Θ.m₁ →
        ∀ n d, 2 * d ≤ n - 1 → ∀ m : ℕ,
          (cnt n d (fun A => ∃ v, OnPath Θ n d A v ∧ v.m = m ∧ (Θ.nodeType d v).isFormula = true ∧
              ((∃ j ∈ v.residual, Θ.nearSevere d v j = true) ∨ Θ.nearZ2 d v = true)) : ℝ) ≤
            ((m : ℝ) + 1) ^ 2 * (Real.exp (-(a * m)) + n * Real.exp (-(c * Dk n d m ^ 2)) +
              Real.exp (-(c * m * Dk n d m))) * (regAdj n d).card := by
  -- design facts
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hD.ε_pos
  have hε8 : (ε : ℝ) ≤ 1 / 8 := by have h := (Rat.cast_le (K := ℝ)).2 hD.ε_le; push_cast at h; exact h
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hD.K_ge
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hD.B_pos
  have hηZ0 : (0 : ℝ) < ηZ := by exact_mod_cast hD.ηZ_pos
  have hηZ8 : (ηZ : ℝ) ≤ 1 / 8 := by
    have h := (Rat.cast_le (K := ℝ)).2 hD.ηT_le; push_cast at h; linarith
  have hδZ0 : (0 : ℝ) < δZ := by exact_mod_cast hD.δZ_pos
  -- KFOLD for (Q), JOINT for (Z), and ORDER
  obtain ⟨h₁, hh₁, η₁k, hη₁k, hKF⟩ := kfold_main (1 / 8) (6 * (B : ℝ)) (25 * (ε : ℝ) / 16)
    (2 * (K : ℝ) / 3 - 1 / 16) (by norm_num) (by norm_num) (by positivity) (by positivity) (by linarith) (by linarith)
  obtain ⟨η₁j, hη₁j, hJ⟩ := joint_main (1 / 8) (6 * (B : ℝ)) ((ηZ : ℝ) / 2) (δZ : ℝ) (by norm_num) (by norm_num)
    (by positivity) (by positivity) (by linarith) hδZ0
  obtain ⟨η₁o, hη₁o, hO⟩ := order_main ε K ηZ δZ B hD a ha
  set η₁ := min (min η₁k η₁j) (min η₁o (min ((ε : ℝ) / 16) (min (1 / (16 * (K : ℝ)))
    (min ((ηZ : ℝ) / 16) (1 / 64))))) with hη₁def
  have hη0 : 0 < η₁ := by positivity
  have hηk : η₁ ≤ η₁k := (min_le_left _ _).trans (min_le_left _ _)
  have hηj : η₁ ≤ η₁j := (min_le_left _ _).trans (min_le_right _ _)
  have hηo : η₁ ≤ η₁o := (min_le_right _ _).trans (min_le_left _ _)
  have hηε : η₁ ≤ (ε : ℝ) / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηK' : η₁ ≤ 1 / (16 * (K : ℝ)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηZ : η₁ ≤ (ηZ : ℝ) / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hη64 : η₁ ≤ 1 / 64 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hηK : η₁ * K ≤ 1 / 16 := by rw [le_div_iff₀ (by positivity)] at hηK'; nlinarith
  have hη1 : η₁ ≤ 1 := by linarith
  obtain ⟨c₁, hc₁, m₀o, hOm⟩ := hO η₁ hη0 hηo
  obtain ⟨K₃k, m₀k, hKFm⟩ := hKF η₁ hη0 hηk
  obtain ⟨K₃j, m₀j, hJm⟩ := hJ η₁ hη0 hηj
  set L := max 3 (3 * (a + 3) / η₁ ^ 2) with hL
  have hL1 : 1 ≤ L := le_trans (by norm_num) (le_max_left _ _)
  have hL3 : 3 ≤ L := le_max_left _ _
  have hL2 : a + 3 ≤ η₁ ^ 2 * L / 3 := by
    have : 3 * (a + 3) / η₁ ^ 2 ≤ L := le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at this; linarith
  set cK : ℝ := 2 + 4 * (K : ℝ) with hcK
  have hcK0 : 0 < cK := by positivity
  set c₃ := min ((ε : ℝ) / (8 * cK)) (η₁ / 2) with hc₃
  have hc₃0 : 0 < c₃ := by positivity
  set ηJ : ℝ := (ηZ : ℝ) / 2 with hηJ
  have hηJ0 : 0 < ηJ := by positivity
  set c := min (min c₁ (h₁ * c₃ / 2)) (min ((δZ : ℝ) * ηJ ^ 2 / 640) (η₁ * ηJ ^ 2 / 160)) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨AQ, hAQ0, hAQ⟩ := poly_le_exp_eighth' (c := 180 * Real.exp K₃k * L) (β := 3 * h₁ * B)
    (by positivity) (by positivity)
  obtain ⟨AZ, hAZ0, hAZ⟩ := poly_le_exp_eighth' (c := 180 * Real.exp K₃j * L) (β := 6 * B * ηJ ^ 2 / 80)
    (by positivity) (by positivity)
  set A1 := 12 * cK / ε / (6 * (B : ℝ))
  set A2 := 5 / ((ηZ : ℝ) * (6 * B))
  set A3 := 1 / (6 * (B : ℝ))
  set A4 := 2 / (η₁ * (6 * B))
  set A5 := 8 * cK / ((ε : ℝ) * (6 * B))
  refine ⟨c, hc0, max (max (max m₀o m₀k) (max m₀j 4))
    (max (max ⌈A1 ^ 8⌉₊ ⌈A2 ^ 8⌉₊) (max (max ⌈A3 ^ 8⌉₊ ⌈A4 ^ 8⌉₊) (max ⌈A5 ^ 8⌉₊ (max ⌈AQ ^ 8⌉₊ ⌈AZ ^ 8⌉₊)))), ?_⟩
  intro Θ hεΘ hKΘ hηZΘ hδZΘ hBΘ hm₁ n d h2 m
  subst hεΘ hKΘ hηZΘ hδZΘ hBΘ
  -- the event is empty unless some graph has a formula node at stage `m`
  by_cases hex : ∃ G ∈ regAdj n d, ∃ v, OnPath Θ n d G v ∧ v.m = m ∧ (Θ.nodeType d v).isFormula = true ∧
      ((∃ j ∈ v.residual, Θ.nearSevere d v j = true) ∨ Θ.nearZ2 d v = true)
  swap
  · have : (cnt n d (fun A => ∃ v, OnPath Θ n d A v ∧ v.m = m ∧ (Θ.nodeType d v).isFormula = true ∧
        ((∃ j ∈ v.residual, Θ.nearSevere d v j = true) ∨ Θ.nearZ2 d v = true)) : ℝ) = 0 := by
      rw [cnt_eq_sum]
      exact sum_eq_zero fun G hG => by rw [if_neg fun h => hex ⟨G, hG, h⟩]
    rw [this]; positivity
  obtain ⟨G₀, -, v₀, -, hv₀m, hform₀, -⟩ := hex
  obtain ⟨hm0, hpow⟩ := formula_facts Θ d hform₀
  rw [hv₀m] at hm0
  have hmn : m ≤ n := hv₀m ▸ m_le_n v₀
  have hm₁m : Θ.m₁ < m := by unfold FullParams.m0 at hm0; exact lt_of_le_of_lt (le_max_left _ _) hm0
  have hlog : 3 * (Nat.log 2 n + 1) < m := by unfold FullParams.m0 at hm0; exact lt_of_le_of_lt (le_max_right _ _) hm0
  have hmm₀ := le_trans hm₁ hm₁m.le
  have hm4 : 4 ≤ m := by omega
  have hmo : m₀o ≤ m := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hmm₀
  have hmk : m₀k ≤ m := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hmm₀
  have hmj : m₀j ≤ m := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hmm₀
  have hceil : ∀ A : ℝ, ⌈A ^ 8⌉₊ ≤ m → 0 ≤ A → A ≤ (m : ℝ) ^ ((1 : ℝ) / 8) := fun A hA hA0 =>
    eighth_ge hA0 ((Nat.le_ceil _).trans (by exact_mod_cast hA))
  have hR := le_trans (le_max_right _ _) hmm₀
  have hm1D : A1 ≤ (m : ℝ) ^ ((1 : ℝ) / 8) :=
    hceil _ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR) (by positivity)
  have hm2D : A2 ≤ (m : ℝ) ^ ((1 : ℝ) / 8) :=
    hceil _ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR) (by positivity)
  have hR2 := le_trans (le_max_right _ _) hR
  have hm3D : A3 ≤ (m : ℝ) ^ ((1 : ℝ) / 8) :=
    hceil _ (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR2) (by positivity)
  have hm4D : A4 ≤ (m : ℝ) ^ ((1 : ℝ) / 8) :=
    hceil _ (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR2) (by positivity)
  have hR3 := le_trans (le_max_right _ _) hR2
  have hm5D : A5 ≤ (m : ℝ) ^ ((1 : ℝ) / 8) := hceil _ (le_trans (le_max_left _ _) hR3) (by positivity)
  have hR4 := le_trans (le_max_right _ _) hR3
  have hmQ : AQ ≤ (m : ℝ) ^ ((1 : ℝ) / 8) := hceil _ (le_trans (le_max_left _ _) hR4) hAQ0
  have hmZ : AZ ≤ (m : ℝ) ^ ((1 : ℝ) / 8) := hceil _ (le_trans (le_max_right _ _) hR4) hAZ0
  -- `D_m ≥ 6B m^{1/8}` and its consequences
  have hDm_eq : ((Dm d v₀ : ℚ) : ℝ) = Dk n d m := by unfold Dm Dk; rw [hv₀m]; push_cast; ring
  have hBm : 6 * (Θ.B : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 8) ≤ Dk n d m := by
    have h := (Rat.cast_le (K := ℝ)).2 hpow
    push_cast at h; rw [hDm_eq, hv₀m] at h
    exact eighth_of_pow hB0.le (Dk_nonneg n d m) h
  have h6B : 0 < 6 * (Θ.B : ℝ) := by positivity
  have hD12 : 12 * cK / Θ.ε ≤ Dk n d m := by
    have := mul_le_mul_of_nonneg_right hm1D h6B.le
    rw [div_mul_cancel₀ _ h6B.ne'] at this; linarith
  have hDZ5 : 5 ≤ (Θ.ηZ : ℝ) * Dk n d m := by
    have h1 := mul_le_mul_of_nonneg_right hm2D (show (0 : ℝ) ≤ (Θ.ηZ : ℝ) * (6 * Θ.B) by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h1
    have h2' := mul_le_mul_of_nonneg_left hBm (show (0 : ℝ) ≤ (Θ.ηZ : ℝ) by positivity)
    linarith
  have hD1 : 1 ≤ Dk n d m := by
    have := mul_le_mul_of_nonneg_right hm3D h6B.le
    rw [div_mul_cancel₀ _ h6B.ne'] at this; linarith
  have hηD : 2 ≤ η₁ * Dk n d m := by
    have h1 := mul_le_mul_of_nonneg_right hm4D (show (0 : ℝ) ≤ η₁ * (6 * Θ.B) by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h1
    have h2' := mul_le_mul_of_nonneg_left hBm hη0.le
    linarith
  have hεD : 2 ≤ (Θ.ε : ℝ) * Dk n d m / (4 * cK) := by
    have h1 := mul_le_mul_of_nonneg_right hm5D (show (0 : ℝ) ≤ (Θ.ε : ℝ) * (6 * Θ.B) by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h1
    have h2' := mul_le_mul_of_nonneg_left hBm (show (0 : ℝ) ≤ (Θ.ε : ℝ) by positivity)
    rw [le_div_iff₀ (by positivity)]; linarith
  have hPQ : 180 * Real.exp K₃k * L * (m : ℝ) ^ 6 ≤ Real.exp (h₁ * Dk n d m / 2) := by
    refine (hAQ (m : ℝ) (Nat.cast_nonneg _) hmQ).trans (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_left hBm (le_of_lt (half_pos hh₁)); linarith
  have hPZ : 180 * Real.exp K₃j * L * (m : ℝ) ^ 6 ≤ Real.exp (ηJ ^ 2 * Dk n d m / 80) := by
    refine (hAZ (m : ℝ) (Nat.cast_nonneg _) hmZ).trans (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_left hBm (show (0 : ℝ) ≤ ηJ ^ 2 / 80 by positivity); linarith
  have hl0 : 0 < lamR n d := by
    have : 0 < lamR n d * ((m - 1 : ℕ) : ℝ) := by rw [← Dk_eq_lam]; linarith
    exact pos_of_mul_pos_left this (by positivity)
  obtain ⟨hms, hsn, -, -, -⟩ := stage_facts (L := L) h2 hl0 hL1 (by omega) le_rfl hmn rfl hD1
  have hηZ1 : Θ.ηZ ≤ 1 := by have := hD.ηT_le; linarith
  exact near_core Θ d hD.ε_pos hD.ε_le hD.K_ge hD.ηZ_pos hηZ1 hD.δZ_pos hB0 h2 hl0 hη0 hηε hηK hηZ hη64 hh₁ ha
    hL1 hL3 hL2 hm4 hmn hlog.le hBm hD12 hDZ5 hD1 hηD hεD hPQ hPZ hc₃0 (min_le_left _ _) (min_le_right _ _)
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _)) rfl
    (hOm Θ rfl rfl rfl rfl rfl (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
      (le_max_left _ _))) hm₁) n d h2 m hmo hlog.le hBm)
    (hKFm n d h2 m _ hmk hms hsn hBm)
    (fun k hk1 hks hBk => hJm n d h2 k _ (hmj.trans hk1) hks hsn hBk)

end Rare

end RegularSampling
