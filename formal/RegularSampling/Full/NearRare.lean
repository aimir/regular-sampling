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
    ∃ T' : ℕ, Θ.ε / 2 * Dm d v / (2 + 4 * Θ.K) - 3 ≤ T' ∧ ∃ k, v.m ≤ k ∧ k ≤ 3 * v.m ∧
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
  refine ⟨T', hT'lo, w.m + (outOfOrder w).card, by omega, by omega,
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
    ∃ k, v.m ≤ k ∧ k ≤ 2 * v.m ∧ (Θ.δZ : ℝ) * k / 4 ≤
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
  refine ⟨k, by omega, by omega, ?_⟩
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

end Rare

end RegularSampling
