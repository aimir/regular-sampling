/-
  V.5: the per-node cost bound along the path of a d-regular graph. Every node at stage `m` costs at most a polynomial
  `P(n)`, except next to a near node, where the cost is `Q(n) · E(ℓ)` with `E` the FB- or BASE-regime weight of
  `Analysis/NearSum.lean` at the near node's stage `ℓ ∈ {m, m + 1}`.
-/
import RegularSampling.Full.PathBound
import RegularSampling.Analysis.PolyBd
import RegularSampling.Analysis.NearSum

namespace RegularSampling

namespace NodeBound

open Finset RegNode FullParams NodeCost PathBound

open scoped ENNReal

variable {n : ℕ}

/-! ### A formula step costs a natural number `Φ(m, k, CS)` -/

/-- The bound of `formula_cost_le` with `B*` rounded up and the FB coins bounded by `FBpoly`. -/
def PhiN (Θ : FullParams) (e Ks Kr Kc n m k CS : ℕ) : ℕ :=
  (m + 1) ^ 140 * ((m + 1) ^ 140 + 1) ^ e +
    Ks * (⌈Θ.Bstar⌉₊ * 3 ^ k * (2 * m ^ 2) * (Rand.bitSize Θ.Bstar + 2 * k + 2 * m ^ 2 + 3)) ^ Ks *
      (4 * 42 ^ (e + 1) + Kc * (n + 1) * ((m + 1) ^ 140 + 1) ^ (e + 1) + 4 * (n + 2) ^ (e + 1) + FBpoly e n +
        Kr * (CS + 1) ^ (e + 1) + 1)

theorem PhiN_mono (Θ : FullParams) (e Ks Kr Kc n : ℕ) {m m' k k' CS CS' : ℕ} (hm : m ≤ m') (hk : k ≤ k')
    (hCS : CS ≤ CS') : PhiN Θ e Ks Kr Kc n m k CS ≤ PhiN Θ e Ks Kr Kc n m' k' CS' := by
  unfold PhiN
  have h3 : 3 ^ k ≤ 3 ^ k' := Nat.pow_le_pow_right (by norm_num) hk
  gcongr

theorem formula_cost_nat (Θ : FullParams) (d : ℕ) (v : RegNode n) (e Ks Kr Kc : ℕ)
    (hKs : ∀ {ι : Type} (q : Rand ι) (coinFor : ι → Rand Bool) (Bt ε : ℚ) (c : ℝ≥0∞),
      q.mass = 1 → (∀ i, (coinFor i).mass = 1) → 2 ≤ Bt → 0 < ε → ε < 1 →
      ENNReal.ofReal Bt * (Rand.bind q coinFor).dist true ≤ ENNReal.ofReal (1 - ε) →
      (∀ i, q.dist i ≠ 0 → (coinFor i).cost e ≤ c) →
        (sarbfStep q coinFor Bt ε).cost e ≤
          Ks * (ENNReal.ofReal (Bt / ε) * ((Rand.bitSize Bt + Rand.bitSize ε : ℕ) : ℝ≥0∞)) ^ Ks * (q.cost e + c + 1))
    (hKr : ∀ (x : ℝ) (c : ℕ), (Rand.realCoin x c).cost e ≤ (Kr * (c + 1) ^ (e + 1) : ℕ))
    (hKc : ∀ {α : Type} [DecidableEq α] (l : List α) (x : α → ℝ) (k c : ℕ),
      (Rand.condBernoulli l x k c).cost e ≤ (Kc * (l.length + 1) * (c + 1) ^ (e + 1) : ℕ))
    (hdn : d ≤ n) (hv : v.Consistent d) (hc : Θ.ExactConds n d v) (hU : 0 < Θ.Ureal d v)
    (hform : (Θ.nodeType d v).isFormula = true) (h : v.residual.Nonempty)
    (CS : ℕ) (hCS : ∀ S ∈ v.nbhds d (RegNode.exposed (Θ.rule d) v h),
      Θ.coinSize d (v.expose (RegNode.exposed (Θ.rule d) v h) S) ≤ CS) (hfw : formulaWork v ≤ CS) :
    (Θ.stepProg d v).cost e ≤
      (PhiN Θ e Ks Kr Kc n v.m (envExp Θ d v (RegNode.exposed (Θ.rule d) v h)) CS : ℝ≥0∞) := by
  set u := RegNode.exposed (Θ.rule d) v h with hu
  set k := envExp Θ d v u with hk
  have hmain := formula_cost_le Θ d v e Ks Kr Kc hKs hKr hKc hv hc hU hform h CS hCS hfw (FBpoly e n : ℝ≥0∞)
    (fun S _ _ => by
      obtain ⟨hM, hR⟩ := resDS_size hdn (v.expose u S)
      exact_mod_cast (fb_cost_poly e _ hM hR).1)
  refine hmain.trans ?_
  have hB : ENNReal.ofReal ((Θ.Bstar : ℝ) * 3 ^ k * (2 * (v.m : ℝ) ^ 2)) ≤
      ((⌈Θ.Bstar⌉₊ * 3 ^ k * (2 * v.m ^ 2) : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    have : (Θ.Bstar : ℝ) ≤ (⌈Θ.Bstar⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil Θ.Bstar
    gcongr
  calc _ ≤ ((formulaWork v * (formulaWork v + 1) ^ e : ℕ) : ℝ≥0∞) +
        Ks * (((⌈Θ.Bstar⌉₊ * 3 ^ k * (2 * v.m ^ 2) : ℕ) : ℝ≥0∞) *
          ((Rand.bitSize Θ.Bstar + 2 * k + 2 * v.m ^ 2 + 3 : ℕ) : ℝ≥0∞)) ^ Ks *
        (((4 * 42 ^ (e + 1) : ℕ) : ℝ≥0∞) + ((Kc * (n + 1) * (formulaWork v + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) +
          ((4 * (n + 2) ^ (e + 1) : ℕ) : ℝ≥0∞) + ((FBpoly e n : ℕ) + (Kr * (CS + 1) ^ (e + 1) : ℕ)) + 1) := by
        gcongr
    _ = _ := by unfold PhiN formulaWork; push_cast; ring

/-- `PhiN` without the factor `3^k`, at stage `m` and with `kk` in the bit size. -/
def PhiB (Θ : FullParams) (e Ks Kr Kc n m kk CS : ℕ) : ℕ :=
  (m + 1) ^ 140 * ((m + 1) ^ 140 + 1) ^ e +
    Ks * (⌈Θ.Bstar⌉₊ * (2 * m ^ 2) * (Rand.bitSize Θ.Bstar + 2 * kk + 2 * m ^ 2 + 3)) ^ Ks *
      (4 * 42 ^ (e + 1) + Kc * (n + 1) * ((m + 1) ^ 140 + 1) ^ (e + 1) + 4 * (n + 2) ^ (e + 1) + FBpoly e n +
        Kr * (CS + 1) ^ (e + 1) + 1)

theorem PhiN_le_PhiB (Θ : FullParams) (e Ks Kr Kc n : ℕ) {m m' k kk CS CS' : ℕ} (hm : m ≤ m') (hk : k ≤ kk)
    (hCS : CS ≤ CS') : PhiN Θ e Ks Kr Kc n m k CS ≤ PhiB Θ e Ks Kr Kc n m' kk CS' * 3 ^ (k * Ks) := by
  have h1 : 1 ≤ 3 ^ (k * Ks) := Nat.one_le_pow _ _ (by norm_num)
  have e1 : (⌈Θ.Bstar⌉₊ * 3 ^ k * (2 * m ^ 2) * (Rand.bitSize Θ.Bstar + 2 * k + 2 * m ^ 2 + 3)) ^ Ks =
      (⌈Θ.Bstar⌉₊ * (2 * m ^ 2) * (Rand.bitSize Θ.Bstar + 2 * k + 2 * m ^ 2 + 3)) ^ Ks * 3 ^ (k * Ks) := by
    rw [pow_mul, ← mul_pow]; ring_nf
  unfold PhiN PhiB
  rw [e1, add_mul]
  refine add_le_add ?_ ?_
  · calc (m + 1) ^ 140 * ((m + 1) ^ 140 + 1) ^ e ≤ (m' + 1) ^ 140 * ((m' + 1) ^ 140 + 1) ^ e := by gcongr
      _ ≤ _ := Nat.le_mul_of_pos_right _ h1
  · calc Ks * ((⌈Θ.Bstar⌉₊ * (2 * m ^ 2) * (Rand.bitSize Θ.Bstar + 2 * k + 2 * m ^ 2 + 3)) ^ Ks * 3 ^ (k * Ks)) *
          (4 * 42 ^ (e + 1) + Kc * (n + 1) * ((m + 1) ^ 140 + 1) ^ (e + 1) + 4 * (n + 2) ^ (e + 1) + FBpoly e n +
            Kr * (CS + 1) ^ (e + 1) + 1) ≤
        Ks * ((⌈Θ.Bstar⌉₊ * (2 * m' ^ 2) * (Rand.bitSize Θ.Bstar + 2 * kk + 2 * m' ^ 2 + 3)) ^ Ks * 3 ^ (k * Ks)) *
          (4 * 42 ^ (e + 1) + Kc * (n + 1) * ((m' + 1) ^ 140 + 1) ^ (e + 1) + 4 * (n + 2) ^ (e + 1) + FBpoly e n +
            Kr * (CS' + 1) ^ (e + 1) + 1) := by gcongr
      _ = _ := by ring

/-- Scaling the coin size: if `CS + 1 ≤ (CS' + 1) t` with `t ≥ 1`, then `Φ(CS) ≤ Φ(CS') t^{e+1}`. -/
theorem PhiB_scale (Θ : FullParams) (e Ks Kr Kc n m kk : ℕ) {CS CS' t : ℕ} (ht : 1 ≤ t) (h : CS + 1 ≤ (CS' + 1) * t) :
    PhiB Θ e Ks Kr Kc n m kk CS ≤ PhiB Θ e Ks Kr Kc n m kk CS' * t ^ (e + 1) := by
  have h1 : 1 ≤ t ^ (e + 1) := Nat.one_le_pow _ _ ht
  unfold PhiB
  set A := (m + 1) ^ 140 * ((m + 1) ^ 140 + 1) ^ e
  set B := Ks * (⌈Θ.Bstar⌉₊ * (2 * m ^ 2) * (Rand.bitSize Θ.Bstar + 2 * kk + 2 * m ^ 2 + 3)) ^ Ks
  set C := 4 * 42 ^ (e + 1) + Kc * (n + 1) * ((m + 1) ^ 140 + 1) ^ (e + 1) + 4 * (n + 2) ^ (e + 1) + FBpoly e n
  have hp : (CS + 1) ^ (e + 1) ≤ (CS' + 1) ^ (e + 1) * t ^ (e + 1) := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left h _
  have hA := Nat.le_mul_of_pos_right A h1
  have hC := Nat.le_mul_of_pos_right C h1
  have hXY : C + Kr * (CS + 1) ^ (e + 1) + 1 ≤ (C + Kr * (CS' + 1) ^ (e + 1) + 1) * t ^ (e + 1) := by
    have := Nat.mul_le_mul_left Kr hp
    rw [add_mul, add_mul, one_mul, mul_assoc]
    omega
  have hB : B * (C + Kr * (CS + 1) ^ (e + 1) + 1) ≤ B * (C + Kr * (CS' + 1) ^ (e + 1) + 1) * t ^ (e + 1) := by
    calc B * (C + Kr * (CS + 1) ^ (e + 1) + 1) ≤ B * ((C + Kr * (CS' + 1) ^ (e + 1) + 1) * t ^ (e + 1)) :=
          Nat.mul_le_mul_left _ hXY
      _ = _ := by ring
  calc A + B * (C + Kr * (CS + 1) ^ (e + 1) + 1) ≤ A * t ^ (e + 1) + B * (C + Kr * (CS' + 1) ^ (e + 1) + 1) * t ^ (e + 1) :=
        add_le_add hA hB
    _ = _ := by ring

/-! ### The two regimes -/

theorem Dm_real (d : ℕ) (v : RegNode n) : ((Dm d v : ℚ) : ℝ) = Rare.Dk n d v.m := by
  unfold Dm Rare.Dk; push_cast; ring

theorem Dk_nonneg {d : ℕ} (h2 : 2 * d ≤ n - 1) (k : ℕ) : 0 ≤ Rare.Dk n d k := by
  unfold Rare.Dk
  have : (0 : ℝ) ≤ (lam n d : ℝ) := by exact_mod_cast (lam_bounds h2).1
  positivity

theorem Dk_le {d : ℕ} (h2 : 2 * d ≤ n - 1) (k : ℕ) : Rare.Dk n d k ≤ k := by
  unfold Rare.Dk
  have h0 : (0 : ℝ) ≤ (lam n d : ℝ) := by exact_mod_cast (lam_bounds h2).1
  have h1 : (lam n d : ℝ) ≤ 1 := by
    have h := (Rat.cast_le (K := ℝ)).2 (lam_bounds h2).2; push_cast at h; linarith
  have : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
  calc (lam n d : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ 1 * k := mul_le_mul h1 this (Nat.cast_nonneg _) zero_le_one
    _ = k := one_mul _

theorem Dk_mono {d : ℕ} (h2 : 2 * d ≤ n - 1) {k k' : ℕ} (h : k ≤ k') : Rare.Dk n d k ≤ Rare.Dk n d k' := by
  unfold Rare.Dk
  have h0 : (0 : ℝ) ≤ (lam n d : ℝ) := by exact_mod_cast (lam_bounds h2).1
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le_sub_right h 1) h0

theorem Dk_succ_le {d : ℕ} (h2 : 2 * d ≤ n - 1) (k : ℕ) : Rare.Dk n d (k + 1) ≤ Rare.Dk n d k + 1 := by
  unfold Rare.Dk
  have h0 : (0 : ℝ) ≤ (lam n d : ℝ) := by exact_mod_cast (lam_bounds h2).1
  have h1 : (lam n d : ℝ) ≤ 1 := by
    have h := (Rat.cast_le (K := ℝ)).2 (lam_bounds h2).2; push_cast at h; linarith
  have : ((k + 1 - 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) + 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Nat.add_sub_cancel, Nat.cast_sub hk]; simp
  nlinarith

/-- From `x² < C² m` (or `≤`) with `x, C ≥ 0`: `x ≤ C √m`. -/
theorem le_mul_sqrt {x C : ℝ} {m : ℝ} (_hx : 0 ≤ x) (hC : 0 ≤ C) (_hm : 0 ≤ m) (h : x ^ 2 ≤ C ^ 2 * m) :
    x ≤ C * Real.sqrt m := by
  have : Real.sqrt (C ^ 2 * m) = C * Real.sqrt m := by
    rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]
  rw [← this]
  exact Real.le_sqrt_of_sq_le h

theorem cast_sub_one_le (m : ℕ) : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1

/-- `mayFB` forces the FB regime `D ≤ C* √m + 1` at the node's stage. -/
theorem mayFB_regime (Θ : FullParams) {d : ℕ} (h2 : 2 * d ≤ n - 1) (hC : 0 ≤ Θ.Cstar) {v : RegNode n} {u : Fin n}
    (h : Θ.mayFB d v u = true) : Rare.Dk n d v.m ≤ Θ.Cstar * Real.sqrt v.m + 1 := by
  unfold mayFB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := h.1
  have hr : ((lam n d : ℝ) * ((v.m - 2 : ℕ) : ℝ)) ^ 2 ≤ (Θ.Cstar : ℝ) ^ 2 * ((v.m - 1 : ℕ) : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).2 h1; push_cast at this; exact this.le
  have h0 : (0 : ℝ) ≤ (lam n d : ℝ) := by exact_mod_cast (lam_bounds h2).1
  have h1' : (lam n d : ℝ) ≤ 1 := by
    have h := (Rat.cast_le (K := ℝ)).2 (lam_bounds h2).2; push_cast at h; linarith
  have hC' : (0 : ℝ) ≤ Θ.Cstar := by exact_mod_cast hC
  have hx := le_mul_sqrt (by positivity) hC' (Nat.cast_nonneg _) hr
  have hs : Real.sqrt ((v.m - 1 : ℕ) : ℝ) ≤ Real.sqrt v.m := Real.sqrt_le_sqrt (cast_sub_one_le _)
  have hm' : ((v.m - 1 : ℕ) : ℝ) ≤ ((v.m - 2 : ℕ) : ℝ) + 1 := by
    have : v.m - 1 ≤ v.m - 2 + 1 := by omega
    exact_mod_cast this
  unfold Rare.Dk
  nlinarith [mul_le_mul_of_nonneg_left hs hC', mul_le_mul_of_nonneg_left hm' h0]

theorem bf_cond (Θ : FullParams) {d : ℕ} {c : RegNode n} (h : Θ.nodeType d c = .baseFallback) :
    Θ.Cstar ^ 2 * c.m ≤ Dm d c ^ 2 := by
  unfold nodeType at h
  split_ifs at h with h1 h2 h3
  exact h3

theorem fb_cond (Θ : FullParams) {d : ℕ} {c : RegNode n} (h : Θ.nodeType d c = .fbFallback) :
    ¬ Θ.Cstar ^ 2 * c.m ≤ Dm d c ^ 2 := by
  unfold nodeType at h
  split_ifs at h with h1 h2 h3
  exact h3

/-- `mayFB` excludes BASE-fallback children. -/
theorem mayFB_no_bf (Θ : FullParams) {d : ℕ} {v : RegNode n} {u : Fin n} (hu : u ∈ v.residual)
    (h : Θ.mayFB d v u = true) (S : Finset (Fin n)) : Θ.nodeType d (v.expose u S) ≠ .baseFallback := by
  intro hb
  have hc := bf_cond Θ hb
  unfold mayFB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hcm : (v.expose u S).m = v.m - 1 := m_expose hu
  unfold Dm at hc
  rw [hcm, show v.m - 1 - 1 = v.m - 2 by omega] at hc
  exact absurd h.1 (not_lt.2 hc)

/-- A BASE-fallback child forces the BASE regime `C*²(m − 1) ≤ D²` at the parent's stage. -/
theorem bf_child_regime (Θ : FullParams) {d : ℕ} (h2 : 2 * d ≤ n - 1) {v : RegNode n} {u : Fin n}
    (hu : u ∈ v.residual) {S : Finset (Fin n)} (hb : Θ.nodeType d (v.expose u S) = .baseFallback) :
    (Θ.Cstar : ℝ) ^ 2 * ((v.m - 1 : ℕ) : ℝ) ≤ Rare.Dk n d v.m ^ 2 := by
  have hc := bf_cond Θ hb
  have hcm : (v.expose u S).m = v.m - 1 := m_expose hu
  have hr := (Rat.cast_le (K := ℝ)).2 hc
  push_cast at hr
  rw [Dm_real, hcm] at hr
  refine hr.trans ?_
  have := Dk_nonneg h2 (v.m - 1)
  have := Dk_mono h2 (Nat.sub_le v.m 1)
  nlinarith

/-- An FB-fallback node is in the FB regime at the parent's stage `m + 1`. -/
theorem fb_regime (Θ : FullParams) {d : ℕ} (h2 : 2 * d ≤ n - 1) (hC : 0 ≤ Θ.Cstar) {v : RegNode n}
    (hv : Θ.nodeType d v = .fbFallback) :
    Rare.Dk n d (v.m + 1) ≤ Θ.Cstar * Real.sqrt ((v.m + 1 : ℕ) : ℝ) + 1 := by
  have hc := fb_cond Θ hv
  have hr : ((Dm d v : ℚ) : ℝ) ^ 2 ≤ (Θ.Cstar : ℝ) ^ 2 * v.m := by
    have := (Rat.cast_lt (K := ℝ)).2 (not_le.1 hc); push_cast at this; exact this.le
  rw [Dm_real] at hr
  have hC' : (0 : ℝ) ≤ Θ.Cstar := by exact_mod_cast hC
  have hx := le_mul_sqrt (Dk_nonneg h2 _) hC' (Nat.cast_nonneg _) hr
  have hs : Real.sqrt (v.m : ℝ) ≤ Real.sqrt ((v.m + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
  have := Dk_succ_le h2 v.m
  nlinarith [mul_le_mul_of_nonneg_left hs hC']

/-- A BASE-fallback node is in the BASE regime at the parent's stage `m + 1`. -/
theorem bf_regime (Θ : FullParams) {d : ℕ} (h2 : 2 * d ≤ n - 1) {v : RegNode n}
    (hv : Θ.nodeType d v = .baseFallback) :
    (Θ.Cstar : ℝ) ^ 2 * ((v.m + 1 - 1 : ℕ) : ℝ) ≤ Rare.Dk n d (v.m + 1) ^ 2 := by
  have hc := bf_cond Θ hv
  have hr := (Rat.cast_le (K := ℝ)).2 hc
  push_cast at hr
  rw [Dm_real] at hr
  rw [Nat.add_sub_cancel]
  refine hr.trans ?_
  have := Dk_nonneg h2 v.m
  have := Dk_mono h2 (Nat.le_succ v.m)
  nlinarith

/-! ### Terminal nodes -/

/-- The cost bound of BASE at stage `m`. -/
def baseCostN (e n m : ℕ) : ℕ := 8 ^ m * (m + 1) ^ 4 * (8 ^ m * (m + 1) ^ 4 + 1) ^ e + 4 * (n * n + 2) ^ (e + 1)

theorem base_cost (Θ : FullParams) (d : ℕ) (v : RegNode n) (e : ℕ) (h : Θ.nodeType d v = .base)
    (hne : (v.completions d).Nonempty) : (Θ.termProg d v).cost e ≤ (baseCostN e n (Θ.m0 n) : ℝ≥0∞) := by
  have hm : v.m ≤ Θ.m0 n := by
    by_contra hm
    unfold nodeType at h
    rw [if_neg hm] at h
    split_ifs at h
  refine (termProg_cost_base Θ d v (Or.inl h) hne e).trans ?_
  have h8 : 8 ^ v.m * (v.m + 1) ^ 4 ≤ 8 ^ Θ.m0 n * (Θ.m0 n + 1) ^ 4 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hm) (Nat.pow_le_pow_left (by omega) 4)
  have : baseWork v * (baseWork v + 1) ^ e + 4 * (n * n + 2) ^ (e + 1) ≤ baseCostN e n (Θ.m0 n) := by
    unfold baseWork baseCostN; gcongr
  exact_mod_cast this

theorem handoff_cost (Θ : FullParams) {d : ℕ} (hdn : d ≤ n) (v : RegNode n) (e : ℕ) (h : Θ.nodeType d v = .handoff) :
    (Θ.termProg d v).cost e ≤ (FBpoly e n : ℝ≥0∞) := by
  rw [termProg_cost_handoff Θ d v h]
  obtain ⟨hM, hR⟩ := resDS_size hdn v
  exact_mod_cast (fb_cost_poly e _ hM hR).2

theorem graphs_nonempty {d : ℕ} {v : RegNode n} (hv : v.Consistent d) (hne : (v.completions d).Nonempty) :
    (resDS d v).graphs.Nonempty := by
  rw [← Finset.card_pos, ← ExactDesign.card_completions_graphs hv]; exact hne.card_pos

/-- With `d ≤ 1`, FB succeeds with probability `c_FB N ≥ 1`, so FB-fallback costs one FB run. -/
theorem fb_cost_small (Θ : FullParams) {d : ℕ} (hdn : d ≤ n) (hd1 : d ≤ 1) (v : RegNode n) (e : ℕ)
    (h : Θ.nodeType d v = .fbFallback) (hv : v.Consistent d) (hne : (v.completions d).Nonempty) :
    (Θ.termProg d v).cost e ≤ (FBpoly e n : ℝ≥0∞) := by
  rw [termProg_cost_fb Θ d v h]
  obtain ⟨hM, hR⟩ := resDS_size hdn v
  have h1 := cFB_graphs_ge_one (resDS d v) (fun j _ => (Nat.sub_le _ _).trans hd1) (graphs_nonempty hv hne)
  have hinv : (ENNReal.ofReal ((resDS d v).cFB * (resDS d v).graphs.card))⁻¹ ≤ 1 := by
    rw [ENNReal.inv_le_one]
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1
  calc (resDS d v).fbGraph.cost e * (ENNReal.ofReal ((resDS d v).cFB * (resDS d v).graphs.card))⁻¹ ≤
        (FBpoly e n : ℝ≥0∞) * 1 := mul_le_mul' (by exact_mod_cast (fb_cost_poly e _ hM hR).1) hinv
    _ = _ := mul_one _

/-- A BASE-fallback node at stage `m` costs at most `Qbase(n) 8^{(e+1)(m+1)}`. -/
def QbaseN (e n : ℕ) : ℕ := (n + 1) ^ 4 * ((n + 1) ^ 4 + 1) ^ e + 4 * (n * n + 2) ^ (e + 1)

theorem bf_cost (Θ : FullParams) (d : ℕ) (v : RegNode n) (e : ℕ) (h : Θ.nodeType d v = .baseFallback)
    (hne : (v.completions d).Nonempty) :
    (Θ.termProg d v).cost e ≤ (QbaseN e n : ℝ≥0∞) * ENNReal.ofReal ((8 : ℝ) ^ ((e + 1) * (v.m + 1))) := by
  refine (termProg_cost_base Θ d v (Or.inr h) hne e).trans ?_
  have hm := Rare.m_le_n v
  set t := 8 ^ (v.m + 1) with ht
  have ht1 : 1 ≤ t := Nat.one_le_pow _ _ (by norm_num)
  have hbw : baseWork v ≤ (n + 1) ^ 4 * t := by
    unfold baseWork
    calc 8 ^ v.m * (v.m + 1) ^ 4 ≤ 8 ^ (v.m + 1) * (n + 1) ^ 4 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)) (Nat.pow_le_pow_left (by omega) 4)
      _ = _ := by rw [ht]; ring
  have key : baseWork v * (baseWork v + 1) ^ e + 4 * (n * n + 2) ^ (e + 1) ≤ QbaseN e n * t ^ (e + 1) := by
    unfold QbaseN
    have h1 : baseWork v + 1 ≤ ((n + 1) ^ 4 + 1) * t := by nlinarith
    have h2 : baseWork v * (baseWork v + 1) ^ e ≤ ((n + 1) ^ 4 * t) * (((n + 1) ^ 4 + 1) * t) ^ e :=
      Nat.mul_le_mul hbw (Nat.pow_le_pow_left h1 e)
    have h3 : 4 * (n * n + 2) ^ (e + 1) ≤ 4 * (n * n + 2) ^ (e + 1) * t ^ (e + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ ht1)
    calc _ ≤ ((n + 1) ^ 4 * t) * (((n + 1) ^ 4 + 1) * t) ^ e + 4 * (n * n + 2) ^ (e + 1) * t ^ (e + 1) :=
          add_le_add h2 h3
      _ = _ := by rw [mul_pow, pow_succ t e]; ring
  have : ((8 : ℝ) ^ ((e + 1) * (v.m + 1))) = ((t ^ (e + 1) : ℕ) : ℝ) := by
    rw [ht]; push_cast; rw [← pow_mul, mul_comm]
  rw [this, ENNReal.ofReal_natCast]
  exact_mod_cast key

/-- **An FB-fallback child costs `poly(n) e^{O(D)}`**: one FB run divided by FB-SUCC′(a)'s success probability
`e^{−C_FB D̄}`, with `D̄ ≤ 4K D`. -/
theorem fb_child_cost (Θ : FullParams) (hD : Design Θ.ε Θ.K Θ.ηZ Θ.δZ Θ.B) {d : ℕ} (h2 : 2 * d ≤ n - 1)
    {w : RegNode n} (hform : (Θ.nodeType d w).isFormula = true) (hm3 : 3 ≤ w.m)
    (hX : 2 / (Θ.ηZ : ℝ) + 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε + 1 ≤ 6 * (Θ.B : ℝ) * (w.m : ℝ) ^ ((1 : ℝ) / 8))
    (h : w.residual.Nonempty) {S : Finset (Fin n)} (hS : S ∈ w.nbhds d (exposed (Θ.rule d) w h))
    (hfb : Θ.nodeType d (w.expose (exposed (Θ.rule d) w h) S) = .fbFallback)
    (hcons : (w.expose (exposed (Θ.rule d) w h) S).Consistent d)
    (hne : ((w.expose (exposed (Θ.rule d) w h) S).completions d).Nonempty) (CF : ℝ) (m₀F : ℕ)
    (hFS : ∀ D : DegSeq n, D.graphs.Nonempty → m₀F ≤ D.R.card → 1 ≤ D.avgDeg →
      (D.maxDeg : ℝ) ≤ 4 * Θ.K / (Θ.ε / 4) * D.avgDeg → (Θ.ε : ℝ) / 4 / (2 * (4 * Θ.K)) * D.M * D.avgDeg ≤ D.M2 →
        D.avgDeg ^ 2 ≤ (4 * Θ.K * Θ.Cstar) ^ 2 * D.R.card → Real.exp (-(CF * D.avgDeg)) ≤ D.cFB * D.graphs.card)
    (hm₀ : m₀F ≤ (w.expose (exposed (Θ.rule d) w h) S).m) (e : ℕ) :
    (Θ.termProg d (w.expose (exposed (Θ.rule d) w h) S)).cost e ≤
      (FBpoly e n : ℝ≥0∞) * ENNReal.ofReal (Real.exp (max CF 0 * (4 * Θ.K) * Rare.Dk n d w.m)) := by
  set u := exposed (Θ.rule d) w h with hu_def
  set c := w.expose u S with hc_def
  have hdn : d ≤ n := by omega
  rw [termProg_cost_fb Θ d c hfb]
  obtain ⟨hM, hR⟩ := resDS_size hdn c
  obtain ⟨d0, -, d2, d3, d4, d5, d6⟩ := child_degseq Θ hD h2 hform hm3 hX h hS
  have hε : (0 : ℝ) < Θ.ε := by exact_mod_cast hD.ε_pos
  have hK : (2 : ℝ) ≤ Θ.K := by exact_mod_cast hD.K_ge
  have hgr := graphs_nonempty hcons hne
  have havg1 : 1 ≤ (resDS d c).avgDeg := by
    have : (Θ.ε : ℝ) / 4 * (8 / Θ.ε) ≤ (Θ.ε : ℝ) / 4 * (Dm d c : ℝ) := mul_le_mul_of_nonneg_left d2 (by positivity)
    have e1 : (Θ.ε : ℝ) / 4 * (8 / Θ.ε) = 2 := by field_simp; norm_num
    linarith
  have havg0 : 0 ≤ (resDS d c).avgDeg := by linarith
  have hfbc := fb_cond Θ hfb
  have hDc : ((Dm d c : ℚ) : ℝ) ^ 2 ≤ (Θ.Cstar : ℝ) ^ 2 * c.m := by
    have := (Rat.cast_lt (K := ℝ)).2 (not_le.1 hfbc); push_cast at this; exact this.le
  have hD0 : (0 : ℝ) ≤ (Dm d c : ℝ) := by exact_mod_cast d0.le
  have hsq : (resDS d c).avgDeg ^ 2 ≤ (4 * Θ.K * Θ.Cstar) ^ 2 * (resDS d c).R.card := by
    have hR' : ((resDS d c).R.card : ℝ) = c.m := rfl
    rw [hR']
    have h1 : (resDS d c).avgDeg ^ 2 ≤ (4 * Θ.K * (Dm d c : ℝ)) ^ 2 := pow_le_pow_left₀ havg0 d4 2
    have h2 : (4 * (Θ.K : ℝ) * (Dm d c : ℝ)) ^ 2 = (4 * Θ.K) ^ 2 * (Dm d c : ℝ) ^ 2 := by ring
    have h3 : (4 * (Θ.K : ℝ)) ^ 2 * (Dm d c : ℝ) ^ 2 ≤ (4 * Θ.K) ^ 2 * ((Θ.Cstar : ℝ) ^ 2 * c.m) :=
      mul_le_mul_of_nonneg_left hDc (by positivity)
    nlinarith
  have hsucc := hFS (resDS d c) hgr hm₀ havg1 d5 d6 hsq
  have hinv : (ENNReal.ofReal ((resDS d c).cFB * (resDS d c).graphs.card))⁻¹ ≤
      ENNReal.ofReal (Real.exp (CF * (resDS d c).avgDeg)) := by
    have h1 := ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hsucc)
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg] at h1
    exact h1
  have hexp : Real.exp (CF * (resDS d c).avgDeg) ≤ Real.exp (max CF 0 * (4 * Θ.K) * Rare.Dk n d w.m) := by
    apply Real.exp_le_exp.2
    have hDk : (Dm d c : ℝ) ≤ Rare.Dk n d w.m := by
      rw [Dm_real]; exact Dk_mono h2 (by rw [hc_def, m_expose (exposed_mem (Θ.rule d) w h)]; omega)
    have hmx : 0 ≤ max CF 0 := le_max_right _ _
    calc CF * (resDS d c).avgDeg ≤ max CF 0 * (resDS d c).avgDeg :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) havg0
      _ ≤ max CF 0 * (4 * Θ.K * (Dm d c : ℝ)) := mul_le_mul_of_nonneg_left d4 hmx
      _ ≤ max CF 0 * (4 * Θ.K * Rare.Dk n d w.m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDk (by positivity)) hmx
      _ = _ := by ring
  exact mul_le_mul' (by exact_mod_cast (fb_cost_poly e _ hM hR).1) (hinv.trans (ENNReal.ofReal_le_ofReal hexp))

/-! ### Formula nodes -/

/-- The coin-size bound away from BASE-fallback children. -/
def CS0 (Θ : FullParams) (n : ℕ) : ℕ := (n + 1) ^ 140 + 8 ^ Θ.m0 n * (Θ.m0 n + 1) ^ 4

/-- The bound on the envelope exponent `⌈C_env D⌉`. -/
def kmax (Θ : FullParams) (n : ℕ) : ℕ := ⌈Θ.Cenv⌉₊ * n + 1

theorem Dm_le_n {d : ℕ} (h2 : 2 * d ≤ n - 1) (v : RegNode n) : Dm d v ≤ n := by
  have h := Dk_le h2 v.m
  rw [← Dm_real] at h
  have h' : ((Dm d v : ℚ) : ℝ) ≤ ((n : ℚ) : ℝ) := h.trans (by exact_mod_cast Rare.m_le_n v)
  exact_mod_cast h'

theorem coinSize_le (Θ : FullParams) {d : ℕ} {v : RegNode n} {u : Fin n} (hu : u ∈ v.residual) (S : Finset (Fin n)) :
    Θ.coinSize d (v.expose u S) ≤ CS0 Θ n +
      (if Θ.nodeType d (v.expose u S) = .baseFallback then 8 ^ v.m * (v.m + 1) ^ 4 else 0) := by
  have hcm : (v.expose u S).m = v.m - 1 := m_expose hu
  have hvn := Rare.m_le_n v
  have hcn := Rare.m_le_n (v.expose u S)
  unfold coinSize CS0
  split
  · rename_i hb
    have hm : (v.expose u S).m ≤ Θ.m0 n := by
      by_contra hm
      unfold nodeType at hb
      rw [if_neg hm] at hb
      split_ifs at hb
    rw [if_neg (by rw [hb]; simp)]
    unfold baseWork
    have : 8 ^ (v.expose u S).m * ((v.expose u S).m + 1) ^ 4 ≤ 8 ^ Θ.m0 n * (Θ.m0 n + 1) ^ 4 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hm) (Nat.pow_le_pow_left (by omega) 4)
    omega
  · rename_i hb
    rw [if_pos hb]
    unfold baseWork
    have : 8 ^ (v.expose u S).m * ((v.expose u S).m + 1) ^ 4 ≤ 8 ^ v.m * (v.m + 1) ^ 4 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.pow_le_pow_left (by omega) 4)
    omega
  · unfold formulaWork
    have : ((v.expose u S).m + 1) ^ 140 ≤ (n + 1) ^ 140 := Nat.pow_le_pow_left (by omega) 140
    split_ifs <;> omega

theorem three_pow_le (Cenv : ℚ) (hC : 0 ≤ Cenv) (D : ℚ) (hD : 0 ≤ D) (Ks : ℕ) :
    ((3 ^ (⌈Cenv * D⌉₊ * Ks) : ℕ) : ℝ) ≤ 3 ^ Ks * Real.exp (Ks * Real.log 3 * Cenv * D) := by
  have hk : (⌈Cenv * D⌉₊ : ℝ) ≤ Cenv * D + 1 := by
    have := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ Cenv * D by positivity)
    exact_mod_cast this.le
  push_cast
  rw [pow_mul]
  have h3 : (3 : ℝ) ^ ⌈Cenv * D⌉₊ ≤ 3 * Real.exp (Real.log 3 * Cenv * D) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    calc Real.exp (Real.log 3 * (⌈Cenv * D⌉₊ : ℝ)) ≤ Real.exp (Real.log 3 * (Cenv * D + 1)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hk (Real.log_nonneg (by norm_num)))
      _ = 3 * Real.exp (Real.log 3 * Cenv * D) := by
          rw [mul_add, mul_one, Real.exp_add, Real.exp_log (by norm_num)]; ring_nf
  calc ((3 : ℝ) ^ ⌈Cenv * D⌉₊) ^ Ks ≤ (3 * Real.exp (Real.log 3 * Cenv * D)) ^ Ks :=
        pow_le_pow_left₀ (by positivity) h3 Ks
    _ = 3 ^ Ks * Real.exp (Ks * Real.log 3 * Cenv * D) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf

/-- **The cost of a formula step**, in three cases: cheap (`Φ(n, 0, CS₀)`); a node with a possible FB-fallback child
(near, FB regime, cost `Φ(n, k_max, CS₀) 3^{K_s} e^{K_s log 3 C_env D}`); or a node with a BASE-fallback child (near,
BASE regime, cost `Φ(n, 0, CS₀ + (n+1)⁴) 8^{(e+1)m}`). -/
theorem formula_cost_cases (Θ : FullParams) (hD : Design Θ.ε Θ.K Θ.ηZ Θ.δZ Θ.B) {d : ℕ} (h2 : 2 * d ≤ n - 1)
    (hC1 : 1 ≤ Θ.Cstar) (hCenv : 0 ≤ Θ.Cenv) (e Ks Kr Kc : ℕ)
    (hKs : ∀ {ι : Type} (q : Rand ι) (coinFor : ι → Rand Bool) (Bt ε : ℚ) (c : ℝ≥0∞),
      q.mass = 1 → (∀ i, (coinFor i).mass = 1) → 2 ≤ Bt → 0 < ε → ε < 1 →
      ENNReal.ofReal Bt * (Rand.bind q coinFor).dist true ≤ ENNReal.ofReal (1 - ε) →
      (∀ i, q.dist i ≠ 0 → (coinFor i).cost e ≤ c) →
        (sarbfStep q coinFor Bt ε).cost e ≤
          Ks * (ENNReal.ofReal (Bt / ε) * ((Rand.bitSize Bt + Rand.bitSize ε : ℕ) : ℝ≥0∞)) ^ Ks * (q.cost e + c + 1))
    (hKr : ∀ (x : ℝ) (c : ℕ), (Rand.realCoin x c).cost e ≤ (Kr * (c + 1) ^ (e + 1) : ℕ))
    (hKc : ∀ {α : Type} [DecidableEq α] (l : List α) (x : α → ℝ) (k c : ℕ),
      (Rand.condBernoulli l x k c).cost e ≤ (Kc * (l.length + 1) * (c + 1) ^ (e + 1) : ℕ))
    {v : RegNode n} (hv : v.Consistent d) (hc : Θ.ExactConds n d v) (hform : (Θ.nodeType d v).isFormula = true)
    (hne : (v.completions d).Nonempty) :
    (Θ.stepProg d v).cost e ≤ (PhiB Θ e Ks Kr Kc n n 0 (CS0 Θ n) : ℝ≥0∞) ∨
    (NearNode Θ d v ∧ Rare.Dk n d v.m ≤ Θ.Cstar * Real.sqrt v.m + 1 ∧
      (Θ.stepProg d v).cost e ≤ ENNReal.ofReal (PhiB Θ e Ks Kr Kc n n (kmax Θ n) (CS0 Θ n) * 3 ^ Ks *
        Real.exp (Ks * Real.log 3 * Θ.Cenv * Rare.Dk n d v.m))) ∨
    (NearNode Θ d v ∧ (Θ.Cstar : ℝ) ^ 2 * ((v.m - 1 : ℕ) : ℝ) ≤ Rare.Dk n d v.m ^ 2 ∧
      (Θ.stepProg d v).cost e ≤ ENNReal.ofReal (PhiB Θ e Ks Kr Kc n n 0 (CS0 Θ n + (n + 1) ^ 4) *
        (8 : ℝ) ^ ((e + 1) * v.m))) := by
  classical
  have hdn : d ≤ n := by omega
  obtain ⟨hiff, -⟩ := formula_conds Θ d v hform hc
  have hU : 0 < Θ.Ureal d v := hiff.1 hne.card_pos
  obtain ⟨hm0, -⟩ := Rare.formula_facts Θ d hform
  have hm3 : 3 ≤ v.m := lt_of_le_of_lt (le_trans (by omega) (le_max_right _ _)) hm0
  have h : v.residual.Nonempty := Finset.card_pos.1 (by unfold RegNode.m at hm3; omega)
  set u := RegNode.exposed (Θ.rule d) v h with hu_def
  have hu : u ∈ v.residual := exposed_mem (Θ.rule d) v h
  have hvn := Rare.m_le_n v
  have hfw : formulaWork v ≤ CS0 Θ n := by
    unfold formulaWork CS0
    have : (v.m + 1) ^ 140 ≤ (n + 1) ^ 140 := Nat.pow_le_pow_left (by omega) 140
    omega
  have hcast : ∀ x : ℕ, (x : ℝ≥0∞) = ENNReal.ofReal (x : ℝ) := fun x => (ENNReal.ofReal_natCast x).symm
  by_cases hmay : Θ.mayFB d v u = true
  · -- FB regime
    right; left
    refine ⟨near_of_mayFB Θ d hform hmay, mayFB_regime Θ h2 (by linarith) hmay, ?_⟩
    have hCS : ∀ S ∈ v.nbhds d u, Θ.coinSize d (v.expose u S) ≤ CS0 Θ n := fun S _ => by
      have := coinSize_le Θ (d := d) hu S
      rwa [if_neg (mayFB_no_bf Θ hu hmay S), add_zero] at this
    have hcost := formula_cost_nat Θ d v e Ks Kr Kc hKs hKr hKc hdn hv hc hU hform h (CS0 Θ n) hCS hfw
    have hk : envExp Θ d v u = ⌈Θ.Cenv * Dm d v⌉₊ := by unfold envExp; rw [if_pos hmay]
    rw [hk] at hcost
    have hDm0 : 0 ≤ Dm d v := mul_nonneg (lam_bounds h2).1 (Nat.cast_nonneg _)
    have hkk : ⌈Θ.Cenv * Dm d v⌉₊ ≤ kmax Θ n := by
      unfold kmax
      have : ⌈Θ.Cenv * Dm d v⌉₊ ≤ ⌈Θ.Cenv⌉₊ * n := by
        apply Nat.ceil_le.2
        push_cast
        exact mul_le_mul (Nat.le_ceil _) (Dm_le_n h2 v) hDm0 (Nat.cast_nonneg _)
      omega
    have hP := PhiN_le_PhiB Θ e Ks Kr Kc n hvn hkk (le_refl (CS0 Θ n))
    refine hcost.trans ?_
    rw [hcast]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := three_pow_le Θ.Cenv hCenv (Dm d v) hDm0 Ks
    rw [Dm_real] at h3
    have hP' : (PhiN Θ e Ks Kr Kc n v.m ⌈Θ.Cenv * Dm d v⌉₊ (CS0 Θ n) : ℝ) ≤
        (PhiB Θ e Ks Kr Kc n n (kmax Θ n) (CS0 Θ n) : ℝ) * ((3 ^ (⌈Θ.Cenv * Dm d v⌉₊ * Ks) : ℕ) : ℝ) := by
      exact_mod_cast hP
    calc _ ≤ _ := hP'
      _ ≤ (PhiB Θ e Ks Kr Kc n n (kmax Θ n) (CS0 Θ n) : ℝ) *
          (3 ^ Ks * Real.exp (Ks * Real.log 3 * Θ.Cenv * Rare.Dk n d v.m)) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = _ := by ring
  have hk : envExp Θ d v u = 0 := by unfold envExp; rw [if_neg hmay]
  by_cases hbf : ∃ S ∈ v.nbhds d u, Θ.nodeType d (v.expose u S) = .baseFallback
  · -- BASE regime
    right; right
    obtain ⟨S, hS, hb⟩ := hbf
    have hl0 : 0 < lam n d := by
      rcases (lam_bounds h2).1.lt_or_eq with hl | hl
      · exact hl
      · exfalso
        have hcb := bf_cond Θ hb
        have hD0 : Dm d (v.expose u S) = 0 := by unfold Dm; rw [← hl, zero_mul]
        rw [hD0, m_expose hu] at hcb
        have h1m : 1 ≤ v.m - 1 := by omega
        have h1 : (1 : ℚ) ≤ ((v.m - 1 : ℕ) : ℚ) := by exact_mod_cast h1m
        have hC2 : (1 : ℚ) ≤ Θ.Cstar ^ 2 := by
          rw [sq]; exact one_le_mul_of_one_le_of_one_le hC1 hC1
        have h3 : (1 : ℚ) * 1 ≤ Θ.Cstar ^ 2 * ((v.m - 1 : ℕ) : ℚ) := mul_le_mul hC2 h1 zero_le_one (by positivity)
        have h4 : Θ.Cstar ^ 2 * ((v.m - 1 : ℕ) : ℚ) ≤ 0 := by simpa using hcb
        linarith
    have hη1 : Θ.ηZ ≤ 1 := by have := hD.ηT_le; linarith
    have hSc : S ⊆ v.cands d u := (Finset.mem_powersetCard.1 hS).1
    have hnear := near_of_fallback_child Θ h2 hform hu hSc hm3 hl0 hD.ε_pos hD.K_ge hD.ηZ_pos.le hη1 (Or.inr hb)
    refine ⟨hnear, bf_child_regime Θ h2 hu hb, ?_⟩
    have hCS : ∀ S ∈ v.nbhds d u, Θ.coinSize d (v.expose u S) ≤ CS0 Θ n + 8 ^ v.m * (v.m + 1) ^ 4 := fun S _ => by
      have := coinSize_le Θ (d := d) hu S
      split_ifs at this <;> omega
    have hcost := formula_cost_nat Θ d v e Ks Kr Kc hKs hKr hKc hdn hv hc hU hform h _ hCS (hfw.trans (Nat.le_add_right _ _))
    rw [hk] at hcost
    have hP := PhiN_le_PhiB Θ e Ks Kr Kc n hvn (le_refl 0) (le_refl (CS0 Θ n + 8 ^ v.m * (v.m + 1) ^ 4))
    have ht1 : 1 ≤ 8 ^ v.m := Nat.one_le_pow _ _ (by norm_num)
    have hsc := PhiB_scale Θ e Ks Kr Kc n n 0 (CS := CS0 Θ n + 8 ^ v.m * (v.m + 1) ^ 4) (CS' := CS0 Θ n + (n + 1) ^ 4)
      ht1 (by
        have h4 : (v.m + 1) ^ 4 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        have := Nat.mul_le_mul_left (8 ^ v.m) h4
        nlinarith)
    simp only [zero_mul, pow_zero, mul_one] at hP
    refine hcost.trans ?_
    rw [hcast]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (8 : ℝ) ^ ((e + 1) * v.m) = (((8 ^ v.m) ^ (e + 1) : ℕ) : ℝ) := by
      push_cast; rw [← pow_mul, mul_comm]
    rw [this]
    exact_mod_cast hP.trans hsc
  · -- cheap
    left
    push Not at hbf
    have hCS : ∀ S ∈ v.nbhds d u, Θ.coinSize d (v.expose u S) ≤ CS0 Θ n := fun S hS => by
      have := coinSize_le Θ (d := d) hu S
      rwa [if_neg (hbf S hS), add_zero] at this
    have hcost := formula_cost_nat Θ d v e Ks Kr Kc hKs hKr hKc hdn hv hc hU hform h _ hCS hfw
    rw [hk] at hcost
    have hP := PhiN_le_PhiB Θ e Ks Kr Kc n hvn (le_refl 0) (le_refl (CS0 Θ n))
    simp only [zero_mul, pow_zero, mul_one] at hP
    exact hcost.trans (by exact_mod_cast hP)

/-! ### The per-node bound -/

/-- The standing hypotheses of V.5: design constants, `C* ≥ 1`, `C_env ≥ 0`, the cost constants of the factories,
FB-SUCC′(a) with `C_D = 4K C*`, and `m₁` above FB-SUCC′(a)'s threshold and the II.1 threshold `X ≤ 6B m^{1/8}`. -/
structure Setting (Θ : FullParams) (e Ks Kr Kc : ℕ) (CF : ℝ) (m₀F : ℕ) : Prop where
  hD : Design Θ.ε Θ.K Θ.ηZ Θ.δZ Θ.B
  hC1 : 1 ≤ Θ.Cstar
  hCenv : 0 ≤ Θ.Cenv
  hKs : ∀ {ι : Type} (q : Rand ι) (coinFor : ι → Rand Bool) (Bt ε : ℚ) (c : ℝ≥0∞),
    q.mass = 1 → (∀ i, (coinFor i).mass = 1) → 2 ≤ Bt → 0 < ε → ε < 1 →
    ENNReal.ofReal Bt * (Rand.bind q coinFor).dist true ≤ ENNReal.ofReal (1 - ε) →
    (∀ i, q.dist i ≠ 0 → (coinFor i).cost e ≤ c) →
      (sarbfStep q coinFor Bt ε).cost e ≤
        Ks * (ENNReal.ofReal (Bt / ε) * ((Rand.bitSize Bt + Rand.bitSize ε : ℕ) : ℝ≥0∞)) ^ Ks * (q.cost e + c + 1)
  hKr : ∀ (x : ℝ) (c : ℕ), (Rand.realCoin x c).cost e ≤ (Kr * (c + 1) ^ (e + 1) : ℕ)
  hKc : ∀ {α : Type} [DecidableEq α] (l : List α) (x : α → ℝ) (k c : ℕ),
    (Rand.condBernoulli l x k c).cost e ≤ (Kc * (l.length + 1) * (c + 1) ^ (e + 1) : ℕ)
  hFS : ∀ (n : ℕ) (D : DegSeq n), D.graphs.Nonempty → m₀F ≤ D.R.card → 1 ≤ D.avgDeg →
    (D.maxDeg : ℝ) ≤ 4 * Θ.K / (Θ.ε / 4) * D.avgDeg → (Θ.ε : ℝ) / 4 / (2 * (4 * Θ.K)) * D.M * D.avgDeg ≤ D.M2 →
      D.avgDeg ^ 2 ≤ (4 * Θ.K * Θ.Cstar) ^ 2 * D.R.card → Real.exp (-(CF * D.avgDeg)) ≤ D.cFB * D.graphs.card
  hmF : m₀F ≤ Θ.m₁
  hmX : ((2 / (Θ.ηZ : ℝ) + 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε + 1) / (6 * Θ.B)) ^ 8 ≤ Θ.m₁

/-- The polynomial part of the per-node bound. -/
def Pn (Θ : FullParams) (e Ks Kr Kc n : ℕ) : ℕ :=
  baseCostN e n (Θ.m0 n) + FBpoly e n + PhiB Θ e Ks Kr Kc n n 0 (CS0 Θ n)

/-- The polynomial factor of the near-node part. -/
def Qn (Θ : FullParams) (e Ks Kr Kc n : ℕ) : ℕ :=
  PhiB Θ e Ks Kr Kc n n (kmax Θ n) (CS0 Θ n) * 3 ^ Ks + PhiB Θ e Ks Kr Kc n n 0 (CS0 Θ n + (n + 1) ^ 4) +
    FBpoly e n + QbaseN e n

/-- The FB-regime rate `κ = K_s log 3 C_env + C_FB⁺ 4K`. -/
noncomputable def kap (Θ : FullParams) (Ks : ℕ) (CF : ℝ) : ℝ := Ks * Real.log 3 * Θ.Cenv + max CF 0 * (4 * Θ.K)

open Classical in
/-- The indicator of a proposition. -/
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num

theorem ind_of (p : Prop) (h : p) : ind p = 1 := by unfold ind; rw [if_pos h]

theorem E_ge_fb {κ κ' Cs D : ℝ} {e ℓ : ℕ} (hκ : κ' ≤ κ) (hD0 : 0 ≤ D) (h : D ≤ Cs * Real.sqrt ℓ + 1) :
    Real.exp (κ' * D) ≤ PathSum.E κ Cs e D ℓ := by
  unfold PathSum.E
  rw [if_pos h]
  have : 0 ≤ (if Cs ^ 2 * ((ℓ - 1 : ℕ) : ℝ) ≤ D ^ 2 then (8 : ℝ) ^ ((e + 1) * ℓ) else 0) := by
    split_ifs <;> positivity
  have : Real.exp (κ' * D) ≤ Real.exp (κ * D) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hκ hD0)
  linarith

theorem E_ge_base {κ Cs D : ℝ} {e ℓ : ℕ} (h : Cs ^ 2 * ((ℓ - 1 : ℕ) : ℝ) ≤ D ^ 2) :
    (8 : ℝ) ^ ((e + 1) * ℓ) ≤ PathSum.E κ Cs e D ℓ := by
  unfold PathSum.E
  rw [if_pos h]
  have : 0 ≤ (if D ≤ Cs * Real.sqrt ℓ + 1 then Real.exp (κ * D) else 0) := by split_ifs <;> positivity
  linarith

theorem parent_info (Θ : FullParams) {d : ℕ} {w c : RegNode n} (hc : c ∈ (Θ.tree n d).children w) :
    ∃ h : w.residual.Nonempty, ∃ S ∈ w.nbhds d (exposed (Θ.rule d) w h), c = w.expose (exposed (Θ.rule d) w h) S := by
  have hc' : c ∈ RegNode.children d (Θ.rule d) w := hc
  unfold RegNode.children at hc'
  split_ifs at hc' with hne
  · obtain ⟨S, hS, rfl⟩ := mem_image.1 hc'
    exact ⟨hne, S, hS, rfl⟩
  · simp at hc'

theorem lam_pos {d : ℕ} (h2 : 2 * d ≤ n - 1) (hd : 0 < d) : 0 < lam n d := by
  unfold lam
  have : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < n - 1 by omega)
  positivity

/-- A fallback node is the child of a near formula node on the path of `G`, at stage `m + 1`. -/
theorem fallback_parent (Θ : FullParams) (hD : Design Θ.ε Θ.K Θ.ηZ Θ.δZ Θ.B) {d : ℕ} (h2 : 2 * d ≤ n - 1)
    {v : RegNode n} (hvis : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v)
    {G : Fin n → Fin n → Bool} (hG : G ∈ v.completions d) :
    (Θ.nodeType d v = .fbFallback ∨ Θ.nodeType d v = .baseFallback) → 0 < d →
      ∃ w, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) w ∧ (Θ.nodeType d w).isFormula = true ∧
        ∃ h : w.residual.Nonempty, ∃ S ∈ w.nbhds d (exposed (Θ.rule d) w h),
          v = w.expose (exposed (Θ.rule d) w h) S ∧ w.m = v.m + 1 ∧ NearAt Θ n d G (v.m + 1) := by
    intro hfb hd
    cases hvis with
    | root =>
      obtain ⟨h1, h2'⟩ := root_not_fallback Θ h2 hd (by have := hD.ε_le; linarith) (by have := hD.K_ge; linarith)
        hD.ηZ_pos.le hD.δZ_pos
      rcases hfb with h | h
      · exact absurd h h1
      · exact absurd h h2'
    | @child w _ hw hterm hc =>
      have hfw := Θ.isFormula_of_not_terminal hterm
      obtain ⟨h, S, hS, rfl⟩ := parent_info Θ hc
      have hu := exposed_mem (Θ.rule d) w h
      obtain ⟨hm0, -⟩ := Rare.formula_facts Θ d hfw
      have hm3 : 3 ≤ w.m := lt_of_le_of_lt (le_trans (by omega) (le_max_right _ _)) hm0
      have hwm : w.m = (w.expose (exposed (Θ.rule d) w h) S).m + 1 := by rw [m_expose hu]; omega
      have hη1 : Θ.ηZ ≤ 1 := by have := hD.ηT_le; linarith
      have hSc : S ⊆ w.cands d (exposed (Θ.rule d) w h) := (Finset.mem_powersetCard.1 hS).1
      have hnear := near_of_fallback_child Θ h2 hfw hu hSc hm3 (lam_pos h2 hd) hD.ε_pos hD.K_ge hD.ηZ_pos.le hη1 hfb
      have hGw : G ∈ w.completions d := Rare.completions_child_subset Θ d hc hG
      exact ⟨w, hw, hfw, h, S, hS, rfl, hwm, w, ⟨hw, hGw⟩, hwm, hnear⟩

/-- **The per-node bound (V.5).** Every node on the path of `G` at stage `m` costs at most
`P(n) + Q(n) (E(m) [near at m] + E(m + 1) [near at m + 1])`. -/
theorem node_bound (Θ : FullParams) (e Ks Kr Kc : ℕ) (CF : ℝ) (m₀F : ℕ) (hS : Setting Θ e Ks Kr Kc CF m₀F)
    {d : ℕ} (h2 : 2 * d ≤ n - 1)
    (hEx : ∀ v, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → Θ.ExactConds n d v)
    {v : RegNode n} (hvis : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v)
    {G : Fin n → Fin n → Bool} (hG : G ∈ v.completions d) :
    nodeCost Θ e n d v ≤ ENNReal.ofReal ((Pn Θ e Ks Kr Kc n : ℝ) + (Qn Θ e Ks Kr Kc n : ℝ) *
      (PathSum.E (kap Θ Ks CF) Θ.Cstar e (Rare.Dk n d v.m) v.m * ind (NearAt Θ n d G v.m) +
        PathSum.E (kap Θ Ks CF) Θ.Cstar e (Rare.Dk n d (v.m + 1)) (v.m + 1) * ind (NearAt Θ n d G (v.m + 1)))) := by
  classical
  obtain ⟨hD, hC1, hCenv, hKs, hKr, hKc, hFS, hmF, hmX⟩ := hS
  have hdn : d ≤ n := by omega
  have hne : (v.completions d).Nonempty := ⟨G, hG⟩
  have hcons : v.Consistent d := Θ.visitable_consistent d hvis
  set κ := kap Θ Ks CF with hκ
  set E1 := PathSum.E κ Θ.Cstar e (Rare.Dk n d v.m) v.m with hE1
  set E2 := PathSum.E κ Θ.Cstar e (Rare.Dk n d (v.m + 1)) (v.m + 1) with hE2
  set P := (Pn Θ e Ks Kr Kc n : ℝ) with hP
  set Q := (Qn Θ e Ks Kr Kc n : ℝ) with hQ
  have hE10 : 0 ≤ E1 := PathSum.E_nonneg _ _ _ _ _
  have hE20 : 0 ≤ E2 := PathSum.E_nonneg _ _ _ _ _
  have hQ0 : 0 ≤ Q := Nat.cast_nonneg _
  have hi1 := ind_nonneg (NearAt Θ n d G v.m)
  have hi2 := ind_nonneg (NearAt Θ n d G (v.m + 1))
  have hR0 : 0 ≤ Q * (E1 * ind (NearAt Θ n d G v.m) + E2 * ind (NearAt Θ n d G (v.m + 1))) := by positivity
  -- the right side dominates `P`, and `Q E_ℓ` at a near stage `ℓ`
  have hRP : ∀ x : ℕ, x ≤ Pn Θ e Ks Kr Kc n → (x : ℝ≥0∞) ≤ ENNReal.ofReal (P + Q * (E1 * ind (NearAt Θ n d G v.m) +
      E2 * ind (NearAt Θ n d G (v.m + 1)))) := fun x hx => by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (x : ℝ) ≤ P := by rw [hP]; exact_mod_cast hx
    linarith
  have hR1 : NearAt Θ n d G v.m → ∀ y : ℝ, y ≤ Q * E1 → ENNReal.ofReal y ≤ ENNReal.ofReal (P + Q *
      (E1 * ind (NearAt Θ n d G v.m) + E2 * ind (NearAt Θ n d G (v.m + 1)))) := fun hn y hy => by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ind_of _ hn]
    have : 0 ≤ P := Nat.cast_nonneg _
    have : 0 ≤ Q * (E2 * ind (NearAt Θ n d G (v.m + 1))) := by positivity
    nlinarith
  have hR2 : NearAt Θ n d G (v.m + 1) → ∀ y : ℝ, y ≤ Q * E2 → ENNReal.ofReal y ≤ ENNReal.ofReal (P + Q *
      (E1 * ind (NearAt Θ n d G v.m) + E2 * ind (NearAt Θ n d G (v.m + 1)))) := fun hn y hy => by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ind_of _ hn]
    have : 0 ≤ P := Nat.cast_nonneg _
    have : 0 ≤ Q * (E1 * ind (NearAt Θ n d G v.m)) := by positivity
    nlinarith
  have hPQ : Pn Θ e Ks Kr Kc n = baseCostN e n (Θ.m0 n) + FBpoly e n + PhiB Θ e Ks Kr Kc n n 0 (CS0 Θ n) := rfl
  have hQn : Qn Θ e Ks Kr Kc n = PhiB Θ e Ks Kr Kc n n (kmax Θ n) (CS0 Θ n) * 3 ^ Ks +
      PhiB Θ e Ks Kr Kc n n 0 (CS0 Θ n + (n + 1) ^ 4) + FBpoly e n + QbaseN e n := rfl
  have hκ1 : (Ks : ℝ) * Real.log 3 * Θ.Cenv ≤ κ := by
    rw [hκ, kap]
    have : 0 ≤ max CF 0 * (4 * (Θ.K : ℝ)) := mul_nonneg (le_max_right _ _) (by
      have : (2 : ℝ) ≤ Θ.K := by exact_mod_cast hD.K_ge
      linarith)
    linarith
  have hκ2 : max CF 0 * (4 * (Θ.K : ℝ)) ≤ κ := by
    rw [hκ, kap]
    have : 0 ≤ (Ks : ℝ) * Real.log 3 * Θ.Cenv :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) (by exact_mod_cast hCenv)
    linarith
  have hfall := fallback_parent Θ hD h2 hvis hG
  unfold nodeCost
  have hterm : (Θ.programs n d).isTerminal v = !(Θ.nodeType d v).isFormula := rfl
  rcases hT : Θ.nodeType d v with _ | _ | _ | _ | _ | _
  · -- base
    rw [if_pos (by rw [hterm, hT]; rfl)]
    refine (base_cost Θ d v e hT hne).trans (hRP _ (by rw [hPQ]; omega))
  · -- baseFallback
    rw [if_pos (by rw [hterm, hT]; rfl)]
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with hd | hd
      · exfalso
        have hcb := bf_cond Θ hT
        have hm0 : Θ.m0 n < v.m := by
          by_contra hle; push Not at hle
          unfold nodeType at hT; rw [if_pos hle] at hT; exact absurd hT (by simp)
        have hD0 : Dm d v = 0 := by unfold Dm lam; rw [hd]; simp
        rw [hD0] at hcb
        have h1 : (1 : ℚ) ≤ (v.m : ℚ) := by exact_mod_cast (show 1 ≤ v.m by omega)
        have hC2 : (1 : ℚ) ≤ Θ.Cstar ^ 2 := by rw [sq]; exact one_le_mul_of_one_le_of_one_le hC1 hC1
        have h3 : (1 : ℚ) * 1 ≤ Θ.Cstar ^ 2 * (v.m : ℚ) := mul_le_mul hC2 h1 zero_le_one (by positivity)
        have h4 : Θ.Cstar ^ 2 * (v.m : ℚ) ≤ 0 := by simpa using hcb
        linarith
      · exact hd
    obtain ⟨w, hw, hfw, h, S, hS, hveq, hwm, hnear⟩ := hfall (Or.inr hT) hd
    have hc := bf_cost Θ d v e hT hne
    have hEge : (8 : ℝ) ^ ((e + 1) * (v.m + 1)) ≤ E2 := E_ge_base (bf_regime Θ h2 hT)
    refine hc.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine hR2 hnear _ ?_
    have hq : (QbaseN e n : ℝ) ≤ Q := by rw [hQ]; exact_mod_cast (by rw [hQn]; omega)
    exact mul_le_mul hq hEge (by positivity) hQ0
  · -- fbFallback
    rw [if_pos (by rw [hterm, hT]; rfl)]
    by_cases hd1 : d ≤ 1
    · exact (fb_cost_small Θ hdn hd1 v e hT hcons hne).trans (hRP _ (by rw [hPQ]; omega))
    have hd : 0 < d := by omega
    obtain ⟨w, hw, hfw, h, S, hS, hveq, hwm, hnear⟩ := hfall (Or.inl hT) hd
    obtain ⟨hm0, -⟩ := Rare.formula_facts Θ d hfw
    have hm1 : Θ.m₁ ≤ Θ.m0 n := le_max_left _ _
    have hm3 : 3 ≤ w.m := lt_of_le_of_lt (le_trans (by omega) (le_max_right _ _)) hm0
    have hε : (0 : ℝ) < Θ.ε := by exact_mod_cast hD.ε_pos
    have hη : (0 : ℝ) < Θ.ηZ := by exact_mod_cast hD.ηZ_pos
    have hK : (2 : ℝ) ≤ Θ.K := by exact_mod_cast hD.K_ge
    have hB : (0 : ℝ) < Θ.B := by exact_mod_cast hD.B_pos
    have hX : 2 / (Θ.ηZ : ℝ) + 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε + 1 ≤ 6 * (Θ.B : ℝ) * (w.m : ℝ) ^ ((1 : ℝ) / 8) :=
      ExactDesign.rpow_eighth_ge (by positivity) hB (hmX.trans (by exact_mod_cast (show Θ.m₁ ≤ w.m by omega)))
    have hm₀ : m₀F ≤ (w.expose (exposed (Θ.rule d) w h) S).m := by rw [← hveq]; omega
    have hc := fb_child_cost Θ hD h2 hfw hm3 hX h hS (hveq ▸ hT) (hveq ▸ hcons) (hveq ▸ hne) CF m₀F (hFS n) hm₀ e
    rw [← hveq, hwm] at hc
    have hEge : Real.exp (max CF 0 * (4 * Θ.K) * Rare.Dk n d (v.m + 1)) ≤ E2 :=
      E_ge_fb hκ2 (Dk_nonneg h2 _) (fb_regime Θ h2 (by linarith) hT)
    refine hc.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine hR2 hnear _ ?_
    have hq : (FBpoly e n : ℝ) ≤ Q := by rw [hQ]; exact_mod_cast (by rw [hQn]; omega)
    exact mul_le_mul hq hEge (by positivity) hQ0
  · -- handoff
    rw [if_pos (by rw [hterm, hT]; rfl)]
    exact (handoff_cost Θ hdn v e hT).trans (hRP _ (by rw [hPQ]; omega))
  all_goals
    -- formula nodes
    rw [if_neg (by rw [hterm, hT]; simp [NodeType.isFormula])]
    have hform : (Θ.nodeType d v).isFormula = true := by rw [hT]; rfl
    rcases formula_cost_cases Θ hD h2 hC1 hCenv e Ks Kr Kc hKs hKr hKc hcons (hEx v hvis) hform hne with
      h1 | ⟨hn, hreg, hc⟩ | ⟨hn, hreg, hc⟩
    · exact h1.trans (hRP _ (by rw [hPQ]; omega))
    · have hnear : NearAt Θ n d G v.m := ⟨v, ⟨hvis, hG⟩, rfl, hn⟩
      refine hc.trans (hR1 hnear _ ?_)
      have hEge : Real.exp (Ks * Real.log 3 * Θ.Cenv * Rare.Dk n d v.m) ≤ E1 :=
        E_ge_fb hκ1 (Dk_nonneg h2 _) hreg
      have hq : (PhiB Θ e Ks Kr Kc n n (kmax Θ n) (CS0 Θ n) : ℝ) * 3 ^ Ks ≤ Q := by
        rw [hQ]
        have : PhiB Θ e Ks Kr Kc n n (kmax Θ n) (CS0 Θ n) * 3 ^ Ks ≤ Qn Θ e Ks Kr Kc n := by rw [hQn]; omega
        exact_mod_cast this
      exact mul_le_mul hq hEge (by positivity) hQ0
    · have hnear : NearAt Θ n d G v.m := ⟨v, ⟨hvis, hG⟩, rfl, hn⟩
      refine hc.trans (hR1 hnear _ ?_)
      have hEge : (8 : ℝ) ^ ((e + 1) * v.m) ≤ E1 := E_ge_base hreg
      have hq : (PhiB Θ e Ks Kr Kc n n 0 (CS0 Θ n + (n + 1) ^ 4) : ℝ) ≤ Q := by
        rw [hQ]; exact_mod_cast (by rw [hQn]; omega)
      exact mul_le_mul hq hEge (by positivity) hQ0

end NodeBound

end RegularSampling
