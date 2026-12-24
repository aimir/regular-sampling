/-
  Inflating the declared sizes of a randomized program: `inflate a p` runs `p` with every `work c s` declared on
  `s + a` bits, and every coin preceded by `work 1 a`. It has the law of `p` (`dist_inflate`), and its cost is
  between `(a + 1)^c · cost_{e−c}(p)` and `2 (a + 1)^e · cost_e(p)`.

  This is how a program accounts for live data of `a` bits around a sub-program: on the coin machine every step
  costs a polynomial in the size of the whole state, so a sub-program run next to `a` bits of other data costs
  `(a + 1)^O(1)` times its own cost. Huber's factory runs its base coins next to its phase constants and walk counter,
  whose sizes grow with the phase, and declares that by inflating the base coin (`Factory`).
-/
import RegularSampling.Prob.Calculus

namespace RegularSampling

open scoped ENNReal

namespace Rand

/-- `p` with every declared size increased by `a`, and every coin declaring `a` bits. -/
def inflate (a : ℕ) : {α : Type} → Rand α → Rand α
  | _, .pure x => .pure x
  | _, .coin => .bind (.work 1 a) fun _ => .coin
  | _, .work c s => .work c (s + a)
  | _, .bind p k => .bind (inflate a p) fun x => inflate a (k x)
  | _, .iter s f => .iter s fun t => inflate a (f t)

theorem dist_inflate (a : ℕ) : ∀ {α : Type} (p : Rand α) (b : α), (inflate a p).dist b = p.dist b
  | _, .pure x, b => rfl
  | _, .coin, b => by
    show (Rand.bind (Rand.work 1 a) fun _ => Rand.coin).dist b = Rand.coin.dist b
    rw [dist_bind, tsum_unit, dist_work, one_mul]
  | _, .work c s, b => rfl
  | _, .bind p k, b => by
    show ∑' x, (inflate a p).dist x * (inflate a (k x)).dist b = ∑' x, p.dist x * (k x).dist b
    exact tsum_congr fun x => by rw [dist_inflate a p x, dist_inflate a (k x) b]
  | _, .iter s f, b => by
    show ⨆ N, iterDistAux (fun t x => (inflate a (f t)).dist x) N s b = ⨆ N, iterDistAux (fun t x => (f t).dist x) N s b
    have : (fun t x => (inflate a (f t)).dist x) = (fun t x => (f t).dist x) := by
      funext t x; exact dist_inflate a (f t) x
    rw [this]

theorem mass_inflate (a : ℕ) {α : Type} (p : Rand α) : (inflate a p).mass = p.mass := by
  unfold mass; simp_rw [dist_inflate]

theorem iterCostAux_mul_le {σ α : Type} (D : σ → σ ⊕ α → ℝ≥0∞) (K K' : σ → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ s, K' s ≤ c * K s) : ∀ N s, iterCostAux D K' N s ≤ c * iterCostAux D K N s
  | 0, s => by simp [iterCostAux]
  | N + 1, s => by
    simp only [iterCostAux]
    rw [mul_add, ← ENNReal.tsum_mul_left]
    refine add_le_add (h s) (ENNReal.tsum_le_tsum fun x => ?_)
    rcases x with t | b
    · simp only [Sum.elim_inl]
      calc D s (.inl t) * iterCostAux D K' N t ≤ D s (.inl t) * (c * iterCostAux D K N t) := by
            gcongr; exact iterCostAux_mul_le D K K' c h N t
        _ = c * (D s (.inl t) * iterCostAux D K N t) := by ring
    · simp

theorem le_iterCostAux_mul {σ α : Type} (D : σ → σ ⊕ α → ℝ≥0∞) (K K' : σ → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ s, c * K s ≤ K' s) : ∀ N s, c * iterCostAux D K N s ≤ iterCostAux D K' N s
  | 0, s => by simp [iterCostAux]
  | N + 1, s => by
    simp only [iterCostAux]
    rw [mul_add, ← ENNReal.tsum_mul_left]
    refine add_le_add (h s) (ENNReal.tsum_le_tsum fun x => ?_)
    rcases x with t | b
    · simp only [Sum.elim_inl]
      calc c * (D s (.inl t) * iterCostAux D K N t) = D s (.inl t) * (c * iterCostAux D K N t) := by ring
        _ ≤ D s (.inl t) * iterCostAux D K' N t := by gcongr; exact le_iterCostAux_mul D K K' c h N t
    · simp

/-- **Upper bound**: inflating by `a` multiplies the cost by at most `2 (a + 1)^e`. -/
theorem cost_inflate_le (e a : ℕ) : ∀ {α : Type} (p : Rand α),
    (inflate a p).cost e ≤ 2 * (((a + 1) ^ e : ℕ) : ℝ≥0∞) * p.cost e
  | _, .pure x => by simp [inflate, cost_pure]
  | _, .coin => by
    show (Rand.bind (Rand.work 1 a) fun _ => Rand.coin).cost e ≤ _
    rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul, cost_coin, mul_one, mul_one, two_mul]
    gcongr
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  | _, .work c s => by
    show ((c * (s + a + 1) ^ e : ℕ) : ℝ≥0∞) ≤ 2 * (((a + 1) ^ e : ℕ) : ℝ≥0∞) * ((c * (s + 1) ^ e : ℕ) : ℝ≥0∞)
    have h1 : (s + a + 1) ^ e ≤ (a + 1) ^ e * (s + 1) ^ e := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith) e
    have h2 : c * (s + a + 1) ^ e ≤ 2 * (a + 1) ^ e * (c * (s + 1) ^ e) := by
      calc c * (s + a + 1) ^ e ≤ c * ((a + 1) ^ e * (s + 1) ^ e) := Nat.mul_le_mul_left c h1
        _ ≤ 2 * (c * ((a + 1) ^ e * (s + 1) ^ e)) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ = 2 * (a + 1) ^ e * (c * (s + 1) ^ e) := by ring
    exact_mod_cast h2
  | _, .bind p k => by
    show (inflate a p).cost e + ∑' x, (inflate a p).dist x * (inflate a (k x)).cost e ≤
      2 * (((a + 1) ^ e : ℕ) : ℝ≥0∞) * (p.cost e + ∑' x, p.dist x * (k x).cost e)
    rw [mul_add, ← ENNReal.tsum_mul_left]
    refine add_le_add (cost_inflate_le e a p) (ENNReal.tsum_le_tsum fun x => ?_)
    rw [dist_inflate]
    calc p.dist x * (inflate a (k x)).cost e ≤ p.dist x * (2 * (((a + 1) ^ e : ℕ) : ℝ≥0∞) * (k x).cost e) := by
          gcongr; exact cost_inflate_le e a (k x)
      _ = _ := by ring
  | _, .iter s f => by
    show ⨆ N, iterCostAux (fun t x => (inflate a (f t)).dist x) (fun t => (inflate a (f t)).cost e) N s ≤
      2 * (((a + 1) ^ e : ℕ) : ℝ≥0∞) * ⨆ N, iterCostAux (fun t x => (f t).dist x) (fun t => (f t).cost e) N s
    have hD : (fun t x => (inflate a (f t)).dist x) = (fun t x => (f t).dist x) := by
      funext t x; exact dist_inflate a (f t) x
    rw [hD, ENNReal.mul_iSup]
    exact iSup_mono fun N => iterCostAux_mul_le _ _ _ _ (fun t => cost_inflate_le e a (f t)) N s

/-- **Lower bound**: inflating by `a` pays `(a + 1)^c` times the cost at the exponent `e − c`. -/
theorem cost_inflate_ge (e c a : ℕ) (hc : c ≤ e) : ∀ {α : Type} (p : Rand α),
    (((a + 1) ^ c : ℕ) : ℝ≥0∞) * p.cost (e - c) ≤ (inflate a p).cost e
  | _, .pure x => by simp [inflate, cost_pure]
  | _, .coin => by
    show _ ≤ (Rand.bind (Rand.work 1 a) fun _ => Rand.coin).cost e
    rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul, cost_coin, mul_one, one_mul]
    refine le_trans ?_ le_self_add
    exact_mod_cast Nat.pow_le_pow_right (by omega) hc
  | _, .work c' s => by
    show (((a + 1) ^ c : ℕ) : ℝ≥0∞) * ((c' * (s + 1) ^ (e - c) : ℕ) : ℝ≥0∞) ≤ ((c' * (s + a + 1) ^ e : ℕ) : ℝ≥0∞)
    have h1 : (a + 1) ^ c * (s + 1) ^ (e - c) ≤ (s + a + 1) ^ e := by
      calc (a + 1) ^ c * (s + 1) ^ (e - c) ≤ (s + a + 1) ^ c * (s + a + 1) ^ (e - c) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
        _ = (s + a + 1) ^ e := by rw [← pow_add]; congr 1; omega
    have h2 : (a + 1) ^ c * (c' * (s + 1) ^ (e - c)) ≤ c' * (s + a + 1) ^ e := by
      calc (a + 1) ^ c * (c' * (s + 1) ^ (e - c)) = c' * ((a + 1) ^ c * (s + 1) ^ (e - c)) := by ring
        _ ≤ c' * (s + a + 1) ^ e := Nat.mul_le_mul_left c' h1
    exact_mod_cast h2
  | _, .bind p k => by
    show (((a + 1) ^ c : ℕ) : ℝ≥0∞) * (p.cost (e - c) + ∑' x, p.dist x * (k x).cost (e - c)) ≤
      (inflate a p).cost e + ∑' x, (inflate a p).dist x * (inflate a (k x)).cost e
    rw [mul_add, ← ENNReal.tsum_mul_left]
    refine add_le_add (cost_inflate_ge e c a hc p) (ENNReal.tsum_le_tsum fun x => ?_)
    rw [dist_inflate]
    calc (((a + 1) ^ c : ℕ) : ℝ≥0∞) * (p.dist x * (k x).cost (e - c)) =
          p.dist x * ((((a + 1) ^ c : ℕ) : ℝ≥0∞) * (k x).cost (e - c)) := by ring
      _ ≤ p.dist x * (inflate a (k x)).cost e := by gcongr; exact cost_inflate_ge e c a hc (k x)
  | _, .iter s f => by
    show (((a + 1) ^ c : ℕ) : ℝ≥0∞) *
        ⨆ N, iterCostAux (fun t x => (f t).dist x) (fun t => (f t).cost (e - c)) N s ≤
      ⨆ N, iterCostAux (fun t x => (inflate a (f t)).dist x) (fun t => (inflate a (f t)).cost e) N s
    have hD : (fun t x => (inflate a (f t)).dist x) = (fun t x => (f t).dist x) := by
      funext t x; exact dist_inflate a (f t) x
    rw [hD, ENNReal.mul_iSup]
    exact iSup_mono fun N => le_iterCostAux_mul _ _ _ _ (fun t => cost_inflate_ge e c a hc (f t)) N s

/-- Costs grow with the size exponent. -/
theorem cost_mono_exp {e e' : ℕ} (h : e ≤ e') : ∀ {α : Type} (p : Rand α), p.cost e ≤ p.cost e'
  | _, .pure x => le_rfl
  | _, .coin => le_rfl
  | _, .work c s => by
    show ((c * (s + 1) ^ e : ℕ) : ℝ≥0∞) ≤ ((c * (s + 1) ^ e' : ℕ) : ℝ≥0∞)
    exact_mod_cast Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) h)
  | _, .bind p k => by
    show p.cost e + ∑' x, p.dist x * (k x).cost e ≤ p.cost e' + ∑' x, p.dist x * (k x).cost e'
    exact add_le_add (cost_mono_exp h p) (ENNReal.tsum_le_tsum fun x => by gcongr; exact cost_mono_exp h (k x))
  | _, .iter s f => by
    show ⨆ N, iterCostAux (fun t x => (f t).dist x) (fun t => (f t).cost e) N s ≤
      ⨆ N, iterCostAux (fun t x => (f t).dist x) (fun t => (f t).cost e') N s
    refine iSup_mono fun N => ?_
    have := iterCostAux_mul_le (fun t x => (f t).dist x) (fun t => (f t).cost e') (fun t => (f t).cost e) 1
      (fun t => by rw [one_mul]; exact cost_mono_exp h (f t)) N s
    rwa [one_mul] at this

end Rand

end RegularSampling
