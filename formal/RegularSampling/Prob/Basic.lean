/-
  Basic exact samplers from fair coins: uniform integers and uniform elements of a finite set, rational Bernoulli
  coins, coins with a real bias (by lazy comparison with a uniform real), and the conditional-Bernoulli law of a
  k-subset. Correctness and cost theorems are skeleton leaves.
-/
import RegularSampling.Prob.Calculus

namespace RegularSampling

open scoped ENNReal

namespace Rand

/-- `k` fair coins read as a binary number in `[0, 2^k)`. -/
def bits : ℕ → Rand ℕ
  | 0 => .pure 0
  | k + 1 => .bind .coin fun b => .bind (bits k) fun r => .pure (2 * r + if b then 1 else 0)

/-- Bit size of a rational, used in work declarations and cost bounds. -/
def bitSize (q : ℚ) : ℕ := Nat.log2 q.num.natAbs + Nat.log2 q.den + 2

/-- Exact Bernoulli(q) for rational `0 ≤ q ≤ 1`, by rejection: draw a uniform integer `u < 2^k` with `2^k > den q`;
reject if `u ≥ den q`, otherwise return `u < num q`. -/
def bernoulli (q : ℚ) : Rand Bool :=
  loop (.bind (.work 1 (bitSize q)) fun _ => .bind (bits (Nat.log2 q.den + 1)) fun u =>
    .pure (if u < q.den then some (decide (u < q.num.toNat)) else none))

/-- Bernoulli(q^i): `i` independent Bernoulli(q) coins, stopping at the first tails. -/
def bernoulliPow (q : ℚ) (i : ℕ) : Rand Bool :=
  .iter i fun r => if r = 0 then .pure (.inr true) else
    .bind (bernoulli q) fun b => .pure (if b then .inl (r - 1) else .inr false)

/-- A uniform element of a finite set, by rejection on `⌊log₂ |s|⌋ + 1` bits. It never terminates if `s` is empty. -/
noncomputable def uniform {α : Type} (s : Finset α) : Rand α :=
  loop (.bind (.work 1 (Nat.log2 s.card + 1)) fun _ => .bind (bits (Nat.log2 s.card + 1)) fun u =>
    .pure (if h : u < s.card then some (s.equivFin.symm ⟨u, h⟩).1 else none))

/-- Bernoulli(x) for a real `0 ≤ x ≤ 1`: compare a uniform real, one fair bit at a time, with the binary expansion of
`x`. At bit `k` it declares `work c (c + k)`, the cost of approximating `x` to `k` bits when `c` measures the size of
the computation that defines `x`. -/
noncomputable def realCoin (x : ℝ) (c : ℕ) : Rand Bool :=
  if x ≤ 0 then .pure false else if 1 ≤ x then .pure true else
  .iter (0 : ℕ) fun k => .bind (.work c (c + k)) fun _ => .bind .coin fun b =>
    let xb : Bool := decide (⌊x * 2 ^ (k + 1)⌋ % 2 = 1)
    .pure (if b = xb then .inl (k + 1) else .inr (!b && xb))

/-- The conditional-Bernoulli law: a `k`-subset `S` of the list `l` (without repetitions) with probability
`Π_{j ∈ S} x j / e_k(x|l)`, for positive weights `x`. Elements are decided in order: the head is included with
probability `x(head) · e_{k−1}(tail) / e_k(list)` (by `realCoin` with size parameter `c`). -/
noncomputable def condBernoulli {α : Type} [DecidableEq α] (l : List α) (x : α → ℝ) (k : ℕ) (c : ℕ) :
    Rand (Finset α) :=
  .iter (l, k, (∅ : Finset α)) fun ⟨l, k, S⟩ => match l with
    | [] => .pure (.inr S)
    | a :: rest =>
      .bind (realCoin (x a * ((rest.map x : Multiset ℝ).esymm (k - 1)) / ((a :: rest).map x : Multiset ℝ).esymm k)
        c) fun b =>
        .pure (.inl (if b ∧ 0 < k then (rest, k - 1, insert a S) else (rest, k, S)))

/-! ### Lemmas -/

theorem tsum_bool (f : Bool → ℝ≥0∞) : ∑' b, f b = f false + f true := by
  rw [tsum_fintype]; simp [add_comm]

theorem two_inv_mul_pow_inv (k : ℕ) : (2 : ℝ≥0∞)⁻¹ * (2 ^ k)⁻¹ = (2 ^ (k + 1))⁻¹ := by
  rw [pow_succ, ENNReal.mul_inv (by simp) (by simp), mul_comm]

/-- `bits k` is uniform on `[0, 2^k)`. -/
theorem bits_dist : ∀ (k u : ℕ), (bits k).dist u = if u < 2 ^ k then (2 ^ k : ℝ≥0∞)⁻¹ else 0
  | 0, u => by
    classical
    rw [bits, dist_pure]; rcases u with _ | u <;> simp
  | k + 1, u => by
    classical
    have key : ∀ c : ℕ, c < 2 → ∑' r, (bits k).dist r * (pure (2 * r + c) : Rand ℕ).dist u =
        if u % 2 = c ∧ u < 2 ^ (k + 1) then (2 ^ k : ℝ≥0∞)⁻¹ else 0 := by
      intro c hc
      by_cases h : u % 2 = c
      · rw [tsum_eq_single (u / 2)]
        · rw [dist_pure, bits_dist k (u / 2)]
          have h1 : 2 * (u / 2) + c = u := by omega
          have h2 : u / 2 < 2 ^ k ↔ u < 2 ^ (k + 1) := by rw [pow_succ]; omega
          by_cases h3 : u < 2 ^ (k + 1) <;> simp [h1, h, h3, h2]
        · intro r hr; rw [dist_pure]; simp only [mul_ite, mul_one, mul_zero]; split_ifs with h' <;> first | rfl | omega
      · rw [tsum_eq_zero_iff.2 fun r => ?_]
        · simp [h]
        · rw [dist_pure]; simp only [mul_ite, mul_one, mul_zero]; split_ifs with h' <;> first | rfl | omega
    rw [bits, dist_bind, tsum_bool]
    simp only [dist_coin, dist_bind, Bool.false_eq_true, ite_false, ite_true]
    rw [key 0 (by norm_num), key 1 (by norm_num), ← mul_add]
    rcases Nat.mod_two_eq_zero_or_one u with h | h <;> by_cases hu : u < 2 ^ (k + 1) <;>
      simp [h, hu, two_inv_mul_pow_inv]

theorem bits_cost (e : ℕ) : ∀ k, (bits k).cost e = k
  | 0 => by rw [bits, cost_pure]; simp
  | k + 1 => by
    rw [bits, cost_bind, cost_coin, tsum_bool]
    simp only [dist_coin, cost_bind, bits_cost e k, cost_pure, mul_zero, tsum_zero, add_zero]
    rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    push_cast; rw [add_comm]

theorem dist_bind_work {β : Type} (c s : ℕ) (k : Unit → Rand β) (b : β) :
    (bind (work c s) k).dist b = (k ()).dist b := by
  rw [dist_bind, tsum_unit, dist_work, one_mul]

theorem cost_bind_work {β : Type} (e c s : ℕ) (k : Unit → Rand β) :
    (bind (work c s) k).cost e = (c * (s + 1) ^ e : ℕ) + (k ()).cost e := by
  rw [cost_bind, tsum_unit, dist_work, one_mul, cost_work]

/-- `L` bits mapped by `g`: the law counts preimages. -/
theorem dist_bits_map {β : Type} [DecidableEq β] (L : ℕ) (g : ℕ → β) (y : β) :
    (bind (bits L) fun u => pure (g u)).dist y =
      (((Finset.range (2 ^ L)).filter fun u => g u = y).card : ℝ≥0∞) * (2 ^ L : ℝ≥0∞)⁻¹ := by
  rw [dist_bind, tsum_eq_sum (s := Finset.range (2 ^ L))]
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [bits_dist, dist_pure]; simp only [Finset.mem_range.1 hu, ↓reduceIte]
    split_ifs <;> simp [mul_comm]
  · intro u hu
    rw [bits_dist]; simp [show ¬ u < 2 ^ L by simpa using hu]

theorem cost_bits_map {β : Type} (e L : ℕ) (g : ℕ → β) : (bind (bits L) fun u => pure (g u)).cost e = L := by
  rw [cost_bind, bits_cost]; simp [cost_pure]

/-- `1 − (N − c)/N = c/N` for `c ≤ N`, `N > 0`. -/
theorem one_sub_natdiv (c N : ℕ) (hc : c ≤ N) (hN : 0 < N) :
    1 - ((N - c : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ = (c : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
  have hN' : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  have hNt : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  rw [ENNReal.sub_eq_of_eq_add_rev]
  · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.inv_ne_top.2 hN')
  · rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hc, ENNReal.mul_inv_cancel hN' hNt]

/-- The law of a rejection loop whose body draws `L` bits and maps them by `g`, when `g` has exactly
`c` non-`none` values among `[0, 2^L)`, `c > 0`: the loop returns `y` with probability `#(g⁻¹(some y)) / c`. -/
theorem dist_loop_bits {β : Type} [DecidableEq β] (w L : ℕ) (g : ℕ → Option β) (c : ℕ) (hc0 : 0 < c)
    (hcN : c ≤ 2 ^ L) (hnone : ((Finset.range (2 ^ L)).filter fun u => g u = none).card = 2 ^ L - c) (y : β) :
    (loop (bind (work 1 w) fun _ => bind (bits L) fun u => pure (g u))).dist y =
      (((Finset.range (2 ^ L)).filter fun u => g u = some y).card : ℝ≥0∞) * (c : ℝ≥0∞)⁻¹ := by
  rw [dist_loop, dist_bind_work, dist_bind_work, dist_bits_map, dist_bits_map, hnone]
  have hN : (0 : ℕ) < 2 ^ L := by positivity
  rw [show ((2 : ℝ≥0∞) ^ L) = ((2 ^ L : ℕ) : ℝ≥0∞) by push_cast; rfl, one_sub_natdiv c (2 ^ L) hcN hN]
  have hc' : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc0.ne'
  have hN' : ((2 ^ L : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  rw [ENNReal.mul_inv (Or.inl hc') (Or.inl (ENNReal.natCast_ne_top c)), inv_inv, mul_assoc,
    ← mul_assoc _ _ ((2 ^ L : ℕ) : ℝ≥0∞), mul_comm _ (c : ℝ≥0∞)⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel hN' (ENNReal.natCast_ne_top _), mul_one]



theorem card_range_filter_lt (N c : ℕ) (h : c ≤ N) : ((Finset.range N).filter fun u => u < c).card = c := by
  rw [show (Finset.range N).filter (fun u => u < c) = Finset.range c by ext u; simp; omega]; simp

theorem card_range_filter_not_lt (N c : ℕ) : ((Finset.range N).filter fun u => ¬ u < c).card = N - c := by
  rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  by_cases h : c ≤ N
  · rw [card_range_filter_lt N c h]; simp
  · rw [show (Finset.range N).filter (fun u => u < c) = Finset.range N by ext u; simp; omega]; simp; omega

theorem uniform_dist {α : Type} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) (a : α) :
    (uniform s).dist a = if a ∈ s then ((s.card : ℝ≥0∞))⁻¹ else 0 := by
  have hc0 : 0 < s.card := Finset.card_pos.2 hs
  have hcN : s.card ≤ 2 ^ (Nat.log2 s.card + 1) := Nat.lt_log2_self.le
  rw [uniform, dist_loop_bits _ _ _ s.card hc0 hcN]
  · split_ifs with ha
    · rw [show ((Finset.range (2 ^ (Nat.log2 s.card + 1))).filter fun u =>
          (if h : u < s.card then some (s.equivFin.symm ⟨u, h⟩).1 else none) = some a) =
          {(s.equivFin ⟨a, ha⟩).1} by
        ext u
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨-, hu⟩
          split_ifs at hu with h
          · simp only [Option.some.injEq] at hu
            have h2 : s.equivFin.symm ⟨u, h⟩ = ⟨a, ha⟩ := Subtype.ext hu
            rw [Equiv.symm_apply_eq] at h2
            exact congrArg Fin.val h2
        · rintro rfl
          refine ⟨((s.equivFin ⟨a, ha⟩).2).trans_le hcN, ?_⟩
          simp only [(s.equivFin ⟨a, ha⟩).2, ↓reduceDIte]
          simp]
      simp
    · rw [Finset.card_eq_zero.2, Nat.cast_zero, zero_mul]
      refine Finset.filter_false_of_mem fun u _ hu => ?_
      split_ifs at hu with h
      · simp only [Option.some.injEq] at hu
        exact ha (hu ▸ (s.equivFin.symm ⟨u, h⟩).2)
  · rw [← card_range_filter_not_lt]
    congr 1; ext u; simp

/-- Cost of a rejection loop on `L` bits accepting `c ≥ 2^L / 2` values: at most two rounds. -/
theorem cost_loop_bits_le {β : Type} (e w L : ℕ) (g : ℕ → Option β) (c : ℕ) (hc0 : 0 < c)
    (hcN : c ≤ 2 ^ L) (hN2 : 2 ^ L ≤ 2 * c)
    (hnone : ((Finset.range (2 ^ L)).filter fun u => g u = none).card = 2 ^ L - c) :
    (loop (bind (work 1 w) fun _ => bind (bits L) fun u => pure (g u))).cost e ≤
      ((2 * ((w + 1) ^ e + L) : ℕ) : ℝ≥0∞) := by
  classical
  rw [cost_loop, cost_bind_work, cost_bits_map, dist_bind_work, dist_bits_map, hnone]
  have hN : (0 : ℕ) < 2 ^ L := by positivity
  rw [show ((2 : ℝ≥0∞) ^ L) = ((2 ^ L : ℕ) : ℝ≥0∞) by push_cast; rfl, one_sub_natdiv c (2 ^ L) hcN hN]
  have hc' : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc0.ne'
  rw [ENNReal.mul_inv (Or.inl hc') (Or.inl (ENNReal.natCast_ne_top c)), inv_inv]
  have h2 : (c : ℝ≥0∞)⁻¹ * ((2 ^ L : ℕ) : ℝ≥0∞) ≤ 2 := by
    calc (c : ℝ≥0∞)⁻¹ * ((2 ^ L : ℕ) : ℝ≥0∞) ≤ (c : ℝ≥0∞)⁻¹ * ((2 * c : ℕ) : ℝ≥0∞) := by
          gcongr
      _ = 2 := by
          push_cast
          rw [mul_comm (2 : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel hc' (ENNReal.natCast_ne_top c), one_mul]
  calc (((1 * (w + 1) ^ e : ℕ) : ℝ≥0∞) + (L : ℝ≥0∞)) * ((c : ℝ≥0∞)⁻¹ * ((2 ^ L : ℕ) : ℝ≥0∞))
      ≤ (((1 * (w + 1) ^ e : ℕ) : ℝ≥0∞) + (L : ℝ≥0∞)) * 2 := by gcongr
    _ = ((2 * ((w + 1) ^ e + L) : ℕ) : ℝ≥0∞) := by push_cast; ring

theorem uniform_cost {α : Type} (e : ℕ) (s : Finset α) (hs : s.Nonempty) :
    (uniform s).cost e ≤ 4 * ((Nat.log2 s.card + 2) ^ (e + 1) : ℕ) := by
  have hc0 : 0 < s.card := Finset.card_pos.2 hs
  have hcN : s.card ≤ 2 ^ (Nat.log2 s.card + 1) := Nat.lt_log2_self.le
  have hN2 : 2 ^ (Nat.log2 s.card + 1) ≤ 2 * s.card := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left 2 (Nat.log2_self_le hc0.ne')
  refine (cost_loop_bits_le e _ _ _ s.card hc0 hcN hN2 ?_).trans ?_
  · rw [← card_range_filter_not_lt]; congr 1; ext u; simp
  · have : 2 * ((Nat.log2 s.card + 1 + 1) ^ e + (Nat.log2 s.card + 1)) ≤ 4 * (Nat.log2 s.card + 2) ^ (e + 1) := by
      have h1 : (Nat.log2 s.card + 2) ^ e ≤ (Nat.log2 s.card + 2) ^ (e + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : Nat.log2 s.card + 1 ≤ (Nat.log2 s.card + 2) ^ (e + 1) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) _)
      have : Nat.log2 s.card + 1 + 1 = Nat.log2 s.card + 2 := rfl
      rw [this]; omega
    exact_mod_cast this

theorem rat_eq_toNat_div (q : ℚ) (h0 : 0 ≤ q) : (q : ℝ) = (q.num.toNat : ℝ) / (q.den : ℝ) := by
  have hn : (0 : ℤ) ≤ q.num := Rat.num_nonneg.2 h0
  rw [show ((q.num.toNat : ℕ) : ℝ) = ((q.num : ℤ) : ℝ) by exact_mod_cast Int.toNat_of_nonneg hn]
  exact_mod_cast (Rat.num_div_den q).symm

theorem ofReal_natdiv (a b : ℕ) (hb : 0 < b) :
    ENNReal.ofReal ((a : ℝ) / (b : ℝ)) = (a : ℝ≥0∞) * (b : ℝ≥0∞)⁻¹ := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hb), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    div_eq_mul_inv]

theorem bernoulli_dist (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (b : Bool) :
    (bernoulli q).dist b = ENNReal.ofReal (if b then (q : ℝ) else 1 - q) := by
  have hd : 0 < q.den := q.den_pos
  have hcN : q.den ≤ 2 ^ (Nat.log2 q.den + 1) := Nat.lt_log2_self.le
  have hn : (0 : ℤ) ≤ q.num := Rat.num_nonneg.2 h0
  have hnd : q.num.toNat ≤ q.den := by
    have : q.num ≤ q.den := Rat.num_le_denom_iff.2 h1
    omega
  rw [bernoulli, dist_loop_bits _ _ _ q.den hd hcN]
  · cases b with
    | true =>
      rw [show ((Finset.range (2 ^ (Nat.log2 q.den + 1))).filter fun u =>
          (if u < q.den then some (decide (u < q.num.toNat)) else none) = some true) =
          (Finset.range (2 ^ (Nat.log2 q.den + 1))).filter fun u => u < q.num.toNat by
        ext u; simp only [Finset.mem_filter, Finset.mem_range]; split_ifs with h <;> simp <;> omega,
        card_range_filter_lt _ _ (hnd.trans hcN)]
      simp only [ite_true]
      rw [rat_eq_toNat_div q h0, ofReal_natdiv _ _ hd]
    | false =>
      rw [show ((Finset.range (2 ^ (Nat.log2 q.den + 1))).filter fun u =>
          (if u < q.den then some (decide (u < q.num.toNat)) else none) = some false) =
          ((Finset.range q.den).filter fun u => ¬ u < q.num.toNat) by
        ext u; simp only [Finset.mem_filter, Finset.mem_range]; split_ifs with h <;> simp <;> omega,
        card_range_filter_not_lt]
      simp only [Bool.false_eq_true, ite_false]
      rw [show (1 : ℝ) - q = ((q.den - q.num.toNat : ℕ) : ℝ) / (q.den : ℝ) by
        rw [rat_eq_toNat_div q h0, Nat.cast_sub hnd, sub_div, div_self (by exact_mod_cast hd.ne')],
        ofReal_natdiv _ _ hd]
  · rw [← card_range_filter_not_lt]; congr 1; ext u; simp


theorem bernoulli_cost (e : ℕ) (q : ℚ) : (bernoulli q).cost e ≤ 4 * ((bitSize q + 1) ^ (e + 1) : ℕ) := by
  have hd : 0 < q.den := q.den_pos
  have hcN : q.den ≤ 2 ^ (Nat.log2 q.den + 1) := Nat.lt_log2_self.le
  have hN2 : 2 ^ (Nat.log2 q.den + 1) ≤ 2 * q.den := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left 2 (Nat.log2_self_le hd.ne')
  refine (cost_loop_bits_le e _ _ _ q.den hd hcN hN2 ?_).trans ?_
  · rw [← card_range_filter_not_lt]; congr 1; ext u; simp
  · have hL : Nat.log2 q.den + 1 ≤ bitSize q := by unfold bitSize; omega
    have : 2 * ((bitSize q + 1) ^ e + (Nat.log2 q.den + 1)) ≤ 4 * (bitSize q + 1) ^ (e + 1) := by
      have h1 : (bitSize q + 1) ^ e ≤ (bitSize q + 1) ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : Nat.log2 q.den + 1 ≤ (bitSize q + 1) ^ (e + 1) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) _)
      omega
    exact_mod_cast this

theorem map_dist_injective {α β : Type} [DecidableEq β] (f : α → β) (hf : Function.Injective f) (p : Rand α)
    (a : α) : (map f p).dist (f a) = p.dist a := by
  rw [dist_map_eq, tsum_eq_single a]
  · simp
  · intro a' ha'; simp [hf.ne ha']

theorem map_cost {α β : Type} (e : ℕ) (f : α → β) (p : Rand α) : (map f p).cost e = p.cost e :=
  cost_map e f p

/-! ### Skeleton leaves (milestone M2) -/

theorem bernoulliPow_dist (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (i : ℕ) :
    (bernoulliPow q i).dist true = ENNReal.ofReal ((q : ℝ) ^ i) ∧ (bernoulliPow q i).mass = 1 := by
  sorry

theorem bernoulliPow_cost (e : ℕ) (q : ℚ) (i : ℕ) :
    (bernoulliPow q i).cost e ≤ i * 4 * ((bitSize q + 1) ^ (e + 1) : ℕ) := by
  sorry

theorem realCoin_dist (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (c : ℕ) :
    (realCoin x c).dist true = ENNReal.ofReal x ∧ (realCoin x c).dist false = ENNReal.ofReal (1 - x) := by
  sorry

theorem realCoin_cost (e : ℕ) : ∃ K : ℕ, ∀ (x : ℝ) (c : ℕ), (realCoin x c).cost e ≤ (K * (c + 1) ^ (e + 1) : ℕ) := by
  sorry

theorem condBernoulli_dist {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (x : α → ℝ) (hx : ∀ a, 0 < x a)
    (k : ℕ) (hk : k ≤ l.length) (c : ℕ) (S : Finset α) :
    (condBernoulli l x k c).dist S =
      if S ⊆ l.toFinset ∧ S.card = k then
        ENNReal.ofReal ((∏ j ∈ S, x j) / ((l.map x : Multiset ℝ).esymm k))
      else 0 := by
  sorry

theorem condBernoulli_cost (e : ℕ) : ∃ K : ℕ, ∀ {α : Type} [DecidableEq α] (l : List α) (x : α → ℝ) (k c : ℕ),
    (condBernoulli l x k c).cost e ≤ (K * (l.length + 1) * (c + 1) ^ (e + 1) : ℕ) := by
  sorry

end Rand

end RegularSampling
