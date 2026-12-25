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

/-- One round of `bernoulliPow` at counter `r`. -/
def powBody (q : ℚ) (r : ℕ) : Rand (ℕ ⊕ Bool) :=
  if r = 0 then .pure (.inr true) else
    .bind (.work 1 (Nat.log2 r)) fun _ =>
    .bind (bernoulli q) fun b => .pure (if b then .inl (r - 1) else .inr false)

/-- Bernoulli(q^i): `i` independent Bernoulli(q) coins, stopping at the first tails. Each round declares the size of
its counter. -/
def bernoulliPow (q : ℚ) (i : ℕ) : Rand Bool := .iter i (powBody q)

/-- A uniform element of a finite set, by rejection on `⌊log₂ |s|⌋ + 1` bits. It never terminates if `s` is empty. -/
noncomputable def uniform {α : Type} (s : Finset α) : Rand α :=
  loop (.bind (.work 1 (Nat.log2 s.card + 1)) fun _ => .bind (bits (Nat.log2 s.card + 1)) fun u =>
    .pure (if h : u < s.card then some (s.equivFin.symm ⟨u, h⟩).1 else none))

/-- The comparison loop of `realCoin`. -/
noncomputable def realCoin0 (x : ℝ) (c : ℕ) : Rand Bool :=
  if x ≤ 0 then .pure false else if 1 ≤ x then .pure true else
  .iter (0 : ℕ) fun k => .bind (.work c (c + k)) fun _ => .bind .coin fun b =>
    let xb : Bool := decide (⌊x * 2 ^ (k + 1)⌋ % 2 = 1)
    .pure (if b = xb then .inl (k + 1) else .inr (!b && xb))

/-- Bernoulli(x) for a real `0 ≤ x ≤ 1`: compare a uniform real, one fair bit at a time, with the binary expansion of
`x`. At bit `k` it declares `work c (c + k)`, the cost of approximating `x` to `k` bits when `c` measures the size of
the computation that defines `x`. It first declares `work c c` for a first approximation, which a machine needs even
to find that `x ≤ 0` or `x ≥ 1`. -/
noncomputable def realCoin (x : ℝ) (c : ℕ) : Rand Bool :=
  .bind (.work c c) fun _ => realCoin0 x c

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
        ext u; simp only [Finset.mem_filter, Finset.mem_range]; split_ifs with h
        · simp
        · simp; omega,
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

/-- The one-step law of `bernoulliPow`. -/
noncomputable def powD (q : ℚ) : ℕ → ℕ ⊕ Bool → ℝ≥0∞ := fun r x => (powBody q r).dist x

theorem powD_zero (q : ℚ) (x : ℕ ⊕ Bool) : powD q 0 x = if x = .inr true then 1 else 0 := by
  classical
  simp only [powD, powBody, ↓reduceIte, dist_pure]; split_ifs <;> simp_all [eq_comm]

theorem powD_succ (q : ℚ) (r : ℕ) (x : ℕ ⊕ Bool) :
    powD q (r + 1) x = Sum.elim (fun s' => if s' = r then (bernoulli q).dist true else 0)
      (fun a => if a = false then (bernoulli q).dist false else 0) x := by
  classical
  simp only [powD, powBody, Nat.add_one_ne_zero, ↓reduceIte, dist_bind, tsum_unit, dist_work, one_mul, tsum_bool,
    Bool.false_eq_true, Nat.add_sub_cancel]
  cases x with
  | inl s' => by_cases h : s' = r <;> simp [dist_pure, h, eq_comm]
  | inr a => cases a <;> simp [dist_pure]

/-- The bit `β_k = ⌊x 2^{k+1}⌋ − 2⌊x 2^k⌋ ∈ {0, 1}`, and the remainder recursion. -/
theorem floor_two_mul (y : ℝ) : ⌊2 * y⌋ = 2 * ⌊y⌋ ∨ ⌊2 * y⌋ = 2 * ⌊y⌋ + 1 := by
  have h1 : (2 * ⌊y⌋ : ℤ) ≤ ⌊2 * y⌋ := Int.le_floor.2 (by push_cast; linarith [Int.floor_le y])
  have h2 : ⌊2 * y⌋ < 2 * ⌊y⌋ + 2 := Int.floor_lt.2 (by push_cast; linarith [Int.lt_floor_add_one y])
  omega

/-- The one-step law of `realCoin` (for `0 < x < 1`). -/
noncomputable def coinD (x : ℝ) (c : ℕ) : ℕ → ℕ ⊕ Bool → ℝ≥0∞ := fun k z =>
  ((Rand.bind (.work c (c + k)) fun _ => .bind .coin fun b =>
    let xb : Bool := decide (⌊x * 2 ^ (k + 1)⌋ % 2 = 1)
    .pure (if b = xb then .inl (k + 1) else .inr (!b && xb)) : Rand (ℕ ⊕ Bool))).dist z

/-- The bit of `x` at position `k + 1`. -/
noncomputable def xbit (x : ℝ) (k : ℕ) : Bool := decide (⌊x * 2 ^ (k + 1)⌋ % 2 = 1)

theorem coinD_eq (x : ℝ) (c k : ℕ) (z : ℕ ⊕ Bool) :
    coinD x c k z = Sum.elim (fun s => if s = k + 1 then 2⁻¹ else 0) (fun a => if a = xbit x k then 2⁻¹ else 0) z := by
  classical
  simp only [coinD, dist_bind, tsum_bool, dist_coin, dist_work, tsum_unit, one_mul]
  rw [← xbit]
  cases z with
  | inl s =>
    cases h : xbit x k <;> by_cases hs : s = k + 1 <;> simp [dist_pure, hs, eq_comm]
  | inr a =>
    cases h : xbit x k <;> cases a <;> simp [dist_pure]

/-- The remainder `r_k = fract(x 2^k)`. -/
noncomputable def rem (x : ℝ) (k : ℕ) : ℝ := Int.fract (x * 2 ^ k)

theorem rem_succ (x : ℝ) (k : ℕ) : rem x (k + 1) = 2 * rem x k - (if xbit x k then 1 else 0) := by
  unfold rem xbit
  simp only [Int.fract]
  have hy : x * 2 ^ (k + 1) = 2 * (x * 2 ^ k) := by ring
  rw [hy]
  rcases floor_two_mul (x * 2 ^ k) with h | h <;> rw [h]
  · have : ¬ (2 * ⌊x * 2 ^ k⌋) % 2 = 1 := by omega
    simp only [this, decide_false, Bool.false_eq_true, ↓reduceIte]; push_cast; ring
  · have : (2 * ⌊x * 2 ^ k⌋ + 1) % 2 = 1 := by omega
    simp only [this, decide_true, ↓reduceIte]; push_cast; ring

theorem summable_succ_pow_half (e : ℕ) : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ e * (1 / 2 : ℝ) ^ n) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) e (r := 1 / 2) (by norm_num)
  have h1 := (summable_nat_add_iff 1).2 h
  have h2 := h1.mul_left 2
  refine h2.congr fun n => ?_
  push_cast; ring

theorem tsum_half_pow_ne_top (e : ℕ) :
    ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j * (((j + 1 : ℕ) : ℝ≥0∞) ^ e) ≠ ⊤ := by
  have heq : ∀ j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j * (((j + 1 : ℕ) : ℝ≥0∞) ^ e) =
      ENNReal.ofReal (((j + 1 : ℕ) : ℝ) ^ e * (1 / 2 : ℝ) ^ j) := by
    intro j
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_natCast, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), mul_comm]
    simp
  simp_rw [heq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_succ_pow_half e)]
  exact ENNReal.ofReal_ne_top

/-! ### Skeleton leaves (milestone M2) -/

theorem bernoulliPow_dist (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (i : ℕ) :
    (bernoulliPow q i).dist true = ENNReal.ofReal ((q : ℝ) ^ i) ∧ (bernoulliPow q i).mass = 1 := by
  classical
  have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast h0
  have hq1 : (q : ℝ) ≤ 1 := by exact_mod_cast h1
  let V : ℕ → Bool → ℝ≥0∞ := fun r b => if b then ENNReal.ofReal ((q : ℝ) ^ r) else ENNReal.ofReal (1 - (q : ℝ) ^ r)
  have hV : ∀ r b, V r b = stepOp (powD q) V r b := by
    intro r b
    unfold stepOp
    rw [tsum_sum_type]
    cases r with
    | zero =>
      simp only [powD_zero, reduceCtorEq, ↓reduceIte, zero_mul, tsum_zero, Sum.elim_inl,
        Sum.inr.injEq, Sum.elim_inr, zero_add]
      rw [tsum_eq_single true (fun a ha => by simp [ha])]
      cases b <;> simp [V]
    | succ r =>
      simp only [powD_succ, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul]
      rw [tsum_eq_single r (fun s hs => by simp [hs]), tsum_eq_single false (fun a ha => by simp [ha])]
      simp only [↓reduceIte]
      rw [bernoulli_dist q h0 h1, bernoulli_dist q h0 h1]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      have hp : 0 ≤ (q : ℝ) ^ r := pow_nonneg hq0 r
      have hp1 : (q : ℝ) ^ r ≤ 1 := pow_le_one₀ hq0 hq1
      cases b
      · simp only [V, Bool.false_eq_true, ↓reduceIte, mul_one]
        rw [← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_add (mul_nonneg hq0 (by linarith)) (by linarith)]
        congr 1; ring
      · simp only [V, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero]
        rw [← ENNReal.ofReal_mul hq0, pow_succ, mul_comm]
  have hrank : ∀ s s', powD q s (.inl s') ≠ 0 → s' < s := by
    intro s s' h
    cases s with
    | zero => simp [powD_zero] at h
    | succ r =>
      rw [powD_succ] at h; simp only [Sum.elim_inl] at h
      split_ifs at h with hs
      · omega
      · exact absurd rfl h
  have key : ∀ b, (bernoulliPow q i).dist b = V i b := by
    intro b
    rw [bernoulliPow, dist_iter]
    exact iterLim_eq_of_ranked (powD q) id hrank V hV i b
  refine ⟨key true, ?_⟩
  rw [mass, tsum_bool, key, key]
  simp only [V, Bool.false_eq_true, ↓reduceIte]
  rw [← ENNReal.ofReal_add (by linarith [pow_le_one₀ (n := i) hq0 hq1]) (pow_nonneg hq0 i)]
  simp

theorem log2_mono {r r' : ℕ} (h : r ≤ r') : Nat.log2 r ≤ Nat.log2 r' := by
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · simp [h0, Nat.log2_zero]
  · exact (Nat.le_log2 (by omega)).2 ((Nat.log2_self_le h0.ne').trans h)

/-- Cost of one round of `bernoulliPow` at counter `r + 1`. -/
theorem bernoulliPow_round_cost (e : ℕ) (q : ℚ) (r : ℕ) :
    (powBody q (r + 1)).cost e ≤ ((4 * (bitSize q + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) + ((Nat.log2 (r + 1) + 1) ^ e : ℕ) := by
  simp only [powBody, Nat.add_one_ne_zero, ↓reduceIte]
  rw [cost_bind_work, cost_bind]
  simp only [cost_pure, mul_zero, tsum_zero, add_zero, one_mul]
  rw [add_comm]
  gcongr
  · exact (bernoulli_cost e q).trans (by push_cast; exact le_rfl)

theorem bernoulliPow_cost (e : ℕ) (q : ℚ) (i : ℕ) :
    (bernoulliPow q i).cost e ≤ i * (4 * (bitSize q + 1) ^ (e + 1) + (Nat.log2 i + 1) ^ e : ℕ) := by
  classical
  set B : ℝ≥0∞ := ((4 * (bitSize q + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) with hB
  let L : ℕ → ℝ≥0∞ := fun r => ((Nat.log2 r + 1) ^ e : ℕ)
  have hL : ∀ {r r'}, r ≤ r' → L r ≤ L r' := fun h => by
    simp only [L]; exact_mod_cast Nat.pow_le_pow_left (by have := log2_mono h; omega) e
  let K : ℕ → ℝ≥0∞ := fun r => (powBody q r).cost e
  have h := iterCost_le_of_super (powD q) K (fun r => (r : ℝ≥0∞) * (B + L r)) (fun r => ?_) i
  · rw [bernoulliPow, cost_iter]
    refine h.trans (le_of_eq ?_)
    simp only [hB, L]; push_cast; ring
  · unfold costOp
    rw [tsum_sum_type]
    cases r with
    | zero => simp [powD_zero, K, powBody, cost_pure]
    | succ r =>
      simp only [powD_succ, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, mul_zero, tsum_zero, add_zero]
      rw [tsum_eq_single r (fun s hs => by simp [hs])]
      simp only [↓reduceIte]
      calc K (r + 1) + (bernoulli q).dist true * ((r : ℝ≥0∞) * (B + L r))
          ≤ (B + L (r + 1)) + 1 * ((r : ℝ≥0∞) * (B + L (r + 1))) := by
            gcongr
            · exact bernoulliPow_round_cost e q r
            · exact dist_le_one _ _
            · exact hL (Nat.le_succ r)
        _ = ((r + 1 : ℕ) : ℝ≥0∞) * (B + L (r + 1)) := by push_cast; ring

/-- Sharper cost of `bernoulliPow` for `q < 1`: the number of rounds is at most `1 / (1 − q)` in expectation. -/
theorem bernoulliPow_cost_geom (e : ℕ) (q : ℚ) (h0 : 0 ≤ q) (h1 : q < 1) (i : ℕ) :
    (bernoulliPow q i).cost e ≤
      (((4 * (bitSize q + 1) ^ (e + 1) + (Nat.log2 i + 1) ^ e : ℕ) : ℝ≥0∞)) * (1 - ENNReal.ofReal q)⁻¹ := by
  classical
  set B : ℝ≥0∞ := ((4 * (bitSize q + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) with hB
  set Q : ℝ≥0∞ := ENNReal.ofReal q with hQ
  have hQ1 : Q < 1 := by rw [hQ, ENNReal.ofReal_lt_one]; exact_mod_cast h1
  let L : ℕ → ℝ≥0∞ := fun r => ((Nat.log2 r + 1) ^ e : ℕ)
  have hL : ∀ {r r'}, r ≤ r' → L r ≤ L r' := fun h => by
    simp only [L]; exact_mod_cast Nat.pow_le_pow_left (by have := log2_mono h; omega) e
  let K : ℕ → ℝ≥0∞ := fun r => (powBody q r).cost e
  have h := iterCost_le_of_super (powD q) K (fun r => (B + L r) * (1 - Q)⁻¹) (fun r => ?_) i
  · rw [bernoulliPow, cost_iter]
    refine h.trans (le_of_eq ?_)
    simp only [hB, L]; push_cast; ring
  · unfold costOp
    rw [tsum_sum_type]
    cases r with
    | zero => simp [powD_zero, K, powBody, cost_pure]
    | succ r =>
      simp only [powD_succ, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, mul_zero, tsum_zero, add_zero]
      rw [tsum_eq_single r (fun s hs => by simp [hs])]
      simp only [↓reduceIte]
      rw [bernoulli_dist q h0 h1.le]; simp only [↓reduceIte]; rw [← hQ]
      have hQt : Q ≠ ⊤ := ENNReal.ofReal_ne_top
      have h1Q : (1 - Q) ≠ 0 := (tsub_pos_of_lt hQ1).ne'
      calc K (r + 1) + Q * ((B + L r) * (1 - Q)⁻¹) ≤ (B + L (r + 1)) + Q * ((B + L (r + 1)) * (1 - Q)⁻¹) := by
            gcongr
            · exact bernoulliPow_round_cost e q r
            · exact hL (Nat.le_succ r)
        _ = (B + L (r + 1)) * ((1 - Q) * (1 - Q)⁻¹) + (B + L (r + 1)) * (Q * (1 - Q)⁻¹) := by
            rw [ENNReal.mul_inv_cancel h1Q (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self), mul_one]; ring
        _ = (B + L (r + 1)) * (((1 - Q) + Q) * (1 - Q)⁻¹) := by ring
        _ = (B + L (r + 1)) * (1 - Q)⁻¹ := by rw [tsub_add_cancel_of_le hQ1.le, one_mul]

theorem realCoin_dist (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (c : ℕ) :
    (realCoin x c).dist true = ENNReal.ofReal x ∧ (realCoin x c).dist false = ENNReal.ofReal (1 - x) := by
  classical
  rw [realCoin, dist_bind_work, dist_bind_work]
  unfold realCoin0
  split_ifs with hx0 hx1
  · have : x = 0 := le_antisymm hx0 h0
    subst this; simp [dist_pure]
  · have : x = 1 := le_antisymm h1 hx1
    subst this; simp [dist_pure]
  · push Not at hx0 hx1
    let V : ℕ → Bool → ℝ≥0∞ := fun k b => if b then ENNReal.ofReal (rem x k) else ENNReal.ofReal (1 - rem x k)
    have hV : ∀ k b, V k b = stepOp (coinD x c) V k b := by
      intro k b
      unfold stepOp
      rw [tsum_sum_type]
      simp only [coinD_eq, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul]
      rw [tsum_eq_single (k + 1) (fun s hs => by simp [hs]), tsum_eq_single (xbit x k) (fun a ha => by simp [ha])]
      simp only [↓reduceIte]
      have hr0 : 0 ≤ rem x k := Int.fract_nonneg _
      have hr1 : rem x k < 1 := Int.fract_lt_one _
      have hs0 : 0 ≤ rem x (k + 1) := Int.fract_nonneg _
      have hs1 : rem x (k + 1) < 1 := Int.fract_lt_one _
      have hrs := rem_succ x k
      have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
      rw [h2]
      cases b <;> cases hb : xbit x k <;> simp only [V, hb, Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero,
        add_zero, Bool.true_eq_false] at hrs ⊢
      · rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by nlinarith) (by norm_num)]
        congr 1; rw [hrs]; ring
      · rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; rw [hrs]; ring
      · rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; rw [hrs]; ring
      · rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by nlinarith) (by norm_num)]
        congr 1; rw [hrs]; ring
    have hVle : ∀ k b, V k b ≤ 1 := by
      intro k b
      have hr0 : 0 ≤ rem x k := Int.fract_nonneg _
      have hr1 : rem x k < 1 := Int.fract_lt_one _
      cases b <;> simp only [V, Bool.false_eq_true, ↓reduceIte] <;> exact ENNReal.ofReal_le_one.2 (by linarith)
    have hrun : ∀ k, runAux (coinD x c) 1 k ≤ 2⁻¹ := by
      intro k
      simp only [runAux]
      rw [tsum_sum_type]
      simp only [coinD_eq, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, mul_zero, tsum_zero, add_zero]
      rw [tsum_eq_single (k + 1) (fun s hs => by simp [hs])]; simp
    have hterm : ⨅ N, runAux (coinD x c) N 0 = 0 :=
      iInf_runAux_eq_zero (coinD x c) 1 2⁻¹ (by norm_num) hrun 0
    have key : ∀ b, iterLim (coinD x c) 0 b = V 0 b := fun b =>
      le_antisymm (iterLim_le_of_super _ V (fun k b => (hV k b).ge) 0 b)
        (le_iterLim_of_sub _ V 1 ENNReal.one_ne_top hVle (fun k b => (hV k b).le) 0 hterm b)
    have hfr : rem x 0 = x := by
      simp only [rem, pow_zero, mul_one]; exact Int.fract_eq_self.2 ⟨h0, hx1⟩
    refine ⟨?_, ?_⟩
    · rw [dist_iter]; exact (key true).trans (by simp [V, hfr])
    · rw [dist_iter]; exact (key false).trans (by simp [V, hfr])

theorem realCoin0_cost (e : ℕ) : ∃ K : ℕ, ∀ (x : ℝ) (c : ℕ), (realCoin0 x c).cost e ≤ (K * (c + 1) ^ (e + 1) : ℕ) := by
  classical
  obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt (tsum_half_pow_ne_top e)
  refine ⟨K, fun x c => ?_⟩
  unfold realCoin0
  split_ifs with hx0 hx1
  · rw [cost_pure]; exact zero_le
  · rw [cost_pure]; exact zero_le
  · rw [cost_iter]
    set A : ℝ≥0∞ := (((c + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) with hA
    let Φ : ℕ → ℝ≥0∞ := fun k => A * ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j * (((k + j + 1 : ℕ) : ℝ≥0∞) ^ e)
    let body : ℕ → Rand (ℕ ⊕ Bool) := fun k => Rand.bind (.work c (c + k)) fun _ => .bind .coin fun b =>
        let xb : Bool := decide (⌊x * 2 ^ (k + 1)⌋ % 2 = 1)
        .pure (if b = xb then .inl (k + 1) else .inr (!b && xb))
    have hKc : ∀ k, (body k).cost e ≤ A * (((k + 1 : ℕ) : ℝ≥0∞) ^ e) := by
      intro k
      simp only [body]
      rw [cost_bind_work, cost_bind, cost_coin]
      simp only [cost_pure, mul_zero, tsum_zero, add_zero]
      have : c * (c + k + 1) ^ e + 1 ≤ (c + 1) ^ (e + 1) * (k + 1) ^ e := by
        have h1 : c + k + 1 ≤ (c + 1) * (k + 1) := by nlinarith
        have h2 : (c + k + 1) ^ e ≤ (c + 1) ^ e * (k + 1) ^ e := by
          rw [← mul_pow]; exact Nat.pow_le_pow_left h1 e
        have h3 : 1 ≤ (c + 1) ^ e * (k + 1) ^ e := Nat.one_le_iff_ne_zero.2 (by positivity)
        calc c * (c + k + 1) ^ e + 1 ≤ c * ((c + 1) ^ e * (k + 1) ^ e) + (c + 1) ^ e * (k + 1) ^ e := by
              gcongr
          _ = (c + 1) ^ (e + 1) * (k + 1) ^ e := by ring
      rw [hA]
      exact_mod_cast this
    have hΦ : ∀ k, costOp (coinD x c) (fun k => (body k).cost e) Φ k ≤ Φ k := by
      intro k
      unfold costOp
      rw [tsum_sum_type]
      simp only [coinD_eq, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, mul_zero, tsum_zero, add_zero]
      rw [tsum_eq_single (k + 1) (fun s hs => by simp [hs])]
      simp only [↓reduceIte]
      refine (add_le_add (hKc k) le_rfl).trans (le_of_eq ?_)
      simp only [Φ]
      conv_rhs => rw [tsum_eq_zero_add' (f := fun j : ℕ => (2⁻¹ : ℝ≥0∞) ^ j * (((k + j + 1 : ℕ) : ℝ≥0∞) ^ e))
        CompleteLattice.summable]
      simp only [pow_zero, one_mul, add_zero]
      rw [mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      congr 1
      refine tsum_congr fun j => ?_
      rw [show k + 1 + j + 1 = k + (j + 1) + 1 by ring, pow_succ]
      ring
    refine (iterCost_le_of_super (coinD x c) (fun k => (body k).cost e) Φ hΦ 0).trans ?_
    simp only [Φ, zero_add]
    calc A * ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j * (((j + 1 : ℕ) : ℝ≥0∞) ^ e) ≤ A * K := by gcongr
      _ = ((K * (c + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) := by rw [hA]; push_cast; ring

theorem realCoin_cost (e : ℕ) : ∃ K : ℕ, ∀ (x : ℝ) (c : ℕ), (realCoin x c).cost e ≤ (K * (c + 1) ^ (e + 1) : ℕ) := by
  obtain ⟨K, hK⟩ := realCoin0_cost e
  refine ⟨K + 1, fun x c => ?_⟩
  rw [realCoin, cost_bind_work]
  have h1 : c * (c + 1) ^ e ≤ (c + 1) ^ (e + 1) := by rw [pow_succ]; nlinarith [Nat.zero_le ((c + 1) ^ e)]
  calc ((c * (c + 1) ^ e : ℕ) : ℝ≥0∞) + (realCoin0 x c).cost e
      ≤ (((c + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) + ((K * (c + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) :=
        add_le_add (by exact_mod_cast h1) (hK x c)
    _ = (((K + 1) * (c + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) := by push_cast; ring

/-- The up-front work: `realCoin` costs at least `c (c + 1)^e`. -/
theorem realCoin_cost_ge (e : ℕ) (x : ℝ) (c : ℕ) : ((c * (c + 1) ^ e : ℕ) : ℝ≥0∞) ≤ (realCoin x c).cost e := by
  rw [realCoin, cost_bind_work]; exact le_self_add

/-! ### The conditional-Bernoulli sampler -/

theorem esymm_cons_succ (a : ℝ) (s : Multiset ℝ) (n : ℕ) :
    (a ::ₘ s).esymm (n + 1) = s.esymm (n + 1) + a * s.esymm n := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
    Function.comp_def, Multiset.prod_cons]
  rw [Multiset.sum_map_mul_left]

theorem esymm_nonneg (s : Multiset ℝ) (hs : ∀ y ∈ s, 0 ≤ y) (n : ℕ) : 0 ≤ s.esymm n := by
  unfold Multiset.esymm
  refine Multiset.sum_nonneg fun z hz => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hz
  exact Multiset.prod_nonneg fun y hy => hs y (Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hy)

theorem esymm_pos (s : Multiset ℝ) (hs : ∀ y ∈ s, 0 < y) (n : ℕ) (hn : n ≤ Multiset.card s) : 0 < s.esymm n := by
  unfold Multiset.esymm
  have hne : Multiset.powersetCard n s ≠ 0 := by
    intro h0
    have := congrArg Multiset.card h0
    rw [Multiset.card_powersetCard, Multiset.card_zero] at this
    exact (Nat.choose_pos hn).ne' this
  obtain ⟨t, ht⟩ := Multiset.exists_mem_of_ne_zero hne
  have htpos : 0 < t.prod :=
    Multiset.prod_pos fun y hy => hs y (Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hy)
  refine lt_of_lt_of_le htpos (Multiset.single_le_sum (fun z hz => ?_) _ (Multiset.mem_map_of_mem _ ht))
  obtain ⟨t', ht', rfl⟩ := Multiset.mem_map.1 hz
  exact (Multiset.prod_pos fun y hy => hs y (Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht').1 hy)).le

section CB
variable {α : Type} [DecidableEq α] (x : α → ℝ) (c : ℕ)

/-- The one-step law of `condBernoulli`. -/
noncomputable def cbD : List α × ℕ × Finset α → (List α × ℕ × Finset α) ⊕ Finset α → ℝ≥0∞ := fun st y =>
  ((fun st : List α × ℕ × Finset α => match st with
    | ⟨l, k, S⟩ => match l with
      | [] => (.pure (.inr S) : Rand ((List α × ℕ × Finset α) ⊕ Finset α))
      | a :: rest =>
        .bind (realCoin (x a * ((rest.map x : Multiset ℝ).esymm (k - 1)) / ((a :: rest).map x : Multiset ℝ).esymm k)
          c) fun b =>
          .pure (.inl (if b ∧ 0 < k then (rest, k - 1, insert a S) else (rest, k, S)))) st).dist y

/-- The include probability of the head. -/
noncomputable def incl (a : α) (rest : List α) (k : ℕ) : ℝ :=
  x a * ((rest.map x : Multiset ℝ).esymm (k - 1)) / ((a :: rest).map x : Multiset ℝ).esymm k

omit [DecidableEq α] in
theorem incl_mem (hx : ∀ a, 0 < x a) (a : α) (rest : List α) (k : ℕ) (hk : 0 < k) :
    0 ≤ incl x a rest k ∧ incl x a rest k ≤ 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  unfold incl
  rw [show ((a :: rest).map x : Multiset ℝ) = x a ::ₘ (rest.map x : Multiset ℝ) by simp, esymm_cons_succ]
  simp only [Nat.succ_sub_one]
  have h0 : 0 ≤ (rest.map x : Multiset ℝ).esymm k := esymm_nonneg _ (by simp; exact fun a _ => (hx a).le) _
  have h1 : 0 ≤ (rest.map x : Multiset ℝ).esymm (k + 1) := esymm_nonneg _ (by simp; exact fun a _ => (hx a).le) _
  have hm : 0 ≤ x a * (rest.map x : Multiset ℝ).esymm k := mul_nonneg (hx a).le h0
  refine ⟨div_nonneg hm (add_nonneg h1 hm), ?_⟩
  rcases eq_or_lt_of_le (add_nonneg h1 hm) with h | h
  · rw [← h, div_zero]; exact zero_le_one
  · rw [div_le_one h]; linarith

theorem realCoin_mass (z : ℝ) : (realCoin z c).dist true + (realCoin z c).dist false = 1 := by
  classical
  have h := realCoin_dist z
  rw [realCoin, dist_bind_work, dist_bind_work]
  unfold realCoin0
  split_ifs with h0 h1
  · simp [dist_pure]
  · simp [dist_pure]
  · push Not at h0 h1
    have h := h h0.le h1.le c
    rw [realCoin, dist_bind_work, dist_bind_work] at h
    unfold realCoin0 at h
    rw [if_neg (by linarith), if_neg (by linarith)] at h
    rw [h.1, h.2, ← ENNReal.ofReal_add h0.le (by linarith)]; simp

theorem cbD_nil (k : ℕ) (S : Finset α) (y : (List α × ℕ × Finset α) ⊕ Finset α) :
    cbD x c ([], k, S) y = if y = .inr S then 1 else 0 := by
  classical
  simp only [cbD, dist_pure]; split_ifs <;> simp_all [eq_comm]

theorem cbD_cons (a : α) (rest : List α) (k : ℕ) (S : Finset α) (y : (List α × ℕ × Finset α) ⊕ Finset α) :
    cbD x c (a :: rest, k, S) y = ∑' b : Bool, (realCoin (incl x a rest k) c).dist b *
      (if y = .inl (if b ∧ 0 < k then (rest, k - 1, insert a S) else (rest, k, S)) then 1 else 0) := by
  classical
  simp only [cbD, dist_bind, incl]
  refine tsum_congr fun b => ?_
  rw [dist_pure]; split_ifs <;> simp_all [eq_comm]

end CB


section CB2
variable {α : Type} [DecidableEq α] (x : α → ℝ) (c : ℕ)

/-- The law of `condBernoulli` from a state: the remaining `k` elements are chosen from `l`. -/
noncomputable def cbV (st : List α × ℕ × Finset α) (T : Finset α) : ℝ≥0∞ :=
  if st.2.2 ⊆ T ∧ T \ st.2.2 ⊆ st.1.toFinset ∧ (T \ st.2.2).card = st.2.1 then
    ENNReal.ofReal ((∏ j ∈ T \ st.2.2, x j) / (st.1.map x : Multiset ℝ).esymm st.2.1)
  else 0

/-- Valid states. -/
def cbGood (st : List α × ℕ × Finset α) : Prop :=
  st.1.Nodup ∧ Disjoint st.2.2 st.1.toFinset ∧ st.2.1 ≤ st.1.length

omit [DecidableEq α] in
theorem esymm_map_pos (hx : ∀ a, 0 < x a) (l : List α) (k : ℕ) (hk : k ≤ l.length) :
    0 < (l.map x : Multiset ℝ).esymm k :=
  esymm_pos _ (by simp; exact fun a _ => hx a) k (by simpa using hk)

theorem cb_harmonic (hx : ∀ a, 0 < x a) (T : Finset α) :
    ∀ st, cbGood st → cbV x st T = stepOp (cbD x c) (cbV x) st T := by
  classical
  rintro ⟨l, k, S₀⟩ ⟨hnd, hdis, hk⟩
  unfold stepOp
  rw [tsum_sum_type]
  cases l with
  | nil =>
    simp only [List.length_nil, Nat.le_zero] at hk
    subst hk
    simp only [cbD_nil, reduceCtorEq, ↓reduceIte, zero_mul, tsum_zero, zero_add, Sum.elim_inr, Sum.inr.injEq]
    rw [tsum_eq_single S₀ (fun U hU => by simp [hU])]
    simp only [↓reduceIte, one_mul, cbV, List.toFinset_nil, Finset.subset_empty, Finset.card_eq_zero]
    by_cases hT : T = S₀
    · subst hT; simp
    · have : ¬ (S₀ ⊆ T ∧ T \ S₀ = ∅) := by
        rintro ⟨h1, h2⟩; exact hT (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 h2) h1)
      simp only [Ne.symm hT, ↓reduceIte]
      split_ifs with h
      · exact absurd ⟨h.1, h.2.1⟩ this
      · rfl
  | cons a rest =>
    simp only [cbD_cons, reduceCtorEq, ↓reduceIte, mul_zero, tsum_zero, add_zero, Sum.elim_inl,
      mul_ite, mul_one, zero_mul]
    simp only [List.nodup_cons] at hnd
    simp only [List.toFinset_cons, Finset.disjoint_insert_right] at hdis
    simp only [List.length_cons] at hk
    set g : Bool → List α × ℕ × Finset α := fun b => if b = true ∧ 0 < k then (rest, k - 1, insert a S₀) else (rest, k, S₀)
      with hg
    have hswap : ∑' s, (∑' b : Bool, if Sum.inl s = (Sum.inl (g b) : (List α × ℕ × Finset α) ⊕ Finset α) then
        (realCoin (incl x a rest k) c).dist b else 0) * cbV x s T =
        ∑' b : Bool, (realCoin (incl x a rest k) c).dist b * cbV x (g b) T := by
      simp_rw [← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun b => ?_
      rw [tsum_eq_single (g b) (fun s hs => by simp [hs])]; simp
    rw [hswap, tsum_bool]
    have ha0 : a ∉ S₀ := hdis.1
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · -- k = 0: both branches continue with (rest, 0, S₀)
      subst hk0
      simp only [hg, lt_irrefl, and_false, ↓reduceIte]
      rw [← add_mul, add_comm, realCoin_mass, one_mul]
      unfold cbV
      simp only [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, Multiset.esymm_zero]
      congr 1
      apply propext
      constructor
      · rintro ⟨h1, -, h3⟩; exact ⟨h1, by rw [Finset.sdiff_eq_empty_iff_subset.2 h3]; exact Finset.empty_subset _, h3⟩
      · rintro ⟨h1, -, h3⟩; exact ⟨h1, by rw [Finset.sdiff_eq_empty_iff_subset.2 h3]; exact Finset.empty_subset _, h3⟩
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      simp only [hg, hkpos, and_true, Bool.false_eq_true, ↓reduceIte, Nat.succ_sub_one]
      obtain ⟨hp0, hp1⟩ := incl_mem x hx a rest (k' + 1) hkpos
      have hc := realCoin_dist _ hp0 hp1 c
      rw [hc.1, hc.2]
      have hE : ((a :: rest).map x : Multiset ℝ).esymm (k' + 1) =
          (rest.map x : Multiset ℝ).esymm (k' + 1) + x a * (rest.map x : Multiset ℝ).esymm k' := by
        rw [show ((a :: rest).map x : Multiset ℝ) = x a ::ₘ (rest.map x : Multiset ℝ) by simp, esymm_cons_succ]
      have he1 : 0 < (rest.map x : Multiset ℝ).esymm k' := esymm_map_pos x hx rest k' (by omega)
      have hEpos : 0 < ((a :: rest).map x : Multiset ℝ).esymm (k' + 1) := esymm_map_pos x hx _ _ (by simp; omega)
      have he0 : 0 ≤ (rest.map x : Multiset ℝ).esymm (k' + 1) :=
        esymm_nonneg _ (by simp; exact fun a _ => (hx a).le) _
      have hp : incl x a rest (k' + 1) = x a * (rest.map x : Multiset ℝ).esymm k' /
          ((a :: rest).map x : Multiset ℝ).esymm (k' + 1) := by unfold incl; simp
      have h1p : 1 - incl x a rest (k' + 1) = (rest.map x : Multiset ℝ).esymm (k' + 1) /
          ((a :: rest).map x : Multiset ℝ).esymm (k' + 1) := by
        rw [hp, eq_div_iff hEpos.ne', sub_mul, div_mul_cancel₀ _ hEpos.ne', one_mul, hE]; ring
      by_cases haT : a ∈ T
      · -- the head is chosen
        have hz : cbV x (rest, k' + 1, S₀) T = 0 := by
          unfold cbV
          rw [if_neg]
          rintro ⟨-, h2, -⟩
          exact hnd.1 (List.mem_toFinset.1 (h2 (Finset.mem_sdiff.2 ⟨haT, ha0⟩)))
        rw [hz, mul_zero, zero_add]
        have hsd : T \ insert a S₀ = (T \ S₀).erase a := by
          ext j; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        have hmem : a ∈ T \ S₀ := Finset.mem_sdiff.2 ⟨haT, ha0⟩
        unfold cbV
        simp only []
        rw [hsd]
        by_cases hC : S₀ ⊆ T ∧ T \ S₀ ⊆ (a :: rest).toFinset ∧ (T \ S₀).card = k' + 1
        · have hC1 : insert a S₀ ⊆ T ∧ (T \ S₀).erase a ⊆ rest.toFinset ∧ ((T \ S₀).erase a).card = k' := by
            refine ⟨Finset.insert_subset haT hC.1, ?_, ?_⟩
            · intro j hj
              obtain ⟨hja, hjT⟩ := Finset.mem_erase.1 hj
              have := hC.2.1 hjT
              simp only [List.toFinset_cons, Finset.mem_insert] at this
              rcases this with h | h
              · exact absurd h hja
              · exact h
            · rw [Finset.card_erase_of_mem hmem, hC.2.2]; rfl
          rw [if_pos hC, if_pos hC1, ← ENNReal.ofReal_mul hp0, hp, ← Finset.mul_prod_erase _ _ hmem]
          congr 1
          field_simp
        · have hC1 : ¬ (insert a S₀ ⊆ T ∧ (T \ S₀).erase a ⊆ rest.toFinset ∧ ((T \ S₀).erase a).card = k') := by
            rintro ⟨h1, h2, h3⟩
            refine hC ⟨(Finset.subset_insert a S₀).trans h1, ?_, ?_⟩
            · intro j hj
              simp only [List.toFinset_cons, Finset.mem_insert]
              by_cases hja : j = a
              · exact Or.inl hja
              · exact Or.inr (h2 (Finset.mem_erase.2 ⟨hja, hj⟩))
            · rw [← Finset.card_erase_add_one hmem, h3]
          rw [if_neg hC, if_neg hC1, mul_zero]
      · -- the head is skipped
        have hz : cbV x (rest, k', insert a S₀) T = 0 := by
          unfold cbV
          rw [if_neg]
          rintro ⟨h1, -, -⟩
          exact haT (h1 (Finset.mem_insert_self a S₀))
        rw [hz, mul_zero, add_zero]
        unfold cbV
        simp only []
        have hiff : (S₀ ⊆ T ∧ T \ S₀ ⊆ (a :: rest).toFinset ∧ (T \ S₀).card = k' + 1) ↔
            (S₀ ⊆ T ∧ T \ S₀ ⊆ rest.toFinset ∧ (T \ S₀).card = k' + 1) := by
          constructor
          · rintro ⟨h1, h2, h3⟩
            refine ⟨h1, fun j hj => ?_, h3⟩
            have := h2 hj
            simp only [List.toFinset_cons, Finset.mem_insert] at this
            rcases this with h | h
            · exact absurd (h ▸ (Finset.mem_sdiff.1 hj).1) haT
            · exact h
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h1, h2.trans (by simp [Finset.subset_insert]), h3⟩
        by_cases hC : S₀ ⊆ T ∧ T \ S₀ ⊆ rest.toFinset ∧ (T \ S₀).card = k' + 1
        · rw [if_pos (hiff.2 hC), if_pos hC]
          have he0' : 0 < (rest.map x : Multiset ℝ).esymm (k' + 1) := by
            refine esymm_map_pos x hx rest (k' + 1) ?_
            rw [← hC.2.2]
            exact (Finset.card_le_card hC.2.1).trans (List.toFinset_card_le rest)
          rw [← ENNReal.ofReal_mul (by linarith), h1p]
          congr 1
          field_simp
        · rw [if_neg (fun h => hC (hiff.1 h)), if_neg hC, mul_zero]

theorem cb_good_step (hx : ∀ a, 0 < x a) :
    ∀ st st', cbGood st → cbD x c st (.inl st') ≠ 0 → cbGood st' ∧ st'.1.length < st.1.length := by
  classical
  rintro ⟨l, k, S₀⟩ st' ⟨hnd, hdis, hk⟩ hD
  cases l with
  | nil => simp [cbD_nil] at hD
  | cons a rest =>
    simp only [List.nodup_cons] at hnd
    simp only [List.toFinset_cons, Finset.disjoint_insert_right] at hdis
    simp only [List.length_cons] at hk
    rw [cbD_cons, tsum_bool] at hD
    simp only [Bool.false_eq_true, false_and, ↓reduceIte, true_and, Sum.inl.injEq] at hD
    by_cases h1 : st' = (rest, k, S₀)
    · subst h1
      refine ⟨⟨hnd.2, hdis.2, ?_⟩, by simp⟩
      by_contra hlt
      push Not at hlt
      simp only at hlt
      have hk' : k = rest.length + 1 := by omega
      apply hD
      have hzero : (realCoin (incl x a rest k) c).dist false = 0 := by
        have hkpos : 0 < k := by omega
        obtain ⟨hp0, hp1⟩ := incl_mem x hx a rest k hkpos
        rw [(realCoin_dist _ hp0 hp1 c).2, ENNReal.ofReal_eq_zero, sub_nonpos]
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
        unfold incl
        rw [show ((a :: rest).map x : Multiset ℝ) = x a ::ₘ (rest.map x : Multiset ℝ) by simp, esymm_cons_succ,
          Nat.succ_sub_one, Multiset.esymm_of_card_lt (n := k' + 1) (by simp; omega), zero_add]
        rw [div_self (mul_pos (hx a) (esymm_map_pos x hx rest k' (by omega))).ne']
      rw [hzero, zero_mul, zero_add]
      by_cases hkp : 0 < k
      · simp only [hkp, ↓reduceIte]
        have : ¬ (rest, k, S₀) = (rest, k - 1, insert a S₀) := by simp; omega
        simp [this]
      · omega
    · by_cases h2 : st' = (rest, k - 1, insert a S₀) ∧ 0 < k
      · obtain ⟨rfl, hkp⟩ := h2
        refine ⟨⟨hnd.2, ?_, by simp; omega⟩, by simp⟩
        simp only [Finset.disjoint_insert_left]
        exact ⟨fun h => hnd.1 (List.mem_toFinset.1 h), hdis.2⟩
      · exfalso; apply hD
        have hne1 : ¬ st' = (rest, k, S₀) := h1
        by_cases hkp : 0 < k
        · have hne2 : ¬ st' = (rest, k - 1, insert a S₀) := fun h => h2 ⟨h, hkp⟩
          simp [hkp, hne1, hne2]
        · simp [hkp, hne1]

theorem condBernoulli_dist_aux (l : List α) (hl : l.Nodup) (hx : ∀ a, 0 < x a)
    (k : ℕ) (hk : k ≤ l.length) (S : Finset α) :
    (condBernoulli l x k c).dist S =
      if S ⊆ l.toFinset ∧ S.card = k then
        ENNReal.ofReal ((∏ j ∈ S, x j) / ((l.map x : Multiset ℝ).esymm k))
      else 0 := by
  classical
  rw [condBernoulli, dist_iter]
  have key := iterLim_eq_of_ranked_on (cbD x c) cbGood (fun st => st.1.length) S
    (cb_good_step x c hx) (cbV x) (fun st hst => cb_harmonic x c hx S st hst) (l, k, ∅)
    ⟨hl, Finset.disjoint_empty_left _, hk⟩
  refine key.trans ?_
  simp [cbV]

end CB2


theorem condBernoulli_cost_aux (e : ℕ) : ∃ K : ℕ, ∀ {α : Type} [DecidableEq α] (l : List α) (x : α → ℝ) (k c : ℕ),
    (condBernoulli l x k c).cost e ≤ (K * (l.length + 1) * (c + 1) ^ (e + 1) : ℕ) := by
  obtain ⟨K, hK⟩ := realCoin_cost e
  refine ⟨K, fun {α} _ l x k c => ?_⟩
  classical
  set B : ℝ≥0∞ := ((K * (c + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) with hB
  let body : List α × ℕ × Finset α → Rand ((List α × ℕ × Finset α) ⊕ Finset α) := fun st => match st with
    | ⟨l, k, S⟩ => match l with
      | [] => .pure (.inr S)
      | a :: rest =>
        .bind (realCoin (x a * ((rest.map x : Multiset ℝ).esymm (k - 1)) / ((a :: rest).map x : Multiset ℝ).esymm k)
          c) fun b =>
          .pure (.inl (if b ∧ 0 < k then (rest, k - 1, insert a S) else (rest, k, S)))
  have hΦ : ∀ st, costOp (cbD x c) (fun st => (body st).cost e) (fun st => (st.1.length : ℝ≥0∞) * B) st ≤
      (st.1.length : ℝ≥0∞) * B := by
    rintro ⟨l', k', S'⟩
    unfold costOp
    rw [tsum_sum_type]
    cases l' with
    | nil => simp [body, cost_pure, cbD_nil]
    | cons a rest =>
      simp only [cbD_cons, Sum.elim_inl, Sum.elim_inr, mul_zero, tsum_zero, add_zero]
      have hcost : (body (a :: rest, k', S')).cost e ≤ B := by
        simp only [body, cost_bind, cost_pure, mul_zero, tsum_zero, add_zero]
        exact (hK _ c).trans (by rw [hB])
      have hsum : ∑' s : List α × ℕ × Finset α, (∑' b : Bool, (realCoin (incl x a rest k') c).dist b *
          (if (Sum.inl s : (List α × ℕ × Finset α) ⊕ Finset α) =
            Sum.inl (if b = true ∧ 0 < k' then (rest, k' - 1, insert a S') else (rest, k', S')) then 1 else 0)) *
          ((s.1.length : ℝ≥0∞) * B) = (rest.length : ℝ≥0∞) * B := by
        simp_rw [← ENNReal.tsum_mul_right]
        rw [ENNReal.tsum_comm]
        simp_rw [mul_assoc, ENNReal.tsum_mul_left]
        have : ∀ b : Bool, ∑' s : List α × ℕ × Finset α, (if (Sum.inl s : (List α × ℕ × Finset α) ⊕ Finset α) =
            Sum.inl (if b = true ∧ 0 < k' then (rest, k' - 1, insert a S') else (rest, k', S')) then 1 else 0) *
            ((s.1.length : ℝ≥0∞) * B) = (rest.length : ℝ≥0∞) * B := by
          intro b
          rw [tsum_eq_single (if b = true ∧ 0 < k' then (rest, k' - 1, insert a S') else (rest, k', S'))
            (fun s hs => by simp [hs])]
          by_cases hb : b = true ∧ 0 < k' <;> simp [hb]
        simp_rw [this]
        rw [ENNReal.tsum_mul_right, tsum_bool, add_comm, realCoin_mass, one_mul]
      rw [hsum]
      calc (body (a :: rest, k', S')).cost e + (rest.length : ℝ≥0∞) * B ≤ B + (rest.length : ℝ≥0∞) * B := by
            gcongr
        _ = ((a :: rest).length : ℝ≥0∞) * B := by simp; ring
  have h := iterCost_le_of_super (cbD x c) (fun st => (body st).cost e) _ hΦ (l, k, ∅)
  rw [condBernoulli, cost_iter]
  refine h.trans ?_
  simp only [hB]
  push_cast
  calc (l.length : ℝ≥0∞) * (K * (c + 1) ^ (e + 1)) ≤ ((l.length : ℝ≥0∞) + 1) * (K * (c + 1) ^ (e + 1)) := by
        gcongr; exact le_self_add
    _ = (K * (l.length + 1) * (c + 1) ^ (e + 1)) := by ring

theorem condBernoulli_dist {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (x : α → ℝ) (hx : ∀ a, 0 < x a)
    (k : ℕ) (hk : k ≤ l.length) (c : ℕ) (S : Finset α) :
    (condBernoulli l x k c).dist S =
      if S ⊆ l.toFinset ∧ S.card = k then
        ENNReal.ofReal ((∏ j ∈ S, x j) / ((l.map x : Multiset ℝ).esymm k))
      else 0 :=
  condBernoulli_dist_aux x c l hl hx k hk S

theorem condBernoulli_cost (e : ℕ) : ∃ K : ℕ, ∀ {α : Type} [DecidableEq α] (l : List α) (x : α → ℝ) (k c : ℕ),
    (condBernoulli l x k c).cost e ≤ (K * (l.length + 1) * (c + 1) ^ (e + 1) : ℕ) :=
  condBernoulli_cost_aux e

/-! ### Total masses -/


theorem mass_map {α β : Type} (f : α → β) (p : Rand α) : (map f p).mass = p.mass := by
  rw [mass, mass]
  simp_rw [dist_map]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  rw [ENNReal.tsum_mul_left]
  have : ∑' b, (pure (f a) : Rand β).dist b = 1 := by
    have := tsum_dist_pure_mul (f a) (fun _ => (1 : ℝ≥0∞)); simpa using this
  rw [this, mul_one]

theorem mass_bind_eq {α β : Type} (p : Rand α) (k : α → Rand β) :
    (bind p k).mass = ∑' a, p.dist a * (k a).mass := by
  rw [mass]
  simp_rw [dist_bind]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  rw [ENNReal.tsum_mul_left, mass]

theorem mass_bind {α β : Type} (p : Rand α) (k : α → Rand β) (hk : ∀ a, (k a).mass = 1) :
    (bind p k).mass = p.mass := by
  rw [mass, mass]
  simp_rw [dist_bind]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  rw [ENNReal.tsum_mul_left]
  have := hk a; rw [mass] at this; rw [this, mul_one]

theorem mass_work (c s : ℕ) : (work c s).mass = 1 := by
  rw [mass, tsum_unit, dist_work]

theorem mass_pure {α : Type} (a : α) : (pure a : Rand α).mass = 1 := by
  have := tsum_dist_pure_mul a (fun _ => (1 : ℝ≥0∞)); simpa [mass] using this

theorem mass_loop {α : Type} (p : Rand (Option α)) (hp : p.mass = 1) (h : p.dist none < 1) : (loop p).mass = 1 := by
  rw [mass]
  simp_rw [dist_loop]
  rw [ENNReal.tsum_mul_right]
  have hsum : ∑' a, p.dist (some a) = 1 - p.dist none := by
    have := hp; rw [mass, tsum_option] at this
    exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (this ▸ le_self_add))
      (by rw [add_comm]; exact this)
  rw [hsum]
  refine ENNReal.mul_inv_cancel ?_ (ENNReal.sub_ne_top ENNReal.one_ne_top)
  simpa [tsub_eq_zero_iff_le] using h


theorem uniform_mass {α : Type} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) : (uniform s).mass = 1 := by
  rw [mass]
  simp_rw [uniform_dist s hs]
  rw [tsum_eq_sum (s := s) (fun a ha => by simp [ha])]
  rw [Finset.sum_ite_of_true (fun a ha => ha), Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by simpa using hs.ne_empty) (by simp)

end Rand

end RegularSampling
