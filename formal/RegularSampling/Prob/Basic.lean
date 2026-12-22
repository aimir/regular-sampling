/-
  Basic exact samplers from fair coins: uniform integers and uniform elements of a finite set, rational Bernoulli
  coins, coins with a real bias (by lazy comparison with a uniform real), and the conditional-Bernoulli law of a
  k-subset. Correctness and cost theorems are skeleton leaves.
-/
import RegularSampling.Prob.Rand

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

/-! ### Skeleton leaves (milestone M2) -/

theorem bernoulli_dist (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (b : Bool) :
    (bernoulli q).dist b = ENNReal.ofReal (if b then (q : ℝ) else 1 - q) := by
  sorry

theorem bernoulli_cost (e : ℕ) (q : ℚ) : (bernoulli q).cost e ≤ 4 * ((bitSize q + 1) ^ (e + 1) : ℕ) := by
  sorry

theorem bernoulliPow_dist (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (i : ℕ) :
    (bernoulliPow q i).dist true = ENNReal.ofReal ((q : ℝ) ^ i) ∧ (bernoulliPow q i).mass = 1 := by
  sorry

theorem bernoulliPow_cost (e : ℕ) (q : ℚ) (i : ℕ) :
    (bernoulliPow q i).cost e ≤ i * 4 * ((bitSize q + 1) ^ (e + 1) : ℕ) := by
  sorry

theorem uniform_dist {α : Type} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) (a : α) :
    (uniform s).dist a = if a ∈ s then ((s.card : ℝ≥0∞))⁻¹ else 0 := by
  sorry

theorem uniform_cost {α : Type} (e : ℕ) (s : Finset α) (hs : s.Nonempty) :
    (uniform s).cost e ≤ 4 * ((Nat.log2 s.card + 2) ^ (e + 1) : ℕ) := by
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

/-- Results of injective maps. -/
theorem map_dist_injective {α β : Type} [DecidableEq β] (f : α → β) (hf : Function.Injective f) (p : Rand α)
    (a : α) : (map f p).dist (f a) = p.dist a := by
  sorry

theorem map_cost {α β : Type} (e : ℕ) (f : α → β) (p : Rand α) : (map f p).cost e = p.cost e := by
  sorry

end Rand

end RegularSampling
