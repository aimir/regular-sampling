/-
  Lemma BASE, memoization keys: the count `gc` depends only on the degree histogram (`gc_hist`); histograms of values
  below `V` are coded by stars and bars (`code`, decoded by `decodeH`), and the count of a histogram is taken at its
  sorted vector (`gcH`). The recursion over masks then runs on histograms (`gcH_succ`).
-/
import RegularSampling.Graph.BaseCount

namespace RegularSampling

namespace BaseCount

open Finset

/-! ### Histograms -/

/-- The degree histogram: how many vertices have degree `v`. -/
def hist {k : ℕ} (y : Fin k → ℕ) (v : ℕ) : ℕ := (univ.filter fun i => y i = v).card

/-- **The count depends only on the histogram.** -/
theorem gc_hist {k : ℕ} {y z : Fin k → ℕ} (h : ∀ v, hist y v = hist z v) : gc k y = gc k z := by
  classical
  have fe : ∀ c, {a // y a = c} ≃ {b // z b = c} := fun c => Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype]; exact h c)
  let e : Fin k ≃ Fin k := Equiv.ofFiberEquiv fe
  have he : z ∘ e = y := funext fun a => Equiv.ofFiberEquiv_map fe a
  rw [← he, gc_perm]

theorem gc_hist' {k k' : ℕ} (hk : k' = k) {y : Fin k → ℕ} {z : Fin k' → ℕ}
    (h : ∀ v, hist z v = hist y v) : gc k' z = gc k y := by
  subst hk; exact gc_hist h

/-! ### Stars and bars -/

/-- `2^a − 1`, as `a` ones. -/
def ones : ℕ → ℕ
  | 0 => 0
  | a + 1 => 2 * ones a + 1

theorem ones_add_one (a : ℕ) : ones a + 1 = 2 ^ a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [ones, pow_succ]; omega

/-- The code of a histogram on the values `0, …, V − 1`: `h 0` ones, a zero, `h 1` ones, a zero, … (from the low bits). -/
def code : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | V + 1, h => ones (h 0) + 2 ^ (h 0 + 1) * code V (fun v => h (v + 1))

/-- The number of trailing one bits. -/
def tOnes (c : ℕ) : ℕ := if c % 2 = 1 then tOnes (c / 2) + 1 else 0
decreasing_by omega

/-- Decoding a histogram. -/
def decodeH : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | V + 1, c, v => if v = 0 then tOnes c else decodeH V (c / 2 ^ (tOnes c + 1)) (v - 1)

theorem tOnes_code (a x : ℕ) : tOnes (ones a + 2 ^ (a + 1) * x) = a := by
  induction a generalizing x with
  | zero =>
    rw [tOnes]
    simp only [ones, zero_add, pow_one]
    rw [if_neg (by omega)]
  | succ a ih =>
    rw [tOnes]
    have e : 2 ^ (a + 1 + 1) * x = 2 * (2 ^ (a + 1) * x) := by rw [pow_succ]; ring
    have h1 : (ones (a + 1) + 2 ^ (a + 1 + 1) * x) % 2 = 1 := by rw [ones, e]; omega
    have h3 : (ones (a + 1) + 2 ^ (a + 1 + 1) * x) / 2 = ones a + 2 ^ (a + 1) * x := by rw [ones, e]; omega
    rw [if_pos h1, h3, ih]

theorem div_code (a x : ℕ) : (ones a + 2 ^ (a + 1) * x) / 2 ^ (a + 1) = x := by
  have h2 := ones_add_one a
  have hp : 0 < 2 ^ (a + 1) := by positivity
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (by rw [pow_succ]; omega), zero_add]

/-- **Decoding inverts coding** on the values below `V`. -/
theorem decodeH_code : ∀ (V : ℕ) (h : ℕ → ℕ) (v : ℕ), v < V → decodeH V (code V h) v = h v
  | 0, _, _, hv => absurd hv (Nat.not_lt_zero _)
  | V + 1, h, v, hv => by
    rw [decodeH, code, tOnes_code]
    split_ifs with h0
    · subst h0; rfl
    · rw [div_code, decodeH_code V _ (v - 1) (by omega)]
      congr 1; omega

/-- The total count `Σ_{v < V} h v`. -/
def tot (V : ℕ) (h : ℕ → ℕ) : ℕ := ∑ v ∈ Finset.range V, h v

theorem code_lt : ∀ (V : ℕ) (h : ℕ → ℕ), code V h < 2 ^ (V + tot V h)
  | 0, _ => by simp [code]
  | V + 1, h => by
    have ih := code_lt V (fun v => h (v + 1))
    have ht : tot (V + 1) h = h 0 + tot V (fun v => h (v + 1)) := by
      unfold tot; rw [Finset.sum_range_succ']; ring
    rw [code, ht]
    have h2 := ones_add_one (h 0)
    have e : 2 ^ (V + 1 + (h 0 + tot V fun v => h (v + 1))) =
        2 ^ (h 0 + 1) * 2 ^ (V + tot V fun v => h (v + 1)) := by rw [← pow_add]; congr 1; ring
    rw [e]
    have h3 : code V (fun v => h (v + 1)) + 1 ≤ 2 ^ (V + tot V fun v => h (v + 1)) := ih
    have h4 := Nat.mul_le_mul_left (2 ^ (h 0 + 1)) h3
    rw [Nat.mul_add, mul_one, pow_succ] at h4
    rw [pow_succ]
    omega

/-! ### Sorted vectors -/

/-- The sorted list with histogram `h` on the values below `V`. -/
def canonList (V : ℕ) (h : ℕ → ℕ) : List ℕ := (List.range V).flatMap fun v => List.replicate (h v) v

/-- The sorted vector with histogram `h`. -/
def canonVec (V : ℕ) (h : ℕ → ℕ) : Fin (canonList V h).length → ℕ := fun i => (canonList V h).get i

theorem card_filter_get (l : List ℕ) (v : ℕ) : (univ.filter fun i : Fin l.length => l.get i = v).card = l.count v := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Finset.card_filter]
    show (∑ i : Fin (l.length + 1), if (a :: l).get i = v then 1 else 0) = List.count v (a :: l)
    rw [Fin.sum_univ_succ, List.count_cons, ← ih, Finset.card_filter]
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    by_cases ha : a = v
    · simp [ha]; ring
    · simp [ha]

theorem count_canonList (V : ℕ) (h : ℕ → ℕ) (v : ℕ) : (canonList V h).count v = if v < V then h v else 0 := by
  unfold canonList
  rw [List.count_flatMap]
  rw [show (List.count v ∘ fun v => List.replicate (h v) v) = fun u => (List.replicate (h u) u).count v from rfl,
    sum_range_list]
  simp only [List.count_replicate]
  split_ifs with hv
  · rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu]) (fun h' => absurd (Finset.mem_range.2 hv) h')]
    simp
  · refine Finset.sum_eq_zero fun u hu => ?_
    have : u ≠ v := fun e => hv (e ▸ Finset.mem_range.1 hu)
    simp [this]

theorem hist_canonVec (V : ℕ) (h : ℕ → ℕ) (v : ℕ) : hist (canonVec V h) v = if v < V then h v else 0 := by
  unfold hist canonVec
  rw [card_filter_get, count_canonList]

theorem length_canonList (V : ℕ) (h : ℕ → ℕ) : (canonList V h).length = tot V h := by
  unfold canonList tot
  rw [List.length_flatMap, sum_range_list (k := V) (fun u => (List.replicate (h u) u).length)]
  simp

/-- The count of a histogram, at its sorted vector. -/
def gcH (V : ℕ) (h : ℕ → ℕ) : ℕ := gc (canonList V h).length (canonVec V h)

theorem tot_hist {k : ℕ} {V : ℕ} (y : Fin k → ℕ) (hy : ∀ i, y i < V) : tot V (hist y) = k := by
  unfold tot hist
  rw [← Finset.card_eq_sum_card_fiberwise (f := y) (s := univ) (t := Finset.range V) (fun i _ => by
    simpa using hy i)]
  simp

/-- **A vector's count is its histogram's.** -/
theorem gcH_hist {k V : ℕ} (y : Fin k → ℕ) (hy : ∀ i, y i < V) : gcH V (hist y) = gc k y := by
  unfold gcH
  refine gc_hist' (by rw [length_canonList, tot_hist y hy]) fun v => ?_
  rw [hist_canonVec]
  split_ifs with hv
  · rfl
  · symm
    unfold hist
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ e; exact hv (e ▸ hy i)

/-! ### The recursion on histograms -/

/-- The sorted vector with histogram `h`, as a vector of length `k`. -/
def canonN (V : ℕ) (h : ℕ → ℕ) (k : ℕ) : Fin k → ℕ := fun i => (canonList V h).getD i 0

theorem card_filter_getD (l : List ℕ) {k : ℕ} (hk : l.length = k) (v : ℕ) :
    (univ.filter fun i : Fin k => l.getD i 0 = v).card = l.count v := by
  subst hk
  rw [← card_filter_get]
  congr 1
  ext i
  simp [List.getD_eq_getElem]

theorem hist_canonN (V : ℕ) (h : ℕ → ℕ) {k : ℕ} (hk : tot V h = k) (v : ℕ) :
    hist (canonN V h k) v = if v < V then h v else 0 := by
  unfold hist canonN
  rw [card_filter_getD _ (by rw [length_canonList, hk]), count_canonList]

theorem canonList_lt (V : ℕ) (h : ℕ → ℕ) : ∀ x ∈ canonList V h, x < V := by
  intro x hx
  unfold canonList at hx
  simp only [List.mem_flatMap, List.mem_range, List.mem_replicate] at hx
  obtain ⟨u, hu, -, rfl⟩ := hx
  exact hu

theorem canonN_lt (V : ℕ) (h : ℕ → ℕ) {k : ℕ} (hk : tot V h = k) (hV : 0 < V) (i : Fin k) : canonN V h k i < V := by
  unfold canonN
  have hi : (i : ℕ) < (canonList V h).length := by rw [length_canonList, hk]; exact i.2
  rw [List.getD_eq_getElem _ _ hi]
  exact canonList_lt V h _ (List.getElem_mem hi)

/-- The count of a histogram, at its sorted vector. -/
def gcHN (V : ℕ) (h : ℕ → ℕ) : ℕ := gc (tot V h) (canonN V h (tot V h))

/-- **A vector's count is its histogram's.** -/
theorem gcHN_hist {k V : ℕ} (y : Fin k → ℕ) (hy : ∀ i, y i < V) : gcHN V (hist y) = gc k y := by
  unfold gcHN
  refine gc_hist' (tot_hist y hy) fun v => ?_
  rw [hist_canonN V _ rfl]
  split_ifs with hv
  · rfl
  · symm
    unfold hist
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ e; exact hv (e ▸ hy i)

theorem dec_lt {k V : ℕ} {y : Fin (k + 1) → ℕ} (hy : ∀ i, y i < V) (S : Finset (Fin k)) (i : Fin k) : dec y S i < V := by
  unfold dec; have := hy i.succ; omega

/-- **The recursion on histograms**: the count of a histogram of `k + 1` values is the sum, over the masks of the rest
of its sorted vector `w`, of the counts of the histograms of `dec w S`. -/
theorem gcHN_succ (V : ℕ) (hV : 0 < V) (h : ℕ → ℕ) {k : ℕ} (hk : tot V h = k + 1) :
    gcHN V h = ∑ mask ∈ Finset.range (2 ^ k),
      if (maskSet k mask).card = canonN V h (k + 1) 0 ∧ ∀ i ∈ maskSet k mask, 1 ≤ canonN V h (k + 1) i.succ then
        gcHN V (hist (dec (canonN V h (k + 1)) (maskSet k mask))) else 0 := by
  have hw : ∀ i, canonN V h (k + 1) i < V := canonN_lt V h hk hV
  have e1 : gcHN V h = gc (k + 1) (canonN V h (k + 1)) := by
    unfold gcHN; rw [hk]
  rw [e1, gc_succ_masks]
  refine Finset.sum_congr rfl fun mask _ => ?_
  unfold wt
  split_ifs
  · rw [gcHN_hist _ (dec_lt hw _)]
  · rfl

end BaseCount

end RegularSampling
