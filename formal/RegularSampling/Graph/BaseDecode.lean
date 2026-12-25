/-
  Lemma BASE, the machine's view of the counting (full_proof.md I.8).

  * `decList`: decoding a code by scanning its bits from the low end; each one bit contributes the number of zero
    bits before it (if below `V`). On a code it returns the sorted vector of the histogram (`decList_canon`); one more
    bit appends at most one value (`decList_succ`), which is the machine's decoding loop.
  * `tval V c`: the count of the vector decoded from `c`. The table of the machine holds these values; the count of a
    vector of length `k + 1` is a sum over masks of table values at the codes of the children (`tval_succ`).
  * ℕ-indexed vectors (`gcN`, `decN`, `wtN`): the mask recursion and unranking without dependent types.
  * `pickSt`: picking by cumulative weights as a left-to-right scan over the masks.
  * `encOff`: the bit positions of the edges of a graph on positions `t, t + 1, …` (through a position map `P`);
    one unranking step writes the edges at its vertex and moves to the next offset (`encOff_ext`).
-/
import RegularSampling.Graph.BaseCode

namespace RegularSampling

namespace BaseCount

open Finset

/-! ### Decoding by a bit scan -/

/-- Decoding the low `p` bits of `c` with `z` zero bits seen: a one bit appends `z` (if `z < V`). -/
def decList (V : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | p + 1, c, z => if c % 2 = 1 then (if z < V then z :: decList V p (c / 2) z else decList V p (c / 2) z)
      else decList V p (c / 2) (z + 1)

theorem decList_zero_c (V : ℕ) : ∀ p z, decList V p 0 z = []
  | 0, _ => rfl
  | p + 1, z => by rw [decList, if_neg (by norm_num), Nat.zero_div, decList_zero_c V p]

theorem decList_ones (V : ℕ) {z : ℕ} (hz : z < V) (x N : ℕ) : ∀ a,
    decList V (a + 1 + N) (ones a + 2 ^ (a + 1) * x) z = List.replicate a z ++ decList V N x (z + 1)
  | 0 => by
    rw [show 0 + 1 + N = N + 1 by omega, decList]
    have h1 : (ones 0 + 2 ^ (0 + 1) * x) % 2 = 0 := by simp only [ones, zero_add, pow_one]; omega
    have h2 : (ones 0 + 2 ^ (0 + 1) * x) / 2 = x := by simp only [ones, zero_add, pow_one]; omega
    rw [if_neg (by omega), h2]; rfl
  | a + 1 => by
    rw [show a + 1 + 1 + N = (a + 1 + N) + 1 by omega, decList]
    have e : 2 ^ (a + 1 + 1) * x = 2 * (2 ^ (a + 1) * x) := by rw [pow_succ]; ring
    have h1 : (ones (a + 1) + 2 ^ (a + 1 + 1) * x) % 2 = 1 := by rw [ones, e]; omega
    have h3 : (ones (a + 1) + 2 ^ (a + 1 + 1) * x) / 2 = ones a + 2 ^ (a + 1) * x := by rw [ones, e]; omega
    rw [if_pos h1, if_pos hz, h3, decList_ones V hz x N a, List.replicate_succ, List.cons_append]

/-- **Decoding a code** with enough bits gives its histogram's values in order. -/
theorem decList_code (V : ℕ) : ∀ (V' : ℕ) (h : ℕ → ℕ) (z N : ℕ), z + V' ≤ V → V' + tot V' h ≤ N →
    decList V N (code V' h) z = (List.range V').flatMap fun v => List.replicate (h v) (z + v)
  | 0, h, z, N, _, _ => by simp [code, decList_zero_c]
  | V' + 1, h, z, N, hz, hN => by
    have ht : tot (V' + 1) h = h 0 + tot V' (fun v => h (v + 1)) := by
      unfold tot; rw [Finset.sum_range_succ']; ring
    rw [ht] at hN
    obtain ⟨N', rfl⟩ : ∃ N', N = h 0 + 1 + N' := ⟨N - (h 0 + 1), by omega⟩
    rw [code, decList_ones V (by omega) _ _ (h 0), decList_code V V' _ (z + 1) N' (by omega) (by omega),
      List.range_succ_eq_map, List.flatMap_cons, add_zero]
    congr 1
    rw [List.flatMap_map]
    refine List.flatMap_congr fun v _ => ?_
    simp only [Function.comp, Nat.succ_eq_add_one]
    congr 1; omega

theorem decList_canon (V : ℕ) (h : ℕ → ℕ) (ht : tot V h ≤ V) : decList V (2 * V) (code V h) 0 = canonList V h := by
  rw [decList_code V V h 0 (2 * V) (by omega) (by omega)]
  simp [canonList]

theorem decList_lt (V : ℕ) : ∀ (p c z : ℕ), ∀ x ∈ decList V p c z, x < V
  | 0, _, _, x, hx => by simp [decList] at hx
  | p + 1, c, z, x, hx => by
    rw [decList] at hx
    split_ifs at hx with h1 h2
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact h2
      · exact decList_lt V p _ _ x hx
    · exact decList_lt V p _ _ x hx
    · exact decList_lt V p _ _ x hx

theorem decList_length_le (V : ℕ) : ∀ (p c z : ℕ), (decList V p c z).length ≤ p
  | 0, _, _ => by simp [decList]
  | p + 1, c, z => by
    rw [decList]
    have := decList_length_le V p (c / 2) z
    have := decList_length_le V p (c / 2) (z + 1)
    split_ifs <;> simp <;> omega

/-- The number of zero bits among the low `p` bits of `c`. -/
def zc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | p + 1, c => (if c % 2 = 1 then 0 else 1) + zc p (c / 2)

theorem div_two_pow_div (c p : ℕ) : c / 2 / 2 ^ p = c / 2 ^ (p + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]

theorem zc_succ : ∀ (p c : ℕ), zc (p + 1) c = zc p c + (if c / 2 ^ p % 2 = 1 then 0 else 1)
  | 0, c => by simp [zc]
  | p + 1, c => by
    rw [zc, zc_succ p (c / 2), zc, div_two_pow_div]; ring

/-- **One more bit** appends at most one value. -/
theorem decList_succ (V : ℕ) : ∀ (p c z : ℕ), decList V (p + 1) c z =
    decList V p c z ++ (if c / 2 ^ p % 2 = 1 ∧ z + zc p c < V then [z + zc p c] else [])
  | 0, c, z => by
    simp only [decList, zc, pow_zero, Nat.div_one, add_zero]
    split_ifs <;> simp_all
  | p + 1, c, z => by
    rw [decList]
    conv_rhs => rw [decList]
    rw [decList_succ V p (c / 2) z, decList_succ V p (c / 2) (z + 1), zc, ← div_two_pow_div]
    by_cases hc : c % 2 = 1
    · by_cases hz : z < V
      · simp only [hc, hz, if_true, zero_add, List.cons_append]
      · simp only [hc, hz, if_true, if_false, zero_add]
    · simp only [hc, if_false, Nat.add_assoc]

/-! ### Counts of decoded lists -/

/-- The count of an ℕ-indexed vector of length `k`. -/
def gcN (k : ℕ) (w : ℕ → ℕ) : ℕ := gc k fun i => w i

/-- The count of the vector decoded from `c` (the table entry at `c`). -/
def tval (V c : ℕ) : ℕ := gcN (decList V (2 * V) c 0).length fun i => (decList V (2 * V) c 0).getD i 0

theorem gcN_congr {k : ℕ} {w w' : ℕ → ℕ} (h : ∀ i < k, w i = w' i) : gcN k w = gcN k w' := by
  unfold gcN; congr 1; funext i; exact h i i.2

theorem gcN_length {L : List ℕ} {k : ℕ} (hk : L.length = k) :
    gcN L.length (fun i => L.getD i 0) = gcN k (fun i => L.getD i 0) := by rw [hk]

/-- **The table entry at a code** is the count of the histogram's vectors. -/
theorem tval_code {V k : ℕ} (z : Fin k → ℕ) (hz : ∀ i, z i < V) (hk : k ≤ V) : tval V (code V (hist z)) = gc k z := by
  unfold tval
  rw [decList_canon V _ (by rw [tot_hist z hz]; exact hk)]
  rw [← gcH_hist z hz]
  unfold gcN gcH canonVec
  congr 1
  funext i
  dsimp only
  rw [List.getD_eq_getElem _ _ i.2]
  rfl

/-! ### The mask recursion on ℕ-indexed vectors -/

/-- The number of set bits among the low `k`. -/
def pc (k mask : ℕ) : ℕ := ∑ i ∈ range k, mask / 2 ^ i % 2

/-- The rest's degrees after joining vertex `0` to the mask. -/
def decN (w : ℕ → ℕ) (mask : ℕ) : ℕ → ℕ := fun i => w (i + 1) - mask / 2 ^ i % 2

/-- The weight of a mask. -/
def wtN (k : ℕ) (w : ℕ → ℕ) (mask : ℕ) : ℕ :=
  if pc k mask = w 0 ∧ ∀ i < k, mask / 2 ^ i % 2 = 1 → 1 ≤ w (i + 1) then gcN k (decN w mask) else 0

theorem bit_le_one (m i : ℕ) : m / 2 ^ i % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))

theorem testBit_toNat (m i : ℕ) : (if m.testBit i = true then 1 else 0) = m / 2 ^ i % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have := bit_le_one m i
  by_cases h : m / 2 ^ i % 2 = 1
  · simp [h]
  · simp only [h, decide_false]; simp; omega

theorem card_maskSet (k mask : ℕ) : (maskSet k mask).card = pc k mask := by
  unfold maskSet pc
  rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range (fun i => mask / 2 ^ i % 2) k]
  exact Finset.sum_congr rfl fun i _ => testBit_toNat mask i

theorem dec_eq (k : ℕ) (w : ℕ → ℕ) (mask : ℕ) :
    dec (fun i : Fin (k + 1) => w i) (maskSet k mask) = fun i : Fin k => decN w mask i := by
  funext i
  unfold dec decN
  simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
  rw [testBit_toNat]

theorem wt_eq (k : ℕ) (w : ℕ → ℕ) (mask : ℕ) : wt k (fun i : Fin (k + 1) => w i) mask = wtN k w mask := by
  have hc : ((maskSet k mask).card = w 0 ∧ ∀ i ∈ maskSet k mask, 1 ≤ w (i.succ : Fin (k + 1))) ↔
      (pc k mask = w 0 ∧ ∀ i < k, mask / 2 ^ i % 2 = 1 → 1 ≤ w (i + 1)) := by
    rw [card_maskSet]
    refine and_congr Iff.rfl ⟨fun h i hi hb => ?_, fun h i hi => ?_⟩
    · have := h ⟨i, hi⟩ (by
        simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_eq_decide_div_mod_eq]
        simpa using hb)
      simpa using this
    · simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_eq_decide_div_mod_eq,
        decide_eq_true_eq] at hi
      simpa using h i i.2 hi
  unfold wt wtN
  split_ifs with h1 h2 h2
  · rw [dec_eq]; rfl
  · exact absurd (hc.1 h1) h2
  · exact absurd (hc.2 h2) h1
  · rfl

/-- **The mask recursion** on ℕ-indexed vectors. -/
theorem gcN_succ (k : ℕ) (w : ℕ → ℕ) : gcN (k + 1) w = ∑ mask ∈ range (2 ^ k), wtN k w mask := by
  unfold gcN
  rw [gc_succ_masks]
  exact Finset.sum_congr rfl fun mask _ => wt_eq k w mask

theorem hist_eq_sum {k : ℕ} (f : ℕ → ℕ) (v : ℕ) :
    hist (fun (i : Fin k) => f i) v = ∑ i ∈ range k, if f i = v then 1 else 0 := by
  unfold hist
  rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range (fun i => if f i = v then 1 else 0) k]

/-- The weight of a mask read in the table. -/
def wtT (V k : ℕ) (w : ℕ → ℕ) (mask : ℕ) : ℕ :=
  if pc k mask = w 0 ∧ ∀ i < k, mask / 2 ^ i % 2 = 1 → 1 ≤ w (i + 1) then
    tval V (code V (hist (fun (i : Fin k) => decN w mask i))) else 0

theorem decN_lt {V : ℕ} {w : ℕ → ℕ} {k : ℕ} (hw : ∀ i < k + 1, w i < V) (mask : ℕ) :
    ∀ i : Fin k, decN w mask i < V := fun i => by
  unfold decN; have := hw (i + 1) (by omega); omega

theorem wtN_eq_wtT {V k : ℕ} {w : ℕ → ℕ} (hw : ∀ i < k + 1, w i < V) (hk : k ≤ V) (mask : ℕ) :
    wtN k w mask = wtT V k w mask := by
  unfold wtN wtT
  split_ifs
  · rw [tval_code _ (decN_lt hw mask) hk]; rfl
  · rfl

/-- **The table recursion**: the count of a decoded vector of length `k + 1` is the sum over the masks of the table
entries at the codes of the children. -/
theorem tval_succ {V c k : ℕ} (hl : (decList V (2 * V) c 0).length = k + 1) (hk : k ≤ V) :
    tval V c = ∑ mask ∈ range (2 ^ k), wtT V k (fun i => (decList V (2 * V) c 0).getD i 0) mask := by
  unfold tval
  rw [gcN_length hl, gcN_succ]
  refine Finset.sum_congr rfl fun mask _ => wtN_eq_wtT (fun i hi => ?_) hk mask
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact decList_lt V _ _ _ _ (List.getElem_mem _)

theorem tval_nil {V c : ℕ} (hl : (decList V (2 * V) c 0).length = 0) : tval V c = 1 := by
  unfold tval; rw [hl]; rfl

/-! ### Unranking on ℕ-indexed vectors -/

theorem unrankN_succ (k : ℕ) (w : ℕ → ℕ) (r : ℕ) :
    unrank (k + 1) (fun i => w i) r = ext (maskSet k (pick (List.range (2 ^ k)) (wtN k w) r).1)
      (unrank k (fun i => decN w (pick (List.range (2 ^ k)) (wtN k w) r).1 i)
        (pick (List.range (2 ^ k)) (wtN k w) r).2) := by
  rw [unrank_succ]
  have hw : wt k (fun i : Fin (k + 1) => w i) = wtN k w := funext (wt_eq k w)
  rw [hw, dec_eq]

theorem pick_validN {k : ℕ} {w : ℕ → ℕ} {r : ℕ} (h : r < gcN (k + 1) w) :
    (pick (List.range (2 ^ k)) (wtN k w) r).2 < gcN k (decN w (pick (List.range (2 ^ k)) (wtN k w) r).1) := by
  have h' : r < gc (k + 1) (fun i : Fin (k + 1) => w i) := h
  have := (pick_valid h').2.2
  have hw : wt k (fun i : Fin (k + 1) => w i) = wtN k w := funext (wt_eq k w)
  rw [hw, dec_eq] at this
  exact this

/-! ### Picking as a scan -/

theorem pick_append (w : ℕ → ℕ) : ∀ (l₁ l₂ : List ℕ) (r : ℕ), pick (l₁ ++ l₂) w r =
    if r < (l₁.map w).sum then pick l₁ w r else pick l₂ w (r - (l₁.map w).sum)
  | [], l₂, r => by simp [pick]
  | a :: l₁, l₂, r => by
    simp only [List.cons_append, pick, List.map_cons, List.sum_cons]
    rw [pick_append w l₁ l₂]
    split_ifs <;> first | rfl | (exfalso; omega) | rw [Nat.sub_sub]

/-- The scan's state after the masks below `q`: found (`1`, the mask, the rest of `r`) or not (`0`, `0`, what is left
of `r`). -/
def pickSt (w : ℕ → ℕ) (r q : ℕ) : ℕ × ℕ × ℕ :=
  if r < ((List.range q).map w).sum then (1, (pick (List.range q) w r).1, (pick (List.range q) w r).2)
  else (0, 0, r - ((List.range q).map w).sum)

/-- One step of the scan at mask `q` of weight `x`. -/
def pickStep (s : ℕ × ℕ × ℕ) (q x : ℕ) : ℕ × ℕ × ℕ :=
  if s.1 = 0 then (if s.2.2 < x then (1, q, s.2.2) else (0, s.2.1, s.2.2 - x)) else s

theorem pickSt_zero (w : ℕ → ℕ) (r : ℕ) : pickSt w r 0 = (0, 0, r) := by simp [pickSt]

theorem pickSt_succ (w : ℕ → ℕ) (r q : ℕ) : pickSt w r (q + 1) = pickStep (pickSt w r q) q (w q) := by
  unfold pickSt pickStep
  rw [List.range_succ, pick_append, List.map_append, List.sum_append]
  simp only [pick, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  generalize ((List.range q).map w).sum = S
  by_cases h1 : r < S
  · rw [if_pos h1, if_pos (by omega), if_pos h1]; simp
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : r - S < w q
    · rw [if_pos (by omega), if_pos h2, if_pos h2]; simp
    · rw [if_neg (by omega), if_neg h2]; simp; omega

theorem pickSt_found {k : ℕ} {w : ℕ → ℕ} {r : ℕ} (h : r < gcN (k + 1) w) :
    pickSt (wtN k w) r (2 ^ k) =
      (1, (pick (List.range (2 ^ k)) (wtN k w) r).1, (pick (List.range (2 ^ k)) (wtN k w) r).2) := by
  unfold pickSt
  rw [sum_range_list, ← gcN_succ, if_pos h]

/-! ### Edges at an offset -/

/-- The bit positions of the edges of a graph on `Fin k`, at offset `t` through the position map `P`. -/
def encOff (P : ℕ → ℕ) (n t : ℕ) {k : ℕ} (G : Fin k → Fin k → Bool) : ℕ :=
  ∑ a : Fin k, ∑ b : Fin k, (G a b).toNat * 2 ^ (P (t + a) * n + P (t + b))

/-- The edges between position `t` and the positions `t + 1 + i` of the mask's set bits `i < k`. -/
def edgesN (P : ℕ → ℕ) (n t k mask : ℕ) : ℕ :=
  ∑ i ∈ range k, mask / 2 ^ i % 2 * (2 ^ (P t * n + P (t + 1 + i)) + 2 ^ (P (t + 1 + i) * n + P t))

theorem decide_maskSet (k mask : ℕ) (i : Fin k) : (decide (i ∈ maskSet k mask)).toNat = mask / 2 ^ (i : ℕ) % 2 := by
  rw [← testBit_toNat]
  simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and]
  cases mask.testBit i <;> rfl

/-- **One unranking step** writes the edges at its vertex and moves on. -/
theorem encOff_ext (P : ℕ → ℕ) (n t k mask : ℕ) (G : Fin k → Fin k → Bool) :
    encOff P n t (ext (maskSet k mask) G) = edgesN P n t k mask + encOff P n (t + 1) G := by
  unfold encOff edgesN
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ (n := k)]
  simp only [ext_zero_zero, ext_zero_succ, ext_succ_zero, ext_succ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Bool.toNat_false, zero_mul, zero_add]
  rw [Nat.add_zero]
  have e : ∀ i : ℕ, t + (i + 1) = t + 1 + i := fun i => by omega
  rw [Finset.sum_add_distrib, ← add_assoc, ← Finset.sum_add_distrib,
    ← Fin.sum_univ_eq_sum_range (fun i => mask / 2 ^ i % 2 * (2 ^ (P t * n + P (t + 1 + i)) +
      2 ^ (P (t + 1 + i) * n + P t))) k]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [decide_maskSet, e i]
    ring
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [e a, e b]

theorem encOff_zero (P : ℕ → ℕ) (n t : ℕ) (G : Fin 0 → Fin 0 → Bool) : encOff P n t G = 0 := by
  simp [encOff]

end BaseCount

end RegularSampling
