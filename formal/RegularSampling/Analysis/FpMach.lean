/-
  Certified numerics: the `F_p` algorithm in the form the machine computes it.

  * `sqrtND a b K = ⌊√(a b 4^K)⌋ / (b 2^K)`, a square root of `a/b` for any (unreduced) representation
    (`sqrtND_lerr`), and the algorithm's output `2 Mn En Vd 2^K / (Md Ed ⌊√(Vn Vd 4^K)⌋)` from integer
    representations of `M̃`, `e^{expo}` and `det · (2π)^m` (`fpMach_lerr`).
  * Wick sums on lists: `wickL` pairs the head of a list with each later entry; on a strictly increasing list it is
    `wickC` of the list's set (`wickC_eq_wickL`), it only depends on the list through positions (`wickL_map`), and it
    is a sum over mixed-radix indices of products (`wickL_eq_sum`, `wprod`).
-/
import RegularSampling.Analysis.FpAlg

namespace RegularSampling.Num

open Finset IM IM.CumAux

variable {m : ℕ}

/-! ### Square roots of unreduced fractions -/

/-- `⌊√(a b 4^K)⌋ / (b 2^K)`. -/
def sqrtND (a b K : ℕ) : ℚ := (Nat.sqrt (a * b * 4 ^ K) : ℚ) / (b * 2 ^ K)

theorem two_pow_le_sqrtND {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (K : ℕ) : 2 ^ K ≤ Nat.sqrt (a * b * 4 ^ K) := by
  have hn1 : 4 ^ K ≤ a * b * 4 ^ K := Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb)
  exact Nat.le_sqrt.2 (by rw [← pow_two, ← pow_mul, mul_comm]; simpa [pow_mul] using hn1)

theorem sqrtND_lerr {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (K : ℕ) :
    lerr (sqrtND a b K : ℝ) (Real.sqrt ((a : ℝ) / b)) ≤ 1 / 2 ^ K := by
  set n := a * b * 4 ^ K with hn
  have hn1 : 4 ^ K ≤ n := Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb)
  have hs : 2 ^ K ≤ Nat.sqrt n := two_pow_le_sqrtND ha hb K
  have hd : (0 : ℝ) < b * 2 ^ K := by have : (0 : ℝ) < b := by exact_mod_cast hb
                                      positivity
  have hsq : Real.sqrt ((a : ℝ) / b) = Real.sqrt n / (b * 2 ^ K) := by
    rw [hn]
    push_cast
    rw [show (4 : ℝ) ^ K = ((2 : ℝ) ^ K) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_div' _ (Nat.cast_nonneg _)]
    have hD : (0 : ℝ) < b := by exact_mod_cast hb
    have hsD : Real.sqrt (b : ℝ) ^ 2 = b := Real.sq_sqrt hD.le
    have hsD0 : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.2 hD
    field_simp
    nlinarith [hsD]
  have hs0 : (0 : ℝ) < Nat.sqrt n := by exact_mod_cast (Nat.one_le_two_pow).trans hs
  have hn0 : 0 < n := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hn1
  unfold sqrtND
  push_cast
  rw [hsq]
  have e : lerr ((Nat.sqrt n : ℝ) / (b * 2 ^ K)) (Real.sqrt n / (b * 2 ^ K)) =
      lerr (Nat.sqrt n : ℝ) (Real.sqrt n) := by
    unfold lerr
    rw [Real.log_div hs0.ne' hd.ne', Real.log_div (Real.sqrt_pos.2 (by exact_mod_cast hn0)).ne' hd.ne']
    ring_nf
  rw [e]
  refine (sqrt_lerr n hn0).trans ?_
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hs)

/-- **The machine's `F_p` value**: from integer representations `Mn/Md` of `M̃`, `En/Ed` of `e^{expo}` and
`Vn/Vd` of `det · (2π)^m`, the fraction `2 Mn En Vd 2^K / (Md Ed ⌊√(Vn Vd 4^K)⌋)`, `K = p + 10`. -/
theorem fpMach_lerr (hm : 7 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : Tame C y) {c₀ : ℕ} (hC : C + 2 ≤ c₀)
    {ℓ₀ : ℕ} (hℓ : Even ℓ₀) (r₀ L : ℕ) (hL : 2 * Kall C m ℓ₀ r₀ ≤ 2 ^ L) (p : ℕ)
    {Mn Md En Ed Vn Vd : ℕ} (hMd : 0 < Md) (hEd : 0 < Ed) (hVn : 0 < Vn) (hVd : 0 < Vd)
    (hM : (Mn : ℚ) / Md = MtilQ y (fun j => (fpAW c₀ L y p j : ℚ) / fpBW (m := m) c₀ L p))
    (hE : (En : ℚ) / Ed = fpE c₀ L ℓ₀ r₀ y p) (hV : (Vn : ℚ) / Vd = fpV c₀ L y p) :
    lerr (((2 * Mn * En * (Vd * 2 ^ (p + 10)) : ℕ) : ℝ) / ((Md * Ed * Nat.sqrt (Vn * Vd * 4 ^ (p + 10)) : ℕ) : ℝ))
      (formulaF (completeHost m) y (betaStar y) ℓ₀ r₀).re ≤ (1 / 2) ^ p := by
  have hsq := two_pow_le_sqrtND hVn hVd (p + 10)
  have hS0 : (0 : ℝ) < (sqrtND Vn Vd (p + 10) : ℚ) := by
    unfold sqrtND
    have : (0 : ℝ) < Nat.sqrt (Vn * Vd * 4 ^ (p + 10)) := by exact_mod_cast (Nat.one_le_two_pow).trans hsq
    have : (0 : ℝ) < Vd := by exact_mod_cast hVd
    push_cast; positivity
  have hVr : ((fpV c₀ L y p : ℚ) : ℝ) = (Vn : ℝ) / Vd := by rw [← hV]; push_cast; rfl
  have hS : lerr ((sqrtND Vn Vd (p + 10) : ℚ) : ℝ) (Real.sqrt ((fpV c₀ L y p : ℚ) : ℝ)) ≤ 1 / 2 ^ (p + 10) := by
    rw [hVr]; exact sqrtND_lerr hVn hVd _
  have h := FpVal_lerr hm ht hC hℓ r₀ L hL p _ hS0 hS
  convert h using 2
  have hMr : Mtil y (fun j => (fpAW c₀ L y p j : ℝ) / fpBW (m := m) c₀ L p) = (Mn : ℝ) / Md := by
    have := MtilQ_cast y (fun j => (fpAW c₀ L y p j : ℚ) / fpBW (m := m) c₀ L p)
    rw [← hM] at this
    push_cast at this
    rw [← this]
  have hEr : ((fpE c₀ L ℓ₀ r₀ y p : ℚ) : ℝ) = (En : ℝ) / Ed := by rw [← hE]; push_cast; rfl
  rw [hMr, hEr]
  unfold sqrtND
  have h1 : (0 : ℝ) < Nat.sqrt (Vn * Vd * 4 ^ (p + 10)) := by exact_mod_cast (Nat.one_le_two_pow).trans hsq
  have h2 : (0 : ℝ) < Md := by exact_mod_cast hMd
  have h3 : (0 : ℝ) < Ed := by exact_mod_cast hEd
  have h4 : (0 : ℝ) < Vd := by exact_mod_cast hVd
  push_cast
  field_simp

/-! ### Wick sums on lists -/

section Wick

variable {R : Type*} [CommRing R]

/-- **Wick's recursion on a list**: pair the head with each later entry. -/
def wickL (cv : ℕ → ℕ → R) : List ℕ → R
  | [] => 1
  | z :: l => ∑ i : Fin l.length, cv z l[i] * wickL cv (l.eraseIdx i)
termination_by l => l.length
decreasing_by simp only [List.length_eraseIdx, List.length_cons]; split_ifs <;> omega

theorem wickL_nil (cv : ℕ → ℕ → R) : wickL cv [] = 1 := by rw [wickL]

theorem wickL_cons (cv : ℕ → ℕ → R) (z : ℕ) (l : List ℕ) :
    wickL cv (z :: l) = ∑ i : Fin l.length, cv z l[i] * wickL cv (l.eraseIdx i) := by rw [wickL]

theorem toFinset_eraseIdx {l : List ℕ} (hl : l.Nodup) (i : ℕ) (hi : i < l.length) :
    (l.eraseIdx i).toFinset = l.toFinset.erase l[i] := by
  rw [← hl.erase_getElem i hi]
  ext x
  rw [List.mem_toFinset, Finset.mem_erase, List.mem_toFinset, hl.mem_erase_iff]

/-- **`wickC` of a strictly increasing list's set is `wickL`.** -/
theorem wickC_eq_wickL (cv : ℕ → ℕ → R) :
    ∀ (l : List ℕ), l.Pairwise (· < ·) → wickC cv l.toFinset = wickL cv l := by
  intro l
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    intro hs
    rcases l with _ | ⟨z, t⟩
    · simp [wickC_empty, wickL_nil]
    · have hst := List.pairwise_cons.1 hs
      have hnd : t.Nodup := hst.2.imp (fun h => ne_of_lt h)
      have hzt : z ∉ t := fun hz => lt_irrefl z (hst.1 z hz)
      have hne : (z :: t).toFinset.Nonempty := ⟨z, by simp⟩
      have hmin : (z :: t).toFinset.min' hne = z := by
        refine le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ fun y hy => ?_)
        rw [List.mem_toFinset, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact le_rfl
        · exact (hst.1 y hy).le
      have her : (z :: t).toFinset.erase z = t.toFinset := by
        ext x; simp only [Finset.mem_erase, List.mem_toFinset, List.mem_cons]
        constructor
        · rintro ⟨hx, rfl | hx'⟩
          · exact absurd rfl hx
          · exact hx'
        · intro hx; exact ⟨fun e => hzt (e ▸ hx), Or.inr hx⟩
      rw [wickC_nonempty _ hne, hmin, her, wickL_cons]
      rw [List.sum_toFinset _ hnd, ← Fin.sum_univ_fun_getElem]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← toFinset_eraseIdx hnd i i.2]
      congr 1
      refine ih _ ?_ _ rfl (hst.2.sublist (List.eraseIdx_sublist _ _))
      rw [← h, List.length_eraseIdx_of_lt i.2, List.length_cons]; omega

/-- `wickL` only depends on the list through the pair weights of its entries. -/
theorem wickL_map (cv : ℕ → ℕ → R) (g : ℕ → ℕ) :
    ∀ l : List ℕ, wickL cv (l.map g) = wickL (fun a b => cv (g a) (g b)) l := by
  intro l
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    rcases l with _ | ⟨z, t⟩
    · simp [wickL_nil]
    · rw [List.map_cons, wickL_cons, wickL_cons]
      have hlen : (t.map g).length = t.length := List.length_map _
      refine Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_
      simp only [finCongr_apply, Fin.val_cast, Fin.getElem_fin, List.getElem_map]
      rw [List.eraseIdx_map]
      congr 1
      have hi : (i : ℕ) < t.length := by simpa using i.2
      refine ih _ ?_ _ rfl
      rw [← h, List.length_eraseIdx_of_lt hi, List.length_cons]; omega

/-- The number of mixed-radix indices of a list of length `L`: `(L − 1)!!` for even `L`, `0` for odd `L`. -/
def wcnt : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | k + 2 => (k + 1) * wcnt k

/-- The product of the pairing with mixed-radix index `t`. -/
def wprod (cv : ℕ → ℕ → R) : List ℕ → ℕ → R
  | [], _ => 1
  | [_], _ => 0
  | z :: y :: l, t => cv z ((y :: l).getD (t % (l.length + 1)) 0) *
      wprod cv ((y :: l).eraseIdx (t % (l.length + 1))) (t / (l.length + 1))
termination_by l => l.length
decreasing_by
  simp only [List.length_eraseIdx, List.length_cons]
  split_ifs <;> omega

theorem sum_range_mul_divmod {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → M) {k : ℕ} (hk : 0 < k) :
    ∀ W, ∑ t ∈ range (k * W), F (t % k) (t / k) = ∑ i ∈ range k, ∑ j ∈ range W, F i j
  | 0 => by simp
  | W + 1 => by
    rw [show k * (W + 1) = k * W + k by ring, Finset.sum_range_add, sum_range_mul_divmod F hk W]
    have e : ∀ r ∈ range k, F ((k * W + r) % k) ((k * W + r) / k) = F r W := fun r hr => by
      have hr' := Finset.mem_range.1 hr
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr', show (k * W + r) / k = W by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hr', zero_add]]
    rw [Finset.sum_congr rfl e, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_range_succ _ _).symm

/-- **`wickL` as a sum over mixed-radix indices.** -/
theorem wickL_eq_sum (cv : ℕ → ℕ → R) :
    ∀ l : List ℕ, wickL cv l = ∑ t ∈ range (wcnt l.length), wprod cv l t := by
  intro l
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    subst h
    rcases l with _ | ⟨z, _ | ⟨y, t⟩⟩
    · simp [wickL_nil, wcnt, wprod]
    · simp [wickL_cons, wcnt]
    · rw [wickL_cons]
      simp only [List.length_cons]
      rw [show wcnt (t.length + 1 + 1) = (t.length + 1) * wcnt t.length from rfl]
      have hk : 0 < t.length + 1 := by omega
      have e2 : ∀ x ∈ range ((t.length + 1) * wcnt t.length), wprod cv (z :: y :: t) x =
          cv z ((y :: t).getD (x % (t.length + 1)) 0) * wprod cv ((y :: t).eraseIdx (x % (t.length + 1)))
            (x / (t.length + 1)) := fun x _ => by rw [wprod]
      rw [Finset.sum_congr rfl e2,
        sum_range_mul_divmod (fun i j => cv z ((y :: t).getD i 0) * wprod cv ((y :: t).eraseIdx i) j) hk]
      rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (wcnt t.length),
        cv z ((y :: t).getD i 0) * wprod cv ((y :: t).eraseIdx i) j) (t.length + 1)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (i : ℕ) < (y :: t).length := by simp only [List.length_cons]; exact i.2
      rw [ih _ (by rw [List.length_eraseIdx_of_lt hi]; simp only [List.length_cons]; omega) _ rfl,
        List.length_eraseIdx_of_lt hi]
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.getD_eq_getElem _ _ hi]
      rfl

end Wick

/-! ### Slot lists of term tuples -/

section Slots

/-- The slots of a term tuple as a list, block by block: `i (ℓ₀ + 1) + r` for `r < ℓ_i`. -/
def slotList (ℓ₀ s : ℕ) (f : Fin s → ℕ × (Fin m × Fin m)) : List ℕ :=
  (List.finRange s).flatMap fun i => (List.range (f i).1).map fun r => (i : ℕ) * (ℓ₀ + 1) + r

/-- The owners of the slots, block by block (`ℓ_i` copies of `i`). -/
def owL (ℓ : ℕ → ℕ) (s : ℕ) : List ℕ := (List.range s).flatMap fun i => List.replicate (ℓ i) i

theorem map_val_finRange (s : ℕ) : (List.finRange s).map (fun i : Fin s => (i : ℕ)) = List.range s :=
  List.ext_getElem (by simp) fun n h1 h2 => by simp

theorem sum_map_range (ℓ : ℕ → ℕ) : ∀ s, ((List.range s).map ℓ).sum = ∑ a ∈ range s, ℓ a
  | 0 => by simp
  | s + 1 => by rw [List.range_succ, List.map_append, List.sum_append, sum_map_range ℓ s, Finset.sum_range_succ]; simp

theorem slotList_pairwise (ℓ₀ s : ℕ) (f : Fin s → ℕ × (Fin m × Fin m)) (hf : ∀ i, (f i).1 ≤ ℓ₀) :
    (slotList ℓ₀ s f).Pairwise (· < ·) := by
  unfold slotList
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => (List.pairwise_lt_range).map _ (fun a b h => by omega), ?_⟩
  refine (List.pairwise_lt_finRange s).imp fun {i i'} h x hx y hy => ?_
  simp only [List.mem_map, List.mem_range] at hx hy
  obtain ⟨r, hr, rfl⟩ := hx
  obtain ⟨r', hr', rfl⟩ := hy
  have h1 := hf i
  have h2 : (i : ℕ) + 1 ≤ i' := h
  have h3 : ((i : ℕ) + 1) * (ℓ₀ + 1) ≤ (i' : ℕ) * (ℓ₀ + 1) := Nat.mul_le_mul_right _ h2
  nlinarith

theorem slotList_toFinset (ℓ₀ s : ℕ) (f : Fin s → ℕ × (Fin m × Fin m)) :
    (slotList ℓ₀ s f).toFinset = slotsOf ℓ₀ s f := by
  ext x
  simp [slotList, slotsOf, List.mem_flatMap]

theorem slotList_div (ℓ₀ s : ℕ) (f : Fin s → ℕ × (Fin m × Fin m)) (hf : ∀ i, (f i).1 ≤ ℓ₀) :
    (slotList ℓ₀ s f).map (· / (ℓ₀ + 1)) = owL (fun i => if h : i < s then (f ⟨i, h⟩).1 else 0) s := by
  unfold slotList owL
  rw [List.map_flatMap, ← map_val_finRange, List.flatMap_map]
  congr 1
  funext i
  simp only [dif_pos i.2]
  rw [List.map_map]
  refine List.ext_getElem (by simp) fun n h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_replicate, Function.comp_apply]
  have hn : n < (f i).1 := by simpa using h1
  have := hf i
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

theorem length_owL (ℓ : ℕ → ℕ) (s : ℕ) : (owL ℓ s).length = ∑ i ∈ range s, ℓ i := by
  unfold owL
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  exact sum_map_range ℓ s

theorem length_slotList (ℓ₀ s : ℕ) (f : Fin s → ℕ × (Fin m × Fin m)) (hf : ∀ i, (f i).1 ≤ ℓ₀) :
    (slotList ℓ₀ s f).length = ∑ i, (f i).1 := by
  rw [← List.length_map (f := (· / (ℓ₀ + 1))), slotList_div ℓ₀ s f hf, length_owL,
    ← Fin.sum_univ_eq_sum_range (fun i => if h : i < s then (f ⟨i, h⟩).1 else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dif_pos i.2]

/-- The pair weights of tuple entries `i, i'`. -/
def cvO (A : Fin m → Fin m → ℤ) (s : ℕ) (f : Fin s → ℕ × (Fin m × Fin m)) (i i' : ℕ) : ℤ :=
  if hz : i < s then
    if hy : i' < s then
      A (f ⟨i, hz⟩).2.1 (f ⟨i', hy⟩).2.1 + A (f ⟨i, hz⟩).2.1 (f ⟨i', hy⟩).2.2 +
        A (f ⟨i, hz⟩).2.2 (f ⟨i', hy⟩).2.1 + A (f ⟨i, hz⟩).2.2 (f ⟨i', hy⟩).2.2
    else 0
  else 0

theorem cvI_eq_cvO (A : Fin m → Fin m → ℤ) (ℓ₀ s : ℕ) (f : Fin s → ℕ × (Fin m × Fin m)) (z y : ℕ) :
    cvI A ℓ₀ s f z y = cvO A s f (z / (ℓ₀ + 1)) (y / (ℓ₀ + 1)) := rfl

theorem list_eq_map_getD (l : List ℕ) : l = (List.range l.length).map fun a => l.getD a 0 := by
  refine List.ext_getElem (by simp) fun n h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem]

/-- `wickL` on positions. -/
theorem wickL_eq_pos {R : Type*} [CommRing R] (cv : ℕ → ℕ → R) (l : List ℕ) :
    wickL cv l = ∑ t ∈ range (wcnt l.length), wprod (fun a b => cv (l.getD a 0) (l.getD b 0)) (List.range l.length) t := by
  conv_lhs => rw [list_eq_map_getD l]
  rw [wickL_map, wickL_eq_sum, List.length_range]

/-- **The Wick sum of a term tuple on positions**: pair weights through the owners `OW` of the positions. -/
theorem wickC_slots (A : Fin m → Fin m → ℤ) (ℓ₀ s : ℕ) (f : Fin s → ℕ × (Fin m × Fin m)) (hf : ∀ i, (f i).1 ≤ ℓ₀) :
    wickC (cvI A ℓ₀ s f) (slotsOf ℓ₀ s f) =
      ∑ t ∈ range (wcnt (∑ i, (f i).1)), wprod (fun a b => cvO A s f
        ((owL (fun i => if h : i < s then (f ⟨i, h⟩).1 else 0) s).getD a 0)
        ((owL (fun i => if h : i < s then (f ⟨i, h⟩).1 else 0) s).getD b 0)) (List.range (∑ i, (f i).1)) t := by
  rw [← slotList_toFinset, wickC_eq_wickL _ _ (slotList_pairwise ℓ₀ s f hf)]
  have e1 : wickL (cvI A ℓ₀ s f) (slotList ℓ₀ s f) =
      wickL (cvO A s f) (owL (fun i => if h : i < s then (f ⟨i, h⟩).1 else 0) s) := by
    rw [← slotList_div ℓ₀ s f hf, wickL_map]; rfl
  have hlen : (owL (fun i => if h : i < s then (f ⟨i, h⟩).1 else 0) s).length = ∑ i, (f i).1 := by
    rw [← slotList_div ℓ₀ s f hf, List.length_map, length_slotList ℓ₀ s f hf]
  rw [e1, wickL_eq_pos, hlen]

end Slots

/-! ### Tuples of term indices by mixed-radix indices -/

section Tuples

variable {α M : Type*} [AddCommMonoid M]

/-- **Sums over tuples from a finset, by mixed-radix indices** of an encoding `dec` on `[0, T)`. -/
theorem sum_piFinset_dec {s T : ℕ} (S : Finset α) (dec : ℕ → α) (valid : ℕ → Prop) [DecidablePred valid]
    (hdec : ∀ d < T, valid d → dec d ∈ S) (henc : ∀ x ∈ S, ∃ d < T, valid d ∧ dec d = x)
    (hinj : ∀ d < T, ∀ e < T, valid d → valid e → dec d = dec e → d = e) (G : (Fin s → α) → M) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin s => S), G f =
      ∑ τ ∈ range (T ^ s), if ∀ i : Fin s, valid (τ / T ^ (i : ℕ) % T)
        then G (fun i => dec (τ / T ^ (i : ℕ) % T)) else 0 := by
  classical
  rw [← Fin.sum_univ_eq_sum_range (fun τ => if ∀ i : Fin s, valid (τ / T ^ (i : ℕ) % T)
        then G (fun i => dec (τ / T ^ (i : ℕ) % T)) else 0) (T ^ s)]
  rw [← Fintype.sum_equiv (finFunctionFinEquiv (m := T) (n := s)) (fun g : Fin s → Fin T =>
      if ∀ i, valid (g i) then G (fun i => dec (g i)) else 0) _ (fun g => by
    simp only [← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply])]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun g _ => fun i => dec (g i)) (fun g hg => ?_) (fun g hg g' hg' h => ?_)
    (fun f hf => ?_) (fun g _ => rfl)
  · rw [Finset.mem_filter] at hg
    exact Fintype.mem_piFinset.2 fun i => hdec _ (g i).2 (hg.2 i)
  · rw [Finset.mem_filter] at hg hg'
    funext i
    exact Fin.ext (hinj _ (g i).2 _ (g' i).2 (hg.2 i) (hg'.2 i) (congrFun h i))
  · have hf' := Fintype.mem_piFinset.1 hf
    refine ⟨fun i => ⟨(henc (f i) (hf' i)).choose, (henc (f i) (hf' i)).choose_spec.1⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => (henc (f i) (hf' i)).choose_spec.2.1⟩, ?_⟩
    funext i
    exact (henc (f i) (hf' i)).choose_spec.2.2

end Tuples

end RegularSampling.Num
