/-
  Lemma BASE on the machine: the counting rounds.

  The table `T` (cells of base `BT = 2^(m² + 1)`, one per code below `4^m`) is filled in rounds `jr = 0, …, m`:
  round `jr` decodes every code `c` and, if its decoded vector has length `jr`, stores its count, read off the table
  at the codes of its children (`tab_step`, from `acc_eq`). After round `jr` the table holds the counts of all codes
  of decoded length at most `jr` (`tabF`).
-/
import RegularSampling.Full.BaseSub

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp BaseCount

noncomputable section

/-! ### The table of the counting rounds -/

/-- The code of the child of `mask` of the vector `Wv`. -/
def ccM (B km kk Wv mask : ℕ) : ℕ :=
  BaseCount.code km (fun u => hcnt B (arr B (BaseCount.decN (dg B Wv) mask) kk) kk u)

/-- The weight of a mask read in the table `T`. -/
def wM (B km kk Wv T BT mask : ℕ) : ℕ := vdF B Wv kk mask * (T / BT ^ ccM B km kk Wv mask % BT)

/-- The sum of the weights of the masks below `q`. -/
def accM (B km kk Wv T BT q : ℕ) : ℕ := ∑ x ∈ Finset.range q, wM B km kk Wv T BT x

theorem accM_succ (B km kk Wv T BT q : ℕ) : accM B km kk Wv T BT (q + 1) =
    accM B km kk Wv T BT q + vdF B Wv kk q * (T / BT ^ ccM B km kk Wv q % BT) := by
  unfold accM; rw [Finset.sum_range_succ]; rfl

theorem accM_zero (B km kk Wv T BT : ℕ) : accM B km kk Wv T BT 0 = 0 := by simp [accM]

theorem wM_le {BT : ℕ} (hBT : 1 ≤ BT) (B km kk Wv T mask : ℕ) : wM B km kk Wv T BT mask ≤ BT := by
  unfold wM
  have h1 := vdF_le B Wv kk mask
  have h2 : T / BT ^ ccM B km kk Wv mask % BT < BT := Nat.mod_lt _ (by omega)
  nlinarith

theorem accM_le {BT : ℕ} (hBT : 1 ≤ BT) (B km kk Wv T q : ℕ) : accM B km kk Wv T BT q ≤ q * BT := by
  unfold accM
  calc _ ≤ ∑ _x ∈ Finset.range q, BT := Finset.sum_le_sum fun x _ => wM_le hBT _ _ _ _ _ _
    _ = q * BT := by simp

theorem four_pow (k : ℕ) : 2 ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num

theorem ccM_lt {B km kk Wv mask : ℕ} (hkk : kk ≤ km) : ccM B km kk Wv mask < 4 ^ km := by
  unfold ccM
  have := code_hcnt_lt (B := B) (Z := arr B (BaseCount.decN (dg B Wv) mask) kk) (kk := kk) (c := 0) (t := km)
    (km := km) le_rfl
  simp only [zero_add] at this
  calc _ < 2 ^ (km + kk) := this
    _ ≤ 2 ^ (2 * km) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 4 ^ km := four_pow km

/-- The decoded length of a code. -/
abbrev dlen (km c : ℕ) : ℕ := decLen km c (2 * km)

/-- The table after the codes below `c` of round `jr`: the counts of the codes of smaller decoded length, and of
those of length `jr` below `c`. -/
def tabF (km jr c c' : ℕ) : ℕ :=
  if dlen km c' < jr ∨ (dlen km c' = jr ∧ c' < c) then BaseCount.tval km c' else 0

theorem gc_le_pow (k : ℕ) (y : Fin k → ℕ) : gc k y ≤ 2 ^ (k * k) := by
  rw [gc_eq_card]
  refine (Finset.card_le_univ _).trans (le_of_eq ?_)
  simp [← pow_mul]

theorem tval_le (km c : ℕ) : BaseCount.tval km c ≤ 2 ^ (dlen km c * dlen km c) := by
  unfold BaseCount.tval BaseCount.gcN dlen decLen
  exact gc_le_pow _ _

theorem tval_lt {km c : ℕ} (h : dlen km c ≤ km) : BaseCount.tval km c < 2 ^ (km * km + 1) :=
  (tval_le km c).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by nlinarith))

theorem tabF_lt {km jr c : ℕ} (h : jr ≤ km ∨ c = 0) (hj : jr ≤ km + 1) (c' : ℕ) :
    tabF km jr c c' < 2 ^ (km * km + 1) := by
  unfold tabF
  split_ifs with h1
  · refine tval_lt ?_
    rcases h1 with h1 | ⟨h1, h2⟩
    · omega
    · rcases h with h | h
      · omega
      · omega
  · exact Nat.pos_of_ne_zero (by positivity)

theorem tab_get {km jr c BT q4 c' : ℕ} (hBT : BT = 2 ^ (km * km + 1)) (h : jr ≤ km ∨ c = 0) (hj : jr ≤ km + 1)
    (hc' : c' < q4) : arr BT (tabF km jr c) q4 / BT ^ c' % BT = tabF km jr c c' := by
  subst hBT
  exact arr_get (fun t _ => tabF_lt h hj t) hc'

theorem tab_lt {km jr c BT q4 : ℕ} (hBT : BT = 2 ^ (km * km + 1)) (h : jr ≤ km ∨ c = 0) (hj : jr ≤ km + 1) :
    arr BT (tabF km jr c) q4 < BT ^ q4 := by
  subst hBT
  exact arr_le (fun t _ => tabF_lt h hj t) Nat.one_le_two_pow

theorem dg_decW {B km : ℕ} (hB : 1 ≤ B) (hkmB : km ≤ B) (c q l : ℕ) :
    dg B (decW B km c q) l = (decList km q c 0).getD l 0 := by
  by_cases hl : l < (decList km q c 0).length
  · unfold dg decW
    exact arr_get (fun t ht => by
      rw [List.getD_eq_getElem _ _ ht]; exact (decList_lt km q c 0 _ (List.getElem_mem ht)).trans_le hkmB) hl
  · rw [List.getD_eq_default _ _ (by omega)]
    unfold dg
    have h1 : decW B km c q < B ^ l :=
      (decW_lt hkmB hB c q).trans_le (Nat.pow_le_pow_right hB (by unfold decLen; omega))
    rw [Nat.div_eq_of_lt h1]; rfl

theorem decList_getD_lt {km q c : ℕ} (hkm : 0 < km) (l : ℕ) : (decList km q c 0).getD l 0 < km := by
  by_cases hl : l < (decList km q c 0).length
  · rw [List.getD_eq_getElem _ _ hl]; exact decList_lt km q c 0 _ (List.getElem_mem hl)
  · rw [List.getD_eq_default _ _ (by omega)]; exact hkm

/-- **A mask's weight read in the table** is its weight in the recursion. -/
theorem wM_eq {B km kk jr c BT q4 c0 : ℕ} (hB : 1 ≤ B) (hkmB : km ≤ B) (hkk : kk + 1 ≤ km) (hjr : kk < jr)
    (hjr' : jr ≤ km) (hq4 : q4 = 4 ^ km) (hBT : BT = 2 ^ (km * km + 1)) (mask : ℕ) :
    wM B km kk (decW B km c (2 * km)) (arr BT (tabF km jr c0) q4) BT mask =
      wtT km kk (fun i => (decList km (2 * km) c 0).getD i 0) mask := by
  have hdg : ∀ l, dg B (decW B km c (2 * km)) l = (decList km (2 * km) c 0).getD l 0 := dg_decW hB hkmB c _
  have hwlt : ∀ l, (decList km (2 * km) c 0).getD l 0 < km := decList_getD_lt (by omega)
  have hZ : ∀ l < kk, dg B (arr B (BaseCount.decN (dg B (decW B km c (2 * km))) mask) kk) l =
      BaseCount.decN (fun i => (decList km (2 * km) c 0).getD i 0) mask l := by
    intro l hl
    have h1 : dg B (arr B (BaseCount.decN (dg B (decW B km c (2 * km))) mask) kk) l =
        BaseCount.decN (dg B (decW B km c (2 * km))) mask l :=
      arr_get (fun t _ => decN_dg_lt hB _ _ _) hl
    rw [h1]
    unfold BaseCount.decN
    rw [hdg]
  have hvals : ∀ i : Fin kk, BaseCount.decN (fun i => (decList km (2 * km) c 0).getD i 0) mask i < km :=
    decN_lt (fun i _ => hwlt i) mask
  have hcc : ccM B km kk (decW B km c (2 * km)) mask =
      BaseCount.code km (hist (fun i : Fin kk => BaseCount.decN (fun i => (decList km (2 * km) c 0).getD i 0) mask i)) := by
    unfold ccM
    congr 1
    funext u
    unfold hcnt
    rw [hist_eq_sum]
    exact Finset.sum_congr rfl fun l hl => by rw [hZ l (Finset.mem_range.1 hl)]
  have hlen : dlen km (ccM B km kk (decW B km c (2 * km)) mask) = kk := by
    rw [hcc]
    unfold dlen decLen
    rw [decList_canon km _ (by rw [tot_hist _ hvals]; omega), length_canonList, tot_hist _ hvals]
  have hlt : ccM B km kk (decW B km c (2 * km)) mask < q4 := hq4 ▸ ccM_lt (by omega)
  have hget : arr BT (tabF km jr c0) q4 / BT ^ ccM B km kk (decW B km c (2 * km)) mask % BT =
      BaseCount.tval km (ccM B km kk (decW B km c (2 * km)) mask) := by
    rw [tab_get hBT (Or.inl hjr') (by omega) hlt]
    unfold tabF
    rw [if_pos (Or.inl (by rw [hlen]; exact hjr))]
  unfold wM wtT
  rw [hget]
  have hiff := vdF_ne_zero_iff B (decW B km c (2 * km)) kk mask
  simp only [hdg] at hiff
  by_cases hok : pc kk mask = (decList km (2 * km) c 0).getD 0 0 ∧
      ∀ i < kk, mask / 2 ^ i % 2 = 1 → 1 ≤ (decList km (2 * km) c 0).getD (i + 1) 0
  · rw [if_pos hok]
    have hv : vdF B (decW B km c (2 * km)) kk mask = 1 := by
      have h1 := hiff.2 hok
      have h2 := vdF_le B (decW B km c (2 * km)) kk mask
      omega
    rw [hv, one_mul, hcc]
  · rw [if_neg hok]
    have hv : vdF B (decW B km c (2 * km)) kk mask = 0 := by
      by_contra h; exact hok (hiff.1 h)
    rw [hv, zero_mul]

/-- **A round's sum over the masks** is the count of the decoded vector. -/
theorem acc_eq {B km kk c BT q4 c0 : ℕ} (hB : 1 ≤ B) (hkmB : km ≤ B) (hkk : kk + 1 ≤ km) (hq4 : q4 = 4 ^ km)
    (hBT : BT = 2 ^ (km * km + 1)) (hl : dlen km c = kk + 1) :
    accM B km kk (decW B km c (2 * km)) (arr BT (tabF km (kk + 1) c0) q4) BT (2 ^ kk) = BaseCount.tval km c := by
  unfold accM
  have hl' : (decList km (2 * km) c 0).length = kk + 1 := hl
  rw [tval_succ hl' (by omega)]
  exact Finset.sum_congr rfl fun mask _ => wM_eq hB hkmB hkk (by omega) (by omega) hq4 hBT mask

theorem tabF_succ_pt (km jr c c' : ℕ) : tabF km jr (c + 1) c' =
    tabF km jr c c' + (if c' = c ∧ dlen km c = jr then BaseCount.tval km c else 0) := by
  unfold tabF
  by_cases h : c' = c
  · subst h
    by_cases hd : dlen km c' = jr
    · rw [if_pos (Or.inr ⟨hd, by omega⟩), if_neg (by omega), if_pos ⟨rfl, hd⟩]; simp
    · by_cases hd' : dlen km c' < jr
      · rw [if_pos (Or.inl hd'), if_pos (Or.inl hd'), if_neg (fun h => hd h.2)]; simp
      · rw [if_neg (by omega), if_neg (by omega), if_neg (fun h => hd h.2)]
  · simp only [show ¬ (c' = c ∧ dlen km c = jr) from fun h' => h h'.1, if_false, add_zero]
    by_cases h1 : dlen km c' < jr ∨ (dlen km c' = jr ∧ c' < c + 1)
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

/-- **One code of a round** updates the table at the code. -/
theorem tab_step {B km jr c BT q4 : ℕ} (hB : 1 ≤ B) (hkmB : km ≤ B) (hjr : jr ≤ km) (hq4 : q4 = 4 ^ km)
    (hBT : BT = 2 ^ (km * km + 1)) (hc : c < q4) :
    arr BT (tabF km jr (c + 1)) q4 =
      arr BT (tabF km jr c) q4 + (decide (decLen km c (2 * km) = jr)).toNat *
        (accM B km (jr - 1) (decW B km c (2 * km)) (arr BT (tabF km jr c) q4) BT (2 ^ (jr - 1)) *
          (decide (jr ≠ 0)).toNat + (decide (jr = 0)).toNat) * BT ^ c := by
  have hsum : arr BT (tabF km jr (c + 1)) q4 =
      arr BT (tabF km jr c) q4 + (if dlen km c = jr then BaseCount.tval km c else 0) * BT ^ c := by
    unfold arr
    simp only [tabF_succ_pt, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single c (fun b _ hb => by rw [if_neg (fun h => hb h.1), zero_mul])
      (fun h => absurd (Finset.mem_range.2 hc) h)]
    by_cases hd : dlen km c = jr
    · rw [if_pos ⟨rfl, hd⟩, if_pos hd]
    · rw [if_neg (fun h => hd h.2), if_neg hd]
  rw [hsum]
  by_cases hd : decLen km c (2 * km) = jr
  · have hd' : dlen km c = jr := hd
    rw [if_pos hd', decide_eq_true hd, Bool.toNat_true, one_mul]
    congr 2
    by_cases hj0 : jr = 0
    · subst hj0
      have hl : (decList km (2 * km) c 0).length = 0 := hd
      simp [tval_nil hl]
    · obtain ⟨kk, rfl⟩ : ∃ kk, jr = kk + 1 := ⟨jr - 1, by omega⟩
      simp only [Nat.add_sub_cancel, ne_eq, Nat.add_one_ne_zero, not_false_eq_true, decide_true,
        Bool.toNat_true, mul_one, decide_false, Bool.toNat_false, add_zero]
      exact (acc_eq hB hkmB (by omega) hq4 hBT hd').symm
  · have hd' : ¬ dlen km c = jr := hd
    rw [if_neg hd', decide_eq_false hd, Bool.toNat_false]; simp

/-- **The end of a round** is the start of the next. -/
theorem tab_round (km jr q4 BT : ℕ) : arr BT (tabF km jr q4) q4 = arr BT (tabF km (jr + 1) 0) q4 := by
  unfold arr
  refine Finset.sum_congr rfl fun c' hc' => ?_
  rw [Finset.mem_range] at hc'
  congr 1
  unfold tabF
  by_cases h1 : dlen km c' < jr ∨ (dlen km c' = jr ∧ c' < q4)
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1, if_neg (by omega)]

theorem tab_zero (km q4 BT : ℕ) : arr BT (tabF km 0 0) q4 = 0 := by
  unfold arr tabF
  simp

theorem nm_step (jr : ℕ) : 2 ^ (jr - 1) * (1 + (decide (jr ≠ 0)).toNat) = 2 ^ (jr + 1 - 1) := by
  by_cases h : jr = 0
  · subst h; simp
  · obtain ⟨k, rfl⟩ : ∃ k, jr = k + 1 := ⟨jr - 1, by omega⟩
    simp [pow_succ]

/-! ### Value bounds -/

/-- The value bounds of the counting rounds. -/
structure DPB (V km B BT q4 : ℕ) : Prop where
  hB : 1 ≤ B
  hkmB : km ≤ B
  hq4 : q4 = 4 ^ km
  hBT : BT = 2 ^ (km * km + 1)
  hBV : B ≤ V
  hB2 : B ^ (2 * km) ≤ V
  h2 : 2 ^ (2 * km) ≤ V
  hTV : BT ^ (q4 + 1) ≤ V
  hkmV : 2 * km + 2 ≤ V

namespace DPB
variable {V km B BT q4 : ℕ} (h : DPB V km B BT q4)
include h

theorem BT1 : 1 ≤ BT := by rw [h.hBT]; exact Nat.one_le_two_pow
theorem BT2 : 2 ≤ BT := by rw [h.hBT, pow_succ]; have := Nat.one_le_two_pow (n := km * km); omega
theorem powT {c : ℕ} (hc : c ≤ q4 + 1) : BT ^ c ≤ V := (Nat.pow_le_pow_right h.BT1 hc).trans h.hTV
theorem q4V : q4 ≤ V := by
  have : q4 < BT ^ q4 := (Nat.lt_pow_self (by have := h.BT2; omega))
  exact (this.le.trans (Nat.pow_le_pow_right h.BT1 (by omega))).trans h.hTV
theorem BTV : BT ≤ V := (Nat.le_self_pow (by omega) BT).trans (h.powT (c := q4 + 1) le_rfl)
theorem powB {k : ℕ} (hk : k ≤ 2 * km) : B ^ k ≤ V := (Nat.pow_le_pow_right h.hB hk).trans h.hB2
theorem pow2 {k : ℕ} (hk : k ≤ 2 * km) : 2 ^ k ≤ V := (Nat.pow_le_pow_right (by norm_num) hk).trans h.h2
theorem nmBT {k : ℕ} (hk : k ≤ km) : 2 ^ k * BT ≤ V := by
  have hk4 : k ≤ q4 := by rw [h.hq4]; exact hk.trans (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  have h1 : 2 ^ k ≤ BT ^ q4 :=
    (Nat.pow_le_pow_right (by norm_num) hk4).trans (Nat.pow_le_pow_left h.BT2 q4)
  calc 2 ^ k * BT ≤ BT ^ q4 * BT := Nat.mul_le_mul_right _ h1
    _ = BT ^ (q4 + 1) := (pow_succ _ _).symm
    _ ≤ V := h.hTV
theorem tabV {jr c : ℕ} (h1 : jr ≤ km ∨ c = 0) (hj : jr ≤ km + 1) : arr BT (tabF km jr c) q4 ≤ V :=
  (tab_lt h.hBT h1 hj).le.trans (h.powT (by omega))
end DPB

/-- The step bound of one mask. -/
def SMask (km kk : ℕ) : ℕ := 606 * kk + km * (126 * kk + 400 + 6) + 12 * 4 ^ km + 1500

/-- Closing register bounds of `gS` records. -/
macro "gtac" : tactic => `(tactic| ((with_reducible apply msz_gS_le) <;> simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] <;> (repeat' apply And.intro) <;> (first | with_reducible exact Nat.zero_le _ | with_reducible assumption | omega)))

/-- Closing list bounds. -/
macro "ltac" : tactic => `(tactic| (simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] <;> (repeat' apply And.intro) <;> (first | with_reducible exact Nat.zero_le _ | with_reducible assumption | omega)))

/-- One mask of a code: child, its code, its table entry, added if the mask is valid. -/
def dpMask : LS NBB :=
  .seq (.assign (KX 4) (ev (GX 16))) (.seq (bChildL) (.seq (bHistL) (.seq (getL (KX 22) (GX 10) (GX 8) (KX 18) (KX 23)) (.seq (.assign (GX 15) (eadd (ev (GX 15)) (emul (ev (KX 17)) (ev (KX 22))))) (.seq (.assign (GX 16) (eadd (ev (GX 16)) (ec 1))) (.seq (.assign (KX 17) (ec 0)) (.seq (.assign (KX 13) (ec 0)) (.seq (.assign (KX 18) (ec 0)) (.assign (KX 22) (ec 0))))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_dpMask {V km B BT q4 ty P Y T jr nm cd pcd kk Wv cs z len pw2 : ℕ} {t : Fin 14 → ℕ} {a : Fin 12 → ℕ} {q : ℕ} (hq : q < nm)
    (hb : DPB V km B BT q4) (hkk : kk + 1 ≤ km ∨ kk = 0) (hnm : nm ≤ 2 ^ km)
    (hg : ∀ x ∈ [ty, P, Y, T, jr, nm, cd, pcd], x ≤ V) (hk : ∀ x ∈ [Wv, cs, z, len, pw2], x ≤ V)
    (ht : msz t ≤ Nat.size V) (ha : msz a ≤ Nat.size V) :
    LS.Run dpMask
      (bstate t (gS ty km B P Y 0 0 0 BT q4 T jr nm cd pcd (accM B km kk Wv T BT q) q 0 0 0 0 0 0 0 0 0 0 0) a (kS B km kk Wv 0 cs z len pw2 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (bstate t (gS ty km B P Y 0 0 0 BT q4 T jr nm cd pcd (accM B km kk Wv T BT (q + 1)) (q + 1) 0 0 0 0 0 0 0 0 0 0 0) a (kS B km kk Wv 0 cs z len pw2 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (SMask km kk) (Nat.size V) := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hg hk
  obtain ⟨hty, hP, hY, hT, hjr, hnm', hcd, hpcd⟩ := hg
  obtain ⟨hWv, hcs, hz, hlen, hpw2⟩ := hk
  have hkk' : kk ≤ km := by omega
  have hBV := hb.hBV
  have hBTV := hb.BTV
  have hq4V := hb.q4V
  have hkmV : km ≤ V := by have := hb.hkmV; omega
  have hkkV : kk ≤ V := by omega
  have hV1 : 1 ≤ Nat.size V := Nat.size_pos.2 (by omega)
  have hBk : B ^ (kk + 1) ≤ V := by
    rcases hkk with h | h
    · exact hb.powB (by omega)
    · subst h; simpa using hBV
  have h2k : 2 ^ (km + kk) ≤ V := hb.pow2 (by omega)
  have h4 : 4 ^ km ≤ V := by rw [← four_pow]; exact hb.pow2 le_rfl
  have hnmV : nm * BT ≤ V := (Nat.mul_le_mul_right _ hnm).trans (hb.nmBT le_rfl)
  have hqV : q + 1 ≤ V := by have := Nat.le_mul_of_pos_right nm hb.BT1; omega
  have hZA : arr B (BaseCount.decN (dg B Wv) q) kk ≤ V := (arr_decN_lt hb.hB Wv q kk).le.trans (hb.powB (by omega))
  have hvd : vdF B Wv kk q ≤ V := (vdF_le B Wv kk q).trans (by omega)
  have hcc : ccM B km kk Wv q < 4 ^ km := ccM_lt hkk'
  have hccV : ccM B km kk Wv q ≤ V := hcc.le.trans h4
  have hPV : BT ^ ccM B km kk Wv q ≤ V := hb.powT (by rw [hb.hq4]; omega)
  have htv : T / BT ^ ccM B km kk Wv q % BT ≤ V := (Nat.mod_lt _ (by have := hb.BT1; omega)).le.trans hBTV
  have hacc0 : accM B km kk Wv T BT q ≤ V := (accM_le hb.BT1 B km kk Wv T q).trans ((Nat.mul_le_mul_right _ (by omega)).trans hnmV)
  have hacc1 : accM B km kk Wv T BT (q + 1) ≤ V := (accM_le hb.BT1 B km kk Wv T (q + 1)).trans ((Nat.mul_le_mul_right _ (by omega)).trans hnmV)
  have c1 := (LS.Run.assign (a := NBB) (KX 4) (ev (GX 16)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T jr nm cd pcd (accM B km kk Wv T BT q) q 0 0 0 0 0 0 0 0 0 0 0) a (kS B km kk Wv 0 cs z len pw2 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T jr nm cd pcd (accM B km kk Wv T BT q) q 0 0 0 0 0 0 0 0 0 0 0) a (kS B km kk Wv q cs z len pw2 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c1 := c1.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := run_bChildL (V := V) (B := B) (km := km) (kk := kk) (X := Wv) (mask := q) (cs := cs) (z := z) (len := len) (pw2 := pw2) (cc := 0) (vv := 0) (p2 := 0) (zs := 0) (tv := 0) (tp := 0) (e1 := 0) (q1 := 0) (q2 := 0) (t := t) (g := (gS ty km B P Y 0 0 0 BT q4 T jr nm cd pcd (accM B km kk Wv T BT q) q 0 0 0 0 0 0 0 0 0 0 0)) (a := a)
    hb.hB hBk hWv (by omega) (by omega) (by omega) (by ltac) ht (by gtac) ha
  have c3 := (run_bHistL (V := V) (B := B) (km := km) (kk := kk) (Zv := arr B (BaseCount.decN (dg B Wv) q) kk) (Wv := Wv) (mk := 0) (cs := cs) (z := z) (len := len) (pw2 := pw2) (x0 := 0) (xs := 0) (cnt := 0) (bad := 0) (pz := 0) (bt := 0) (xx := 0) (vd := vdF B Wv kk q) (tv := 0) (tp := 0) (e1 := 0) (q1 := 0) (q2 := 0) (t := t) (g := (gS ty km B P Y 0 0 0 BT q4 T jr nm cd pcd (accM B km kk Wv T BT q) q 0 0 0 0 0 0 0 0 0 0 0)) (a := a)
    hb.hB hb.hBV h2k hZA (by omega) (by omega) (by ltac) ht (by gtac) ha).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T jr nm cd pcd (accM B km kk Wv T BT q) q 0 0 0 0 0 0 0 0 0 0 0) a (kS B km kk Wv 0 cs z len pw2 0 0 0 0 (arr B (BaseCount.decN (dg B Wv) q) kk) 0 0 0 (vdF B Wv kk q) (ccM B km kk Wv q) 0 0 0 0 0 0 0 0)) rfl
  have c4 := (LS.Run.getL (KX 22) (GX 10) (GX 8) (KX 18) (KX 23) (by decide) (by decide) (by decide) (by decide)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T jr nm cd pcd (accM B km kk Wv T BT q) q 0 0 0 0 0 0 0 0 0 0 0) a (kS B km kk Wv 0 cs z len pw2 0 0 0 0 (arr B (BaseCount.decN (dg B Wv) q) kk) 0 0 0 (vdF B Wv kk q) (ccM B km kk Wv q) 0 0 0 0 0 0 0 0)) (by bsimp) (W := Nat.size V) (by btac) hV1 (by bsimp; exact Nat.size_le_size hPV)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T jr nm cd pcd (accM B km kk Wv T BT q) q 0 0 0 0 0 0 0 0 0 0 0) a (kS B km kk Wv 0 cs z len pw2 0 0 0 0 (arr B (BaseCount.decN (dg B Wv) q) kk) 0 0 0 (vdF B Wv kk q) (ccM B km kk Wv q) 0 0 0 (T / BT ^ ccM B km kk Wv q % BT) 0 0 0 0)) (by bsimp)
  replace c4 := c4.mono (S' := 12 * 4 ^ km + 18) (by bsimp; omega) le_rfl
  have c5 := (LS.Run.assign (a := NBB) (GX 15) (eadd (ev (GX 15)) (emul (ev (KX 17)) (ev (KX 22)))) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T jr nm cd pcd (accM B km kk Wv T BT q) q 0 0 0 0 0 0 0 0 0 0 0) a (kS B km kk Wv 0 cs z len pw2 0 0 0 0 (arr B (BaseCount.decN (dg B Wv) q) kk) 0 0 0 (vdF B Wv kk q) (ccM B km kk Wv q) 0 0 0 (T / BT ^ ccM B km kk Wv q % BT) 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T jr nm cd pcd (accM B km kk Wv T BT (q + 1)) q 0 0 0 0 0 0 0 0 0 0 0) a (kS B km kk Wv 0 cs z len pw2 0 0 0 0 (arr B (BaseCount.decN (dg B Wv) q) kk) 0 0 0 (vdF B Wv kk q) (ccM B km kk Wv q) 0 0 0 (T / BT ^ ccM B km kk Wv q % BT) 0 0 0 0)) (by bsimp; rw [accM_succ] <;> rfl)
  replace c5 := c5.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := (LS.Run.assign (a := NBB) (GX 16) (eadd (ev (GX 16)) (ec 1)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T jr nm cd pcd (accM B km kk Wv T BT (q + 1)) q 0 0 0 0 0 0 0 0 0 0 0) a (kS B km kk Wv 0 cs z len pw2 0 0 0 0 (arr B (BaseCount.decN (dg B Wv) q) kk) 0 0 0 (vdF B Wv kk q) (ccM B km kk Wv q) 0 0 0 (T / BT ^ ccM B km kk Wv q % BT) 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T jr nm cd pcd (accM B km kk Wv T BT (q + 1)) (q + 1) 0 0 0 0 0 0 0 0 0 0 0) a (kS B km kk Wv 0 cs z len pw2 0 0 0 0 (arr B (BaseCount.decN (dg B Wv) q) kk) 0 0 0 (vdF B Wv kk q) (ccM B km kk Wv q) 0 0 0 (T / BT ^ ccM B km kk Wv q % BT) 0 0 0 0)) (by bsimp <;> rfl)
  replace c6 := c6.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c7 := (LS.Run.assign (a := NBB) (KX 17) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T jr nm cd pcd (accM B km kk Wv T BT (q + 1)) (q + 1) 0 0 0 0 0 0 0 0 0 0 0) a (kS B km kk Wv 0 cs z len pw2 0 0 0 0 (arr B (BaseCount.decN (dg B Wv) q) kk) 0 0 0 (vdF B Wv kk q) (ccM B km kk Wv q) 0 0 0 (T / BT ^ ccM B km kk Wv q % BT) 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T jr nm cd pcd (accM B km kk Wv T BT (q + 1)) (q + 1) 0 0 0 0 0 0 0 0 0 0 0) a (kS B km kk Wv 0 cs z len pw2 0 0 0 0 (arr B (BaseCount.decN (dg B Wv) q) kk) 0 0 0 0 (ccM B km kk Wv q) 0 0 0 (T / BT ^ ccM B km kk Wv q % BT) 0 0 0 0)) (by bsimp <;> rfl)
  replace c7 := c7.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c8 := (LS.Run.assign (a := NBB) (KX 13) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T jr nm cd pcd (accM B km kk Wv T BT (q + 1)) (q + 1) 0 0 0 0 0 0 0 0 0 0 0) a (kS B km kk Wv 0 cs z len pw2 0 0 0 0 (arr B (BaseCount.decN (dg B Wv) q) kk) 0 0 0 0 (ccM B km kk Wv q) 0 0 0 (T / BT ^ ccM B km kk Wv q % BT) 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T jr nm cd pcd (accM B km kk Wv T BT (q + 1)) (q + 1) 0 0 0 0 0 0 0 0 0 0 0) a (kS B km kk Wv 0 cs z len pw2 0 0 0 0 0 0 0 0 0 (ccM B km kk Wv q) 0 0 0 (T / BT ^ ccM B km kk Wv q % BT) 0 0 0 0)) (by bsimp <;> rfl)
  replace c8 := c8.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c9 := (LS.Run.assign (a := NBB) (KX 18) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T jr nm cd pcd (accM B km kk Wv T BT (q + 1)) (q + 1) 0 0 0 0 0 0 0 0 0 0 0) a (kS B km kk Wv 0 cs z len pw2 0 0 0 0 0 0 0 0 0 (ccM B km kk Wv q) 0 0 0 (T / BT ^ ccM B km kk Wv q % BT) 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T jr nm cd pcd (accM B km kk Wv T BT (q + 1)) (q + 1) 0 0 0 0 0 0 0 0 0 0 0) a (kS B km kk Wv 0 cs z len pw2 0 0 0 0 0 0 0 0 0 0 0 0 0 (T / BT ^ ccM B km kk Wv q % BT) 0 0 0 0)) (by bsimp <;> rfl)
  replace c9 := c9.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c10 := (LS.Run.assign (a := NBB) (KX 22) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T jr nm cd pcd (accM B km kk Wv T BT (q + 1)) (q + 1) 0 0 0 0 0 0 0 0 0 0 0) a (kS B km kk Wv 0 cs z len pw2 0 0 0 0 0 0 0 0 0 0 0 0 0 (T / BT ^ ccM B km kk Wv q % BT) 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T jr nm cd pcd (accM B km kk Wv T BT (q + 1)) (q + 1) 0 0 0 0 0 0 0 0 0 0 0) a (kS B km kk Wv 0 cs z len pw2 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c10 := c10.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  exact (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9.seq (c10)))))))))).mono (by unfold SMask; omega) le_rfl

/-- One code of a round: decode, sum over the masks, store if the decoded length is the round's. -/
def dpCode : LS NBB :=
  .seq (.assign (KX 5) (ev (GX 13))) (.seq (bDecL) (.seq (.assign (KX 2) (esub (ev (GX 11)) (ec 1))) (.seq (.rep (ev (GX 12)) dpMask) (.seq (.assign (GX 15) (eadd (emul (ev (GX 15)) (epos (ev (GX 11)))) (eeqz (ev (GX 11))))) (.seq (.assign (GX 10) (eadd (ev (GX 10)) (emul (emul (eeq (ev (KX 7)) (ev (GX 11))) (ev (GX 15))) (ev (GX 14))))) (.seq (.assign (GX 15) (ec 0)) (.seq (.assign (GX 16) (ec 0)) (.seq (.assign (GX 13) (eadd (ev (GX 13)) (ec 1))) (.seq (.assign (GX 14) (emul (ev (GX 14)) (ev (GX 8)))) (.seq (.assign (KX 3) (ec 0)) (.seq (.assign (KX 5) (ec 0)) (.seq (.assign (KX 6) (ec 0)) (.seq (.assign (KX 7) (ec 0)) (.seq (.assign (KX 8) (ec 0)) (.assign (KX 2) (ec 0))))))))))))))))

theorem SMask_mono {km kk kk' : ℕ} (h : kk ≤ kk') : SMask km kk ≤ SMask km kk' := by
  unfold SMask
  have : km * (126 * kk + 400 + 6) ≤ km * (126 * kk' + 400 + 6) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The step bound of one code. -/
def SCode (km : ℕ) : ℕ := 2 * km * (600 + 6) + 2 ^ km * (SMask km km + 6) + 2000

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_dpCode {V km B BT q4 ty P Y jr c : ℕ} {t : Fin 14 → ℕ} {a : Fin 12 → ℕ} (hc : c < q4) (hjr : jr ≤ km)
    (hb : DPB V km B BT q4) (hg : ∀ x ∈ [ty, P, Y], x ≤ V) (ht : msz t ≤ Nat.size V) (ha : msz a ≤ Nat.size V) :
    LS.Run dpCode
      (bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr c) q4) jr (2 ^ (jr - 1)) c (BT ^ c) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) (c + 1) (BT ^ (c + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (SCode km) (Nat.size V) := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hg
  obtain ⟨hty, hP, hY⟩ := hg
  have hBV := hb.hBV
  have hBTV := hb.BTV
  have hq4V := hb.q4V
  have hkm2 : 2 * km ≤ V := by have := hb.hkmV; omega
  have hkmV : km ≤ V := by omega
  have hcV : c ≤ V := by omega
  have hc1V : c + 1 ≤ V := by omega
  have hjrV : jr ≤ V := by omega
  have hnm : 2 ^ (jr - 1) ≤ 2 ^ km := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnmV : 2 ^ (jr - 1) ≤ V := hnm.trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hb.h2)
  have hT0 : arr BT (tabF km jr c) q4 ≤ V := hb.tabV (Or.inl hjr) (by omega)
  have hT1 : arr BT (tabF km jr (c + 1)) q4 ≤ V := hb.tabV (Or.inl hjr) (by omega)
  have hp0 : BT ^ c ≤ V := hb.powT (by omega)
  have hp1 : BT ^ (c + 1) ≤ V := hb.powT (by omega)
  have hd0 : decLen km c (2 * km) ≤ 2 * km := decLen_le km c _
  have hd1 : B ^ decLen km c (2 * km) ≤ V := hb.powB hd0
  have hd2 : decW B km c (2 * km) ≤ V := (decW_lt hb.hkmB hb.hB c _).le.trans hd1
  have hd3 : decLen km c (2 * km) ≤ V := by omega
  have hd4 : BaseCount.zc (2 * km) c ≤ V := (bzc_le _ c).trans hkm2
  have hd5 : c / 2 ^ (2 * km) ≤ V := (Nat.div_le_self _ _).trans hcV
  have hA : accM B km (jr - 1) (decW B km c (2 * km)) (arr BT (tabF km jr c) q4) BT (2 ^ (jr - 1)) ≤ V := (accM_le hb.BT1 _ _ _ _ _ _).trans (hb.nmBT (by omega))
  have hA' : accM B km (jr - 1) (decW B km c (2 * km)) (arr BT (tabF km jr c) q4) BT (2 ^ (jr - 1)) * (decide (jr ≠ 0)).toNat + (decide (jr = 0)).toNat ≤ V := by
    by_cases h : jr = 0
    · simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.toNat_false, mul_zero, decide_true, Bool.toNat_true,
        zero_add]; omega
    · simp only [h, ne_eq, not_false_eq_true, decide_true, Bool.toNat_true, mul_one, decide_false, Bool.toNat_false,
        add_zero]; exact hA
  have hsm : 2 ^ (jr - 1) * (SMask km (jr - 1) + 6) ≤ 2 ^ km * (SMask km km + 6) :=
    Nat.mul_le_mul hnm (by have := SMask_mono (km := km) (show jr - 1 ≤ km by omega); omega)
  have c1 := (LS.Run.assign (a := NBB) (KX 5) (ev (GX 13)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr c) q4) jr (2 ^ (jr - 1)) c (BT ^ c) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr c) q4) jr (2 ^ (jr - 1)) c (BT ^ c) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 c 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c1 := c1.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := run_bDecL (V := V) (B := B) (km := km) (c := c) (t := t) (g := (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr c) q4) jr (2 ^ (jr - 1)) c (BT ^ c) 0 0 0 0 0 0 0 0 0 0 0 0 0)) (a := a) hb.hB hb.hkmB hb.hBV hb.hB2 hcV hkm2 ht (by gtac) ha
  have c3 := (LS.Run.assign (a := NBB) (KX 2) (esub (ev (GX 11)) (ec 1)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr c) q4) jr (2 ^ (jr - 1)) c (BT ^ c) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 (decW B km c (2 * km)) 0 (c / 2 ^ (2 * km)) (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr c) q4) jr (2 ^ (jr - 1)) c (BT ^ c) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) (decW B km c (2 * km)) 0 (c / 2 ^ (2 * km)) (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c3 := c3.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := LS.Run.rep (n := ev (GX 12)) (s := dpMask) (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr c) q4) jr (2 ^ (jr - 1)) c (BT ^ c) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) (decW B km c (2 * km)) 0 (c / 2 ^ (2 * km)) (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (N := 2 ^ (jr - 1))
    (fun q => bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr c) q4) jr (2 ^ (jr - 1)) c (BT ^ c) (accM B km (jr - 1) (decW B km c (2 * km)) (arr BT (tabF km jr c) q4) BT q) q 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) (decW B km c (2 * km)) 0 (c / 2 ^ (2 * km)) (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
    (by simp only [accM_zero]) (by bsimp) (fun j hj => run_dpMask (V := V) (km := km) (B := B) (BT := BT) (q4 := q4) (ty := ty) (P := P) (Y := Y) (T := arr BT (tabF km jr c) q4) (jr := jr) (nm := 2 ^ (jr - 1)) (cd := c) (pcd := BT ^ c) (kk := jr - 1) (Wv := decW B km c (2 * km)) (cs := c / 2 ^ (2 * km)) (z := BaseCount.zc (2 * km) c) (len := decLen km c (2 * km)) (pw2 := B ^ decLen km c (2 * km)) (t := t) (a := a) hj hb (by omega) hnm (by ltac) (by ltac) ht ha) (by btac)
  have c5 := (LS.Run.assign (a := NBB) (GX 15) (eadd (emul (ev (GX 15)) (epos (ev (GX 11)))) (eeqz (ev (GX 11)))) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr c) q4) jr (2 ^ (jr - 1)) c (BT ^ c) (accM B km (jr - 1) (decW B km c (2 * km)) (arr BT (tabF km jr c) q4) BT (2 ^ (jr - 1))) (2 ^ (jr - 1)) 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) (decW B km c (2 * km)) 0 (c / 2 ^ (2 * km)) (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr c) q4) jr (2 ^ (jr - 1)) c (BT ^ c) (accM B km (jr - 1) (decW B km c (2 * km)) (arr BT (tabF km jr c) q4) BT (2 ^ (jr - 1)) * (decide (jr ≠ 0)).toNat + (decide (jr = 0)).toNat) (2 ^ (jr - 1)) 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) (decW B km c (2 * km)) 0 (c / 2 ^ (2 * km)) (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c5 := c5.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := (LS.Run.assign (a := NBB) (GX 10) (eadd (ev (GX 10)) (emul (emul (eeq (ev (KX 7)) (ev (GX 11))) (ev (GX 15))) (ev (GX 14)))) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr c) q4) jr (2 ^ (jr - 1)) c (BT ^ c) (accM B km (jr - 1) (decW B km c (2 * km)) (arr BT (tabF km jr c) q4) BT (2 ^ (jr - 1)) * (decide (jr ≠ 0)).toNat + (decide (jr = 0)).toNat) (2 ^ (jr - 1)) 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) (decW B km c (2 * km)) 0 (c / 2 ^ (2 * km)) (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) c (BT ^ c) (accM B km (jr - 1) (decW B km c (2 * km)) (arr BT (tabF km jr c) q4) BT (2 ^ (jr - 1)) * (decide (jr ≠ 0)).toNat + (decide (jr = 0)).toNat) (2 ^ (jr - 1)) 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) (decW B km c (2 * km)) 0 (c / 2 ^ (2 * km)) (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp; rw [tab_step hb.hB hb.hkmB hjr hb.hq4 hb.hBT hc] <;> rfl)
  replace c6 := c6.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c7 := (LS.Run.assign (a := NBB) (GX 15) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) c (BT ^ c) (accM B km (jr - 1) (decW B km c (2 * km)) (arr BT (tabF km jr c) q4) BT (2 ^ (jr - 1)) * (decide (jr ≠ 0)).toNat + (decide (jr = 0)).toNat) (2 ^ (jr - 1)) 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) (decW B km c (2 * km)) 0 (c / 2 ^ (2 * km)) (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) c (BT ^ c) 0 (2 ^ (jr - 1)) 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) (decW B km c (2 * km)) 0 (c / 2 ^ (2 * km)) (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c7 := c7.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c8 := (LS.Run.assign (a := NBB) (GX 16) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) c (BT ^ c) 0 (2 ^ (jr - 1)) 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) (decW B km c (2 * km)) 0 (c / 2 ^ (2 * km)) (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) c (BT ^ c) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) (decW B km c (2 * km)) 0 (c / 2 ^ (2 * km)) (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c8 := c8.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c9 := (LS.Run.assign (a := NBB) (GX 13) (eadd (ev (GX 13)) (ec 1)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) c (BT ^ c) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) (decW B km c (2 * km)) 0 (c / 2 ^ (2 * km)) (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) (c + 1) (BT ^ c) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) (decW B km c (2 * km)) 0 (c / 2 ^ (2 * km)) (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c9 := c9.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c10 := (LS.Run.assign (a := NBB) (GX 14) (emul (ev (GX 14)) (ev (GX 8))) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) (c + 1) (BT ^ c) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) (decW B km c (2 * km)) 0 (c / 2 ^ (2 * km)) (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) (c + 1) (BT ^ (c + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) (decW B km c (2 * km)) 0 (c / 2 ^ (2 * km)) (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp; rw [pow_succ] <;> rfl)
  replace c10 := c10.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c11 := (LS.Run.assign (a := NBB) (KX 3) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) (c + 1) (BT ^ (c + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) (decW B km c (2 * km)) 0 (c / 2 ^ (2 * km)) (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) (c + 1) (BT ^ (c + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) 0 0 (c / 2 ^ (2 * km)) (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c11 := c11.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c12 := (LS.Run.assign (a := NBB) (KX 5) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) (c + 1) (BT ^ (c + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) 0 0 (c / 2 ^ (2 * km)) (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) (c + 1) (BT ^ (c + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) 0 0 0 (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c12 := c12.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c13 := (LS.Run.assign (a := NBB) (KX 6) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) (c + 1) (BT ^ (c + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) 0 0 0 (BaseCount.zc (2 * km) c) (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) (c + 1) (BT ^ (c + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) 0 0 0 0 (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c13 := c13.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c14 := (LS.Run.assign (a := NBB) (KX 7) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) (c + 1) (BT ^ (c + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) 0 0 0 0 (decLen km c (2 * km)) (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) (c + 1) (BT ^ (c + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) 0 0 0 0 0 (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c14 := c14.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c15 := (LS.Run.assign (a := NBB) (KX 8) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) (c + 1) (BT ^ (c + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) 0 0 0 0 0 (B ^ decLen km c (2 * km)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) (c + 1) (BT ^ (c + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c15 := c15.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c16 := (LS.Run.assign (a := NBB) (KX 2) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) (c + 1) (BT ^ (c + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km (jr - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr (c + 1)) q4) jr (2 ^ (jr - 1)) (c + 1) (BT ^ (c + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c16 := c16.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  exact (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9.seq (c10.seq (c11.seq (c12.seq (c13.seq (c14.seq (c15.seq (c16)))))))))))))))).mono (by simp only [ev, RM.LE.steps]; unfold SCode; omega) le_rfl

/-- One round: all codes. -/
def dpRound : LS NBB :=
  .seq (.rep (ev (GX 9)) dpCode) (.seq (.assign (GX 12) (emul (ev (GX 12)) (eadd (ec 1) (epos (ev (GX 11)))))) (.seq (.assign (GX 13) (ec 0)) (.seq (.assign (GX 14) (ec 1)) (.assign (GX 11) (eadd (ev (GX 11)) (ec 1))))))

/-- The step bound of one round. -/
def SRound (km q4 : ℕ) : ℕ := q4 * (SCode km + 6) + 400

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_dpRound {V km B BT q4 ty P Y jr : ℕ} {t : Fin 14 → ℕ} {a : Fin 12 → ℕ} (hjr : jr ≤ km)
    (hb : DPB V km B BT q4) (hg : ∀ x ∈ [ty, P, Y], x ≤ V) (ht : msz t ≤ Nat.size V) (ha : msz a ≤ Nat.size V) :
    LS.Run dpRound
      (bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr 0) q4) jr (2 ^ (jr - 1)) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km (jr + 1) 0) q4) (jr + 1) (2 ^ ((jr + 1) - 1)) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (SRound km q4) (Nat.size V) := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hg
  obtain ⟨hty, hP, hY⟩ := hg
  have hBV := hb.hBV
  have hBTV := hb.BTV
  have hq4V := hb.q4V
  have hkmV : 2 * km + 2 ≤ V := hb.hkmV
  have hjrV : jr + 1 ≤ V := by omega
  have hnmV : 2 ^ (jr - 1) ≤ V := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hb.h2
  have hnmV' : 2 ^ (jr + 1 - 1) ≤ V := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hb.h2
  have hT0 : arr BT (tabF km jr 0) q4 ≤ V := hb.tabV (Or.inl hjr) (by omega)
  have hT1 : arr BT (tabF km jr q4) q4 ≤ V := hb.tabV (Or.inl hjr) (by omega)
  have hpq : BT ^ q4 ≤ V := hb.powT (by omega)
  have c1 := LS.Run.rep (n := ev (GX 9)) (s := dpCode) (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr 0) q4) jr (2 ^ (jr - 1)) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (N := q4)
    (fun c => bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr c) q4) jr (2 ^ (jr - 1)) c (BT ^ c) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
    (by simp only [pow_zero]) (by bsimp) (fun j hj => run_dpCode hj hjr hb (by ltac) ht ha) (by btac)
  have c2 := (LS.Run.assign (a := NBB) (GX 12) (emul (ev (GX 12)) (eadd (ec 1) (epos (ev (GX 11))))) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr q4) q4) jr (2 ^ (jr - 1)) q4 (BT ^ q4) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr q4) q4) jr (2 ^ (jr + 1 - 1)) q4 (BT ^ q4) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp; rw [nm_step] <;> rfl)
  replace c2 := c2.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.assign (a := NBB) (GX 13) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr q4) q4) jr (2 ^ (jr + 1 - 1)) q4 (BT ^ q4) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr q4) q4) jr (2 ^ (jr + 1 - 1)) 0 (BT ^ q4) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c3 := c3.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := (LS.Run.assign (a := NBB) (GX 14) (ec 1) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr q4) q4) jr (2 ^ (jr + 1 - 1)) 0 (BT ^ q4) 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr q4) q4) jr (2 ^ (jr + 1 - 1)) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c4 := c4.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c5 := (LS.Run.assign (a := NBB) (GX 11) (eadd (ev (GX 11)) (ec 1)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr q4) q4) jr (2 ^ (jr + 1 - 1)) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km jr q4) q4) (jr + 1) (2 ^ (jr + 1 - 1)) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c5 := c5.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := c5.congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km (jr + 1) 0) q4) (jr + 1) (2 ^ (jr + 1 - 1)) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by rw [tab_round])
  exact (c1.seq (c2.seq (c3.seq (c4.seq (c6))))).mono (by simp only [ev, RM.LE.steps]; unfold SRound; omega) le_rfl

/-- **The counting rounds**: the cell base, the number of codes, then rounds `0, …, m`. -/
def dpL : LS NBB :=
  .seq (.assign (KX 24) (eadd (emul (ev (GX 1)) (ev (GX 1))) (ec 1))) (.seq (powLp (KX 25) (KX 24) 2) (.seq (.assign (GX 8) (ev (KX 25))) (.seq (.assign (KX 25) (ec 0)) (.seq (.assign (KX 24) (ec 0)) (.seq (powLp (KX 25) (KX 1) 4) (.seq (.assign (GX 9) (ev (KX 25))) (.seq (.assign (KX 25) (ec 0)) (.seq (.assign (GX 12) (ec 1)) (.seq (.assign (GX 14) (ec 1)) (.seq (.rep (eadd (ev (GX 1)) (ec 1)) dpRound) (.seq (.assign (GX 11) (ec 0)) (.seq (.assign (GX 12) (ec 0)) (.assign (GX 14) (ec 0))))))))))))))

/-- The step bound of the counting rounds. -/
def SDP (km q4 : ℕ) : ℕ := 12 * (km * km + 1) + 12 * km + (km + 1) * (SRound km q4 + 6) + 1000

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_dpL {V km B BT q4 ty P Y : ℕ} {t : Fin 14 → ℕ} {a : Fin 12 → ℕ}
    (hb : DPB V km B BT q4) (hg : ∀ x ∈ [ty, P, Y], x ≤ V) (ht : msz t ≤ Nat.size V) (ha : msz a ≤ Nat.size V) :
    LS.Run dpL
      (bstate t (gS ty km B P Y 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km (km + 1) 0) q4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (SDP km q4) (Nat.size V) := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hg
  obtain ⟨hty, hP, hY⟩ := hg
  have hBV := hb.hBV
  have hBTV := hb.BTV
  have hq4V := hb.q4V
  have hkmV : 2 * km + 2 ≤ V := hb.hkmV
  have hBT0 : 2 ^ (km * km + 1) ≤ V := hb.hBT ▸ hBTV
  have h4 : 4 ^ km ≤ V := hb.hq4 ▸ hq4V
  have he1 : km * km + 1 ≤ V := (Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans hBT0
  have hnmV : 2 ^ (km + 1 - 1) ≤ V := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hb.h2
  have hTE : arr BT (tabF km (km + 1) 0) q4 ≤ V := hb.tabV (Or.inr rfl) le_rfl
  have hBTq : BT ^ q4 ≤ V := hb.powT (by omega)
  have c1 := (LS.Run.assign (a := NBB) (KX 24) (eadd (emul (ev (GX 1)) (ev (GX 1))) (ec 1)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (km * km + 1) 0 0)) (by bsimp <;> rfl)
  replace c1 := c1.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.powLp (a := NBB) (dst := (KX 25)) (src := (KX 24)) (by decide) 2 (σ := bstate t (gS ty km B P Y 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (km * km + 1) 0 0)) (W := Nat.size V) (by btac)
    (fun j hj => by bsimp at hj; exact Nat.size_le_size ((Nat.pow_le_pow_right (by norm_num) hj).trans hBT0))).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (km * km + 1) (2 ^ (km * km + 1)) 0)) (by bsimp)
  replace c2 := c2.mono (S' := 12 * (km * km + 1) + 10) (by bsimp; omega) le_rfl
  have c3 := (LS.Run.assign (a := NBB) (GX 8) (ev (KX 25)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (km * km + 1) (2 ^ (km * km + 1)) 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (km * km + 1) (2 ^ (km * km + 1)) 0)) (by bsimp; rw [hb.hBT] <;> rfl)
  replace c3 := c3.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := (LS.Run.assign (a := NBB) (KX 25) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (km * km + 1) (2 ^ (km * km + 1)) 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (km * km + 1) 0 0)) (by bsimp <;> rfl)
  replace c4 := c4.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c5 := (LS.Run.assign (a := NBB) (KX 24) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (km * km + 1) 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c5 := c5.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := (LS.Run.powLp (a := NBB) (dst := (KX 25)) (src := (KX 1)) (by decide) 4 (σ := bstate t (gS ty km B P Y 0 0 0 BT 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (W := Nat.size V) (by btac)
    (fun j hj => by bsimp at hj; exact Nat.size_le_size ((Nat.pow_le_pow_right (by norm_num) hj).trans h4))).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (4 ^ km) 0)) (by bsimp)
  replace c6 := c6.mono (S' := 12 * (km) + 10) (by bsimp; omega) le_rfl
  have c7 := (LS.Run.assign (a := NBB) (GX 9) (ev (KX 25)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (4 ^ km) 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (4 ^ km) 0)) (by bsimp; rw [hb.hq4] <;> rfl)
  replace c7 := c7.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c8 := (LS.Run.assign (a := NBB) (KX 25) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (4 ^ km) 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c8 := c8.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c9 := (LS.Run.assign (a := NBB) (GX 12) (ec 1) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c9 := c9.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c10 := (LS.Run.assign (a := NBB) (GX 14) (ec 1) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 0 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c10 := c10.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c11 := LS.Run.rep (n := eadd (ev (GX 1)) (ec 1)) (s := dpRound) (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 0 0 1 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (N := km + 1)
    (fun j => bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km j 0) q4) j (2 ^ (j - 1)) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
    (by simp only [tab_zero, Nat.zero_sub, pow_zero]) (by bsimp) (fun j hj => run_dpRound (by omega) hb (by ltac) ht ha) (by btac)
  have c12 := (LS.Run.assign (a := NBB) (GX 11) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km (km + 1) 0) q4) (km + 1) (2 ^ ((km + 1) - 1)) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km (km + 1) 0) q4) 0 (2 ^ ((km + 1) - 1)) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c12 := c12.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c13 := (LS.Run.assign (a := NBB) (GX 12) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km (km + 1) 0) q4) 0 (2 ^ ((km + 1) - 1)) 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km (km + 1) 0) q4) 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c13 := c13.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c14 := (LS.Run.assign (a := NBB) (GX 14) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km (km + 1) 0) q4) 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btac)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 (arr BT (tabF km (km + 1) 0) q4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) a (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c14 := c14.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  exact (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9.seq (c10.seq (c11.seq (c12.seq (c13.seq (c14)))))))))))))).mono (by simp only [ev, ec, eadd, RM.LE.steps]; unfold SDP; omega) le_rfl

end

end FullParams

end RegularSampling
