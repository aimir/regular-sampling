/-
  M5, formula nodes: the LOOP wrapper of the coins' bias programs.

  On the coin's scratch registers (`X ≥ 310 + w`): the parent's classification (`t_v`), the child's node state and
  classification (`t_c`, `E'`, `A'`), at BASE-type children the count read from the counting table (`N_c`), then the
  HL program through `hlWrap` with its inputs in `96–107`, and the clearing of everything but the result.
-/
import RegularSampling.Full.CoinTy
import RegularSampling.Full.BaseRS

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-! ### Clearing a list of registers -/

section Zero

variable {a : ℕ}

/-- Zero the registers of a list. -/
def zeroL : List (Fin a) → LS a
  | [] => .skip
  | r :: l => .seq (.assign r (.const 0)) (zeroL l)

theorem zeroL_run (l : List (Fin a)) (σ : Fin a → ℕ) {W : ℕ} (hW : msz σ ≤ W) :
    LS.Run (zeroL l) σ (fun r => if r ∈ l then 0 else σ r) (3 * l.length + 1) W := by
  induction l generalizing σ with
  | nil => simpa [zeroL] using (LS.Run.skip (σ := σ) (W := W))
  | cons r l ih =>
    have h1 := LS.Run.assign (W := W) r (.const 0) hW
    simp only [RM.LE.eval] at h1
    have hW' : msz (Function.update σ r 0) ≤ W := (RM.msz_update_le _ _ _).trans (max_le hW (by simp))
    have h2 := ih (Function.update σ r 0) hW'
    refine (h1.seq h2).congr_out ?_ |>.mono (by simp only [RM.LE.steps, List.length_cons]; omega) le_rfl
    funext x
    by_cases hx : x = r
    · subst hx; simp
    · simp only [Function.update_of_ne hx, List.mem_cons, hx, false_or]

end Zero


/-! ### The registers -/

section Lay

variable (X w : ℕ) (hw : 310 + w ≤ X)

def tvR : Fin (7 + abC X) := scC X ⟨48 + w, by omega⟩
def tcR : Fin (7 + abC X) := scC X ⟨49 + w, by omega⟩
def EcR : Fin (7 + abC X) := scC X ⟨50 + w, by omega⟩
def AcR : Fin (7 + abC X) := scC X ⟨51 + w, by omega⟩
def NcR : Fin (7 + abC X) := scC X ⟨52 + w, by omega⟩

theorem hw48 {X w : ℕ} (hw : 310 + w ≤ X) : 48 + w ≤ X := by omega

/-- The block's registers. -/
def blkL : List (Fin (7 + abC X)) := List.ofFn (blkC X w (hw48 hw))

theorem mem_blkL (r : Fin (7 + abC X)) : r ∈ blkL X w hw ↔ ∃ i, blkC X w (hw48 hw) i = r := by
  simp only [blkL, List.mem_ofFn, Set.mem_range]

/-- The parent's node state into the block. -/
def ptL : LS (7 + abC X) :=
  .seq (.assign (bk X w (hw48 hw) 0) (.var (pRC X 0))) (.seq (.assign (bk X w (hw48 hw) 1) (.var (pRC X 1)))
  (.seq (.assign (bk X w (hw48 hw) 2) (.var (pRC X 2))) (.seq (.assign (bk X w (hw48 hw) 3) (.var (pRC X 3)))
  (.seq (.assign (bk X w (hw48 hw) 5) (.const 1)) (.assign (bk X w (hw48 hw) 6) (.const 1))))))

/-- **The parent's type code** into `t_v`, the block cleared. -/
def parA (cls : LS (14 + (w + 1))) : LS (7 + abC X) :=
  .seq (ptL X w hw) (.seq (cls.rename (blkC X w (hw48 hw)))
    (.seq (.assign (tvR X w hw) (.var (blkC X w (hw48 hw) (tyR w)))) (zeroL (blkL X w hw))))

theorem tvR_val : (tvR X w hw).val = 121 + w := by simp [tvR, scC_val]; omega

end Lay

/-! ### The parent's classification -/

section ParA

variable (X w : ℕ) (hw : 310 + w ≤ X)

theorem parA_run (Θ : FullParams) (cls : LS (14 + (w + 1))) (Sp Bp : Polynomial ℕ)
    (hcls : ClsSpec w Θ cls Sp Bp) {n d : ℕ} (h2 : 2 * d ≤ n - 1) (v : RegNode n) (τ0 : Fin (7 + abC X) → ℕ)
    {W : ℕ} (hm0 : msz τ0 ≤ W) (hnW : n * n + 3 ≤ W) (hBW : Bp.eval n ≤ W)
    (vsc : ∀ x : Fin X, 2 ≤ x.val → x.val < 310 + w → τ0 (scC X x) = 0)
    (v0 : τ0 (pRC X 0) = n) (v1 : τ0 (pRC X 1) = d) (v2 : τ0 (pRC X 2) = encE v.E)
    (v3 : τ0 (pRC X 3) = encA v.A) :
    LS.Run (parA X w hw cls) τ0 (Function.update τ0 (tvR X w hw) (tyCode (Θ.nodeType d v)))
      (18 + Sp.eval n + 3 + (3 * (14 + (w + 1)) + 1)) W := by
  have hw' := hw48 hw
  have hinj := blkC_inj X w hw'
  have hd : d ≤ n := by omega
  have po : ∀ i : Fin 64, (pRC X i).val < 75 := fun i => by rw [pRC_val]; omega
  have e0 : merge (blkC X w hw') τ0 (Fin.append (topR 0 0 0 0 0 0 0 0 0 0 0 0 0 0) 0) = τ0 := by
    have hb : τ0 ∘ blkC X w hw' = 0 := funext fun i => vsc ⟨2 + i.val, by omega⟩ (Nat.le_add_right _ _)
      (by show 2 + i.val < 310 + w; have := i.isLt; omega)
    have := merge_self hinj τ0
    rwa [hb, ← append_zero', ← topR_zero] at this
  have sn : Nat.size n ≤ n * n + 3 := size_le_nn le_rfl
  have sd : Nat.size d ≤ n * n + 3 := size_le_nn hd
  have sE : Nat.size (encE v.E) ≤ n * n + 3 := size_le_nn' (size_encE_le _)
  have sA : Nat.size (encA v.A) ≤ n * n + 3 := size_le_nn' (size_encA_le _)
  have s1 : Nat.size 1 ≤ n * n + 3 := by rw [Nat.size_one]; omega
  have hcode : Nat.size (tyCode (Θ.nodeType d v)) ≤ n * n + 3 :=
    (Nat.size_le.2 (show tyCode (Θ.nodeType d v) < 2 ^ 3 by cases Θ.nodeType d v <;> simp [tyCode])).trans
      (by omega)
  have mA : ∀ (h : Fin 14 → ℕ) (t : Fin (w + 1) → ℕ), (∀ i, Nat.size (h i) ≤ n * n + 3) →
      (∀ i, Nat.size (t i) ≤ n * n + 3) → msz (merge (blkC X w hw') τ0 (Fin.append h t)) ≤ W := fun h t hh ht =>
    (msz_merge_le hinj _ _).trans (max_le ((msz_append_le _ _).trans
      (max_le ((RM.msz_le_of _ _ hh).trans hnW) ((RM.msz_le_of _ _ ht).trans hnW))) hm0)
  have mH : ∀ h : Fin 14 → ℕ, (∀ i, Nat.size (h i) ≤ n * n + 3) →
      msz (merge (blkC X w hw') τ0 (Fin.append h 0)) ≤ W := fun h hh => mA h 0 hh (fun i => by simp)
  -- the parent's node state
  have r1 := run_bk X w hw' τ0 (topR 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (topR n 0 0 0 0 0 0 0 0 0 0 0 0 0) 0
    (.var (pRC X 0)) (x := n) (by show merge _ _ _ _ = _; rw [merge_out X w hw' _ _ _ (Or.inl (po 0)), v0])
    (by funext j; fin_cases j <;> rfl) (mH _ fun i => by fin_cases i <;> simp)
  have r2 := run_bk X w hw' τ0 (topR n 0 0 0 0 0 0 0 0 0 0 0 0 0) (topR n d 0 0 0 0 0 0 0 0 0 0 0 0) 1
    (.var (pRC X 1)) (x := d) (by show merge _ _ _ _ = _; rw [merge_out X w hw' _ _ _ (Or.inl (po 1)), v1])
    (by funext j; fin_cases j <;> rfl) (mH _ fun i => by fin_cases i <;> simp <;> assumption)
  have r3 := run_bk X w hw' τ0 (topR n d 0 0 0 0 0 0 0 0 0 0 0 0) (topR n d (encE v.E) 0 0 0 0 0 0 0 0 0 0 0) 2
    (.var (pRC X 2)) (x := encE v.E)
    (by show merge _ _ _ _ = _; rw [merge_out X w hw' _ _ _ (Or.inl (po 2)), v2])
    (by funext j; fin_cases j <;> rfl) (mH _ fun i => by fin_cases i <;> simp <;> assumption)
  have r4 := run_bk X w hw' τ0 (topR n d (encE v.E) 0 0 0 0 0 0 0 0 0 0 0)
    (topR n d (encE v.E) (encA v.A) 0 0 0 0 0 0 0 0 0 0) 3 (.var (pRC X 3)) (x := encA v.A)
    (by show merge _ _ _ _ = _; rw [merge_out X w hw' _ _ _ (Or.inl (po 3)), v3])
    (by funext j; fin_cases j <;> rfl) (mH _ fun i => by fin_cases i <;> simp <;> assumption)
  have r5 := run_bk X w hw' τ0 (topR n d (encE v.E) (encA v.A) 0 0 0 0 0 0 0 0 0 0)
    (topR n d (encE v.E) (encA v.A) 0 1 0 0 0 0 0 0 0 0) 5 (.const 1) (x := 1) rfl
    (by funext j; fin_cases j <;> rfl) (mH _ fun i => by fin_cases i <;> simp <;> assumption)
  have r6 := run_bk X w hw' τ0 (topR n d (encE v.E) (encA v.A) 0 1 0 0 0 0 0 0 0 0)
    (topR n d (encE v.E) (encA v.A) 0 1 1 0 0 0 0 0 0 0) 6 (.const 1) (x := 1) rfl
    (by funext j; fin_cases j <;> rfl) (mH _ fun i => by fin_cases i <;> simp <;> first | assumption | omega)
  rw [e0] at r1
  have rP : LS.Run (ptL X w hw) τ0 (merge (blkC X w hw') τ0 (nodeSt (w + 1) n d 0 v)) 18 W :=
    ((r1.seq (r2.seq (r3.seq (r4.seq (r5.seq r6))))).mono (by simp only [RM.LE.steps]; omega) le_rfl).congr_out rfl
  -- the classification
  obtain ⟨hex, hst, hmb⟩ := hcls n d h2 0 (by omega) v
  have hns : msz (nodeSt (w + 1) n d 0 v) ≤ W := by
    refine (msz_append_le _ _).trans (max_le ((RM.msz_le_of _ _ fun i => ?_).trans hnW) (by rw [msz_zero_fn]; omega))
    fin_cases i <;> simp <;> first | assumption | omega
  have rc : LS.Run cls (nodeSt (w + 1) n d 0 v) (clsSt w Θ n d 0 v) (Sp.eval n) W :=
    LS.Run.of_mb hex hst (hmb.trans hBW) hns
  have r7 := LS.Run.rename hinj (τ := merge (blkC X w hw') τ0 (nodeSt (w + 1) n d 0 v))
    (by rw [merge_comp hinj]; exact rc) (by rw [mszOut_merge]; exact (mszOut_le_msz _).trans hm0)
  rw [merge_merge] at r7
  have hcs : clsSt w Θ n d 0 v = Fin.append (topR n d (encE v.E) (encA v.A) 0 1 1 0 0 0 0 0 0 0)
      (Function.update 0 0 (tyCode (Θ.nodeType d v))) := by
    unfold clsSt nodeSt topSt tyR; rw [update_append_natAdd]
  rw [hcs] at r7
  -- saving the code
  have hW3 := mA (topR n d (encE v.E) (encA v.A) 0 1 1 0 0 0 0 0 0 0) (Function.update 0 0 (tyCode (Θ.nodeType d v)))
    (fun i => by fin_cases i <;> simp <;> first | assumption | omega)
    (fun i => by rw [Function.update_apply]; split_ifs <;> first | assumption | simp)
  have r8 := LS.Run.assign (tvR X w hw) (.var (blkC X w hw' (tyR w))) hW3
  have hnb : ∀ i, blkC X w hw' i ≠ tvR X w hw := fun i hi => by
    have := congrArg Fin.val hi; rw [blkC_val, tvR_val] at this; have := i.isLt; omega
  rw [RM.LE.eval, merge_apply hinj, update_merge_out _ _ hnb] at r8
  have hty : Fin.append (topR n d (encE v.E) (encA v.A) 0 1 1 0 0 0 0 0 0 0)
      (Function.update 0 0 (tyCode (Θ.nodeType d v))) (tyR w) = tyCode (Θ.nodeType d v) := by
    simp [tyR]
  rw [hty] at r8
  -- clearing the block
  have hT : msz (Function.update τ0 (tvR X w hw) (tyCode (Θ.nodeType d v))) ≤ W :=
    (RM.msz_update_le _ _ _).trans (max_le hm0 (hcode.trans hnW))
  have hW4 : msz (merge (blkC X w hw') (Function.update τ0 (tvR X w hw) (tyCode (Θ.nodeType d v)))
      (Fin.append (topR n d (encE v.E) (encA v.A) 0 1 1 0 0 0 0 0 0 0)
        (Function.update 0 0 (tyCode (Θ.nodeType d v))))) ≤ W :=
    (msz_merge_le hinj _ _).trans (max_le ((msz_append_le _ _).trans (max_le
      ((RM.msz_le_of _ _ fun i => by fin_cases i <;> simp <;> first | assumption | omega).trans hnW)
      ((RM.msz_le_of _ _ fun i => by rw [Function.update_apply]; split_ifs <;> first | assumption | simp).trans
        hnW))) hT)
  have r9 := zeroL_run (blkL X w hw) _ hW4
  refine ((rP.seq (r7.seq (r8.seq r9))).mono (by simp only [blkL, List.length_ofFn, RM.LE.steps]; omega)
    le_rfl).congr_out ?_
  funext r
  by_cases hr : ∃ i, blkC X w hw' i = r
  · obtain ⟨i, rfl⟩ := hr
    rw [if_pos ((mem_blkL X w hw _).2 ⟨i, rfl⟩), Function.update_of_ne (hnb i)]
    exact (vsc ⟨2 + i.val, by omega⟩ (Nat.le_add_right _ _) (by show 2 + i.val < 310 + w; have := i.isLt; omega)).symm
  · rw [if_neg (fun h => hr ((mem_blkL X w hw _).1 h)), merge_apply_of _ _ (fun i hi => hr ⟨i, hi⟩)]

end ParA


/-! ### The count of a BASE-type child -/

section Count

open BaseCount BaseNode

/-- The count read from the table. -/
def lkV (n d E A : ℕ) : ℕ :=
  arr (2 ^ (setM E n * setM E n + 1)) (tabF (setM E n) (setM E n + 1) 0) (4 ^ setM E n) /
    (2 ^ (setM E n * setM E n + 1)) ^ code (setM E n) (fun u => hcnt (n + 1) (setY (n + 1) n d E A n) (setM E n) u) %
      2 ^ (setM E n * setM E n + 1)

/-- The final state of `bPre`. -/
def bFin (n d E A : ℕ) : Fin NBB → ℕ :=
  bstate (topR n d E A 0 1 1 0 0 0 0 0 0 0)
    (gS 0 (setM E n) (n + 1) (setP (n + 1) E n) (setY (n + 1) n d E A n) 0 0 0 (2 ^ (setM E n * setM E n + 1))
      (4 ^ setM E n) (arr (2 ^ (setM E n * setM E n + 1)) (tabF (setM E n) (setM E n + 1) 0) (4 ^ setM E n))
      0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
    (aX 0 (lkV n d E A) 0 0 0 0 0 0 0 0 0 0) (kS (n + 1) (setM E n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)

/-- **`bPre` on any node data**: the count is read from the table. -/
theorem bPre_run_gen {n d E A : ℕ} (hE : E < 2 ^ n) (hA : A < 2 ^ (n * n)) (hd : d ≤ n) :
    LS.Run bPre (bstate (topR n d E A 0 1 1 0 0 0 0 0 0 0) (gS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
      (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (bFin n d E A) (SPre n (setM E n)) (Nat.size (VB n (setM E n))) := by
  set m := setM E n with hm
  have hmn : m ≤ n := setM_le E n
  have hb := dpb_VB (n := n) hmn
  have hP8 := @poly_le n
  have hV1 : 1 ≤ VB n m := one_le_VB
  have hnV : n ≤ VB n m := le_VB (Nat.lt_two_pow_self) (by nlinarith)
  have hdV : d ≤ VB n m := hd.trans hnV
  have hEV : E ≤ VB n m := le_VB hE (by nlinarith)
  have hAV : A ≤ VB n m := le_VB hA (by nlinarith)
  have hPV : setP (n + 1) E n ≤ VB n m :=
    (setP_lt (by omega) (by omega)).le.trans (hb.powB (by omega))
  have hYV : setY (n + 1) n d E A n ≤ VB n m :=
    (setY_lt (by omega)).le.trans (hb.powB (by omega))
  have hTV : arr (2 ^ (m * m + 1)) (tabF m (m + 1) 0) (4 ^ m) ≤ VB n m :=
    (tab_lt rfl (Or.inr rfl) le_rfl).le.trans (hb.powT (by omega))
  have ht0 : msz (topR n d E A 0 1 1 0 0 0 0 0 0 0) ≤ Nat.size (VB n m) := by
    apply msz_topR_le'
    simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    exact ⟨hnV, hdV, hEV, hAV, Nat.zero_le _, hV1, hV1, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have ha0 : msz (aX 0 0 0 0 0 0 0 0 0 0 0 0) ≤ Nat.size (VB n m) := msz_aX_le_zero
  have h1 := run_bSetupL (V := VB n m) (n := n) (d := d) (E := E) (A := A) (o := 0) (r := 1) (f := 1)
    (c := 0) (x8 := 0) (x9 := 0) (x10 := 0) (x11 := 0) (x12 := 0) (x13 := 0) (ty := 0)
    (two_pow_le_VB poly_le) hE hA hd ht0 (Nat.zero_le _)
  have h2 := run_dpL (V := VB n m) (ty := 0) (P := setP (n + 1) E n) (Y := setY (n + 1) n d E A n)
    (t := topR n d E A 0 1 1 0 0 0 0 0 0 0) (a := aX 0 0 0 0 0 0 0 0 0 0 0 0) hb
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
        exact ⟨Nat.zero_le _, hPV, hYV⟩)
    ht0 ha0
  have h3 := run_bNL (V := VB n m) (ty := 0) (P := setP (n + 1) E n) (Y := setY (n + 1) n d E A n)
    (T := arr (2 ^ (m * m + 1)) (tabF m (m + 1) 0) (4 ^ m)) (t := topR n d E A 0 1 1 0 0 0 0 0 0 0) hb
    (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
        exact ⟨Nat.zero_le _, hPV, hYV, hTV⟩) ht0
  exact (h1.seq (h2.seq h3)).mono (by unfold SPre; omega) le_rfl

end Count


theorem msz_bFin {n d E A : ℕ} (hE : E < 2 ^ n) (hA : A < 2 ^ (n * n)) (hd : d ≤ n) :
    msz (bFin n d E A) ≤ Nat.size (VB n (setM E n)) := by
  unfold bFin
  set m := setM E n with hm
  have hmn : m ≤ n := setM_le E n
  have hb := dpb_VB (n := n) hmn
  have hP8 := @poly_le n
  have hV1 : 1 ≤ VB n m := one_le_VB
  have hnV : n ≤ VB n m := le_VB (Nat.lt_two_pow_self) (by nlinarith)
  have hBV : n + 1 ≤ VB n m := hb.hBV
  have hmV : m ≤ VB n m := hmn.trans hnV
  have hdV : d ≤ VB n m := hd.trans hnV
  have hEV : E ≤ VB n m := le_VB hE (by nlinarith)
  have hAV : A ≤ VB n m := le_VB hA (by nlinarith)
  have hPV : setP (n + 1) E n ≤ VB n m := (setP_lt (by omega) (by omega)).le.trans (hb.powB (by omega))
  have hYV : setY (n + 1) n d E A n ≤ VB n m := (setY_lt (by omega)).le.trans (hb.powB (by omega))
  have hTV : arr (2 ^ (m * m + 1)) (tabF m (m + 1) 0) (4 ^ m) ≤ VB n m :=
    (tab_lt rfl (Or.inr rfl) le_rfl).le.trans (hb.powT (by omega))
  have hBT := hb.BTV
  have hq4 := hb.q4V
  have hlk : lkV n d E A ≤ VB n m := by
    unfold lkV
    exact (Nat.mod_lt _ (by positivity)).le.trans hBT
  have sz : ∀ x, x ≤ VB n m → Nat.size x ≤ Nat.size (VB n m) := fun x hx => Nat.size_le_size hx
  refine msz_bstate_le _ _ _ _ ?_ ?_ ?_ ?_ <;> refine RM.msz_le_of _ _ fun i => sz _ ?_
  · fin_cases i <;> simp <;> first | assumption | omega
  · fin_cases i <;> (first
      | exact Nat.zero_le _ | exact hTV | exact hPV | exact hYV | exact hBT | exact hq4
      | exact hmV | exact hBV | exact hlk | exact hnV | exact hdV | exact hEV | exact hAV | exact hV1
      | (simp; first | assumption | omega))
  · fin_cases i <;> (first
      | exact Nat.zero_le _ | exact hTV | exact hPV | exact hYV | exact hBT | exact hq4
      | exact hmV | exact hBV | exact hlk | exact hnV | exact hdV | exact hEV | exact hAV | exact hV1
      | (simp; first | assumption | omega))
  · fin_cases i <;> (first
      | exact Nat.zero_le _ | exact hTV | exact hPV | exact hYV | exact hBT | exact hq4
      | exact hmV | exact hBV | exact hlk | exact hnV | exact hdV | exact hEV | exact hAV | exact hV1
      | (simp; first | assumption | omega))

/-! ### The count on the coin's registers -/

section CountC

variable (X w : ℕ) (hw : 310 + w ≤ X)

/-- `bPre`'s registers: the block's top registers, then `53 + w …`. -/
def fBc (i : Fin NBB) : Fin (7 + abC X) :=
  if h : i.val < 14 then bk X w (hw48 hw) ⟨i.val, h⟩ else scC X ⟨39 + w + i.val, by
    have hi : i.val < 81 := i.isLt; omega⟩

theorem fBc_val (i : Fin NBB) : (fBc X w hw i).val = if i.val < 14 then 75 + i.val else 112 + w + i.val := by
  unfold fBc; split_ifs with h
  · rw [bk_val]
  · rw [scC_val]; simp only; omega

theorem fBc_inj : Function.Injective (fBc X w hw) := fun i j h => by
  have := congrArg Fin.val h
  rw [fBc_val, fBc_val] at this
  have hi : i.val < 81 := i.isLt; have hj : j.val < 81 := j.isLt
  apply Fin.ext; split_ifs at this <;> omega

/-- `bPre`'s other registers. -/
def bpL : List (Fin (7 + abC X)) := List.ofFn (fun i : Fin 67 => scC X ⟨53 + w + i.val, by omega⟩)

theorem mem_bpL (r : Fin (7 + abC X)) : r ∈ bpL X w hw ↔ 126 + w ≤ r.val ∧ r.val < 193 + w := by
  simp only [bpL, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩; rw [scC_val]; simp only; have := i.isLt; omega
  · intro ⟨h1, h2⟩
    refine ⟨⟨r.val - 126 - w, by omega⟩, Fin.ext ?_⟩
    rw [scC_val]; simp; omega

theorem NcR_val : (NcR X w hw).val = 125 + w := by simp [NcR, scC_val]; omega

/-- **The count** into `N_c`: `bPre` on the block's top registers and `53 + w …`, the count saved, those
registers cleared. -/
def countC : LS (7 + abC X) :=
  .seq (bPre.rename (fBc X w hw)) (.seq (.assign (NcR X w hw) (.var (fBc X w hw (AX 1)))) (zeroL (bpL X w hw)))

theorem bst_zero (t : Fin 14 → ℕ) :
    bstate t (gS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0)
      (kS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) = Fin.append t 0 := by
  have e1 : gS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 = 0 := by funext i; fin_cases i <;> rfl
  have e2 : aX 0 0 0 0 0 0 0 0 0 0 0 0 = 0 := by funext i; fin_cases i <;> rfl
  have e3 : kS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 = 0 := by funext i; fin_cases i <;> rfl
  rw [bstate, e1, e2, e3, append_zero', append_zero']

theorem countC_run {n d E A : ℕ} (hE : E < 2 ^ n) (hA : A < 2 ^ (n * n)) (hd : d ≤ n) (τ : Fin (7 + abC X) → ℕ)
    {W : ℕ} (hm : msz τ ≤ W) (hVW : Nat.size (VB n (setM E n)) ≤ W)
    (hτ : ∀ i : Fin 14, τ (bk X w (hw48 hw) i) = topR n d E A 0 1 1 0 0 0 0 0 0 0 i)
    (h0 : ∀ r ∈ bpL X w hw, τ r = 0) :
    LS.Run (countC X w hw) τ (Function.update τ (NcR X w hw) (lkV n d E A)) (SPre n (setM E n) + 3 + (3 * 67 + 1))
      W := by
  have hinj := fBc_inj X w hw
  have hτB : τ ∘ fBc X w hw = Fin.append (topR n d E A 0 1 1 0 0 0 0 0 0 0) 0 := by
    funext i
    simp only [Function.comp_apply]
    by_cases hi : i.val < 14
    · have e : fBc X w hw i = bk X w (hw48 hw) ⟨i.val, hi⟩ := by unfold fBc; rw [dif_pos hi]
      rw [e, hτ]
      have e2 : i = Fin.castAdd _ (⟨i.val, hi⟩ : Fin 14) := Fin.ext rfl
      conv_rhs => rw [e2]
      rw [Fin.append_left]
    · have hr : fBc X w hw i ∈ bpL X w hw := by
        rw [mem_bpL, fBc_val, if_neg hi]; have hi' : i.val < 81 := i.isLt; omega
      rw [h0 _ hr]
      have e2 : i = Fin.natAdd 14 (⟨i.val - 14, by have hi' : i.val < 81 := i.isLt; omega⟩ : Fin 67) :=
        Fin.ext (by simp; omega)
      rw [e2, Fin.append_right]; rfl
  have r1 := bPre_run_gen hE hA hd
  rw [bst_zero, ← hτB] at r1
  have r1' := LS.Run.rename hinj (τ := τ) (r1.mono le_rfl hVW) ((mszOut_le_msz _).trans hm)
  -- saving the count
  have hNc : ∀ i, fBc X w hw i ≠ NcR X w hw := fun i h => by
    have := congrArg Fin.val h; rw [fBc_val, NcR_val] at this; have hi : i.val < 81 := i.isLt
    split_ifs at this <;> omega
  have hlk : bFin n d E A (AX 1) = lkV n d E A := by simp [bFin]
  have hmB := (msz_bFin hE hA hd).trans hVW
  have hW2 : msz (merge (fBc X w hw) τ (bFin n d E A)) ≤ W :=
    (msz_merge_le hinj _ _).trans (max_le hmB hm)
  have r2 := LS.Run.assign (NcR X w hw) (.var (fBc X w hw (AX 1))) hW2
  rw [RM.LE.eval, merge_apply hinj, hlk, update_merge_out _ _ hNc] at r2
  have hW3 : msz (merge (fBc X w hw) (Function.update τ (NcR X w hw) (lkV n d E A)) (bFin n d E A)) ≤ W := by
    refine (msz_merge_le hinj _ _).trans (max_le hmB ((RM.msz_update_le _ _ _).trans (max_le hm ?_)))
    exact (Nat.size_le_size (show lkV n d E A ≤ VB n (setM E n) from by
      unfold lkV; exact (Nat.mod_lt _ (by positivity)).le.trans (dpb_VB (setM_le E n)).BTV)).trans hVW
  have r3 := zeroL_run (bpL X w hw) _ hW3
  refine ((r1'.seq (r2.seq r3)).mono (by simp only [RM.LE.steps, bpL, List.length_ofFn]; omega) le_rfl).congr_out ?_
  funext r
  by_cases hr : r ∈ bpL X w hw
  · rw [if_pos hr]
    have hNr : r ≠ NcR X w hw := fun e => by
      rw [mem_bpL, e, NcR_val] at hr; omega
    rw [Function.update_of_ne hNr, h0 r hr]
  · rw [if_neg hr]
    by_cases hb : ∃ i, fBc X w hw i = r
    · obtain ⟨i, rfl⟩ := hb
      rw [merge_apply hinj]
      have hi : i.val < 14 := by
        by_contra hi
        apply hr; rw [mem_bpL, fBc_val, if_neg hi]; have : i.val < 81 := i.isLt; omega
      rw [Function.update_of_ne (hNc i), ← Function.comp_apply (f := τ), hτB]
      obtain ⟨k, rfl⟩ : ∃ k : Fin 14, Fin.castAdd _ k = i := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      simp [bFin, bstate]
    · rw [merge_apply_of _ _ (fun i hi => hb ⟨i, hi⟩)]

end CountC


/-! ### The child's classification -/

section ChB

variable (X w : ℕ) (hw : 310 + w ≤ X)

theorem tcR_val : (tcR X w hw).val = 122 + w := by simp [tcR, scC_val]; omega
theorem EcR_val : (EcR X w hw).val = 123 + w := by simp [EcR, scC_val]; omega
theorem AcR_val : (AcR X w hw).val = 124 + w := by simp [AcR, scC_val]; omega

/-- **The child's state and type code**: `chL`, `cls`, then `t_c`, `E'`, `A'` saved. -/
def chB (cls : LS (14 + (w + 1))) : LS (7 + abC X) :=
  .seq (chL X w (hw48 hw)) (.seq (cls.rename (blkC X w (hw48 hw)))
    (.seq (.assign (tcR X w hw) (.var (blkC X w (hw48 hw) (tyR w))))
    (.seq (.assign (EcR X w hw) (.var (bk X w (hw48 hw) 2))) (.assign (AcR X w hw) (.var (bk X w (hw48 hw) 3))))))

/-- The classified state of a node in the block. -/
def clsB (n d : ℕ) (c : RegNode n) (t : ℕ) : Fin (14 + (w + 1)) → ℕ :=
  Fin.append (topR n d (encE c.E) (encA c.A) 0 1 1 0 0 0 0 0 0 0) (Function.update 0 0 t)

theorem chB_run (Θ : FullParams) (cls : LS (14 + (w + 1))) (Sp Bp : Polynomial ℕ)
    (hcls : ClsSpec w Θ cls Sp Bp) {n d : ℕ} (h2 : 2 * d ≤ n - 1) (v : RegNode n) (u : Fin n) (S : Finset (Fin n))
    (τ1 : Fin (7 + abC X) → ℕ) {W : ℕ} (hm0 : msz τ1 ≤ W) (hBW : Bp.eval n ≤ W)
    (hW1 : (n * n + 1 + 2) * (n + 1) + 1 ≤ W) (hW2 : (n + 2 + 2) * (1 + 1) + 1 ≤ W)
    (vsc : ∀ x : Fin X, 2 ≤ x.val → x.val < 48 + w → τ1 (scC X x) = 0)
    (vp : ∀ i : Fin 64, τ1 (pRC X i) = Function.update (propB n d (encE v.E) (encA v.A) u 0) 7 (encE S) i) :
    LS.Run (chB X w hw cls) τ1
      (merge (blkC X w (hw48 hw)) (Function.update (Function.update (Function.update τ1 (tcR X w hw)
        (tyCode (Θ.nodeType d (v.expose u S)))) (EcR X w hw) (encE (v.expose u S).E)) (AcR X w hw)
        (encA (v.expose u S).A)) (clsB w n d (v.expose u S) (tyCode (Θ.nodeType d (v.expose u S)))))
      (chS n + Sp.eval n + 9) W := by
  have hw' := hw48 hw
  have hinj := blkC_inj X w hw'
  have hd : d ≤ n := by omega
  have nnW : n * n + 3 ≤ W := le_trans (by nlinarith) hW1
  set c := v.expose u S with hc
  have r1 := chL_run_gen X w hw' d v u S hd τ1 hm0 vsc vp hW1 hW2
  rw [← hc] at r1
  -- the classification
  obtain ⟨hex, hst, hmb⟩ := hcls n d h2 0 (by omega) c
  have sE : Nat.size (encE c.E) ≤ n * n + 3 := size_le_nn' (size_encE_le _)
  have sA : Nat.size (encA c.A) ≤ n * n + 3 := size_le_nn' (size_encA_le _)
  have sn : Nat.size n ≤ n * n + 3 := size_le_nn le_rfl
  have sd : Nat.size d ≤ n * n + 3 := size_le_nn hd
  have s1 : Nat.size 1 ≤ n * n + 3 := by rw [Nat.size_one]; omega
  have hcode : Nat.size (tyCode (Θ.nodeType d c)) ≤ n * n + 3 :=
    (Nat.size_le.2 (show tyCode (Θ.nodeType d c) < 2 ^ 3 by cases Θ.nodeType d c <;> simp [tyCode])).trans
      (by omega)
  have hns : msz (nodeSt (w + 1) n d 0 c) ≤ W := by
    refine (msz_append_le _ _).trans (max_le ((RM.msz_le_of _ _ fun i => ?_).trans nnW) (by rw [msz_zero_fn]; omega))
    fin_cases i <;> simp <;> first | assumption | omega
  have rc : LS.Run cls (nodeSt (w + 1) n d 0 c) (clsSt w Θ n d 0 c) (Sp.eval n) W :=
    LS.Run.of_mb hex hst (hmb.trans hBW) hns
  have r2 := LS.Run.rename hinj (τ := merge (blkC X w hw') τ1 (nodeSt (w + 1) n d 0 c))
    (by rw [merge_comp hinj]; exact rc) (by rw [mszOut_merge]; exact (mszOut_le_msz _).trans hm0)
  rw [merge_merge] at r2
  have hcs : clsSt w Θ n d 0 c = clsB w n d c (tyCode (Θ.nodeType d c)) := by
    unfold clsSt nodeSt topSt tyR clsB; rw [update_append_natAdd]
  rw [hcs] at r2
  -- saving
  have mB : ∀ T : Fin (7 + abC X) → ℕ, msz T ≤ W →
      msz (merge (blkC X w hw') T (clsB w n d c (tyCode (Θ.nodeType d c)))) ≤ W := fun T hT =>
    (msz_merge_le hinj _ _).trans (max_le ((msz_append_le _ _).trans (max_le
      ((RM.msz_le_of _ _ fun i => by fin_cases i <;> simp <;> first | assumption | omega).trans nnW)
      ((RM.msz_le_of _ _ fun i => by rw [Function.update_apply]; split_ifs <;> first | assumption | simp).trans
        nnW))) hT)
  have nb : ∀ (r : Fin (7 + abC X)), 120 + w ≤ r.val → ∀ i, blkC X w hw' i ≠ r := fun r hr i hi => by
    have := congrArg Fin.val hi; rw [blkC_val] at this; have := i.isLt; omega
  have r3 := LS.Run.assign (tcR X w hw) (.var (blkC X w hw' (tyR w))) (mB τ1 hm0)
  rw [RM.LE.eval, merge_apply hinj, update_merge_out _ _ (nb _ (by rw [tcR_val]; omega))] at r3
  have e3 : clsB w n d c (tyCode (Θ.nodeType d c)) (tyR w) = tyCode (Θ.nodeType d c) := by simp [clsB, tyR]
  rw [e3] at r3
  have hT1 : msz (Function.update τ1 (tcR X w hw) (tyCode (Θ.nodeType d c))) ≤ W :=
    (RM.msz_update_le _ _ _).trans (max_le hm0 (hcode.trans nnW))
  have r4 := LS.Run.assign (EcR X w hw) (.var (bk X w hw' 2)) (mB _ hT1)
  rw [RM.LE.eval, merge_apply hinj, update_merge_out _ _ (nb _ (by rw [EcR_val]; omega))] at r4
  have e4 : clsB w n d c (tyCode (Θ.nodeType d c)) (Fin.castAdd (w + 1) 2) = encE c.E := by simp [clsB]
  rw [e4] at r4
  have hT2 : msz (Function.update (Function.update τ1 (tcR X w hw) (tyCode (Θ.nodeType d c))) (EcR X w hw)
      (encE c.E)) ≤ W := (RM.msz_update_le _ _ _).trans (max_le hT1 (sE.trans nnW))
  have r5 := LS.Run.assign (AcR X w hw) (.var (bk X w hw' 3)) (mB _ hT2)
  rw [RM.LE.eval, merge_apply hinj, update_merge_out _ _ (nb _ (by rw [AcR_val]; omega))] at r5
  have e5 : clsB w n d c (tyCode (Θ.nodeType d c)) (Fin.castAdd (w + 1) 3) = encA c.A := by simp [clsB]
  rw [e5] at r5
  exact (r1.seq (r2.seq (r3.seq (r4.seq r5)))).mono (by simp only [RM.LE.steps]; omega) le_rfl

end ChB


/-! ### The prefix -/

section Pre

variable (X w : ℕ) (hw : 310 + w ≤ X)

/-- **The prefix**: `t_v`, `t_c`, `E'`, `A'` and, at BASE-type children, `N_c`. -/
def coinPre (cls : LS (14 + (w + 1))) : LS (7 + abC X) :=
  .seq (parA X w hw cls) (.seq (chB X w hw cls) (.seq (.ite (.bin .lt (.var (tcR X w hw)) (.const 2))
    (countC X w hw) .skip) (zeroL (blkL X w hw))))

/-- The count saved at a child with type code `t`. -/
def ncV (n d : ℕ) (c : RegNode n) (t : ℕ) : ℕ := if t < 2 then lkV n d (encE c.E) (encA c.A) else 0

/-- The count's operation count: the table's preparation at BASE children only. -/
def cntS (n : ℕ) (E t : ℕ) : ℕ := if t < 2 then SPre n (setM E n) + 3 + (3 * 67 + 1) else 1

/-- The state after the prefix. -/
def preSt (τ0 : Fin (7 + abC X) → ℕ) (tv tc E' A' Nc : ℕ) : Fin (7 + abC X) → ℕ :=
  Function.update (Function.update (Function.update (Function.update (Function.update τ0 (tvR X w hw) tv)
    (tcR X w hw) tc) (EcR X w hw) E') (AcR X w hw) A') (NcR X w hw) Nc

theorem coinPre_run (Θ : FullParams) (cls : LS (14 + (w + 1))) (Sp Bp : Polynomial ℕ)
    (hcls : ClsSpec w Θ cls Sp Bp) {n d : ℕ} (h2 : 2 * d ≤ n - 1) (v : RegNode n) (u : Fin n) (S : Finset (Fin n))
    (τ0 : Fin (7 + abC X) → ℕ) {W : ℕ} (hm0 : msz τ0 ≤ W) (hBW : Bp.eval n ≤ W)
    (hW1 : (n * n + 1 + 2) * (n + 1) + 1 ≤ W) (hW2 : (n + 2 + 2) * (1 + 1) + 1 ≤ W)
    (hVW : tyCode (Θ.nodeType d (v.expose u S)) < 2 → Nat.size (VB n (setM (encE (v.expose u S).E) n)) ≤ W)
    (vsc : ∀ x : Fin X, 2 ≤ x.val → x.val < 310 + w → τ0 (scC X x) = 0)
    (vp : ∀ i : Fin 64, τ0 (pRC X i) = Function.update (propB n d (encE v.E) (encA v.A) u 0) 7 (encE S) i) :
    LS.Run (coinPre X w hw cls) τ0
      (preSt X w hw τ0 (tyCode (Θ.nodeType d v)) (tyCode (Θ.nodeType d (v.expose u S))) (encE (v.expose u S).E)
        (encA (v.expose u S).A) (ncV n d (v.expose u S) (tyCode (Θ.nodeType d (v.expose u S)))))
      ((18 + Sp.eval n + 3 + (3 * (14 + (w + 1)) + 1)) + ((chS n + Sp.eval n + 9) +
        ((4 + 4 + cntS n (encE (v.expose u S).E) (tyCode (Θ.nodeType d (v.expose u S)))) + (3 * (14 + (w + 1)) + 1)))) W := by
  have hw' := hw48 hw
  have hinj := blkC_inj X w hw'
  have hd : d ≤ n := by omega
  have nnW : n * n + 3 ≤ W := le_trans (by nlinarith) hW1
  have hcv8 : tyCode (Θ.nodeType d v) < 2 ^ 3 := by cases Θ.nodeType d v <;> simp [tyCode]
  have hcc8 : tyCode (Θ.nodeType d (v.expose u S)) < 2 ^ 3 := by cases Θ.nodeType d (v.expose u S) <;> simp [tyCode]
  set c := v.expose u S with hc
  set tv := tyCode (Θ.nodeType d v)
  set tc := tyCode (Θ.nodeType d c)
  have hpv : ∀ i : Fin 64, (pRC X i).val < 75 := fun i => by rw [pRC_val]; omega
  have v0 : τ0 (pRC X 0) = n := by rw [vp]; rfl
  have v1 : τ0 (pRC X 1) = d := by rw [vp]; rfl
  have v2 : τ0 (pRC X 2) = encE v.E := by rw [vp]; rfl
  have v3 : τ0 (pRC X 3) = encA v.A := by rw [vp]; rfl
  -- 1. the parent
  have r1 := parA_run X w hw Θ cls Sp Bp hcls h2 v τ0 hm0 nnW hBW vsc v0 v1 v2 v3
  have hcv : Nat.size tv ≤ n * n + 3 := (Nat.size_le.2 hcv8).trans (by omega)
  set τ1 := Function.update τ0 (tvR X w hw) tv with hτ1
  have hm1 : msz τ1 ≤ W := (RM.msz_update_le _ _ _).trans (max_le hm0 (hcv.trans nnW))
  have ntv : ∀ x : Fin X, x.val < 48 + w → scC X x ≠ tvR X w hw := fun x hx h => by
    have := congrArg Fin.val h; rw [scC_val, tvR_val] at this; omega
  have vsc1 : ∀ x : Fin X, 2 ≤ x.val → x.val < 48 + w → τ1 (scC X x) = 0 := fun x h1 h2' => by
    rw [hτ1, Function.update_of_ne (ntv x h2')]; exact vsc x h1 (by omega)
  have vp1 : ∀ i : Fin 64, τ1 (pRC X i) = Function.update (propB n d (encE v.E) (encA v.A) u 0) 7 (encE S) i :=
    fun i => by
      rw [hτ1, Function.update_of_ne (fun h => by
        have := congrArg Fin.val h; rw [pRC_val, tvR_val] at this; omega)]
      exact vp i
  -- 2. the child
  have r2 := chB_run X w hw Θ cls Sp Bp hcls h2 v u S τ1 hm1 hBW hW1 hW2 vsc1 vp1
  rw [← hc] at r2
  set τB := Function.update (Function.update (Function.update τ1 (tcR X w hw) tc) (EcR X w hw) (encE c.E))
    (AcR X w hw) (encA c.A) with hτB
  have sE : Nat.size (encE c.E) ≤ n * n + 3 := size_le_nn' (size_encE_le _)
  have sA : Nat.size (encA c.A) ≤ n * n + 3 := size_le_nn' (size_encA_le _)
  have sn : Nat.size n ≤ n * n + 3 := size_le_nn le_rfl
  have sd : Nat.size d ≤ n * n + 3 := size_le_nn hd
  have s1 : Nat.size 1 ≤ n * n + 3 := by rw [Nat.size_one]; omega
  have hcc : Nat.size tc ≤ n * n + 3 := (Nat.size_le.2 hcc8).trans (by omega)
  have hmB : msz τB ≤ W :=
    (RM.msz_update_le _ _ _).trans (max_le ((RM.msz_update_le _ _ _).trans (max_le
      ((RM.msz_update_le _ _ _).trans (max_le hm1 (hcc.trans nnW))) (sE.trans nnW))) (sA.trans nnW))
  have hmC : msz (clsB w n d c tc) ≤ n * n + 3 := (msz_append_le _ _).trans (max_le
      (RM.msz_le_of _ _ fun i => by fin_cases i <;> simp <;> first | assumption | omega)
      (RM.msz_le_of _ _ fun i => by rw [Function.update_apply]; split_ifs <;> first | assumption | simp))
  have hm2 : msz (merge (blkC X w hw') τB (clsB w n d c tc)) ≤ W :=
    (msz_merge_le hinj _ _).trans (max_le (hmC.trans nnW) hmB)
  -- register facts
  have nbk : ∀ r : Fin (7 + abC X), 90 + w ≤ r.val → ∀ i, blkC X w hw' i ≠ r := fun r hr i hi => by
    have := congrArg Fin.val hi; rw [blkC_val] at this; have := i.isLt; omega
  have hNc : ∀ i, blkC X w hw' i ≠ NcR X w hw := nbk _ (by rw [NcR_val]; omega)
  have htcv : merge (blkC X w hw') τB (clsB w n d c tc) (tcR X w hw) = tc := by
    rw [merge_apply_of _ _ (nbk _ (by rw [tcR_val]; omega)), hτB,
      Function.update_of_ne (fun h => by have := congrArg Fin.val h; rw [tcR_val, AcR_val] at this; omega),
      Function.update_of_ne (fun h => by have := congrArg Fin.val h; rw [tcR_val, EcR_val] at this; omega),
      Function.update_self]
  -- τB off the updated registers
  have τBz : ∀ x : Fin X, 2 ≤ x.val → x.val < 310 + w → x.val ≠ 48 + w → x.val ≠ 49 + w → x.val ≠ 50 + w →
      x.val ≠ 51 + w → τB (scC X x) = 0 := fun x h1 h2' a1 a2 a3 a4 => by
    rw [hτB, Function.update_of_ne (fun h => by have := congrArg Fin.val h; rw [scC_val, AcR_val] at this; omega),
      Function.update_of_ne (fun h => by have := congrArg Fin.val h; rw [scC_val, EcR_val] at this; omega),
      Function.update_of_ne (fun h => by have := congrArg Fin.val h; rw [scC_val, tcR_val] at this; omega), hτ1,
      Function.update_of_ne (fun h => by have := congrArg Fin.val h; rw [scC_val, tvR_val] at this; omega)]
    exact vsc x h1 h2'
  have τBN : τB (NcR X w hw) = 0 := τBz ⟨52 + w, by omega⟩ (by show 2 ≤ 52 + w; omega)
    (by show 52 + w < 310 + w; omega) (by show 52 + w ≠ 48 + w; omega) (by show 52 + w ≠ 49 + w; omega)
    (by show 52 + w ≠ 50 + w; omega) (by show 52 + w ≠ 51 + w; omega)
  -- 3. the count
  have r3 : LS.Run (.ite (.bin .lt (.var (tcR X w hw)) (.const 2)) (countC X w hw) .skip)
      (merge (blkC X w hw') τB (clsB w n d c tc))
      (merge (blkC X w hw') (Function.update τB (NcR X w hw) (ncV n d c tc)) (clsB w n d c tc))
      (4 + 4 + cntS n (encE c.E) tc) W := by
    by_cases ht : tc < 2
    · have hcond : (RM.LE.bin .lt (.var (tcR X w hw)) (.const 2)).eval
          (merge (blkC X w hw') τB (clsB w n d c tc)) ≠ 0 := by
        simp only [RM.LE.eval, BOp.f, htcv]; simp [ht]
      have hτ : ∀ i : Fin 14, merge (blkC X w hw') τB (clsB w n d c tc) (bk X w hw' i) =
          topR n d (encE c.E) (encA c.A) 0 1 1 0 0 0 0 0 0 0 i := fun i => by
        rw [merge_apply hinj]; simp [clsB]
      have h0 : ∀ r ∈ bpL X w hw, merge (blkC X w hw') τB (clsB w n d c tc) r = 0 := fun r hr => by
        rw [mem_bpL] at hr
        rw [merge_apply_of _ _ (nbk _ (by omega))]
        have e : r = scC X ⟨r.val - 73, by omega⟩ := Fin.ext (by rw [scC_val]; simp; omega)
        rw [e]; exact τBz _ (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
          (by simp; omega)
      have rc := countC_run X w hw (encE_lt c.E) (encA_lt c.A) hd _ hm2 (hVW ht) hτ h0
      rw [update_merge_out _ _ hNc] at rc
      have e : ncV n d c tc = lkV n d (encE c.E) (encA c.A) := by unfold ncV; rw [if_pos ht]
      rw [e, cntS, if_pos ht]
      exact (LS.Run.ite_pos hcond rc hm2).mono (by simp only [RM.LE.steps]; omega) le_rfl
    · have hcond : (RM.LE.bin .lt (.var (tcR X w hw)) (.const 2)).eval
          (merge (blkC X w hw') τB (clsB w n d c tc)) = 0 := by
        simp only [RM.LE.eval, BOp.f, htcv]; simp [ht]
      have e : ncV n d c tc = 0 := by unfold ncV; rw [if_neg ht]
      rw [e, show Function.update τB (NcR X w hw) 0 = τB from by rw [← τBN, Function.update_eq_self], cntS, if_neg ht]
      exact (LS.Run.ite_neg hcond LS.Run.skip hm2).mono (by simp only [RM.LE.steps]; omega) le_rfl
  -- 4. clearing the block
  have hNs : Nat.size (ncV n d c tc) ≤ W := by
    unfold ncV; split_ifs with ht
    · refine (Nat.size_le_size (show lkV n d (encE c.E) (encA c.A) ≤ VB n (setM (encE c.E) n) from ?_)).trans
        (hVW ht)
      unfold lkV; exact (Nat.mod_lt _ (by positivity)).le.trans (dpb_VB (setM_le _ n)).BTV
    · simp
  have hm3 : msz (merge (blkC X w hw') (Function.update τB (NcR X w hw) (ncV n d c tc)) (clsB w n d c tc)) ≤ W :=
    (msz_merge_le hinj _ _).trans (max_le (hmC.trans nnW) ((RM.msz_update_le _ _ _).trans (max_le hmB hNs)))
  have r4 := zeroL_run (blkL X w hw) _ hm3
  refine (((r1.seq (r2.seq (r3.seq r4))).mono (by simp only [blkL, List.length_ofFn]; omega) le_rfl).congr_out ?_)
  funext r
  show (if r ∈ blkL X w hw then 0 else _) = _
  by_cases hr : ∃ i, blkC X w hw' i = r
  · obtain ⟨i, rfl⟩ := hr
    rw [if_pos ((mem_blkL X w hw _).2 ⟨i, rfl⟩)]
    have hi := i.isLt
    have := τBz ⟨2 + i.val, by omega⟩ (by simp) (by simp; omega) (by simp; omega) (by simp; omega)
      (by simp; omega) (by simp; omega)
    rw [preSt, Function.update_of_ne (hNc i)]
    exact this.symm
  · rw [if_neg (fun h => hr ((mem_blkL X w hw _).1 h)), merge_apply_of _ _ (fun i hi => hr ⟨i, hi⟩)]
    rfl

end Pre


/-! ### The whole bias program -/

section Whole

variable (X w : ℕ) (hw : 310 + w ≤ X)

/-- The HL program's registers. -/
def emH (i : Fin (160 + 24 + 5)) : Fin (7 + abC X) := scC X ⟨120 + w + i.val, by have := i.isLt; omega⟩
def rTH : Fin (7 + abC X) := scC X ⟨309 + w, by omega⟩

/-- The HL program's inputs: the node, `u`, `S`, `j`, `t_v`, `E'`, `A'`, `t_c`, `N_c` into `96–107`. -/
def inpH : Fin 160 → Option (Fin (7 + abC X)) := fun x =>
  if x.val = 96 then some (pRC X 0) else if x.val = 97 then some (pRC X 1) else if x.val = 98 then some (pRC X 2)
  else if x.val = 99 then some (pRC X 3) else if x.val = 100 then some (pRC X 4)
  else if x.val = 101 then some (pRC X 7) else if x.val = 102 then some (vA (abC X) 0)
  else if x.val = 103 then some (tvR X w hw) else if x.val = 104 then some (EcR X w hw)
  else if x.val = 105 then some (AcR X w hw) else if x.val = 106 then some (tcR X w hw)
  else if x.val = 107 then some (NcR X w hw) else none

/-- The saved registers. -/
def outR : List (Fin (7 + abC X)) := [tvR X w hw, tcR X w hw, EcR X w hw, AcR X w hw, NcR X w hw]

/-- **The bias program**: the prefix, the HL program `P` through `hlWrap` (result `128`, into `A⁺, A⁻`), clearing. -/
def coinL (cls : LS (14 + (w + 1))) (Kx : RM.LE (7 + abC X)) (P : HL.HS 160 24) : LS (7 + abC X) :=
  .seq (coinPre X w hw cls) (.seq (HL.hlWrap (emH X w hw) (inpH X w hw) (rTH X w hw) Kx P 128 (vA (abC X) 4)
    (vA (abC X) 5)) (zeroL (outR X w hw)))

theorem emH_val (i : Fin (160 + 24 + 5)) : (emH X w hw i).val = 193 + w + i.val := by
  unfold emH; rw [scC_val]; show 73 + (120 + w + i.val) = _; omega

theorem rTH_val : (rTH X w hw).val = 382 + w := by
  unfold rTH; rw [scC_val]; show 73 + (309 + w) = _; omega

theorem emH_inj : Function.Injective (emH X w hw) := by
  intro i j h
  have h1 := emH_val X w hw i
  have h2 := emH_val X w hw j
  have h3 : (emH X w hw i).val = (emH X w hw j).val := by rw [h]
  apply Fin.ext
  omega

theorem inpH_src (x : Fin 160) (r : Fin (7 + abC X)) (h : inpH X w hw x = some r) :
    r.val < 75 ∨ (121 + w ≤ r.val ∧ r.val ≤ 125 + w) := by
  unfold inpH at h
  have p0 := pRC_val X 0; have p1 := pRC_val X 1; have p2 := pRC_val X 2; have p3 := pRC_val X 3
  have p4 := pRC_val X 4; have p7 := pRC_val X 7
  have t1 := tvR_val X w hw; have t2 := EcR_val X w hw; have t3 := AcR_val X w hw; have t4 := tcR_val X w hw
  have t5 := NcR_val X w hw
  have hv : (vA (abC X) 0).val = 0 := by simp [vA]
  repeat' (split at h)
  all_goals (first | (cases h; omega) | simp at h)


theorem preSt_of (τ0 : Fin (7 + abC X) → ℕ) (tv tc E' A' Nc : ℕ) {r : Fin (7 + abC X)} (h1 : r ≠ tvR X w hw)
    (h2 : r ≠ tcR X w hw) (h3 : r ≠ EcR X w hw) (h4 : r ≠ AcR X w hw) (h5 : r ≠ NcR X w hw) :
    preSt X w hw τ0 tv tc E' A' Nc r = τ0 r := by
  unfold preSt
  rw [Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2,
    Function.update_of_ne h1]

theorem preSt_of_val (τ0 : Fin (7 + abC X) → ℕ) (tv tc E' A' Nc : ℕ) {r : Fin (7 + abC X)}
    (hr : r.val < 121 + w ∨ 125 + w < r.val) : preSt X w hw τ0 tv tc E' A' Nc r = τ0 r := by
  have t1 := tvR_val X w hw; have t2 := EcR_val X w hw; have t3 := AcR_val X w hw; have t4 := tcR_val X w hw
  have t5 := NcR_val X w hw
  exact preSt_of X w hw τ0 tv tc E' A' Nc (fun h => by rw [h] at hr; omega) (fun h => by rw [h] at hr; omega)
    (fun h => by rw [h] at hr; omega) (fun h => by rw [h] at hr; omega) (fun h => by rw [h] at hr; omega)

theorem msz_preSt (τ0 : Fin (7 + abC X) → ℕ) {W : ℕ} (hm0 : msz τ0 ≤ W) {tv tc E' A' Nc : ℕ}
    (h1 : Nat.size tv ≤ W) (h2 : Nat.size tc ≤ W) (h3 : Nat.size E' ≤ W) (h4 : Nat.size A' ≤ W)
    (h5 : Nat.size Nc ≤ W) : msz (preSt X w hw τ0 tv tc E' A' Nc) ≤ W := by
  unfold preSt
  refine (RM.msz_update_le _ _ _).trans (max_le ?_ h5)
  refine (RM.msz_update_le _ _ _).trans (max_le ?_ h4)
  refine (RM.msz_update_le _ _ _).trans (max_le ?_ h3)
  refine (RM.msz_update_le _ _ _).trans (max_le ?_ h2)
  exact (RM.msz_update_le _ _ _).trans (max_le hm0 h1)

/-- The state after the prefix, for a node, a vertex and a neighbourhood. -/
def pSt (Θ : FullParams) {n : ℕ} (d : ℕ) (v : RegNode n) (u : Fin n) (S : Finset (Fin n))
    (τ0 : Fin (7 + abC X) → ℕ) : Fin (7 + abC X) → ℕ :=
  preSt X w hw τ0 (tyCode (Θ.nodeType d v)) (tyCode (Θ.nodeType d (v.expose u S))) (encE (v.expose u S).E)
    (encA (v.expose u S).A) (ncV n d (v.expose u S) (tyCode (Θ.nodeType d (v.expose u S))))

/-- **The bias program's run**: from a state with the scratch clear, `A⁺, A⁻` receive the positive and negative
parts of the HL program's result `128`; everything else is unchanged. -/
theorem coinL_run (Θ : FullParams) (cls : LS (14 + (w + 1))) (Sp Bp : Polynomial ℕ)
    (hcls : ClsSpec w Θ cls Sp Bp) {n d : ℕ} (h2 : 2 * d ≤ n - 1) (v : RegNode n) (u : Fin n) (S : Finset (Fin n))
    (τ0 : Fin (7 + abC X) → ℕ) {W : ℕ} (hm0 : msz τ0 ≤ W) (hBW : Bp.eval n ≤ W)
    (hW1 : (n * n + 1 + 2) * (n + 1) + 1 ≤ W) (hW2 : (n + 2 + 2) * (1 + 1) + 1 ≤ W)
    (hVW : tyCode (Θ.nodeType d (v.expose u S)) < 2 → Nat.size (VB n (setM (encE (v.expose u S).E) n)) ≤ W)
    (vsc : ∀ x : Fin X, 2 ≤ x.val → x.val < 310 + w → τ0 (scC X x) = 0)
    (vp : ∀ i : Fin 64, τ0 (pRC X i) = Function.update (propB n d (encE v.E) (encA v.A) u 0) 7 (encE S) i)
    (Kx : RM.LE (7 + abC X)) (P : HL.HS 160 24) {O L κ : ℕ}
    (hK : Kx.eval (Function.update (pSt X w hw Θ d v u S τ0) (rTH X w hw) 1) = κ) (hO : O = 2 ^ κ)
    {Pre Post : HL.St 160 24 → Prop} {SP : ℕ} (hP : HL.HT O L Pre P Post SP)
    (hg : HL.Good O L (HL.initSt (b := 24) (inpH X w hw) (pSt X w hw Θ d v u S τ0)))
    (hpre : Pre (HL.initSt (inpH X w hw) (pSt X w hw Θ d v u S τ0))) :
    LS.Run (coinL X w hw cls Kx P) τ0
      (Function.update (Function.update τ0 (vA (abC X) 4)
        ((P.exec (HL.initSt (inpH X w hw) (pSt X w hw Θ d v u S τ0))).s 128).toNat) (vA (abC X) 5)
        (-(P.exec (HL.initSt (inpH X w hw) (pSt X w hw Θ d v u S τ0))).s 128).toNat)
      (((18 + Sp.eval n + 3 + (3 * (14 + (w + 1)) + 1)) + ((chS n + Sp.eval n + 9) +
        ((4 + 4 + cntS n (encE (v.expose u S).E) (tyCode (Θ.nodeType d (v.expose u S)))) + (3 * (14 + (w + 1)) + 1)))) +
        ((Kx.steps + 12 * κ + SP + 9 * (160 + 24 + 5) + 40) + (3 * 5 + 1)))
      (max W (Nat.size (HL.VB O L))) ∧ Post (P.exec (HL.initSt (inpH X w hw) (pSt X w hw Θ d v u S τ0))) := by
  have hO1 : 1 ≤ O := by rw [hO]; exact Nat.one_le_two_pow
  have hd : d ≤ n := by omega
  have nnW : n * n + 3 ≤ W := le_trans (by nlinarith) hW1
  have hcv8 : tyCode (Θ.nodeType d v) < 2 ^ 3 := by cases Θ.nodeType d v <;> simp [tyCode]
  have hcc8 : tyCode (Θ.nodeType d (v.expose u S)) < 2 ^ 3 := by
    cases Θ.nodeType d (v.expose u S) <;> simp [tyCode]
  have r1 := coinPre_run X w hw Θ cls Sp Bp hcls h2 v u S τ0 hm0 hBW hW1 hW2 hVW vsc vp
  set c := v.expose u S with hc
  set τ5 := pSt X w hw Θ d v u S τ0 with hτ5
  have hNs : Nat.size (ncV n d c (tyCode (Θ.nodeType d c))) ≤ W := by
    unfold ncV; split_ifs with ht
    · refine (Nat.size_le_size (show lkV n d (encE c.E) (encA c.A) ≤ VB n (setM (encE c.E) n) from ?_)).trans
        (hVW ht)
      unfold lkV; exact (Nat.mod_lt _ (by positivity)).le.trans (dpb_VB (setM_le _ n)).BTV
    · simp
  have hm5 : msz τ5 ≤ W := msz_preSt X w hw τ0 hm0 ((Nat.size_le.2 hcv8).trans (by omega))
    ((Nat.size_le.2 hcc8).trans (by omega)) ((size_le_nn' (size_encE_le _)).trans nnW)
    ((size_le_nn' (size_encA_le _)).trans nnW) hNs
  have hv4 : (vA (abC X) 4).val = 4 := by simp [vA]
  have hv5 : (vA (abC X) 5).val = 5 := by simp [vA]
  have hTv := rTH_val X w hw
  -- the HL wrapper
  have hz : ∀ i, τ5 (emH X w hw i) = 0 := fun i => by
    rw [hτ5, pSt, preSt_of_val X w hw _ _ _ _ _ _ (Or.inr (by rw [emH_val]; omega))]
    exact vsc _ (by show 2 ≤ 120 + w + i.val; omega) (by show 120 + w + i.val < 310 + w; have := i.isLt; omega)
  have hτT : τ5 (rTH X w hw) = 0 := by
    rw [hτ5, pSt, preSt_of_val X w hw _ _ _ _ _ _ (Or.inr (by omega))]
    exact vsc _ (by show 2 ≤ 309 + w; omega) (by show 309 + w < 310 + w; omega)
  have neV : ∀ r s : Fin (7 + abC X), r.val ≠ s.val → r ≠ s := fun r s h e => h (congrArg Fin.val e)
  have hT : ∀ i, emH X w hw i ≠ rTH X w hw := fun i => neV _ _ (by rw [emH_val]; have := i.isLt; omega)
  have hop : ∀ i, emH X w hw i ≠ vA (abC X) 4 := fun i => neV _ _ (by rw [emH_val]; omega)
  have hon : ∀ i, emH X w hw i ≠ vA (abC X) 5 := fun i => neV _ _ (by rw [emH_val]; omega)
  have hinp : ∀ x r, inpH X w hw x = some r → (∀ i, emH X w hw i ≠ r) ∧ r ≠ rTH X w hw := fun x r h => by
    have := inpH_src X w hw x r h
    exact ⟨fun i => neV _ _ (by rw [emH_val]; omega), neV _ _ (by omega)⟩
  obtain ⟨r2, hpost⟩ := HL.hlWrap_run (emH X w hw) (emH_inj X w hw) (inpH X w hw) (rTH X w hw) Kx P 128
    (vA (abC X) 4) (vA (abC X) 5) hT hop hon (neV _ _ (by omega)) (neV _ _ (by omega)) (neV _ _ (by omega))
    hinp τ5 hz hτT hK hO hP hg hpre
  refine ⟨?_, hpost⟩
  obtain ⟨-, hg1, -⟩ := hP.run hO1 hg hpre
  set z := (P.exec (HL.initSt (inpH X w hw) τ5)).s 128 with hzdef
  have hzO := abs_lt.1 (hg1.1 128)
  have hOV : O ≤ HL.VB O L := HL.le_VB_of_lt4 hO1 (by omega)
  have hzp : Nat.size z.toNat ≤ Nat.size (HL.VB O L) :=
    Nat.size_le_size ((Int.toNat_le.2 (by linarith [hzO.2])).trans hOV)
  have hzm : Nat.size (-z).toNat ≤ Nat.size (HL.VB O L) :=
    Nat.size_le_size ((Int.toNat_le.2 (by linarith [hzO.1])).trans hOV)
  have hm6 : msz (Function.update (Function.update τ5 (vA (abC X) 4) z.toNat) (vA (abC X) 5) (-z).toNat) ≤
      max W (Nat.size (HL.VB O L)) :=
    (RM.msz_update_le _ _ _).trans (max_le ((RM.msz_update_le _ _ _).trans
      (max_le (hm5.trans (le_max_left _ _)) (hzp.trans (le_max_right _ _)))) (hzm.trans (le_max_right _ _)))
  have r3 := zeroL_run (outR X w hw) _ hm6
  have hl : (outR X w hw).length = 5 := rfl
  rw [hl] at r3
  refine ((r1.mono le_rfl (le_max_left _ _)).seq ((r2.mono le_rfl (max_le_max hm5 le_rfl)).seq r3)).congr_out ?_
  funext r
  show (if r ∈ outR X w hw then 0 else _) = _
  have t1 := tvR_val X w hw; have t2 := EcR_val X w hw; have t3 := AcR_val X w hw; have t4 := tcR_val X w hw
  have t5 := NcR_val X w hw
  by_cases hr : r ∈ outR X w hw
  · rw [if_pos hr]
    have hrv : 121 + w ≤ r.val ∧ r.val ≤ 125 + w := by
      simp only [outR, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega
    rw [Function.update_of_ne (neV _ _ (by omega)), Function.update_of_ne (neV _ _ (by omega))]
    have e : r = scC X ⟨r.val - 73, by omega⟩ := Fin.ext (by rw [scC_val]; simp; omega)
    rw [e]; exact (vsc _ (by simp; omega) (by simp; omega)).symm
  · rw [if_neg hr]
    simp only [outR, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨a1, a2, a3, a4, a5⟩ := hr
    by_cases h5 : r = vA (abC X) 5
    · subst h5; rw [Function.update_self, Function.update_self]
    rw [Function.update_of_ne h5, Function.update_of_ne h5]
    by_cases h4 : r = vA (abC X) 4
    · subst h4; rw [Function.update_self, Function.update_self]
    rw [Function.update_of_ne h4, Function.update_of_ne h4, hτ5, pSt, preSt_of X w hw _ _ _ _ _ _ a1 a2 a3 a4 a5]


/-- **The bias program on the coin's state**: from `apE σ (j, u)` (coin data `σ = cdat …`) to `apA σ A j u`, when the
HL program's result is `A j`. -/
theorem coinL_apx (Θ : FullParams) (cls : LS (14 + (w + 1))) (Sp Bp : Polynomial ℕ)
    (hcls : ClsSpec w Θ cls Sp Bp) {n d : ℕ} (h2 : 2 * d ≤ n - 1) (v : RegNode n) (u : Fin n) (S : Finset (Fin n))
    (z : Fin (2 + X) → ℕ) (hz : ∀ x : Fin X, 2 ≤ x.val → z (zS X x) = 0) (j u' : ℕ) (hu' : u' < 2 ^ j) {W : ℕ}
    (hm0 : max (j + 1) (msz (cdat X n d (encE v.E) (encA v.A) u (encE S) z)) ≤ W) (hBW : Bp.eval n ≤ W)
    (hW1 : (n * n + 1 + 2) * (n + 1) + 1 ≤ W) (hW2 : (n + 2 + 2) * (1 + 1) + 1 ≤ W)
    (hVW : tyCode (Θ.nodeType d (v.expose u S)) < 2 → Nat.size (VB n (setM (encE (v.expose u S).E) n)) ≤ W)
    (Kx : RM.LE (7 + abC X)) (P : HL.HS 160 24) {O L κ : ℕ}
    (hK : Kx.eval (Function.update (pSt X w hw Θ d v u S
      (apE (cdat X n d (encE v.E) (encA v.A) u (encE S) z) (j, u'))) (rTH X w hw) 1) = κ) (hO : O = 2 ^ κ)
    {Pre Post : HL.St 160 24 → Prop} {SP : ℕ} (hP : HL.HT O L Pre P Post SP)
    (hg : HL.Good O L (HL.initSt (b := 24) (inpH X w hw) (pSt X w hw Θ d v u S
      (apE (cdat X n d (encE v.E) (encA v.A) u (encE S) z) (j, u')))))
    (hpre : Pre (HL.initSt (inpH X w hw) (pSt X w hw Θ d v u S
      (apE (cdat X n d (encE v.E) (encA v.A) u (encE S) z) (j, u')))))
    (A : ℕ → ℤ) (hpost : ∀ τ', Post τ' → τ'.s 128 = A j) :
    LS.Run (coinL X w hw cls Kx P) (apE (cdat X n d (encE v.E) (encA v.A) u (encE S) z) (j, u'))
      (apA (cdat X n d (encE v.E) (encA v.A) u (encE S) z) A j u')
      (((18 + Sp.eval n + 3 + (3 * (14 + (w + 1)) + 1)) + ((chS n + Sp.eval n + 9) +
        ((4 + 4 + cntS n (encE (v.expose u S).E) (tyCode (Θ.nodeType d (v.expose u S)))) + (3 * (14 + (w + 1)) + 1)))) +
        ((Kx.steps + 12 * κ + SP + 9 * (160 + 24 + 5) + 40) + (3 * 5 + 1)))
      (max W (Nat.size (HL.VB O L))) := by
  set σ := cdat X n d (encE v.E) (encA v.A) u (encE S) z with hσ
  have hm := (HL.msz_apE σ hu').trans hm0
  have vsc : ∀ x : Fin X, 2 ≤ x.val → x.val < 310 + w → apE σ (j, u') (scC X x) = 0 := fun x h1 _ => by
    show Fin.append _ σ (Fin.natAdd 7 (Fin.natAdd 64 (Fin.natAdd 2 x))) = 0
    rw [Fin.append_right, hσ, cdat, Fin.append_right]; exact hz x h1
  have vp : ∀ i : Fin 64, apE σ (j, u') (pRC X i) =
      Function.update (propB n d (encE v.E) (encA v.A) u 0) 7 (encE S) i := fun i => by
    show Fin.append _ σ (Fin.natAdd 7 (Fin.castAdd (2 + X) i)) = _
    rw [Fin.append_right, hσ, cdat, Fin.append_left]
  obtain ⟨r, hpo⟩ := coinL_run X w hw Θ cls Sp Bp hcls h2 v u S _ hm hBW hW1 hW2 hVW vsc vp Kx P hK hO hP hg hpre
  have hs := hpost _ hpo
  refine r.congr_out ?_
  rw [hs, apE, apA, HL.append_update_vA, HL.append_update_vA]
  congr 1
  funext i; fin_cases i <;> rfl

end Whole

end

end FullParams

end RegularSampling
