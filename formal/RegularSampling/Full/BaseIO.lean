/-
  Lemma BASE on the machine: setup, the count and the output.

  * `bSetupL`: for each vertex `j < n` with `E`'s bit `j` zero, append `j` to the positions and its residual degree
    (the residual-degree program `rdL` on the auxiliary block) to the degrees.
  * `bNL`: the count of the residual degrees, read in the table at the code of their histogram, into the auxiliary
    register `1` (the uniform index's bound).
  * `bOutL`: the output `A + H` (decided entries plus edges), and every other register cleared.
-/
import RegularSampling.Full.BaseUnrankM
import RegularSampling.Machine.RM.NodeResDeg

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp BaseCount

noncomputable section

/-! ### The residual vertices and their degrees -/

/-- The residual vertices below `j` (bits of `E` zero), in increasing order. -/
def resL (E j : ℕ) : List ℕ := (List.range j).filter fun i => E / 2 ^ i % 2 = 0

/-- The residual degree computed by `rdL`. -/
def rdY (n d E A i : ℕ) : ℕ := d - rdC E A n i n

def setM (E j : ℕ) : ℕ := (resL E j).length
def setP (B E j : ℕ) : ℕ := arr B (fun l => (resL E j).getD l 0) (setM E j)
def setY (B n d E A j : ℕ) : ℕ := arr B (fun l => ((resL E j).map (rdY n d E A)).getD l 0) (setM E j)

theorem resL_succ (E j : ℕ) : resL E (j + 1) = resL E j ++ (if E / 2 ^ j % 2 = 0 then [j] else []) := by
  unfold resL
  rw [List.range_succ, List.filter_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil]
  split_ifs with h1 h2 h2 <;> simp_all

theorem setM_succ (E j : ℕ) : setM E (j + 1) = setM E j + (decide (E / 2 ^ j % 2 = 0)).toNat := by
  unfold setM; rw [resL_succ]
  by_cases h : E / 2 ^ j % 2 = 0 <;> simp [h]

theorem setP_succ (B E j : ℕ) : setP B E (j + 1) = setP B E j + (decide (E / 2 ^ j % 2 = 0)).toNat * j * B ^ setM E j := by
  unfold setP
  by_cases h : E / 2 ^ j % 2 = 0
  · rw [setM_succ, decide_eq_true h, Bool.toNat_true, one_mul]
    unfold setM
    rw [resL_succ, if_pos h]
    exact arr_append_one B (resL E j) j
  · rw [setM_succ, decide_eq_false h, Bool.toNat_false, zero_mul, zero_mul, add_zero, add_zero]
    unfold setM
    rw [resL_succ, if_neg h, List.append_nil]

theorem setY_succ (B n d E A j : ℕ) : setY B n d E A (j + 1) =
    setY B n d E A j + (decide (E / 2 ^ j % 2 = 0)).toNat * rdY n d E A j * B ^ setM E j := by
  unfold setY
  by_cases h : E / 2 ^ j % 2 = 0
  · rw [setM_succ, decide_eq_true h, Bool.toNat_true, one_mul]
    unfold setM
    rw [resL_succ, if_pos h, List.map_append, List.map_singleton]
    have := arr_append_one B ((resL E j).map (rdY n d E A)) (rdY n d E A j)
    rw [List.length_map] at this
    exact this
  · rw [setM_succ, decide_eq_false h, Bool.toNat_false, zero_mul, zero_mul, add_zero, add_zero]
    unfold setM
    rw [resL_succ, if_neg h, List.append_nil]

theorem pow_setM_succ {B : ℕ} (hB : 1 ≤ B) (E j : ℕ) :
    B ^ setM E (j + 1) = B ^ setM E j * (1 + (decide (E / 2 ^ j % 2 = 0)).toNat * (B - 1)) := by
  rw [setM_succ]
  by_cases h : E / 2 ^ j % 2 = 0
  · simp only [h, decide_true, Bool.toNat_true, one_mul, pow_succ]; congr 1; omega
  · simp only [h, decide_false, Bool.toNat_false, zero_mul, add_zero, mul_one]

theorem setM_le (E j : ℕ) : setM E j ≤ j := by
  unfold setM resL
  exact (List.length_filter_le _ _).trans (by simp)

theorem rdY_le (n d E A i : ℕ) : rdY n d E A i ≤ d := Nat.sub_le _ _

theorem resL_lt {E j : ℕ} : ∀ x ∈ resL E j, x < j := by
  intro x hx; unfold resL at hx; simp only [List.mem_filter, List.mem_range] at hx; exact hx.1

theorem setP_lt {B E j : ℕ} (hj : j ≤ B) (hB : 1 ≤ B) : setP B E j < B ^ setM E j :=
  arr_le (fun l hl => by
    unfold setM at hl
    rw [List.getD_eq_getElem _ _ hl]; exact (resL_lt _ (List.getElem_mem hl)).trans_le hj) hB

theorem setY_lt {B n d E A j : ℕ} (hd : d < B) : setY B n d E A j < B ^ setM E j :=
  arr_le (fun l hl => by
    unfold setM at hl
    rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map]; exact (rdY_le _ _ _ _ _).trans_lt hd)
    (by omega)

/-- One vertex of the setup. -/
def bSetBody : LS NBB :=
  .seq (.assign (GX 7) (eeqz (emod (ediv (ev (AX 2)) (ev (GX 5))) (ec 2)))) (.seq (rdL.rename AX) (.seq (.assign (GX 3) (eadd (ev (GX 3)) (emul (emul (ev (GX 7)) (ev (AX 4))) (ev (GX 6))))) (.seq (.assign (GX 4) (eadd (ev (GX 4)) (emul (emul (ev (GX 7)) (ev (AX 5))) (ev (GX 6))))) (.seq (.assign (GX 6) (emul (ev (GX 6)) (eadd (ec 1) (emul (ev (GX 7)) (esub (ev (GX 2)) (ec 1)))))) (.seq (.assign (GX 1) (eadd (ev (GX 1)) (ev (GX 7)))) (.seq (.assign (AX 5) (ec 0)) (.seq (.assign (GX 7) (ec 0)) (.seq (.assign (GX 5) (emul (ev (GX 5)) (ec 2))) (.assign (AX 4) (eadd (ev (AX 4)) (ec 1)))))))))))

/-- Closing register bounds of BASE states with explicit auxiliary records. -/
macro "btac'" : tactic => `(tactic| ((with_reducible apply msz_kS_le) <;> simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] <;> (repeat' apply And.intro) <;> (first | with_reducible exact Nat.zero_le _ | with_reducible assumption | omega)))

/-- Closing register bounds of states with an explicit auxiliary record. -/
macro "btacA" : tactic => `(tactic| (with_reducible apply msz_bstate_le) <;> (first | with_reducible assumption |
  ((with_reducible apply msz_gS_le) <;> simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] <;>
    (repeat' apply And.intro) <;> (first | with_reducible exact Nat.zero_le _ | with_reducible assumption | omega)) |
  ((with_reducible apply msz_kS_le) <;> simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] <;>
    (repeat' apply And.intro) <;> (first | with_reducible exact Nat.zero_le _ | with_reducible assumption | omega)) |
  ((with_reducible apply msz_aX_le) <;> simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] <;>
    (repeat' apply And.intro) <;> (first | with_reducible exact Nat.zero_le _ | with_reducible assumption | omega))))

theorem two_pow_le_of {V a b : ℕ} (h : 2 ^ b ≤ V) (hab : a ≤ b) : 2 ^ a ≤ V :=
  (Nat.pow_le_pow_right (by norm_num) hab).trans h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem run_bSetBody {V n d E A o r f c x8 x9 x10 x11 x12 x13 ty : ℕ} {j : ℕ} (hj : j < n)
    (hV : 2 ^ (n * n + n + 4 * (n + 2) ^ 3 + 8) ≤ V) (hE : E < 2 ^ n) (hA : A < 2 ^ (n * n)) (hd : d ≤ n)
    (htV : msz (topR n d E A o r f c x8 x9 x10 x11 x12 x13) ≤ Nat.size V) (hty : ty ≤ V) :
    LS.Run bSetBody
      (bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E j) (n + 1) (setP (n + 1) E j) (setY (n + 1) n d E A j) (2 ^ j) ((n + 1) ^ setM E j) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A j 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E (j + 1)) (n + 1) (setP (n + 1) E (j + 1)) (setY (n + 1) n d E A (j + 1)) (2 ^ (j + 1)) ((n + 1) ^ setM E (j + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A (j + 1) 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (72 * n + 1000) (Nat.size V) := by
  have hnV : n * n + n + 4 * (n + 2) ^ 3 + 8 ≤ V := (Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans hV
  have hn1 : n + 1 ≤ V := by nlinarith
  have hEV : E ≤ V := (hE.le.trans (two_pow_le_of hV (by nlinarith)))
  have hAV : A ≤ V := (hA.le.trans (two_pow_le_of hV (by nlinarith)))
  have hdV : d ≤ V := by omega
  have hjV : j + 1 ≤ V := by omega
  have hpow : ∀ k ≤ n, (n + 1) ^ k ≤ V := fun k hk =>
    (Nat.pow_le_pow_right (by omega) hk).trans ((Nat.pow_le_pow_left (Nat.lt_two_pow_self) n |>.trans
      (by rw [← pow_mul])).trans (two_pow_le_of hV (by nlinarith)))
  have hpj0 : 2 ^ j ≤ V := two_pow_le_of hV (by nlinarith)
  have hpj1 : 2 ^ (j + 1) ≤ V := two_pow_le_of hV (by nlinarith)
  have hm0 := setM_le E j
  have hm1 := setM_le E (j + 1)
  have hpw0 : (n + 1) ^ setM E j ≤ V := hpow _ (by omega)
  have hpw1 : (n + 1) ^ setM E (j + 1) ≤ V := hpow _ (by omega)
  have hP0 : setP (n + 1) E j ≤ V := (setP_lt (by omega) (by omega)).le.trans hpw0
  have hP1 : setP (n + 1) E (j + 1) ≤ V := (setP_lt (by omega) (by omega)).le.trans hpw1
  have hY0 : setY (n + 1) n d E A j ≤ V := (setY_lt (by omega)).le.trans hpw0
  have hY1 : setY (n + 1) n d E A (j + 1) ≤ V := (setY_lt (by omega)).le.trans hpw1
  have hm0V : setM E j ≤ V := by omega
  have hm1V : setM E (j + 1) ≤ V := by omega
  have hrd : rdY n d E A j ≤ V := (rdY_le n d E A j).trans hdV
  have hir : (decide (E / 2 ^ j % 2 = 0)).toNat ≤ V := (Bool.toNat_le _).trans (by omega)
  have hQ : Nat.size V ≥ 4 * (n + 2) ^ 3 + 9 := by
    have := Nat.size_le_size hV
    rw [Nat.size_pow] at this
    omega
  have hsz : ∀ x, x ≤ 2 ^ (n * n) → Nat.size x ≤ (n + 2) ^ 3 := fun x hx =>
    (Nat.size_le_size hx).trans (by rw [Nat.size_pow]; nlinarith)
  have hmb : rdL.mb (rdS n d E A j 0 0 0 0 0 0 0) ≤ Nat.size V :=
    (mb_rdL n d E A j ((n + 2) ^ 3) (by nlinarith) (hsz d (hd.trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) (by nlinarith)))))
      (hsz E (hE.le.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith)))) (hsz A hA.le) hj).trans (by omega)
  have hmsz : msz (rdS n d E A j 0 0 0 0 0 0 0) ≤ Nat.size V :=
    msz_le_size_of_le (V := V) (fun i => by fin_cases i <;> simp [rdS] <;> omega)
  have c1 := (LS.Run.assign (a := NBB) (GX 7) (eeqz (emod (ediv (ev (AX 2)) (ev (GX 5))) (ec 2))) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E j) (n + 1) (setP (n + 1) E j) (setY (n + 1) n d E A j) (2 ^ j) ((n + 1) ^ setM E j) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A j 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E j) (n + 1) (setP (n + 1) E j) (setY (n + 1) n d E A j) (2 ^ j) ((n + 1) ^ setM E j) ((decide (E / 2 ^ j % 2 = 0)).toNat) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A j 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c1 := c1.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have rd : LS.Run rdL (aX n d E A j 0 0 0 0 0 0 0) (aX n d E A j (rdY n d E A j) 0 0 0 0 0 0) (60 * n + 12 * j + 60)
      (Nat.size V) := LS.Run.of_mb (exec_rdL n d E A j) (steps_rdL n d E A j) hmb hmsz
  have c2 := LS.Run.liftA (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E j) (n + 1) (setP (n + 1) E j) (setY (n + 1) n d E A j) (2 ^ j) ((n + 1) ^ setM E j) ((decide (E / 2 ^ j % 2 = 0)).toNat) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A j 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) rd htV (by gtac) (by btac')
  replace c2 := c2.mono (S' := 60 * n + 12 * n + 60) (by omega) le_rfl
  have c3 := (LS.Run.assign (a := NBB) (GX 3) (eadd (ev (GX 3)) (emul (emul (ev (GX 7)) (ev (AX 4))) (ev (GX 6)))) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E j) (n + 1) (setP (n + 1) E j) (setY (n + 1) n d E A j) (2 ^ j) ((n + 1) ^ setM E j) ((decide (E / 2 ^ j % 2 = 0)).toNat) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A j (rdY n d E A j) 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E j) (n + 1) (setP (n + 1) E (j + 1)) (setY (n + 1) n d E A j) (2 ^ j) ((n + 1) ^ setM E j) ((decide (E / 2 ^ j % 2 = 0)).toNat) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A j (rdY n d E A j) 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp; rw [setP_succ] <;> rfl)
  replace c3 := c3.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := (LS.Run.assign (a := NBB) (GX 4) (eadd (ev (GX 4)) (emul (emul (ev (GX 7)) (ev (AX 5))) (ev (GX 6)))) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E j) (n + 1) (setP (n + 1) E (j + 1)) (setY (n + 1) n d E A j) (2 ^ j) ((n + 1) ^ setM E j) ((decide (E / 2 ^ j % 2 = 0)).toNat) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A j (rdY n d E A j) 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E j) (n + 1) (setP (n + 1) E (j + 1)) (setY (n + 1) n d E A (j + 1)) (2 ^ j) ((n + 1) ^ setM E j) ((decide (E / 2 ^ j % 2 = 0)).toNat) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A j (rdY n d E A j) 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp; rw [setY_succ] <;> rfl)
  replace c4 := c4.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c5 := (LS.Run.assign (a := NBB) (GX 6) (emul (ev (GX 6)) (eadd (ec 1) (emul (ev (GX 7)) (esub (ev (GX 2)) (ec 1))))) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E j) (n + 1) (setP (n + 1) E (j + 1)) (setY (n + 1) n d E A (j + 1)) (2 ^ j) ((n + 1) ^ setM E j) ((decide (E / 2 ^ j % 2 = 0)).toNat) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A j (rdY n d E A j) 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E j) (n + 1) (setP (n + 1) E (j + 1)) (setY (n + 1) n d E A (j + 1)) (2 ^ j) ((n + 1) ^ setM E (j + 1)) ((decide (E / 2 ^ j % 2 = 0)).toNat) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A j (rdY n d E A j) 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp; rw [pow_setM_succ (by omega)] <;> rfl)
  replace c5 := c5.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := (LS.Run.assign (a := NBB) (GX 1) (eadd (ev (GX 1)) (ev (GX 7))) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E j) (n + 1) (setP (n + 1) E (j + 1)) (setY (n + 1) n d E A (j + 1)) (2 ^ j) ((n + 1) ^ setM E (j + 1)) ((decide (E / 2 ^ j % 2 = 0)).toNat) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A j (rdY n d E A j) 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E (j + 1)) (n + 1) (setP (n + 1) E (j + 1)) (setY (n + 1) n d E A (j + 1)) (2 ^ j) ((n + 1) ^ setM E (j + 1)) ((decide (E / 2 ^ j % 2 = 0)).toNat) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A j (rdY n d E A j) 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp; rw [setM_succ] <;> rfl)
  replace c6 := c6.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c7 := (LS.Run.assign (a := NBB) (AX 5) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E (j + 1)) (n + 1) (setP (n + 1) E (j + 1)) (setY (n + 1) n d E A (j + 1)) (2 ^ j) ((n + 1) ^ setM E (j + 1)) ((decide (E / 2 ^ j % 2 = 0)).toNat) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A j (rdY n d E A j) 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E (j + 1)) (n + 1) (setP (n + 1) E (j + 1)) (setY (n + 1) n d E A (j + 1)) (2 ^ j) ((n + 1) ^ setM E (j + 1)) ((decide (E / 2 ^ j % 2 = 0)).toNat) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A j 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c7 := c7.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c8 := (LS.Run.assign (a := NBB) (GX 7) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E (j + 1)) (n + 1) (setP (n + 1) E (j + 1)) (setY (n + 1) n d E A (j + 1)) (2 ^ j) ((n + 1) ^ setM E (j + 1)) ((decide (E / 2 ^ j % 2 = 0)).toNat) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A j 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E (j + 1)) (n + 1) (setP (n + 1) E (j + 1)) (setY (n + 1) n d E A (j + 1)) (2 ^ j) ((n + 1) ^ setM E (j + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A j 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c8 := c8.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c9 := (LS.Run.assign (a := NBB) (GX 5) (emul (ev (GX 5)) (ec 2)) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E (j + 1)) (n + 1) (setP (n + 1) E (j + 1)) (setY (n + 1) n d E A (j + 1)) (2 ^ j) ((n + 1) ^ setM E (j + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A j 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E (j + 1)) (n + 1) (setP (n + 1) E (j + 1)) (setY (n + 1) n d E A (j + 1)) (2 ^ (j + 1)) ((n + 1) ^ setM E (j + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A j 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp; rw [pow_succ] <;> rfl)
  replace c9 := c9.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c10 := (LS.Run.assign (a := NBB) (AX 4) (eadd (ev (AX 4)) (ec 1)) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E (j + 1)) (n + 1) (setP (n + 1) E (j + 1)) (setY (n + 1) n d E A (j + 1)) (2 ^ (j + 1)) ((n + 1) ^ setM E (j + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A j 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E (j + 1)) (n + 1) (setP (n + 1) E (j + 1)) (setY (n + 1) n d E A (j + 1)) (2 ^ (j + 1)) ((n + 1) ^ setM E (j + 1)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A (j + 1) 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c10 := c10.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  exact (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9.seq (c10)))))))))).mono (by omega) le_rfl

/-- **The setup**: positions and residual degrees of the residual vertices. -/
def bSetupL : LS NBB :=
  .seq (.assign (AX 0) (ev (TX 0))) (.seq (.assign (AX 1) (ev (TX 1))) (.seq (.assign (AX 2) (ev (TX 2))) (.seq (.assign (AX 3) (ev (TX 3))) (.seq (.assign (GX 2) (eadd (ev (TX 0)) (ec 1))) (.seq (.assign (KX 0) (eadd (ev (TX 0)) (ec 1))) (.seq (.assign (GX 5) (ec 1)) (.seq (.assign (GX 6) (ec 1)) (.seq (.rep (ev (TX 0)) bSetBody) (.seq (.assign (GX 5) (ec 0)) (.seq (.assign (GX 6) (ec 0)) (.seq (.assign (AX 0) (ec 0)) (.seq (.assign (AX 1) (ec 0)) (.seq (.assign (AX 2) (ec 0)) (.seq (.assign (AX 3) (ec 0)) (.seq (.assign (AX 4) (ec 0)) (.assign (KX 1) (ev (GX 1))))))))))))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem run_bSetupL {V n d E A o r f c x8 x9 x10 x11 x12 x13 ty : ℕ}
    (hV : 2 ^ (n * n + n + 4 * (n + 2) ^ 3 + 8) ≤ V) (hE : E < 2 ^ n) (hA : A < 2 ^ (n * n)) (hd : d ≤ n)
    (htV : msz (topR n d E A o r f c x8 x9 x10 x11 x12 x13) ≤ Nat.size V) (hty : ty ≤ V) :
    LS.Run bSetupL
      (bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E n) (n + 1) (setP (n + 1) E n) (setY (n + 1) n d E A n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS (n + 1) (setM E n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (n * (72 * n + 1000 + 6) + 2000) (Nat.size V) := by
  have hnV : n * n + n + 4 * (n + 2) ^ 3 + 8 ≤ V := (Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans hV
  have hn1 : n + 1 ≤ V := by nlinarith
  have hEV : E ≤ V := (hE.le.trans (two_pow_le_of hV (by nlinarith)))
  have hAV : A ≤ V := (hA.le.trans (two_pow_le_of hV (by nlinarith)))
  have hdV : d ≤ V := by omega
  have hpow : ∀ k ≤ n, (n + 1) ^ k ≤ V := fun k hk =>
    (Nat.pow_le_pow_right (by omega) hk).trans ((Nat.pow_le_pow_left (Nat.lt_two_pow_self) n |>.trans
      (by rw [← pow_mul])).trans (two_pow_le_of hV (by nlinarith)))
  have hm := setM_le E n
  have hmV : setM E n ≤ V := by omega
  have hP : setP (n + 1) E n ≤ V := (setP_lt (by omega) (by omega)).le.trans (hpow _ hm)
  have hY : setY (n + 1) n d E A n ≤ V := (setY_lt (by omega)).le.trans (hpow _ hm)
  have hpn : 2 ^ n ≤ V := two_pow_le_of hV (by nlinarith)
  have hpw : (n + 1) ^ setM E n ≤ V := hpow _ hm
  have c1 := (LS.Run.assign (a := NBB) (AX 0) (ev (TX 0)) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n 0 0 0 0 0 0 0 0 0 0 0) (kS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c1 := c1.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.assign (a := NBB) (AX 1) (ev (TX 1)) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n 0 0 0 0 0 0 0 0 0 0 0) (kS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d 0 0 0 0 0 0 0 0 0 0) (kS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c2 := c2.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.assign (a := NBB) (AX 2) (ev (TX 2)) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d 0 0 0 0 0 0 0 0 0 0) (kS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E 0 0 0 0 0 0 0 0 0) (kS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c3 := c3.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c4 := (LS.Run.assign (a := NBB) (AX 3) (ev (TX 3)) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E 0 0 0 0 0 0 0 0 0) (kS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A 0 0 0 0 0 0 0 0) (kS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c4 := c4.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c5 := (LS.Run.assign (a := NBB) (GX 2) (eadd (ev (TX 0)) (ec 1)) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A 0 0 0 0 0 0 0 0) (kS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty 0 (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A 0 0 0 0 0 0 0 0) (kS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c5 := c5.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := (LS.Run.assign (a := NBB) (KX 0) (eadd (ev (TX 0)) (ec 1)) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty 0 (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A 0 0 0 0 0 0 0 0) (kS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty 0 (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A 0 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c6 := c6.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c7 := (LS.Run.assign (a := NBB) (GX 5) (ec 1) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty 0 (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A 0 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty 0 (n + 1) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A 0 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c7 := c7.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c8 := (LS.Run.assign (a := NBB) (GX 6) (ec 1) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty 0 (n + 1) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A 0 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty 0 (n + 1) 0 0 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A 0 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c8 := c8.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c9 := LS.Run.rep (n := ev (TX 0)) (s := bSetBody) (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty 0 (n + 1) 0 0 1 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A 0 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (N := n)
    (fun j => bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E j) (n + 1) (setP (n + 1) E j) (setY (n + 1) n d E A j) (2 ^ j) ((n + 1) ^ setM E j) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A j 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
    (by simp only [setM, setP, setY, resL, List.range_zero, List.filter_nil, List.length_nil, List.map_nil, arr, Finset.range_zero, Finset.sum_empty, pow_zero]) (by bsimp <;> rfl) (fun j hj => run_bSetBody hj hV hE hA hd htV hty) (by btacA)
  have c10 := (LS.Run.assign (a := NBB) (GX 5) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E n) (n + 1) (setP (n + 1) E n) (setY (n + 1) n d E A n) (2 ^ n) ((n + 1) ^ setM E n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A n 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E n) (n + 1) (setP (n + 1) E n) (setY (n + 1) n d E A n) 0 ((n + 1) ^ setM E n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A n 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c10 := c10.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c11 := (LS.Run.assign (a := NBB) (GX 6) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E n) (n + 1) (setP (n + 1) E n) (setY (n + 1) n d E A n) 0 ((n + 1) ^ setM E n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A n 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E n) (n + 1) (setP (n + 1) E n) (setY (n + 1) n d E A n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A n 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c11 := c11.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c12 := (LS.Run.assign (a := NBB) (AX 0) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E n) (n + 1) (setP (n + 1) E n) (setY (n + 1) n d E A n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX n d E A n 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E n) (n + 1) (setP (n + 1) E n) (setY (n + 1) n d E A n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 d E A n 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c12 := c12.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c13 := (LS.Run.assign (a := NBB) (AX 1) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E n) (n + 1) (setP (n + 1) E n) (setY (n + 1) n d E A n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 d E A n 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E n) (n + 1) (setP (n + 1) E n) (setY (n + 1) n d E A n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 E A n 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c13 := c13.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c14 := (LS.Run.assign (a := NBB) (AX 2) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E n) (n + 1) (setP (n + 1) E n) (setY (n + 1) n d E A n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 E A n 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E n) (n + 1) (setP (n + 1) E n) (setY (n + 1) n d E A n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 A n 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c14 := c14.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c15 := (LS.Run.assign (a := NBB) (AX 3) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E n) (n + 1) (setP (n + 1) E n) (setY (n + 1) n d E A n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 A n 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E n) (n + 1) (setP (n + 1) E n) (setY (n + 1) n d E A n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 n 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c15 := c15.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c16 := (LS.Run.assign (a := NBB) (AX 4) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E n) (n + 1) (setP (n + 1) E n) (setY (n + 1) n d E A n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 n 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E n) (n + 1) (setP (n + 1) E n) (setY (n + 1) n d E A n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c16 := c16.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c17 := (LS.Run.assign (a := NBB) (KX 1) (ev (GX 1)) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E n) (n + 1) (setP (n + 1) E n) (setY (n + 1) n d E A n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS (n + 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty (setM E n) (n + 1) (setP (n + 1) E n) (setY (n + 1) n d E A n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS (n + 1) (setM E n) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c17 := c17.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  exact (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9.seq (c10.seq (c11.seq (c12.seq (c13.seq (c14.seq (c15.seq (c16.seq (c17))))))))))))))))).mono (by simp only [ev, RM.LE.steps]; omega) le_rfl

/-- **The count** of the residual degrees, read in the table, into the auxiliary register `1`. -/
def bNL : LS NBB :=
  .seq (.assign (KX 13) (ev (GX 4))) (.seq (.assign (KX 2) (ev (GX 1))) (.seq (bHistL) (.seq (getL (KX 22) (GX 10) (GX 8) (KX 18) (KX 23)) (.seq (.assign (AX 1) (ev (KX 22))) (.seq (.assign (KX 13) (ec 0)) (.seq (.assign (KX 2) (ec 0)) (.seq (.assign (KX 18) (ec 0)) (.assign (KX 22) (ec 0)))))))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_bNL {V km B BT q4 ty P Y T : ℕ} {t : Fin 14 → ℕ} (hb : DPB V km B BT q4)
    (hg : ∀ x ∈ [ty, P, Y, T], x ≤ V) (ht : msz t ≤ Nat.size V) :
    LS.Run bNL
      (bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 (T / BT ^ BaseCount.code km (fun u => hcnt B Y km u) % BT) 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (km * (126 * km + 400 + 6) + 12 * 4 ^ km + 1000) (Nat.size V) := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hg
  obtain ⟨hty, hP, hYV, hT⟩ := hg
  have hBV := hb.hBV
  have hBTV := hb.BTV
  have hq4V := hb.q4V
  have hkmV : km ≤ V := by have := hb.hkmV; omega
  have hV1 : 1 ≤ Nat.size V := Nat.size_pos.2 (by have := hb.hkmV; omega)
  have ha0 : msz (aX 0 0 0 0 0 0 0 0 0 0 0 0) ≤ Nat.size V := msz_aX_le_zero
  have h4 : 4 ^ km ≤ V := by rw [← four_pow]; exact hb.pow2 le_rfl
  have hcc : BaseCount.code km (fun u => hcnt B Y km u) < 4 ^ km := by
    have := code_hcnt_lt (B := B) (Z := Y) (kk := km) (c := 0) (t := km) (km := km) le_rfl
    simp only [zero_add] at this
    exact this.trans_le (by rw [← four_pow, two_mul])
  have hccV : BaseCount.code km (fun u => hcnt B Y km u) ≤ V := hcc.le.trans h4
  have hPV : BT ^ BaseCount.code km (fun u => hcnt B Y km u) ≤ V := hb.powT (by rw [hb.hq4]; omega)
  have hNV : T / BT ^ BaseCount.code km (fun u => hcnt B Y km u) % BT ≤ V := (Nat.mod_lt _ (by have := hb.BT1; omega)).le.trans hBTV
  have c1 := (LS.Run.assign (a := NBB) (KX 13) (ev (GX 4)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 Y 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c1 := c1.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.assign (a := NBB) (KX 2) (ev (GX 1)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 Y 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km km 0 0 0 0 0 0 0 0 0 0 Y 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c2 := c2.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c3 := run_bHistL (V := V) (B := B) (km := km) (kk := km) (Zv := Y) (Wv := 0) (mk := 0) (cs := 0) (z := 0) (len := 0) (pw2 := 0) (x0 := 0) (xs := 0) (cnt := 0) (bad := 0) (pz := 0) (bt := 0) (xx := 0) (vd := 0) (tv := 0) (tp := 0) (e1 := 0) (q1 := 0) (q2 := 0) (t := t) (g := (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (a := aX 0 0 0 0 0 0 0 0 0 0 0 0)
    hb.hB hb.hBV (hb.pow2 (by omega)) hYV (by omega) (by omega) (by ltac) ht (by gtac) ha0
  have c4 := (LS.Run.getL (KX 22) (GX 10) (GX 8) (KX 18) (KX 23) (by decide) (by decide) (by decide) (by decide)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km km 0 0 0 0 0 0 0 0 0 0 Y 0 0 0 0 (BaseCount.code km (fun u => hcnt B Y km u)) 0 0 0 0 0 0 0 0)) (by bsimp) (W := Nat.size V) (by btacA) hV1 (by bsimp; exact Nat.size_le_size hPV)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km km 0 0 0 0 0 0 0 0 0 0 Y 0 0 0 0 (BaseCount.code km (fun u => hcnt B Y km u)) 0 0 0 (T / BT ^ BaseCount.code km (fun u => hcnt B Y km u) % BT) 0 0 0 0)) (by bsimp)
  replace c4 := c4.mono (S' := 12 * 4 ^ km + 18) (by bsimp; omega) le_rfl
  have c5 := (LS.Run.assign (a := NBB) (AX 1) (ev (KX 22)) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km km 0 0 0 0 0 0 0 0 0 0 Y 0 0 0 0 (BaseCount.code km (fun u => hcnt B Y km u)) 0 0 0 (T / BT ^ BaseCount.code km (fun u => hcnt B Y km u) % BT) 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 (T / BT ^ BaseCount.code km (fun u => hcnt B Y km u) % BT) 0 0 0 0 0 0 0 0 0 0) (kS B km km 0 0 0 0 0 0 0 0 0 0 Y 0 0 0 0 (BaseCount.code km (fun u => hcnt B Y km u)) 0 0 0 (T / BT ^ BaseCount.code km (fun u => hcnt B Y km u) % BT) 0 0 0 0)) (by bsimp <;> rfl)
  replace c5 := c5.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c6 := (LS.Run.assign (a := NBB) (KX 13) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 (T / BT ^ BaseCount.code km (fun u => hcnt B Y km u) % BT) 0 0 0 0 0 0 0 0 0 0) (kS B km km 0 0 0 0 0 0 0 0 0 0 Y 0 0 0 0 (BaseCount.code km (fun u => hcnt B Y km u)) 0 0 0 (T / BT ^ BaseCount.code km (fun u => hcnt B Y km u) % BT) 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 (T / BT ^ BaseCount.code km (fun u => hcnt B Y km u) % BT) 0 0 0 0 0 0 0 0 0 0) (kS B km km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (BaseCount.code km (fun u => hcnt B Y km u)) 0 0 0 (T / BT ^ BaseCount.code km (fun u => hcnt B Y km u) % BT) 0 0 0 0)) (by bsimp <;> rfl)
  replace c6 := c6.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c7 := (LS.Run.assign (a := NBB) (KX 2) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 (T / BT ^ BaseCount.code km (fun u => hcnt B Y km u) % BT) 0 0 0 0 0 0 0 0 0 0) (kS B km km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (BaseCount.code km (fun u => hcnt B Y km u)) 0 0 0 (T / BT ^ BaseCount.code km (fun u => hcnt B Y km u) % BT) 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 (T / BT ^ BaseCount.code km (fun u => hcnt B Y km u) % BT) 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (BaseCount.code km (fun u => hcnt B Y km u)) 0 0 0 (T / BT ^ BaseCount.code km (fun u => hcnt B Y km u) % BT) 0 0 0 0)) (by bsimp <;> rfl)
  replace c7 := c7.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c8 := (LS.Run.assign (a := NBB) (KX 18) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 (T / BT ^ BaseCount.code km (fun u => hcnt B Y km u) % BT) 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (BaseCount.code km (fun u => hcnt B Y km u)) 0 0 0 (T / BT ^ BaseCount.code km (fun u => hcnt B Y km u) % BT) 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 (T / BT ^ BaseCount.code km (fun u => hcnt B Y km u) % BT) 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (T / BT ^ BaseCount.code km (fun u => hcnt B Y km u) % BT) 0 0 0 0)) (by bsimp <;> rfl)
  replace c8 := c8.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c9 := (LS.Run.assign (a := NBB) (KX 22) (ec 0) (W := Nat.size V)
    (σ := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 (T / BT ^ BaseCount.code km (fun u => hcnt B Y km u) % BT) 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (T / BT ^ BaseCount.code km (fun u => hcnt B Y km u) % BT) 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate t (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 (T / BT ^ BaseCount.code km (fun u => hcnt B Y km u) % BT) 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c9 := c9.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  exact (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9))))))))).mono (by omega) le_rfl

/-- **The output** `A + H`, and every other register of the part cleared. -/
def bOutL : LS NBB :=
  .seq (.assign (TX 4) (eadd (ev (TX 3)) (ev (GX 20)))) (.seq (.assign (TX 2) (ec 0)) (.seq (.assign (TX 3) (ec 0)) (.seq (.assign (TX 5) (ec 0)) (.seq (.assign (TX 6) (ec 0)) (.seq (.assign (GX 0) (ec 0)) (.seq (.assign (GX 1) (ec 0)) (.seq (.assign (GX 2) (ec 0)) (.seq (.assign (GX 3) (ec 0)) (.seq (.assign (GX 4) (ec 0)) (.seq (.assign (GX 8) (ec 0)) (.seq (.assign (GX 9) (ec 0)) (.seq (.assign (GX 10) (ec 0)) (.seq (.assign (GX 20) (ec 0)) (.seq (.assign (KX 0) (ec 0)) (.assign (KX 1) (ec 0))))))))))))))))

theorem msz_topR_le' {V n d E A o r f c x8 x9 x10 x11 x12 x13 : ℕ}
    (h : ∀ u ∈ [n, d, E, A, o, r, f, c, x8, x9, x10, x11, x12, x13], u ≤ V) :
    msz (topR n d E A o r f c x8 x9 x10 x11 x12 x13) ≤ Nat.size V := by
  apply msz_le_size_of_le
  intro k'
  fin_cases k' <;> simp only [topR] <;> exact h _ (by simp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem run_bOutL {V n d E A o r f c x8 x9 x10 x11 x12 x13 ty km B P Y BT q4 T H : ℕ}
    (hg : ∀ x ∈ [ty, km, B, P, Y, BT, q4, T, H, A + H], x ≤ V)
    (ht : ∀ x ∈ [n, d, E, A, o, r, f, c, x8, x9, x10, x11, x12, x13], x ≤ V) :
    LS.Run bOutL
      (bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      (bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))
      1000 (Nat.size V) := by
  simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true] at hg ht
  obtain ⟨hty, hkm, hB, hP, hY, hBT, hq4, hT, hH, hAH⟩ := hg
  obtain ⟨hn, hd, hE, hA, ho, hr, hf, hc, h8, h9, h10, h11, h12, h13⟩ := ht
  have ha0 : msz (aX 0 0 0 0 0 0 0 0 0 0 0 0) ≤ Nat.size V := msz_aX_le_zero
  have htop : ∀ {n' d' E' A' o' r' f' : ℕ}, n' ≤ V → d' ≤ V → E' ≤ V → A' ≤ V → o' ≤ V → r' ≤ V → f' ≤ V →
      msz (topR n' d' E' A' o' r' f' c x8 x9 x10 x11 x12 x13) ≤ Nat.size V := fun h1 h2 h3 h4 h5 h6 h7 =>
    msz_topR_le' (by simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]; exact ⟨h1, h2, h3, h4, h5, h6, h7, hc, h8, h9, h10, h11, h12, h13⟩)
  have t0 := htop hn hd hE hA ho hr hf
  have t1 := htop hn hd hE hA hAH hr hf
  have t2 := htop hn hd (Nat.zero_le V) hA hAH hr hf
  have t3 := htop hn hd (Nat.zero_le V) (Nat.zero_le V) hAH hr hf
  have t4 := htop hn hd (Nat.zero_le V) (Nat.zero_le V) hAH (Nat.zero_le V) hf
  have t5 := htop hn hd (Nat.zero_le V) (Nat.zero_le V) hAH (Nat.zero_le V) (Nat.zero_le V)
  have c1 := (LS.Run.assign (a := NBB) (TX 4) (eadd (ev (TX 3)) (ev (GX 20))) (W := Nat.size V)
    (σ := bstate (topR n d E A o r f c x8 x9 x10 x11 x12 x13) (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d E A (A + H) r f c x8 x9 x10 x11 x12 x13) (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp; simp only [topR_0, topR_1, topR_2, topR_3, topR_4, topR_5, topR_6, topR_7, topR_8, topR_9, topR_10, topR_11, topR_12, topR_13, topR_u0, topR_u1, topR_u2, topR_u3, topR_u4, topR_u5, topR_u6, topR_u7, topR_u8, topR_u9, topR_u10, topR_u11, topR_u12, topR_u13])
  replace c1 := c1.mono (S' := 60) (by simp only [ev, ec, eadd, RM.LE.steps] <;> omega) le_rfl
  have c2 := (LS.Run.assign (a := NBB) (TX 2) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d E A (A + H) r f c x8 x9 x10 x11 x12 x13) (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d 0 A (A + H) r f c x8 x9 x10 x11 x12 x13) (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp; simp only [topR_0, topR_1, topR_2, topR_3, topR_4, topR_5, topR_6, topR_7, topR_8, topR_9, topR_10, topR_11, topR_12, topR_13, topR_u0, topR_u1, topR_u2, topR_u3, topR_u4, topR_u5, topR_u6, topR_u7, topR_u8, topR_u9, topR_u10, topR_u11, topR_u12, topR_u13])
  replace c2 := c2.mono (S' := 60) (by simp only [ev, ec, eadd, RM.LE.steps] <;> omega) le_rfl
  have c3 := (LS.Run.assign (a := NBB) (TX 3) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d 0 A (A + H) r f c x8 x9 x10 x11 x12 x13) (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d 0 0 (A + H) r f c x8 x9 x10 x11 x12 x13) (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp; simp only [topR_0, topR_1, topR_2, topR_3, topR_4, topR_5, topR_6, topR_7, topR_8, topR_9, topR_10, topR_11, topR_12, topR_13, topR_u0, topR_u1, topR_u2, topR_u3, topR_u4, topR_u5, topR_u6, topR_u7, topR_u8, topR_u9, topR_u10, topR_u11, topR_u12, topR_u13])
  replace c3 := c3.mono (S' := 60) (by simp only [ev, ec, eadd, RM.LE.steps] <;> omega) le_rfl
  have c4 := (LS.Run.assign (a := NBB) (TX 5) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d 0 0 (A + H) r f c x8 x9 x10 x11 x12 x13) (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d 0 0 (A + H) 0 f c x8 x9 x10 x11 x12 x13) (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp; simp only [topR_0, topR_1, topR_2, topR_3, topR_4, topR_5, topR_6, topR_7, topR_8, topR_9, topR_10, topR_11, topR_12, topR_13, topR_u0, topR_u1, topR_u2, topR_u3, topR_u4, topR_u5, topR_u6, topR_u7, topR_u8, topR_u9, topR_u10, topR_u11, topR_u12, topR_u13])
  replace c4 := c4.mono (S' := 60) (by simp only [ev, ec, eadd, RM.LE.steps] <;> omega) le_rfl
  have c5 := (LS.Run.assign (a := NBB) (TX 6) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d 0 0 (A + H) 0 f c x8 x9 x10 x11 x12 x13) (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp; simp only [topR_0, topR_1, topR_2, topR_3, topR_4, topR_5, topR_6, topR_7, topR_8, topR_9, topR_10, topR_11, topR_12, topR_13, topR_u0, topR_u1, topR_u2, topR_u3, topR_u4, topR_u5, topR_u6, topR_u7, topR_u8, topR_u9, topR_u10, topR_u11, topR_u12, topR_u13])
  replace c5 := c5.mono (S' := 60) (by simp only [ev, ec, eadd, RM.LE.steps] <;> omega) le_rfl
  have c6 := (LS.Run.assign (a := NBB) (GX 0) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS ty km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c6 := c6.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c7 := (LS.Run.assign (a := NBB) (GX 1) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 km B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 0 B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c7 := c7.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c8 := (LS.Run.assign (a := NBB) (GX 2) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 0 B P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 0 0 P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c8 := c8.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c9 := (LS.Run.assign (a := NBB) (GX 3) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 0 0 P Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 0 0 0 Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c9 := c9.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c10 := (LS.Run.assign (a := NBB) (GX 4) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 0 0 0 Y 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 0 0 0 0 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c10 := c10.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c11 := (LS.Run.assign (a := NBB) (GX 8) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 0 0 0 0 0 0 0 BT q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 0 0 0 0 0 0 0 0 q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c11 := c11.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c12 := (LS.Run.assign (a := NBB) (GX 9) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 0 0 0 0 0 0 0 0 q4 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 0 0 0 0 0 0 0 0 0 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c12 := c12.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c13 := (LS.Run.assign (a := NBB) (GX 10) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 0 0 0 0 0 0 0 0 0 T 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c13 := c13.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c14 := (LS.Run.assign (a := NBB) (GX 20) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 H 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c14 := c14.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c15 := (LS.Run.assign (a := NBB) (KX 0) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS B km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS 0 km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c15 := c15.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  have c16 := (LS.Run.assign (a := NBB) (KX 1) (ec 0) (W := Nat.size V)
    (σ := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS 0 km 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by btacA)).congr_out
    (σ'' := bstate (topR n d 0 0 (A + H) 0 0 c x8 x9 x10 x11 x12 x13) (gS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0) (kS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (by bsimp <;> rfl)
  replace c16 := c16.mono (S' := 60) (by simp only [ev, ec, emul, eeq, eeqz, epos, elt, ele, eadd, esub, ene, ediv, emod, RM.LE.steps] <;> omega) le_rfl
  exact (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9.seq (c10.seq (c11.seq (c12.seq (c13.seq (c14.seq (c15.seq (c16)))))))))))))))).mono (by omega) le_rfl

end

end FullParams

end RegularSampling
