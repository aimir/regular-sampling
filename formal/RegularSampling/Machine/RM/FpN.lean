/-
  Certified numerics on the machine: the `F_p` program's scaled signless Laplacian (layout `HS 96 24`).

  From the logistic values `a_{jk}` (array `7`, row-major) and `2^P` (variable `41`), `niP` writes
  `N_{jk} = NI P a j k` into array `8`: off the diagonal `a_{jk} (2^P − a_{jk})`, on the diagonal the row sums
  (`niP_HT`, `NI_eq`).
-/
import RegularSampling.Machine.RM.FpL
import RegularSampling.Analysis.FpMach

namespace RegularSampling

namespace RM

namespace HL

open Num Finset IM.CumAux

variable {O L : ℕ}

/-! ### The Laplacian from a table -/

/-- `a (2^P − a)` from a table. -/
def wIN (P : ℕ) (a : ℕ → ℕ → ℕ) (j k : ℕ) : ℤ := (a j k : ℤ) * (2 ^ P - a j k)

/-- The diagonal summands. -/
def niTerm (P : ℕ) (a : ℕ → ℕ → ℕ) (j l : ℕ) : ℤ := if l = j then 0 else wIN P a j l

/-- The Laplacian from a table. -/
def niN (P m : ℕ) (a : ℕ → ℕ → ℕ) (j k : ℕ) : ℤ := if j = k then ∑ l ∈ range m, niTerm P a j l else wIN P a j k

theorem NI_eq {m : ℕ} (P : ℕ) (a : Fin m → Fin m → ℕ) (a' : ℕ → ℕ → ℕ)
    (ha : ∀ j k (hj : j < m) (hk : k < m), a' j k = a ⟨j, hj⟩ ⟨k, hk⟩) {j k : ℕ} (hj : j < m) (hk : k < m) :
    NI P a j k = niN P m a' j k := by
  unfold NI niN
  rw [dif_pos hj, dif_pos hk]
  split_ifs with hjk
  · subst hjk
    rw [← Fin.sum_univ_eq_sum_range (fun l => niTerm P a' j l)]
    unfold niTerm
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun l : Fin m => (l : ℕ) = j)]
    have h1 : ∑ x ∈ univ.filter (fun l : Fin m => (l : ℕ) = j), (if (x : ℕ) = j then (0 : ℤ) else wIN P a' j x) = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [if_pos (Finset.mem_filter.1 hx).2]
    rw [h1, zero_add, Finset.sum_filter]
    have e : univ.erase (⟨j, hj⟩ : Fin m) = univ.filter fun l : Fin m => ¬ (l : ℕ) = j := by
      ext l; simp [Fin.ext_iff]
    rw [e, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h
    · rfl
    · unfold wI wIN; rw [ha j l hj l.2]
  · unfold wI wIN; rw [ha j k hj hk]

theorem wIN_bounds (P : ℕ) (a : ℕ → ℕ → ℕ) (j k : ℕ) (ha : a j k ≤ 2 ^ P) :
    0 ≤ wIN P a j k ∧ wIN P a j k ≤ 2 ^ P * 2 ^ P := by
  unfold wIN
  have h1 : (a j k : ℤ) ≤ 2 ^ P := by exact_mod_cast ha
  have h0 : (0 : ℤ) ≤ a j k := by positivity
  constructor
  · exact mul_nonneg h0 (by linarith)
  · have : (2 : ℤ) ^ P - a j k ≤ 2 ^ P := by linarith
    have hp : (0 : ℤ) ≤ 2 ^ P := by positivity
    nlinarith

/-! ### The program -/

/-- `62 := [l ≠ j] a_{jl} (2^P − a_{jl})` for `j = 50`, `l = 52`. -/
def niTermP : HS 96 24 :=
  .seq (.op 63 .mul (.v 50) (.v 0)) (.seq (.op 63 .add (.v 63) (.v 52)) (.seq (.get 64 7 (.v 63))
    (.seq (.op 62 .sub (.v 41) (.v 64)) (.seq (.op 62 .mul (.v 64) (.v 62)) (.seq (.op 65 .eq (.v 52) (.v 50))
      (.seq (.op 66 .sub (.c 1) (.v 65)) (.op 62 .mul (.v 62) (.v 66))))))))

/-- `58 := a_{jk} (2^P − a_{jk})` for `j = 50`, `k = 51`. -/
def niOffP : HS 96 24 :=
  .seq (.op 63 .mul (.v 50) (.v 0)) (.seq (.op 63 .add (.v 63) (.v 51)) (.seq (.get 64 7 (.v 63))
    (.seq (.op 58 .sub (.v 41) (.v 64)) (.op 58 .mul (.v 64) (.v 58)))))

/-- `58 := N_{jk}`, `60 := j m + k`. -/
def niBody : HS 96 24 :=
  .seq (.op 61 .eq (.v 50) (.v 51)) (.seq (.ite (.v 61) (foldL .add 0 58 52 0 62 niTermP) niOffP)
    (.seq (.op 60 .mul (.v 50) (.v 0)) (.op 60 .add (.v 60) (.v 51))))

/-- **The Laplacian**: `N_{jk}` into array `8` at `j m + k`. -/
def niP : HS 96 24 := .loop 50 (.v 0) (.loop 51 (.v 0) (.seq niBody (.put 8 (.v 60) (.v 58))))

/-- The state the Laplacian is computed from. -/
def NiIn (m P : ℕ) (a : ℕ → ℕ → ℕ) (τ : St 96 24) : Prop :=
  τ.s 0 = m ∧ τ.s 41 = 2 ^ P ∧ ∀ j < m, ∀ k < m, τ.A 7 (j * m + k) = a j k

/-- The bounds of the Laplacian. -/
structure NiOK (m P O L : ℕ) (a : ℕ → ℕ → ℕ) : Prop where
  ha : ∀ j < m, ∀ k < m, a j k ≤ 2 ^ P
  hB : m * (2 ^ P * 2 ^ P) + 2 ^ P + m * m + 2 < O
  hL : m * m ≤ L

theorem niTermP_HT (hO1 : 1 ≤ O) {m P : ℕ} {a : ℕ → ℕ → ℕ} (B : NiOK m P O L a) {j l : ℕ} (hj : j < m)
    (hl : l < m) :
    HT O L (fun τ => NiIn m P a τ ∧ τ.s 50 = j ∧ τ.s 52 = l) niTermP (fun τ => τ.s 62 = niTerm P a j l)
      (740 + 12 * L) := by
  refine HT.of_wp hO1 fun σ hg ⟨⟨h0, h41, h7⟩, h50, h52⟩ => ⟨?_, by simp [niTermP]; omega⟩
  unfold niTermP
  hl_wp
  rw [h50, h52, h0]
  have e1 : j * m + l < m * m := by nlinarith
  have e2 : j * m ≤ m * m := Nat.mul_le_mul_right _ hj.le
  have hB := B.hB
  have hL := B.hL
  simp only [Int.toNat_natCast, show ((j : ℤ) * m + l) = ((j * m + l : ℕ) : ℤ) by push_cast; ring, h7 j hj l hl, h41]
  obtain ⟨w0, w1⟩ := wIN_bounds P a j l (B.ha j hj l hl)
  have hal := B.ha j hj l hl
  have hp : (2 : ℤ) ^ P ≤ 2 ^ P * 2 ^ P := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hmw : (2 : ℤ) ^ P * 2 ^ P ≤ m * (2 ^ P * 2 ^ P) := le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast (show 1 ≤ m by omega))
  have hBz : (m : ℤ) * (2 ^ P * 2 ^ P) + 2 ^ P + m * m + 2 < O := by exact_mod_cast hB
  have hw : (a j l : ℤ) * (2 ^ P - a j l) = wIN P a j l := rfl
  have hai : (a j l : ℤ) ≤ 2 ^ P := by exact_mod_cast hal
  have hmm : (0 : ℤ) ≤ (m : ℤ) * m := by positivity
  have h2P : (0 : ℤ) ≤ 2 ^ P := by positivity
  have ha0 : (0 : ℤ) ≤ a j l := by positivity
  refine ⟨by hl_abs, by hl_abs, by positivity, by exact_mod_cast (show j * m + l < L by omega), ?_, ?_, ?_, by omega,
    ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by linarith)]; have : (0 : ℤ) ≤ a j l := by positivity
    linarith
  · rw [hw, abs_of_nonneg w0]; linarith
  · split_ifs <;> simp <;> omega
  · split_ifs <;> simp <;> omega
  · rw [hw]; split_ifs <;> simp [abs_of_nonneg w0] <;> linarith
  · unfold niTerm
    by_cases h : l = j
    · rw [if_pos (by exact_mod_cast h), if_pos h]; ring
    · rw [if_neg (by exact_mod_cast h), if_neg h, hw]; ring

theorem niOffP_HT (hO1 : 1 ≤ O) {m P : ℕ} {a : ℕ → ℕ → ℕ} (B : NiOK m P O L a) {j k : ℕ} (hj : j < m)
    (hk : k < m) :
    HT O L (fun τ => NiIn m P a τ ∧ τ.s 50 = j ∧ τ.s 51 = k) niOffP (fun τ => τ.s 58 = wIN P a j k)
      (420 + 12 * L) := by
  refine HT.of_wp hO1 fun σ hg ⟨⟨h0, h41, h7⟩, h50, h51⟩ => ⟨?_, by simp [niOffP]; omega⟩
  unfold niOffP
  hl_wp
  rw [h50, h51, h0]
  have e1 : j * m + k < m * m := by nlinarith
  have e2 : j * m ≤ m * m := Nat.mul_le_mul_right _ hj.le
  have hB := B.hB
  have hL := B.hL
  simp only [Int.toNat_natCast, show ((j : ℤ) * m + k) = ((j * m + k : ℕ) : ℤ) by push_cast; ring, h7 j hj k hk, h41]
  obtain ⟨w0, w1⟩ := wIN_bounds P a j k (B.ha j hj k hk)
  have hal := B.ha j hj k hk
  have hp : (2 : ℤ) ^ P ≤ 2 ^ P * 2 ^ P := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hmw : (2 : ℤ) ^ P * 2 ^ P ≤ m * (2 ^ P * 2 ^ P) := le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast (show 1 ≤ m by omega))
  have hBz : (m : ℤ) * (2 ^ P * 2 ^ P) + 2 ^ P + m * m + 2 < O := by exact_mod_cast hB
  have hw : (a j k : ℤ) * (2 ^ P - a j k) = wIN P a j k := rfl
  have hai : (a j k : ℤ) ≤ 2 ^ P := by exact_mod_cast hal
  have hmm : (0 : ℤ) ≤ (m : ℤ) * m := by positivity
  have h2P : (0 : ℤ) ≤ 2 ^ P := by positivity
  have ha0 : (0 : ℤ) ≤ a j k := by positivity
  refine ⟨by hl_abs, by hl_abs, by positivity, by exact_mod_cast (show j * m + k < L by omega), ?_, ?_, hw⟩
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [hw, abs_of_nonneg w0]; linarith

theorem niN_bounds {m P : ℕ} {a : ℕ → ℕ → ℕ} (ha : ∀ j < m, ∀ k < m, a j k ≤ 2 ^ P) {j k : ℕ} (hj : j < m)
    (hk : k < m) : 0 ≤ niN P m a j k ∧ niN P m a j k ≤ m * (2 ^ P * 2 ^ P) := by
  have hmw : (2 : ℤ) ^ P * 2 ^ P ≤ m * (2 ^ P * 2 ^ P) := le_mul_of_one_le_left (by positivity)
    (by exact_mod_cast (show 1 ≤ m by omega))
  have ht : ∀ l < m, 0 ≤ niTerm P a j l ∧ niTerm P a j l ≤ 2 ^ P * 2 ^ P := fun l hl => by
    unfold niTerm; split_ifs
    · exact ⟨le_rfl, by positivity⟩
    · exact wIN_bounds P a j l (ha j hj l hl)
  unfold niN
  split_ifs
  · refine ⟨Finset.sum_nonneg fun l hl => (ht l (Finset.mem_range.1 hl)).1, ?_⟩
    calc ∑ l ∈ range m, niTerm P a j l ≤ ∑ _l ∈ range m, (2 : ℤ) ^ P * 2 ^ P :=
          Finset.sum_le_sum fun l hl => (ht l (Finset.mem_range.1 hl)).2
      _ = m * (2 ^ P * 2 ^ P) := by simp
  · obtain ⟨h0, h1⟩ := wIN_bounds P a j k (ha j hj k hk)
    exact ⟨h0, h1.trans hmw⟩

/-- The operation count of a Laplacian entry. -/
def niBS (m L : ℕ) : ℕ := 80 + (30 + max (100 + m * (740 + 12 * L + 92)) (420 + 12 * L)) + 160

theorem niBody_HT (hO1 : 1 ≤ O) {m P : ℕ} {a : ℕ → ℕ → ℕ} (B : NiOK m P O L a) {j k : ℕ} (hj : j < m)
    (hk : k < m) :
    HT O L (fun τ => NiIn m P a τ ∧ τ.s 50 = j ∧ τ.s 51 = k) niBody
      (fun τ => NiIn m P a τ ∧ τ.s 50 = j ∧ τ.s 58 = niN P m a j k ∧ τ.s 60 = j * m + k) (niBS m L) := by
  have hB := B.hB
  have hO2 : 2 < O := lt_of_le_of_lt (Nat.le_add_left 2 _) hB
  have hmO : m < O := lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_right m (by positivity))
    (le_trans (Nat.le_add_right _ (2 ^ P)) (le_trans (Nat.le_add_right _ (m * m)) (Nat.le_add_right _ 2)))) hB
  set R := fun τ : St 96 24 => NiIn m P a τ ∧ τ.s 50 = j ∧ τ.s 51 = k with hR
  -- the test
  have t1 : HT O L R (.op 61 .eq (.v 50) (.v 51) : HS 96 24)
      (fun τ => R τ ∧ τ.s 61 = if j = k then 1 else 0) 80 :=
    HT.op 61 .eq trivial trivial fun σ _ ⟨⟨h0, h41, h7⟩, h50, h51⟩ => by
      simp only [Arg.eval_v, Op.f, h50, h51, Nat.cast_inj]
      refine ⟨by split_ifs <;> simp <;> omega, fun h => absurd h (by decide), ⟨⟨by simpa [setS_s_apply] using h0,
        by simpa [setS_s_apply] using h41, fun j' hj' k' hk' => h7 j' hj' k' hk'⟩, by simpa [setS_s_apply] using h50,
        by simpa [setS_s_apply] using h51⟩, by simp⟩
  -- the diagonal
  have hfr : ∀ (s : HS 96 24), s.wS 0 = false → s.wS 41 = false → s.wS 50 = false → s.wS 51 = false →
      s.wA 7 = false → ∀ σ, R σ → R (s.exec σ) := fun s w0 w41 w50 w51 w7 σ ⟨⟨h0, h41, h7⟩, h50, h51⟩ =>
    ⟨⟨(exec_s_frame 0 s σ w0).trans h0, (exec_s_frame 41 s σ w41).trans h41, fun j' hj' k' hk' => by
      rw [exec_A_frame 7 s σ w7]; exact h7 j' hj' k' hk'⟩, (exec_s_frame 50 s σ w50).trans h50,
      (exec_s_frame 51 s σ w51).trans h51⟩
  have hRs : ∀ τ (x : Fin 96) v, x ≠ 0 → x ≠ 41 → x ≠ 50 → x ≠ 51 → R τ → R (setS τ x v) :=
    fun τ x v h0' h41' h50' h51' ⟨⟨h0, h41, h7⟩, h50, h51⟩ =>
      ⟨⟨by rw [setS_s_apply, if_neg (Ne.symm h0')]; exact h0, by rw [setS_s_apply, if_neg (Ne.symm h41')]; exact h41,
        fun j' hj' k' hk' => h7 j' hj' k' hk'⟩, by rw [setS_s_apply, if_neg (Ne.symm h50')]; exact h50,
        by rw [setS_s_apply, if_neg (Ne.symm h51')]; exact h51⟩
  have hdiag : HT O L (fun τ => (R τ ∧ τ.s 61 = if j = k then 1 else 0) ∧ (Arg.v 61 : Arg 96).eval τ.s ≠ 0)
      (foldL .add 0 58 52 0 62 niTermP) (fun τ => R τ ∧ τ.s 58 = niN P m a j k) (100 + m * (740 + 12 * L + 92)) := by
    refine HT.pre (P := fun τ => j = k ∧ R τ) ?_ fun τ ⟨⟨hR', h61⟩, hne⟩ => ⟨by
      by_contra h; simp only [Arg.eval_v, h61, if_neg h] at hne; exact hne rfl, hR'⟩
    refine HT.and_pre fun hjk => ?_
    have hf := foldL_HT hO1 .add (by decide) 0 58 52 0 62 niTermP m (740 + 12 * L) (fun l => niTerm P a j l)
      (fun l => ∑ i ∈ range l, niTerm P a j i) R (by decide) (by decide) (by decide) (by decide)
      (fun τ h => h.1.1) hmO (by simp; omega) (by simp)
      (fun l _ => by simp [Op.f, Finset.sum_range_succ])
      (fun l hl => by
        have hmw : (2 : ℤ) ^ P * 2 ^ P ≤ m * (2 ^ P * 2 ^ P) := le_mul_of_one_le_left (by positivity)
          (by exact_mod_cast (show 1 ≤ m by omega))
        have hBz : (m : ℤ) * (2 ^ P * 2 ^ P) + 2 ^ P + m * m + 2 < O := by exact_mod_cast hB
        have h0 : 0 ≤ ∑ i ∈ range l, niTerm P a j i := Finset.sum_nonneg fun i hi => by
          unfold niTerm; split_ifs
          · exact le_rfl
          · exact (wIN_bounds P a j i (B.ha j hj i (by have := Finset.mem_range.1 hi; omega))).1
        have h1 : ∑ i ∈ range l, niTerm P a j i ≤ niN P m a j k := by
          rw [niN, if_pos hjk]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx => Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hx) hl)) fun i hi _ => by
            unfold niTerm; split_ifs
            · exact le_rfl
            · exact (wIN_bounds P a j i (B.ha j hj i (Finset.mem_range.1 hi))).1
        have h2 := (niN_bounds B.ha hj hk).2
        have hmm : (0 : ℤ) ≤ (m : ℤ) * m := by positivity
        have h2P : (0 : ℤ) ≤ 2 ^ P := by positivity
        rw [abs_of_nonneg h0]; linarith)
      (by decide) (by decide)
      (fun τ v h => hRs τ 52 v (by decide) (by decide) (by decide) (by decide) h)
      (fun τ v h => hRs τ 58 v (by decide) (by decide) (by decide) (by decide) h)
      (fun l hl => (((niTermP_HT hO1 B hj hl).frame (R := R) (hfr niTermP (by decide) (by decide) (by decide)
        (by decide) (by decide))).pre fun τ h => ⟨⟨h.1.1, h.1.2.1, h.2⟩, h.1⟩).post fun τ h => ⟨h.2, h.1⟩)
    refine hf.post fun τ h => ⟨h.1, ?_⟩
    rw [h.2, niN, if_pos hjk]
  -- off the diagonal
  have hoff : HT O L (fun τ => (R τ ∧ τ.s 61 = if j = k then 1 else 0) ∧ (Arg.v 61 : Arg 96).eval τ.s = 0) niOffP
      (fun τ => R τ ∧ τ.s 58 = niN P m a j k) (420 + 12 * L) := by
    refine HT.pre (P := fun τ => j ≠ k ∧ R τ) ?_ fun τ ⟨⟨hR', h61⟩, he⟩ =>
      ⟨fun h => by simp [Arg.eval_v, h61, h] at he, hR'⟩
    refine HT.and_pre fun hjk => ?_
    refine (((niOffP_HT hO1 B hj hk).frame (R := R) (hfr niOffP (by decide) (by decide) (by decide) (by decide)
      (by decide))).pre fun τ h => ⟨h, h⟩).post fun τ h => ⟨h.2, by rw [h.1, niN, if_neg hjk]⟩
  have hite := HT.ite (c := (.v 61 : Arg 96)) trivial hdiag hoff
  -- the index
  have hidx : HT O L (fun τ => R τ ∧ τ.s 58 = niN P m a j k)
      (.seq (.op 60 .mul (.v 50) (.v 0)) (.op 60 .add (.v 60) (.v 51)) : HS 96 24)
      (fun τ => NiIn m P a τ ∧ τ.s 50 = j ∧ τ.s 58 = niN P m a j k ∧ τ.s 60 = j * m + k) 160 := by
    refine HT.of_wp hO1 fun σ hg ⟨⟨⟨h0, h41, h7⟩, h50, h51⟩, h58⟩ => ⟨?_, by simp⟩
    unfold NiIn
    hl_wp
    rw [h50, h0, h51]
    have e1 : j * m + k < m * m := by nlinarith
    have e2 : m * m < O := lt_of_le_of_lt (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 2)) hB
    exact ⟨by hl_abs, by hl_abs, ⟨rfl, h41, h7⟩, rfl, h58, rfl⟩
  exact (HT.seq hO1 t1 (HT.seq hO1 hite hidx)).weaken (by unfold niBS; omega)

/-- The operation count of the Laplacian. -/
def niS (m L : ℕ) : ℕ := 20 + m * (20 + m * (niBS m L + 160 + 12 * L + 12) + 12)

/-- **The Laplacian as a triple.** -/
theorem niP_HT (hO1 : 1 ≤ O) {m P : ℕ} {a : ℕ → ℕ → ℕ} (B : NiOK m P O L a) :
    HT O L (NiIn m P a) niP (fun τ => NiIn m P a τ ∧ ∀ j < m, ∀ k < m, τ.A 8 (j * m + k) = niN P m a j k)
      (niS m L) := by
  have hB := B.hB
  have hmm : m * m < O := lt_of_le_of_lt (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 2)) hB
  have hmO : m < O := lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_right m (by positivity))
    (le_trans (Nat.le_add_right _ (2 ^ P)) (le_trans (Nat.le_add_right _ (m * m)) (Nat.le_add_right _ 2)))) hB
  refine tab2_HT hO1 50 51 0 0 58 60 8 niBody m m (niBS m L) (fun j k => niN P m a j k) (NiIn m P a)
    (by decide) (by decide) (by decide) (fun τ h => h.1) (fun τ h => h.1) hmO hmO B.hL hmm
    (fun j hj k hk => by
      obtain ⟨h0, h1⟩ := niN_bounds B.ha hj hk
      have hBz : (m : ℤ) * (2 ^ P * 2 ^ P) + 2 ^ P + m * m + 2 < O := by exact_mod_cast hB
      have : (0 : ℤ) ≤ (m : ℤ) * m := by positivity
      have : (0 : ℤ) ≤ 2 ^ P := by positivity
      rw [abs_of_nonneg h0]; linarith)
    (by decide) (by decide) (by decide)
    (fun τ v ⟨h0, h41, h7⟩ => ⟨by simpa [setS_s_apply] using h0, by simpa [setS_s_apply] using h41, h7⟩)
    (fun τ v ⟨h0, h41, h7⟩ => ⟨by simpa [setS_s_apply] using h0, by simpa [setS_s_apply] using h41, h7⟩)
    (fun τ i v _ ⟨h0, h41, h7⟩ => ⟨h0, h41, fun j' hj' k' hk' => by simp [setA_A, h7 j' hj' k' hk']⟩)
    (fun j hj k hk => niBody_HT hO1 B hj hk)

end HL

end RM

end RegularSampling
