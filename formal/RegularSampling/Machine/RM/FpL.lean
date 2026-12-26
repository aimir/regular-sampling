/-
  Certified numerics on the machine: the `F_p` program's logistic values and Laplacian (layout `HS 96 24`).

  Variables: `40 P' = j' + m + 6` (the working precision), `41 2^{P'}`, `42 bW`; counters `50–53`; temporaries
  `56–65`. Arrays: `6` the weights, `7` the logistic values `a_{jk}` (row-major, stride `m`), `8` the scaled
  signless Laplacian `N_{jk}`.
  * `precP`: `P'` and `2^{P'}` (`precP_HT`);
  * `alP`: `a_{jk} = aL P' aW bW j k` (`alP_HT`);
  * `niP`: `N_{jk} = NI P' a j k` (`niP_HT`).
-/
import RegularSampling.Machine.RM.FpW
import RegularSampling.Machine.RM.HLTab

namespace RegularSampling

namespace RM

namespace HL

open Num

variable {O L : ℕ}

/-! ### The working precision -/

/-- `40 := 37 + 0 + 6; 41 := 2^{40}` (counter `52`). -/
def precP : HS 96 24 :=
  .seq (.seq (.op 40 .add (.v 37) (.v 0)) (.seq (.op 40 .add (.v 40) (.c 6)) (.op 41 .add (.c 1) (.c 0))))
    (.loop 52 (.v 40) (.op 41 .mul (.v 41) (.c 2)))

theorem precP_HT (hO1 : 1 ≤ O) {m j' : ℕ} (hP : 2 ^ (j' + m + 6) < O) :
    HT O L (fun τ => τ.s 0 = m ∧ τ.s 37 = j') precP
      (fun τ => τ.s 40 = j' + m + 6 ∧ τ.s 41 = 2 ^ (j' + m + 6)) (280 + (j' + m + 6) * 92) := by
  have hPO : j' + m + 6 < O := lt_of_lt_of_le (Nat.lt_two_pow_self) hP.le
  have h1 : HT O L (fun τ => τ.s 0 = m ∧ τ.s 37 = j')
      (.seq (.op 40 .add (.v 37) (.v 0)) (.seq (.op 40 .add (.v 40) (.c 6)) (.op 41 .add (.c 1) (.c 0))) : HS 96 24)
      (fun τ => τ.s 40 = j' + m + 6 ∧ τ.s 41 = 2 ^ 0) 240 := by
    refine HT.of_wp hO1 fun σ hg ⟨h0, h37⟩ => ⟨?_, by simp⟩
    hl_wp
    rw [h0, h37]
    have : 1 ≤ 2 ^ (j' + m + 6) := Nat.one_le_two_pow
    hl_close
  have h2 : HT O L (fun τ => τ.s 40 = j' + m + 6 ∧ τ.s 41 = 2 ^ 0)
      (.loop 52 (.v 40) (.op 41 .mul (.v 41) (.c 2)) : HS 96 24)
      (fun τ => τ.s 40 = j' + m + 6 ∧ τ.s 41 = 2 ^ (j' + m + 6)) (20 + (j' + m + 6) * (80 + 12)) :=
    HT.loop hO1 52 (.v 40) _ (j' + m + 6) 80 (fun i τ => τ.s 40 = j' + m + 6 ∧ τ.s 52 = i ∧ τ.s 41 = 2 ^ i)
      (fun σ _ ⟨h40, h41⟩ => by
        simp only [Arg.eval_v, setS_s_apply, show (40 : Fin 96) ≠ 52 by decide, if_false, h40]
        refine ⟨by hl_abs, by omega, ?_⟩
        simp only [setS_s_apply, show (40 : Fin 96) ≠ 52 by decide, show (41 : Fin 96) ≠ 52 by decide, if_false,
          if_true, h40, h41]
        simp)
      (fun i hi => HT.of_wp hO1 fun σ hg ⟨h40, h52, h41⟩ => ⟨by
        hl_wp
        rw [h41, h52]
        have hi' : 2 ^ (i + 1) < O := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hP
        have hi2 : 2 ^ i * 2 < O := by rw [← pow_succ]; exact hi'
        hl_close, by simp⟩)
      (fun τ h => ⟨h.1, h.2.2⟩)
  exact (HT.seq hO1 h1 h2).weaken (by omega)

/-! ### The logistic values -/

/-- The logistic value of `(j, k) = (50, 51)` into `58`, its index `j m + k` into `60`. -/
def alBody : HS 96 24 :=
  .seq (.get 56 6 (.v 50)) (.seq (.get 57 6 (.v 51)) (.seq (.op 58 .mul (.v 56) (.v 57))
    (.seq (.op 59 .mul (.v 42) (.v 42)) (.seq (.op 59 .add (.v 59) (.v 58)) (.seq (.op 58 .mul (.v 41) (.v 58))
      (.seq (.op 58 .div (.v 58) (.v 59)) (.seq (.op 60 .mul (.v 50) (.v 0)) (.op 60 .add (.v 60) (.v 51)))))))))

/-- **The logistic values**: `a_{jk}` into array `7` at `j m + k`. -/
def alP : HS 96 24 := .loop 50 (.v 0) (.loop 51 (.v 0) (.seq alBody (.put 7 (.v 60) (.v 58))))

/-- The logistic value from natural weights. -/
def aLN (P bW : ℕ) (w : ℕ → ℕ) (j k : ℕ) : ℕ := 2 ^ P * (w j * w k) / (bW ^ 2 + w j * w k)

/-- The state the logistic values are computed from. -/
def AlIn (m P bW : ℕ) (w : ℕ → ℕ) (τ : St 96 24) : Prop :=
  τ.s 0 = m ∧ τ.s 41 = 2 ^ P ∧ τ.s 42 = bW ∧ ∀ i < m, τ.A 6 i = w i

theorem aLN_le (P bW : ℕ) (w : ℕ → ℕ) (j k : ℕ) : aLN P bW w j k ≤ 2 ^ P * (w j * w k) := Nat.div_le_self _ _


theorem alBody_HT (hO1 : 1 ≤ O) {m P bW E : ℕ} {w : ℕ → ℕ} (hw : ∀ i < m, w i ≤ E) (hbW : bW ≤ E) (hb1 : 1 ≤ bW)
    (hB : 2 ^ P * (E * E) + 2 * (E * E) + m * m < O) (hmL : m ≤ L) {j k : ℕ} (hj : j < m) (hk : k < m) :
    HT O L (fun τ => AlIn m P bW w τ ∧ τ.s 50 = j ∧ τ.s 51 = k) alBody
      (fun τ => AlIn m P bW w τ ∧ τ.s 50 = j ∧ τ.s 58 = aLN P bW w j k ∧ τ.s 60 = j * m + k) (840 + 24 * L) := by
  refine HT.of_wp hO1 fun σ hg ⟨⟨h0, h41, h42, h6⟩, h50, h51⟩ => ⟨?_, by simp [alBody]; omega⟩
  unfold alBody AlIn
  hl_wp
  rw [h50, h51]
  simp only [Int.toNat_natCast, h6 j hj, h6 k hk, h41, h42, h0]
  have hwj := hw j hj
  have hwk := hw k hk
  have e1 : w j * w k ≤ E * E := Nat.mul_le_mul hwj hwk
  have e2 : bW * bW ≤ E * E := Nat.mul_le_mul hbW hbW
  have e3 : 2 ^ P * (w j * w k) ≤ 2 ^ P * (E * E) := Nat.mul_le_mul_left _ e1
  have e4 : j * m + k < m * m := by nlinarith
  have e5 : aLN P bW w j k ≤ 2 ^ P * (E * E) := (aLN_le P bW w j k).trans e3
  have e6 : 0 < bW * bW + w j * w k := by positivity
  have e7 : (2 ^ P * ((w j : ℤ) * w k) / (bW * bW + w j * w k)) = (aLN P bW w j k : ℤ) := by
    rw [aLN, Int.natCast_ediv]; push_cast; ring
  have e8 : j * m ≤ m * m := Nat.mul_le_mul_right _ hj.le
  rw [e7]
  have hL' : (j : ℤ) < L ∧ (k : ℤ) < L := ⟨by exact_mod_cast (show j < L by omega), by exact_mod_cast (show k < L by omega)⟩
  refine ⟨by positivity, hL'.1, by positivity, hL'.2, by hl_abs, by hl_abs, by hl_abs, by hl_abs, by hl_abs,
    by exact_mod_cast e6, by hl_abs, by hl_abs, ?_⟩
  simp only [setS_s_apply, setS_A]
  refine ⟨⟨by simpa using h0, by simpa using h41, by simpa using h42, fun i hi => h6 i hi⟩, by simpa using h50,
    by simp, by simp⟩

/-- The operation count of the logistic values. -/
def alS (m L : ℕ) : ℕ := 20 + m * (20 + m * (840 + 24 * L + 160 + 12 * L + 12) + 12)

/-- **The logistic values as a triple.** -/
theorem alP_HT (hO1 : 1 ≤ O) {m P bW E : ℕ} {w : ℕ → ℕ} (hw : ∀ i < m, w i ≤ E) (hbW : bW ≤ E) (hb1 : 1 ≤ bW)
    (hB : 2 ^ P * (E * E) + 2 * (E * E) + m * m < O) (hmL : m * m ≤ L) :
    HT O L (AlIn m P bW w) alP
      (fun τ => AlIn m P bW w τ ∧ ∀ j < m, ∀ k < m, τ.A 7 (j * m + k) = aLN P bW w j k) (alS m L) := by
  have hmL' : m ≤ L := le_trans (Nat.le_mul_self m) hmL
  have hmm : m ≤ m * m := Nat.le_mul_self m
  refine tab2_HT hO1 50 51 0 0 58 60 7 alBody m m (840 + 24 * L) (fun j k => (aLN P bW w j k : ℤ)) (AlIn m P bW w)
    (by decide) (by decide) (by decide) (fun τ h => h.1) (fun τ h => h.1) (by omega) (by omega) hmL (by omega)
    (fun j hj k hk => by
      have e1 : w j * w k ≤ E * E := Nat.mul_le_mul (hw j hj) (hw k hk)
      have : aLN P bW w j k ≤ 2 ^ P * (E * E) := (aLN_le P bW w j k).trans (Nat.mul_le_mul_left _ e1)
      exact abs_nat_lt' (by omega))
    (by decide) (by decide) (by decide)
    (fun τ v ⟨h0, h41, h42, h6⟩ => ⟨by simpa [setS_s_apply] using h0, by simpa [setS_s_apply] using h41,
      by simpa [setS_s_apply] using h42, fun i hi => h6 i hi⟩)
    (fun τ v ⟨h0, h41, h42, h6⟩ => ⟨by simpa [setS_s_apply] using h0, by simpa [setS_s_apply] using h41,
      by simpa [setS_s_apply] using h42, fun i hi => h6 i hi⟩)
    (fun τ i v _ ⟨h0, h41, h42, h6⟩ => ⟨h0, h41, h42, fun i' hi' => by simp [setA_A, h6 i' hi']⟩)
    (fun j hj k hk => alBody_HT hO1 hw hbW hb1 hB hmL' hj hk)

end HL

end RM

end RegularSampling
