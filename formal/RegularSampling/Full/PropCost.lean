/-
  The proposal machine's cost constant is `(b + 1)^53` times a polynomial in `n`.

  `sarbfRS_impl` takes the proposal's implementation as a family over the ambient bit bound `b`, with constant
  `K_q (b + 1)^{c_q}`. Every `b`-dependent atom of `Kprop` (`opc`, `detK`, `Kcond`, `KR`, and the coin constants
  `KaC`, `KaU`) is at most a `b`-free value times `(b + 1)^53` (`opc_scale`), so `Kprop ≤ KPqN (b + 1)^53`
  (`Kprop_le`), and `KPqN` is polynomial in `n` (`KPqN_poly`).
-/
import RegularSampling.Full.PropMain
import RegularSampling.Full.FBCostPoly

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-! ### Atoms -/

theorem opc_maxb (k b X : ℕ) : opc k (max b X) ≤ opc k 0 * (X + 1) ^ 53 * (b + 1) ^ 53 := by
  have h2 : max b X + 1 ≤ (X + 1) * (b + 1) := by
    rcases le_total b X with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  calc opc k (max b X) ≤ opc k 0 * (max b X + 1) ^ 53 := opc_scale k _
    _ ≤ opc k 0 * ((X + 1) * (b + 1)) ^ 53 := by gcongr
    _ = _ := by rw [mul_pow, mul_assoc]

def detB (k S W C nn : ℕ) : ℕ := S * (opc k 0 * (nn * (W + C + 1) + W + 2) ^ 53)

theorem detK_b (k b S W C nn : ℕ) : detK k b S W C nn ≤ detB k S W C nn * (b + 1) ^ 53 := by
  unfold detK detB
  have h := opc_maxb k b (max 1 (nn * (W + C + 1) + W))
  have h1 : max 1 (nn * (W + C + 1) + W) + 1 ≤ nn * (W + C + 1) + W + 2 := by omega
  have h2 : opc k (max b (max 1 (nn * (W + C + 1) + W))) ≤ opc k 0 * (nn * (W + C + 1) + W + 2) ^ 53 * (b + 1) ^ 53 :=
    h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)))
  rw [mul_assoc S]; exact Nat.mul_le_mul_left _ h2

def condB (k : ℕ) {a : ℕ} (c : RM.LE a) (W : ℕ) : ℕ :=
  (c.steps + 2 + 2) * (opc k 0 * (max W (c.nn * (W + 5 + 1)) + 2) ^ 53)

theorem Kcond_b (k b : ℕ) {a : ℕ} (c : RM.LE a) (W : ℕ) : Kcond k b c W ≤ condB k c W * (b + 1) ^ 53 := by
  unfold Kcond condB
  have h := opc_maxb k b (max 1 (max W (c.nn * (W + 5 + 1))))
  have h1 : max 1 (max W (c.nn * (W + 5 + 1))) + 1 ≤ max W (c.nn * (W + 5 + 1)) + 2 := by omega
  have h2 : opc k (max b (max 1 (max W (c.nn * (W + 5 + 1))))) ≤
      opc k 0 * (max W (c.nn * (W + 5 + 1)) + 2) ^ 53 * (b + 1) ^ 53 :=
    h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)))
  rw [mul_assoc (c.steps + 2 + 2)]; exact Nat.mul_le_mul_left _ h2

theorem KR_b (k b X : ℕ) : KR k (max b X) ≤ KR k X * (b + 1) ^ 53 := by
  unfold KR
  have h2 : max b X + 1 ≤ (X + 1) * (b + 1) := by
    rcases le_total b X with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have h3 : (max b X + 1) ^ 53 ≤ (X + 1) ^ 53 * (b + 1) ^ 53 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left h2 _
  rw [mul_assoc _ ((X + 1) ^ 53)]; exact Nat.mul_le_mul_left _ h3

theorem KaC_b (kk b c₀ n : ℕ) : KaC kk b c₀ n = KaC kk 0 c₀ n * (b + 1) ^ 53 := by
  unfold KaC
  rw [show (b + 1) * (NnC c₀ + 1) * (CcC c₀ + 3) * 2 ^ 24 = (b + 1) * ((NnC c₀ + 1) * (CcC c₀ + 3) * 2 ^ 24) by ring,
    show (0 + 1) * (NnC c₀ + 1) * (CcC c₀ + 3) * 2 ^ 24 = (NnC c₀ + 1) * (CcC c₀ + 3) * 2 ^ 24 by ring, mul_pow]
  generalize (b + 1) ^ 53 = B
  generalize ((NnC c₀ + 1) * (CcC c₀ + 3) * 2 ^ 24) ^ 53 = Y
  generalize (n + c₀ + 8) ^ 224 = Z
  ring

theorem KaU_b (kk b n : ℕ) : KaU kk b n = KaU kk 0 n * (b + 1) ^ 53 := by
  unfold KaU
  rw [show (b + 1) * (NnU + 1) * (CcU + 3) * 4 = (b + 1) * ((NnU + 1) * (CcU + 3) * 4) by ring,
    show (0 + 1) * (NnU + 1) * (CcU + 3) * 4 = (NnU + 1) * (CcU + 3) * 4 by ring, mul_pow]
  generalize (b + 1) ^ 53 = B
  generalize ((NnU + 1) * (CcU + 3) * 4) ^ 53 = Y
  generalize (n * n + n + 8) ^ 54 = Z
  ring

/-- A natural bound for the geometric-polynomial sum of the coin's constant. -/
def TE (e : ℕ) : ℕ := Classical.choose (ENNReal.exists_nat_gt (tsum_half_pow_ne_top e))

theorem tsum_le_TE (e : ℕ) : ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j * (((j + 1 : ℕ) : ℝ≥0∞) ^ e) ≤ (TE e : ℝ≥0∞) :=
  (Classical.choose_spec (ENNReal.exists_nat_gt (tsum_half_pow_ne_top e))).le

/-! ### The constant, `b`-free -/

def opB (k X : ℕ) : ℕ := opc k 0 * (X + 1) ^ 53

def KOB (k m : ℕ) : ℕ := 210 * 17 ^ 53 * KR k m

def KApB (k A m : ℕ) : ℕ := 2 * (A + 2 * KOB k m + 2 * opB k (max m 2)) + 40 * opB k (max m 12)

theorem KAp_le {Ka : ℝ≥0∞} {A k b m : ℕ} (hKa : Ka ≤ ((A * (b + 1) ^ 53 : ℕ) : ℝ≥0∞)) :
    KAp Ka k b m ≤ ((KApB k A m * (b + 1) ^ 53 : ℕ) : ℝ≥0∞) := by
  unfold KAp
  have h1 : KO k b m ≤ KOB k m * (b + 1) ^ 53 := by
    unfold KO KOB; rw [mul_assoc (210 * 17 ^ 53)]; exact Nat.mul_le_mul_left _ (KR_b k b m)
  have h2 : opc k (max (max b m) 2) ≤ opB k (max m 2) * (b + 1) ^ 53 := by
    rw [max_assoc]; exact opc_maxb k b (max m 2)
  have h3 : opc k (max (max b m) 12) ≤ opB k (max m 12) * (b + 1) ^ 53 := by
    rw [max_assoc]; exact opc_maxb k b (max m 12)
  generalize (b + 1) ^ 53 = B at hKa h1 h2 h3 ⊢
  calc 2 * (Ka + 2 * (KO k b m : ℝ≥0∞) + ((2 * opc k (max (max b m) 2) : ℕ) : ℝ≥0∞)) +
        ((40 * opc k (max (max b m) 12) : ℕ) : ℝ≥0∞)
      ≤ 2 * (((A * B : ℕ) : ℝ≥0∞) + 2 * ((KOB k m * B : ℕ) : ℝ≥0∞) + ((2 * (opB k (max m 2) * B) : ℕ) : ℝ≥0∞)) +
        ((40 * (opB k (max m 12) * B) : ℕ) : ℝ≥0∞) := by
        gcongr
        all_goals first | exact_mod_cast h1 | exact_mod_cast h2 | exact_mod_cast h3
    _ = ((KApB k A m * B : ℕ) : ℝ≥0∞) := by unfold KApB; push_cast; ring

def KcbStepB (kk A W Sa C e : ℕ) (addS : LS (7 + 64)) : ℕ :=
  KApB kk A W * (8 * TE e + 1) + detB kk (Sa + 30) W C (updL addS).nnm + detB kk 12 W C advL.nnm + condB kk needE W

theorem KcbStep_le {Ka : ℝ≥0∞} {A kk b W Sa C e : ℕ} {addS : LS (7 + 64)}
    (hKa : Ka ≤ ((A * (b + 1) ^ 53 : ℕ) : ℝ≥0∞)) :
    KcbStep Ka kk b W Sa C e addS ≤ ((KcbStepB kk A W Sa C e addS * (b + 1) ^ 53 : ℕ) : ℝ≥0∞) := by
  unfold KcbStep
  have h0 := KAp_le (k := kk) (m := W) hKa
  have h1 := detK_b kk b (Sa + 30) W C (updL addS).nnm
  have h2 := detK_b kk b 12 W C advL.nnm
  have h3 := Kcond_b kk b needE W
  have hT := tsum_le_TE e
  generalize (b + 1) ^ 53 = B at h0 h1 h2 h3 ⊢
  generalize ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j * (((j + 1 : ℕ) : ℝ≥0∞) ^ e) = T at hT ⊢
  calc KAp Ka kk b W * (8 * T + 1) + (detK kk b (Sa + 30) W C (updL addS).nnm : ℝ≥0∞) +
        (detK kk b 12 W C advL.nnm : ℝ≥0∞) + (Kcond kk b needE W : ℝ≥0∞)
      ≤ ((KApB kk A W * B : ℕ) : ℝ≥0∞) * (8 * (TE e : ℝ≥0∞) + 1) +
        ((detB kk (Sa + 30) W C (updL addS).nnm * B : ℕ) : ℝ≥0∞) + ((detB kk 12 W C advL.nnm * B : ℕ) : ℝ≥0∞) +
        ((condB kk needE W * B : ℕ) : ℝ≥0∞) := by
        gcongr
        all_goals first | exact_mod_cast h1 | exact_mod_cast h2 | exact_mod_cast h3
    _ = ((KcbStepB kk A W Sa C e addS * B : ℕ) : ℝ≥0∞) := by unfold KcbStepB; push_cast; ring

def KcbLoopB (kk A W Sa C e : ℕ) (addS : LS (7 + 64)) : ℕ :=
  2 * (KcbStepB kk A W Sa C e addS + condB kk (RM.LE.var (PR 8)) W + condB kk (RM.LE.var (PR 8)) W +
    condB kk (RM.LE.var (PR 8)) W) + condB kk (RM.LE.var (PR 8)) W

theorem KcbLoop_le {Ka : ℝ≥0∞} {A kk b W Sa C e : ℕ} {addS : LS (7 + 64)}
    (hKa : Ka ≤ ((A * (b + 1) ^ 53 : ℕ) : ℝ≥0∞)) :
    KcbLoop Ka kk b W Sa C e addS ≤ ((KcbLoopB kk A W Sa C e addS * (b + 1) ^ 53 : ℕ) : ℝ≥0∞) := by
  unfold KcbLoop
  have h0 := KcbStep_le (kk := kk) (W := W) (Sa := Sa) (C := C) (e := e) (addS := addS) hKa
  have h1 := Kcond_b kk b (RM.LE.var (PR 8)) W
  generalize (b + 1) ^ 53 = B at h0 h1 ⊢
  calc 2 * (KcbStep Ka kk b W Sa C e addS + (Kcond kk b (RM.LE.var (PR 8)) W : ℝ≥0∞) +
        (Kcond kk b (RM.LE.var (PR 8)) W : ℝ≥0∞) + (Kcond kk b (RM.LE.var (PR 8)) W : ℝ≥0∞)) +
        (Kcond kk b (RM.LE.var (PR 8)) W : ℝ≥0∞)
      ≤ 2 * (((KcbStepB kk A W Sa C e addS * B : ℕ) : ℝ≥0∞) + ((condB kk (RM.LE.var (PR 8)) W * B : ℕ) : ℝ≥0∞) +
        ((condB kk (RM.LE.var (PR 8)) W * B : ℕ) : ℝ≥0∞) + ((condB kk (RM.LE.var (PR 8)) W * B : ℕ) : ℝ≥0∞)) +
        ((condB kk (RM.LE.var (PR 8)) W * B : ℕ) : ℝ≥0∞) := by
        gcongr
    _ = ((KcbLoopB kk A W Sa C e addS * B : ℕ) : ℝ≥0∞) := by unfold KcbLoopB; push_cast; ring

def KbrWB (kk c₀ n e : ℕ) : ℕ :=
  KcbLoopB kk (KaC kk 0 c₀ n) (WA n) (SA n) CA e addLS + detB kk (Spre n) (WPr n) Cpre pre.nnm

def KbrUB (kk n e : ℕ) : ℕ :=
  KcbLoopB kk (KaU kk 0 n) (WA n) (SA n) CA e addLS * (KcbE e * (n + 1) * 2 ^ (e + 1) + 1) +
    detB kk (Spre n) (WPr n) Cpre pre.nnm

def KmixB (kk c₀ n e : ℕ) : ℕ := KbrWB kk c₀ n e + KbrUB kk n e + condB kk (RM.LE.var (PR 16)) (WPr n)

/-- **The proposal's constant without `b`.** -/
def KPqN (kk c₀ e n : ℕ) : ℕ :=
  24 * KR kk (WPr n) * (4 * 6 ^ e + 1) + (KmixB kk c₀ n e + detB kk 9 (WPr n) Cpre fin.nnm) +
    detB kk 6 (WPr n) Cpre bset.nnm

theorem Kprop_le (kk b c₀ n e : ℕ) : Kprop kk b c₀ n e ≤ ((KPqN kk c₀ e n * (b + 1) ^ 53 : ℕ) : ℝ≥0∞) := by
  have hC : (KaC kk b c₀ n : ℝ≥0∞) ≤ ((KaC kk 0 c₀ n * (b + 1) ^ 53 : ℕ) : ℝ≥0∞) := by rw [KaC_b]
  have hU : (KaU kk b n : ℝ≥0∞) ≤ ((KaU kk 0 n * (b + 1) ^ 53 : ℕ) : ℝ≥0∞) := by rw [KaU_b]
  have lW := KcbLoop_le (kk := kk) (W := WA n) (Sa := SA n) (C := CA) (e := e) (addS := addLS) hC
  have lU := KcbLoop_le (kk := kk) (W := WA n) (Sa := SA n) (C := CA) (e := e) (addS := addLS) hU
  have p1 := detK_b kk b (Spre n) (WPr n) Cpre pre.nnm
  have p2 := detK_b kk b 9 (WPr n) Cpre fin.nnm
  have p3 := detK_b kk b 6 (WPr n) Cpre bset.nnm
  have p4 := Kcond_b kk b (RM.LE.var (PR 16)) (WPr n)
  have p5 := KR_b kk b (WPr n)
  unfold Kprop Kbern Kmix KbrW KbrU Kpre
  generalize (b + 1) ^ 53 = B at lW lU p1 p2 p3 p4 p5 ⊢
  calc 24 * (KR kk (max b (WPr n)) : ℝ≥0∞) * (4 * ((6 : ℕ) : ℝ≥0∞) ^ e + 1) +
        (KcbLoop (KaC kk b c₀ n : ℝ≥0∞) kk b (WA n) (SA n) CA e addLS +
            (detK kk b (Spre n) (WPr n) Cpre pre.nnm : ℝ≥0∞) +
          (KcbLoop (KaU kk b n : ℝ≥0∞) kk b (WA n) (SA n) CA e addLS *
              (((KcbE e * (n + 1) * 2 ^ (e + 1) : ℕ) : ℝ≥0∞) + 1) +
            (detK kk b (Spre n) (WPr n) Cpre pre.nnm : ℝ≥0∞)) +
          (Kcond kk b (RM.LE.var (PR 16)) (WPr n) : ℝ≥0∞) + (detK kk b 9 (WPr n) Cpre fin.nnm : ℝ≥0∞)) +
        (detK kk b 6 (WPr n) Cpre bset.nnm : ℝ≥0∞)
      ≤ 24 * ((KR kk (WPr n) * B : ℕ) : ℝ≥0∞) * (4 * ((6 : ℕ) : ℝ≥0∞) ^ e + 1) +
        (((KcbLoopB kk (KaC kk 0 c₀ n) (WA n) (SA n) CA e addLS * B : ℕ) : ℝ≥0∞) +
            ((detB kk (Spre n) (WPr n) Cpre pre.nnm * B : ℕ) : ℝ≥0∞) +
          (((KcbLoopB kk (KaU kk 0 n) (WA n) (SA n) CA e addLS * B : ℕ) : ℝ≥0∞) *
              (((KcbE e * (n + 1) * 2 ^ (e + 1) : ℕ) : ℝ≥0∞) + 1) +
            ((detB kk (Spre n) (WPr n) Cpre pre.nnm * B : ℕ) : ℝ≥0∞)) +
          ((condB kk (RM.LE.var (PR 16)) (WPr n) * B : ℕ) : ℝ≥0∞) +
          ((detB kk 9 (WPr n) Cpre fin.nnm * B : ℕ) : ℝ≥0∞)) +
        ((detB kk 6 (WPr n) Cpre bset.nnm * B : ℕ) : ℝ≥0∞) := by
        gcongr
        all_goals first | exact_mod_cast p5 | exact_mod_cast p1 | exact_mod_cast p4 | exact_mod_cast p2 |
          exact_mod_cast p3
    _ = ((KPqN kk c₀ e n * B : ℕ) : ℝ≥0∞) := by
        unfold KPqN KmixB KbrWB KbrUB; push_cast; ring

/-! ### Polynomial in `n` -/

theorem size_VB_pow (κ L : ℕ) : Nat.size (HL.VB (2 ^ κ) L) = (κ + 2) * (L + 1) + 1 := by
  unfold HL.VB
  rw [show 4 * 2 ^ κ = 2 ^ (κ + 2) by rw [pow_add]; ring, ← pow_mul, Nat.size_pow]

/-- **The proposal's `b`-free constant is polynomial in `n`.** -/
theorem KPqN_poly (kk c₀ e : ℕ) : PolyBdN (KPqN kk c₀ e) := by
  show PolyBdN (fun n => KPqN kk c₀ e n)
  simp only [KPqN, KmixB, KbrWB, KbrUB, KcbLoopB, KcbStepB, KApB, KOB, opB, detB, condB, KR, WPr, WA, SA, Spre, Sset,
    SL, κA, HL.addS, HL.parseS, KaC, KaU, size_VB_pow]
  pbtac

end

end FullParams

end RegularSampling
