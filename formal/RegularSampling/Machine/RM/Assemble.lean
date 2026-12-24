/-
  M5, layer M: assembling a coin machine around a value-stack program.

  The raw input `x` sits in register 0 as plain bits. The input phase (level 0, then one symbol-stack move) turns it
  into the value-stack state `[bits x]`, where `bits x = Nat.bits (bitsVal x)` is `x` without its trailing zeros. After
  the VM program, the output phase moves the bits of the top item into register 2 as plain bits, so the machine's
  output (register 2) holds the top item. `wrap_law` and `wrap_cost` give the law and the cost of the whole program in
  terms of the VM program's abstract law and cost.
-/
import RegularSampling.Machine.RM.VMBase
import RegularSampling.Machine.RM.LawCost
import RegularSampling.Machine.Realize

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-! ### Ranked loops with a non-increasing budget -/

section Budget

variable {σ : Type} {r : ℕ} {abs : List (Col r) → σ} {Inv : List (Col r) → Prop}

/-- **Loops with a budget**: if each test and each body costs at most `c (B a)` for a budget `B` that does not grow
along the body, a loop of rank `rank` costs at most `(2 rank + 1) c (B a)`. -/
theorem DetA.loop_budget (tst : σ → Bool) (κ : σ → ℕ) (impl : TestImpl abs Inv tst κ) {A : ACode abs Inv}
    {F : σ → σ} {K : σ → ℝ≥0∞} (h : DetA A F K) (rank : σ → ℕ) (hrank : ∀ a, tst a = true → rank (F a) < rank a)
    (B : σ → ℕ) (hB : ∀ a, tst a = true → B (F a) ≤ B a) (c : ℕ → ℕ) (hc : Monotone c)
    (hκ : ∀ a, κ a ≤ c (B a)) (hK : ∀ a, tst a = true → K a ≤ c (B a)) :
    DetA (.loop tst κ impl A) (loopFin tst F rank hrank)
      fun a => (((2 * rank a + 1) * c (B a) : ℕ) : ℝ≥0∞) := by
  refine DetA.loop tst κ impl h rank hrank _ (fun a => loopFin_eq tst F rank hrank a) _ (fun a => ?_)
  by_cases ht : tst a = true
  · rw [if_pos ht]
    have h1 := hrank a ht
    have h2 := hc (hB a ht)
    have h3 := hκ a
    have key : κ a + c (B a) + (2 * rank (F a) + 1) * c (B (F a)) ≤ (2 * rank a + 1) * c (B a) := by
      have : (2 * rank (F a) + 1) * c (B (F a)) ≤ (2 * rank a - 1) * c (B a) := Nat.mul_le_mul (by omega) h2
      have e : (2 * rank a + 1) * c (B a) = (2 * rank a - 1) * c (B a) + 2 * c (B a) := by
        rw [← add_mul]; congr 1; omega
      omega
    calc (κ a : ℝ≥0∞) + (K a + (((2 * rank (F a) + 1) * c (B (F a)) : ℕ) : ℝ≥0∞))
        ≤ (κ a : ℝ≥0∞) + ((c (B a) : ℝ≥0∞) + (((2 * rank (F a) + 1) * c (B (F a)) : ℕ) : ℝ≥0∞)) := by
          gcongr; exact hK a ht
      _ = ((κ a + c (B a) + (2 * rank (F a) + 1) * c (B (F a)) : ℕ) : ℝ≥0∞) := by push_cast; ring
      _ ≤ _ := by exact_mod_cast key
  · rw [if_neg ht, add_zero]
    have := hκ a
    have : κ a ≤ (2 * rank a + 1) * c (B a) := this.trans (by nlinarith)
    exact_mod_cast this

end Budget

/-! ### Level-0 helpers -/

/-- The total bit length of a register file. -/
def sumSize {r : ℕ} (v : Regs r) : ℕ := ∑ i, Nat.size (v i)

theorem wd_le_sumSize {r : ℕ} (v : Regs r) : wd v ≤ sumSize v :=
  Finset.sup_le fun i _ => Finset.single_le_sum (f := fun i => Nat.size (v i)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

theorem sumSize_update {r : ℕ} (v : Regs r) (k : Fin r) (x : ℕ) :
    sumSize (Function.update v k x) + Nat.size (v k) = sumSize v + Nat.size x := by
  unfold sumSize
  have e : (fun j => Nat.size (Function.update v k x j)) = Function.update (fun j => Nat.size (v j)) k (Nat.size x) := by
    funext j; by_cases h : j = k
    · subst h; simp
    · simp [h]
  rw [e, Finset.sum_update_of_mem (Finset.mem_univ k), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ (fun j => Nat.size (v j)) (Finset.mem_univ k)]
  ring

theorem wd_update_le' {r : ℕ} (v : Regs r) (k : Fin r) (x : ℕ) (W : ℕ) (hv : wd v ≤ W) (hx : Nat.size x ≤ W) :
    wd (Function.update v k x) ≤ W :=
  (wd_update_le v k x).trans (max_le hv hx)

theorem size_double_add_le (x : ℕ) (b : ℕ) (hb : b < 2) : Nat.size (2 * x + b) ≤ Nat.size x + 1 :=
  size_le_succ x b hb

theorem size_quarter_lt {x : ℕ} (hx : 0 < x) : Nat.size (x / 4) < Nat.size x := by
  have h1 : x / 4 ≤ x / 2 := Nat.div_le_div_left (by norm_num) (by norm_num)
  exact lt_of_le_of_lt (Nat.size_le_size h1) (size_half_lt hx)

theorem skW_le_sq (W : ℕ) : skW W ≤ 17 * (W + 1) ^ 2 := by
  unfold skW; nlinarith

theorem sumSize_upd_le {r : ℕ} (v : Regs r) (k : Fin r) (x j : ℕ) (h : Nat.size x ≤ Nat.size (v k) + j) :
    sumSize (Function.update v k x) ≤ sumSize v + j := by
  have := sumSize_update v k x; omega

theorem stepK_le_sum {r : ℕ} {u : Regs r} {W : ℕ} (h : sumSize u ≤ W) : stepK u ≤ skW W :=
  stepK_le ((wd_le_sumSize u).trans h)

theorem testK_le_sum {r : ℕ} {u : Regs r} {W : ℕ} (h : sumSize u ≤ W) : testK u ≤ skW W :=
  testK_le ((wd_le_sumSize u).trans h)

/-! ### The input loop (level 0) -/

/-- The input loop body: push the low bit of `R₀` onto stack 1 as a bit symbol (`R₁ := 4 R₁ + 2 + bit`), then halve
`R₀`. -/
def inBody : A0 8 :=
  .seq (.ite _ _ (oddT 0) (.seq (shlA 1 true) (shlA 1 true)) (.seq (shlA 1 true) (shlA 1 false))) (shrA 0)

/-- The effect of the input loop body. -/
def inF (v : Regs 8) : Regs 8 := Function.update (Function.update v 1 (4 * v 1 + 2 + v 0 % 2)) 0 (v 0 / 2)

theorem inBody_det : DetA inBody inF fun v => ((4 * skW (sumSize v + 2) : ℕ) : ℝ≥0∞) := by
  have h1 := (DetA.op _ stepK (shlI (r := 8) 1 true)).seq (DetA.op _ stepK (shlI 1 true))
  have h2 := (DetA.op _ stepK (shlI (r := 8) 1 true)).seq (DetA.op _ stepK (shlI 1 false))
  have h := (DetA.ite _ testK (oddT (r := 8) 0) h1 h2).seq (DetA.op _ stepK (shrI 0))
  refine h.congr (fun v => ?_) (fun v => ?_)
  · funext i
    by_cases hodd : v 0 % 2 = 1
    · simp only [hodd, decide_true, if_true, inF, Bool.toNat_true]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · by_cases hi1 : i = 1
        · subst hi1; simp; ring
        · simp [Function.update_of_ne hi0, Function.update_of_ne hi1]
    · have h0 : v 0 % 2 = 0 := by omega
      simp only [hodd, decide_false, Bool.false_eq_true, if_false, inF, Bool.toNat_true, Bool.toNat_false]
      rw [h0]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · by_cases hi1 : i = 1
        · subst hi1; simp; ring
        · simp [Function.update_of_ne hi0, Function.update_of_ne hi1]
  · set W := sumSize v + 2
    have e0 : testK v ≤ skW W := testK_le_sum (show sumSize v ≤ W by omega)
    have e1 : stepK v ≤ skW W := stepK_le_sum (show sumSize v ≤ W by omega)
    have s1 : ∀ b : Bool, sumSize (Function.update v 1 (2 * v 1 + b.toNat)) ≤ sumSize v + 1 := fun b =>
      sumSize_upd_le _ _ _ _ (size_le_succ _ _ (Bool.toNat_lt b))
    have s2 : ∀ b b' : Bool, sumSize (Function.update (Function.update v 1 (2 * v 1 + b.toNat)) 1
        (2 * Function.update v 1 (2 * v 1 + b.toNat) 1 + b'.toNat)) ≤ sumSize v + 2 := fun b b' =>
      (sumSize_upd_le _ _ _ _ (size_le_succ _ _ (Bool.toNat_lt b'))).trans (by have := s1 b; omega)
    have key : ∀ b b' : Bool, testK v + (stepK v + stepK (Function.update v 1 (2 * v 1 + b.toNat)))
        + stepK (Function.update (Function.update v 1 (2 * v 1 + b.toNat)) 1
        (2 * Function.update v 1 (2 * v 1 + b.toNat) 1 + b'.toNat)) ≤ 4 * skW W := by
      intro b b'
      have e2 := stepK_le_sum ((s1 b).trans (show sumSize v + 1 ≤ W by omega))
      have e3 := stepK_le_sum ((s2 b b').trans (show sumSize v + 2 ≤ W by omega))
      omega
    by_cases hodd : v 0 % 2 = 1
    · simp only [hodd, decide_true, if_true]; exact_mod_cast key true true
    · simp only [hodd, decide_false, Bool.false_eq_true, if_false]; exact_mod_cast key true false

/-- The input loop: while `R₀ ≠ 0`, run the body. -/
def inLoop : A0 8 := .loop (fun v => !decide (v 0 = 0)) testK (zeroT 0).not inBody

theorem inRank (v : Regs 8) (h : (!decide (v 0 = 0)) = true) : Nat.size (inF v 0) < Nat.size (v 0) := by
  have h0 : 0 < v 0 := by simp at h; omega
  simp only [inF, Function.update_self]
  exact size_half_lt h0

/-- The input-loop budget: the total bit length, plus the bit length of `R₀`. -/
def inB (v : Regs 8) : ℕ := sumSize v + Nat.size (v 0)

theorem inB_le (v : Regs 8) (h : (!decide (v 0 = 0)) = true) : inB (inF v) ≤ inB v := by
  have h0 : 0 < v 0 := by simp at h; omega
  have hr := size_half_lt h0
  have e1 : Nat.size (4 * v 1 + 2 + v 0 % 2) ≤ Nat.size (v 1) + 2 := by
    have := size_le_succ (2 * v 1 + 1) (v 0 % 2) (Nat.mod_lt _ (by norm_num))
    have := size_le_succ (v 1) 1 (by norm_num)
    have e : 4 * v 1 + 2 + v 0 % 2 = 2 * (2 * v 1 + 1) + v 0 % 2 := by ring
    rw [e]; omega
  have s1 := sumSize_upd_le v 1 _ 2 e1
  have s2 := sumSize_update (Function.update v 1 (4 * v 1 + 2 + v 0 % 2)) 0 (v 0 / 2)
  rw [Function.update_of_ne (by decide : (0 : Fin 8) ≠ 1)] at s2
  unfold inB inF
  rw [Function.update_self]
  omega

theorem inLoop_det : DetA inLoop (loopFin _ inF (fun v => Nat.size (v 0)) inRank)
    fun v => (((2 * Nat.size (v 0) + 1) * (4 * skW (inB v + 2)) : ℕ) : ℝ≥0∞) := by
  refine DetA.loop_budget _ testK (zeroT 0).not inBody_det (fun v => Nat.size (v 0)) inRank inB inB_le
    (fun B => 4 * skW (B + 2)) (fun a b hab => by have := skW_mono (show a + 2 ≤ b + 2 by omega); dsimp only; omega)
    (fun v => ?_) (fun v _ => ?_)
  · have := testK_le_sum (show sumSize v ≤ inB v + 2 by unfold inB; omega)
    omega
  · have := skW_mono (show sumSize v + 2 ≤ inB v + 2 by unfold inB; omega)
    exact_mod_cast (show 4 * skW (sumSize v + 2) ≤ 4 * skW (inB v + 2) by omega)

/-- The binary digits of a positive number, least significant first. -/
theorem bits_of_ne {N : ℕ} (hN : N ≠ 0) : Nat.bits N = decide (N % 2 = 1) :: Nat.bits (N / 2) := by
  have e : N = Nat.bit (decide (N % 2 = 1)) (N / 2) := by
    rw [Nat.bit_val]
    rcases Nat.mod_two_eq_zero_or_one N with h | h <;> simp [h] <;> omega
  conv_lhs => rw [e]
  refine Nat.bits_append_bit _ _ (fun h => ?_)
  have : N = 1 := by omega
  subst this; rfl

theorem code_ofBool (b : Bool) : (Sym.ofBool b).code = 2 + b.toNat := by cases b <;> rfl

/-- **The input loop's result**: the binary digits of `R₀` are pushed onto stack 1, most significant on top. -/
theorem inLoop_fin : ∀ (N : ℕ) (v : Regs 8) (l : List Sym), v 0 = N → v 1 = symEnc l →
    loopFin _ inF (fun v => Nat.size (v 0)) inRank v =
      Function.update (Function.update v 1 (symEnc (((Nat.bits N).reverse.map Sym.ofBool) ++ l))) 0 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro v l h0 h1
    rw [loopFin_eq]
    by_cases hN : N = 0
    · subst hN
      rw [if_neg (by simp [h0])]
      funext i
      by_cases hi0 : i = 0
      · subst hi0; simp [h0]
      · by_cases hi1 : i = 1
        · subst hi1; simp [h1]
        · simp [Function.update_of_ne hi0, Function.update_of_ne hi1]
    · rw [if_pos (by simp [h0, hN])]
      have e0 : inF v 0 = N / 2 := by simp [inF, h0]
      have e1 : inF v 1 = symEnc (Sym.ofBool (decide (N % 2 = 1)) :: l) := by
        simp only [inF, Function.update_of_ne (by decide : (1 : Fin 8) ≠ 0), Function.update_self, h0, h1,
          symEnc_cons, code_ofBool]
        rcases Nat.mod_two_eq_zero_or_one N with h | h <;> simp [h] <;> ring
      rw [ih (N / 2) (by omega) (inF v) _ e0 e1, bits_of_ne hN]
      funext i
      by_cases hi0 : i = 0
      · subst hi0; simp
      · by_cases hi1 : i = 1
        · subst hi1; simp
        · simp [Function.update_of_ne hi0, Function.update_of_ne hi1, inF]

/-! ### The output loop (level 0) -/

/-- The output loop body: shift the low bit of `R₁` (the bit of the top symbol of stack 1) into `R₂`, then pop the
symbol (`R₁ := R₁ / 4`). -/
def outBody : A0 8 := .seq (.ite _ _ (oddT 1) (shlA 2 true) (shlA 2 false)) (.seq (shrA 1) (shrA 1))

/-- The effect of the output loop body. -/
def outF (v : Regs 8) : Regs 8 := Function.update (Function.update v 2 (2 * v 2 + v 1 % 2)) 1 (v 1 / 4)

theorem outBody_det : DetA outBody outF fun v => ((4 * skW (sumSize v + 1) : ℕ) : ℝ≥0∞) := by
  have h := (DetA.ite _ testK (oddT (r := 8) 1) (DetA.op _ stepK (shlI 2 true)) (DetA.op _ stepK (shlI 2 false))).seq
    ((DetA.op _ stepK (shrI (r := 8) 1)).seq (DetA.op _ stepK (shrI 1)))
  refine h.congr (fun v => ?_) (fun v => ?_)
  · funext i
    have e12 : (1 : Fin 8) ≠ 2 := by decide
    by_cases hodd : v 1 % 2 = 1
    · simp only [hodd, decide_true, if_true, outF, Bool.toNat_true]
      by_cases hi1 : i = 1
      · subst hi1; simp [Function.update_of_ne e12, Nat.div_div_eq_div_mul]
      · by_cases hi2 : i = 2
        · subst hi2; simp [hodd]
        · simp [Function.update_of_ne hi1, Function.update_of_ne hi2]
    · have h0 : v 1 % 2 = 0 := by omega
      simp only [hodd, decide_false, Bool.false_eq_true, if_false, outF, Bool.toNat_false]
      by_cases hi1 : i = 1
      · subst hi1; simp [Function.update_of_ne e12, Nat.div_div_eq_div_mul]
      · by_cases hi2 : i = 2
        · subst hi2; simp [h0]
        · simp [Function.update_of_ne hi1, Function.update_of_ne hi2]
  · set W := sumSize v + 1
    have e0 : testK v ≤ skW W := testK_le_sum (show sumSize v ≤ W by omega)
    have e1 : stepK v ≤ skW W := stepK_le_sum (show sumSize v ≤ W by omega)
    have key : ∀ b : Bool, testK v + stepK v + (stepK (Function.update v 2 (2 * v 2 + b.toNat)) +
        stepK (Function.update (Function.update v 2 (2 * v 2 + b.toNat)) 1
          (Function.update v 2 (2 * v 2 + b.toNat) 1 / 2))) ≤ 4 * skW W := by
      intro b
      have s1 : sumSize (Function.update v 2 (2 * v 2 + b.toNat)) ≤ sumSize v + 1 :=
        sumSize_upd_le _ _ _ _ (size_le_succ _ _ (Bool.toNat_lt b))
      have s2 := sumSize_upd_le (Function.update v 2 (2 * v 2 + b.toNat)) 1
        (Function.update v 2 (2 * v 2 + b.toNat) 1 / 2) 0 (by simpa using Nat.size_le_size (Nat.div_le_self _ 2))
      have e2 := stepK_le_sum (show sumSize (Function.update v 2 (2 * v 2 + b.toNat)) ≤ W by omega)
      have e3 := stepK_le_sum (show sumSize (Function.update (Function.update v 2 (2 * v 2 + b.toNat)) 1
          (Function.update v 2 (2 * v 2 + b.toNat) 1 / 2)) ≤ W by omega)
      omega
    by_cases hodd : v 1 % 2 = 1
    · simp only [hodd, decide_true, if_true]; exact_mod_cast key true
    · simp only [hodd, decide_false, Bool.false_eq_true, if_false]; exact_mod_cast key false

/-- The output loop: while `R₁ ≠ 0`, run the body. -/
def outLoop : A0 8 := .loop (fun v => !decide (v 1 = 0)) testK (zeroT 1).not outBody

theorem outRank (v : Regs 8) (h : (!decide (v 1 = 0)) = true) : Nat.size (outF v 1) < Nat.size (v 1) := by
  have h0 : 0 < v 1 := by simp at h; omega
  simp only [outF, Function.update_self]
  exact size_quarter_lt h0

theorem outB_le (v : Regs 8) (h : (!decide (v 1 = 0)) = true) : sumSize (outF v) ≤ sumSize v := by
  have h0 : 0 < v 1 := by simp at h; omega
  have hr := size_quarter_lt h0
  have s1 := sumSize_upd_le v 2 (2 * v 2 + v 1 % 2) 1 (size_le_succ _ _ (Nat.mod_lt _ (by norm_num)))
  have s2 := sumSize_update (Function.update v 2 (2 * v 2 + v 1 % 2)) 1 (v 1 / 4)
  rw [Function.update_of_ne (by decide : (1 : Fin 8) ≠ 2)] at s2
  unfold outF
  omega

theorem outLoop_det : DetA outLoop (loopFin _ outF (fun v => Nat.size (v 1)) outRank)
    fun v => (((2 * Nat.size (v 1) + 1) * (4 * skW (sumSize v + 1)) : ℕ) : ℝ≥0∞) := by
  refine DetA.loop_budget _ testK (zeroT 1).not outBody_det (fun v => Nat.size (v 1)) outRank sumSize outB_le
    (fun B => 4 * skW (B + 1)) (fun a b hab => by have := skW_mono (show a + 1 ≤ b + 1 by omega); dsimp only; omega)
    (fun v => ?_) (fun v _ => le_rfl)
  have := testK_le_sum (show sumSize v ≤ sumSize v + 1 by omega)
  omega

theorem bitsVal_snoc (l : List Bool) (b : Bool) : bitsVal (l ++ [b]) = bitsVal l + 2 ^ l.length * b.toNat := by
  induction l with
  | nil => simp [bitsVal_cons, bitsVal]
  | cons a l ih => rw [List.cons_append, bitsVal_cons, bitsVal_cons, ih, List.length_cons, pow_succ]; ring

/-- Shift-in of bits, most significant first. -/
theorem foldl_shift (m : List Bool) : ∀ a : ℕ, m.foldl (fun a b => 2 * a + b.toNat) a = a * 2 ^ m.length + bitsVal m.reverse := by
  induction m with
  | nil => intro a; simp [bitsVal]
  | cons b m ih =>
    intro a
    rw [List.foldl_cons, ih, List.reverse_cons, bitsVal_snoc, List.length_cons, List.length_reverse]
    ring

/-- **The output loop's result**: the bits on stack 1, top first, are shifted into `R₂`. -/
theorem outLoop_fin : ∀ (m : List Bool) (v : Regs 8), v 1 = symEnc (m.map Sym.ofBool) →
    loopFin _ outF (fun v => Nat.size (v 1)) outRank v =
      Function.update (Function.update v 2 (m.foldl (fun a b => 2 * a + b.toNat) (v 2))) 1 0 := by
  intro m
  induction m with
  | nil =>
    intro v h1
    rw [loopFin_eq, if_neg (by simp [h1, symEnc])]
    funext i
    by_cases hi1 : i = 1
    · subst hi1; simp [h1, symEnc]
    · by_cases hi2 : i = 2
      · subst hi2; simp
      · simp [Function.update_of_ne hi1, Function.update_of_ne hi2]
  | cons b m ih =>
    intro v h1
    have hne : v 1 ≠ 0 := by rw [h1, List.map_cons]; exact symEnc_ne _ _
    rw [loopFin_eq, if_pos (by simp [hne])]
    have e1 : outF v 1 = symEnc (m.map Sym.ofBool) := by
      simp only [outF, Function.update_self, h1, List.map_cons]
      rw [symEnc_div]
    rw [ih (outF v) e1]
    have hb : v 1 % 2 = b.toNat := by
      rw [h1, List.map_cons, symEnc_cons, code_ofBool]; cases b <;> simp <;> omega
    funext i
    by_cases hi1 : i = 1
    · subst hi1; simp
    · by_cases hi2 : i = 2
      · subst hi2; simp [outF, Function.update_of_ne (by decide : (2 : Fin 8) ≠ 1), hb]
      · simp [Function.update_of_ne hi1, Function.update_of_ne hi2, outF]

/-- Bit `k` of a little-endian bit list. -/
theorem getD_eq_testBit : ∀ (l : List Bool) (k : ℕ), l.getD k false = (bitsVal l).testBit k
  | [], k => by simp [bitsVal]
  | a :: l, 0 => by
    rw [bitsVal_cons]; cases a <;> simp [Nat.testBit_zero]
  | a :: l, k + 1 => by
    rw [List.getD_cons_succ, getD_eq_testBit l k, bitsVal_cons, Nat.testBit_succ]
    congr 1; cases a <;> simp <;> omega

/-! ### Landing: support and total mass -/

/-- `p` lands in `Q`: its support lies in `Q` and its total mass is one. -/
def Lands {α : Type} (p : Rand α) (Q : α → Prop) : Prop := (∀ y, p.dist y ≠ 0 → Q y) ∧ ∑' y, p.dist y = 1

theorem Lands.mono {α : Type} {p : Rand α} {Q Q' : α → Prop} (h : Lands p Q) (hQ : ∀ y, Q y → Q' y) : Lands p Q' :=
  ⟨fun y hy => hQ y (h.1 y hy), h.2⟩

theorem Lands.tsum_eq {α : Type} {p : Rand α} {Q : α → Prop} (h : Lands p Q) {H : α → ℝ≥0∞} {c : ℝ≥0∞}
    (hH : ∀ y, Q y → H y = c) : ∑' y, p.dist y * H y = c := by
  rw [tsum_congr_supp p.dist H (fun _ => c) (fun y hy => hH y (h.1 y hy)), ENNReal.tsum_mul_right, h.2, one_mul]

theorem tsum_le_of_supp {α : Type} (p : Rand α) {H : α → ℝ≥0∞} {c : ℝ≥0∞} (hH : ∀ y, p.dist y ≠ 0 → H y ≤ c) :
    ∑' y, p.dist y * H y ≤ c := by
  refine (tsum_le_supp p.dist H (fun _ => c) hH).trans ?_
  rw [ENNReal.tsum_mul_right]
  calc (∑' y, p.dist y) * c ≤ 1 * c := by gcongr; exact mass_le_one p
    _ = c := one_mul c

theorem Lands.seq {r : ℕ} {c₁ c₂ : Code r} {cs : List (Col r)} {Q₁ Q₂ : List (Col r) → Prop}
    (h₁ : Lands (c₁.den cs) Q₁) (h₂ : ∀ x, Q₁ x → Lands (c₂.den x) Q₂) : Lands ((Code.seq c₁ c₂).den cs) Q₂ := by
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [Code.den] at hy
    obtain ⟨x, hx, hxy⟩ := ACode.dist_bind_ne hy
    exact (h₂ x (h₁.1 x hx)).1 y hxy
  · have e := Code.tsum_den_seq c₁ c₂ cs (fun _ => 1)
    simp only [mul_one] at e
    rw [e]
    exact h₁.tsum_eq fun x hx => (h₂ x hx).2

theorem cost_seq_le {r : ℕ} {c₁ c₂ : Code r} {cs : List (Col r)} {Q₁ : List (Col r) → Prop}
    (h₁ : Lands (c₁.den cs) Q₁) {K₁ K₂ : ℝ≥0∞} (hc₁ : (c₁.den cs).cost 1 ≤ K₁)
    (hc₂ : ∀ x, Q₁ x → (c₂.den x).cost 1 ≤ K₂) : ((Code.seq c₁ c₂).den cs).cost 1 ≤ K₁ + K₂ := by
  rw [Code.cost_den_seq]
  exact add_le_add hc₁ (tsum_le_of_supp _ fun x hx => hc₂ x (h₁.1 x hx))

/-- A property of the support of a law holds on the support of any program with that law. -/
theorem supp_of_law_gen {α σ : Type} (p : Rand α) (h : α → σ) (q : Rand σ)
    (hlaw : ∀ G : σ → ℝ≥0∞, ∑' y, p.dist y * G (h y) = ∑' a, q.dist a * G a) (J : σ → Prop)
    (hJ : ∀ a, q.dist a ≠ 0 → J a) : ∀ y, p.dist y ≠ 0 → J (h y) := by
  classical
  intro y hy
  have e := hlaw fun a => if J a then 0 else 1
  have hr : ∑' a, q.dist a * (if J a then 0 else 1) = 0 := ENNReal.tsum_eq_zero.mpr fun a => by
    by_cases ha : q.dist a = 0
    · simp [ha]
    · simp [hJ a ha]
  rw [hr, ENNReal.tsum_eq_zero] at e
  have := e y
  by_contra hn
  rw [if_neg hn, mul_one] at this
  exact hy this

/-- A deterministic abstract program on the concrete columns. -/
theorem DetA.lands {σ : Type} {r : ℕ} {abs : List (Col r) → σ} {Inv : List (Col r) → Prop} {A : ACode abs Inv}
    {F : σ → σ} {K : σ → ℝ≥0∞} (h : DetA A F K) {cs : List (Col r)} (hcs : Inv cs) :
    Lands (A.code.den cs) (fun y => Inv y ∧ abs y = F (abs cs)) ∧ (A.code.den cs).cost 1 ≤ K (abs cs) := by
  obtain ⟨hl, hs, hc⟩ := ACode.refine A cs hcs
  have law : ∀ G : σ → ℝ≥0∞, ∑' y, (A.code.den cs).dist y * G (abs y) = G (F (abs cs)) := fun G => by
    rw [hl, (h _).1]
  refine ⟨⟨fun y hy => ⟨hs y hy, supp_of_law _ abs _ law (· = F (abs cs)) rfl y hy⟩, ?_⟩, hc.trans (h _).2⟩
  have := law fun _ => 1
  simpa using this

/-- Deterministic code on the concrete columns. -/
theorem DetCode.lands {r : ℕ} {C : Code r} {F : List (Col r) → List (Col r)} {κ : List (Col r) → ℝ≥0∞}
    (h : DetCode C F κ) (cs : List (Col r)) : Lands (C.den cs) (· = F cs) ∧ (C.den cs).cost 1 ≤ κ cs := by
  refine ⟨⟨fun y hy => (h cs).1.dist_ne hy, ?_⟩, (h cs).2⟩
  have := (h cs).1 fun _ => 1
  simpa using this

/-! ### The input phase -/

/-- The input phase at level 0: the input loop, then `R₀ := 1` (stack 0 holds one separator). -/
def initA : A0 8 := .seq inLoop (shlA 0 true)

/-- Move the bit symbols of stack 1 onto stack 0 (reversing them). -/
def moveIn : SCode 8 := movWhile 1 0 isBit

/-- The input phase: normalize the raw columns, then `initA`, then `moveIn`. -/
def initC : Code 8 := .seq normalize (.seq initA.code moveIn.code)

/-- The input item: the input bits without their trailing zeros. -/
def inItem (x : List Bool) : List Bool := Nat.bits (bitsVal x)

theorem val_rawCols (x : List Bool) (i : Fin 8) : val (x.map (rawCol (r := 8))) i = if i = 0 then bitsVal x else 0 := by
  induction x with
  | nil => simp [bitsVal]
  | cons a x ih =>
    rw [List.map_cons, val_cons, ih, bitsVal_cons]
    by_cases hi : i = 0
    · subst hi; simp [rawCol]
    · have : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [rawCol, hi, this]

/-- The level-0 state after `initA`. -/
def inState (N : ℕ) : Regs 8 :=
  fun i => if i = 0 then symEnc [.sep] else if i = 1 then symEnc ((Nat.bits N).reverse.map Sym.ofBool) else symEnc []

theorem sval_inState (N : ℕ) : SVal (inState N) := by
  intro i; unfold inState; split_ifs <;> rw [symDec_enc]

theorem sdec_inState (N : ℕ) (i : Fin 8) :
    sdec (inState N) i = if i = 0 then [.sep] else if i = 1 then (Nat.bits N).reverse.map Sym.ofBool else [] := by
  unfold sdec inState; split_ifs <;> rw [symDec_enc]

theorem moveIn_inState (N : ℕ) : movWhileF 1 0 isBit (sdec (inState N)) = stOf [Nat.bits N] := by
  have hall : ∀ y ∈ (Nat.bits N).reverse.map Sym.ofBool, isBit y = true := by
    intro y hy; obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy; simp
  funext i
  unfold movWhileF
  by_cases hi0 : i = 0
  · subst hi0
    rw [Function.update_of_ne (by decide : (0 : Fin 8) ≠ 1), Function.update_self, sdec_inState, sdec_inState]
    simp only [if_true, (by decide : (1 : Fin 8) ≠ 0), if_false, List.takeWhile_eq_self_iff.mpr hall]
    simp [stOf, encVS_cons, itemSyms, List.map_reverse]
  · by_cases hi1 : i = 1
    · subst hi1
      rw [Function.update_self, sdec_inState]
      simp only [(by decide : (1 : Fin 8) ≠ 0), if_false, if_true, List.dropWhile_eq_nil_iff.mpr hall]
      simp [stOf]
    · rw [Function.update_of_ne hi1, Function.update_of_ne hi0, sdec_inState]
      simp [stOf, hi0, hi1]

theorem initA_det : DetA initA (fun v => Function.update (loopFin _ inF (fun v => Nat.size (v 0)) inRank v) 0
      (2 * loopFin _ inF (fun v => Nat.size (v 0)) inRank v 0 + true.toNat))
    fun v => (((2 * Nat.size (v 0) + 1) * (4 * skW (inB v + 2)) : ℕ) : ℝ≥0∞) +
      stepK (loopFin _ inF (fun v => Nat.size (v 0)) inRank v) :=
  inLoop_det.seq (DetA.op _ stepK (shlI 0 true))

theorem initA_state (x : List Bool) :
    Function.update (loopFin _ inF (fun v => Nat.size (v 0)) inRank (regs (x.map (rawCol (r := 8))))) 0
      (2 * loopFin _ inF (fun v => Nat.size (v 0)) inRank (regs (x.map (rawCol (r := 8)))) 0 + true.toNat) =
      inState (bitsVal x) := by
  have h0 : regs (x.map (rawCol (r := 8))) 0 = bitsVal x := by simp [regs, val_rawCols]
  have h1 : regs (x.map (rawCol (r := 8))) 1 = symEnc [] := by simp [regs, val_rawCols, symEnc]
  rw [inLoop_fin _ _ [] h0 h1]
  funext i
  by_cases hi0 : i = 0
  · subst hi0; simp [inState, symEnc, Sym.code]
  · by_cases hi1 : i = 1
    · subst hi1; simp [inState]
    · simp [Function.update_of_ne hi0, Function.update_of_ne hi1, inState, hi0, hi1, regs, val_rawCols, symEnc]

/-- The cost bound of the input phase, in the input length. -/
def Kin (X : ℕ) : ℕ := 4 * (X + 1) ^ 2 + (2 * X + 1) * (4 * skW (2 * X + 2)) + skW (2 * X) + (5 * X + 1) * U (6 * X + 2)

theorem size_bitsVal_le' (x : List Bool) : Nat.size (bitsVal x) ≤ x.length := Nat.size_le.mpr (bitsVal_lt x)

theorem length_bits_le'' (N X : ℕ) (h : Nat.size N ≤ X) : (Nat.bits N).length ≤ X := by
  rw [Nat.size_eq_bits_len]; exact h

/-- **The input phase**: the raw input becomes the VM state `[inItem x]`. -/
theorem initC_spec (x : List Bool) :
    Lands (initC.den (x.map rawCol)) (fun y => VInvC y ∧ VAbs y = [inItem x]) ∧
      (initC.den (x.map rawCol)).cost 1 ≤ Kin x.length := by
  set cs₀ := x.map (rawCol (r := 8))
  set N := bitsVal x
  set X := x.length
  have hN : Nat.size N ≤ X := size_bitsVal_le' x
  have hL : (Nat.bits N).length ≤ X := length_bits_le'' N X hN
  obtain ⟨l₁, c₁⟩ := DetCode.lands normalize_det cs₀
  have hreg : ∀ y, y = trimAll cs₀ → regs y = regs cs₀ := by
    rintro y rfl; funext i; simp only [regs, val_trimAll]
  -- the level-0 part
  have hA : ∀ y, y = trimAll cs₀ → Lands (initA.code.den y) (fun z => NF z ∧ regs z = inState N) ∧
      (initA.code.den y).cost 1 ≤ (((2 * X + 1) * (4 * skW (2 * X + 2)) + skW (2 * X) : ℕ) : ℝ≥0∞) := by
    intro y hy
    obtain ⟨l, c⟩ := initA_det.lands (show NF y by rw [hy]; exact trimAll_nf _)
    rw [hreg y hy] at l c
    rw [initA_state] at l
    refine ⟨l, c.trans ?_⟩
    have hv0 : regs cs₀ 0 = N := by simp [cs₀, regs, val_rawCols, N]
    have hsum : sumSize (regs cs₀) = Nat.size N := by
      unfold sumSize; rw [Fin.sum_univ_eight]; simp [cs₀, regs, val_rawCols, N]
    have hB : inB (regs cs₀) ≤ 2 * X := by unfold inB; rw [hsum, hv0]; omega
    -- the budget does not grow along the loop
    have hinv := loopFin_inv _ inF (fun v => Nat.size (v 0)) inRank (fun v => inB v ≤ 2 * X)
      (fun a ha ht => (inB_le a ht).trans ha) _ hB
    have hst : stepK (loopFin _ inF (fun v => Nat.size (v 0)) inRank (regs cs₀)) ≤ skW (2 * X) :=
      stepK_le_sum (by have := hinv.1; unfold inB at this; omega)
    have h1 : (2 * Nat.size (regs cs₀ 0) + 1) * (4 * skW (inB (regs cs₀) + 2)) ≤ (2 * X + 1) * (4 * skW (2 * X + 2)) :=
      Nat.mul_le_mul (by rw [hv0]; omega) (Nat.mul_le_mul_left _ (skW_mono (by omega)))
    have : (((2 * Nat.size (regs cs₀ 0) + 1) * (4 * skW (inB (regs cs₀) + 2)) : ℕ) : ℝ≥0∞) +
        (stepK (loopFin _ inF (fun v => Nat.size (v 0)) inRank (regs cs₀)) : ℝ≥0∞) ≤
        (((2 * X + 1) * (4 * skW (2 * X + 2)) + skW (2 * X) : ℕ) : ℝ≥0∞) := by
      exact_mod_cast add_le_add h1 hst
    exact this
  -- the symbol-stack move
  have hM : ∀ z, NF z ∧ regs z = inState N → Lands (moveIn.code.den z) (fun w => VInvC w ∧ VAbs w = [inItem x]) ∧
      (moveIn.code.den z).cost 1 ≤ (((5 * X + 1) * U (6 * X + 2) : ℕ) : ℝ≥0∞) := by
    rintro z ⟨hz, hzr⟩
    have hd := (movWhile_det (r := 8) 1 0 (by decide) isBit).1
    obtain ⟨l, c⟩ := hd.lands (show NF z ∧ SVal (regs z) by rw [hzr]; exact ⟨hz, sval_inState N⟩)
    simp only [hzr, moveIn_inState] at l c
    refine ⟨l.mono fun w ⟨hw, hw'⟩ => ⟨⟨hw, by rw [VInv, hw', absV_stOf]⟩, by rw [VAbs, hw', absV_stOf]; rfl⟩, c.trans ?_⟩
    have e1 : (sdec (inState N) 1).length ≤ X := by rw [sdec_inState]; simpa using hL
    have e2 : tot (sdec (inState N)) ≤ X + 1 := by
      unfold tot; rw [Fin.sum_univ_eight]; simp only [sdec_inState]; simp; omega
    have : (5 * (sdec (inState N) 1).length + 1) * U (tot (sdec (inState N)) + (5 * (sdec (inState N) 1).length + 1)) ≤
        (5 * X + 1) * U (6 * X + 2) := Nat.mul_le_mul (by omega) (U_mono (by omega))
    exact_mod_cast this
  refine ⟨l₁.seq fun y hy => (hA y hy).1.seq fun z hz => (hM z hz).1, ?_⟩
  refine (cost_seq_le l₁ c₁ (K₂ := (((2 * X + 1) * (4 * skW (2 * X + 2)) + skW (2 * X) : ℕ) : ℝ≥0∞) +
    (((5 * X + 1) * U (6 * X + 2) : ℕ) : ℝ≥0∞)) fun y hy => cost_seq_le (hA y hy).1 (hA y hy).2 fun z hz => (hM z hz).2).trans ?_
  unfold Kin
  have : (4 * ((cs₀.length : ℝ≥0∞) + 1) ^ 2 : ℝ≥0∞) = ((4 * (X + 1) ^ 2 : ℕ) : ℝ≥0∞) := by
    simp [cs₀, X]
  rw [this]
  push_cast
  apply le_of_eq; ring

/-! ### The output phase -/

/-- Move the bits of the top item from stack 0 onto stack 1 (reversing them). -/
def moveOut : SCode 8 := movWhile 0 1 isBit

/-- The output phase: `moveOut`, then the output loop; the output register is `R₂`. -/
def finC : Code 8 := .seq moveOut.code outLoop.code

theorem sumSize_le_tot {v : Regs 8} (hv : SVal v) : sumSize v ≤ 2 * tot (sdec v) := by
  unfold sumSize tot
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← hv i]
  exact size_symEnc _

/-- The cost bound of the output phase, in the size of the final VM state. -/
def Kfin (V : ℕ) : ℕ := (5 * V + 1) * U (6 * V + 1) + (2 * (12 * V + 2) + 1) * (4 * skW (12 * V + 3))

/-- The width bound of the final columns. -/
def Lfin (V : ℕ) : ℕ := 12 * V + 2

theorem Kfin_mono {V V' : ℕ} (h : V ≤ V') : Kfin V ≤ Kfin V' := by
  unfold Kfin
  exact add_le_add (Nat.mul_le_mul (by omega) (U_mono (by omega)))
    (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (skW_mono (by omega))))

theorem Lfin_mono {V V' : ℕ} (h : V ≤ V') : Lfin V ≤ Lfin V' := by unfold Lfin; omega

/-- **The output phase**: register 2 ends up holding the top item of the VM state as plain bits. -/
theorem finC_spec (cs : List (Col 8)) (hcs : VInvC cs) :
    Lands (finC.den cs) (fun w => val w 2 = bitsVal ((VAbs cs).headD []) ∧ w.length ≤ Lfin (vsize (VAbs cs))) ∧
      (finC.den cs).cost 1 ≤ Kfin (vsize (VAbs cs)) := by
  obtain ⟨⟨hnf, hsv⟩, hvi⟩ := hcs
  set vs := VAbs cs
  set V := vsize vs
  have hst : sdec (regs cs) = stOf vs := hvi
  have hdet := movWhile_det (r := 8) 0 1 (by decide) isBit
  have htot0 := hdet.2 (stOf vs)
  set s' := movWhileF 0 1 isBit (stOf vs) with hs'
  have htot : tot s' ≤ 6 * V + 1 := by
    rw [tot_stOf] at htot0; simp only [stOf_zero] at htot0
    have : (encVS vs).length = V := rfl
    omega
  obtain ⟨l₁, c₁⟩ := hdet.1.lands (show NF cs ∧ SVal (regs cs) from ⟨hnf, hsv⟩)
  rw [hst] at l₁ c₁
  have hc₁ : (moveOut.code.den cs).cost 1 ≤ (((5 * V + 1) * U (6 * V + 1) : ℕ) : ℝ≥0∞) := by
    refine c₁.trans ?_
    have : (5 * (stOf vs 0).length + 1) * U (tot (stOf vs) + (5 * (stOf vs 0).length + 1)) ≤
        (5 * V + 1) * U (6 * V + 1) := by
      rw [tot_stOf, stOf_zero]
      exact Nat.mul_le_mul le_rfl (U_mono (by unfold V vsize; omega))
    exact_mod_cast this
  have hz : ∀ z, (NF z ∧ SVal (regs z)) ∧ sdec (regs z) = s' →
      Lands (outLoop.code.den z) (fun w => val w 2 = bitsVal (vs.headD []) ∧ w.length ≤ Lfin V) ∧
        (outLoop.code.den z).cost 1 ≤ (((2 * (12 * V + 2) + 1) * (4 * skW (12 * V + 3)) : ℕ) : ℝ≥0∞) := by
    rintro z ⟨⟨hz, hzs⟩, hzd⟩
    obtain ⟨l, c⟩ := outLoop_det.lands hz
    set v := regs z
    have hreg : ∀ i, v i = symEnc (s' i) := fun i => by rw [← hzd]; exact (hzs i).symm
    have h1 : v 1 = symEnc ((vs.headD []).reverse.map Sym.ofBool) := by
      rw [hreg]
      simp only [s', movWhileF, Function.update_of_ne (by decide : (1 : Fin 8) ≠ 0), Function.update_self,
        stOf_ne vs 1 (by decide), List.append_nil, stOf_zero, takeWhile_encVS, itemSyms, List.map_reverse]
    have h2 : v 2 = 0 := by
      rw [hreg]
      simp only [s', movWhileF, Function.update_of_ne (by decide : (2 : Fin 8) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 8) ≠ 1), stOf_ne vs 2 (by decide)]
      rfl
    have hsum : sumSize v ≤ 12 * V + 2 := by
      have := sumSize_le_tot hzs; rw [hzd] at this; omega
    refine ⟨l.mono fun w ⟨hw, hw'⟩ => ⟨?_, ?_⟩, c.trans ?_⟩
    · show regs w 2 = _
      rw [hw', outLoop_fin _ v h1, Function.update_of_ne (by decide : (2 : Fin 8) ≠ 1), Function.update_self,
        foldl_shift, h2, List.reverse_reverse, zero_mul, zero_add]
    · rw [length_eq_wd w hw, hw']
      have hinv := loopFin_inv _ outF (fun v => Nat.size (v 1)) outRank (fun u => sumSize u ≤ sumSize v)
        (fun a ha ht => (outB_le a ht).trans ha) v le_rfl
      have := wd_le_sumSize (loopFin _ outF (fun v => Nat.size (v 1)) outRank v)
      unfold Lfin; omega
    · have hs1 : Nat.size (v 1) ≤ 12 * V + 2 := by
        have := Finset.single_le_sum (f := fun i => Nat.size (v i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 1)
        unfold sumSize at hsum; omega
      have : (2 * Nat.size (v 1) + 1) * (4 * skW (sumSize v + 1)) ≤ (2 * (12 * V + 2) + 1) * (4 * skW (12 * V + 3)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (skW_mono (by omega)))
      exact_mod_cast this
  refine ⟨l₁.seq fun z hz' => (hz z hz').1, ?_⟩
  refine (cost_seq_le l₁ hc₁ fun z hz' => (hz z hz').2).trans ?_
  unfold Kfin; push_cast; exact le_rfl

/-! ### The whole program -/

/-- The program around a VM program `A`: input phase, `A`, output phase. -/
def wrap (A : VCode) : Code 8 := .seq initC (.seq A.code finC)

/-- The output read off a VM state: the top item as a row-major `n × n` adjacency matrix. -/
def outOf (n : ℕ) (vs : VS) : Fin n → Fin n → Bool := fun i j => (vs.headD []).getD (i.val * n + j.val) false

theorem outAdj_eq (n : ℕ) (w : List (Col 8)) (y : List Bool) (h : val w 2 = bitsVal y) :
    outAdj n (true :: w.map (· 2)) = outOf n [y] := by
  funext i j
  simp only [outAdj, outOf, List.headD_cons]
  rw [show 1 + i.val * n + j.val = (i.val * n + j.val) + 1 by ring, List.getD_cons_succ, getD_eq_testBit,
    getD_eq_testBit]
  rw [show bitsVal (w.map (· 2)) = val w 2 from rfl, h]

theorem outOf_head (n : ℕ) (vs : VS) : outOf n [vs.headD []] = outOf n vs := rfl

/-- **The law of the whole program**: the output (register 2) has the law of the top item of the VM program's
result, started from `[inItem x]`. -/
theorem wrap_law (A : VCode) (x : List Bool) (n : ℕ) (G : (Fin n → Fin n → Bool) → ℝ≥0∞) :
    ∑' y, ((wrap A).den (x.map rawCol)).dist y * G (outAdj n (true :: y.map (· 2))) =
      ∑' vs, (A.aden [inItem x]).dist vs * G (outOf n vs) := by
  rw [wrap, Code.tsum_den_seq]
  refine (initC_spec x).1.tsum_eq fun c₁ ⟨hc₁, hv₁⟩ => ?_
  rw [Code.tsum_den_seq]
  obtain ⟨hl, hs, -⟩ := ACode.refine A c₁ hc₁
  rw [← hv₁, ← hl (fun vs => G (outOf n vs))]
  refine tsum_congr_supp _ _ _ fun c₂ hc₂ => ?_
  refine (finC_spec c₂ (hs c₂ hc₂)).1.tsum_eq fun w hw => ?_
  rw [outAdj_eq n w _ hw.1, outOf_head]

/-- **The cost of the whole program**, with the width of the final columns. -/
theorem wrap_cost (A : VCode) (x : List Bool) (Vf : ℕ)
    (hV : ∀ vs, (A.aden [inItem x]).dist vs ≠ 0 → vsize vs ≤ Vf) :
    ((wrap A).den (x.map rawCol)).cost 1 + ∑' y, ((wrap A).den (x.map rawCol)).dist y * (y.length + 1 : ℝ≥0∞) ≤
      Kin x.length + (A.aden [inItem x]).cost 0 + (Kfin Vf + Lfin Vf + 1 : ℕ) := by
  obtain ⟨li, ci⟩ := initC_spec x
  -- the part after the input phase, from a state `c₁` with `VAbs c₁ = [inItem x]`
  have hmid : ∀ c₁, VInvC c₁ ∧ VAbs c₁ = [inItem x] →
      ((Code.seq A.code finC).den c₁).cost 1 ≤ (A.aden [inItem x]).cost 0 + Kfin Vf ∧
      ∑' y, ((Code.seq A.code finC).den c₁).dist y * (y.length + 1 : ℝ≥0∞) ≤ (Lfin Vf + 1 : ℕ) := by
    rintro c₁ ⟨hc₁, hv₁⟩
    obtain ⟨hl, hs, hc⟩ := ACode.refine A c₁ hc₁
    rw [hv₁] at hl hc
    have hsupp : ∀ c₂, (A.code.den c₁).dist c₂ ≠ 0 → vsize (VAbs c₂) ≤ Vf := by
      intro c₂ hc₂
      exact supp_of_law_gen (A.code.den c₁) VAbs _ hl (fun vs => vsize vs ≤ Vf) hV c₂ hc₂
    constructor
    · rw [Code.cost_den_seq]
      refine add_le_add hc ?_
      refine tsum_le_of_supp _ fun c₂ hc₂ => ((finC_spec c₂ (hs c₂ hc₂)).2.trans ?_)
      exact_mod_cast Kfin_mono (hsupp c₂ hc₂)
    · rw [Code.tsum_den_seq]
      refine tsum_le_of_supp _ fun c₂ hc₂ => tsum_le_of_supp _ fun w hw => ?_
      have := ((finC_spec c₂ (hs c₂ hc₂)).1.1 w hw).2.trans (Lfin_mono (hsupp c₂ hc₂))
      exact_mod_cast Nat.add_le_add_right this 1
  rw [wrap, Code.cost_den_seq, Code.tsum_den_seq]
  have e1 : ∑' c₁, (initC.den (x.map rawCol)).dist c₁ * ((Code.seq A.code finC).den c₁).cost 1 ≤
      (A.aden [inItem x]).cost 0 + Kfin Vf := tsum_le_of_supp _ fun c₁ h => (hmid c₁ (li.1 c₁ h)).1
  have e2 : ∑' c₁, (initC.den (x.map rawCol)).dist c₁ *
      ∑' y, ((Code.seq A.code finC).den c₁).dist y * (y.length + 1 : ℝ≥0∞) ≤ (Lfin Vf + 1 : ℕ) :=
    tsum_le_of_supp _ fun c₁ h => (hmid c₁ (li.1 c₁ h)).2
  calc _ ≤ ((Kin x.length : ℕ) : ℝ≥0∞) + ((A.aden [inItem x]).cost 0 + Kfin Vf) + (Lfin Vf + 1 : ℕ) :=
        add_le_add (add_le_add ci e1) e2
    _ = _ := by push_cast; ring

/-! ### The coin machine of a VM program -/

/-- **A VM program gives a coin machine.** For every input `x` on which the VM program, started from `[inItem x]`,
simulates `P` (the top item of its result, read as an adjacency matrix, has the law of `P`, at overhead `K`) and
whose results have size at most `Vf`, the machine realizes `P`, at an overhead of `κ` times `K` plus the cost of the
input and output phases. -/
theorem vm_machine (A : VCode) : ∃ (M : CoinMachine) (T : Polynomial ℕ) (κ : ℕ),
    Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength M.step encBits encBits
      (fun ℓ => T.eval ℓ) (fun ℓ => (0 : Polynomial ℕ).eval ℓ) ∧
    ∀ (x : Bits) (n : ℕ) (P : Rand (Fin n → Fin n → Bool)) (K : ℝ≥0∞) (e Vf : ℕ),
      (∀ b, marker (b :: false :: x) = false) →
      Sim (A.aden [inItem x]) (outOf n) P K e →
      (∀ vs, (A.aden [inItem x]).dist vs ≠ 0 → vsize vs ≤ Vf) →
      Realizes M x n P (fun ℓ => T.eval (ℓ + 1) + 1) e
        (κ * (((x.length + 1 + Kin x.length + Kfin Vf + Lfin Vf + 1 : ℕ) : ℝ≥0∞) + K)) := by
  classical
  obtain ⟨T, κ, hT, h⟩ := code_machine (wrap A) 2 (Nat.lt_two_pow_self (n := (wrap A).size))
  refine ⟨((wrap A).compile 2 (wrap A).size).machine, T, κ, hT, fun x n P K e Vf hx hsim hV => ?_⟩
  obtain ⟨hout, hcost⟩ := h x hx
  refine ⟨fun B => ?_, ?_⟩
  · rw [hout n B, wrap_law A x n (fun C => if C = B then 1 else 0), hsim.1 (fun C => if C = B then 1 else 0),
      tsum_eq_single B (fun b hb => by simp [hb])]
    simp
  · refine hcost.trans ?_
    have hw := wrap_cost A x Vf hV
    have hs := hsim.2
    set Q : ℕ := x.length + 1 + Kin x.length + Kfin Vf + Lfin Vf + 1
    set C := P.cost e + 1
    have hC : (1 : ℝ≥0∞) ≤ C := le_add_self
    calc (κ : ℝ≥0∞) * ((x.length + 1 : ℝ≥0∞) + ((wrap A).den (x.map rawCol)).cost 1 +
          ∑' y, ((wrap A).den (x.map rawCol)).dist y * (y.length + 1 : ℝ≥0∞))
        = κ * ((x.length + 1 : ℝ≥0∞) + (((wrap A).den (x.map rawCol)).cost 1 +
          ∑' y, ((wrap A).den (x.map rawCol)).dist y * (y.length + 1 : ℝ≥0∞))) := by rw [add_assoc]
      _ ≤ κ * ((x.length + 1 : ℝ≥0∞) + ((Kin x.length : ℕ) + K * C + (Kfin Vf + Lfin Vf + 1 : ℕ))) := by
          have h2 : ((wrap A).den (x.map rawCol)).cost 1 +
              ∑' y, ((wrap A).den (x.map rawCol)).dist y * (y.length + 1 : ℝ≥0∞) ≤
              (Kin x.length : ℕ) + K * C + (Kfin Vf + Lfin Vf + 1 : ℕ) := hw.trans (by gcongr)
          gcongr
      _ = κ * ((Q : ℝ≥0∞) + K * C) := by simp only [Q]; push_cast; ring
      _ ≤ κ * ((Q : ℝ≥0∞) * C + K * C) := by gcongr; exact le_mul_of_one_le_right (by simp) hC
      _ = κ * ((Q : ℝ≥0∞) + K) * C := by ring

end

end RM

end RegularSampling
