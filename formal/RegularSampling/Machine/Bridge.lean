/-
  M5, layer A2 (bridge): the counting semantics of a `CoinMachine` (output probabilities and expected cost) equals
  the iteration semantics of its one-step kernel (`iterLim`, `iterCostLim` of `Prob/Calculus.lean`). No Turing
  machines are involved.
-/
import RegularSampling.Machine.Realize
import RegularSampling.Prob.Calculus

namespace RegularSampling

open scoped ENNReal
open Finset

namespace CoinMachine

variable (M : CoinMachine)

/-- One step from a state `u` with coin `b` (halted states are frozen). -/
def stepF (u : Bits) (b : Bool) : Bits := if halted u then u else M.step (b :: u)

/-- The run from an arbitrary state. -/
def runFrom (s : Bits) (ω : ℕ → Bool) : ℕ → Bits
  | 0 => s
  | t + 1 => M.stepF (runFrom s ω t) (ω t)

theorem run_eq_runFrom (x : Bits) (ω : ℕ → Bool) (t : ℕ) : M.run x ω t = M.runFrom (false :: x) ω t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, runFrom, stepF, ih]

/-- First-step decomposition of a run. -/
theorem runFrom_succ_left (s : Bits) (ω : ℕ → Bool) (t : ℕ) :
    M.runFrom s ω (t + 1) = M.runFrom (M.stepF s (ω 0)) (fun i => ω (i + 1)) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runFrom, ih]; rfl

theorem runFrom_halted {s : Bits} (hs : halted s = true) (ω : ℕ → Bool) (t : ℕ) : M.runFrom s ω t = s := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runFrom, ih, stepF, if_pos hs]

theorem extend_cons {t : ℕ} (b : Bool) (r : Fin t → Bool) :
    extend (Fin.cons b r : Fin (t + 1) → Bool) 0 = b ∧
      (fun i => extend (Fin.cons b r : Fin (t + 1) → Bool) (i + 1)) = extend r := by
  refine ⟨by simp [extend], ?_⟩
  funext i
  unfold extend
  by_cases h : i < t
  · rw [dif_pos (by omega), dif_pos h]
    exact Fin.cons_succ (α := fun _ => Bool) b r ⟨i, h⟩
  · rw [dif_neg (by omega), dif_neg h]

theorem runFrom_cons (s : Bits) {t : ℕ} (b : Bool) (r : Fin t → Bool) :
    M.runFrom s (extend (Fin.cons b r : Fin (t + 1) → Bool)) (t + 1) = M.runFrom (M.stepF s b) (extend r) t := by
  rw [runFrom_succ_left, (extend_cons b r).1, (extend_cons b r).2]

theorem sum_cons {t : ℕ} (F : (Fin (t + 1) → Bool) → ℝ≥0∞) :
    ∑ r, F r = ∑ r : Fin t → Bool, F (Fin.cons false r) + ∑ r : Fin t → Bool, F (Fin.cons true r) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

/-- One step from a running state, tagged: `inl` running, `inr` halted. -/
def stepTo (s : Bits) (b : Bool) : Bits ⊕ Bits :=
  if halted (M.step (b :: s)) then .inr (M.step (b :: s)) else .inl (M.step (b :: s))

open Classical in
/-- The one-step law from a running state. -/
noncomputable def kernel (s : Bits) (z : Bits ⊕ Bits) : ℝ≥0∞ :=
  2⁻¹ * (if M.stepTo s false = z then 1 else 0) + 2⁻¹ * (if M.stepTo s true = z then 1 else 0)

theorem tsum_ite_eq_left {α : Type} [DecidableEq α] (a : α) (g : α → ℝ≥0∞) :
    ∑' z, (if a = z then g z else 0) = g a := by
  rw [tsum_eq_single a (fun z hz => if_neg (Ne.symm hz)), if_pos rfl]

theorem tsum_kernel (s : Bits) (g : Bits ⊕ Bits → ℝ≥0∞) :
    ∑' z, M.kernel s z * g z = 2⁻¹ * g (M.stepTo s false) + 2⁻¹ * g (M.stepTo s true) := by
  classical
  simp only [kernel, add_mul, mul_assoc, ite_mul, one_mul, zero_mul]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, tsum_ite_eq_left, tsum_ite_eq_left]

theorem two_pow_mul_inv_pow (t : ℕ) : (2 : ℝ≥0∞) ^ t * 2⁻¹ ^ t = 1 := by
  rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

theorem card_fun_bool (t : ℕ) : (Finset.univ : Finset (Fin t → Bool)).card = 2 ^ t := by
  simp

open Classical in
/-- Counting form: the probability of having halted in state `o` within `t` steps. -/
noncomputable def cnt (t : ℕ) (s o : Bits) : ℝ≥0∞ :=
  (∑ r : Fin t → Bool, if halted (M.runFrom s (extend r) t) = true ∧ M.runFrom s (extend r) t = o then 1 else 0) *
    2⁻¹ ^ t

theorem stepF_of_running {s : Bits} (hs : halted s = false) (b : Bool) : M.stepF s b = M.step (b :: s) := by
  rw [stepF, if_neg (by rw [hs]; decide)]

open Classical in
theorem cnt_succ {s : Bits} (hs : halted s = false) (t : ℕ) (o : Bits) :
    M.cnt (t + 1) s o = 2⁻¹ * (if halted (M.step (false :: s)) = true then (if M.step (false :: s) = o then 1 else 0)
        else M.cnt t (M.step (false :: s)) o) +
      2⁻¹ * (if halted (M.step (true :: s)) = true then (if M.step (true :: s) = o then 1 else 0)
        else M.cnt t (M.step (true :: s)) o) := by
  have key : ∀ b : Bool, (∑ r : Fin t → Bool, (if halted (M.runFrom s (extend (Fin.cons b r : Fin (t + 1) → Bool))
      (t + 1)) = true ∧ M.runFrom s (extend (Fin.cons b r : Fin (t + 1) → Bool)) (t + 1) = o then 1 else 0 : ℝ≥0∞)) *
        2⁻¹ ^ (t + 1) = 2⁻¹ * (if halted (M.step (b :: s)) = true then (if M.step (b :: s) = o then 1 else 0)
          else M.cnt t (M.step (b :: s)) o) := by
    intro b
    simp only [runFrom_cons, stepF_of_running M hs]
    by_cases hh : halted (M.step (b :: s)) = true
    · rw [if_pos hh]
      simp only [runFrom_halted M hh, hh, true_and]
      rw [Finset.sum_const, card_fun_bool, nsmul_eq_mul, pow_succ]
      push_cast
      rw [show ((2 : ℝ≥0∞) ^ t * (if M.step (b :: s) = o then 1 else 0)) * (2⁻¹ ^ t * 2⁻¹) =
        (2 ^ t * 2⁻¹ ^ t) * (2⁻¹ * (if M.step (b :: s) = o then 1 else 0)) by ring, two_pow_mul_inv_pow, one_mul]
    · rw [if_neg hh]
      unfold CoinMachine.cnt; rw [pow_succ]; ring
  rw [cnt, sum_cons, add_mul, key false, key true]

theorem iterDistAux_eq_cnt (o : Bits) : ∀ (t : ℕ) (s : Bits), halted s = false →
    Rand.iterDistAux M.kernel t s o = M.cnt t s o
  | 0, s, hs => by
    simp [Rand.iterDistAux, cnt, runFrom, hs]
  | t + 1, s, hs => by
    classical
    have hb : ∀ (b : Bool) (g : Bits → ℝ≥0∞), Sum.elim (fun s' => Rand.iterDistAux M.kernel t s' o) g
        (M.stepTo s b) = if halted (M.step (b :: s)) = true then g (M.step (b :: s))
          else M.cnt t (M.step (b :: s)) o := by
      intro b g
      simp only [stepTo]
      by_cases hh : halted (M.step (b :: s)) = true
      · rw [if_pos hh, if_pos hh, Sum.elim_inr]
      · rw [if_neg hh, if_neg hh, Sum.elim_inl]
        exact iterDistAux_eq_cnt o t _ (by simpa using hh)
    rw [Rand.iterDistAux, tsum_kernel, M.cnt_succ hs, hb, hb]
    by_cases h0 : M.step (false :: s) = o <;> by_cases h1 : M.step (true :: s) = o <;> simp [h0, h1]

open Classical in
/-- Counting form of the cost of step `t`. -/
noncomputable def costCnt (K : Bits → ℝ≥0∞) (t : ℕ) (s : Bits) : ℝ≥0∞ :=
  (∑ r : Fin t → Bool, if halted (M.runFrom s (extend r) t) = true then 0 else K (M.runFrom s (extend r) t)) *
    2⁻¹ ^ t

theorem costCnt_succ (K : Bits → ℝ≥0∞) {s : Bits} (hs : halted s = false) (t : ℕ) :
    M.costCnt K (t + 1) s = 2⁻¹ * (if halted (M.step (false :: s)) = true then 0
        else M.costCnt K t (M.step (false :: s))) +
      2⁻¹ * (if halted (M.step (true :: s)) = true then 0 else M.costCnt K t (M.step (true :: s))) := by
  have key : ∀ b : Bool, (∑ r : Fin t → Bool, (if halted (M.runFrom s (extend (Fin.cons b r : Fin (t + 1) → Bool))
      (t + 1)) = true then 0 else K (M.runFrom s (extend (Fin.cons b r : Fin (t + 1) → Bool)) (t + 1)))) *
        2⁻¹ ^ (t + 1) = 2⁻¹ * (if halted (M.step (b :: s)) = true then 0 else M.costCnt K t (M.step (b :: s))) := by
    intro b
    simp only [runFrom_cons, stepF_of_running M hs]
    by_cases hh : halted (M.step (b :: s)) = true
    · rw [if_pos hh]
      simp [runFrom_halted M hh, hh]
    · rw [if_neg hh]
      unfold CoinMachine.costCnt; rw [pow_succ]; ring
  rw [costCnt, sum_cons, add_mul, key false, key true]

theorem iterCostAux_eq (K : Bits → ℝ≥0∞) : ∀ (N : ℕ) (s : Bits), halted s = false →
    Rand.iterCostAux M.kernel K N s = ∑ t ∈ range N, M.costCnt K t s
  | 0, s, hs => by simp [Rand.iterCostAux]
  | N + 1, s, hs => by
    classical
    rw [Rand.iterCostAux, tsum_kernel, Finset.sum_range_succ']
    have h0 : M.costCnt K 0 s = K s := by simp [costCnt, runFrom, hs]
    rw [h0, add_comm (∑ t ∈ range N, M.costCnt K (t + 1) s) (K s)]
    congr 1
    have hb : ∀ b : Bool, Sum.elim (fun s' => Rand.iterCostAux M.kernel K N s') (fun _ => 0) (M.stepTo s b) =
        ∑ t ∈ range N, (if halted (M.step (b :: s)) = true then 0 else M.costCnt K t (M.step (b :: s))) := by
      intro b
      simp only [stepTo]
      by_cases hh : halted (M.step (b :: s)) = true
      · rw [if_pos hh, Sum.elim_inr]; simp [hh]
      · rw [if_neg hh, Sum.elim_inl]
        simp only [hh, if_false, Bool.false_eq_true]
        exact iterCostAux_eq K N _ (by simpa using hh)
    simp only [M.costCnt_succ K hs, Finset.sum_add_distrib, ← Finset.mul_sum, hb]

/-- **Bridge, output law.** -/
theorem outputProb_eq (x : Bits) (n : ℕ) (A : Fin n → Fin n → Bool) :
    M.outputProb x n A = ∑' o, if outAdj n o = A then Rand.iterLim M.kernel (false :: x) o else 0 := by
  classical
  have hx : halted (false :: x) = false := rfl
  have hprob : ∀ t, M.probBy x t (fun s => outAdj n s = A) =
      ∑' o, if outAdj n o = A then Rand.iterDistAux M.kernel t (false :: x) o else 0 := by
    intro t
    have e : ∀ o, (if outAdj n o = A then Rand.iterDistAux M.kernel t (false :: x) o else 0) =
        2⁻¹ ^ t * ∑ r : Fin t → Bool, if M.runFrom (false :: x) (extend r) t = o then
          (if outAdj n o = A ∧ halted o = true then (1 : ℝ≥0∞) else 0) else 0 := by
      intro o
      rw [M.iterDistAux_eq_cnt o t _ hx]
      by_cases h1 : outAdj n o = A
      · rw [if_pos h1, cnt, mul_comm]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases h2 : M.runFrom (false :: x) (extend r) t = o
        · rw [h2]; simp [h1]
        · simp [h2]
      · rw [if_neg h1]
        symm
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_)
        simp [h1]
    rw [tsum_congr e, ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    simp only [tsum_ite_eq_left]
    rw [CoinMachine.probBy, Finset.card_filter, ENNReal.div_eq_inv_mul, ENNReal.inv_pow]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [CoinMachine.after, run_eq_runFrom]
    by_cases h1 : halted (M.runFrom (false :: x) (extend r) t) = true <;>
      by_cases h2 : outAdj n (M.runFrom (false :: x) (extend r) t) = A <;> simp [h1, h2]
  rw [CoinMachine.outputProb, iSup_congr hprob, ← tsum_iSup_of_monotone]
  · refine tsum_congr fun o => ?_
    split_ifs
    · rfl
    · exact iSup_const
  · intro o
    split_ifs
    · exact Rand.iterDistAux_monotone M.kernel _ o
    · exact fun _ _ _ => le_rfl

/-- **Bridge, expected cost.** -/
theorem expectedCost_eq (x : Bits) (c : ℕ → ℕ) :
    M.expectedCost x c = Rand.iterCostLim M.kernel (fun s => (c s.length : ℝ≥0∞)) (false :: x) := by
  have hx : halted (false :: x) = false := rfl
  rw [CoinMachine.expectedCost, Rand.iterCostLim, ENNReal.tsum_eq_iSup_nat]
  refine iSup_congr fun N => ?_
  rw [M.iterCostAux_eq _ N _ hx]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [costCnt, ENNReal.div_eq_inv_mul, ← ENNReal.inv_pow, mul_comm]
  simp only [CoinMachine.after, run_eq_runFrom]

end CoinMachine

end RegularSampling
