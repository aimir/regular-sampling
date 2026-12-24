/-
  M5, layer F2: the coin machine of a compiled structured program. Its transition map is computable in linear time
  and no space, its output law is the law of the program's denotation on the raw input, and its expected cost is at
  most a constant times the cost of the denotation (size exponent 1).
-/
import RegularSampling.Machine.RM.CodeFlat
import RegularSampling.Machine.RM.Machine

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

variable {r P : ℕ}

theorem stepTo_enc (p : Prog r P) (c : Cfg r P) (b : Bool) :
    p.machine.stepTo c.enc b = Sum.map Cfg.enc (fun o => true :: o) (p.stepRM c b) := by
  simp only [CoinMachine.stepTo, machine_step_enc]
  cases p.stepRM c b with
  | inl c' => simp [encOut, halted_enc]
  | inr o => simp [encOut, halted]

theorem iterDistAux_sim (p : Prog r P) : ∀ (N : ℕ) (c : Cfg r P) (o : List Bool),
    iterDistAux p.machine.kernel N c.enc (true :: o) = iterDistAux p.kernel N c o
  | 0, c, o => rfl
  | N + 1, c, o => by
    rw [iterDistAux, CoinMachine.tsum_kernel, iterDistAux, Prog.kernel, tsum_coinKer, stepTo_enc, stepTo_enc]
    congr 2 <;>
    · cases p.stepRM c _ with
      | inl c' => exact iterDistAux_sim p N c' o
      | inr o' => simp

theorem iterDistAux_sim_zero (p : Prog r P) : ∀ (N : ℕ) (c : Cfg r P) (a : List Bool), (∀ o, a ≠ true :: o) →
    iterDistAux p.machine.kernel N c.enc a = 0
  | 0, c, a, _ => rfl
  | N + 1, c, a, ha => by
    rw [iterDistAux_succ', CoinMachine.tsum_kernel, stepTo_enc, stepTo_enc]
    have h : ∀ b, Sum.elim (fun s' => iterDistAux p.machine.kernel N s' a) (dl a)
        (Sum.map Cfg.enc (fun o => true :: o) (p.stepRM c b)) = 0 := by
      intro b
      cases p.stepRM c b with
      | inl c' => exact iterDistAux_sim_zero p N c' a ha
      | inr o' => simp only [Sum.map_inr, Sum.elim_inr, dl]; rw [if_neg (fun h => ha o' h.symm)]
    rw [h, h, mul_zero, add_zero]

theorem iterCostAux_sim (p : Prog r P) (K : Bits → ℝ≥0∞) : ∀ (N : ℕ) (c : Cfg r P),
    iterCostAux p.machine.kernel K N c.enc = iterCostAux p.kernel (fun c => K c.enc) N c
  | 0, c => rfl
  | N + 1, c => by
    rw [iterCostAux, CoinMachine.tsum_kernel, iterCostAux, Prog.kernel, tsum_coinKer, stepTo_enc, stepTo_enc]
    congr 3 <;>
    · cases p.stepRM c _ with
      | inl c' => exact iterCostAux_sim p K N c'
      | inr o' => simp

theorem iterCostAux_mono_K {σ α : Type} (D : σ → σ ⊕ α → ℝ≥0∞) {K K' : σ → ℝ≥0∞} (h : ∀ s, K s ≤ K' s) :
    ∀ N s, iterCostAux D K N s ≤ iterCostAux D K' N s
  | 0, s => le_rfl
  | N + 1, s => by
    rw [iterCostAux, iterCostAux]
    gcongr with x
    · exact h s
    · cases x with
      | inl s' => exact iterCostAux_mono_K D h N s'
      | inr _ => exact le_rfl

theorem iterCostAux_mul {σ α : Type} (D : σ → σ ⊕ α → ℝ≥0∞) (K : σ → ℝ≥0∞) (κ : ℝ≥0∞) :
    ∀ N s, iterCostAux D (fun s => κ * K s) N s = κ * iterCostAux D K N s
  | 0, s => by simp [iterCostAux]
  | N + 1, s => by
    rw [iterCostAux, iterCostAux, mul_add, ← ENNReal.tsum_mul_left]
    congr 1
    refine tsum_congr fun x => ?_
    cases x with
    | inl s' => simp only [Sum.elim_inl]; rw [iterCostAux_mul D K κ N s']; ring
    | inr _ => simp

theorem length_flatten (cols : List (Col r)) : (flatten cols).length = r * cols.length := by
  induction cols with
  | nil => simp [flatten]
  | cons c cs ih =>
    simp only [flatten, List.flatMap_cons, List.length_append, colBits, List.length_ofFn] at ih ⊢
    rw [ih, List.length_cons]; ring

theorem length_enc (c : Cfg r P) : c.enc.length = 3 + P + r * c.cols.length := by
  simp only [Cfg.enc, header, pcBits, List.length_append, List.length_cons, List.length_ofFn, length_flatten]
  ring

/-- **The coin machine of a compiled program.** -/
theorem code_machine (C : Code r) (o : Fin r) (hP : C.size < 2 ^ P) :
    ∃ (T : Polynomial ℕ) (κ : ℕ),
      Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength (C.compile o P).machine.step encBits encBits
        (fun ℓ => T.eval ℓ) (fun ℓ => (0 : Polynomial ℕ).eval ℓ) ∧
      ∀ x : Bits, (∀ b, marker (b :: false :: x) = false) →
        (∀ n A, (C.compile o P).machine.outputProb x n A =
          ∑' y, (C.den (x.map rawCol)).dist y * (if outAdj n (true :: y.map (· o)) = A then 1 else 0)) ∧
        (C.compile o P).machine.expectedCost x (fun ℓ => T.eval (ℓ + 1) + 1) ≤
          κ * ((x.length + 1 : ℝ≥0∞) + (C.den (x.map rawCol)).cost 1 +
            ∑' y, (C.den (x.map rawCol)).dist y * (y.length + 1 : ℝ≥0∞)) := by
  classical
  set p := C.compile o P
  obtain ⟨C₀, hC₀⟩ := machine_computable p
  refine ⟨Polynomial.C C₀ * Polynomial.X + Polynomial.C C₀, C₀ * (5 + P + r) + 1, ?_, fun x hx => ?_⟩
  · simpa [Polynomial.eval_add, Polynomial.eval_mul] using hC₀
  set c₀ : Cfg r P := ⟨Code.toPc P 0, x.map rawCol⟩
  have hinit : (initCfg x : Cfg r P) = c₀ := by
    simp only [initCfg, c₀]; congr 1
  have hraw : ∀ b, p.machine.stepTo (false :: x) b = .inl c₀.enc := by
    intro b
    simp only [CoinMachine.stepTo, machine_step_raw p b x (hx b), hinit, halted_enc]
    rfl
  constructor
  · intro n A
    rw [CoinMachine.outputProb_eq]
    have h1 : ∀ a, iterLim p.machine.kernel (false :: x) a = iterLim p.machine.kernel c₀.enc a := by
      intro a
      rw [iterLim_fix, stepOp_eq, CoinMachine.tsum_kernel, hraw, hraw]
      exact half_add_half _
    have h2 : ∀ a, iterLim p.machine.kernel c₀.enc a = ∑' y, if true :: y = a then iterLim p.kernel c₀ y else 0 := by
      intro a
      by_cases ha : ∃ o, a = true :: o
      · obtain ⟨o', rfl⟩ := ha
        rw [tsum_eq_single o' (fun y hy => if_neg (fun h => hy (List.cons_injective h))), if_pos rfl]
        exact iSup_congr fun N => iterDistAux_sim p N c₀ o'
      · push_neg at ha
        rw [ENNReal.tsum_eq_zero.mpr (fun y => if_neg (fun h => ha y h.symm))]
        exact (iSup_congr fun N => iterDistAux_sim_zero p N c₀ a ha).trans iSup_const
    simp_rw [h1, h2]
    have h3 : ∀ y, iterLim p.kernel c₀ y = ∑' z, (C.den (x.map rawCol)).dist z * dl y (z.map (· o)) :=
      fun y => Code.iterLim_compile C o hP _ y
    have h4 : ∀ a, (if outAdj n a = A then ∑' y, (if true :: y = a then iterLim p.kernel c₀ y else 0) else 0) =
        ∑' y, if true :: y = a then (if outAdj n (true :: y) = A then iterLim p.kernel c₀ y else 0) else 0 := by
      intro a
      by_cases hA : outAdj n a = A
      · rw [if_pos hA]
        refine tsum_congr fun y => ?_
        by_cases hy : true :: y = a
        · rw [if_pos hy, if_pos hy, if_pos (hy ▸ hA)]
        · rw [if_neg hy, if_neg hy]
      · rw [if_neg hA]
        symm
        refine ENNReal.tsum_eq_zero.mpr fun y => ?_
        by_cases hy : true :: y = a
        · rw [if_pos hy, if_neg (hy ▸ hA)]
        · rw [if_neg hy]
    simp_rw [h4]
    rw [ENNReal.tsum_comm]
    simp_rw [CoinMachine.tsum_ite_eq_left, h3]
    have h5 : ∀ y, (if outAdj n (true :: y) = A then ∑' z, (C.den (x.map rawCol)).dist z * dl y (z.map (· o))
        else 0) = ∑' z, (C.den (x.map rawCol)).dist z * (dl y (z.map (· o)) *
          (if outAdj n (true :: y) = A then 1 else 0)) := by
      intro y
      split_ifs <;> simp
    simp_rw [h5]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun z => ?_
    rw [ENNReal.tsum_mul_left, tsum_dl]
  · rw [CoinMachine.expectedCost_eq, iterCostLim_fix, costOp, CoinMachine.tsum_kernel, hraw, hraw]
    simp only [Sum.elim_inl]
    rw [half_add_half]
    set κ : ℕ := C₀ * (5 + P + r) + 1
    have hK : ∀ c : Cfg r P, ((Polynomial.C C₀ * Polynomial.X + Polynomial.C C₀).eval (c.enc.length + 1) + 1 : ℕ)
        ≤ κ * (c.cols.length + 1) := by
      intro c
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, length_enc]
      set L := c.cols.length
      have : κ * (L + 1) = C₀ * (3 + P + r * L + 1) + C₀ + 1 + (C₀ * (5 + P) * L + C₀ * r + L) := by
        simp only [κ]; ring
      omega
    have hK0 : ((Polynomial.C C₀ * Polynomial.X + Polynomial.C C₀).eval ((false :: x).length + 1) + 1 : ℕ)
        ≤ κ * (x.length + 1) := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, List.length_cons]
      set X := x.length
      have : κ * (X + 1) = C₀ * (X + 1 + 1) + C₀ + 1 + (C₀ * (4 * X + 2) + C₀ * (P + r) * (X + 1) + X) := by
        simp only [κ]; ring
      omega
    have hc : iterCostLim p.machine.kernel (fun s => ((Polynomial.C C₀ * Polynomial.X +
        Polynomial.C C₀).eval (s.length + 1) + 1 : ℕ)) c₀.enc ≤
        κ * iterCostLim p.kernel (fun c => (c.cols.length + 1 : ℝ≥0∞)) c₀ := by
      unfold iterCostLim
      rw [ENNReal.mul_iSup]
      refine iSup_mono fun N => ?_
      rw [iterCostAux_sim, ← iterCostAux_mul]
      refine iterCostAux_mono_K _ (fun c => ?_) N c₀
      exact_mod_cast hK c
    have hc' : iterCostLim p.machine.kernel (fun s => ((Polynomial.C C₀ * Polynomial.X +
        Polynomial.C C₀).eval (s.length + 1) + 1 : ℕ)) c₀.enc ≤ κ * ((C.den (x.map rawCol)).cost 1 +
          ∑' y, (C.den (x.map rawCol)).dist y * (y.length + 1 : ℝ≥0∞)) := by
      refine hc.trans ?_
      gcongr
      exact Code.iterCostLim_compile C o hP _
    have h0 : (((Polynomial.C C₀ * Polynomial.X + Polynomial.C C₀).eval ((false :: x).length + 1) + 1 : ℕ) :
        ℝ≥0∞) ≤ κ * (x.length + 1 : ℝ≥0∞) := by exact_mod_cast hK0
    refine le_trans (add_le_add h0 hc') (le_of_eq ?_)
    rw [← mul_add]; ring

end RM

end RegularSampling
