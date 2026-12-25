/-
  Certified numerics on the machine: the β* algorithm (`BetaAlg`) as an HL program.

  Layout: 24 variables, 3 arrays (`y`, `u`, `u'`).
  `0 m, 1 2^Q, 2 N, 3 W, 4 2^W, 5 e_C, 6 L_q, 7 T, 8 t, 9 j, 10 s, 11 k, 12 lo, 13 h, 14 mid, 15 acc, 16 2^Q y_j,
  17 tmp, 18 flag, 19–23` the exponential's variables (`19` argument, `21` result).

  This file: the exponential block `expB` (the verified `expP`, renamed) and the comparator sum `gtP`, which computes
  `gT P u j mid` (`gtP_exec`).
-/
import RegularSampling.Machine.RM.HLExp
import RegularSampling.Machine.RM.HLRename
import RegularSampling.Machine.RM.HLFrame
import RegularSampling.Analysis.BetaAlg

namespace RegularSampling

namespace RM

namespace HL

open Num

/-- The variables of the exponential block. -/
def fE : Fin 7 → Fin 24 := ![19, 1, 2, 20, 21, 22, 23]

theorem fE_inj : Function.Injective fE := by decide

def gE : Fin 0 → Fin 3 := Fin.elim0

theorem gE_inj : Function.Injective gE := fun x => x.elim0

/-- `v21 := expFix Q v19 N` (with `v1 = 2^Q`, `v2 = N`). -/
def expBlk : HS 24 3 := expP.rename fE gE

theorem expBlk_exec (Q z N : ℕ) (σ : St 24 3) (h19 : σ.s 19 = z) (h1 : σ.s 1 = 2 ^ Q) (h2 : σ.s 2 = N) :
    (expBlk.exec σ).s 21 = expFix Q z N := by
  unfold expBlk
  rw [exec_rename fE_inj gE_inj]
  have := (expP_exec Q z N (pull fE gE σ) h19 h1 h2).1
  show Function.extend fE _ _ (fE 4) = _
  rw [fE_inj.extend_apply]
  exact this

/-! ### The comparator sum -/

/-- One term: if `k ≠ j`, `acc += 2^Q E/(e_C + E)` with `E = expFix Q (mid + u_k) N`. -/
def gtBody : HS 24 3 :=
  .seq (.op 18 .eq (.v 11) (.v 9))
    (.ite (.v 18) .skip
      (.seq (.get 17 1 (.v 11))
        (.seq (.op 19 .add (.v 14) (.v 17))
          (.seq expBlk
            (.seq (.op 17 .mul (.v 1) (.v 21))
              (.seq (.op 20 .add (.v 5) (.v 21))
                (.seq (.op 17 .div (.v 17) (.v 20))
                  (.op 15 .add (.v 15) (.v 17)))))))))

/-- `acc := gT P u j mid`. -/
def gtP : HS 24 3 := .seq (.op 15 .add (.c 0) (.c 0)) (.loop 11 (.v 0) gtBody)

/-- The inputs read by the comparator sum. -/
structure GtIn (P : BP) {m : ℕ} (u : Fin m → ℕ) (j : Fin m) (v : ℕ) (τ : St 24 3) : Prop where
  hm : τ.s 0 = m
  hQ : τ.s 1 = 2 ^ P.Q
  hN : τ.s 2 = P.N
  hC : τ.s 5 = eC P
  hj : τ.s 9 = j
  hv : τ.s 14 = v
  hu : ∀ i (hi : i < m), τ.A 1 i = u ⟨i, hi⟩

theorem GtIn.of_frame {P : BP} {m : ℕ} {u : Fin m → ℕ} {j : Fin m} {v : ℕ} {τ τ' : St 24 3} (h : GtIn P u j v τ)
    (h0 : τ'.s 0 = τ.s 0) (h1 : τ'.s 1 = τ.s 1) (h2 : τ'.s 2 = τ.s 2) (h5 : τ'.s 5 = τ.s 5)
    (h9 : τ'.s 9 = τ.s 9) (h14 : τ'.s 14 = τ.s 14) (hA : τ'.A 1 = τ.A 1) : GtIn P u j v τ' :=
  ⟨h0.trans h.hm, h1.trans h.hQ, h2.trans h.hN, h5.trans h.hC, h9.trans h.hj, h14.trans h.hv,
    fun i hi => by rw [hA]; exact h.hu i hi⟩

/-- The term of the comparator sum. -/
def gtTerm (P : BP) {m : ℕ} (u : Fin m → ℕ) (j : Fin m) (v k : ℕ) : ℕ :=
  if h : k < m then (if k = (j : ℕ) then 0 else lamFix P.Q (eC P) (expFix P.Q (v + u ⟨k, h⟩) P.N)) else 0

theorem gtBody_exec (P : BP) {m : ℕ} (u : Fin m → ℕ) (j : Fin m) (v : ℕ) (τ : St 24 3) (h : GtIn P u j v τ)
    (k : ℕ) (hk : k < m) (h11 : τ.s 11 = k) :
    (gtBody.exec τ).s 15 = τ.s 15 + gtTerm P u j v k ∧ GtIn P u j v (gtBody.exec τ) ∧
      (gtBody.exec τ).s 11 = k := by
  have fr : ∀ x : Fin 24, gtBody.wS x = false → (gtBody.exec τ).s x = τ.s x := fun x hx =>
    exec_s_frame x gtBody τ hx
  have frA : (gtBody.exec τ).A 1 = τ.A 1 := exec_A_frame 1 gtBody τ (by decide)
  refine ⟨?_, h.of_frame (fr 0 (by decide)) (fr 1 (by decide)) (fr 2 (by decide)) (fr 5 (by decide))
    (fr 9 (by decide)) (fr 14 (by decide)) frA, (fr 11 (by decide)).trans h11⟩
  unfold gtBody gtTerm
  rw [dif_pos hk]
  simp only [exec_seq, exec_op, exec_ite, Arg.eval_v, Arg.eval_c, Op.f, h11, h.hj]
  by_cases hkj : k = (j : ℕ)
  · have : ((k : ℤ) = ((j : ℕ) : ℤ)) := by rw [hkj]
    simp [setS, this, hkj]
  · have hne : ¬ ((k : ℤ) = ((j : ℕ) : ℤ)) := fun e => hkj (by exact_mod_cast e)
    simp only [hne, if_false, if_neg hkj, setS_s_self, ne_eq, not_true_eq_false]
    set τ1 := (HS.get 17 1 (Arg.v 11)).exec (setS τ 18 0) with hτ1
    have g17 : τ1.s 17 = u ⟨k, hk⟩ := by
      simp [τ1, setS, Function.update_apply, h11, h.hu k hk]
    have g14 : τ1.s 14 = v := by simp [τ1, setS, Function.update_apply, h.hv]
    have g15 : τ1.s 15 = τ.s 15 := by simp [τ1, setS, Function.update_apply]
    have g1 : τ1.s 1 = 2 ^ P.Q := by simp [τ1, setS, Function.update_apply, h.hQ]
    have g2 : τ1.s 2 = P.N := by simp [τ1, setS, Function.update_apply, h.hN]
    have g5 : τ1.s 5 = eC P := by simp [τ1, setS, Function.update_apply, h.hC]
    set τ2 := setS τ1 19 (τ1.s 14 + τ1.s 17) with hτ2
    have hE : (expBlk.exec τ2).s 21 = expFix P.Q (v + u ⟨k, hk⟩) P.N :=
      expBlk_exec P.Q (v + u ⟨k, hk⟩) P.N τ2 (by simp [τ2, g14, g17]) (by simp [τ2, setS, Function.update_apply, g1])
        (by simp [τ2, setS, Function.update_apply, g2])
    have f15 : (expBlk.exec τ2).s 15 = τ.s 15 := by
      rw [exec_s_frame 15 expBlk τ2 (by decide)]; simp [τ2, setS, Function.update_apply, g15]
    have f1 : (expBlk.exec τ2).s 1 = 2 ^ P.Q := by
      rw [exec_s_frame 1 expBlk τ2 (by decide)]; simp [τ2, setS, Function.update_apply, g1]
    have f5 : (expBlk.exec τ2).s 5 = eC P := by
      rw [exec_s_frame 5 expBlk τ2 (by decide)]; simp [τ2, setS, Function.update_apply, g5]
    simp only [setS_s_self, setS_s_ne _ (by decide : (15 : Fin 24) ≠ 17), setS_s_ne _ (by decide : (15 : Fin 24) ≠ 20),
      setS_s_ne _ (by decide : (17 : Fin 24) ≠ 20), setS_s_ne _ (by decide : (5 : Fin 24) ≠ 17),
      setS_s_ne _ (by decide : (21 : Fin 24) ≠ 17), hE, f15, f1, f5]
    unfold lamFix
    push_cast
    rw [add_comm ((eC P : ℕ) : ℤ), mul_comm ((2 : ℤ) ^ P.Q)]


theorem gtTerm_sum (P : BP) {m : ℕ} (u : Fin m → ℕ) (j : Fin m) (v : ℕ) :
    ∑ i ∈ Finset.range m, gtTerm P u j v i = gT P u j v := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => gtTerm P u j v i) m]
  unfold gT
  have e : ∀ k : Fin m, gtTerm P u j v k =
      if k = j then 0 else lamFix P.Q (eC P) (expFix P.Q (v + u k) P.N) := by
    intro k
    unfold gtTerm
    rw [dif_pos k.isLt]
    simp only [Fin.eta, Fin.val_eq_val]
  simp_rw [e]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.filter_ne' Finset.univ j]

/-- The loop invariant of the comparator sum. -/
def GtInv (P : BP) {m : ℕ} (u : Fin m → ℕ) (j : Fin m) (v : ℕ) (k : ℕ) (τ : St 24 3) : Prop :=
  GtIn P u j v τ ∧ τ.s 11 = k ∧ τ.s 15 = ∑ i ∈ Finset.range k, (gtTerm P u j v i : ℤ)

theorem gtP_exec (P : BP) {m : ℕ} (u : Fin m → ℕ) (j : Fin m) (v : ℕ) (σ : St 24 3) (h : GtIn P u j v σ) :
    (gtP.exec σ).s 15 = gT P u j v ∧ GtIn P u j v (gtP.exec σ) := by
  set σ1 := (HS.op 15 .add (.c 0) (.c 0) : HS 24 3).exec σ with hσ1
  have h1 : GtIn P u j v σ1 := h.of_frame (by simp [σ1, setS, Function.update_apply])
    (by simp [σ1, setS, Function.update_apply]) (by simp [σ1, setS, Function.update_apply])
    (by simp [σ1, setS, Function.update_apply]) (by simp [σ1, setS, Function.update_apply])
    (by simp [σ1, setS, Function.update_apply]) rfl
  have e : gtP.exec σ = (HS.loop 11 (.v 0) gtBody).exec σ1 := rfl
  have hN : ((Arg.v 0 : Arg 24).eval (setS σ1 11 0).s).toNat = m := by
    simp [setS, Function.update_apply, h1.hm]
  have h0 : GtInv P u j v 0 (setS σ1 11 0) := by
    refine ⟨h1.of_frame (by simp [setS, Function.update_apply]) (by simp [setS, Function.update_apply])
      (by simp [setS, Function.update_apply]) (by simp [setS, Function.update_apply])
      (by simp [setS, Function.update_apply]) (by simp [setS, Function.update_apply]) rfl, by simp, ?_⟩
    simp [σ1, setS, Function.update_apply, Op.f]
  have hres := loop_result 11 (.v 0) gtBody σ1 (GtInv P u j v) h0 (fun k τ hk hτ => by
    rw [hN] at hk
    obtain ⟨hin, h11, h15⟩ := hτ
    obtain ⟨e15, hin', e11⟩ := gtBody_exec P u j v τ hin k hk h11
    refine ⟨hin'.of_frame (by simp [HS.body, setS, Function.update_apply])
      (by simp [HS.body, setS, Function.update_apply]) (by simp [HS.body, setS, Function.update_apply])
      (by simp [HS.body, setS, Function.update_apply]) (by simp [HS.body, setS, Function.update_apply])
      (by simp [HS.body, setS, Function.update_apply]) rfl, ?_, ?_⟩
    · simp [HS.body, setS, e11]
    · simp only [HS.body, setS, Function.update_apply]
      simp only [show (15 : Fin 24) ≠ 11 by decide, if_false]
      rw [e15, h15, Finset.sum_range_succ])
  rw [hN, ← e] at hres
  obtain ⟨hin, -, h15⟩ := hres
  refine ⟨?_, hin⟩
  rw [h15, ← gtTerm_sum]
  push_cast
  rfl


/-! ### Bisection -/

/-- One step of the iterative bisection on `(lo, h)`. -/
def bisStep (cmp : ℕ → Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  if cmp (p.1 + p.2 / 2) then (p.1, p.2 / 2) else (p.1 + p.2 / 2, p.2 / 2)

theorem bisStep_iter (cmp : ℕ → Bool) : ∀ r lo, ((bisStep cmp)^[r] (lo, 2 ^ r)).1 = ibis cmp r lo
  | 0, lo => rfl
  | r + 1, lo => by
    rw [Function.iterate_succ_apply]
    have e : (2 : ℕ) ^ (r + 1) / 2 = 2 ^ r := by rw [pow_succ]; simp
    have : bisStep cmp (lo, 2 ^ (r + 1)) = if cmp (lo + 2 ^ r) then (lo, 2 ^ r) else (lo + 2 ^ r, 2 ^ r) := by
      simp only [bisStep, e]
    rw [this]
    by_cases hc : cmp (lo + 2 ^ r) = true
    · rw [if_pos hc, bisStep_iter cmp r lo]; simp [ibis, hc]
    · rw [if_neg hc, bisStep_iter cmp r (lo + 2 ^ r)]; simp [ibis, hc]

/-- The bisection body: `h := h/2; mid := lo + h; acc := gT(mid); if acc < 2^Q y_j then lo := mid`. -/
def bisBody : HS 24 3 :=
  .seq (.op 13 .div (.v 13) (.c 2))
    (.seq (.op 14 .add (.v 12) (.v 13))
      (.seq gtP
        (.seq (.op 18 .lt (.v 15) (.v 16))
          (.ite (.v 18) (.op 12 .add (.v 14) (.c 0)) .skip))))

/-- `lo := solT P y u j`. -/
def bisP : HS 24 3 :=
  .seq (.op 12 .add (.c 0) (.c 0)) (.seq (.op 13 .add (.v 4) (.c 0)) (.loop 10 (.v 3) bisBody))

/-- The inputs of the bisection. -/
structure BisIn (P : BP) {m : ℕ} (y u : Fin m → ℕ) (j : Fin m) (τ : St 24 3) : Prop where
  hm : τ.s 0 = m
  hQ : τ.s 1 = 2 ^ P.Q
  hN : τ.s 2 = P.N
  hW : τ.s 3 = P.W
  hH : τ.s 4 = 2 ^ P.W
  hC : τ.s 5 = eC P
  hj : τ.s 9 = j
  hy : τ.s 16 = 2 ^ P.Q * y j
  hu : ∀ i (hi : i < m), τ.A 1 i = u ⟨i, hi⟩

theorem BisIn.gt {P : BP} {m : ℕ} {y u : Fin m → ℕ} {j : Fin m} {τ : St 24 3} (h : BisIn P y u j τ) (v : ℕ)
    (hv : τ.s 14 = v) : GtIn P u j v τ := ⟨h.hm, h.hQ, h.hN, h.hC, h.hj, hv, h.hu⟩

theorem BisIn.of_frame {P : BP} {m : ℕ} {y u : Fin m → ℕ} {j : Fin m} {τ τ' : St 24 3} (h : BisIn P y u j τ)
    (fr : ∀ x : Fin 24, x ∈ ({0, 1, 2, 3, 4, 5, 9, 16} : Finset (Fin 24)) → τ'.s x = τ.s x)
    (hA : τ'.A 1 = τ.A 1) : BisIn P y u j τ' :=
  ⟨(fr 0 (by decide)).trans h.hm, (fr 1 (by decide)).trans h.hQ, (fr 2 (by decide)).trans h.hN,
    (fr 3 (by decide)).trans h.hW, (fr 4 (by decide)).trans h.hH, (fr 5 (by decide)).trans h.hC,
    (fr 9 (by decide)).trans h.hj, (fr 16 (by decide)).trans h.hy, fun i hi => by rw [hA]; exact h.hu i hi⟩

/-- The bisection invariant. -/
def BisInv (P : BP) {m : ℕ} (y u : Fin m → ℕ) (j : Fin m) (r : ℕ) (τ : St 24 3) : Prop :=
  BisIn P y u j τ ∧ τ.s 10 = r ∧ τ.s 12 = ((bisStep (cmpT P y u j))^[r] (0, 2 ^ P.W)).1 ∧
    τ.s 13 = ((bisStep (cmpT P y u j))^[r] (0, 2 ^ P.W)).2

theorem bisBody_exec (P : BP) {m : ℕ} (y u : Fin m → ℕ) (j : Fin m) (r : ℕ) (τ : St 24 3)
    (h : BisInv P y u j r τ) : BisInv P y u j (r + 1) (HS.body 10 bisBody τ) := by
  obtain ⟨hin, h10, h12, h13⟩ := h
  set lo := ((bisStep (cmpT P y u j))^[r] (0, 2 ^ P.W)).1
  set hh := ((bisStep (cmpT P y u j))^[r] (0, 2 ^ P.W)).2
  set τ1 := setS τ 13 (τ.s 13 / 2) with hτ1
  set τ2 := setS τ1 14 (τ1.s 12 + τ1.s 13) with hτ2
  have e13 : τ2.s 13 = (hh / 2 : ℕ) := by simp [τ2, τ1, setS, Function.update_apply, h13]
  have e12 : τ2.s 12 = lo := by simp [τ2, τ1, setS, Function.update_apply, h12]
  have e14 : τ2.s 14 = (lo + hh / 2 : ℕ) := by simp [τ2, τ1, setS, Function.update_apply, h12, h13]
  have hin2 : BisIn P y u j τ2 := hin.of_frame (fun x hx => by
    fin_cases hx <;> simp [τ2, τ1, setS, Function.update_apply]) rfl
  obtain ⟨g15, ghin⟩ := gtP_exec P u j (lo + hh / 2) τ2 (hin2.gt _ e14)
  set τ3 := gtP.exec τ2 with hτ3
  have f : ∀ x : Fin 24, gtP.wS x = false → τ3.s x = τ2.s x := fun x hx => exec_s_frame x gtP τ2 hx
  have fA : τ3.A = τ2.A := funext fun A => exec_A_frame A gtP τ2 (by fin_cases A <;> decide)
  have hin3 : BisIn P y u j τ3 := hin2.of_frame (fun x hx => f x (by fin_cases hx <;> decide)) (by rw [fA])
  have g12 : τ3.s 12 = lo := (f 12 (by decide)).trans e12
  have g13 : τ3.s 13 = (hh / 2 : ℕ) := (f 13 (by decide)).trans e13
  have g14 : τ3.s 14 = (lo + hh / 2 : ℕ) := (f 14 (by decide)).trans e14
  have g10 : τ3.s 10 = r := (f 10 (by decide)).trans (by simp [τ2, τ1, setS, Function.update_apply, h10])
  have hstep : (bisStep (cmpT P y u j))^[r + 1] (0, 2 ^ P.W) =
      if cmpT P y u j (lo + hh / 2) then (lo, hh / 2) else (lo + hh / 2, hh / 2) := by
    rw [Function.iterate_succ_apply']; rfl
  have hexec : bisBody.exec τ = (HS.ite (.v 18) (.op 12 .add (.v 14) (.c 0)) .skip).exec
      (setS τ3 18 (if τ3.s 15 < τ3.s 16 then 1 else 0)) := rfl
  have hcmp : cmpT P y u j (lo + hh / 2) = true ↔ ¬ (τ3.s 15 < τ3.s 16) := by
    rw [g15, hin3.hy]
    unfold cmpT
    simp only [decide_eq_true_eq, not_lt]
    norm_cast
  have hb : HS.body 10 bisBody τ = setS (bisBody.exec τ) 10 ((bisBody.exec τ).s 10 + 1) := rfl
  rw [hb, hexec]
  unfold BisInv
  rw [hstep]
  by_cases hc : cmpT P y u j (lo + hh / 2) = true
  · have hlt : ¬ (τ3.s 15 < τ3.s 16) := hcmp.1 hc
    simp only [hlt, if_false, if_pos hc, exec_ite, Arg.eval_v, setS_s_self, ne_eq, not_true_eq_false, exec_skip]
    refine ⟨hin3.of_frame (fun x hx => by fin_cases hx <;> simp [setS, Function.update_apply]) rfl, ?_, ?_, ?_⟩
    · simp [setS, Function.update_apply, g10]
    · simp [setS, Function.update_apply, g12]
    · simp [setS, Function.update_apply, g13]
  · have hlt : τ3.s 15 < τ3.s 16 := by
      by_contra hn; exact hc (hcmp.2 hn)
    simp only [hlt, if_true, if_neg hc, exec_ite, Arg.eval_v, setS_s_self, ne_eq, one_ne_zero, not_false_eq_true,
      exec_op, Arg.eval_c, Op.f, add_zero]
    refine ⟨hin3.of_frame (fun x hx => by fin_cases hx <;> simp [setS, Function.update_apply]) rfl, ?_, ?_, ?_⟩
    · simp [setS, Function.update_apply, g10]
    · simp [setS, Function.update_apply, g14]
    · simp [setS, Function.update_apply, g13]

theorem bisP_exec (P : BP) {m : ℕ} (y u : Fin m → ℕ) (j : Fin m) (σ : St 24 3) (h : BisIn P y u j σ) :
    (bisP.exec σ).s 12 = solT P y u j ∧ BisIn P y u j (bisP.exec σ) := by
  set σ1 := (HS.seq (.op 12 .add (.c 0) (.c 0)) (.op 13 .add (.v 4) (.c 0)) : HS 24 3).exec σ with hσ1
  have e : bisP.exec σ = (HS.loop 10 (.v 3) bisBody).exec σ1 := rfl
  have h1 : BisIn P y u j σ1 := h.of_frame (fun x hx => by
    fin_cases hx <;> simp [σ1, setS, Function.update_apply]) rfl
  have hN : ((Arg.v 3 : Arg 24).eval (setS σ1 10 0).s).toNat = P.W := by
    simp [setS, Function.update_apply, h1.hW]
  have h0 : BisInv P y u j 0 (setS σ1 10 0) := by
    refine ⟨h1.of_frame (fun x hx => by fin_cases hx <;> simp [setS, Function.update_apply]) rfl, by simp, ?_, ?_⟩
    · simp [σ1, setS, Function.update_apply, Op.f]
    · simp [σ1, setS, Function.update_apply, Op.f, h.hH]
  have hres := loop_result 10 (.v 3) bisBody σ1 (BisInv P y u j) h0 (fun r τ _ hτ => bisBody_exec P y u j r τ hτ)
  rw [hN, ← e] at hres
  obtain ⟨hin, -, h12, -⟩ := hres
  refine ⟨?_, hin⟩
  rw [h12, bisStep_iter]
  rfl


/-! ### A round -/

/-- Coordinate `j`: `u'_j := (u_j + solT P y u j)/2`. -/
def roundBody : HS 24 3 :=
  .seq (.get 17 0 (.v 9))
    (.seq (.op 16 .mul (.v 1) (.v 17))
      (.seq bisP
        (.seq (.get 17 1 (.v 9))
          (.seq (.op 17 .add (.v 17) (.v 12))
            (.seq (.op 17 .div (.v 17) (.c 2)) (.put 2 (.v 9) (.v 17)))))))

def copyBody : HS 24 3 := .seq (.get 17 2 (.v 9)) (.put 1 (.v 9) (.v 17))

/-- `u := stepT P y u`. -/
def roundP : HS 24 3 := .seq (.loop 9 (.v 0) roundBody) (.loop 9 (.v 0) copyBody)

/-- The inputs of a round. -/
structure RdIn (P : BP) {m : ℕ} (y : Fin m → ℕ) (τ : St 24 3) : Prop where
  hm : τ.s 0 = m
  hQ : τ.s 1 = 2 ^ P.Q
  hN : τ.s 2 = P.N
  hW : τ.s 3 = P.W
  hH : τ.s 4 = 2 ^ P.W
  hC : τ.s 5 = eC P
  hy : ∀ i (hi : i < m), τ.A 0 i = y ⟨i, hi⟩

theorem RdIn.of_frame {P : BP} {m : ℕ} {y : Fin m → ℕ} {τ τ' : St 24 3} (h : RdIn P y τ)
    (fr : ∀ x : Fin 24, x ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 24)) → τ'.s x = τ.s x)
    (hA : τ'.A 0 = τ.A 0) : RdIn P y τ' :=
  ⟨(fr 0 (by decide)).trans h.hm, (fr 1 (by decide)).trans h.hQ, (fr 2 (by decide)).trans h.hN,
    (fr 3 (by decide)).trans h.hW, (fr 4 (by decide)).trans h.hH, (fr 5 (by decide)).trans h.hC,
    fun i hi => by rw [hA]; exact h.hy i hi⟩

/-- The invariant of the coordinate loop. -/
def RdInv (P : BP) {m : ℕ} (y u : Fin m → ℕ) (k : ℕ) (τ : St 24 3) : Prop :=
  RdIn P y τ ∧ τ.s 9 = k ∧ (∀ i (hi : i < m), τ.A 1 i = u ⟨i, hi⟩) ∧
    ∀ i (hi : i < m), i < k → τ.A 2 i = stepT P y u ⟨i, hi⟩

theorem roundBody_exec (P : BP) {m : ℕ} (y u : Fin m → ℕ) (k : ℕ) (hk : k < m) (τ : St 24 3)
    (h : RdInv P y u k τ) : RdInv P y u (k + 1) (HS.body 9 roundBody τ) := by
  obtain ⟨hin, h9, hu, hun⟩ := h
  set j : Fin m := ⟨k, hk⟩
  set τ1 := (HS.seq (.get 17 0 (.v 9)) (.op 16 .mul (.v 1) (.v 17)) : HS 24 3).exec τ with hτ1
  have t9 : τ1.s 9 = k := by simp [τ1, setS, Function.update_apply, h9]
  have tA : τ1.A = τ.A := rfl
  have hb1 : BisIn P y u j τ1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, t9, ?_, fun i hi => by rw [tA]; exact hu i hi⟩
    · simp [τ1, setS, Function.update_apply, hin.hm]
    · simp [τ1, setS, Function.update_apply, hin.hQ]
    · simp [τ1, setS, Function.update_apply, hin.hN]
    · simp [τ1, setS, Function.update_apply, hin.hW]
    · simp [τ1, setS, Function.update_apply, hin.hH]
    · simp [τ1, setS, Function.update_apply, hin.hC]
    · simp [τ1, setS, Function.update_apply, h9, hin.hQ, hin.hy k hk, j, Op.f]
  obtain ⟨g12, hb2⟩ := bisP_exec P y u j τ1 hb1
  set τ2 := bisP.exec τ1 with hτ2
  have f : ∀ x : Fin 24, bisP.wS x = false → τ2.s x = τ1.s x := fun x hx => exec_s_frame x bisP τ1 hx
  have fA : τ2.A = τ.A := (funext fun A => exec_A_frame A bisP τ1 (by fin_cases A <;> decide)).trans tA
  have g9 : τ2.s 9 = k := (f 9 (by decide)).trans t9
  have hA1 : τ2.A 1 k = u j := by rw [fA]; exact hu k hk
  have hres : roundBody.exec τ = setA (setS (setS (setS τ2 17 (u j)) 17 (u j + solT P y u j)) 17
      (((u j : ℤ) + solT P y u j) / 2)) 2 k (((u j : ℤ) + solT P y u j) / 2) := by
    show (HS.seq (.get 17 1 (.v 9)) (.seq (.op 17 .add (.v 17) (.v 12))
      (.seq (.op 17 .div (.v 17) (.c 2)) (.put 2 (.v 9) (.v 17)))) : HS 24 3).exec τ2 = _
    simp only [exec_seq, exec_get, exec_op, exec_put, Arg.eval_v, Arg.eval_c, Op.f, g9, Int.toNat_natCast, hA1]
    simp [setS, Function.update_apply, g12, g9, Int.toNat_natCast]
  have hval : (((u j : ℤ) + solT P y u j) / 2) = (stepT P y u j : ℤ) := by
    unfold stepT; push_cast; rfl
  unfold RdInv
  simp only [HS.body, hres]
  refine ⟨hin.of_frame (fun x hx => ?_) ?_, ?_, ?_, ?_⟩
  · have e : τ2.s x = τ.s x := by
      rw [f x (by fin_cases hx <;> decide)]
      fin_cases hx <;> simp [τ1, setS, Function.update_apply]
    fin_cases hx <;> simp [setS, setA, Function.update_apply, e] <;> exact e
  · simp [setS, setA, Function.update_apply, fA]
  · simp [setS, setA, Function.update_apply, g9]
  · intro i hi
    simp [setS, setA, Function.update_apply, fA, hu i hi]
  · intro i hi hik
    by_cases hik' : i = k
    · subst hik'; simp [setS, setA, Function.update_apply, hval, j]
    · have : i < k := by omega
      simp [setS, setA, Function.update_apply, hik', fA, hun i hi this]

end HL

end RM

end RegularSampling
