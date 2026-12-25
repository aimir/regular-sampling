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

end HL

end RM

end RegularSampling
