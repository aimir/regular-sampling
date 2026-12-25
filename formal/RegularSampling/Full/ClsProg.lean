/-
  M5, classification: the LOOP program.

  The working state is `Fin.append (rdS …) (clsR …)`: the residual-degree program's 12 registers (inputs `n, d, E, A`,
  the vertex `j`, its residual degree), then 17 working registers. The program counts `m`, computes `Q, M₁, P, R̄, S̄`,
  loops over the vertices (for each residual `j`: its residual degree by `rdL`, then the severe, out-of-band and
  deviation indicators), computes `⌊log₂ n⌋`, and writes the type code (`codeOf` of `ClsMath`).
-/
import RegularSampling.Full.ClsMath
import RegularSampling.Machine.RM.NodeResDeg
import RegularSampling.Machine.RM.LSKit
import RegularSampling.Machine.RM.RSHuberLayout

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp

noncomputable section

/-- The classification's working registers: the code, `m, Q, M₁, P, R̄, S̄`, the three counts, the bit and power of the vertex loop, the log loop, temporaries. -/
def clsR (out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 : ℕ) : Fin 17 → ℕ := ![out, m, Q, M1, P, Rb, Sb, ns, ni, nd, eb, pj, lg, pw, t1, t2, t3]

section clsRLemmas
variable (out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 v : ℕ)
@[simp] theorem clsR_0 : clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 0 = out := rfl
@[simp] theorem clsR_1 : clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 1 = m := rfl
@[simp] theorem clsR_2 : clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 2 = Q := rfl
@[simp] theorem clsR_3 : clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 3 = M1 := rfl
@[simp] theorem clsR_4 : clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 4 = P := rfl
@[simp] theorem clsR_5 : clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 5 = Rb := rfl
@[simp] theorem clsR_6 : clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 6 = Sb := rfl
@[simp] theorem clsR_7 : clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 7 = ns := rfl
@[simp] theorem clsR_8 : clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 8 = ni := rfl
@[simp] theorem clsR_9 : clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 9 = nd := rfl
@[simp] theorem clsR_10 : clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 10 = eb := rfl
@[simp] theorem clsR_11 : clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 11 = pj := rfl
@[simp] theorem clsR_12 : clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 12 = lg := rfl
@[simp] theorem clsR_13 : clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 13 = pw := rfl
@[simp] theorem clsR_14 : clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 14 = t1 := rfl
@[simp] theorem clsR_15 : clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 15 = t2 := rfl
@[simp] theorem clsR_16 : clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 16 = t3 := rfl
@[simp] theorem clsR_u0 : Function.update (clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3) 0 v = clsR v m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem clsR_u1 : Function.update (clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3) 1 v = clsR out v Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem clsR_u2 : Function.update (clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3) 2 v = clsR out m v M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem clsR_u3 : Function.update (clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3) 3 v = clsR out m Q v P Rb Sb ns ni nd eb pj lg pw t1 t2 t3 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem clsR_u4 : Function.update (clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3) 4 v = clsR out m Q M1 v Rb Sb ns ni nd eb pj lg pw t1 t2 t3 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem clsR_u5 : Function.update (clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3) 5 v = clsR out m Q M1 P v Sb ns ni nd eb pj lg pw t1 t2 t3 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem clsR_u6 : Function.update (clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3) 6 v = clsR out m Q M1 P Rb v ns ni nd eb pj lg pw t1 t2 t3 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem clsR_u7 : Function.update (clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3) 7 v = clsR out m Q M1 P Rb Sb v ni nd eb pj lg pw t1 t2 t3 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem clsR_u8 : Function.update (clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3) 8 v = clsR out m Q M1 P Rb Sb ns v nd eb pj lg pw t1 t2 t3 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem clsR_u9 : Function.update (clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3) 9 v = clsR out m Q M1 P Rb Sb ns ni v eb pj lg pw t1 t2 t3 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem clsR_u10 : Function.update (clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3) 10 v = clsR out m Q M1 P Rb Sb ns ni nd v pj lg pw t1 t2 t3 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem clsR_u11 : Function.update (clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3) 11 v = clsR out m Q M1 P Rb Sb ns ni nd eb v lg pw t1 t2 t3 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem clsR_u12 : Function.update (clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3) 12 v = clsR out m Q M1 P Rb Sb ns ni nd eb pj v pw t1 t2 t3 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem clsR_u13 : Function.update (clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3) 13 v = clsR out m Q M1 P Rb Sb ns ni nd eb pj lg v t1 t2 t3 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem clsR_u14 : Function.update (clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3) 14 v = clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw v t2 t3 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem clsR_u15 : Function.update (clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3) 15 v = clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 v t3 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem clsR_u16 : Function.update (clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 t3) 16 v = clsR out m Q M1 P Rb Sb ns ni nd eb pj lg pw t1 t2 v := by
  funext j; fin_cases j <;> rfl
end clsRLemmas

/-! ### Registers and expression helpers -/

abbrev rR (i : Fin 12) : Fin (12 + 17) := Fin.castAdd 17 i
abbrev cR (i : Fin 17) : Fin (12 + 17) := Fin.natAdd 12 i

/-- The working state. -/
def wS (r : Fin 12 → ℕ) (c : Fin 17 → ℕ) : Fin (12 + 17) → ℕ := Fin.append r c

@[simp] theorem wS_rR (r : Fin 12 → ℕ) (c : Fin 17 → ℕ) (i : Fin 12) : wS r c (rR i) = r i := by simp [wS, rR]
@[simp] theorem wS_cR (r : Fin 12 → ℕ) (c : Fin 17 → ℕ) (i : Fin 17) : wS r c (cR i) = c i := by simp [wS, cR]
@[simp] theorem wS_upd_rR (r : Fin 12 → ℕ) (c : Fin 17 → ℕ) (i : Fin 12) (x : ℕ) :
    Function.update (wS r c) (rR i) x = wS (Function.update r i x) c := update_append_castAdd r c i x
@[simp] theorem wS_upd_cR (r : Fin 12 → ℕ) (c : Fin 17 → ℕ) (i : Fin 17) (x : ℕ) :
    Function.update (wS r c) (cR i) x = wS r (Function.update c i x) := update_append_natAdd r c i x

section Expr
variable {a : ℕ}

def ev (i : Fin a) : RM.LE a := .var i
def ec (k : ℕ) : RM.LE a := .const k
def eadd (x y : RM.LE a) : RM.LE a := .bin .add x y
def esub (x y : RM.LE a) : RM.LE a := .bin .sub x y
def emul (x y : RM.LE a) : RM.LE a := .bin .mul x y
def ediv (x y : RM.LE a) : RM.LE a := .bin .div x y
def emod (x y : RM.LE a) : RM.LE a := .bin .mod x y
def elt (x y : RM.LE a) : RM.LE a := .bin .lt x y
/-- `[0 < x]`, `[x = 0]`, `[x ≤ y]`, three-way or/and of indicators. -/
def epos (x : RM.LE a) : RM.LE a := elt (ec 0) x
def eeqz (x : RM.LE a) : RM.LE a := esub (ec 1) (epos x)
def ele (x y : RM.LE a) : RM.LE a := elt x (eadd y (ec 1))
def eor3 (x y z : RM.LE a) : RM.LE a := epos (eadd (eadd x y) z)
def eand3 (x y z : RM.LE a) : RM.LE a := emul (emul x y) z

variable (σ : Fin a → ℕ)
@[simp] theorem ev_eval (i : Fin a) : (ev i).eval σ = σ i := rfl
@[simp] theorem ec_eval (k : ℕ) : (ec k : RM.LE a).eval σ = k := rfl
@[simp] theorem eadd_eval (x y : RM.LE a) : (eadd x y).eval σ = x.eval σ + y.eval σ := rfl
@[simp] theorem esub_eval (x y : RM.LE a) : (esub x y).eval σ = x.eval σ - y.eval σ := rfl
@[simp] theorem emul_eval (x y : RM.LE a) : (emul x y).eval σ = x.eval σ * y.eval σ := rfl
@[simp] theorem ediv_eval (x y : RM.LE a) : (ediv x y).eval σ = x.eval σ / y.eval σ := rfl
@[simp] theorem emod_eval (x y : RM.LE a) : (emod x y).eval σ = x.eval σ % y.eval σ := rfl
@[simp] theorem elt_eval (x y : RM.LE a) : (elt x y).eval σ = (decide (x.eval σ < y.eval σ)).toNat := rfl
@[simp] theorem epos_eval (x : RM.LE a) : (epos x).eval σ = (decide (x.eval σ ≠ 0)).toNat := by
  simp only [epos, elt_eval, ec_eval]; congr 2; exact propext Nat.pos_iff_ne_zero
@[simp] theorem eeqz_eval (x : RM.LE a) : (eeqz x).eval σ = (decide (x.eval σ = 0)).toNat := by
  simp only [eeqz, esub_eval, ec_eval, epos_eval]; by_cases h : x.eval σ = 0 <;> simp [h]
@[simp] theorem ele_eval (x y : RM.LE a) : (ele x y).eval σ = (decide (x.eval σ ≤ y.eval σ)).toNat := by
  simp only [ele, elt_eval, eadd_eval, ec_eval]; congr 2; exact propext Nat.lt_succ_iff

theorem or3_toNat (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] :
    (decide ((decide p).toNat + (decide q).toNat + (decide r).toNat ≠ 0)).toNat = (decide (p ∨ q ∨ r)).toNat := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]

theorem and3_toNat (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] :
    (decide p).toNat * (decide q).toNat * (decide r).toNat = (decide (p ∧ q ∧ r)).toNat := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]

@[simp] theorem eor3_eval (x y z : RM.LE a) : (eor3 x y z).eval σ = (decide (x.eval σ + y.eval σ + z.eval σ ≠ 0)).toNat := by
  simp [eor3]
@[simp] theorem eand3_eval (x y z : RM.LE a) : (eand3 x y z).eval σ = x.eval σ * y.eval σ * z.eval σ := rfl

end Expr

/-! ### The indicators -/

section Ind
variable (Θ : FullParams)

/-- `[severe]` from the registers `y, Q, M₁, P, R̄, S̄`. -/
def sevE : RM.LE (12 + 17) :=
  eor3 (eor3 (eeqz (ev (cR 2))) (eeqz (ev (cR 4)))
      (elt (emul (emul (ev (rR 5)) (ev (cR 2))) (ec (2 * qd Θ.ε))) (emul (ec (qn Θ.ε)) (ev (cR 4)))))
    (eand3 (epos (ev (cR 2))) (epos (ev (cR 4)))
      (elt (emul (ec (2 * qn Θ.K)) (ev (cR 4))) (emul (emul (ev (rR 5)) (ev (cR 2))) (ec (qd Θ.K)))))
    (eor3 (eeqz (ev (cR 5))) (elt (ev (cR 3)) (ev (rR 5)))
      (elt (emul (emul (esub (ev (cR 3)) (ev (rR 5))) (ev (cR 6))) (ec (2 * qd Θ.ε))) (emul (ec (qn Θ.ε)) (ev (cR 5)))))

/-- `[in band]`. -/
def inbE : RM.LE (12 + 17) :=
  eand3 (eand3 (epos (ev (cR 2))) (epos (ev (cR 4)))
      (ele (emul (ec (qn Θ.ε)) (ev (cR 4))) (emul (emul (ev (rR 5)) (ev (cR 2))) (ec (qd Θ.ε)))))
    (eor3 (eeqz (ev (cR 2))) (eeqz (ev (cR 4)))
      (ele (emul (emul (ev (rR 5)) (ev (cR 2))) (ec (qd Θ.K))) (emul (ec (qn Θ.K)) (ev (cR 4)))))
    (eand3 (epos (ev (cR 5))) (ele (ev (rR 5)) (ev (cR 3)))
      (ele (emul (ec (qn Θ.ε)) (ev (cR 5))) (emul (emul (esub (ev (cR 3)) (ev (rR 5))) (ev (cR 6))) (ec (qd Θ.ε)))))

/-- `[deviant]` (threshold `η_Z D`). -/
def devE : RM.LE (12 + 17) :=
  eadd (emul (eeqz (ev (cR 2))) (epos (ev (rR 5))))
    (emul (epos (ev (cR 2))) (elt (emul (ec (qn Θ.ηZ)) (ev (cR 4)))
      (emul (ec (qd Θ.ηZ)) (eadd (esub (emul (ev (rR 5)) (ev (cR 2))) (ev (cR 4)))
        (esub (ev (cR 4)) (emul (ev (rR 5)) (ev (cR 2))))))))

variable {Θ} (σ : Fin (12 + 17) → ℕ) {n d m y : ℕ} (hy : σ (rR 5) = y) (hQ : σ (cR 2) = n - 1)
  (hM : σ (cR 3) = m - 1) (hP : σ (cR 4) = d * (m - 1)) (hR : σ (cR 5) = Rb n d m) (hS : σ (cR 6) = Sb n)
include hy hQ hM hP hR hS

theorem sevE_eval : (sevE Θ).eval σ = (decide (Θ.sevN n d m y)).toNat := by
  simp only [sevE, eor3_eval, eand3_eval, eeqz_eval, epos_eval, elt_eval, emul_eval, ev_eval, ec_eval, esub_eval,
    hy, hQ, hM, hP, hR, hS, or3_toNat, and3_toNat]
  rfl

theorem inbE_eval : (inbE Θ).eval σ = (decide (Θ.inBandN n d m y)).toNat := by
  simp only [inbE, eor3_eval, eand3_eval, eeqz_eval, epos_eval, ele_eval, emul_eval, ev_eval, ec_eval, esub_eval,
    hy, hQ, hM, hP, hR, hS, or3_toNat, and3_toNat]
  rfl

theorem devE_eval : (devE Θ).eval σ = (decide (devN Θ.ηZ 0 n d m y)).toNat := by
  simp only [devE, eadd_eval, eeqz_eval, epos_eval, elt_eval, emul_eval, ev_eval, ec_eval, esub_eval, hy, hQ, hP]
  unfold devN absN
  by_cases h : n - 1 = 0
  · simp [h, Nat.pos_iff_ne_zero]
  · simp [h]

end Ind

/-! ### Counting the residual vertices -/

/-- One step of the count: `eb = [j ∈ E]`, `m += 1 − eb`, `pj := 2 pj`. -/
def mBody : LS (12 + 17) :=
  .seq (.assign (cR 10) (emod (ediv (ev (rR 2)) (ev (cR 11))) (ec 2)))
  (.seq (.assign (cR 1) (eadd (ev (cR 1)) (esub (ec 1) (ev (cR 10)))))
  (.seq (.assign (cR 11) (emul (ec 2) (ev (cR 11)))) (.assign (cR 10) (ec 0))))

/-- The number of zero bits of `E` below `t`. -/
def zc (E t : ℕ) : ℕ := ∑ j ∈ Finset.range t, (1 - (E / 2 ^ j) % 2)

theorem exec_mBody (r : Fin 12 → ℕ) (k t : ℕ) :
    mBody.exec (wS r (clsR 0 k 0 0 0 0 0 0 0 0 0 (2 ^ t) 0 0 0 0 0)) =
      wS r (clsR 0 (k + (1 - (r 2 / 2 ^ t) % 2)) 0 0 0 0 0 0 0 0 0 (2 ^ (t + 1)) 0 0 0 0 0) := by
  simp only [mBody, LS.exec, ev, ec, emod, ediv, eadd, esub, emul, LE.eval, BOp.f, wS_rR, wS_cR, wS_upd_cR,
    clsR_10, clsR_1, clsR_11, clsR_u10, clsR_u1, clsR_u11, pow_succ]
  congr 2; ring

theorem iter_mBody (r : Fin 12 → ℕ) : ∀ t, mBody.exec^[t] (wS r (clsR 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0)) =
    wS r (clsR 0 (zc (r 2) t) 0 0 0 0 0 0 0 0 0 (2 ^ t) 0 0 0 0 0) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, exec_mBody, zc, zc, Finset.sum_range_succ]

theorem zc_encE {n : ℕ} (v : RegNode n) : zc (encE v.E) n = v.m := by
  unfold zc RegNode.m RegNode.residual
  rw [Finset.card_eq_sum_ones, Finset.sdiff_eq_filter, Finset.sum_filter]
  rw [← Fin.sum_univ_eq_sum_range (fun j => 1 - (encE v.E / 2 ^ j) % 2) n]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [encE_bit]
  by_cases h : j ∈ v.E <;> simp [h]

/-! ### The vertex loop -/

section Main
variable (Θ : FullParams)

/-- A residual vertex: its residual degree (`rdL`), then the three counts. -/
def resid : LS (12 + 17) :=
  .seq (rdL.rename rR)
  (.seq (.assign (cR 7) (eadd (ev (cR 7)) (sevE Θ)))
  (.seq (.assign (cR 8) (eadd (ev (cR 8)) (esub (ec 1) (inbE Θ))))
  (.seq (.assign (cR 9) (eadd (ev (cR 9)) (devE Θ))) (.assign (rR 5) (ec 0)))))

/-- One step of the vertex loop. -/
def mainBody : LS (12 + 17) :=
  .seq (.assign (cR 10) (emod (ediv (ev (rR 2)) (ev (cR 11))) (ec 2)))
  (.seq (.ite (ev (cR 10)) .skip (resid Θ))
  (.seq (.assign (rR 4) (eadd (ev (rR 4)) (ec 1)))
  (.seq (.assign (cR 11) (emul (ec 2) (ev (cR 11)))) (.assign (cR 10) (ec 0)))))

/-- The state of the vertex loop at vertex `t`. -/
def mS (n d E A t m s i dd pj : ℕ) : Fin (12 + 17) → ℕ :=
  wS (rdS n d E A t 0 0 0 0 0 0 0) (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) s i dd 0 pj 0 0 0 0 0)

/-- The residual degree computed by `rdL`. -/
def yv (n d E A t : ℕ) : ℕ := d - rdC E A n t n

theorem rR_injective : Function.Injective rR := Fin.castAdd_injective 12 17

theorem exec_rdL_ren (r : Fin 12 → ℕ) (c : Fin 17 → ℕ) :
    (rdL.rename rR).exec (wS r c) = wS (rdL.exec r) c := by
  rw [LS.exec_rename rR_injective, show wS r c ∘ rR = r from append_comp_castAdd' r c]
  exact merge_castAdd _ _ _

theorem exec_resid (n d E A t m s i dd pj : ℕ) :
    (resid Θ).exec (wS (rdS n d E A t 0 0 0 0 0 0 0)
      (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) s i dd 0 pj 0 0 0 0 0)) =
      mS n d E A t m (s + (decide (Θ.sevN n d m (yv n d E A t))).toNat)
        (i + (1 - (decide (Θ.inBandN n d m (yv n d E A t))).toNat))
        (dd + (decide (devN Θ.ηZ 0 n d m (yv n d E A t))).toNat) pj := by
  set y := yv n d E A t with hyv
  set sv := (decide (Θ.sevN n d m y)).toNat
  set iv := (decide (Θ.inBandN n d m y)).toNat
  set dv := (decide (devN Θ.ηZ 0 n d m y)).toNat
  set r := rdS n d E A t y 0 0 0 0 0 0 with hr
  have h0 : rdL.exec (rdS n d E A t 0 0 0 0 0 0 0) = r := by rw [exec_rdL]; rfl
  have key : ∀ (s' i' dd' : ℕ), (wS r (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) s' i' dd' 0 pj 0 0 0 0 0))
      (rR 5) = y ∧ (wS r (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) s' i' dd' 0 pj 0 0 0 0 0)) (cR 2) = n - 1 ∧
      (wS r (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) s' i' dd' 0 pj 0 0 0 0 0)) (cR 3) = m - 1 ∧
      (wS r (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) s' i' dd' 0 pj 0 0 0 0 0)) (cR 4) = d * (m - 1) ∧
      (wS r (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) s' i' dd' 0 pj 0 0 0 0 0)) (cR 5) = Rb n d m ∧
      (wS r (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) s' i' dd' 0 pj 0 0 0 0 0)) (cR 6) = Sb n := by
    intro s' i' dd'; simp [hr]
  unfold resid
  rw [LS.exec, exec_rdL_ren, h0]
  -- the three counts, one assignment at a time
  have s1 : (LS.assign (cR 7) (eadd (ev (cR 7)) (sevE Θ))).exec
      (wS r (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) s i dd 0 pj 0 0 0 0 0)) =
      wS r (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) (s + sv) i dd 0 pj 0 0 0 0 0) := by
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key s i dd
    simp only [LS.exec, eadd_eval, ev_eval, sevE_eval (Θ := Θ) _ k1 k2 k3 k4 k5 k6, wS_cR, clsR_7, wS_upd_cR,
      clsR_u7]
    rfl
  have s2 : (LS.assign (cR 8) (eadd (ev (cR 8)) (esub (ec 1) (inbE Θ)))).exec
      (wS r (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) (s + sv) i dd 0 pj 0 0 0 0 0)) =
      wS r (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) (s + sv) (i + (1 - iv)) dd 0 pj 0 0 0 0 0) := by
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key (s + sv) i dd
    simp only [LS.exec, eadd_eval, esub_eval, ec_eval, ev_eval, inbE_eval (Θ := Θ) _ k1 k2 k3 k4 k5 k6, wS_cR,
      clsR_8, wS_upd_cR, clsR_u8]
    rfl
  have s3 : (LS.assign (cR 9) (eadd (ev (cR 9)) (devE Θ))).exec
      (wS r (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) (s + sv) (i + (1 - iv)) dd 0 pj 0 0 0 0 0)) =
      wS r (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) (s + sv) (i + (1 - iv)) (dd + dv) 0 pj 0 0 0 0 0) := by
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key (s + sv) (i + (1 - iv)) dd
    simp only [LS.exec, eadd_eval, ev_eval, devE_eval (Θ := Θ) _ k1 k2 k3 k4 k5 k6, wS_cR, clsR_9, wS_upd_cR,
      clsR_u9]
    rfl
  show (LS.assign (rR 5) (ec 0)).exec ((LS.assign (cR 9) (eadd (ev (cR 9)) (devE Θ))).exec
    ((LS.assign (cR 8) (eadd (ev (cR 8)) (esub (ec 1) (inbE Θ)))).exec
      ((LS.assign (cR 7) (eadd (ev (cR 7)) (sevE Θ))).exec _))) = _
  rw [s1, s2, s3]
  simp only [LS.exec, ec_eval, wS_upd_rR, hr, rdS_u5, mS]

/-- One step of the vertex loop. -/
theorem exec_mainBody (n d E A t m s i dd : ℕ) :
    (mainBody Θ).exec (mS n d E A t m s i dd (2 ^ t)) =
      mS n d E A (t + 1) m (s + (1 - (E / 2 ^ t) % 2) * (decide (Θ.sevN n d m (yv n d E A t))).toNat)
        (i + (1 - (E / 2 ^ t) % 2) * (1 - (decide (Θ.inBandN n d m (yv n d E A t))).toNat))
        (dd + (1 - (E / 2 ^ t) % 2) * (decide (devN Θ.ηZ 0 n d m (yv n d E A t))).toNat) (2 ^ (t + 1)) := by
  have hb : (E / 2 ^ t) % 2 = 0 ∨ (E / 2 ^ t) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  set c0 := clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) s i dd 0 (2 ^ t) 0 0 0 0 0 with hc0
  set r0 := rdS n d E A t 0 0 0 0 0 0 0 with hr0
  have tail : ∀ (s' i' dd' e' : ℕ), (LS.seq (.assign (rR 4) (eadd (ev (rR 4)) (ec 1)))
      (.seq (.assign (cR 11) (emul (ec 2) (ev (cR 11)))) (.assign (cR 10) (ec 0)))).exec
      (wS r0 (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) s' i' dd' e' (2 ^ t) 0 0 0 0 0)) =
      mS n d E A (t + 1) m s' i' dd' (2 ^ (t + 1)) := by
    intro s' i' dd' e'
    simp only [LS.exec, eadd_eval, emul_eval, ev_eval, ec_eval, wS_rR, wS_cR, wS_upd_rR, wS_upd_cR, hr0, rdS_4,
      rdS_u4, clsR_11, clsR_u11, clsR_u10, mS, pow_succ]
    congr 2; ring
  have head : (LS.assign (cR 10) (emod (ediv (ev (rR 2)) (ev (cR 11))) (ec 2))).exec (mS n d E A t m s i dd (2 ^ t)) =
      wS r0 (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) s i dd ((E / 2 ^ t) % 2) (2 ^ t) 0 0 0 0 0) := by
    simp only [mS, LS.exec, emod_eval, ediv_eval, ev_eval, ec_eval, wS_rR, wS_cR, rdS_2, clsR_11, wS_upd_cR,
      clsR_u10, hr0]
  show (LS.seq (.assign (rR 4) (eadd (ev (rR 4)) (ec 1)))
      (.seq (.assign (cR 11) (emul (ec 2) (ev (cR 11)))) (.assign (cR 10) (ec 0)))).exec
    ((LS.ite (ev (cR 10)) .skip (resid Θ)).exec
      ((LS.assign (cR 10) (emod (ediv (ev (rR 2)) (ev (cR 11))) (ec 2))).exec (mS n d E A t m s i dd (2 ^ t)))) = _
  rw [head]
  rcases hb with hb | hb
  · rw [hb]
    have e2 : (LS.ite (ev (cR 10)) .skip (resid Θ)).exec (wS r0 c0) = (resid Θ).exec (wS r0 c0) := by
      simp only [LS.exec, ev_eval, wS_cR, hc0, clsR_10, ne_eq, not_true_eq_false, if_false]
    rw [e2, hr0, hc0, exec_resid]
    simp only [Nat.sub_zero, one_mul]
    exact tail _ _ _ 0
  · rw [hb]
    have e2 : (LS.ite (ev (cR 10)) .skip (resid Θ)).exec
        (wS r0 (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) s i dd 1 (2 ^ t) 0 0 0 0 0)) =
        wS r0 (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) s i dd 1 (2 ^ t) 0 0 0 0 0) := by
      simp only [LS.exec, ev_eval, wS_cR, clsR_10, ne_eq, one_ne_zero, not_false_eq_true, if_true]
    rw [e2]
    simp only [Nat.sub_self, zero_mul, add_zero]
    exact tail _ _ _ 1

/-- The counts after `t` vertices. -/
def csev (n d E A m t : ℕ) : ℕ := ∑ j ∈ Finset.range t, (1 - (E / 2 ^ j) % 2) * (decide (Θ.sevN n d m (yv n d E A j))).toNat
def cnib (n d E A m t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range t, (1 - (E / 2 ^ j) % 2) * (1 - (decide (Θ.inBandN n d m (yv n d E A j))).toNat)
def cdev (n d E A m t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range t, (1 - (E / 2 ^ j) % 2) * (decide (devN Θ.ηZ 0 n d m (yv n d E A j))).toNat

theorem iter_mainBody (n d E A m : ℕ) : ∀ t, (mainBody Θ).exec^[t] (mS n d E A 0 m 0 0 0 1) =
    mS n d E A t m (Θ.csev n d E A m t) (Θ.cnib n d E A m t) (Θ.cdev n d E A m t) (2 ^ t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, exec_mainBody]
    simp only [csev, cnib, cdev, Finset.sum_range_succ]

end Main

/-! ### `⌊log₂ n⌋` -/

/-- One step of the log loop: `lg += [pw ≤ n]`, `pw := 2 pw`. -/
def logBody : LS (12 + 17) :=
  .seq (.assign (cR 12) (eadd (ev (cR 12)) (ele (ev (cR 13)) (ev (rR 0))))) (.assign (cR 13) (emul (ec 2) (ev (cR 13))))

def lgc (n k : ℕ) : ℕ := ∑ i ∈ Finset.range k, (decide (2 ^ (i + 1) ≤ n)).toNat

theorem exec_logBody (r : Fin 12 → ℕ) (o m Q M1 P Rb Sb cs ci cd eb pj k : ℕ) :
    logBody.exec (wS r (clsR o m Q M1 P Rb Sb cs ci cd eb pj (lgc (r 0) k) (2 ^ (k + 1)) 0 0 0)) =
      wS r (clsR o m Q M1 P Rb Sb cs ci cd eb pj (lgc (r 0) (k + 1)) (2 ^ (k + 1 + 1)) 0 0 0) := by
  simp only [logBody, LS.exec, eadd_eval, ele_eval, emul_eval, ev_eval, ec_eval, wS_rR, wS_cR, wS_upd_cR,
    clsR_12, clsR_13, clsR_u12, clsR_u13]
  rw [lgc, lgc, Finset.sum_range_succ, show 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) by ring]

theorem iter_logBody (r : Fin 12 → ℕ) (o m Q M1 P Rb Sb cs ci cd eb pj : ℕ) : ∀ k,
    logBody.exec^[k] (wS r (clsR o m Q M1 P Rb Sb cs ci cd eb pj 0 2 0 0 0)) =
      wS r (clsR o m Q M1 P Rb Sb cs ci cd eb pj (lgc (r 0) k) (2 ^ (k + 1)) 0 0 0) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, exec_logBody]

theorem lgc_eq_log (n : ℕ) : lgc n n = Nat.log 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lgc]
  · unfold lgc
    have h : ∀ i, (decide (2 ^ (i + 1) ≤ n)).toNat = if i < Nat.log 2 n then 1 else 0 := fun i => by
      have := Nat.le_log_iff_pow_le (b := 2) (by norm_num) (x := i + 1) (y := n) (by omega)
      by_cases hi : i < Nat.log 2 n
      · rw [if_pos hi]; simp [this.1 (by omega)]
      · rw [if_neg hi]; simp only [Bool.toNat_eq_zero, decide_eq_false_iff_not]; intro h'; exact hi (by
          have := this.2 h'; omega)
    simp only [h]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    have hl : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    rw [show (Finset.range n).filter (· < Nat.log 2 n) = Finset.range (Nat.log 2 n) by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    simp

/-! ### The constants and the code -/

section Code
variable (Θ : FullParams)

/-- `Q, M₁, P, R̄, S̄` (and reset `pj`). -/
def constsL : LS (12 + 17) :=
  .seq (.assign (cR 11) (ec 1)) (.seq (.assign (cR 2) (esub (ev (rR 0)) (ec 1)))
  (.seq (.assign (cR 3) (esub (ev (cR 1)) (ec 1))) (.seq (.assign (cR 4) (emul (ev (rR 1)) (ev (cR 3))))
  (.seq (.assign (cR 5) (eadd (emul (eeqz (ev (cR 2))) (ev (cR 3)))
      (emul (epos (ev (cR 2))) (emul (esub (ev (cR 2)) (ev (rR 1))) (ev (cR 3))))))
  (.assign (cR 6) (eadd (eeqz (ev (cR 2))) (emul (epos (ev (cR 2))) (ev (cR 2)))))))))

theorem exec_constsL (n d E A m pj : ℕ) :
    constsL.exec (wS (rdS n d E A 0 0 0 0 0 0 0 0) (clsR 0 m 0 0 0 0 0 0 0 0 0 pj 0 0 0 0 0)) =
      mS n d E A 0 m 0 0 0 1 := by
  simp only [constsL, LS.exec, eadd_eval, esub_eval, emul_eval, eeqz_eval, epos_eval, ev_eval, ec_eval, wS_rR,
    wS_cR, wS_upd_cR, rdS_0, rdS_1, clsR_1, clsR_2, clsR_3, clsR_u11, clsR_u2, clsR_u3, clsR_u4, clsR_u5, clsR_u6,
    mS]
  congr 2
  · unfold Rb; by_cases h : n - 1 = 0 <;> simp [h]
  · unfold Sb; by_cases h : n - 1 = 0 <;> simp [h]

/-- The five tests and the code. -/
def isBE : RM.LE (12 + 17) := ele (ev (cR 1)) (ev (cR 14))
def sevZE : RM.LE (12 + 17) :=
  epos (eadd (ev (cR 7)) (ele (emul (ec (qn Θ.δZ)) (ev (cR 1))) (emul (ev (cR 9)) (ec (qd Θ.δZ)))))
def bfbE : RM.LE (12 + 17) :=
  eadd (emul (eeqz (ev (cR 2))) (eeqz (ev (cR 1))))
    (emul (epos (ev (cR 2))) (ele (emul (emul (ec (qn Θ.Cstar ^ 2)) (ev (cR 1))) (emul (ev (cR 2)) (ev (cR 2))))
      (emul (emul (ev (cR 4)) (ev (cR 4))) (ec (qd Θ.Cstar ^ 2)))))
def hoE : RM.LE (12 + 17) :=
  epos (eadd (eadd (emul (eeqz (ev (cR 2))) (epos (ev (cR 1))))
      (emul (epos (ev (cR 2))) (elt (emul (ev (cR 15)) (ec (qd Θ.B ^ 8)))
        (emul (emul (ec ((6 * qn Θ.B) ^ 8)) (ev (cR 1))) (ev (cR 16))))))
    (emul (eeqz (ev (rR 2))) (ele (emul (emul (emul (ev (rR 1)) (ev (rR 1))) (ev (rR 1))) (ev (rR 1))) (ev (rR 0)))))
def oobE : RM.LE (12 + 17) := epos (ev (cR 8))

/-- `codeOf` in arithmetic. -/
def combE (a b c e f : RM.LE (12 + 17)) : RM.LE (12 + 17) :=
  emul (esub (ec 1) a) (eadd (emul b (esub (ec 2) c)) (emul (esub (ec 1) b)
    (eadd (emul e (ec 3)) (emul (esub (ec 1) e) (eadd (emul f (ec 4)) (emul (esub (ec 1) f) (ec 5)))))))

theorem combE_eval (σ : Fin (12 + 17) → ℕ) (a b c e f : RM.LE (12 + 17)) (A B C E F : Prop) [Decidable A]
    [Decidable B] [Decidable C] [Decidable E] [Decidable F] (ha : a.eval σ = (decide A).toNat)
    (hb : b.eval σ = (decide B).toNat) (hc : c.eval σ = (decide C).toNat) (he : e.eval σ = (decide E).toNat)
    (hf : f.eval σ = (decide F).toNat) : (combE a b c e f).eval σ = codeOf A B C E F := by
  simp only [combE, emul_eval, esub_eval, eadd_eval, ec_eval, ha, hb, hc, he, hf, codeOf]
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hE : E <;> by_cases hF : F <;>
    simp [hA, hB, hC, hE, hF]

def codeE : RM.LE (12 + 17) := combE isBE (sevZE Θ) (bfbE Θ) (hoE Θ) oobE

/-- The code block: `t₁ = m₀`, `t₂ = P⁸`, `t₃ = Q⁸`, then the code. -/
def codeL : LS (12 + 17) :=
  .seq (.assign (cR 14) (eadd (ec Θ.m₁) (esub (emul (ec 3) (eadd (ev (cR 12)) (ec 1))) (ec Θ.m₁))))
  (.seq (.assign (cR 15) (emul (ev (cR 4)) (ev (cR 4)))) (.seq (.assign (cR 15) (emul (ev (cR 15)) (ev (cR 15))))
  (.seq (.assign (cR 15) (emul (ev (cR 15)) (ev (cR 15))))
  (.seq (.assign (cR 16) (emul (ev (cR 2)) (ev (cR 2)))) (.seq (.assign (cR 16) (emul (ev (cR 16)) (ev (cR 16))))
  (.seq (.assign (cR 16) (emul (ev (cR 16)) (ev (cR 16)))) (.assign (cR 0) (codeE Θ))))))))

theorem exec_codeL (n d E A j m cs ci cd pj lg pw : ℕ) :
    (codeL Θ).exec (wS (rdS n d E A j 0 0 0 0 0 0 0)
      (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) cs ci cd 0 pj lg pw 0 0 0)) =
      wS (rdS n d E A j 0 0 0 0 0 0 0)
        (clsR (codeOf (m ≤ max Θ.m₁ (3 * (lg + 1))) (cs ≠ 0 ∨ qn Θ.δZ * m ≤ cd * qd Θ.δZ) (Θ.bfbN n d m)
          (Θ.hoN n d m ∨ (E = 0 ∧ d ^ 4 ≤ n)) (ci ≠ 0))
          m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) cs ci cd 0 pj lg pw
          (max Θ.m₁ (3 * (lg + 1))) ((d * (m - 1)) ^ 8) ((n - 1) ^ 8)) := by
  set σ := wS (rdS n d E A j 0 0 0 0 0 0 0) (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) cs ci cd 0 pj
    lg pw (max Θ.m₁ (3 * (lg + 1))) ((d * (m - 1)) ^ 8) ((n - 1) ^ 8)) with hσ
  have hpre : (LS.seq (.assign (cR 14) (eadd (ec Θ.m₁) (esub (emul (ec 3) (eadd (ev (cR 12)) (ec 1))) (ec Θ.m₁))))
      (.seq (.assign (cR 15) (emul (ev (cR 4)) (ev (cR 4)))) (.seq (.assign (cR 15) (emul (ev (cR 15)) (ev (cR 15))))
      (.seq (.assign (cR 15) (emul (ev (cR 15)) (ev (cR 15))))
      (.seq (.assign (cR 16) (emul (ev (cR 2)) (ev (cR 2)))) (.seq (.assign (cR 16) (emul (ev (cR 16)) (ev (cR 16))))
      (.assign (cR 16) (emul (ev (cR 16)) (ev (cR 16))))))))) : LS (12 + 17)).exec
      (wS (rdS n d E A j 0 0 0 0 0 0 0)
        (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) cs ci cd 0 pj lg pw 0 0 0)) = σ := by
    simp only [LS.exec, eadd_eval, esub_eval, emul_eval, ev_eval, ec_eval, wS_cR, wS_upd_cR, clsR_12, clsR_4,
      clsR_2, clsR_u14, clsR_u15, clsR_u16, clsR_15, clsR_16, hσ]
    rw [show Θ.m₁ + (3 * (lg + 1) - Θ.m₁) = max Θ.m₁ (3 * (lg + 1)) by omega,
      show d * (m - 1) * (d * (m - 1)) * (d * (m - 1) * (d * (m - 1))) *
        (d * (m - 1) * (d * (m - 1)) * (d * (m - 1) * (d * (m - 1)))) = (d * (m - 1)) ^ 8 by ring,
      show (n - 1) * (n - 1) * ((n - 1) * (n - 1)) * ((n - 1) * (n - 1) * ((n - 1) * (n - 1))) = (n - 1) ^ 8 by ring]
  have e0 : (codeL Θ).exec (wS (rdS n d E A j 0 0 0 0 0 0 0)
      (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) cs ci cd 0 pj lg pw 0 0 0)) =
      (LS.assign (cR 0) (codeE Θ)).exec σ := by
    rw [← hpre]; rfl
  rw [e0]
  have hc : (codeE Θ).eval σ = codeOf (m ≤ max Θ.m₁ (3 * (lg + 1))) (cs ≠ 0 ∨ qn Θ.δZ * m ≤ cd * qd Θ.δZ)
      (Θ.bfbN n d m) (Θ.hoN n d m ∨ (E = 0 ∧ d ^ 4 ≤ n)) (ci ≠ 0) := by
    refine combE_eval σ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
    · simp [isBE, hσ]
    · simp only [sevZE, epos_eval, eadd_eval, ele_eval, emul_eval, ev_eval, ec_eval, hσ, wS_cR, clsR_7, clsR_1,
        clsR_9]
      by_cases h1 : cs = 0 <;> by_cases h2 : qn Θ.δZ * m ≤ cd * qd Θ.δZ <;> simp [h1, h2]
    · simp only [bfbE, eadd_eval, emul_eval, eeqz_eval, epos_eval, ele_eval, ev_eval, ec_eval, hσ, wS_cR, clsR_2,
        clsR_1, clsR_4, bfbN]
      by_cases hQ : n - 1 = 0
      · simp [hQ]
      · simp [hQ, sq, mul_pow]
    · simp only [hoE, epos_eval, eadd_eval, emul_eval, eeqz_eval, elt_eval, ele_eval, ev_eval, ec_eval, hσ, wS_cR,
        wS_rR, clsR_2, clsR_1, clsR_15, clsR_16, rdS_0, rdS_1, rdS_2, hoN]
      have h4 : d * d * d * d = d ^ 4 := by ring
      rw [h4]
      by_cases hQ : n - 1 = 0 <;> by_cases hE : E = 0 <;> by_cases hd : d ^ 4 ≤ n <;> by_cases hm : m = 0 <;>
        simp [hQ, hE, hd, hm, Nat.pos_iff_ne_zero]
    · simp [oobE, hσ]
  rw [LS.exec, hc, hσ, wS_upd_cR, clsR_u0]

end Code

/-! ### The whole program -/

section Whole
variable (Θ : FullParams)

/-- Clear the working registers (but the code). -/
def clearL : LS (12 + 17) :=
  .seq (.assign (rR 4) (ec 0)) (.seq (.assign (cR 1) (ec 0)) (.seq (.assign (cR 2) (ec 0)) (.seq (.assign (cR 3) (ec 0))
  (.seq (.assign (cR 4) (ec 0)) (.seq (.assign (cR 5) (ec 0)) (.seq (.assign (cR 6) (ec 0)) (.seq (.assign (cR 7) (ec 0))
  (.seq (.assign (cR 8) (ec 0)) (.seq (.assign (cR 9) (ec 0)) (.seq (.assign (cR 11) (ec 0)) (.seq (.assign (cR 12) (ec 0))
  (.seq (.assign (cR 13) (ec 0)) (.seq (.assign (cR 14) (ec 0)) (.seq (.assign (cR 15) (ec 0))
    (.assign (cR 16) (ec 0))))))))))))))))

/-- **The classification program** on the working registers. -/
def clsCore : LS (12 + 17) :=
  .seq (.assign (cR 11) (ec 1)) (.seq (.rep (ev (rR 0)) mBody) (.seq constsL (.seq (.rep (ev (rR 0)) (mainBody Θ))
  (.seq (.assign (cR 13) (ec 2)) (.seq (.rep (ev (rR 0)) logBody) (.seq (codeL Θ) clearL))))))

theorem exec_clsCore (n d E A : ℕ) :
    (clsCore Θ).exec (wS (rdS n d E A 0 0 0 0 0 0 0 0) (clsR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) =
      wS (rdS n d E A 0 0 0 0 0 0 0 0) (clsR
        (codeOf (zc E n ≤ max Θ.m₁ (3 * (lgc n n + 1)))
          (Θ.csev n d E A (zc E n) n ≠ 0 ∨ qn Θ.δZ * zc E n ≤ Θ.cdev n d E A (zc E n) n * qd Θ.δZ)
          (Θ.bfbN n d (zc E n)) (Θ.hoN n d (zc E n) ∨ (E = 0 ∧ d ^ 4 ≤ n)) (Θ.cnib n d E A (zc E n) n ≠ 0))
        0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) := by
  set r0 := rdS n d E A 0 0 0 0 0 0 0 0
  set m := zc E n
  have e1 : (LS.assign (cR 11) (ec 1)).exec (wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) =
      wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0) := by
    simp only [LS.exec, ec_eval, wS_upd_cR, clsR_u11]
  have e2 : (LS.rep (ev (rR 0)) mBody).exec (wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0)) =
      wS r0 (clsR 0 m 0 0 0 0 0 0 0 0 0 (2 ^ n) 0 0 0 0 0) := by
    rw [LSK.exec_rep, ev_eval, wS_rR]
    exact iter_mBody r0 n
  have e3 : constsL.exec (wS r0 (clsR 0 m 0 0 0 0 0 0 0 0 0 (2 ^ n) 0 0 0 0 0)) = mS n d E A 0 m 0 0 0 1 :=
    exec_constsL n d E A m _
  have e4 : (LS.rep (ev (rR 0)) (mainBody Θ)).exec (mS n d E A 0 m 0 0 0 1) =
      mS n d E A n m (Θ.csev n d E A m n) (Θ.cnib n d E A m n) (Θ.cdev n d E A m n) (2 ^ n) := by
    rw [LSK.exec_rep, ev_eval]
    simp only [mS, wS_rR, rdS_0]
    exact iter_mainBody Θ n d E A m n
  have e5 : (LS.assign (cR 13) (ec 2)).exec
      (mS n d E A n m (Θ.csev n d E A m n) (Θ.cnib n d E A m n) (Θ.cdev n d E A m n) (2 ^ n)) =
      wS (rdS n d E A n 0 0 0 0 0 0 0) (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n)
        (Θ.csev n d E A m n) (Θ.cnib n d E A m n) (Θ.cdev n d E A m n) 0 (2 ^ n) 0 2 0 0 0) := by
    simp only [mS, LS.exec, ec_eval, wS_upd_cR, clsR_u13]
  have e6 : (LS.rep (ev (rR 0)) logBody).exec
      (wS (rdS n d E A n 0 0 0 0 0 0 0) (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n)
        (Θ.csev n d E A m n) (Θ.cnib n d E A m n) (Θ.cdev n d E A m n) 0 (2 ^ n) 0 2 0 0 0)) =
      wS (rdS n d E A n 0 0 0 0 0 0 0) (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n)
        (Θ.csev n d E A m n) (Θ.cnib n d E A m n) (Θ.cdev n d E A m n) 0 (2 ^ n) (lgc n n) (2 ^ (n + 1)) 0 0 0) := by
    rw [LSK.exec_rep, ev_eval, wS_rR, rdS_0]
    exact iter_logBody _ _ _ _ _ _ _ _ _ _ _ _ _ n
  show clearL.exec ((codeL Θ).exec ((LS.rep (ev (rR 0)) logBody).exec ((LS.assign (cR 13) (ec 2)).exec
    ((LS.rep (ev (rR 0)) (mainBody Θ)).exec (constsL.exec ((LS.rep (ev (rR 0)) mBody).exec
      ((LS.assign (cR 11) (ec 1)).exec (wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))))))))) = _
  rw [e1, e2, e3, e4, e5, e6, exec_codeL]
  simp only [clearL, LS.exec, ec_eval, wS_upd_rR, wS_upd_cR, rdS_u4, clsR_u1, clsR_u2, clsR_u3, clsR_u4, clsR_u5,
    clsR_u6, clsR_u7, clsR_u8, clsR_u9, clsR_u11, clsR_u12, clsR_u13, clsR_u14, clsR_u15, clsR_u16]
  rfl

end Whole

/-! ### At a node -/

section Node
variable (Θ : FullParams) {n : ℕ} (d : ℕ) (v : RegNode n)

theorem codeOf_congr {A A' B B' C C' E E' F F' : Prop} [Decidable A] [Decidable A'] [Decidable B] [Decidable B']
    [Decidable C] [Decidable C'] [Decidable E] [Decidable E'] [Decidable F] [Decidable F'] (h1 : A ↔ A') (h2 : B ↔ B')
    (h3 : C ↔ C') (h4 : E ↔ E') (h5 : F ↔ F') : codeOf A B C E F = codeOf A' B' C' E' F' := by
  unfold codeOf; simp only [h1, h2, h3, h4, h5]

theorem yv_node (j : Fin n) : yv n d (encE v.E) (encA v.A) j = v.resDeg d j := by
  rw [yv, rdC_enc]; rfl

/-- A sum over vertices `< n` as a sum over residual vertices. -/
theorem sum_resid (f : ℕ → ℕ) :
    ∑ j ∈ Finset.range n, (1 - (encE v.E / 2 ^ j) % 2) * f j = ∑ j ∈ v.residual, f j := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => (1 - (encE v.E / 2 ^ j) % 2) * f j) n, RegNode.residual,
    Finset.sdiff_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [encE_bit]; by_cases h : j ∈ v.E <;> simp [h]

theorem csev_node : Θ.csev n d (encE v.E) (encA v.A) v.m n =
    ∑ j ∈ v.residual, (decide (Θ.sevN n d v.m (v.resDeg d j))).toNat := by
  unfold csev
  rw [sum_resid v (fun j => (decide (Θ.sevN n d v.m (yv n d (encE v.E) (encA v.A) j))).toNat)]
  exact Finset.sum_congr rfl fun j _ => by rw [yv_node]

theorem cnib_node : Θ.cnib n d (encE v.E) (encA v.A) v.m n =
    ∑ j ∈ v.residual, (1 - (decide (Θ.inBandN n d v.m (v.resDeg d j))).toNat) := by
  unfold cnib
  rw [sum_resid v (fun j => 1 - (decide (Θ.inBandN n d v.m (yv n d (encE v.E) (encA v.A) j))).toNat)]
  exact Finset.sum_congr rfl fun j _ => by rw [yv_node]

theorem cdev_node : Θ.cdev n d (encE v.E) (encA v.A) v.m n =
    (v.residual.filter fun j => devN Θ.ηZ 0 n d v.m (v.resDeg d j)).card := by
  unfold cdev
  rw [sum_resid v (fun j => (decide (devN Θ.ηZ 0 n d v.m (yv n d (encE v.E) (encA v.A) j))).toNat),
    Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ => by rw [yv_node]; by_cases h : devN Θ.ηZ 0 n d v.m (v.resDeg d j) <;> simp [h]

theorem sum_toNat_ne_zero {s : Finset (Fin n)} (p : Fin n → Prop) [DecidablePred p] :
    ∑ j ∈ s, (decide (p j)).toNat ≠ 0 ↔ ∃ j ∈ s, p j := by
  rw [Ne, Finset.sum_eq_zero_iff]; simp

theorem sum_not_toNat_ne_zero {s : Finset (Fin n)} (p : Fin n → Prop) [DecidablePred p] :
    ∑ j ∈ s, (1 - (decide (p j)).toNat) ≠ 0 ↔ ∃ j ∈ s, ¬ p j := by
  rw [Ne, Finset.sum_eq_zero_iff]
  simp only [not_forall, exists_prop]
  refine exists_congr fun j => and_congr_right fun _ => ?_
  by_cases h : p j <;> simp [h]

theorem encE_eq_zero_iff : encE v.E = 0 ↔ v.E = ∅ := by
  constructor
  · intro h
    ext i
    have := encE_bit v.E i
    rw [h] at this
    simp only [Nat.zero_div, Nat.zero_mod] at this
    simp only [Finset.notMem_empty, iff_false]
    intro hi; simp [hi] at this
  · intro h; rw [h]; simp [encE]

/-- **The classification program at a node** writes the node's type code. -/
theorem exec_clsCore_node (hε : 0 < Θ.ε) (hK : 0 < Θ.K) (hδ : 0 < Θ.δZ) (hη : 0 < Θ.ηZ) (hC : 0 < Θ.Cstar)
    (hB : 0 < Θ.B) (hd : d ≤ n - 1) :
    (clsCore Θ).exec (wS (rdS n d (encE v.E) (encA v.A) 0 0 0 0 0 0 0 0) (clsR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) =
      wS (rdS n d (encE v.E) (encA v.A) 0 0 0 0 0 0 0 0)
        (clsR (tyCode (Θ.nodeType d v)) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) := by
  rw [exec_clsCore, zc_encE, Θ.tyCode_nodeType d v hε hK hδ hη hC hB hd]
  congr 2
  refine codeOf_congr ?_ ?_ Iff.rfl ?_ ?_
  · rw [lgc_eq_log]; rfl
  · rw [csev_node, cdev_node, sum_toNat_ne_zero]
  · rw [encE_eq_zero_iff]
  · rw [cnib_node, sum_not_toNat_ne_zero]

end Node

end

end FullParams

end RegularSampling
