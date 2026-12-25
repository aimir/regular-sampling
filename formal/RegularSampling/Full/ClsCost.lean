/-
  M5, classification: the program's operation count and bit sizes, and `cls_leaf`.
-/
import RegularSampling.Full.ClsLeaf
import RegularSampling.Machine.RM.BitBound

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp Nat

noncomputable section

variable (Θ : FullParams)

/-! ### Step counts of the parts -/

theorem sevE_steps : (sevE Θ).steps ≤ 200 := by
  simp only [sevE, eor3, eand3, eeqz, epos, ele, elt, emul, eadd, esub, ev, ec, LE.steps]; norm_num
theorem inbE_steps : (inbE Θ).steps ≤ 200 := by
  simp only [inbE, eor3, eand3, eeqz, epos, ele, elt, emul, eadd, esub, ev, ec, LE.steps]; norm_num
theorem devE_steps : (devE Θ).steps ≤ 200 := by
  simp only [devE, eor3, eand3, eeqz, epos, ele, elt, emul, eadd, esub, ev, ec, LE.steps]; norm_num
theorem mBody_steps (σ : Fin (12 + 17) → ℕ) : mBody.steps σ ≤ 30 := by
  simp only [mBody, LS.steps, emul, eadd, esub, emod, ediv, ev, ec, LE.steps]; norm_num
theorem constsL_steps (σ : Fin (12 + 17) → ℕ) : constsL.steps σ ≤ 200 := by
  simp only [constsL, LS.steps, eor3, eand3, eeqz, epos, ele, elt, emul, eadd, esub, emod, ediv, ev, ec, LE.steps]
  norm_num
theorem logBody_steps (σ : Fin (12 + 17) → ℕ) : logBody.steps σ ≤ 30 := by
  simp only [logBody, LS.steps, ele, elt, emul, eadd, ev, ec, LE.steps]; norm_num
theorem codeL_steps (σ : Fin (12 + 17) → ℕ) : (codeL Θ).steps σ ≤ 1000 := by
  simp only [codeL, codeE, combE, isBE, sevZE, bfbE, hoE, oobE, LS.steps, eor3, eand3, eeqz, epos, ele, elt, emul,
    eadd, esub, ev, ec, LE.steps]; norm_num
theorem clearL_steps (σ : Fin (12 + 17) → ℕ) : clearL.steps σ ≤ 100 := by
  simp only [clearL, LS.steps, ec, LE.steps]; norm_num

theorem resid_steps (σ : Fin (12 + 17) → ℕ) :
    (resid Θ).steps σ ≤ rdL.steps (σ ∘ rR) + 700 := by
  have h1 := sevE_steps Θ; have h2 := inbE_steps Θ; have h3 := devE_steps Θ
  simp only [resid, LS.steps, LS.steps_rename rR_injective, eadd, esub, ev, ec, LE.steps]
  omega

theorem ite_steps_le {a : ℕ} (c : RM.LE a) (p q : LS a) (σ : Fin a → ℕ) :
    (LS.ite c p q).steps σ ≤ c.steps + 4 + p.steps σ + q.steps σ := by
  simp only [LS.steps]; split_ifs <;> omega

theorem mainBody_steps {n : ℕ} (d E A j m s i dd : ℕ) (hj : j < n) :
    (mainBody Θ).steps (mS n d E A j m s i dd (2 ^ j)) ≤ 72 * n + 800 := by
  set σ' := (LS.assign (cR 10) (emod (ediv (ev (rR 2)) (ev (cR 11))) (ec 2))).exec (mS n d E A j m s i dd (2 ^ j))
  have hr : σ' ∘ rR = rdS n d E A j 0 0 0 0 0 0 0 := by
    funext k
    simp only [σ', mS, LS.exec, Function.comp, wS_upd_cR, wS_rR]
  have h1 := resid_steps Θ σ'
  rw [hr] at h1
  have h2 := steps_rdL n d E A j
  have h3 := ite_steps_le (ev (cR 10)) .skip (resid Θ) σ'
  have e : (mainBody Θ).steps (mS n d E A j m s i dd (2 ^ j)) =
      9 + ((LS.ite (ev (cR 10)) .skip (resid Θ)).steps σ' + 15) := by
    show (LS.assign (cR 10) (emod (ediv (ev (rR 2)) (ev (cR 11))) (ec 2))).steps (mS n d E A j m s i dd (2 ^ j)) +
      ((LS.ite (ev (cR 10)) .skip (resid Θ)).steps σ' +
        (LS.seq (.assign (rR 4) (eadd (ev (rR 4)) (ec 1)))
          (.seq (.assign (cR 11) (emul (ec 2) (ev (cR 11)))) (.assign (cR 10) (ec 0)))).steps
          ((LS.ite (ev (cR 10)) .skip (resid Θ)).exec σ')) = _
    rfl
  rw [e]
  have h4 : (LS.skip : LS (12 + 17)).steps σ' = 1 := rfl
  have h5 : (ev (cR 10) : RM.LE (12 + 17)).steps = 1 := rfl
  omega

/-- **The classification's operation count.** -/
theorem steps_clsCore (n d E A : ℕ) :
    (clsCore Θ).steps (wS (rdS n d E A 0 0 0 0 0 0 0 0) (clsR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) ≤
      100 * (n * n) + 1000 * n + 2000 := by
  set m := zc E n
  set r0 := rdS n d E A 0 0 0 0 0 0 0 0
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
  -- the loops
  have l1 := LSK.steps_rep_le (ev (rR 0)) mBody (wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0)) 30
    (fun _ _ => mBody_steps _)
  have l2 := LSK.steps_rep_le (ev (rR 0)) (mainBody Θ) (mS n d E A 0 m 0 0 0 1) (72 * n + 800)
    (fun j hj => by
      simp only [ev_eval, mS, wS_rR, rdS_0] at hj
      rw [iter_mainBody]; exact mainBody_steps Θ d E A j m _ _ _ hj)
  have l3 := LSK.steps_rep_le (ev (rR 0)) logBody
    ((LS.assign (cR 13) (ec 2)).exec
      (mS n d E A n m (Θ.csev n d E A m n) (Θ.cnib n d E A m n) (Θ.cdev n d E A m n) (2 ^ n))) 30
    (fun _ _ => logBody_steps _)
  have ev1 : (ev (rR 0) : RM.LE (12 + 17)).eval (wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0)) = n := by simp [r0]
  have ev2 : (ev (rR 0) : RM.LE (12 + 17)).eval (mS n d E A 0 m 0 0 0 1) = n := by simp [mS]
  have ev3 : (ev (rR 0) : RM.LE (12 + 17)).eval ((LS.assign (cR 13) (ec 2)).exec
      (mS n d E A n m (Θ.csev n d E A m n) (Θ.cnib n d E A m n) (Θ.cdev n d E A m n) (2 ^ n))) = n := by
    simp [mS, LS.exec]
  have hs1 : (ev (rR 0) : RM.LE (12 + 17)).steps = 1 := rfl
  rw [ev1, hs1] at l1; rw [ev2, hs1] at l2; rw [ev3, hs1] at l3
  have c1 := constsL_steps (mS n d E A 0 m 0 0 0 1)
  have c2 := codeL_steps Θ ((LS.rep (ev (rR 0)) logBody).exec ((LS.assign (cR 13) (ec 2)).exec
      (mS n d E A n m (Θ.csev n d E A m n) (Θ.cnib n d E A m n) (Θ.cdev n d E A m n) (2 ^ n))))
  have c3 := clearL_steps ((codeL Θ).exec ((LS.rep (ev (rR 0)) logBody).exec ((LS.assign (cR 13) (ec 2)).exec
      (mS n d E A n m (Θ.csev n d E A m n) (Θ.cnib n d E A m n) (Θ.cdev n d E A m n) (2 ^ n)))))
  have c0 := constsL_steps (wS r0 (clsR 0 m 0 0 0 0 0 0 0 0 0 (2 ^ n) 0 0 0 0 0))
  have e0 : (clsCore Θ).steps (wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) =
      3 + ((LS.rep (ev (rR 0)) mBody).steps ((LS.assign (cR 11) (ec 1)).exec (wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))) +
      (constsL.steps ((LS.rep (ev (rR 0)) mBody).exec ((LS.assign (cR 11) (ec 1)).exec
        (wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)))) +
      ((LS.rep (ev (rR 0)) (mainBody Θ)).steps (constsL.exec ((LS.rep (ev (rR 0)) mBody).exec
        ((LS.assign (cR 11) (ec 1)).exec (wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))))) +
      (3 + ((LS.rep (ev (rR 0)) logBody).steps ((LS.assign (cR 13) (ec 2)).exec
        ((LS.rep (ev (rR 0)) (mainBody Θ)).exec (constsL.exec ((LS.rep (ev (rR 0)) mBody).exec
          ((LS.assign (cR 11) (ec 1)).exec (wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))))))) +
      ((codeL Θ).steps ((LS.rep (ev (rR 0)) logBody).exec ((LS.assign (cR 13) (ec 2)).exec
        ((LS.rep (ev (rR 0)) (mainBody Θ)).exec (constsL.exec ((LS.rep (ev (rR 0)) mBody).exec
          ((LS.assign (cR 11) (ec 1)).exec (wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)))))))) +
      clearL.steps ((codeL Θ).exec ((LS.rep (ev (rR 0)) logBody).exec ((LS.assign (cR 13) (ec 2)).exec
        ((LS.rep (ev (rR 0)) (mainBody Θ)).exec (constsL.exec ((LS.rep (ev (rR 0)) mBody).exec
          ((LS.assign (cR 11) (ec 1)).exec (wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))))))))))))))) := rfl
  rw [e0, e1, e2, e3, e4]
  nlinarith

/-! ### Bit sizes -/

theorem szLe {x y M : ℕ} (h : x ≤ y) (hy : Nat.size y ≤ M) : Nat.size x ≤ M := (Nat.size_le_size h).trans hy
theorem szSelf (x : ℕ) : Nat.size x ≤ x := Nat.size_le.2 Nat.lt_two_pow_self
theorem szMul (x y : ℕ) : Nat.size (x * y) ≤ Nat.size x + Nat.size y := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)
theorem szPow (x k : ℕ) : Nat.size (x ^ (k + 1)) ≤ (k + 1) * Nat.size x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; exact (szMul _ _).trans (by rw [succ_mul]; omega)

theorem size_wS_le (r : Fin 12 → ℕ) (c : Fin 17 → ℕ) (M : ℕ) (hr : ∀ i, Nat.size (r i) ≤ M)
    (hc : ∀ i, Nat.size (c i) ≤ M) : ∀ j, Nat.size (wS r c j) ≤ M := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa [wS] using hr i
  · simpa [wS] using hc i

theorem size_rdS_le {n d E A j y c b1 b2 p1 p2 pn M : ℕ} (h0 : Nat.size n ≤ M) (h1 : Nat.size d ≤ M)
    (h2 : Nat.size E ≤ M) (h3 : Nat.size A ≤ M) (h4 : Nat.size j ≤ M) (h5 : Nat.size y ≤ M) (h6 : Nat.size c ≤ M)
    (h7 : Nat.size b1 ≤ M) (h8 : Nat.size b2 ≤ M) (h9 : Nat.size p1 ≤ M) (h10 : Nat.size p2 ≤ M)
    (h11 : Nat.size pn ≤ M) : ∀ i, Nat.size (rdS n d E A j y c b1 b2 p1 p2 pn i) ≤ M := by
  intro i; fin_cases i
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

theorem size_clsR_le {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 M : ℕ} (h0 : Nat.size a0 ≤ M)
    (h1 : Nat.size a1 ≤ M) (h2 : Nat.size a2 ≤ M) (h3 : Nat.size a3 ≤ M) (h4 : Nat.size a4 ≤ M)
    (h5 : Nat.size a5 ≤ M) (h6 : Nat.size a6 ≤ M) (h7 : Nat.size a7 ≤ M) (h8 : Nat.size a8 ≤ M)
    (h9 : Nat.size a9 ≤ M) (h10 : Nat.size a10 ≤ M) (h11 : Nat.size a11 ≤ M) (h12 : Nat.size a12 ≤ M)
    (h13 : Nat.size a13 ≤ M) (h14 : Nat.size a14 ≤ M) (h15 : Nat.size a15 ≤ M) (h16 : Nat.size a16 ≤ M) :
    ∀ i, Nat.size (clsR a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 i) ≤ M := by
  intro i; fin_cases i
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

/-- The register bound. -/
def MR (n : ℕ) : ℕ := n * n + 20 * n + 20 + Θ.m₁

theorem zc_le (E t : ℕ) : zc E t ≤ t := by
  unfold zc
  calc ∑ j ∈ Finset.range t, (1 - (E / 2 ^ j) % 2) ≤ ∑ _j ∈ Finset.range t, 1 := Finset.sum_le_sum fun _ _ => by omega
    _ = t := by simp

theorem sum_ind_le (t : ℕ) (f : ℕ → ℕ) (hf : ∀ j, f j ≤ 1) : ∑ j ∈ Finset.range t, f j ≤ t := by
  calc ∑ j ∈ Finset.range t, f j ≤ ∑ _j ∈ Finset.range t, 1 := Finset.sum_le_sum fun j _ => hf j
    _ = t := by simp

theorem lgc_le (n k : ℕ) : lgc n k ≤ k := sum_ind_le k _ fun _ => Bool.toNat_le _

theorem csev_le (n d E A m t : ℕ) : Θ.csev n d E A m t ≤ t := sum_ind_le t _ fun j => by
  have h1 := Bool.toNat_le (decide (Θ.sevN n d m (yv n d E A j))); have h2 : 1 - E / 2 ^ j % 2 ≤ 1 := Nat.sub_le 1 _
  nlinarith
theorem cnib_le (n d E A m t : ℕ) : Θ.cnib n d E A m t ≤ t := sum_ind_le t _ fun j => by
  have h2 : 1 - E / 2 ^ j % 2 ≤ 1 := Nat.sub_le 1 _
  have h3 : 1 - (decide (Θ.inBandN n d m (yv n d E A j))).toNat ≤ 1 := Nat.sub_le 1 _
  nlinarith
theorem cdev_le (n d E A m t : ℕ) : Θ.cdev n d E A m t ≤ t := sum_ind_le t _ fun j => by
  have h1 := Bool.toNat_le (decide (devN Θ.ηZ 0 n d m (yv n d E A j))); have h2 : 1 - E / 2 ^ j % 2 ≤ 1 := Nat.sub_le 1 _
  nlinarith


/-- The bits of the parameters' constants. -/
def CT : ℕ := Nat.size (qn Θ.ε) + Nat.size (qd Θ.ε) + Nat.size (2 * qd Θ.ε) + Nat.size (2 * qn Θ.K) +
  Nat.size (qd Θ.K) + Nat.size (qn Θ.K) + Nat.size (qn Θ.ηZ) + Nat.size (qd Θ.ηZ) + Nat.size (qn Θ.δZ) +
  Nat.size (qd Θ.δZ) + Nat.size (qn Θ.Cstar ^ 2) + Nat.size (qd Θ.Cstar ^ 2) + Nat.size (qd Θ.B ^ 8) +
  Nat.size ((6 * qn Θ.B) ^ 8) + Nat.size Θ.m₁ + 10

/-- The straight tail of `resid` (after the residual degree). -/
def residTail : LS (12 + 17) :=
  .seq (.assign (cR 7) (eadd (ev (cR 7)) (sevE Θ)))
  (.seq (.assign (cR 8) (eadd (ev (cR 8)) (esub (ec 1) (inbE Θ))))
  (.seq (.assign (cR 9) (eadd (ev (cR 9)) (devE Θ))) (.assign (rR 5) (ec 0))))

theorem two_size : Nat.size 2 = 2 := by decide

/-- The constants of each straight part have at most `CT` bits. -/
theorem residTail_mc : (residTail Θ).mc ≤ CT Θ := by
  simp only [residTail, sevE, inbE, devE, LS.mc, eor3, eand3, eeqz, epos, ele, elt, emul, eadd, esub, ev, ec, LE.mc,
    max_le_iff, Nat.size_zero, Nat.size_one, CT]
  omega
theorem mBody_mc : mBody.mc ≤ CT Θ := by
  simp only [mBody, LS.mc, emul, eadd, esub, emod, ediv, ev, ec, LE.mc, max_le_iff, Nat.size_zero, Nat.size_one,
    two_size, CT]; omega
theorem constsL_mc : constsL.mc ≤ CT Θ := by
  simp only [constsL, LS.mc, eeqz, epos, elt, emul, eadd, esub, ev, ec, LE.mc, max_le_iff, Nat.size_zero,
    Nat.size_one, CT]; omega
theorem logBody_mc : logBody.mc ≤ CT Θ := by
  simp only [logBody, LS.mc, ele, elt, emul, eadd, ev, ec, LE.mc, max_le_iff, Nat.size_zero, Nat.size_one, two_size,
    CT]; omega
theorem codeL_mc : (codeL Θ).mc ≤ CT Θ := by
  simp only [codeL, codeE, combE, isBE, sevZE, bfbE, hoE, oobE, LS.mc, eor3, eand3, eeqz, epos, ele, elt, emul, eadd,
    esub, ev, ec, LE.mc, max_le_iff, Nat.size_zero, Nat.size_one, two_size, CT]
  have : Nat.size 3 ≤ 2 := by decide
  have : Nat.size 4 ≤ 3 := by decide
  have : Nat.size 5 ≤ 3 := by decide
  omega

theorem residTail_straight : (residTail Θ).Straight := by simp [residTail, LS.Straight]
theorem mBody_straight : mBody.Straight := by simp [mBody, LS.Straight]
theorem constsL_straight : constsL.Straight := by simp [constsL, LS.Straight]
theorem logBody_straight : logBody.Straight := by simp [logBody, LS.Straight]
theorem codeL_straight : (codeL Θ).Straight := by simp [codeL, LS.Straight]

/-- The linear bounds, evaluated. -/
theorem residTail_gb (C M : ℕ) : (residTail Θ).gb C M ≤ 10 ^ 7 * (M + C + 1) := by
  simp only [residTail, sevE, inbE, devE, LS.gb, eor3, eand3, eeqz, epos, ele, elt, emul, eadd, esub, ev, ec, LE.nn]
  omega
theorem mBody_gb (C M : ℕ) : mBody.gb C M ≤ 10 ^ 7 * (M + C + 1) := by
  simp only [mBody, LS.gb, emul, eadd, esub, emod, ediv, ev, ec, LE.nn]; omega
theorem constsL_gb (C M : ℕ) : constsL.gb C M ≤ 10 ^ 7 * (M + C + 1) := by
  simp only [constsL, LS.gb, eeqz, epos, elt, emul, eadd, esub, ev, ec, LE.nn]; omega
theorem logBody_gb (C M : ℕ) : logBody.gb C M ≤ 10 ^ 7 * (M + C + 1) := by
  simp only [logBody, LS.gb, ele, elt, emul, eadd, ev, ec, LE.nn]; omega
theorem codeL_gb (C M : ℕ) : (codeL Θ).gb C M ≤ 10 ^ 7 * (M + C + 1) := by
  simp only [codeL, codeE, combE, isBE, sevZE, bfbE, hoE, oobE, LS.gb, eor3, eand3, eeqz, epos, ele, elt, emul, eadd,
    esub, ev, ec, LE.nn]
  omega

/-! ### The bits of the whole program -/

section Bits
variable {n d E A : ℕ} (hd : d ≤ n) (hE : E < 2 ^ n) (hA : A < 2 ^ (n * n))
include hd hE hA

theorem sz_n : Nat.size n ≤ Θ.MR n := (szSelf n).trans (by unfold MR; nlinarith)
theorem sz_d : Nat.size d ≤ Θ.MR n := (szLe hd (szSelf n)).trans (by unfold MR; nlinarith)
theorem sz_E : Nat.size E ≤ Θ.MR n := (Nat.size_le.2 hE).trans (by unfold MR; nlinarith)
theorem sz_A : Nat.size A ≤ Θ.MR n := (Nat.size_le.2 hA).trans (by unfold MR; nlinarith)

omit hd hE hA in
theorem sz_le_n {x : ℕ} (h : x ≤ n) : Nat.size x ≤ Θ.MR n := (szLe h (szSelf n)).trans (by unfold MR; nlinarith)
omit hd hE hA in
theorem sz_le_n1 {x : ℕ} (h : x ≤ n + 1) : Nat.size x ≤ Θ.MR n :=
  (szLe h (szSelf (n + 1))).trans (by unfold MR; nlinarith)
omit hd hE hA in
theorem sz_le_nn {x : ℕ} (h : x ≤ n * n) : Nat.size x ≤ Θ.MR n :=
  (szLe h (szSelf (n * n))).trans (by unfold MR; nlinarith)
omit hd hE hA in
theorem sz_pow2 {k : ℕ} (h : k ≤ n + 1) : Nat.size (2 ^ k) ≤ Θ.MR n := by
  rw [Nat.size_pow]; unfold MR; nlinarith
omit hd hE hA in
theorem sz_zero : Nat.size 0 ≤ Θ.MR n := by simp
omit hd hE hA in
theorem sz_le_one {x : ℕ} (h : x ≤ 1) : Nat.size x ≤ Θ.MR n :=
  (szLe (y := 1) (M := 1) h (by simp)).trans (by unfold MR; omega)

theorem sz_r (j y : ℕ) (hj : j ≤ n) (hy : y ≤ n) : ∀ i, Nat.size (rdS n d E A j y 0 0 0 0 0 0 i) ≤ Θ.MR n :=
  size_rdS_le (sz_n Θ hd hE hA) (sz_d Θ hd hE hA) (sz_E Θ hd hE hA) (sz_A Θ hd hE hA) (sz_le_n Θ hj) (sz_le_n Θ hy)
    (sz_zero Θ) (sz_zero Θ) (sz_zero Θ) (sz_zero Θ) (sz_zero Θ) (sz_zero Θ)

/-- The registers of the vertex loop's states. -/
theorem sz_mS (j m cs ci cd eb : ℕ) (hj : j ≤ n) (hm : m ≤ n) (hs : cs ≤ n) (hi : ci ≤ n) (hdd : cd ≤ n)
    (heb : eb ≤ 1) (y : ℕ) (hy : y ≤ n) :
    ∀ i, Nat.size (wS (rdS n d E A j y 0 0 0 0 0 0) (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n)
      cs ci cd eb (2 ^ j) 0 0 0 0 0) i) ≤ Θ.MR n := by
  refine size_wS_le _ _ _ (sz_r Θ hd hE hA j y hj hy) (size_clsR_le (sz_zero Θ) (sz_le_n Θ hm) (sz_le_n Θ (by omega))
    (sz_le_n Θ (by omega)) (sz_le_nn Θ ?_) (sz_le_nn Θ ?_) (sz_le_n1 Θ ?_) (sz_le_n Θ hs) (sz_le_n Θ hi)
    (sz_le_n Θ hdd) (sz_le_one Θ heb) (sz_pow2 Θ (by omega)) (sz_zero Θ) (sz_zero Θ) (sz_zero Θ) (sz_zero Θ)
    (sz_zero Θ))
  · exact Nat.mul_le_mul hd (by omega)
  · unfold Rb; split_ifs
    · have := Nat.le_mul_self n; omega
    · exact Nat.mul_le_mul (by omega) (by omega)
  · unfold Sb; split_ifs <;> omega

/-- The bound on all bits. -/
def BC (n : ℕ) : ℕ := 10 ^ 7 * (Θ.MR n + CT Θ + 1) + 4 * Θ.MR n + 6

omit hd hE hA in
theorem CT_ge : 10 ≤ CT Θ := by unfold CT; omega

omit hd hE hA in
theorem mb_assign_le (i : Fin (12 + 17)) (e : RM.LE (12 + 17)) (he : e.mc ≤ CT Θ)
    (hgb : ∀ C M, (LS.assign i e).gb C M ≤ 10 ^ 7 * (M + C + 1)) (σ : Fin (12 + 17) → ℕ)
    (hσ : ∀ j, Nat.size (σ j) ≤ Θ.MR n) : (LS.assign i e).mb σ ≤ Θ.BC n := by
  have := LS.mb_le_gb (CT Θ) (LS.assign i e) (by simp [LS.Straight]) he σ _ hσ
  have := hgb (CT Θ) (Θ.MR n)
  unfold BC; omega

theorem mainBody_mb (j : ℕ) (hj : j < n) (m cs ci cd : ℕ) (hm : m ≤ n) (hcs : cs ≤ j) (hci : ci ≤ j) (hcd : cd ≤ j) :
    (mainBody Θ).mb (mS n d E A j m cs ci cd (2 ^ j)) ≤ Θ.BC n := by
  set σ := mS n d E A j m cs ci cd (2 ^ j) with hσ
  set eb := (E / 2 ^ j) % 2
  have heb : eb ≤ 1 := Nat.lt_succ_iff.1 (Nat.mod_lt _ two_pos)
  set σ' := wS (rdS n d E A j 0 0 0 0 0 0 0) (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n) cs ci cd eb
    (2 ^ j) 0 0 0 0 0) with hσ'
  have h1 : (LS.assign (cR 10) (emod (ediv (ev (rR 2)) (ev (cR 11))) (ec 2))).exec σ = σ' := by
    simp only [hσ, mS, LS.exec, emod_eval, ediv_eval, ev_eval, ec_eval, wS_rR, wS_cR, rdS_2, clsR_11, wS_upd_cR,
      clsR_u10, hσ']
    rfl
  have sσ : ∀ i, Nat.size (σ i) ≤ Θ.MR n := sz_mS Θ hd hE hA j m cs ci cd 0 hj.le hm (by omega) (by omega)
    (by omega) (by omega) 0 (by omega)
  have sσ' : ∀ i, Nat.size (σ' i) ≤ Θ.MR n := sz_mS Θ hd hE hA j m cs ci cd eb hj.le hm (by omega) (by omega)
    (by omega) heb 0 (by omega)
  -- the residual-degree part
  have hres : (resid Θ).mb σ' ≤ Θ.BC n := by
    have e : (resid Θ).mb σ' = max ((rdL.rename rR).mb σ') ((residTail Θ).mb ((rdL.rename rR).exec σ')) := rfl
    rw [e, LS.mb_rename rR_injective, show σ' ∘ rR = rdS n d E A j 0 0 0 0 0 0 0 from append_comp_castAdd' _ _]
    have r1 := mb_rdL n d E A j (Θ.MR n) (by unfold MR; nlinarith) (sz_d Θ hd hE hA) (sz_E Θ hd hE hA)
      (sz_A Θ hd hE hA) hj
    have hex : (rdL.rename rR).exec σ' = wS (rdS n d E A j (yv n d E A j) 0 0 0 0 0 0) (clsR 0 m (n - 1) (m - 1)
        (d * (m - 1)) (Rb n d m) (Sb n) cs ci cd eb (2 ^ j) 0 0 0 0 0) := by
      rw [hσ', exec_rdL_ren, exec_rdL]; rfl
    have r2 := LS.mb_le_gb (CT Θ) (residTail Θ) (residTail_straight Θ) (residTail_mc Θ) _ (Θ.MR n)
      (hex ▸ sz_mS Θ hd hE hA j m cs ci cd eb hj.le hm (by omega) (by omega) (by omega) heb (yv n d E A j)
        ((Nat.sub_le _ _).trans hd))
    have r3 := residTail_gb Θ (CT Θ) (Θ.MR n)
    unfold BC
    exact max_le (by omega) (by omega)
  -- the tail
  set tail : LS (12 + 17) := .seq (.assign (rR 4) (eadd (ev (rR 4)) (ec 1)))
    (.seq (.assign (cR 11) (emul (ec 2) (ev (cR 11)))) (.assign (cR 10) (ec 0))) with htail
  have htl : ∀ τ : Fin (12 + 17) → ℕ, (∀ i, Nat.size (τ i) ≤ Θ.MR n) → tail.mb τ ≤ Θ.BC n := by
    intro τ hτ
    have h2 := LS.mb_le_gb (CT Θ) tail (by simp [htail, LS.Straight]) (by
      have := CT_ge Θ
      simp only [htail, LS.mc, eadd, emul, ev, ec, LE.mc, max_le_iff, Nat.size_one, Nat.size_zero, two_size]
      omega) τ _ hτ
    have h3 : tail.gb (CT Θ) (Θ.MR n) ≤ 10 ^ 7 * (Θ.MR n + CT Θ + 1) := by
      simp only [htail, LS.gb, eadd, emul, ev, ec, LE.nn]; omega
    unfold BC; omega
  have hite_exec : ∀ i, Nat.size ((LS.ite (ev (cR 10)) .skip (resid Θ)).exec σ' i) ≤ Θ.MR n := by
    by_cases hb : eb = 0
    · have e1 : (LS.ite (ev (cR 10)) .skip (resid Θ)).exec σ' = (resid Θ).exec σ' := by
        simp only [LS.exec, ev_eval, hσ', wS_cR, clsR_10, hb, ne_eq, not_true_eq_false, if_false]
      rw [e1, hσ', hb, exec_resid]
      have b1 := Bool.toNat_le (decide (Θ.sevN n d m (yv n d E A j)))
      have b2 := Bool.toNat_le (decide (devN Θ.ηZ 0 n d m (yv n d E A j)))
      exact sz_mS Θ hd hE hA j m _ _ _ 0 hj.le hm (by omega) (by omega) (by omega) (by omega) 0 (by omega)
    · have e1 : (LS.ite (ev (cR 10)) .skip (resid Θ)).exec σ' = σ' := by
        simp only [LS.exec, ev_eval, hσ', wS_cR, clsR_10, ne_eq, hb, not_false_eq_true, if_true]
      rw [e1]; exact sσ'
  have e : (mainBody Θ).mb σ = max ((LS.assign (cR 10) (emod (ediv (ev (rR 2)) (ev (cR 11))) (ec 2))).mb σ)
      (max ((LS.ite (ev (cR 10)) .skip (resid Θ)).mb σ')
        (tail.mb ((LS.ite (ev (cR 10)) .skip (resid Θ)).exec σ'))) := by
    rw [← h1]; rfl
  rw [e]
  refine max_le ?_ (max_le ?_ (htl _ hite_exec))
  · refine mb_assign_le Θ _ _ (by
      have := CT_ge Θ
      simp only [LE.mc, emod, ediv, ev, ec, max_le_iff, two_size]; omega)
      (fun C M => by simp only [LS.gb, emod, ediv, ev, ec, LE.nn]; omega) σ sσ
  · have e2 : (LS.ite (ev (cR 10)) .skip (resid Θ)).mb σ' = max 0
        (if (ev (cR 10) : RM.LE (12 + 17)).eval σ' ≠ 0 then 0 else (resid Θ).mb σ') := rfl
    rw [e2]
    refine max_le (Nat.zero_le _) ?_
    split_ifs
    · exact Nat.zero_le _
    · exact hres

/-- **The classification's bits.** -/
theorem mb_clsCore : (clsCore Θ).mb (wS (rdS n d E A 0 0 0 0 0 0 0 0) (clsR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) ≤
    Θ.BC n := by
  set m := zc E n
  set r0 := rdS n d E A 0 0 0 0 0 0 0 0 with hr0
  have hmn : m ≤ n := zc_le E n
  have hCT := CT_ge Θ
  have sr0 : ∀ i, Nat.size (r0 i) ≤ Θ.MR n := sz_r Θ hd hE hA 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have szc : ∀ (k p : ℕ), k ≤ n → p ≤ n + 1 →
      ∀ i, Nat.size (wS r0 (clsR 0 k 0 0 0 0 0 0 0 0 0 (2 ^ p) 0 0 0 0 0) i) ≤ Θ.MR n := fun k p hk hp =>
    size_wS_le _ _ _ sr0 (size_clsR_le (sz_zero Θ) (sz_le_n Θ hk) (sz_zero Θ) (sz_zero Θ) (sz_zero Θ) (sz_zero Θ)
      (sz_zero Θ) (sz_zero Θ) (sz_zero Θ) (sz_zero Θ) (sz_zero Θ) (sz_pow2 Θ hp) (sz_zero Θ) (sz_zero Θ) (sz_zero Θ)
      (sz_zero Θ) (sz_zero Θ))
  -- the stages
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
  set cs := Θ.csev n d E A m n
  set ci := Θ.cnib n d E A m n
  set cd := Θ.cdev n d E A m n
  have e5 : (LS.assign (cR 13) (ec 2)).exec (mS n d E A n m cs ci cd (2 ^ n)) =
      wS (rdS n d E A n 0 0 0 0 0 0 0) (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n)
        cs ci cd 0 (2 ^ n) 0 2 0 0 0) := by
    simp only [mS, LS.exec, ec_eval, wS_upd_cR, clsR_u13]
  have e6 : (LS.rep (ev (rR 0)) logBody).exec
      (wS (rdS n d E A n 0 0 0 0 0 0 0) (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n)
        cs ci cd 0 (2 ^ n) 0 2 0 0 0)) =
      wS (rdS n d E A n 0 0 0 0 0 0 0) (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n)
        cs ci cd 0 (2 ^ n) (lgc n n) (2 ^ (n + 1)) 0 0 0) := by
    rw [LSK.exec_rep, ev_eval, wS_rR, rdS_0]
    exact iter_logBody _ _ _ _ _ _ _ _ _ _ _ _ _ n
  have hcs : cs ≤ n := csev_le Θ _ _ _ _ _ _
  have hci : ci ≤ n := cnib_le Θ _ _ _ _ _ _
  have hcd : cd ≤ n := cdev_le Θ _ _ _ _ _ _
  -- registers of the log loop's states
  have slog : ∀ k, k ≤ n → ∀ i, Nat.size (wS (rdS n d E A n 0 0 0 0 0 0 0) (clsR 0 m (n - 1) (m - 1) (d * (m - 1))
      (Rb n d m) (Sb n) cs ci cd 0 (2 ^ n) (lgc n k) (2 ^ (k + 1)) 0 0 0) i) ≤ Θ.MR n := by
    intro k hk
    have base := sz_mS Θ hd hE hA n m cs ci cd 0 le_rfl hmn hcs hci hcd (Nat.zero_le _) 0 (Nat.zero_le _)
    refine size_wS_le _ _ _ (sz_r Θ hd hE hA n 0 le_rfl (Nat.zero_le _)) (size_clsR_le (sz_zero Θ) (sz_le_n Θ hmn)
      (sz_le_n Θ (by omega)) (sz_le_n Θ (by omega)) ?_ ?_ ?_ (sz_le_n Θ hcs) (sz_le_n Θ hci) (sz_le_n Θ hcd)
      (sz_zero Θ) (sz_pow2 Θ (by omega)) (sz_le_n Θ ((lgc_le n k).trans hk)) (sz_pow2 Θ (by omega)) (sz_zero Θ)
      (sz_zero Θ) (sz_zero Θ))
    · have := base (cR 4); simpa using this
    · have := base (cR 5); simpa using this
    · have := base (cR 6); simpa using this
  -- the pieces
  have b1 : (LS.rep (ev (rR 0)) mBody).mb (wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0)) ≤ Θ.BC n := by
    have h := LSK.mb_rep_le (ev (rR 0)) mBody (wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0)) (Θ.BC n)
      (fun k hk => by
        simp only [ev_eval, wS_rR, hr0, rdS_0] at hk
        rw [iter_mBody]
        have := LS.mb_le_gb (CT Θ) mBody mBody_straight (mBody_mc Θ) _ (Θ.MR n) (szc _ k ((zc_le (r0 2) k).trans hk.le)
          (by omega))
        have := mBody_gb (CT Θ) (Θ.MR n)
        unfold BC; omega)
    exact h.trans (max_le (by simp [ev, LE.mb]) le_rfl)
  have b2 : constsL.mb (wS r0 (clsR 0 m 0 0 0 0 0 0 0 0 0 (2 ^ n) 0 0 0 0 0)) ≤ Θ.BC n := by
    have := LS.mb_le_gb (CT Θ) constsL constsL_straight (constsL_mc Θ) _ (Θ.MR n) (szc m n hmn (by omega))
    have := constsL_gb (CT Θ) (Θ.MR n)
    unfold BC; omega
  have b3 : (LS.rep (ev (rR 0)) (mainBody Θ)).mb (mS n d E A 0 m 0 0 0 1) ≤ Θ.BC n := by
    have h := LSK.mb_rep_le (ev (rR 0)) (mainBody Θ) (mS n d E A 0 m 0 0 0 1) (Θ.BC n) (fun j hj => by
      simp only [ev_eval, mS, wS_rR, rdS_0] at hj
      rw [iter_mainBody]
      exact mainBody_mb Θ hd hE hA j hj m _ _ _ hmn (csev_le Θ _ _ _ _ _ _) (cnib_le Θ _ _ _ _ _ _)
        (cdev_le Θ _ _ _ _ _ _))
    exact h.trans (max_le (by simp [ev, LE.mb]) le_rfl)
  have b4 : (LS.rep (ev (rR 0)) logBody).mb (wS (rdS n d E A n 0 0 0 0 0 0 0) (clsR 0 m (n - 1) (m - 1)
      (d * (m - 1)) (Rb n d m) (Sb n) cs ci cd 0 (2 ^ n) 0 2 0 0 0)) ≤ Θ.BC n := by
    have h := LSK.mb_rep_le (ev (rR 0)) logBody (wS (rdS n d E A n 0 0 0 0 0 0 0) (clsR 0 m (n - 1) (m - 1)
      (d * (m - 1)) (Rb n d m) (Sb n) cs ci cd 0 (2 ^ n) 0 2 0 0 0)) (Θ.BC n) (fun k hk => by
      simp only [ev_eval, wS_rR, rdS_0] at hk
      rw [iter_logBody, rdS_0]
      have := LS.mb_le_gb (CT Θ) logBody logBody_straight (logBody_mc Θ) _ (Θ.MR n) (slog k hk.le)
      have := logBody_gb (CT Θ) (Θ.MR n)
      unfold BC; omega)
    exact h.trans (max_le (by simp [ev, LE.mb]) le_rfl)
  have b5 : (codeL Θ).mb (wS (rdS n d E A n 0 0 0 0 0 0 0) (clsR 0 m (n - 1) (m - 1) (d * (m - 1)) (Rb n d m) (Sb n)
      cs ci cd 0 (2 ^ n) (lgc n n) (2 ^ (n + 1)) 0 0 0)) ≤ Θ.BC n := by
    have := LS.mb_le_gb (CT Θ) (codeL Θ) (codeL_straight Θ) (codeL_mc Θ) _ (Θ.MR n) (slog n le_rfl)
    have := codeL_gb Θ (CT Θ) (Θ.MR n)
    unfold BC; omega
  have b6 : ∀ τ, clearL.mb τ ≤ Θ.BC n := fun τ => by simp [clearL, LS.mb, ec, LE.mb]
  have e0 : (clsCore Θ).mb (wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) =
      max (Nat.size 1) ((LS.rep (ev (rR 0)) mBody).mb ((LS.assign (cR 11) (ec 1)).exec
        (wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))) ⊔
      (constsL.mb ((LS.rep (ev (rR 0)) mBody).exec ((LS.assign (cR 11) (ec 1)).exec
        (wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)))) ⊔
      ((LS.rep (ev (rR 0)) (mainBody Θ)).mb (constsL.exec ((LS.rep (ev (rR 0)) mBody).exec
        ((LS.assign (cR 11) (ec 1)).exec (wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))))) ⊔
      (Nat.size 2 ⊔ ((LS.rep (ev (rR 0)) logBody).mb ((LS.assign (cR 13) (ec 2)).exec
        ((LS.rep (ev (rR 0)) (mainBody Θ)).exec (constsL.exec ((LS.rep (ev (rR 0)) mBody).exec
          ((LS.assign (cR 11) (ec 1)).exec (wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))))))) ⊔
      ((codeL Θ).mb ((LS.rep (ev (rR 0)) logBody).exec ((LS.assign (cR 13) (ec 2)).exec
        ((LS.rep (ev (rR 0)) (mainBody Θ)).exec (constsL.exec ((LS.rep (ev (rR 0)) mBody).exec
          ((LS.assign (cR 11) (ec 1)).exec (wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)))))))) ⊔
      clearL.mb ((codeL Θ).exec ((LS.rep (ev (rR 0)) logBody).exec ((LS.assign (cR 13) (ec 2)).exec
        ((LS.rep (ev (rR 0)) (mainBody Θ)).exec (constsL.exec ((LS.rep (ev (rR 0)) mBody).exec
          ((LS.assign (cR 11) (ec 1)).exec (wS r0 (clsR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0))))))))))))))) := rfl
  rw [e0, e1, e2, e3, e4, e5, e6]
  have hBC : 2 ≤ Θ.BC n := by unfold BC; omega
  have s1 : Nat.size 1 ≤ Θ.BC n := by simp; omega
  have s2 : Nat.size 2 ≤ Θ.BC n := by rw [two_size]; omega
  exact max_le s1 (max_le b1 (max_le b2 (max_le b3 (max_le s2 (max_le b4 (max_le b5 (b6 _)))))))

end Bits

/-! ### The classification leaf -/

theorem steps_cls (w : ℕ) (hw : 24 ≤ w) {n : ℕ} (d c : ℕ) (v : RegNode n) :
    ((clsCore Θ).rename (gEmb w hw)).steps (nodeSt (w + 1) n d c v) ≤ 100 * (n * n) + 1000 * n + 2000 := by
  rw [LS.steps_rename (gEmb_injective w hw), nodeSt_comp_gEmb]
  exact steps_clsCore Θ n d _ _

theorem mb_cls (w : ℕ) (hw : 24 ≤ w) {n : ℕ} (d c : ℕ) (hd : d ≤ n) (v : RegNode n) :
    ((clsCore Θ).rename (gEmb w hw)).mb (nodeSt (w + 1) n d c v) ≤ Θ.BC n := by
  rw [LS.mb_rename (gEmb_injective w hw), nodeSt_comp_gEmb]
  exact mb_clsCore Θ hd (encE_lt v.E) (encA_lt v.A)

open Polynomial in
/-- **The classification leaf.** -/
theorem cls_leaf_proof (hΘ : Θ.Supported) :
    ∃ w₀, ∀ w ≥ w₀, ∃ (cls : LS (14 + (w + 1))) (S B : Polynomial ℕ), ClsSpec w Θ cls S B := by
  obtain ⟨hD, hC, -⟩ := hΘ
  have hε := hD.ε_pos
  have hK : 0 < Θ.K := by have := hD.K_ge; linarith
  refine ⟨24, fun w hw => ⟨(clsCore Θ).rename (gEmb w hw), C 100 * X ^ 2 + C 1000 * X + C 2000,
    C (10 ^ 7 + 4) * (X ^ 2 + C 20 * X + C (20 + Θ.m₁)) + C (10 ^ 7 * (CT Θ + 1) + 6), ?_⟩⟩
  intro n d hd c hc v
  refine ⟨exec_cls w hw Θ hε hK hD.δZ_pos hD.ηZ_pos hC hD.B_pos d c (by omega) v, ?_, ?_⟩
  · have := steps_cls Θ w hw d c v
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    refine this.trans (le_of_eq ?_)
    ring
  · have := mb_cls Θ w hw d c (by omega) v
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    refine this.trans (le_of_eq ?_)
    unfold BC MR; ring

end

end FullParams

end RegularSampling
