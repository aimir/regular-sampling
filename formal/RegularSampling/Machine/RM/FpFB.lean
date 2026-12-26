/-
  Certified numerics on the machine: the FB and FB′ constants `c_FB`, `c_FB′` as exact fractions (layout `HS 96 24`).

  From the residual degrees at the positions (array `0`, count `0`, as the node reader leaves them): `M` (`40`),
  `M₂` (`41`), `Δ` (`42`), `Σ[y]₂²` (`43`), `⌊log₂ m⌋ + 1` (`44`), the caps `J` (`45`) and `L₀` (`46`),
  `|pairings| = npair M` (`47`) and `∏ y!` (`48`); then the path sums of `SigmaClosed` as fractions:
  `c_FB = (49)/(50)` and `c_FB′ = (51)/(52)` (`fbP_HT`).
-/
import RegularSampling.Machine.RM.FpQ
import RegularSampling.Graph.SigmaClosed

namespace RegularSampling

namespace RM

namespace HL

open Num Finset

/-! ### Elementary counts -/

theorem sum_lt_ind (a : ℕ) : ∀ N, ∑ t ∈ range N, (if t < a then 1 else 0) = min a N
  | 0 => by simp
  | N + 1 => by
    rw [sum_range_succ, sum_lt_ind a N]
    split_ifs with h <;> omega

theorem npair_even : ∀ k, PairDec.npair (2 * k) = ∏ i ∈ range k, (2 * i + 1)
  | 0 => rfl
  | k + 1 => by rw [PairDec.npair_even_succ, npair_even k, prod_range_succ, mul_comm]

theorem npair_odd : ∀ k, PairDec.npair (2 * k + 1) = 0
  | 0 => rfl
  | k + 1 => by rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, PairDec.npair, npair_odd k, mul_zero]

theorem npair_eq (M : ℕ) :
    PairDec.npair M = if M % 2 = 0 then ∏ i ∈ range (M / 2), (2 * i + 1) else 0 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' M
  · rw [if_pos (by omega), show 2 * k / 2 = k by omega, npair_even]
  · rw [if_neg (by omega), npair_odd]

theorem log_sum (m : ℕ) : ∑ t ∈ range m, (if 2 ^ (t + 1) ≤ m then 1 else 0) = Nat.log 2 m := by
  have e : ∀ t, (2 ^ (t + 1) ≤ m) ↔ t < Nat.log 2 m := by
    intro t
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [← Nat.succ_le_iff, Nat.le_log_iff_pow_le (by norm_num) hm.ne']
  simp only [e]
  rw [sum_lt_ind, min_eq_left (Nat.log_le_self 2 m)]

theorem sup_sum (s : Finset ℕ) (g : ℕ → ℕ) (N : ℕ) (hN : s.sup g ≤ N) :
    ∑ t ∈ range N, (if 0 < ∑ p ∈ s, (if t < g p then 1 else 0) then 1 else 0) = s.sup g := by
  have e : ∀ t, (0 < ∑ p ∈ s, (if t < g p then 1 else 0)) ↔ t < s.sup g := by
    intro t
    rw [Finset.lt_sup_iff]
    constructor
    · intro h
      by_contra hc
      push_neg at hc
      exact h.ne' (Finset.sum_eq_zero fun p hp => if_neg (not_lt.2 (hc p hp)))
    · rintro ⟨p, hp, hlt⟩
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun p => if t < g p then 1 else 0)
        (fun _ _ => Nat.zero_le _) hp)
      simp [hlt]
  simp only [e]
  rw [sum_lt_ind, min_eq_left hN]

/-! ### The values -/

section Vals

variable (m : ℕ) (ys : ℕ → ℕ)

def fbM : ℕ := ∑ p ∈ range m, ys p
def fbM2 : ℕ := ∑ p ∈ range m, ys p * (ys p - 1)
def fbDl : ℕ := (range m).sup ys
def fbSq : ℕ := ∑ p ∈ range m, (ys p * (ys p - 1)) ^ 2
def fbLg : ℕ := Nat.log 2 m + 1
def fbJ : ℕ := (fbM2 m ys ^ 2 + fbM m ys ^ 2 - 1) / fbM m ys ^ 2 + fbLg m
def fbL : ℕ := (2 * fbM2 m ys + fbM m ys - 2) / (fbM m ys - 1) + fbLg m
def fbBD (i : ℕ) : ℕ :=
  ((fbM2 m ys : ℤ) ^ 2 - fbSq m ys - 3 * fbM m ys * fbDl m ys ^ 4 - 4 * fbM m ys * fbDl m ys ^ 3 -
    24 * i * fbDl m ys * fbM2 m ys).toNat
def fbBL (t j : ℕ) : ℕ :=
  (((fbM2 m ys : ℤ) - t * fbDl m ys ^ 2) * fbM m ys - 4 * j * fbM m ys - 8 * j * fbDl m ys * fbM m ys -
    6 * fbDl m ys * fbM2 m ys - 2 * t * fbM2 m ys - 4 * j * fbM2 m ys - 2 * fbDl m ys ^ 2 * fbM2 m ys).toNat
def fbP : ℕ := PairDec.npair (fbM m ys)
def fbF : ℕ := ∏ p ∈ range m, (ys p).factorial
def fbFD (i : ℕ) : ℕ := 4 * (i + 1) * fbM m ys ^ 2
def fbFL (t : ℕ) : ℕ := 2 * (t + 1) * fbM m ys ^ 2
/-- The FB path sum's numerator. -/
def fbS : ℕ := ∑ j ∈ range (fbJ m ys + 1),
  (∏ i ∈ range j, fbBD m ys i) * ∏ t ∈ range (fbJ m ys - j), fbFD m ys (j + t)
/-- The FB′ column sums' numerators. -/
def fbLs (j : ℕ) : ℕ := ∑ l ∈ range (fbL m ys + 1),
  (∏ t ∈ range l, fbBL m ys t j) * ∏ s ∈ range (fbL m ys - l), fbFL m ys (l + s)
def fbSp : ℕ := ∑ j ∈ range (fbJ m ys + 1),
  (∏ i ∈ range j, fbBD m ys i) * (∏ t ∈ range (fbJ m ys - j), fbFD m ys (j + t)) * fbLs m ys j
/-- **`c_FB = fbN/fbD`, `c_FB′ = fbNp/fbDp`.** -/
def fbN : ℕ := if 0 < fbM m ys then fbF m ys * fbS m ys else fbF m ys
def fbD : ℕ := if 0 < fbM m ys then fbP m ys * ∏ i ∈ range (fbJ m ys), fbFD m ys i else fbP m ys
def fbNp : ℕ := if 0 < fbM m ys then fbF m ys * fbSp m ys else fbF m ys
def fbDp : ℕ := if 0 < fbM m ys then
  fbP m ys * (∏ i ∈ range (fbJ m ys), fbFD m ys i) * ∏ t ∈ range (fbL m ys), fbFL m ys t else fbP m ys

end Vals

/-! ### The expressions -/

/-- `y` at the innermost local. -/
def yE : E := qg 0 (qL 0)
def mME : E := qS (qv 0) yE
def m2E : E := qS (qv 0) (qm yE (qs yE (qc 1)))
def dlE : E := qS (qv 40) (ql (qc 0) (qS (qv 0) (ql (qL 1) (qg 0 (qL 0)))))
def sqFE : E := qS (qv 0) (qT (qm yE (qs yE (qc 1))) (qm (qL 0) (qL 0)))
def lgE : E := qa (qS (qv 0) (qs (qc 1) (ql (qv 0) (qP (qa (qL 0) (qc 1)) (qc 2))))) (qc 1)
def cjE : E := qa (qI (ql (qc 0) (qv 40))
  (qdv (qs (qa (qm (qv 41) (qv 41)) (qm (qv 40) (qv 40))) (qc 1)) (qm (qv 40) (qv 40))) (qc 0)) (qv 44)
def clE : E := qa (qI (ql (qc 1) (qv 40))
  (qdv (qs (qa (qm (qc 2) (qv 41)) (qv 40)) (qc 2)) (qs (qv 40) (qc 1))) (qc 0)) (qv 44)
def npE : E := qI (qe (qo (qv 40) (qc 2)) (qc 0)) (qP (qdv (qv 40) (qc 2)) (qa (qm (qc 2) (qL 0)) (qc 1))) (qc 0)
def fyE : E := qP (qv 0) (qP (qg 0 (qL 0)) (qa (qL 0) (qc 1)))

def d4E : E := qm (qm (qv 42) (qv 42)) (qm (qv 42) (qv 42))
def d3E : E := qm (qm (qv 42) (qv 42)) (qv 42)
/-- `max 0 x` of the let-bound value. -/
def clampE : E := qI (ql (qL 0) (qc 0)) (qc 0) (qL 0)
/-- `b̲_D(i)`. -/
def bDE (iE : E) : E := qT (qs (qs (qs (qs (qm (qv 41) (qv 41)) (qv 43)) (qm (qm (qc 3) (qv 40)) d4E))
  (qm (qm (qc 4) (qv 40)) d3E)) (qm (qm (qm (qc 24) iE) (qv 42)) (qv 41))) clampE
/-- `4(i+1)M²`. -/
def fDE (iE : E) : E := qm (qm (qc 4) (qa iE (qc 1))) (qm (qv 40) (qv 40))
/-- `b̲_L(t, j)`. -/
def bLE (tE jE : E) : E := qT (qs (qs (qs (qs (qs (qs (qm (qs (qv 41) (qm tE (qm (qv 42) (qv 42)))) (qv 40))
  (qm (qm (qc 4) jE) (qv 40))) (qm (qm (qm (qc 8) jE) (qv 42)) (qv 40))) (qm (qm (qc 6) (qv 42)) (qv 41)))
  (qm (qm (qc 2) tE) (qv 41))) (qm (qm (qc 4) jE) (qv 41))) (qm (qm (qc 2) (qm (qv 42) (qv 42))) (qv 41))) clampE
/-- `2(t+1)M²`. -/
def fLE (tE : E) : E := qm (qm (qc 2) (qa tE (qc 1))) (qm (qv 40) (qv 40))
/-- The FB′ column sum at the local `j` (index `0`). -/
def lsE : E := qS (qa (qv 46) (qc 1))
  (qm (qP (qL 0) (bLE (qL 0) (qL 2))) (qP (qs (qv 46) (qL 0)) (fLE (qa (qL 1) (qL 0)))))
/-- The FB path term at the local `j`. -/
def ptE : E := qm (qP (qL 0) (bDE (qL 0))) (qP (qs (qv 45) (qL 0)) (fDE (qa (qL 1) (qL 0))))
def nFE : E := qI (ql (qc 0) (qv 40)) (qm (qv 48) (qS (qa (qv 45) (qc 1)) ptE)) (qv 48)
def dFE : E := qI (ql (qc 0) (qv 40)) (qm (qv 47) (qP (qv 45) (fDE (qL 0)))) (qv 47)
def nFpE : E := qI (ql (qc 0) (qv 40)) (qm (qv 48) (qS (qa (qv 45) (qc 1)) (qm ptE lsE))) (qv 48)
def dFpE : E := qI (ql (qc 0) (qv 40)) (qm (qm (qv 47) (qP (qv 45) (fDE (qL 0)))) (qP (qv 46) (fLE (qL 0)))) (qv 47)

/-- The thirteen expressions of the block, in order. -/
def fbEs : List E := [mME, m2E, dlE, sqFE, lgE, cjE, clE, npE, fyE, nFE, dFE, nFpE, dFpE]

theorem fb_chk : ∀ e ∈ fbEs, e.gv 76 = true ∧ e.lc 0 = true ∧ 76 + e.dep ≤ 96 ∧ e.ni = true := by
  intro e he
  simp only [fbEs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  refine ⟨rfl, rfl, ?_, rfl⟩ <;> decide

/-! ### Values of the expressions -/

theorem cast_mul_pred (y : ℕ) : ((y * (y - 1) : ℕ) : ℤ) = (y : ℤ) * ((y : ℤ) - 1) := by
  rcases y with _ | y
  · simp
  · push_cast [Nat.add_sub_cancel]; ring

/-- The block's input: the residual degrees at the positions. -/
structure FBCtx (m : ℕ) (ys : ℕ → ℕ) (σ : St 96 24) : Prop where
  h0 : σ.s 0 = m
  hA : ∀ p < m, σ.A 0 p = ys p

section Ev

variable {m : ℕ} {ys : ℕ → ℕ} {σ : St 96 24} (C : FBCtx m ys σ)
include C

theorem yE_ev {p : ℕ} (hp : p < m) (ρ : List ℤ) : yE.ev ((p : ℤ) :: ρ) σ = ys p := by
  simp only [yE, ev_qg, ev_qL, List.getD_cons_zero, Int.toNat_natCast, C.hA p hp]

theorem mME_ev : mME.ev [] σ = fbM m ys := by
  simp only [mME, ev_qS, ev_qv, C.h0, Int.toNat_natCast]
  rw [sum_congr rfl fun p hp => yE_ev C (mem_range.1 hp) [], fbM]; push_cast; rfl

theorem m2E_ev : m2E.ev [] σ = fbM2 m ys := by
  simp only [m2E, ev_qS, ev_qm, ev_qs, ev_qc, ev_qv, C.h0, Int.toNat_natCast]
  rw [sum_congr rfl fun p hp => by rw [yE_ev C (mem_range.1 hp)], fbM2, Nat.cast_sum]
  exact sum_congr rfl fun p _ => (cast_mul_pred _).symm

theorem sqFE_ev : sqFE.ev [] σ = fbSq m ys := by
  simp only [sqFE, ev_qS, ev_qT, ev_qm, ev_qs, ev_qc, ev_qv, ev_qL, List.getD_cons_zero, C.h0, Int.toNat_natCast]
  rw [sum_congr rfl fun p hp => by rw [yE_ev C (mem_range.1 hp)], fbSq, Nat.cast_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [Nat.cast_pow, cast_mul_pred]; ring

theorem dlE_ev (h40 : σ.s 40 = fbM m ys) : dlE.ev [] σ = fbDl m ys := by
  have hN : (range m).sup ys ≤ fbM m ys :=
    Finset.sup_le fun p hp => single_le_sum (f := ys) (fun _ _ => Nat.zero_le _) hp
  simp only [dlE, ev_qS, ev_ql, ev_qg, ev_qL, ev_qc, ev_qv, List.getD_cons_zero, List.getD_cons_succ, C.h0, h40,
    Int.toNat_natCast]
  rw [fbDl, ← sup_sum (range m) ys _ hN]
  push_cast
  refine sum_congr rfl fun t _ => ?_
  have e : ∑ p ∈ range m, (if (t : ℤ) < σ.A 0 p then (1 : ℤ) else 0) =
      ((∑ p ∈ range m, (if t < ys p then 1 else 0) : ℕ) : ℤ) := by
    push_cast
    exact sum_congr rfl fun p hp => by rw [C.hA p (mem_range.1 hp)]; simp only [Nat.cast_lt]
  rw [e]
  simp only [Nat.cast_pos]

theorem lgE_ev : lgE.ev [] σ = fbLg m := by
  simp only [lgE, ev_qa, ev_qS, ev_qs, ev_ql, ev_qP, ev_qL, ev_qc, ev_qv, List.getD_cons_zero, C.h0,
    Int.toNat_natCast, prod_const, card_range]
  rw [fbLg, ← log_sum]
  push_cast
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [show ((t : ℤ) + 1).toNat = t + 1 by omega]
  by_cases h : 2 ^ (t + 1) ≤ m
  · rw [if_neg (by exact_mod_cast not_lt.2 h), if_pos h]; norm_num
  · rw [if_pos (by exact_mod_cast not_le.1 h), if_neg h]; norm_num

theorem cjE_ev (h40 : σ.s 40 = fbM m ys) (h41 : σ.s 41 = fbM2 m ys) (h44 : σ.s 44 = fbLg m) :
    cjE.ev [] σ = fbJ m ys := by
  simp only [cjE, ev_qa, ev_qI, ev_ql, ev_qdv, ev_qs, ev_qm, ev_qc, ev_qv, h40, h41, h44]
  rw [fbJ]
  rcases Nat.eq_zero_or_pos (fbM m ys) with h | h
  · rw [h]; simp
  · rw [if_pos (by simp; omega)]
    have h1 : 1 ≤ fbM2 m ys ^ 2 + fbM m ys ^ 2 := le_add_left (Nat.one_le_pow _ _ h)
    push_cast [Nat.cast_sub h1]
    ring_nf

theorem clE_ev (h40 : σ.s 40 = fbM m ys) (h41 : σ.s 41 = fbM2 m ys) (h44 : σ.s 44 = fbLg m) :
    clE.ev [] σ = fbL m ys := by
  simp only [clE, ev_qa, ev_qI, ev_ql, ev_qdv, ev_qs, ev_qm, ev_qc, ev_qv, h40, h41, h44]
  rw [fbL]
  by_cases h : 1 < fbM m ys
  · rw [if_pos (by simp; exact_mod_cast h)]
    have h1 : 2 ≤ 2 * fbM2 m ys + fbM m ys := by omega
    push_cast [Nat.cast_sub h1, Nat.cast_sub (show 1 ≤ fbM m ys by omega)]
    ring_nf
  · rw [if_neg (by simp; omega), show fbM m ys - 1 = 0 by omega, Nat.div_zero]
    simp

theorem npE_ev (h40 : σ.s 40 = fbM m ys) : npE.ev [] σ = fbP m ys := by
  simp only [npE, ev_qI, ev_qe, ev_qo, ev_qP, ev_qdv, ev_qa, ev_qm, ev_qL, ev_qc, ev_qv, List.getD_cons_zero, h40]
  rw [fbP, npair_eq]
  by_cases h : fbM m ys % 2 = 0
  · rw [if_pos (by omega), if_pos h, show ((fbM m ys : ℤ) / 2).toNat = fbM m ys / 2 by omega]
    push_cast; rfl
  · rw [if_neg (by omega), if_neg h]; simp

theorem fyE_ev : fyE.ev [] σ = fbF m ys := by
  simp only [fyE, ev_qP, ev_qg, ev_qa, ev_qL, ev_qc, ev_qv, List.getD_cons_zero, C.h0, Int.toNat_natCast]
  rw [fbF, Nat.cast_prod]
  refine prod_congr rfl fun p hp => ?_
  rw [C.hA p (mem_range.1 hp), Int.toNat_natCast, ← prod_range_add_one_eq_factorial]; push_cast; rfl

end Ev

theorem clamp_eq {x y : ℤ} (h : x = y) :
    (if (if x < 0 then (1 : ℤ) else 0) ≠ 0 then (0 : ℤ) else x) = (y.toNat : ℤ) := by
  subst h; split_ifs <;> omega

/-- The parameters' registers. -/
structure FBRegs (m : ℕ) (ys : ℕ → ℕ) (σ : St 96 24) : Prop where
  h40 : σ.s 40 = fbM m ys
  h41 : σ.s 41 = fbM2 m ys
  h42 : σ.s 42 = fbDl m ys
  h43 : σ.s 43 = fbSq m ys
  h44 : σ.s 44 = fbLg m
  h45 : σ.s 45 = fbJ m ys
  h46 : σ.s 46 = fbL m ys
  h47 : σ.s 47 = fbP m ys
  h48 : σ.s 48 = fbF m ys

section EvP

variable {m : ℕ} {ys : ℕ → ℕ} {σ : St 96 24} (G : FBRegs m ys σ)
include G

theorem bDE_ev (iE : E) (ρ : List ℤ) (i : ℕ) (hi : iE.ev ρ σ = i) : (bDE iE).ev ρ σ = fbBD m ys i := by
  simp only [bDE, d4E, d3E, clampE, ev_qT, ev_qI, ev_ql, ev_qs, ev_qm, ev_qc, ev_qv, ev_qL, List.getD_cons_zero, hi,
    G.h40, G.h41, G.h42, G.h43]
  rw [fbBD]; exact clamp_eq (by ring)

theorem bLE_ev (tE jE : E) (ρ : List ℤ) (t j : ℕ) (ht : tE.ev ρ σ = t) (hj : jE.ev ρ σ = j) :
    (bLE tE jE).ev ρ σ = fbBL m ys t j := by
  simp only [bLE, clampE, ev_qT, ev_qI, ev_ql, ev_qs, ev_qm, ev_qc, ev_qv, ev_qL, List.getD_cons_zero, ht, hj,
    G.h40, G.h41, G.h42]
  rw [fbBL]; exact clamp_eq (by ring)

theorem fDE_ev (iE : E) (ρ : List ℤ) (i : ℕ) (hi : iE.ev ρ σ = i) : (fDE iE).ev ρ σ = fbFD m ys i := by
  simp only [fDE, ev_qm, ev_qa, ev_qc, ev_qv, hi, G.h40, fbFD]; push_cast; ring

theorem fLE_ev (tE : E) (ρ : List ℤ) (t : ℕ) (ht : tE.ev ρ σ = t) : (fLE tE).ev ρ σ = fbFL m ys t := by
  simp only [fLE, ev_qm, ev_qa, ev_qc, ev_qv, ht, G.h40, fbFL]; push_cast; ring

theorem lsE_ev (j : ℕ) (ρ : List ℤ) : lsE.ev ((j : ℤ) :: ρ) σ = fbLs m ys j := by
  simp only [lsE, ev_qS, ev_qm, ev_qP, ev_qs, ev_qa, ev_qc, ev_qv, ev_qL, List.getD_cons_zero, G.h46]
  rw [fbLs, show ((fbL m ys : ℤ) + 1).toNat = fbL m ys + 1 by omega, Nat.cast_sum]
  refine sum_congr rfl fun l hl => ?_
  have hlL : l ≤ fbL m ys := Nat.lt_succ_iff.1 (mem_range.1 hl)
  rw [Int.toNat_natCast, show ((fbL m ys : ℤ) - l).toNat = fbL m ys - l by omega, Nat.cast_mul, Nat.cast_prod,
    Nat.cast_prod]
  congr 1
  · exact prod_congr rfl fun t _ => bLE_ev G _ _ _ t j (by simp) (by simp)
  · exact prod_congr rfl fun s _ => fLE_ev G _ _ (l + s) (by simp)

theorem ptE_ev (j : ℕ) (hj : j ≤ fbJ m ys) (ρ : List ℤ) :
    ptE.ev ((j : ℤ) :: ρ) σ = ((∏ i ∈ range j, fbBD m ys i) * ∏ t ∈ range (fbJ m ys - j), fbFD m ys (j + t) : ℕ) := by
  simp only [ptE, ev_qm, ev_qP, ev_qs, ev_qv, ev_qL, List.getD_cons_zero, G.h45, Int.toNat_natCast]
  rw [show ((fbJ m ys : ℤ) - j).toNat = fbJ m ys - j by omega, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
  congr 1
  · exact prod_congr rfl fun i _ => bDE_ev G _ _ i (by simp)
  · exact prod_congr rfl fun t _ => fDE_ev G _ _ (j + t) (by simp)

theorem nFE_ev : nFE.ev [] σ = fbN m ys := by
  simp only [nFE, ev_qI, ev_ql, ev_qm, ev_qS, ev_qa, ev_qc, ev_qv, G.h40, G.h45, G.h48]
  rw [fbN, show ((fbJ m ys : ℤ) + 1).toNat = fbJ m ys + 1 by omega]
  by_cases h : 0 < fbM m ys
  · rw [if_pos (by simp; omega), if_pos h, fbS, Nat.cast_mul, Nat.cast_sum]
    congr 1
    exact sum_congr rfl fun j hj => ptE_ev G j (Nat.lt_succ_iff.1 (mem_range.1 hj)) []
  · rw [if_neg (by simp; omega), if_neg h]

theorem dFE_ev : dFE.ev [] σ = fbD m ys := by
  simp only [dFE, ev_qI, ev_ql, ev_qm, ev_qP, ev_qc, ev_qv, G.h40, G.h45, G.h47, Int.toNat_natCast]
  rw [fbD]
  by_cases h : 0 < fbM m ys
  · rw [if_pos (by simp; omega), if_pos h, Nat.cast_mul, Nat.cast_prod]
    congr 1
    exact prod_congr rfl fun i _ => fDE_ev G _ _ i (by simp)
  · rw [if_neg (by simp; omega), if_neg h]

theorem nFpE_ev : nFpE.ev [] σ = fbNp m ys := by
  simp only [nFpE, ev_qI, ev_ql, ev_qm, ev_qS, ev_qa, ev_qc, ev_qv, G.h40, G.h45, G.h48]
  rw [fbNp, show ((fbJ m ys : ℤ) + 1).toNat = fbJ m ys + 1 by omega]
  by_cases h : 0 < fbM m ys
  · rw [if_pos (by simp; omega), if_pos h, fbSp, Nat.cast_mul, Nat.cast_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [ptE_ev G j (Nat.lt_succ_iff.1 (mem_range.1 hj)), lsE_ev G]; push_cast; ring
  · rw [if_neg (by simp; omega), if_neg h]

theorem dFpE_ev : dFpE.ev [] σ = fbDp m ys := by
  simp only [dFpE, ev_qI, ev_ql, ev_qm, ev_qP, ev_qc, ev_qv, G.h40, G.h45, G.h46, G.h47, Int.toNat_natCast]
  rw [fbDp]
  by_cases h : 0 < fbM m ys
  · rw [if_pos (by simp; omega), if_pos h, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod,
      prod_congr rfl (fun i _ => fDE_ev G _ _ i (by simp)), prod_congr rfl (fun t _ => fLE_ev G _ _ t (by simp))]
  · rw [if_neg (by simp; omega), if_neg h]

end EvP

/-! ### Side conditions -/

/-- The size hypotheses of the block. -/
structure FBB (m : ℕ) (ys : ℕ → ℕ) (K μ L : ℕ) : Prop where
  hμ1 : 1 ≤ μ
  hKμ : K ≤ 2 ^ μ
  hmK : m ≤ K
  hmL : m ≤ L
  hyK : ∀ p < m, ys p ≤ K
  hMK : fbM m ys ≤ K
  hJK : fbJ m ys + 1 ≤ K
  hLK : fbL m ys + 1 ≤ K
  h24 : 24 ≤ 2 ^ μ
  hM2 : fbM2 m ys ≤ 2 ^ μ
  hDl : fbDl m ys ≤ 2 ^ μ
  hSq : fbSq m ys ≤ 2 ^ μ
  hLg : fbLg m ≤ 2 ^ μ
  hP : fbP m ys ≤ 2 ^ μ
  hF : fbF m ys ≤ 2 ^ μ

section Sd

variable {m : ℕ} {ys : ℕ → ℕ} {K μ L : ℕ} {σ : St 96 24} (C : FBCtx m ys σ) (B : FBB m ys K μ L)
include C B

theorem fb_small : ∀ c : ℕ, c ≤ 24 → |(c : ℤ)| ≤ 2 ^ μ := fun c hc => leaf_nat (le_trans hc B.h24)

theorem yE_sd {p : ℕ} (hp : p < m) (ρ : List ℤ) : yE.Sd L K μ ((p : ℤ) :: ρ) σ := by
  simp only [yE, Sd_qg, Sd_qL, ev_qL, List.getD_cons_zero, Int.toNat_natCast, C.hA p hp]
  refine ⟨trivial, by positivity, ?_, leaf_nat (le_trans (B.hyK p hp) B.hKμ)⟩
  exact_mod_cast lt_of_lt_of_le hp B.hmL

theorem a0_sd : |(m : ℤ)| ≤ 2 ^ μ := leaf_nat (le_trans B.hmK B.hKμ)

theorem mME_sd : mME.Sd L K μ [] σ := by
  simp only [mME, Sd_qS, Sd_qv, ev_qv, C.h0, Int.toNat_natCast]
  exact ⟨a0_sd C B, B.hmK, fun p hp => yE_sd C B hp []⟩

theorem m2E_sd : m2E.Sd L K μ [] σ := by
  simp only [m2E, Sd_qS, Sd_qm, Sd_qs, Sd_qc, Sd_qv, ev_qv, C.h0, Int.toNat_natCast]
  exact ⟨a0_sd C B, B.hmK, fun p hp => ⟨yE_sd C B hp [], yE_sd C B hp [], by simpa using fb_small C B 1 (by norm_num)⟩⟩

theorem dlE_sd (h40 : σ.s 40 = fbM m ys) : dlE.Sd L K μ [] σ := by
  simp only [dlE, Sd_qS, Sd_ql, Sd_qc, Sd_qL, Sd_qv, ev_qv, C.h0, h40, Int.toNat_natCast]
  refine ⟨leaf_nat (le_trans B.hMK B.hKμ), B.hMK, fun t _ => ⟨by simp,
    a0_sd C B, B.hmK, fun p hp => ⟨trivial, yE_sd C B hp _⟩⟩⟩

theorem sqFE_sd : sqFE.Sd L K μ [] σ := by
  simp only [sqFE, Sd_qS, Sd_qT, Sd_qm, Sd_qs, Sd_qc, Sd_qL, Sd_qv, ev_qv, C.h0, Int.toNat_natCast]
  exact ⟨a0_sd C B, B.hmK, fun p hp => ⟨⟨yE_sd C B hp [], yE_sd C B hp [],
    by simpa using fb_small C B 1 (by norm_num)⟩, trivial, trivial⟩⟩

theorem lgE_sd : lgE.Sd L K μ [] σ := by
  have l1 : |(1 : ℤ)| ≤ 2 ^ μ := by simpa using fb_small C B 1 (by norm_num)
  have l2 : |(2 : ℤ)| ≤ 2 ^ μ := by simpa using fb_small C B 2 (by norm_num)
  have hmK := B.hmK
  simp only [lgE, Sd_qa, Sd_qS, Sd_qs, Sd_ql, Sd_qP, Sd_qc, Sd_qL, Sd_qv, ev_qv, ev_qa, ev_qL, ev_qc,
    List.getD_cons_zero, C.h0, Int.toNat_natCast]
  refine ⟨⟨a0_sd C B, hmK, fun t ht => ⟨l1, a0_sd C B, ⟨trivial, l1⟩, by omega, fun _ _ => l2⟩⟩, l1⟩


theorem cjE_sd (h40 : σ.s 40 = fbM m ys) (h41 : σ.s 41 = fbM2 m ys) (h44 : σ.s 44 = fbLg m) :
    cjE.Sd L K μ [] σ := by
  have a40 := leaf_nat (le_trans B.hMK B.hKμ)
  simp only [cjE, Sd_qa, Sd_qI, Sd_ql, Sd_qdv, Sd_qs, Sd_qm, Sd_qc, Sd_qv, ev_ql, ev_qc, ev_qv, ev_qm, h40, h41, h44]
  refine ⟨⟨⟨by simp, a40⟩, fun h => ⟨⟨⟨⟨leaf_nat B.hM2, leaf_nat B.hM2⟩, a40, a40⟩,
    by simpa using fb_small C B 1 (by norm_num)⟩, ⟨a40, a40⟩, ?_⟩,
    fun _ => by simp⟩, leaf_nat B.hLg⟩
  have : (0 : ℤ) < fbM m ys := by by_contra hc; exact h (if_neg hc)
  positivity

theorem clE_sd (h40 : σ.s 40 = fbM m ys) (h41 : σ.s 41 = fbM2 m ys) (h44 : σ.s 44 = fbLg m) :
    clE.Sd L K μ [] σ := by
  have a40 := leaf_nat (le_trans B.hMK B.hKμ)
  have l1 : |(1 : ℤ)| ≤ 2 ^ μ := by simpa using fb_small C B 1 (by norm_num)
  have l2 : |(2 : ℤ)| ≤ 2 ^ μ := by simpa using fb_small C B 2 (by norm_num)
  simp only [clE, Sd_qa, Sd_qI, Sd_ql, Sd_qdv, Sd_qs, Sd_qm, Sd_qc, Sd_qv, ev_ql, ev_qc, ev_qv, ev_qs, h40, h41, h44]
  refine ⟨⟨⟨l1, a40⟩, fun h => ⟨⟨⟨⟨l2, leaf_nat B.hM2⟩, a40⟩, l2⟩, ⟨a40, l1⟩, ?_⟩, fun _ => by simp⟩, leaf_nat B.hLg⟩
  have : (1 : ℤ) < fbM m ys := by by_contra hc; exact h (if_neg hc)
  omega

theorem npE_sd (h40 : σ.s 40 = fbM m ys) : npE.Sd L K μ [] σ := by
  have a40 := leaf_nat (le_trans B.hMK B.hKμ)
  have l1 : |(1 : ℤ)| ≤ 2 ^ μ := by simpa using fb_small C B 1 (by norm_num)
  have l2 : |(2 : ℤ)| ≤ 2 ^ μ := by simpa using fb_small C B 2 (by norm_num)
  have hMK := B.hMK
  simp only [npE, Sd_qI, Sd_qe, Sd_qo, Sd_qP, Sd_qdv, Sd_qa, Sd_qm, Sd_qc, Sd_qL, Sd_qv, ev_qc, ev_qv, ev_qdv, h40]
  exact ⟨⟨⟨a40, l2, by norm_num⟩, by simp⟩, fun _ => ⟨⟨a40, l2, by norm_num⟩, by omega,
    fun _ _ => ⟨⟨l2, trivial⟩, l1⟩⟩, fun _ => by simp⟩

theorem fyE_sd : fyE.Sd L K μ [] σ := by
  have l1 : |(1 : ℤ)| ≤ 2 ^ μ := by simpa using fb_small C B 1 (by norm_num)
  simp only [fyE, Sd_qP, Sd_qa, Sd_qc, Sd_qL, Sd_qv, ev_qv, ev_qg, ev_qL, List.getD_cons_zero, C.h0,
    Int.toNat_natCast]
  refine ⟨a0_sd C B, B.hmK, fun p hp => ⟨yE_sd C B hp [], ?_, fun _ _ => ⟨trivial, l1⟩⟩⟩
  rw [C.hA p hp, Int.toNat_natCast]; exact B.hyK p hp

end Sd

section SdP

variable {m : ℕ} {ys : ℕ → ℕ} {K μ L : ℕ} {σ : St 96 24} (G : FBRegs m ys σ) (B : FBB m ys K μ L)
include G B

theorem fb_lits : |(0 : ℤ)| ≤ 2 ^ μ ∧ |(1 : ℤ)| ≤ 2 ^ μ ∧ |(2 : ℤ)| ≤ 2 ^ μ ∧ |(3 : ℤ)| ≤ 2 ^ μ ∧
    |(4 : ℤ)| ≤ 2 ^ μ ∧ |(6 : ℤ)| ≤ 2 ^ μ ∧ |(8 : ℤ)| ≤ 2 ^ μ ∧ |(24 : ℤ)| ≤ 2 ^ μ := by
  have h := B.h24
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_of_pos (by norm_num)] <;>
    exact_mod_cast (show _ ≤ 2 ^ μ by omega)

theorem fb_regs : |σ.s 40| ≤ 2 ^ μ ∧ |σ.s 41| ≤ 2 ^ μ ∧ |σ.s 42| ≤ 2 ^ μ ∧ |σ.s 43| ≤ 2 ^ μ ∧
    |σ.s 45| ≤ 2 ^ μ ∧ |σ.s 46| ≤ 2 ^ μ ∧ |σ.s 47| ≤ 2 ^ μ ∧ |σ.s 48| ≤ 2 ^ μ := by
  rw [G.h40, G.h41, G.h42, G.h43, G.h45, G.h46, G.h47, G.h48]
  have hJ := B.hJK; have hL := B.hLK
  exact ⟨leaf_nat (le_trans B.hMK B.hKμ), leaf_nat B.hM2, leaf_nat B.hDl, leaf_nat B.hSq,
    leaf_nat (le_trans (by omega) B.hKμ), leaf_nat (le_trans (by omega) B.hKμ), leaf_nat B.hP, leaf_nat B.hF⟩

theorem clampE_sd (ρ : List ℤ) : clampE.Sd L K μ ρ σ := by
  simp only [clampE, Sd_qI, Sd_ql, Sd_qL, Sd_qc]
  exact ⟨⟨trivial, by simp⟩, fun _ => by simp, fun _ => trivial⟩

theorem bDE_sd (iE : E) (ρ : List ℤ) (hi : iE.Sd L K μ ρ σ) : (bDE iE).Sd L K μ ρ σ := by
  obtain ⟨-, -, -, l3, l4, -, -, l24⟩ := fb_lits G B
  obtain ⟨a40, a41, a42, a43, -⟩ := fb_regs G B
  simp only [bDE, d4E, d3E, Sd_qT, Sd_qs, Sd_qm, Sd_qc, Sd_qv]
  refine ⟨?_, clampE_sd G B _⟩
  repeat' apply And.intro
  all_goals assumption

theorem fDE_sd (iE : E) (ρ : List ℤ) (hi : iE.Sd L K μ ρ σ) : (fDE iE).Sd L K μ ρ σ := by
  obtain ⟨-, l1, -, -, l4, -⟩ := fb_lits G B
  obtain ⟨a40, -⟩ := fb_regs G B
  simp only [fDE, Sd_qm, Sd_qa, Sd_qc, Sd_qv]
  exact ⟨⟨l4, hi, l1⟩, a40, a40⟩

theorem bLE_sd (tE jE : E) (ρ : List ℤ) (ht : tE.Sd L K μ ρ σ) (hj : jE.Sd L K μ ρ σ) :
    (bLE tE jE).Sd L K μ ρ σ := by
  obtain ⟨-, -, l2, -, l4, l6, l8, -⟩ := fb_lits G B
  obtain ⟨a40, a41, a42, -⟩ := fb_regs G B
  simp only [bLE, Sd_qT, Sd_qs, Sd_qm, Sd_qc, Sd_qv]
  refine ⟨?_, clampE_sd G B _⟩
  repeat' apply And.intro
  all_goals assumption

theorem fLE_sd (tE : E) (ρ : List ℤ) (ht : tE.Sd L K μ ρ σ) : (fLE tE).Sd L K μ ρ σ := by
  obtain ⟨-, l1, l2, -⟩ := fb_lits G B
  obtain ⟨a40, -⟩ := fb_regs G B
  simp only [fLE, Sd_qm, Sd_qa, Sd_qc, Sd_qv]
  exact ⟨⟨l2, ht, l1⟩, a40, a40⟩

theorem lsE_sd (j : ℕ) (ρ : List ℤ) : lsE.Sd L K μ ((j : ℤ) :: ρ) σ := by
  obtain ⟨-, l1, -⟩ := fb_lits G B
  obtain ⟨-, -, -, -, -, a46, -⟩ := fb_regs G B
  rw [G.h46] at a46
  have hLK := B.hLK
  simp only [lsE, Sd_qS, Sd_qm, Sd_qP, Sd_qa, Sd_qs, Sd_qc, Sd_qL, Sd_qv, ev_qa, ev_qs, ev_qc, ev_qv, ev_qL,
    List.getD_cons_zero, G.h46, Int.toNat_natCast]
  refine ⟨⟨a46, l1⟩, by omega, fun l hl => ⟨⟨trivial, by omega, fun t _ => bLE_sd G B _ _ _ trivial trivial⟩,
    ⟨⟨a46, trivial⟩, by omega, fun s _ => fLE_sd G B _ _ (by simp)⟩⟩⟩

theorem ptE_sd (j : ℕ) (hj : j ≤ fbJ m ys) (ρ : List ℤ) : ptE.Sd L K μ ((j : ℤ) :: ρ) σ := by
  obtain ⟨-, -, -, -, a45, -⟩ := fb_regs G B
  rw [G.h45] at a45
  have hJK := B.hJK
  simp only [ptE, Sd_qm, Sd_qP, Sd_qs, Sd_qL, Sd_qv, ev_qs, ev_qv, ev_qL, List.getD_cons_zero, G.h45,
    Int.toNat_natCast]
  exact ⟨⟨trivial, by omega, fun i _ => bDE_sd G B _ _ trivial⟩, ⟨a45, trivial⟩, by omega,
    fun t _ => fDE_sd G B _ _ (by simp)⟩

theorem nFE_sd : nFE.Sd L K μ [] σ := by
  obtain ⟨l0, l1, -⟩ := fb_lits G B
  obtain ⟨a40, -, -, -, a45, -, -, a48⟩ := fb_regs G B
  rw [G.h45] at a45
  have hJK := B.hJK
  simp only [nFE, Sd_qI, Sd_ql, Sd_qm, Sd_qS, Sd_qa, Sd_qc, Sd_qv, ev_qa, ev_qc, ev_qv, G.h45]
  exact ⟨⟨l0, a40⟩, fun _ => ⟨a48, ⟨a45, l1⟩, by omega, fun j hj => ptE_sd G B j (by omega) []⟩, fun _ => a48⟩

theorem dFE_sd : dFE.Sd L K μ [] σ := by
  obtain ⟨l0, -⟩ := fb_lits G B
  obtain ⟨a40, -, -, -, a45, -, a47, -⟩ := fb_regs G B
  rw [G.h45] at a45
  have hJK := B.hJK
  simp only [dFE, Sd_qI, Sd_ql, Sd_qm, Sd_qP, Sd_qc, Sd_qv, ev_qv, G.h45, Int.toNat_natCast]
  exact ⟨⟨l0, a40⟩, fun _ => ⟨a47, a45, by omega, fun i _ => fDE_sd G B _ _ trivial⟩, fun _ => a47⟩

theorem nFpE_sd : nFpE.Sd L K μ [] σ := by
  obtain ⟨l0, l1, -⟩ := fb_lits G B
  obtain ⟨a40, -, -, -, a45, -, -, a48⟩ := fb_regs G B
  rw [G.h45] at a45
  have hJK := B.hJK
  simp only [nFpE, Sd_qI, Sd_ql, Sd_qm, Sd_qS, Sd_qa, Sd_qc, Sd_qv, ev_qa, ev_qc, ev_qv, G.h45]
  exact ⟨⟨l0, a40⟩, fun _ => ⟨a48, ⟨a45, l1⟩, by omega, fun j hj => ⟨ptE_sd G B j (by omega) [], lsE_sd G B j []⟩⟩,
    fun _ => a48⟩

theorem dFpE_sd : dFpE.Sd L K μ [] σ := by
  obtain ⟨l0, -⟩ := fb_lits G B
  obtain ⟨a40, -, -, -, a45, a46, a47, -⟩ := fb_regs G B
  rw [G.h45] at a45; rw [G.h46] at a46
  have hJK := B.hJK; have hLK := B.hLK
  simp only [dFpE, Sd_qI, Sd_ql, Sd_qm, Sd_qP, Sd_qc, Sd_qv, ev_qv, G.h45, G.h46, Int.toNat_natCast]
  exact ⟨⟨l0, a40⟩, fun _ => ⟨⟨a47, a45, by omega, fun i _ => fDE_sd G B _ _ trivial⟩, a46, by omega,
    fun t _ => fLE_sd G B _ _ trivial⟩, fun _ => a47⟩

end SdP

/-! ### The block -/

/-- The values written, in order (registers `40, …, 52`). -/
def fbV (m : ℕ) (ys : ℕ → ℕ) : ℕ → ℤ
  | 0 => fbM m ys | 1 => fbM2 m ys | 2 => fbDl m ys | 3 => fbSq m ys | 4 => fbLg m | 5 => fbJ m ys
  | 6 => fbL m ys | 7 => fbP m ys | 8 => fbF m ys | 9 => fbN m ys | 10 => fbD m ys | 11 => fbNp m ys
  | 12 => fbDp m ys | _ => 0

/-- The registers `40, …, 40 + k − 1` written. -/
def FBPre (R : St 96 24 → Prop) (m : ℕ) (ys : ℕ → ℕ) (k : ℕ) (σ : St 96 24) : Prop :=
  R σ ∧ ∀ x : Fin 96, 40 ≤ x.val → x.val < 40 + k → σ.s x = fbV m ys (x.val - 40)

/-- **The `c_FB`, `c_FB′` block.** -/
def fbProg : HS 96 24 :=
  .seq (asgP 40 76 mME) (.seq (asgP 41 76 m2E) (.seq (asgP 42 76 dlE) (.seq (asgP 43 76 sqFE)
    (.seq (asgP 44 76 lgE) (.seq (asgP 45 76 cjE) (.seq (asgP 46 76 clE) (.seq (asgP 47 76 npE)
      (.seq (asgP 48 76 fyE) (.seq (asgP 49 76 nFE) (.seq (asgP 50 76 dFE) (.seq (asgP 51 76 nFpE)
        (asgP 52 76 dFpE))))))))))))

/-- The operation count of the block. -/
def fbCS (K L : ℕ) : ℕ :=
  (mME.cb K L + 80) + ((m2E.cb K L + 80) + ((dlE.cb K L + 80) + ((sqFE.cb K L + 80) + ((lgE.cb K L + 80) +
    ((cjE.cb K L + 80) + ((clE.cb K L + 80) + ((npE.cb K L + 80) + ((fyE.cb K L + 80) + ((nFE.cb K L + 80) +
      ((dFE.cb K L + 80) + ((nFpE.cb K L + 80) + (dFpE.cb K L + 80))))))))))))

/-- The bounds on `O` for the block. -/
def FBO (K μ O : ℕ) : Prop := ∀ e ∈ fbEs, (2 : ℤ) ^ (μ * e.WA K) < O

theorem fbPre_step {O L K μ : ℕ} (hO1 : 1 ≤ O) {R : St 96 24 → Prop} (hR : VStable (Ico 40 53) R)
    {m : ℕ} {ys : ℕ → ℕ} (k : ℕ) (hk : k < 13) (e : E) (he : e ∈ fbEs) (HO : FBO K μ O) (x : Fin 96)
    (hx : x.val = 40 + k) (hμ1 : 1 ≤ μ) (hKμ : K ≤ 2 ^ μ)
    (h : ∀ σ, FBPre R m ys k σ → e.Sd L K μ [] σ ∧ e.ev [] σ = fbV m ys k) :
    HT O L (FBPre R m ys k) (asgP x 76 e) (FBPre R m ys (k + 1)) (e.cb K L + 80) := by
  obtain ⟨hg, hl, hd, hn⟩ := fb_chk e he
  refine (asg_HT hO1 76 K 76 x e (FBPre R m ys k) (FBPre R m ys k) (fbV m ys k) hg hl le_rfl hd
    (fun σ hσ => ⟨Ex.ok_of_sdW hn hμ1 (Ex.envB0 μ) hKμ (h σ hσ).1 (Ex.envZ0 μ) (HO e he), (h σ hσ).2, hσ⟩)
    (fun σ τ hσ hs hA => ⟨hR.asg x (by simp; omega) σ τ hσ.1 hs hA, fun y h1 h2 => by
      rw [hs y (by omega) (fun e' => by subst e'; omega)]; exact hσ.2 y h1 h2⟩)).post ?_
  rintro τ ⟨⟨hRτ, hτ⟩, hxv⟩
  refine ⟨hRτ, fun y h1 h2 => ?_⟩
  by_cases hy : y.val < 40 + k
  · exact hτ y h1 hy
  · have : y = x := Fin.ext (by omega)
    subst this; rw [hxv, hx, Nat.add_sub_cancel_left]

theorem FBPre.regs {R : St 96 24 → Prop} {m : ℕ} {ys : ℕ → ℕ} {k : ℕ} {σ : St 96 24}
    (h : FBPre R m ys k σ) (hk : 9 ≤ k) : FBRegs m ys σ :=
  ⟨h.2 40 (by decide) (by simp; omega), h.2 41 (by decide) (by simp; omega), h.2 42 (by decide) (by simp; omega),
    h.2 43 (by decide) (by simp; omega), h.2 44 (by decide) (by simp; omega), h.2 45 (by decide) (by simp; omega),
    h.2 46 (by decide) (by simp; omega), h.2 47 (by decide) (by simp; omega), h.2 48 (by decide) (by simp; omega)⟩

/-- **The `c_FB`, `c_FB′` block** writes `c_FB = (49)/(50)` and `c_FB′ = (51)/(52)`. -/
theorem fbProg_HT {O : ℕ} (hO1 : 1 ≤ O) {m : ℕ} {ys : ℕ → ℕ} {K μ L : ℕ} (B : FBB m ys K μ L) (HO : FBO K μ O)
    {R : St 96 24 → Prop} (hR : VStable (Ico 40 53) R) (hRv : ∀ σ, R σ → FBCtx m ys σ) :
    HT O L R fbProg (fun σ => R σ ∧ σ.s 49 = fbN m ys ∧ σ.s 50 = fbD m ys ∧ σ.s 51 = fbNp m ys ∧
      σ.s 52 = fbDp m ys) (fbCS K L) := by
  have st := fun k hk e he x hx h => fbPre_step (R := R) (m := m) (ys := ys) (L := L) hO1 hR k hk e he HO x hx B.hμ1
    B.hKμ h
  have r : ∀ {k σ}, FBPre R m ys k σ → ∀ i, i < k → ∀ x : Fin 96, x.val = 40 + i → σ.s x = fbV m ys i :=
    fun {k σ} h i hi x hx => by rw [h.2 x (by omega) (by omega), hx, Nat.add_sub_cancel_left]
  have t0 := st 0 (by decide) mME (by simp [fbEs]) 40 rfl fun σ h =>
    ⟨mME_sd (hRv σ h.1) B, mME_ev (hRv σ h.1)⟩
  have t1 := st 1 (by decide) m2E (by simp [fbEs]) 41 rfl fun σ h =>
    ⟨m2E_sd (hRv σ h.1) B, m2E_ev (hRv σ h.1)⟩
  have t2 := st 2 (by decide) dlE (by simp [fbEs]) 42 rfl fun σ h =>
    ⟨dlE_sd (hRv σ h.1) B (r h 0 (by omega) 40 rfl), dlE_ev (hRv σ h.1) (r h 0 (by omega) 40 rfl)⟩
  have t3 := st 3 (by decide) sqFE (by simp [fbEs]) 43 rfl fun σ h =>
    ⟨sqFE_sd (hRv σ h.1) B, sqFE_ev (hRv σ h.1)⟩
  have t4 := st 4 (by decide) lgE (by simp [fbEs]) 44 rfl fun σ h =>
    ⟨lgE_sd (hRv σ h.1) B, lgE_ev (hRv σ h.1)⟩
  have t5 := st 5 (by decide) cjE (by simp [fbEs]) 45 rfl fun σ h =>
    ⟨cjE_sd (hRv σ h.1) B (r h 0 (by omega) 40 rfl) (r h 1 (by omega) 41 rfl) (r h 4 (by omega) 44 rfl),
      cjE_ev (hRv σ h.1) (r h 0 (by omega) 40 rfl) (r h 1 (by omega) 41 rfl) (r h 4 (by omega) 44 rfl)⟩
  have t6 := st 6 (by decide) clE (by simp [fbEs]) 46 rfl fun σ h =>
    ⟨clE_sd (hRv σ h.1) B (r h 0 (by omega) 40 rfl) (r h 1 (by omega) 41 rfl) (r h 4 (by omega) 44 rfl),
      clE_ev (hRv σ h.1) (r h 0 (by omega) 40 rfl) (r h 1 (by omega) 41 rfl) (r h 4 (by omega) 44 rfl)⟩
  have t7 := st 7 (by decide) npE (by simp [fbEs]) 47 rfl fun σ h =>
    ⟨npE_sd (hRv σ h.1) B (r h 0 (by omega) 40 rfl), npE_ev (hRv σ h.1) (r h 0 (by omega) 40 rfl)⟩
  have t8 := st 8 (by decide) fyE (by simp [fbEs]) 48 rfl fun σ h =>
    ⟨fyE_sd (hRv σ h.1) B, fyE_ev (hRv σ h.1)⟩
  have t9 := st 9 (by decide) nFE (by simp [fbEs]) 49 rfl fun σ h =>
    ⟨nFE_sd (h.regs le_rfl) B, nFE_ev (h.regs le_rfl)⟩
  have t10 := st 10 (by decide) dFE (by simp [fbEs]) 50 rfl fun σ h =>
    ⟨dFE_sd (h.regs (by omega)) B, dFE_ev (h.regs (by omega))⟩
  have t11 := st 11 (by decide) nFpE (by simp [fbEs]) 51 rfl fun σ h =>
    ⟨nFpE_sd (h.regs (by omega)) B, nFpE_ev (h.regs (by omega))⟩
  have t12 := st 12 (by decide) dFpE (by simp [fbEs]) 52 rfl fun σ h =>
    ⟨dFpE_sd (h.regs (by omega)) B, dFpE_ev (h.regs (by omega))⟩
  have c := HT.seq hO1 t0 (HT.seq hO1 t1 (HT.seq hO1 t2 (HT.seq hO1 t3 (HT.seq hO1 t4 (HT.seq hO1 t5
    (HT.seq hO1 t6 (HT.seq hO1 t7 (HT.seq hO1 t8 (HT.seq hO1 t9 (HT.seq hO1 t10 (HT.seq hO1 t11 t12)))))))))))
  exact (c.pre fun σ h => ⟨h, fun x h1 h2 => by simp at h2; omega⟩).post fun τ h =>
    ⟨h.1, r h 9 (by omega) 49 rfl, r h 10 (by omega) 50 rfl, r h 11 (by omega) 51 rfl, r h 12 (by omega) 52 rfl⟩

end HL

end RM

end RegularSampling
