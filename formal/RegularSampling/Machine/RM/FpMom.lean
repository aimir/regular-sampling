/-
  Certified numerics on the machine: the moments of `F_p` (layout `HS 96 24`, temporaries from `76` on).

  Globals: `0` `m`, `40` `Q`, `43` `D`, `56` `s`, `57` `τ`. Arrays: `7` the logistic values `a` and `9` the
  adjugate `A` (stride `m`), `13` the moments, `14` the pair weights `CV` of a tuple (stride `Kp = r₀ ℓ₀`), `15` the
  Wick table `H` over masks below `2^Kp`, `16` the powers of two, `17` the powers `T^i` of `T = (ℓ₀ − 2) m²`, `18`
  the coefficients `bpc n t` (stride `ℓ₀ + 3`).

  The expressions: `dgE` the digits of `τ`, `LfE`/`JfE`/`KfE` the decoded term index, `LsE` the total order,
  `ownE` the owner of a position (`owL_getD`), `cvEnt` an entry of `CV` (`cvM`), `hEnt` an entry of `H`
  (`wickC_bits`), `termE` the term of `τ` (`termM`).
-/
import RegularSampling.Machine.RM.FpB
import RegularSampling.Machine.RM.HLExB
import RegularSampling.Analysis.FpMomM

namespace RegularSampling

namespace RM

namespace HL

open Num Finset IM.CumAux

/-! ### Building blocks -/

abbrev E := Ex 96 24

def qc (z : ℤ) : E := .c z
def qv (x : Fin 96) : E := .v x
def qL (k : ℕ) : E := .l k
def qa (e₁ e₂ : E) : E := .op .add e₁ e₂
def qs (e₁ e₂ : E) : E := .op .sub e₁ e₂
def qm (e₁ e₂ : E) : E := .op .mul e₁ e₂
def qdv (e₁ e₂ : E) : E := .op .div e₁ e₂
def qo (e₁ e₂ : E) : E := .op .mod e₁ e₂
def ql (e₁ e₂ : E) : E := .op .lt e₁ e₂
def qe (e₁ e₂ : E) : E := .op .eq e₁ e₂
def qg (A : Fin 24) (i : E) : E := .get A i
def qI (d e₁ e₂ : E) : E := .ite d e₁ e₂
def qS (n e : E) : E := .fold .add 0 n e
def qP (n e : E) : E := .fold .mul 1 n e
def qT (e₁ e₂ : E) : E := .lett e₁ e₂

section Ev

variable {ρ : List ℤ} {σ : St 96 24}

@[simp] theorem ev_qc (z : ℤ) : (qc z).ev ρ σ = z := rfl
@[simp] theorem ev_qv (x : Fin 96) : (qv x).ev ρ σ = σ.s x := rfl
@[simp] theorem ev_qL (k : ℕ) : (qL k).ev ρ σ = ρ.getD k 0 := rfl
@[simp] theorem ev_qa (e₁ e₂ : E) : (qa e₁ e₂).ev ρ σ = e₁.ev ρ σ + e₂.ev ρ σ := rfl
@[simp] theorem ev_qs (e₁ e₂ : E) : (qs e₁ e₂).ev ρ σ = e₁.ev ρ σ - e₂.ev ρ σ := rfl
@[simp] theorem ev_qm (e₁ e₂ : E) : (qm e₁ e₂).ev ρ σ = e₁.ev ρ σ * e₂.ev ρ σ := rfl
@[simp] theorem ev_qdv (e₁ e₂ : E) : (qdv e₁ e₂).ev ρ σ = e₁.ev ρ σ / e₂.ev ρ σ := rfl
@[simp] theorem ev_qo (e₁ e₂ : E) : (qo e₁ e₂).ev ρ σ = e₁.ev ρ σ % e₂.ev ρ σ := rfl
@[simp] theorem ev_ql (e₁ e₂ : E) : (ql e₁ e₂).ev ρ σ = if e₁.ev ρ σ < e₂.ev ρ σ then 1 else 0 := rfl
@[simp] theorem ev_qe (e₁ e₂ : E) : (qe e₁ e₂).ev ρ σ = if e₁.ev ρ σ = e₂.ev ρ σ then 1 else 0 := rfl
@[simp] theorem ev_qg (A : Fin 24) (i : E) : (qg A i).ev ρ σ = σ.A A (i.ev ρ σ).toNat := rfl
@[simp] theorem ev_qI (d e₁ e₂ : E) : (qI d e₁ e₂).ev ρ σ = if d.ev ρ σ ≠ 0 then e₁.ev ρ σ else e₂.ev ρ σ := rfl
@[simp] theorem ev_qS (n e : E) : (qS n e).ev ρ σ = ∑ j ∈ range (n.ev ρ σ).toNat, e.ev ((j : ℤ) :: ρ) σ :=
  foldR_add _ _
@[simp] theorem ev_qP (n e : E) : (qP n e).ev ρ σ = ∏ j ∈ range (n.ev ρ σ).toNat, e.ev ((j : ℤ) :: ρ) σ :=
  foldR_mul _ _
@[simp] theorem ev_qT (e₁ e₂ : E) : (qT e₁ e₂).ev ρ σ = e₂.ev (e₁.ev ρ σ :: ρ) σ := rfl

end Ev

/-! ### The expressions -/

section Exprs

variable (ℓ₀ r₀ : ℕ)

/-- `T = (ℓ₀ − 2) m²`. -/
def Tx : E := qm (qm (qc ((ℓ₀ - 2 : ℕ) : ℤ)) (qv 0)) (qv 0)

/-- Digit `i` of `τ`. -/
def dgE (i : E) : E := qo (qdv (qv 57) (qg 17 i)) (Tx ℓ₀)

def LfE (i : E) : E := qa (qdv (dgE ℓ₀ i) (qm (qv 0) (qv 0))) (qc 3)
def JfE (i : E) : E := qo (qdv (dgE ℓ₀ i) (qv 0)) (qv 0)
def KfE (i : E) : E := qo (dgE ℓ₀ i) (qv 0)

/-- The total order `Σ_{i < s} ℓ_i`. -/
def LsE : E := qS (qv 56) (LfE ℓ₀ (qL 0))

/-- The owner of the position at local `k`. -/
def ownE (k : ℕ) : E :=
  qI (ql (qL k) (LsE ℓ₀))
    (qS (qv 56) (qs (qc 1) (ql (qL (k + 1)) (qS (qa (qL 0) (qc 1)) (LfE ℓ₀ (qL 0))))))
    (qc 0)

/-- `A_{jk}` from the adjugate. -/
def aE (j k : E) : E := qg 9 (qa (qm j (qv 0)) k)

/-- The pair weight of the owners at locals `1` (`x`) and `0` (`y`). -/
def cvSum : E :=
  qa (qa (qa (aE (JfE ℓ₀ (qL 1)) (JfE ℓ₀ (qL 0))) (aE (JfE ℓ₀ (qL 1)) (KfE ℓ₀ (qL 0))))
    (aE (KfE ℓ₀ (qL 1)) (JfE ℓ₀ (qL 0)))) (aE (KfE ℓ₀ (qL 1)) (KfE ℓ₀ (qL 0)))

/-- **An entry of `CV`** at index `x Kp + y`. -/
def cvEnt : E :=
  qT (qdv (qL 0) (qc ((r₀ * ℓ₀ : ℕ) : ℤ))) (qT (qo (qL 1) (qc ((r₀ * ℓ₀ : ℕ) : ℤ)))
    (qT (ownE ℓ₀ 1) (qT (ownE ℓ₀ 1) (cvSum ℓ₀))))

/-- `2^i` from array `16`. -/
def powE (i : E) : E := qg 16 i

/-- The lowest set bit of the mask at local `0`. -/
def lowE (Kp : ℕ) : E := qS (qc Kp) (qe (qo (qL 1) (powE (qa (qL 0) (qc 1)))) (qc 0))

/-- **An entry of `H`** at the mask `Z` (local `0`): Wick's recursion on the lowest set bit. -/
def hEnt (Kp : ℕ) : E :=
  qI (qL 0)
    (qT (lowE Kp)
      (qS (qc Kp)
        (qI (qm (qo (qdv (qL 2) (powE (qL 0))) (qc 2)) (qs (qc 1) (qe (qL 0) (qL 1))))
          (qm (qg 14 (qa (qm (qL 1) (qc Kp)) (qL 0))) (qg 15 (qs (qs (qL 2) (powE (qL 1))) (powE (qL 0)))))
          (qc 0))))
    (qc 1)

/-- The coefficient `cint Q a (ℓ − 1)` of the term at local `0` (locals `[i, Ls]`). -/
def rhoBody : E :=
  qT (qg 7 (qa (qm (JfE ℓ₀ (qL 0)) (qv 0)) (KfE ℓ₀ (qL 0))))
    (qT (qa (qdv (dgE ℓ₀ (qL 1)) (qm (qv 0) (qv 0))) (qc 2))
      (qS (qa (qL 0) (qc 2))
        (qm (qm (qg 18 (qa (qm (qL 1) (qc ((ℓ₀ + 3 : ℕ) : ℤ))) (qL 0))) (qP (qL 0) (qL 3)))
          (qP (qm (qv 40) (qs (qa (qL 1) (qc 1)) (qL 0))) (qc 2)))))

/-- **The term of `τ`** (local `0` the total order `Ls`). -/
def termE : E :=
  qT (LsE ℓ₀)
    (qI (qm (qP (qv 56) (ql (JfE ℓ₀ (qL 0)) (KfE ℓ₀ (qL 0)))) (qs (qc 1) (qo (qL 0) (qc 2))))
      (qm (qm (qm (qm (qs (qc 1) (qm (qc 2) (qo (qdv (qL 0) (qc 2)) (qc 2)))) (qP (qv 56) (rhoBody ℓ₀)))
        (qP (qdv (qs (qm (qv 56) (qc ℓ₀)) (qL 0)) (qc 2)) (qv 43)))
        (qP (qv 56) (qP (qs (qc ℓ₀) (LfE ℓ₀ (qL 0))) (qs (qc ℓ₀) (qL 0)))))
        (qg 15 (qs (powE (qL 0)) (qc 1))))
      (qc 0))

/-- Entries of the power tables and of `bpc` (stride `ℓ₀ + 3`). -/
def powEnt : E := qP (qL 0) (qc 2)
def tpEnt : E := qP (qL 0) (Tx ℓ₀)
def bpcEnt : E :=
  qI (qdv (qL 0) (qc ((ℓ₀ + 3 : ℕ) : ℤ)))
    (qI (qo (qL 0) (qc ((ℓ₀ + 3 : ℕ) : ℤ)))
      (qs (qm (qo (qL 0) (qc ((ℓ₀ + 3 : ℕ) : ℤ))) (qg 18 (qs (qL 0) (qc ((ℓ₀ + 3 : ℕ) : ℤ)))))
        (qm (qs (qo (qL 0) (qc ((ℓ₀ + 3 : ℕ) : ℤ))) (qc 1)) (qg 18 (qs (qs (qL 0) (qc ((ℓ₀ + 3 : ℕ) : ℤ))) (qc 1)))))
      (qc 0))
    (qe (qo (qL 0) (qc ((ℓ₀ + 3 : ℕ) : ℤ))) (qc 1))

end Exprs

/-! ### Values -/

section Values

variable {ℓ₀ r₀ m τ s : ℕ} {ρ : List ℤ} {σ : St 96 24}

theorem ev_Tx (hm : σ.s 0 = m) : (Tx ℓ₀).ev ρ σ = (tT m ℓ₀ : ℤ) := by
  simp only [Tx, ev_qm, ev_qc, ev_qv, hm, tT]; push_cast; ring

/-- The digits, from the powers `T^i` in array `17`. -/
theorem ev_dgE (hm : σ.s 0 = m) (hτ : σ.s 57 = τ) {i : E} {k : ℕ} (hi : i.ev ρ σ = k)
    (hTP : σ.A 17 k = ((tT m ℓ₀ ^ k : ℕ) : ℤ)) : (dgE ℓ₀ i).ev ρ σ = (dgt m ℓ₀ τ k : ℤ) := by
  simp only [dgE, ev_qo, ev_qdv, ev_qv, ev_qg, hi, Int.toNat_natCast, hTP, ev_Tx hm, hτ, dgt]
  push_cast; rfl

theorem ev_LfE (hm : σ.s 0 = m) (hτ : σ.s 57 = τ) {i : E} {k : ℕ} (hi : i.ev ρ σ = k)
    (hTP : σ.A 17 k = ((tT m ℓ₀ ^ k : ℕ) : ℤ)) : (LfE ℓ₀ i).ev ρ σ = (tLf m ℓ₀ τ k : ℤ) := by
  simp only [LfE, ev_qa, ev_qdv, ev_qm, ev_qv, ev_qc, ev_dgE hm hτ hi hTP, hm, tLf]; push_cast; rfl

theorem ev_JfE (hm : σ.s 0 = m) (hτ : σ.s 57 = τ) {i : E} {k : ℕ} (hi : i.ev ρ σ = k)
    (hTP : σ.A 17 k = ((tT m ℓ₀ ^ k : ℕ) : ℤ)) : (JfE ℓ₀ i).ev ρ σ = (tJf m ℓ₀ τ k : ℤ) := by
  simp only [JfE, ev_qo, ev_qdv, ev_qv, ev_dgE hm hτ hi hTP, hm, tJf]; push_cast; rfl

theorem ev_KfE (hm : σ.s 0 = m) (hτ : σ.s 57 = τ) {i : E} {k : ℕ} (hi : i.ev ρ σ = k)
    (hTP : σ.A 17 k = ((tT m ℓ₀ ^ k : ℕ) : ℤ)) : (KfE ℓ₀ i).ev ρ σ = (tKf m ℓ₀ τ k : ℤ) := by
  simp only [KfE, ev_qo, ev_qv, ev_dgE hm hτ hi hTP, hm, tKf]; push_cast; rfl

theorem ev_LsE (hm : σ.s 0 = m) (hτ : σ.s 57 = τ) (hs : σ.s 56 = s)
    (hTP : ∀ k < s, σ.A 17 k = ((tT m ℓ₀ ^ k : ℕ) : ℤ)) : (LsE ℓ₀).ev ρ σ = (tLs m ℓ₀ s τ : ℤ) := by
  simp only [LsE, ev_qS, ev_qv, hs, Int.toNat_natCast, tLs]
  push_cast
  exact sum_congr rfl fun k hk => ev_LfE hm hτ (by simp) (hTP k (mem_range.1 hk))

theorem owL_getD_le (ℓ : ℕ → ℕ) (s x : ℕ) : (owL ℓ s).getD x 0 ≤ s := by
  by_cases h : x < (owL ℓ s).length
  · rw [List.getD_eq_getElem _ _ h]; exact (mem_owL (List.getElem_mem h)).le
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]; exact Nat.zero_le _

/-- **The owner of a position.** -/
theorem ev_ownE (hm : σ.s 0 = m) (hτ : σ.s 57 = τ) (hs : σ.s 56 = s)
    (hTP : ∀ k < s, σ.A 17 k = ((tT m ℓ₀ ^ k : ℕ) : ℤ)) {k x : ℕ} (hx : ρ.getD k 0 = x) :
    (ownE ℓ₀ k).ev ρ σ = ((owL (tLf m ℓ₀ τ) s).getD x 0 : ℤ) := by
  have hPS : ∀ j < s, (qS (qa (qL 0) (qc 1)) (LfE ℓ₀ (qL 0))).ev ((j : ℤ) :: ρ) σ =
      ((∑ i' ∈ range (j + 1), tLf m ℓ₀ τ i' : ℕ) : ℤ) := by
    intro j hj
    rw [ev_qS, ev_qa, ev_qL, ev_qc, List.getD_cons_zero, show ((j : ℤ) + 1).toNat = j + 1 by omega]
    push_cast
    exact sum_congr rfl fun i' hi' => ev_LfE hm hτ (by simp) (hTP i' (by have := mem_range.1 hi'; omega))
  rw [owL_getD]
  simp only [ownE, ev_qI, ev_ql, ev_qL, hx, ev_LsE hm hτ hs hTP]
  by_cases h1 : x < tLs m ℓ₀ s τ
  · have h1' : (x : ℤ) < (tLs m ℓ₀ s τ : ℤ) := by exact_mod_cast h1
    rw [if_pos h1', if_pos one_ne_zero, if_pos (by unfold tLs at h1; exact h1)]
    rw [ev_qS, ev_qv, hs, Int.toNat_natCast, ownC]
    push_cast
    refine sum_congr rfl fun j hj => ?_
    rw [ev_qs, ev_qc, ev_ql, ev_qL, List.getD_cons_succ, hx, hPS j (mem_range.1 hj)]
    simp only [Nat.cast_lt]
    split_ifs <;> omega
  · have h1' : ¬ (x : ℤ) < (tLs m ℓ₀ s τ : ℤ) := by exact_mod_cast h1
    rw [if_neg h1', if_neg (by simp), if_neg (by unfold tLs at h1; exact h1)]
    simp

/-- The pair weight of owners `ox`, `oy` at locals `1`, `0`. -/
theorem ev_cvSum (hm : σ.s 0 = m) (hτ : σ.s 57 = τ) {ox oy : ℕ}
    (h1 : ρ.getD 1 0 = ox) (h0 : ρ.getD 0 0 = oy) (hTPx : σ.A 17 ox = ((tT m ℓ₀ ^ ox : ℕ) : ℤ))
    (hTPy : σ.A 17 oy = ((tT m ℓ₀ ^ oy : ℕ) : ℤ)) :
    (cvSum ℓ₀).ev ρ σ = σ.A 9 (tJf m ℓ₀ τ ox * m + tJf m ℓ₀ τ oy) + σ.A 9 (tJf m ℓ₀ τ ox * m + tKf m ℓ₀ τ oy) +
      σ.A 9 (tKf m ℓ₀ τ ox * m + tJf m ℓ₀ τ oy) + σ.A 9 (tKf m ℓ₀ τ ox * m + tKf m ℓ₀ τ oy) := by
  have e1 : (qL 1).ev ρ σ = ox := h1
  have e0 : (qL 0).ev ρ σ = oy := h0
  have hc : ∀ j k : ℕ, ((j : ℤ) * (m : ℤ) + (k : ℤ)).toNat = j * m + k := fun j k => by omega
  simp only [cvSum, aE, ev_qa, ev_qg, ev_qm, ev_qv, hm, ev_JfE hm hτ e1 hTPx, ev_JfE hm hτ e0 hTPy,
    ev_KfE hm hτ e1 hTPx, ev_KfE hm hτ e0 hTPy, hc]

/-- **An entry of `CV`** is the pair weight `cvM` of the positions `idx / Kp`, `idx % Kp`. -/
theorem ev_cvEnt (hm : σ.s 0 = m) (hτ : σ.s 57 = τ) (hs : σ.s 56 = s)
    (hTP : ∀ k ≤ s, σ.A 17 k = ((tT m ℓ₀ ^ k : ℕ) : ℤ)) (idx : ℕ) :
    (cvEnt ℓ₀ r₀).ev [(idx : ℤ)] σ =
      cvM m ℓ₀ s (fun j k => σ.A 9 (j * m + k)) τ (idx / (r₀ * ℓ₀)) (idx % (r₀ * ℓ₀)) := by
  have hTP' : ∀ k < s, σ.A 17 k = ((tT m ℓ₀ ^ k : ℕ) : ℤ) := fun k hk => hTP k hk.le
  have hx : ((idx : ℤ) / ((r₀ * ℓ₀ : ℕ) : ℤ)) = ((idx / (r₀ * ℓ₀) : ℕ) : ℤ) := (Int.natCast_div _ _).symm
  have hy : ((idx : ℤ) % ((r₀ * ℓ₀ : ℕ) : ℤ)) = ((idx % (r₀ * ℓ₀) : ℕ) : ℤ) := (Int.natCast_mod _ _).symm
  simp only [cvEnt, ev_qT, ev_qdv, ev_qo, ev_qL, ev_qc, List.getD_cons_zero, List.getD_cons_succ, hx, hy]
  rw [ev_ownE hm hτ hs hTP' (ρ := [((idx % (r₀ * ℓ₀) : ℕ) : ℤ), ((idx / (r₀ * ℓ₀) : ℕ) : ℤ), (idx : ℤ)])
    (k := 1) (x := idx / (r₀ * ℓ₀)) rfl]
  rw [ev_ownE hm hτ hs hTP' (ρ := [(((owL (tLf m ℓ₀ τ) s).getD (idx / (r₀ * ℓ₀)) 0 : ℕ) : ℤ),
    ((idx % (r₀ * ℓ₀) : ℕ) : ℤ), ((idx / (r₀ * ℓ₀) : ℕ) : ℤ), (idx : ℤ)]) (k := 1) (x := idx % (r₀ * ℓ₀)) rfl]
  have hox := owL_getD_le (tLf m ℓ₀ τ) s (idx / (r₀ * ℓ₀))
  have hoy := owL_getD_le (tLf m ℓ₀ τ) s (idx % (r₀ * ℓ₀))
  rw [ev_cvSum hm hτ (by simp) (by simp) (hTP _ hox) (hTP _ hoy)]
  rfl

theorem two_pow_add_le {Z i y : ℕ} (hi : Z.testBit i = true) (hy : Z.testBit y = true) (hne : y ≠ i) :
    2 ^ i + 2 ^ y ≤ Z := by
  have h1 := Nat.ge_two_pow_of_testBit hi
  have h2 : (Z - 2 ^ i).testBit y = true := by rw [testBit_sub_two_pow hi]; simp [hy, hne]
  have h3 := Nat.ge_two_pow_of_testBit h2
  omega

/-- **An entry of `H`** is the Wick sum `wickC` on the mask. -/
theorem ev_hEnt {Kp Z : ℕ} (hZ : Z < 2 ^ Kp) (hPOW : ∀ i ≤ Kp, σ.A 16 i = 2 ^ i) (cv : ℕ → ℕ → ℤ)
    (hCV : ∀ z < Kp, ∀ y < Kp, σ.A 14 (z * Kp + y) = cv z y)
    (hH : ∀ Z' < Z, σ.A 15 Z' = wickC cv (bset Kp Z')) :
    (hEnt Kp).ev [(Z : ℤ)] σ = wickC cv (bset Kp Z) := by
  by_cases hZ0 : Z = 0
  · subst hZ0
    have : bset Kp 0 = ∅ := by ext j; simp [mem_bset]
    simp [hEnt, this, wickC_empty]
  rw [wickC_bits cv hZ0 hZ]
  have hlow : (lowE Kp).ev [(Z : ℤ)] σ = (lowB Z : ℤ) := by
    simp only [lowE, ev_qS, ev_qc, Int.toNat_natCast, ev_qe, ev_qo, ev_qL, powE, ev_qg, ev_qa,
      List.getD_cons_zero, List.getD_cons_succ]
    rw [← lowB_count hZ0 hZ]
    push_cast
    refine sum_congr rfl fun y hy => ?_
    rw [show ((y : ℤ) + 1).toNat = y + 1 by omega, hPOW _ (mem_range.1 hy)]
    have hiff : ((Z : ℤ) % 2 ^ (y + 1) = 0) ↔ Z % 2 ^ (y + 1) = 0 := by
      rw [show (2 : ℤ) ^ (y + 1) = ((2 ^ (y + 1) : ℕ) : ℤ) by push_cast; rfl, ← Int.natCast_mod]
      exact_mod_cast Iff.rfl
    by_cases h : Z % 2 ^ (y + 1) = 0
    · rw [if_pos (hiff.2 h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
  have hlt := lowB_lt hZ0 hZ
  have hlb := (lowB_spec hZ0).1
  simp only [hEnt, ev_qI, ev_qL, List.getD_cons_zero, ev_qT, hlow]
  rw [if_pos (by exact_mod_cast hZ0)]
  simp only [ev_qS, ev_qc, Int.toNat_natCast]
  refine sum_congr rfl fun y hy => ?_
  have hy' := mem_range.1 hy
  simp only [ev_qI, ev_qm, ev_qo, ev_qdv, ev_qL, ev_qs, ev_qc, ev_qe, ev_qa, ev_qg, powE, List.getD_cons_zero,
    List.getD_cons_succ, Int.toNat_natCast, hPOW y hy'.le, hPOW _ hlt.le]
  have hbit : (Z : ℤ) / 2 ^ y % 2 = ((Z / 2 ^ y % 2 : ℕ) : ℤ) := by push_cast; rfl
  have htb : Z.testBit y = true ↔ Z / 2 ^ y % 2 = 1 := by rw [Nat.testBit_eq_decide_div_mod_eq]; simp
  have h01 : Z / 2 ^ y % 2 = 0 ∨ Z / 2 ^ y % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  rw [hbit]
  by_cases hc : Z.testBit y = true ∧ y ≠ lowB Z
  · rw [if_pos hc]
    have h1 : Z / 2 ^ y % 2 = 1 := htb.1 hc.1
    have hne : ¬ ((y : ℤ) = lowB Z) := by exact_mod_cast hc.2
    rw [if_pos (by rw [h1, if_neg hne]; norm_num)]
    have hle := two_pow_add_le hlb hc.1 hc.2
    have hcv : ((lowB Z : ℤ) * Kp + y) = ((lowB Z * Kp + y : ℕ) : ℤ) := by push_cast; ring
    have hidx : ((Z : ℤ) - 2 ^ lowB Z - 2 ^ y) = ((Z - 2 ^ lowB Z - 2 ^ y : ℕ) : ℤ) := by
      rw [Nat.cast_sub (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hle)),
        Nat.cast_sub (le_trans (Nat.le_add_right _ _) hle)]; push_cast; ring
    rw [hcv, Int.toNat_natCast, hCV _ hlt _ hy', hidx, Int.toNat_natCast,
      hH _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hZ0) (Nat.two_pow_pos _)))]
  · rw [if_neg hc]
    rw [if_neg]
    intro h
    apply hc
    rcases h01 with h0 | h0
    · rw [h0] at h; simp at h
    · refine ⟨htb.2 h0, fun he => h ?_⟩
      rw [h0, if_pos (by exact_mod_cast he)]; norm_num

end Values

end HL

end RM

end RegularSampling
