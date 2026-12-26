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

theorem dgt_lt (hm0 : 0 < m) (hℓ : 3 ≤ ℓ₀) (τ i : ℕ) : dgt m ℓ₀ τ i < tT m ℓ₀ :=
  Nat.mod_lt _ (by unfold tT; have : 0 < ℓ₀ - 2 := (by omega); positivity)

theorem dgt_div_lt (hm0 : 0 < m) (hℓ : 3 ≤ ℓ₀) (τ i : ℕ) : dgt m ℓ₀ τ i / (m * m) < ℓ₀ - 2 :=
  Nat.div_lt_of_lt_mul (by have := dgt_lt hm0 hℓ τ i; unfold tT at this; linarith [Nat.mul_comm (ℓ₀ - 2) (m * m)])

theorem tLf_le (hm0 : 0 < m) (hℓ : 3 ≤ ℓ₀) (τ i : ℕ) : tLf m ℓ₀ τ i ≤ ℓ₀ := by
  have := dgt_div_lt hm0 hℓ τ i; unfold tLf; omega

theorem tLs_le (hm0 : 0 < m) (hℓ : 3 ≤ ℓ₀) (s τ : ℕ) : tLs m ℓ₀ s τ ≤ s * ℓ₀ := by
  unfold tLs
  calc ∑ i ∈ range s, tLf m ℓ₀ τ i ≤ ∑ _i ∈ range s, ℓ₀ := sum_le_sum fun i _ => tLf_le hm0 hℓ τ i
    _ = s * ℓ₀ := by simp

/-- **The coefficient body** is `cint`. -/
theorem ev_rhoBody (hm : σ.s 0 = m) (hm0 : 0 < m) (hτ : σ.s 57 = τ) {Q : ℕ} (hQ : σ.s 40 = Q) (hℓ : 3 ≤ ℓ₀)
    {i : ℕ} (hTP : σ.A 17 i = ((tT m ℓ₀ ^ i : ℕ) : ℤ)) (a : ℕ → ℕ → ℕ)
    (ha : ∀ j < m, ∀ k < m, σ.A 7 (j * m + k) = a j k)
    (hB : ∀ n < ℓ₀, ∀ t < ℓ₀ + 3, σ.A 18 (n * (ℓ₀ + 3) + t) = bpc n t) (Ls : ℤ) :
    (rhoBody ℓ₀).ev [(i : ℤ), Ls] σ = cint Q (a (tJf m ℓ₀ τ i) (tKf m ℓ₀ τ i)) (tLf m ℓ₀ τ i - 1) := by
  have hJ : tJf m ℓ₀ τ i < m := Nat.mod_lt _ hm0
  have hK : tKf m ℓ₀ τ i < m := Nat.mod_lt _ hm0
  have hn := dgt_div_lt hm0 hℓ τ i
  have hL : tLf m ℓ₀ τ i - 1 = dgt m ℓ₀ τ i / (m * m) + 2 := by
    unfold tLf; generalize dgt m ℓ₀ τ i / (m * m) = q; omega
  rw [hL]
  set n := dgt m ℓ₀ τ i / (m * m) + 2 with hn_def
  set α := a (tJf m ℓ₀ τ i) (tKf m ℓ₀ τ i)
  have e0 : (qL 0).ev [(i : ℤ), Ls] σ = i := rfl
  have hA : (qg 7 (qa (qm (JfE ℓ₀ (qL 0)) (qv 0)) (KfE ℓ₀ (qL 0)))).ev [(i : ℤ), Ls] σ = (α : ℤ) := by
    simp only [ev_qg, ev_qa, ev_qm, ev_qv, hm, ev_JfE hm hτ e0 hTP, ev_KfE hm hτ e0 hTP]
    rw [show ((tJf m ℓ₀ τ i : ℤ) * m + tKf m ℓ₀ τ i) = ((tJf m ℓ₀ τ i * m + tKf m ℓ₀ τ i : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast, ha _ hJ _ hK]
  have e1 : (qL 1).ev [(α : ℤ), (i : ℤ), Ls] σ = i := rfl
  have hN : (qa (qdv (dgE ℓ₀ (qL 1)) (qm (qv 0) (qv 0))) (qc 2)).ev [(α : ℤ), (i : ℤ), Ls] σ = (n : ℤ) := by
    simp only [ev_qa, ev_qdv, ev_qm, ev_qv, ev_qc, hm, ev_dgE hm hτ e1 hTP, hn_def]; push_cast; rfl
  simp only [rhoBody, ev_qT]
  rw [hA, hN]
  simp only [ev_qS, ev_qa, ev_qL, ev_qc, List.getD_cons_zero, cint]
  rw [show ((n : ℤ) + 2) = ((n + 2 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  refine sum_congr rfl fun t ht => ?_
  have ht' := mem_range.1 ht
  simp only [ev_qm, ev_qg, ev_qa, ev_qL, ev_qc, ev_qv, ev_qP, ev_qs, List.getD_cons_zero, List.getD_cons_succ, hQ,
    Int.toNat_natCast, prod_const, card_range]
  rw [show ((n : ℤ) * ((ℓ₀ + 3 : ℕ) : ℤ) + t) = ((n * (ℓ₀ + 3) + t : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast,
    hB n (by omega) t (by omega),
    show ((Q : ℤ) * ((n : ℤ) + 1 - t)) = ((Q * (n + 1 - t) : ℕ) : ℤ) by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring,
    Int.toNat_natCast]

theorem neg_one_pow_eq (n : ℕ) : (-1 : ℤ) ^ n = 1 - 2 * ((n % 2 : ℕ) : ℤ) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by ring, pow_mul]; simp
  · rw [pow_succ, pow_mul]; simp

/-- **The term of `τ`** is `termM`. -/
theorem ev_termE (hm : σ.s 0 = m) (hm0 : 0 < m) (hτ : σ.s 57 = τ) (hs : σ.s 56 = s) {Q : ℕ} (hQ : σ.s 40 = Q)
    {D : ℤ} (hD : σ.s 43 = D) (hℓ : 3 ≤ ℓ₀) (hTP : ∀ k ≤ s, σ.A 17 k = ((tT m ℓ₀ ^ k : ℕ) : ℤ))
    (hPOW : σ.A 16 (tLs m ℓ₀ s τ) = 2 ^ tLs m ℓ₀ s τ) (a : ℕ → ℕ → ℕ)
    (ha : ∀ j < m, ∀ k < m, σ.A 7 (j * m + k) = a j k)
    (hB : ∀ n < ℓ₀, ∀ t < ℓ₀ + 3, σ.A 18 (n * (ℓ₀ + 3) + t) = bpc n t) (A : ℕ → ℕ → ℤ)
    (hH : σ.A 15 (2 ^ tLs m ℓ₀ s τ - 1) = wkM m ℓ₀ s A τ) :
    (termE ℓ₀).ev [] σ = termM m ℓ₀ s A D Q a τ := by
  have hTP' : ∀ k < s, σ.A 17 k = ((tT m ℓ₀ ^ k : ℕ) : ℤ) := fun k hk => hTP k hk.le
  have hLs := tLs_le hm0 hℓ s τ
  set Ls := tLs m ℓ₀ s τ with hLs_def
  simp only [termE, ev_qT, ev_LsE hm hτ hs hTP']
  rw [← hLs_def]
  have hval : (qP (qv 56) (ql (JfE ℓ₀ (qL 0)) (KfE ℓ₀ (qL 0)))).ev [(Ls : ℤ)] σ =
      ∏ i ∈ range s, (if tJf m ℓ₀ τ i < tKf m ℓ₀ τ i then (1 : ℤ) else 0) := by
    simp only [ev_qP, ev_qv, hs, Int.toNat_natCast]
    refine prod_congr rfl fun i hi => ?_
    have e0 : (qL 0).ev [(i : ℤ), (Ls : ℤ)] σ = i := rfl
    simp only [ev_ql, ev_JfE hm hτ e0 (hTP' i (mem_range.1 hi)), ev_KfE hm hτ e0 (hTP' i (mem_range.1 hi)),
      Nat.cast_lt]
  have hpar : (qs (qc 1) (qo (qL 0) (qc 2))).ev [(Ls : ℤ)] σ = 1 - ((Ls % 2 : ℕ) : ℤ) := by
    simp only [ev_qs, ev_qc, ev_qo, ev_qL, List.getD_cons_zero]; push_cast; rfl
  simp only [ev_qI, ev_qm, hval, hpar]
  unfold termM
  by_cases hv : ∀ i < s, tJf m ℓ₀ τ i < tKf m ℓ₀ τ i
  · rw [prod_congr rfl fun i hi => if_pos (hv i (mem_range.1 hi)), prod_const_one, one_mul, if_pos hv]
    by_cases he : Even Ls
    · rw [if_pos he, show Ls % 2 = 0 from Nat.even_iff.1 he, if_pos (by norm_num)]
      -- the value
      simp only [ev_qm, ev_qs, ev_qc, ev_qo, ev_qdv, ev_qL, List.getD_cons_zero, ev_qP, ev_qv, hs, hD,
        Int.toNat_natCast, ev_qg, powE, hPOW]
      rw [neg_one_pow_eq]
      have h1 : ((Ls : ℤ) / 2 % 2) = (((Ls / 2) % 2 : ℕ) : ℤ) := by push_cast; rfl
      have h2 : (((s : ℤ) * ℓ₀ - Ls) / 2).toNat = (s * ℓ₀ - Ls) / 2 := by
        rw [show ((s : ℤ) * ℓ₀ - Ls) = ((s * ℓ₀ - Ls : ℕ) : ℤ) by rw [Nat.cast_sub hLs]; push_cast; ring]
        rw [show ((s * ℓ₀ - Ls : ℕ) : ℤ) / 2 = (((s * ℓ₀ - Ls) / 2 : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
      have h3 : ((2 : ℤ) ^ Ls - 1).toNat = 2 ^ Ls - 1 := by
        rw [show (2 : ℤ) ^ Ls - 1 = ((2 ^ Ls - 1 : ℕ) : ℤ) by
          rw [Nat.cast_sub (Nat.one_le_two_pow)]; push_cast; ring, Int.toNat_natCast]
      have hρ : ∏ x ∈ range s, (rhoBody ℓ₀).ev [(x : ℤ), (Ls : ℤ)] σ =
          ∏ i ∈ range s, cint Q (a (tJf m ℓ₀ τ i) (tKf m ℓ₀ τ i)) (tLf m ℓ₀ τ i - 1) :=
        prod_congr rfl fun i hi => ev_rhoBody hm hm0 hτ hQ hℓ (hTP' i (mem_range.1 hi)) a ha hB _
      have hDF : ∏ x ∈ range s, ∏ j ∈ range ((ℓ₀ : ℤ) - (LfE ℓ₀ (qL 0)).ev [(x : ℤ), (Ls : ℤ)] σ).toNat,
          ((ℓ₀ : ℤ) - (j : ℤ)) = ∏ i ∈ range s, ((ℓ₀.descFactorial (ℓ₀ - tLf m ℓ₀ τ i) : ℕ) : ℤ) := by
        refine prod_congr rfl fun i hi => ?_
        have e0 : (qL 0).ev [(i : ℤ), (Ls : ℤ)] σ = i := rfl
        have hle := tLf_le hm0 hℓ τ i
        rw [ev_LfE hm hτ e0 (hTP' i (mem_range.1 hi)),
          show ((ℓ₀ : ℤ) - tLf m ℓ₀ τ i) = ((ℓ₀ - tLf m ℓ₀ τ i : ℕ) : ℤ) by rw [Nat.cast_sub hle],
          Int.toNat_natCast, Nat.descFactorial_eq_prod_range]
        push_cast
        refine prod_congr rfl fun r hr => ?_
        rw [Nat.cast_sub (by have := mem_range.1 hr; omega)]
      rw [h1, h2, h3, hH, prod_const, card_range, hρ, hDF]
    · have ho : Ls % 2 = 1 := Nat.odd_iff.1 (Nat.not_even_iff_odd.1 he)
      rw [if_neg he, ho]; simp
  · obtain ⟨i, hi, hni⟩ : ∃ i < s, ¬ tJf m ℓ₀ τ i < tKf m ℓ₀ τ i := by
      by_contra hc; exact hv fun i hi => by_contra fun h => hc ⟨i, hi, h⟩
    rw [prod_eq_zero (mem_range.2 hi) (if_neg hni), zero_mul, if_neg (by simp), if_neg hv]; rfl

theorem ev_powEnt (i : ℕ) : powEnt.ev [(i : ℤ)] σ = 2 ^ i := by
  simp [powEnt, prod_const, card_range]

theorem ev_tpEnt (hm : σ.s 0 = m) (i : ℕ) : (tpEnt ℓ₀).ev [(i : ℤ)] σ = ((tT m ℓ₀ ^ i : ℕ) : ℤ) := by
  simp only [tpEnt, ev_qP, ev_qL, List.getD_cons_zero, Int.toNat_natCast, ev_Tx hm, prod_const, card_range]
  push_cast; rfl

/-- **An entry of the `bpc` table** from the earlier entries. -/
theorem ev_bpcEnt (idx : ℕ) (hprev : ∀ i < idx, σ.A 18 i = bpc (i / (ℓ₀ + 3)) (i % (ℓ₀ + 3))) :
    (bpcEnt ℓ₀).ev [(idx : ℤ)] σ = bpc (idx / (ℓ₀ + 3)) (idx % (ℓ₀ + 3)) := by
  have hW0 : 0 < ℓ₀ + 3 := by omega
  have hdm : ∀ n t, t < ℓ₀ + 3 → (n * (ℓ₀ + 3) + t) / (ℓ₀ + 3) = n ∧ (n * (ℓ₀ + 3) + t) % (ℓ₀ + 3) = t :=
    fun n t ht => ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW0, Nat.div_eq_of_lt ht, zero_add],
      by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]⟩
  obtain ⟨n, t, ht, rfl⟩ : ∃ n t, t < ℓ₀ + 3 ∧ idx = n * (ℓ₀ + 3) + t :=
    ⟨idx / (ℓ₀ + 3), idx % (ℓ₀ + 3), Nat.mod_lt _ hW0, by rw [Nat.div_add_mod']⟩
  rw [(hdm n t ht).1, (hdm n t ht).2]
  have hdz : ((n * (ℓ₀ + 3) + t : ℕ) : ℤ) / ((ℓ₀ + 3 : ℕ) : ℤ) = n := by rw [← Int.natCast_div, (hdm n t ht).1]
  have hmz : ((n * (ℓ₀ + 3) + t : ℕ) : ℤ) % ((ℓ₀ + 3 : ℕ) : ℤ) = t := by rw [← Int.natCast_mod, (hdm n t ht).2]
  simp only [bpcEnt, ev_qI, ev_qdv, ev_qo, ev_qL, ev_qc, ev_qs, ev_qm, ev_qg, ev_qe, List.getD_cons_zero, hdz, hmz]
  rcases n with _ | n
  · simp only [Nat.cast_zero, ne_eq, not_true_eq_false, if_false, bpc, Nat.cast_eq_one]
  · rcases t with _ | t
    · simp [bpc]
    · have i1 : (((n + 1) * (ℓ₀ + 3) + (t + 1) : ℕ) : ℤ) - ((ℓ₀ + 3 : ℕ) : ℤ) = ((n * (ℓ₀ + 3) + (t + 1) : ℕ) : ℤ) := by
        push_cast; ring
      have i2 : ((n * (ℓ₀ + 3) + (t + 1) : ℕ) : ℤ) - 1 = ((n * (ℓ₀ + 3) + t : ℕ) : ℤ) := by
        push_cast; ring
      rw [if_pos (by positivity), if_pos (by positivity), i1, i2, Int.toNat_natCast, Int.toNat_natCast,
        hprev _ (by nlinarith), hprev _ (by nlinarith), (hdm n (t + 1) ht).1, (hdm n (t + 1) ht).2,
        (hdm n t (by omega)).1, (hdm n t (by omega)).2, bpc]
      push_cast; ring

/-- The state at round `(s, τ)` of the moments. -/
structure MomSt (ℓ₀ r₀ m Q : ℕ) (D : ℤ) (a : ℕ → ℕ → ℕ) (Ad : ℕ → ℕ → ℤ) (s τ : ℕ) (σ : St 96 24) : Prop where
  hm : σ.s 0 = m
  hQ : σ.s 40 = Q
  hD : σ.s 43 = D
  hs : σ.s 56 = s
  hτ : σ.s 57 = τ
  ha : ∀ j < m, ∀ k < m, σ.A 7 (j * m + k) = a j k
  hA : ∀ j < m, ∀ k < m, σ.A 9 (j * m + k) = Ad j k
  hTP : ∀ k ≤ r₀, σ.A 17 k = ((tT m ℓ₀ ^ k : ℕ) : ℤ)
  hPOW : ∀ i ≤ r₀ * ℓ₀ + 1, σ.A 16 i = 2 ^ i
  hB : ∀ n < ℓ₀, ∀ t < ℓ₀ + 3, σ.A 18 (n * (ℓ₀ + 3) + t) = bpc n t
  hsr : s ≤ r₀
  hτT : τ < tT m ℓ₀ ^ s

/-- The sizes of the moments' computation. -/
structure MomB (ℓ₀ r₀ m Q : ℕ) (D : ℤ) (a : ℕ → ℕ → ℕ) (Ad : ℕ → ℕ → ℤ) (Bd L K μ : ℕ) : Prop where
  hm0 : 0 < m
  hℓ : 3 ≤ ℓ₀
  hr : 1 ≤ r₀
  ha : ∀ j < m, ∀ k < m, a j k ≤ 2 ^ Q
  hAd : ∀ j < m, ∀ k < m, |Ad j k| ≤ Bd
  hD : |D| ≤ Bd
  hBd1 : 1 ≤ Bd
  hK : r₀ * ℓ₀ + ℓ₀ + 3 + Q * (ℓ₀ + 2) ≤ K
  hKμ : K ≤ 2 ^ μ
  hTμ : tT m ℓ₀ ^ (r₀ + 1) ≤ 2 ^ μ
  hQμ : Q ≤ μ
  hBμ : 4 * Bd ≤ 2 ^ μ
  hHμ : (r₀ * ℓ₀ * (4 * Bd)) ^ (r₀ * ℓ₀) ≤ 2 ^ μ
  hbμ : (4 * ℓ₀ + 6) ^ ℓ₀ ≤ 2 ^ μ
  hPμ : r₀ * ℓ₀ + 2 ≤ μ
  hcμ : (r₀ * ℓ₀ + ℓ₀ + 3) ^ 2 ≤ 2 ^ μ
  hL : m * m + 2 ^ (r₀ * ℓ₀) + (r₀ * ℓ₀) ^ 2 + ℓ₀ * (ℓ₀ + 3) + r₀ * ℓ₀ + r₀ + 3 ≤ L

section Leaves

variable {Q : ℕ} {D : ℤ} {a : ℕ → ℕ → ℕ} {Ad : ℕ → ℕ → ℤ} {Bd L K μ : ℕ}

theorem MomB.T_pos (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) : 0 < tT m ℓ₀ := by
  have := B.hm0; have := B.hℓ; unfold tT; have : 0 < ℓ₀ - 2 := by omega
  positivity

theorem MomB.T_pow_le (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) {k : ℕ} (hk : k ≤ r₀ + 1) :
    tT m ℓ₀ ^ k ≤ 2 ^ μ :=
  le_trans (Nat.pow_le_pow_right B.T_pos hk) B.hTμ

theorem MomB.m_le_T (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) : m ≤ tT m ℓ₀ := by
  have h0 := B.hm0; have h1 := B.hℓ; unfold tT
  calc m ≤ m * m := Nat.le_mul_of_pos_left m h0
    _ ≤ (ℓ₀ - 2) * (m * m) := Nat.le_mul_of_pos_left _ (by omega)

theorem MomB.c_le (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) : r₀ * ℓ₀ + ℓ₀ + 3 ≤ 2 ^ μ :=
  le_trans (Nat.le_self_pow (by norm_num) _) B.hcμ

/-- A natural at most `2^μ` as a leaf. -/
theorem leaf_nat {v μ : ℕ} (h : v ≤ 2 ^ μ) : |(v : ℤ)| ≤ 2 ^ μ := by
  rw [abs_of_nonneg (by positivity)]; exact_mod_cast h

end Leaves

end Values

end HL

end RM

end RegularSampling
