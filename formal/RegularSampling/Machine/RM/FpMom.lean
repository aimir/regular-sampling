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

section SdSimp

variable {L K μ : ℕ} {ρ : List ℤ} {σ : St 96 24}

@[simp] theorem Sd_qc (z : ℤ) : (qc z).Sd L K μ ρ σ ↔ |z| ≤ 2 ^ μ := Iff.rfl
@[simp] theorem Sd_qv (x : Fin 96) : (qv x).Sd L K μ ρ σ ↔ |σ.s x| ≤ 2 ^ μ := Iff.rfl
@[simp] theorem Sd_qL (k : ℕ) : (qL k).Sd L K μ ρ σ ↔ True := Iff.rfl
@[simp] theorem Sd_qa (e₁ e₂ : E) : (qa e₁ e₂).Sd L K μ ρ σ ↔ e₁.Sd L K μ ρ σ ∧ e₂.Sd L K μ ρ σ := by
  simp [qa, Ex.Sd]
@[simp] theorem Sd_qs (e₁ e₂ : E) : (qs e₁ e₂).Sd L K μ ρ σ ↔ e₁.Sd L K μ ρ σ ∧ e₂.Sd L K μ ρ σ := by
  simp [qs, Ex.Sd]
@[simp] theorem Sd_qm (e₁ e₂ : E) : (qm e₁ e₂).Sd L K μ ρ σ ↔ e₁.Sd L K μ ρ σ ∧ e₂.Sd L K μ ρ σ := by
  simp [qm, Ex.Sd]
@[simp] theorem Sd_ql (e₁ e₂ : E) : (ql e₁ e₂).Sd L K μ ρ σ ↔ e₁.Sd L K μ ρ σ ∧ e₂.Sd L K μ ρ σ := by
  simp [ql, Ex.Sd]
@[simp] theorem Sd_qe (e₁ e₂ : E) : (qe e₁ e₂).Sd L K μ ρ σ ↔ e₁.Sd L K μ ρ σ ∧ e₂.Sd L K μ ρ σ := by
  simp [qe, Ex.Sd]
@[simp] theorem Sd_qdv (e₁ e₂ : E) :
    (qdv e₁ e₂).Sd L K μ ρ σ ↔ e₁.Sd L K μ ρ σ ∧ e₂.Sd L K μ ρ σ ∧ 0 < e₂.ev ρ σ := by
  simp [qdv, Ex.Sd]
@[simp] theorem Sd_qo (e₁ e₂ : E) :
    (qo e₁ e₂).Sd L K μ ρ σ ↔ e₁.Sd L K μ ρ σ ∧ e₂.Sd L K μ ρ σ ∧ 0 < e₂.ev ρ σ := by
  simp [qo, Ex.Sd]
@[simp] theorem Sd_qg (A : Fin 24) (i : E) : (qg A i).Sd L K μ ρ σ ↔
    i.Sd L K μ ρ σ ∧ 0 ≤ i.ev ρ σ ∧ i.ev ρ σ < L ∧ |σ.A A (i.ev ρ σ).toNat| ≤ 2 ^ μ := Iff.rfl
@[simp] theorem Sd_qI (d e₁ e₂ : E) : (qI d e₁ e₂).Sd L K μ ρ σ ↔ d.Sd L K μ ρ σ ∧
    (d.ev ρ σ ≠ 0 → e₁.Sd L K μ ρ σ) ∧ (d.ev ρ σ = 0 → e₂.Sd L K μ ρ σ) := Iff.rfl
@[simp] theorem Sd_qS (n e : E) : (qS n e).Sd L K μ ρ σ ↔ n.Sd L K μ ρ σ ∧ (n.ev ρ σ).toNat ≤ K ∧
    ∀ j < (n.ev ρ σ).toNat, e.Sd L K μ ((j : ℤ) :: ρ) σ := by
  simp [qS, Ex.Sd]
@[simp] theorem Sd_qP (n e : E) : (qP n e).Sd L K μ ρ σ ↔ n.Sd L K μ ρ σ ∧ (n.ev ρ σ).toNat ≤ K ∧
    ∀ j < (n.ev ρ σ).toNat, e.Sd L K μ ((j : ℤ) :: ρ) σ := by
  simp only [qP, Ex.Sd, abs_one, reduceCtorEq, or_self, false_implies, and_true]
  exact ⟨fun ⟨h1, _, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, one_le_pow₀ (by norm_num), h2, h3⟩⟩
@[simp] theorem Sd_qT (e₁ e₂ : E) : (qT e₁ e₂).Sd L K μ ρ σ ↔ e₁.Sd L K μ ρ σ ∧ e₂.Sd L K μ (e₁.ev ρ σ :: ρ) σ :=
  Iff.rfl

end SdSimp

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

/-- The branch condition of `hEnt`: bit `y` of `Z` is set and `y` is not the lowest. -/
def hCond : E := qm (qo (qdv (qL 2) (powE (qL 0))) (qc 2)) (qs (qc 1) (qe (qL 0) (qL 1)))

/-- The lowest set bit of the mask at local `0`. -/
def lowE (Kp : ℕ) : E := qS (qc Kp) (qe (qo (qL 1) (powE (qa (qL 0) (qc 1)))) (qc 0))

/-- **An entry of `H`** at the mask `Z` (local `0`): Wick's recursion on the lowest set bit. -/
def hEnt (Kp : ℕ) : E :=
  qI (qL 0)
    (qT (lowE Kp)
      (qS (qc Kp)
        (qI hCond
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

/-- The lowest set bit of a mask. -/
theorem ev_lowE {Kp Z : ℕ} (hZ0 : Z ≠ 0) (hZ : Z < 2 ^ Kp) (hPOW : ∀ i ≤ Kp, σ.A 16 i = 2 ^ i) :
    (lowE Kp).ev [(Z : ℤ)] σ = (lowB Z : ℤ) := by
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

theorem ev_hCond {Kp Z y l : ℕ} (hy : y ≤ Kp) (hPOW : ∀ i ≤ Kp, σ.A 16 i = 2 ^ i) :
    hCond.ev [(y : ℤ), (l : ℤ), (Z : ℤ)] σ ≠ 0 ↔ Z.testBit y = true ∧ y ≠ l := by
  simp only [hCond, ev_qm, ev_qo, ev_qdv, ev_qL, ev_qs, ev_qc, ev_qe, powE, ev_qg, List.getD_cons_zero,
    List.getD_cons_succ, Int.toNat_natCast, hPOW y hy]
  have hbit : (Z : ℤ) / 2 ^ y % 2 = ((Z / 2 ^ y % 2 : ℕ) : ℤ) := by push_cast; rfl
  have htb : Z.testBit y = true ↔ Z / 2 ^ y % 2 = 1 := by rw [Nat.testBit_eq_decide_div_mod_eq]; simp
  have h01 : Z / 2 ^ y % 2 = 0 ∨ Z / 2 ^ y % 2 = 1 := Nat.mod_two_eq_zero_or_one _
  rw [hbit, htb]
  by_cases he : y = l
  · subst he; simp
  · rw [if_neg (by exact_mod_cast he)]
    rcases h01 with h | h <;> simp [h, he]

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
  have hlow := ev_lowE hZ0 hZ hPOW
  have hlt := lowB_lt hZ0 hZ
  have hlb := (lowB_spec hZ0).1
  simp only [hEnt, ev_qI, ev_qL, List.getD_cons_zero, ev_qT, hlow]
  rw [if_pos (by exact_mod_cast hZ0)]
  simp only [ev_qS, ev_qc, Int.toNat_natCast]
  refine sum_congr rfl fun y hy => ?_
  have hy' := mem_range.1 hy
  rw [ev_qI]
  by_cases hc : Z.testBit y = true ∧ y ≠ lowB Z
  · rw [if_pos ((ev_hCond hy'.le hPOW).2 hc), if_pos hc]
    have hle := two_pow_add_le hlb hc.1 hc.2
    have hcv : ((lowB Z : ℤ) * Kp + y) = ((lowB Z * Kp + y : ℕ) : ℤ) := by push_cast; ring
    have hidx : ((Z : ℤ) - 2 ^ lowB Z - 2 ^ y) = ((Z - 2 ^ lowB Z - 2 ^ y : ℕ) : ℤ) := by
      rw [Nat.cast_sub (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hle)),
        Nat.cast_sub (le_trans (Nat.le_add_right _ _) hle)]; push_cast; ring
    simp only [ev_qm, ev_qg, ev_qa, ev_qs, ev_qL, ev_qc, powE, List.getD_cons_zero, List.getD_cons_succ,
      Int.toNat_natCast, hPOW y hy'.le, hPOW _ hlt.le]
    rw [hcv, Int.toNat_natCast, hCV _ hlt _ hy', hidx, Int.toNat_natCast,
      hH _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hZ0) (Nat.two_pow_pos _)))]
  · rw [if_neg (fun h => hc ((ev_hCond hy'.le hPOW).1 h)), if_neg hc]; rfl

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
  hLm : m * m ≤ L
  hLK : r₀ * ℓ₀ * (r₀ * ℓ₀) ≤ L
  hLH : 2 ^ (r₀ * ℓ₀) ≤ L
  hLB : ℓ₀ * (ℓ₀ + 3) ≤ L
  hLr : r₀ * ℓ₀ + 2 ≤ L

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

section Side

variable {Q : ℕ} {D : ℤ} {a : ℕ → ℕ → ℕ} {Ad : ℕ → ℕ → ℤ} {Bd L K μ : ℕ}

theorem two_pow_pos_z (μ : ℕ) : (0 : ℤ) < 2 ^ μ := by positivity

theorem MomSt.lm (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) :
    |σ.s 0| ≤ 2 ^ μ := by
  rw [S.hm]; exact leaf_nat (le_trans B.m_le_T (le_trans (Nat.le_self_pow (by omega) _) B.hTμ))
theorem MomSt.ls (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) :
    |σ.s 56| ≤ 2 ^ μ := by
  rw [S.hs]; exact leaf_nat (le_trans S.hsr (le_trans (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_mul_of_pos_right r₀ (by have := B.hℓ; omega)))) B.c_le))
theorem MomSt.lτ (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) :
    |σ.s 57| ≤ 2 ^ μ := by
  rw [S.hτ]; exact leaf_nat (le_trans S.hτT.le (B.T_pow_le (by have := S.hsr; omega)))
theorem MomSt.lQ (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) :
    |σ.s 40| ≤ 2 ^ μ := by
  rw [S.hQ]; exact leaf_nat (le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_right (by norm_num) B.hQμ))
theorem MomSt.lD (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) :
    |σ.s 43| ≤ 2 ^ μ := by
  rw [S.hD]; exact le_trans B.hD (by have := B.hBμ; exact_mod_cast (show Bd ≤ 2 ^ μ by omega))
theorem MomSt.lTP (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) {k : ℕ} (hk : k ≤ r₀) :
    |σ.A 17 k| ≤ 2 ^ μ ∧ 0 < σ.A 17 k := by
  rw [S.hTP k hk]
  exact ⟨leaf_nat (B.T_pow_le (by omega)), by have := B.T_pos; positivity⟩
theorem MomB.lc (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) {v : ℕ} (hv : v ≤ r₀ * ℓ₀ + ℓ₀ + 3) :
    |(v : ℤ)| ≤ 2 ^ μ := leaf_nat (le_trans hv B.c_le)
theorem MomB.r_le (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) : r₀ ≤ r₀ * ℓ₀ :=
  Nat.le_mul_of_pos_right r₀ (by have := B.hℓ; omega)
theorem MomB.l_le (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) : ℓ₀ ≤ r₀ * ℓ₀ :=
  Nat.le_mul_of_pos_left ℓ₀ B.hr
theorem MomB.four_le (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) : (4 : ℤ) ≤ 2 ^ μ := by
  have h := B.hPμ
  have : (2 : ℤ) ^ 2 ≤ 2 ^ μ := pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at this; exact this
theorem MomB.lit (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) {z : ℤ} (h0 : 0 ≤ z) (h : z ≤ 4) : |z| ≤ 2 ^ μ := by
  rw [abs_of_nonneg h0]; exact h.trans B.four_le
theorem MomB.sK (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) {s : ℕ} (hs : s ≤ r₀) : s ≤ K := by
  have := B.r_le; have := B.hK; omega

theorem Sd_Tx (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) :
    (Tx ℓ₀).Sd L K μ ρ σ := by
  simp only [Tx, Sd_qm, Sd_qc, Sd_qv]
  exact ⟨⟨B.lc (by omega), S.lm B⟩, S.lm B⟩

theorem Sd_dgE (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) {i : E} {k : ℕ}
    (hSi : i.Sd L K μ ρ σ) (hi : i.ev ρ σ = k) (hk : k ≤ r₀) : (dgE ℓ₀ i).Sd L K μ ρ σ := by
  have hkL : k < L := by have := B.r_le; have := B.hLr; omega
  simp only [dgE, Sd_qo, Sd_qdv, Sd_qv, Sd_qg, ev_qg, hi, Int.toNat_natCast, ev_Tx S.hm]
  exact ⟨⟨S.lτ B, ⟨hSi, by positivity, by exact_mod_cast hkL, (S.lTP B hk).1⟩, (S.lTP B hk).2⟩,
    Sd_Tx S B, by exact_mod_cast B.T_pos⟩

theorem Sd_LfE (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) {i : E} {k : ℕ}
    (hSi : i.Sd L K μ ρ σ) (hi : i.ev ρ σ = k) (hk : k ≤ r₀) : (LfE ℓ₀ i).Sd L K μ ρ σ := by
  simp only [LfE, Sd_qa, Sd_qdv, Sd_qm, Sd_qv, Sd_qc, ev_qm, ev_qv]
  exact ⟨⟨Sd_dgE S B hSi hi hk, ⟨S.lm B, S.lm B⟩, by rw [S.hm]; have := B.hm0; positivity⟩,
    B.lit (by norm_num) (by norm_num)⟩

theorem Sd_JfE (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) {i : E} {k : ℕ}
    (hSi : i.Sd L K μ ρ σ) (hi : i.ev ρ σ = k) (hk : k ≤ r₀) : (JfE ℓ₀ i).Sd L K μ ρ σ := by
  simp only [JfE, Sd_qo, Sd_qdv, Sd_qv, ev_qv]
  have : 0 < σ.s 0 := by rw [S.hm]; exact_mod_cast B.hm0
  exact ⟨⟨Sd_dgE S B hSi hi hk, S.lm B, this⟩, S.lm B, this⟩

theorem Sd_KfE (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) {i : E} {k : ℕ}
    (hSi : i.Sd L K μ ρ σ) (hi : i.ev ρ σ = k) (hk : k ≤ r₀) : (KfE ℓ₀ i).Sd L K μ ρ σ := by
  simp only [KfE, Sd_qo, Sd_qv, ev_qv]
  exact ⟨Sd_dgE S B hSi hi hk, S.lm B, by rw [S.hm]; exact_mod_cast B.hm0⟩

theorem Sd_LsE (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) :
    (LsE ℓ₀).Sd L K μ ρ σ := by
  simp only [LsE, Sd_qS, Sd_qv, ev_qv, S.hs, Int.toNat_natCast]
  exact ⟨by simpa [S.hs] using S.ls B, B.sK S.hsr,
    fun j hj => Sd_LfE S B (k := j) (by simp) (by simp) (by have := S.hsr; omega)⟩

theorem Sd_ownE (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) (k : ℕ) :
    (ownE ℓ₀ k).Sd L K μ ρ σ := by
  have hsr := S.hsr
  simp only [ownE, Sd_qI, Sd_ql, Sd_qL, Sd_qS, Sd_qv, Sd_qs, Sd_qc, Sd_qa, ev_qv, S.hs, Int.toNat_natCast, ev_qa,
    ev_qL, ev_qc, List.getD_cons_zero, true_and]
  refine ⟨Sd_LsE S B, fun _ => ⟨by simpa [S.hs] using S.ls B, B.sK hsr, fun j hj => ?_⟩,
    fun _ => B.lit (by norm_num) (by norm_num)⟩
  rw [show ((j : ℤ) + 1).toNat = j + 1 by omega]
  exact ⟨B.lit (by norm_num) (by norm_num), B.lit (by norm_num) (by norm_num), B.sK (by omega),
    fun i hi => Sd_LfE S B (k := i) (by simp) (by simp) (by omega)⟩

theorem MomSt.lm' (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) : |(m : ℤ)| ≤ 2 ^ μ := by
  rw [← S.hm]; exact S.lm B

theorem MomB.Bd_le (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) : (Bd : ℤ) ≤ 2 ^ μ := by
  have := B.hBμ; exact_mod_cast (show Bd ≤ 2 ^ μ by omega)

theorem Sd_aE (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) {j k : E} {J Kk : ℕ}
    (hSj : j.Sd L K μ ρ σ) (hj : j.ev ρ σ = J) (hJ : J < m) (hSk : k.Sd L K μ ρ σ) (hk : k.ev ρ σ = Kk)
    (hKk : Kk < m) : (aE j k).Sd L K μ ρ σ := by
  have hlt : J * m + Kk < m * m := by nlinarith
  simp only [aE, Sd_qg, Sd_qa, Sd_qm, Sd_qv, ev_qa, ev_qm, ev_qv, hj, hk, S.hm]
  rw [show ((J : ℤ) * m + Kk) = ((J * m + Kk : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast, S.hA J hJ Kk hKk]
  exact ⟨⟨⟨hSj, S.lm' B⟩, hSk⟩, by positivity, by exact_mod_cast lt_of_lt_of_le hlt B.hLm,
    (B.hAd J hJ Kk hKk).trans B.Bd_le⟩

theorem Sd_cvSum (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) {ox oy : ℕ}
    (h1 : ρ.getD 1 0 = ox) (h0 : ρ.getD 0 0 = oy) (hox : ox ≤ s) (hoy : oy ≤ s) : (cvSum ℓ₀).Sd L K μ ρ σ := by
  have e1 : (qL 1).ev ρ σ = ox := h1
  have e0 : (qL 0).ev ρ σ = oy := h0
  have hsr := S.hsr
  have tx := S.hTP ox (by omega)
  have ty := S.hTP oy (by omega)
  have hJ : ∀ o, tJf m ℓ₀ τ o < m := fun o => Nat.mod_lt _ B.hm0
  have hK : ∀ o, tKf m ℓ₀ τ o < m := fun o => Nat.mod_lt _ B.hm0
  have sJx := Sd_JfE S B (ρ := ρ) (i := qL 1) trivial e1 (by omega)
  have sJy := Sd_JfE S B (ρ := ρ) (i := qL 0) trivial e0 (by omega)
  have sKx := Sd_KfE S B (ρ := ρ) (i := qL 1) trivial e1 (by omega)
  have sKy := Sd_KfE S B (ρ := ρ) (i := qL 0) trivial e0 (by omega)
  have vJx := ev_JfE S.hm S.hτ e1 tx
  have vJy := ev_JfE S.hm S.hτ e0 ty
  have vKx := ev_KfE S.hm S.hτ e1 tx
  have vKy := ev_KfE S.hm S.hτ e0 ty
  simp only [cvSum, Sd_qa]
  exact ⟨⟨⟨Sd_aE S B sJx vJx (hJ _) sJy vJy (hJ _), Sd_aE S B sJx vJx (hJ _) sKy vKy (hK _)⟩,
    Sd_aE S B sKx vKx (hK _) sJy vJy (hJ _)⟩, Sd_aE S B sKx vKx (hK _) sKy vKy (hK _)⟩

theorem Sd_cvEnt (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) (idx : ℕ) :
    (cvEnt ℓ₀ r₀).Sd L K μ [(idx : ℤ)] σ := by
  have hKp : 0 < r₀ * ℓ₀ := by have := B.hr; have := B.hℓ; positivity
  have hTP' : ∀ k < s, σ.A 17 k = ((tT m ℓ₀ ^ k : ℕ) : ℤ) := fun k hk => S.hTP k (by have := S.hsr; omega)
  have hx : ((idx : ℤ) / ((r₀ * ℓ₀ : ℕ) : ℤ)) = ((idx / (r₀ * ℓ₀) : ℕ) : ℤ) := (Int.natCast_div _ _).symm
  have hy : ((idx : ℤ) % ((r₀ * ℓ₀ : ℕ) : ℤ)) = ((idx % (r₀ * ℓ₀) : ℕ) : ℤ) := (Int.natCast_mod _ _).symm
  simp only [cvEnt, Sd_qT, Sd_qdv, Sd_qo, Sd_qL, Sd_qc, ev_qc, ev_qdv, ev_qo, ev_qL, List.getD_cons_zero,
    List.getD_cons_succ, hx, hy, true_and]
  have o1 := ev_ownE S.hm S.hτ S.hs hTP' (ρ := [((idx % (r₀ * ℓ₀) : ℕ) : ℤ), ((idx / (r₀ * ℓ₀) : ℕ) : ℤ), (idx : ℤ)])
    (k := 1) (x := idx / (r₀ * ℓ₀)) rfl
  rw [o1]
  have o2 := ev_ownE S.hm S.hτ S.hs hTP' (ρ := [(((owL (tLf m ℓ₀ τ) s).getD (idx / (r₀ * ℓ₀)) 0 : ℕ) : ℤ),
    ((idx % (r₀ * ℓ₀) : ℕ) : ℤ), ((idx / (r₀ * ℓ₀) : ℕ) : ℤ), (idx : ℤ)]) (k := 1) (x := idx % (r₀ * ℓ₀)) rfl
  rw [o2]
  have hc : |((r₀ * ℓ₀ : ℕ) : ℤ)| ≤ 2 ^ μ := B.lc (by omega)
  exact ⟨⟨hc, by exact_mod_cast hKp⟩, ⟨hc, by exact_mod_cast hKp⟩, Sd_ownE S B 1, Sd_ownE S B 1,
    Sd_cvSum S B rfl rfl (owL_getD_le _ _ _) (owL_getD_le _ _ _)⟩

theorem MomB.Kp_le (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) : r₀ * ℓ₀ + 1 ≤ K := by have := B.hK; omega

theorem MomB.pow_le (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) {i : ℕ} (hi : i ≤ r₀ * ℓ₀ + 1) :
    |(2 : ℤ) ^ i| ≤ 2 ^ μ := by
  rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_right₀ (by norm_num) (by have := B.hPμ; omega)

theorem Sd_powE (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) {i : E} {k : ℕ}
    (hSi : i.Sd L K μ ρ σ) (hi : i.ev ρ σ = k) (hk : k ≤ r₀ * ℓ₀ + 1) :
    (powE i).Sd L K μ ρ σ ∧ (powE i).ev ρ σ = 2 ^ k := by
  have hkL : k < L := by have := B.hLr; omega
  refine ⟨?_, by simp only [powE, ev_qg, hi, Int.toNat_natCast, S.hPOW k hk]⟩
  simp only [powE, Sd_qg, ev_qg, hi, Int.toNat_natCast, S.hPOW k hk]
  exact ⟨hSi, by positivity, by exact_mod_cast hkL, B.pow_le hk⟩

theorem Sd_lowE (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) (Z : ℤ) :
    (lowE (r₀ * ℓ₀)).Sd L K μ [Z] σ := by
  simp only [lowE, Sd_qS, Sd_qc, Sd_qe, Sd_qo, Sd_qL, ev_qc, Int.toNat_natCast, true_and]
  refine ⟨B.lc (by omega), by have := B.Kp_le; omega, fun y hy => ⟨?_, B.lit (by norm_num) (by norm_num)⟩⟩
  have hp := Sd_powE S B (ρ := (y : ℤ) :: [Z]) (i := qa (qL 0) (qc 1)) (k := y + 1)
    (by simp only [Sd_qa, Sd_qL, Sd_qc, true_and]; exact B.lit (by norm_num) (by norm_num)) (by simp) (by omega)
  exact ⟨hp.1, by rw [hp.2]; positivity⟩

/-- **Side conditions of an entry of `H`**, from bounds on `CV` and the earlier entries of `H`. -/
theorem Sd_hEnt (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) {Z : ℕ}
    (hZ : Z < 2 ^ (r₀ * ℓ₀)) (hCV : ∀ i < r₀ * ℓ₀ * (r₀ * ℓ₀), |σ.A 14 i| ≤ 2 ^ μ)
    (hH : ∀ Z' < Z, |σ.A 15 Z'| ≤ 2 ^ μ) : (hEnt (r₀ * ℓ₀)).Sd L K μ [(Z : ℤ)] σ := by
  have hPOW : ∀ i ≤ r₀ * ℓ₀, σ.A 16 i = 2 ^ i := fun i hi => S.hPOW i (by omega)
  have hKpc : |((r₀ * ℓ₀ : ℕ) : ℤ)| ≤ 2 ^ μ := B.lc (by omega)
  simp only [hEnt, Sd_qI, Sd_qL, Sd_qT, Sd_qS, Sd_qc, ev_qL, List.getD_cons_zero, true_and, ev_qc,
    Int.toNat_natCast]
  refine ⟨fun hZ0 => ?_, fun _ => B.lit (by norm_num) (by norm_num)⟩
  have hZ0' : Z ≠ 0 := fun h => hZ0 (by rw [h]; rfl)
  rw [ev_lowE hZ0' hZ hPOW]
  have hlt := lowB_lt hZ0' hZ
  have hlb := (lowB_spec hZ0').1
  refine ⟨Sd_lowE S B _, hKpc, by have := B.Kp_le; omega, fun y hy => ⟨?_, fun hc => ?_,
    fun _ => B.lit (by norm_num) (by norm_num)⟩⟩
  · -- the condition
    have p0 := Sd_powE S B (ρ := [(y : ℤ), (lowB Z : ℤ), (Z : ℤ)]) (i := qL 0) (k := y) trivial (by simp) (by omega)
    simp only [hCond, Sd_qm, Sd_qo, Sd_qdv, Sd_qL, Sd_qc, Sd_qs, Sd_qe, true_and, and_true, ev_qc]
    exact ⟨⟨⟨p0.1, by rw [p0.2]; positivity⟩, B.lit (by norm_num) (by norm_num), by norm_num⟩,
      B.lit (by norm_num) (by norm_num)⟩
  · -- the product, when bit `y` is set and `y` is not the lowest
    obtain ⟨hb, hne⟩ := (ev_hCond hy.le hPOW).1 hc
    have hle := two_pow_add_le hlb hb hne
    have p0 := Sd_powE S B (ρ := [(y : ℤ), (lowB Z : ℤ), (Z : ℤ)]) (i := qL 0) (k := y) trivial (by simp) (by omega)
    have p1 := Sd_powE S B (ρ := [(y : ℤ), (lowB Z : ℤ), (Z : ℤ)]) (i := qL 1) (k := lowB Z) trivial (by simp)
      (by omega)
    have hcv : ((lowB Z : ℤ) * ((r₀ * ℓ₀ : ℕ) : ℤ) + y) = ((lowB Z * (r₀ * ℓ₀) + y : ℕ) : ℤ) := by push_cast; ring
    have hidx : ((Z : ℤ) - 2 ^ lowB Z - 2 ^ y) = ((Z - 2 ^ lowB Z - 2 ^ y : ℕ) : ℤ) := by
      rw [Nat.cast_sub (Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hle)),
        Nat.cast_sub (le_trans (Nat.le_add_right _ _) hle)]; push_cast; ring
    have hcvlt : lowB Z * (r₀ * ℓ₀) + y < r₀ * ℓ₀ * (r₀ * ℓ₀) := by nlinarith
    have hZlt : Z - 2 ^ lowB Z - 2 ^ y < Z :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.pos_of_ne_zero hZ0') (Nat.two_pow_pos _))
    simp only [Sd_qm, Sd_qg, Sd_qa, Sd_qs, Sd_qL, Sd_qc, true_and, and_true, ev_qa, ev_qm, ev_qL, ev_qc, ev_qs,
      List.getD_cons_zero, List.getD_cons_succ, p0.2, p1.2, hcv, hidx, Int.toNat_natCast]
    exact ⟨⟨hKpc, by positivity, by exact_mod_cast lt_of_lt_of_le hcvlt B.hLK, hCV _ hcvlt⟩,
      ⟨p1.1, p0.1⟩, by positivity, by exact_mod_cast lt_of_lt_of_le (lt_of_lt_of_le hZlt hZ.le) B.hLH,
      hH _ hZlt⟩

theorem lm_of (hm : σ.s 0 = m) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) : |σ.s 0| ≤ 2 ^ μ := by
  rw [hm]; exact leaf_nat (le_trans B.m_le_T (le_trans (Nat.le_self_pow (by omega) _) B.hTμ))

theorem Sd_Tx' (hm : σ.s 0 = m) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) : (Tx ℓ₀).Sd L K μ ρ σ := by
  simp only [Tx, Sd_qm, Sd_qc, Sd_qv]
  exact ⟨⟨B.lc (by omega), lm_of hm B⟩, lm_of hm B⟩

theorem MomB.bpc_le (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) {n t : ℕ} (hn : n < ℓ₀) (ht : t < ℓ₀ + 3) :
    |bpc n t| ≤ 2 ^ μ := by
  refine (bpc_abs_le n t).trans ?_
  have h1 : ((2 * (n + t) + 2 : ℕ) : ℤ) ^ n ≤ ((4 * ℓ₀ + 6 : ℕ) : ℤ) ^ ℓ₀ := by
    calc ((2 * (n + t) + 2 : ℕ) : ℤ) ^ n ≤ ((4 * ℓ₀ + 6 : ℕ) : ℤ) ^ n :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 2 * (n + t) + 2 ≤ 4 * ℓ₀ + 6 by omega)) n
      _ ≤ ((4 * ℓ₀ + 6 : ℕ) : ℤ) ^ ℓ₀ := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ 4 * ℓ₀ + 6 by omega)) hn.le
  exact h1.trans (by exact_mod_cast B.hbμ)

theorem Sd_powEnt (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) {i : ℕ} (hi : i ≤ r₀ * ℓ₀ + 1) :
    powEnt.Sd L K μ [(i : ℤ)] σ := by
  simp only [powEnt, Sd_qP, Sd_qL, Sd_qc, ev_qL, List.getD_cons_zero, Int.toNat_natCast, true_and]
  exact ⟨by have := B.Kp_le; omega, fun _ _ => B.lit (by norm_num) (by norm_num)⟩

theorem Sd_tpEnt (hm : σ.s 0 = m) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) {i : ℕ} (hi : i ≤ r₀) :
    (tpEnt ℓ₀).Sd L K μ [(i : ℤ)] σ := by
  simp only [tpEnt, Sd_qP, Sd_qL, ev_qL, List.getD_cons_zero, Int.toNat_natCast, true_and]
  exact ⟨B.sK hi, fun _ _ => Sd_Tx' hm B⟩

/-- **Side conditions of an entry of the `bpc` table.** -/
theorem Sd_bpcEnt (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) {idx : ℕ} (hidx : idx < ℓ₀ * (ℓ₀ + 3))
    (hprev : ∀ i < idx, σ.A 18 i = bpc (i / (ℓ₀ + 3)) (i % (ℓ₀ + 3))) :
    (bpcEnt ℓ₀).Sd L K μ [(idx : ℤ)] σ := by
  have hW0 : 0 < ℓ₀ + 3 := by omega
  have hWc : |((ℓ₀ + 3 : ℕ) : ℤ)| ≤ 2 ^ μ := B.lc (by omega)
  have hWp : (0 : ℤ) < ((ℓ₀ + 3 : ℕ) : ℤ) := by exact_mod_cast hW0
  have hdm : ∀ n t, t < ℓ₀ + 3 → (n * (ℓ₀ + 3) + t) / (ℓ₀ + 3) = n ∧ (n * (ℓ₀ + 3) + t) % (ℓ₀ + 3) = t :=
    fun n t ht => ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW0, Nat.div_eq_of_lt ht, zero_add],
      by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]⟩
  obtain ⟨n, t, ht, rfl⟩ : ∃ n t, t < ℓ₀ + 3 ∧ idx = n * (ℓ₀ + 3) + t :=
    ⟨idx / (ℓ₀ + 3), idx % (ℓ₀ + 3), Nat.mod_lt _ hW0, by rw [Nat.div_add_mod']⟩
  have hn : n < ℓ₀ := by
    by_contra hc; have : ℓ₀ * (ℓ₀ + 3) ≤ n * (ℓ₀ + 3) := Nat.mul_le_mul_right _ (not_lt.1 hc); omega
  have hdz : ((n * (ℓ₀ + 3) + t : ℕ) : ℤ) / ((ℓ₀ + 3 : ℕ) : ℤ) = n := by rw [← Int.natCast_div, (hdm n t ht).1]
  have hmz : ((n * (ℓ₀ + 3) + t : ℕ) : ℤ) % ((ℓ₀ + 3 : ℕ) : ℤ) = t := by rw [← Int.natCast_mod, (hdm n t ht).2]
  simp only [bpcEnt, Sd_qI, Sd_qdv, Sd_qo, Sd_qL, Sd_qc, Sd_qe, Sd_qs, Sd_qm, Sd_qg, true_and, ev_qdv, ev_qo,
    ev_qL, ev_qc, ev_qs, List.getD_cons_zero, hdz, hmz]
  refine ⟨⟨hWc, hWp⟩, fun hn0 => ⟨⟨hWc, hWp⟩, fun ht0 => ?_, fun _ => B.lit (by norm_num) (by norm_num)⟩,
    fun _ => ⟨⟨hWc, hWp⟩, B.lit (by norm_num) (by norm_num)⟩⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have : n ≠ 0 := fun h => hn0 (by rw [h]; rfl); omega⟩
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by have : t ≠ 0 := fun h => ht0 (by rw [h]; rfl); omega⟩
  have i1 : (((n + 1) * (ℓ₀ + 3) + (t + 1) : ℕ) : ℤ) - ((ℓ₀ + 3 : ℕ) : ℤ) = ((n * (ℓ₀ + 3) + (t + 1) : ℕ) : ℤ) := by
    push_cast; ring
  have i2 : ((n * (ℓ₀ + 3) + (t + 1) : ℕ) : ℤ) - 1 = ((n * (ℓ₀ + 3) + t : ℕ) : ℤ) := by push_cast; ring
  rw [i1, i2, Int.toNat_natCast, Int.toNat_natCast, hprev _ (by nlinarith), hprev _ (by nlinarith),
    (hdm n (t + 1) ht).1, (hdm n (t + 1) ht).2, (hdm n t (by omega)).1, (hdm n t (by omega)).2]
  have hL1 : n * (ℓ₀ + 3) + (t + 1) < L := by have := B.hLB; nlinarith
  exact ⟨⟨⟨hWc, hWp⟩, ⟨hWc, by positivity, by exact_mod_cast hL1, B.bpc_le (by omega) ht⟩⟩,
    ⟨⟨⟨hWc, hWp⟩, B.lit (by norm_num) (by norm_num)⟩, ⟨hWc, B.lit (by norm_num) (by norm_num)⟩, by positivity,
      by exact_mod_cast (show n * (ℓ₀ + 3) + t < L by omega), B.bpc_le (by omega) (by omega)⟩⟩

theorem Sd_rhoBody (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) {i : ℕ} (hi : i < s)
    (Ls : ℤ) : (rhoBody ℓ₀).Sd L K μ [(i : ℤ), Ls] σ := by
  have hsr := S.hsr
  have e0 : (qL 0).ev [(i : ℤ), Ls] σ = i := rfl
  have tpi := S.hTP i (by omega)
  have hJ : tJf m ℓ₀ τ i < m := Nat.mod_lt _ B.hm0
  have hK : tKf m ℓ₀ τ i < m := Nat.mod_lt _ B.hm0
  have hn := dgt_div_lt B.hm0 B.hℓ τ i
  have hlt : tJf m ℓ₀ τ i * m + tKf m ℓ₀ τ i < m * m := by nlinarith
  have hcJK : ((tJf m ℓ₀ τ i : ℤ) * m + tKf m ℓ₀ τ i) = ((tJf m ℓ₀ τ i * m + tKf m ℓ₀ τ i : ℕ) : ℤ) := by
    push_cast; ring
  set α := a (tJf m ℓ₀ τ i) (tKf m ℓ₀ τ i) with hα
  set n := dgt m ℓ₀ τ i / (m * m) + 2 with hn_def
  have hA : (qg 7 (qa (qm (JfE ℓ₀ (qL 0)) (qv 0)) (KfE ℓ₀ (qL 0)))).ev [(i : ℤ), Ls] σ = (α : ℤ) := by
    simp only [ev_qg, ev_qa, ev_qm, ev_qv, S.hm, ev_JfE S.hm S.hτ e0 tpi, ev_KfE S.hm S.hτ e0 tpi]
    rw [hcJK, Int.toNat_natCast, S.ha _ hJ _ hK]
  have e1 : (qL 1).ev [(α : ℤ), (i : ℤ), Ls] σ = i := rfl
  have hN : (qa (qdv (dgE ℓ₀ (qL 1)) (qm (qv 0) (qv 0))) (qc 2)).ev [(α : ℤ), (i : ℤ), Ls] σ = (n : ℤ) := by
    simp only [ev_qa, ev_qdv, ev_qm, ev_qv, ev_qc, S.hm, ev_dgE S.hm S.hτ e1 tpi, hn_def]; push_cast; rfl
  simp only [rhoBody, Sd_qT]
  rw [hA, hN]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Sd_qg, Sd_qa, Sd_qm, Sd_qv, ev_qa, ev_qm, ev_qv, ev_JfE S.hm S.hτ e0 tpi, ev_KfE S.hm S.hτ e0 tpi,
      S.hm, hcJK, Int.toNat_natCast, S.ha _ hJ _ hK]
    exact ⟨⟨⟨Sd_JfE S B (i := qL 0) trivial e0 (by omega), S.lm' B⟩, Sd_KfE S B (i := qL 0) trivial e0 (by omega)⟩,
      by positivity, by exact_mod_cast lt_of_lt_of_le hlt B.hLm,
      leaf_nat ((B.ha _ hJ _ hK).trans (Nat.pow_le_pow_right (by norm_num) B.hQμ))⟩
  · simp only [Sd_qa, Sd_qdv, Sd_qm, Sd_qv, Sd_qc, ev_qm, ev_qv]
    exact ⟨⟨Sd_dgE S B (i := qL 1) trivial e1 (by omega), ⟨S.lm B, S.lm B⟩, by rw [S.hm]; have := B.hm0; positivity⟩,
      B.lit (by norm_num) (by norm_num)⟩
  · simp only [Sd_qS, Sd_qa, Sd_qL, Sd_qc, ev_qa, ev_qL, ev_qc, List.getD_cons_zero, true_and]
    rw [show ((n : ℤ) + 2) = ((n + 2 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    refine ⟨B.lit (by norm_num) (by norm_num), by have := B.hK; omega, fun t ht => ?_⟩
    simp only [Sd_qm, Sd_qg, Sd_qa, Sd_qL, Sd_qc, Sd_qP, Sd_qv, Sd_qs, ev_qa, ev_qm, ev_qL, ev_qc, ev_qv, ev_qs,
      List.getD_cons_zero, List.getD_cons_succ, true_and, and_true, Int.toNat_natCast, S.hQ]
    have ht' : t < n + 2 := ht
    have hnl : n < ℓ₀ := by
      have h2 := hn; rw [hn_def]; generalize dgt m ℓ₀ τ i / (m * m) = q at h2 ⊢; omega
    have hidx : ((n : ℤ) * ((ℓ₀ + 3 : ℕ) : ℤ) + t) = ((n * (ℓ₀ + 3) + t : ℕ) : ℤ) := by push_cast; ring
    have hQc : ((Q : ℤ) * ((n : ℤ) + 1 - t)) = ((Q * (n + 1 - t) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    have hQK : Q * (n + 1 - t) ≤ K := by
      have : Q * (n + 1 - t) ≤ Q * (ℓ₀ + 2) := Nat.mul_le_mul_left _ (by omega)
      have := B.hK; omega
    have hL1 : n * (ℓ₀ + 3) + t < L := by
      have : n * (ℓ₀ + 3) + t < ℓ₀ * (ℓ₀ + 3) := by nlinarith
      have := B.hLB; omega
    rw [hidx, hQc, Int.toNat_natCast, Int.toNat_natCast, S.hB n hnl t (by omega)]
    exact ⟨⟨⟨B.lc (by omega), by positivity, by exact_mod_cast hL1, B.bpc_le hnl (by omega)⟩,
      by have := B.hK; omega, fun _ _ => trivial⟩,
      ⟨leaf_nat ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) B.hQμ)),
        B.lit (by norm_num) (by norm_num)⟩, hQK, fun _ _ => B.lit (by norm_num) (by norm_num)⟩

/-- **Side conditions of the term**, from bounds on `H`. -/
theorem Sd_termE (S : MomSt ℓ₀ r₀ m Q D a Ad s τ σ) (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ)
    (hH : ∀ Z < 2 ^ (r₀ * ℓ₀), |σ.A 15 Z| ≤ 2 ^ μ) : (termE ℓ₀).Sd L K μ [] σ := by
  have hsr := S.hsr
  have hTP' : ∀ k < s, σ.A 17 k = ((tT m ℓ₀ ^ k : ℕ) : ℤ) := fun k hk => S.hTP k (by omega)
  have hLs := tLs_le B.hm0 B.hℓ s τ
  simp only [termE, Sd_qT, ev_LsE S.hm S.hτ S.hs hTP']
  refine ⟨Sd_LsE S B, ?_⟩
  simp only [Sd_qI]
  refine ⟨?_, fun hc => ?_, fun _ => B.lit (by norm_num) (by norm_num)⟩
  · simp only [Sd_qm, Sd_qP, Sd_qv, Sd_ql, Sd_qs, Sd_qc, Sd_qo, Sd_qL, ev_qv, S.hs, Int.toNat_natCast, ev_qc,
      true_and, and_true]
    have hsμ : |(s : ℤ)| ≤ 2 ^ μ := by simpa [S.hs] using S.ls B
    exact ⟨⟨hsμ, B.sK hsr, fun j hj => ⟨Sd_JfE S B (i := qL 0) (k := j) trivial rfl (by omega),
      Sd_KfE S B (i := qL 0) (k := j) trivial rfl (by omega)⟩⟩, B.lit (by norm_num) (by norm_num),
      B.lit (by norm_num) (by norm_num), by norm_num⟩
  · simp only [Sd_qm, Sd_qP, Sd_qv, Sd_ql, Sd_qs, Sd_qc, Sd_qo, Sd_qdv, Sd_qL, Sd_qg, ev_qv, S.hs,
      Int.toNat_natCast, ev_qc, ev_qs, ev_qm, ev_qL, ev_qdv, List.getD_cons_zero, true_and, and_true, powE]
    have hsμ : |(s : ℤ)| ≤ 2 ^ μ := by simpa [S.hs] using S.ls B
    have hℓμ : |(ℓ₀ : ℤ)| ≤ 2 ^ μ := B.lc (by omega)
    have hLsK : tLs m ℓ₀ s τ ≤ r₀ * ℓ₀ := hLs.trans (Nat.mul_le_mul_right _ hsr)
    have hpow : σ.A 16 (tLs m ℓ₀ s τ) = 2 ^ tLs m ℓ₀ s τ := S.hPOW _ (by omega)
    have ev16 : (qg 16 (qL 0)).ev [(tLs m ℓ₀ s τ : ℤ)] σ = 2 ^ tLs m ℓ₀ s τ := by
      simp only [ev_qg, ev_qL, List.getD_cons_zero, Int.toNat_natCast, hpow]
    have h2 : ((2 : ℤ) ^ tLs m ℓ₀ s τ - 1) = ((2 ^ tLs m ℓ₀ s τ - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
    have hHlt : 2 ^ tLs m ℓ₀ s τ - 1 < 2 ^ (r₀ * ℓ₀) :=
      lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) one_pos) (Nat.pow_le_pow_right (by norm_num) hLsK)
    have hsl : s * ℓ₀ ≤ K := by
      have : s * ℓ₀ ≤ r₀ * ℓ₀ := Nat.mul_le_mul_right _ hsr
      have := B.hK; omega
    have hcnt : (((s : ℤ) * ℓ₀ - (tLs m ℓ₀ s τ : ℤ)) / 2).toNat ≤ K := by
      rw [show ((s : ℤ) * ℓ₀) = ((s * ℓ₀ : ℕ) : ℤ) by push_cast; ring]
      generalize s * ℓ₀ = P at hsl ⊢; omega
    have hLsL : tLs m ℓ₀ s τ < L := by have := B.hLr; omega
    rw [ev16, h2, Int.toNat_natCast]
    refine ⟨⟨⟨⟨⟨B.lit (by norm_num) (by norm_num), B.lit (by norm_num) (by norm_num),
      ⟨B.lit (by norm_num) (by norm_num), by norm_num⟩, B.lit (by norm_num) (by norm_num), by norm_num⟩,
      hsμ, B.sK hsr, fun j hj => Sd_rhoBody S B hj _⟩,
      ⟨⟨hsμ, hℓμ⟩, B.lit (by norm_num) (by norm_num), by norm_num⟩, hcnt, fun _ _ => S.lD B⟩,
      hsμ, B.sK hsr, fun j hj => ⟨⟨hℓμ, Sd_LfE S B (i := qL 0) (k := j) trivial rfl (by omega)⟩, ?_,
        fun _ _ => hℓμ⟩⟩,
      ⟨⟨by positivity, by exact_mod_cast hLsL, by rw [hpow]; exact B.pow_le (by omega)⟩,
        B.lit (by norm_num) (by norm_num)⟩, by positivity, by exact_mod_cast lt_of_lt_of_le hHlt B.hLH, hH _ hHlt⟩
    rw [ev_LfE S.hm S.hτ (i := qL 0) (k := j) rfl (hTP' j hj)]
    have := B.hK; omega

end Side

end Values

end HL

end RM

end RegularSampling
