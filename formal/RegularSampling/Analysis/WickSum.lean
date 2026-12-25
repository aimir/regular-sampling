/-
  Certified numerics: Gaussian moments of products of linear forms as finite pairing sums.

  `wickF S b Z` pairs the least slot of `Z` with each other slot and recurses (Wick's formula over slots); it equals
  `E[Π_{y ∈ Z} L_y]` for the linear forms `L_y = Σ_j b_y(j) X_j` under covariance `S` (`gaussExp_prod_linF`, from
  the Stein recursion `gaussExp_linF_mul_prod` of the [IM] formalization).
-/
import RegularSampling.Analysis.IMProof.Wick

namespace RegularSampling.IM

namespace CumAux

open Finset MvPolynomial

variable {n : ℕ}

/-- **Wick's formula over slots**: pair the least slot with each other slot. -/
noncomputable def wickF (S : Matrix (Fin n) (Fin n) ℝ) (b : ℕ → Fin n → ℂ) (Z : Finset ℕ) : ℂ :=
  if h : Z.Nonempty then
    ∑ y ∈ (Z.erase (Z.min' h)).attach, covL S (b (Z.min' h)) (b y) * wickF S b ((Z.erase (Z.min' h)).erase y)
  else 1
termination_by Z.card
decreasing_by
  have h1 := card_erase_lt_of_mem y.2
  have h2 := card_erase_lt_of_mem (Z.min'_mem h)
  omega

theorem wickF_empty (S : Matrix (Fin n) (Fin n) ℝ) (b : ℕ → Fin n → ℂ) : wickF S b ∅ = 1 := by
  rw [wickF]; simp

theorem wickF_nonempty (S : Matrix (Fin n) (Fin n) ℝ) (b : ℕ → Fin n → ℂ) {Z : Finset ℕ} (h : Z.Nonempty) :
    wickF S b Z = ∑ y ∈ Z.erase (Z.min' h), covL S (b (Z.min' h)) (b y) * wickF S b ((Z.erase (Z.min' h)).erase y) := by
  rw [wickF, dif_pos h]
  exact sum_attach (Z.erase (Z.min' h)) (fun y => covL S (b (Z.min' h)) (b y) * wickF S b ((Z.erase (Z.min' h)).erase y))

/-- **Gaussian moments of products of linear forms** are the slot pairing sums. -/
theorem gaussExp_prod_linF {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (b : ℕ → Fin n → ℂ) :
    ∀ Z : Finset ℕ, gaussExp S (∏ y ∈ Z, linF (b y)) = wickF S b Z := by
  intro Z
  induction h : Z.card using Nat.strong_induction_on generalizing Z with
  | _ k ih =>
    by_cases hZ : Z.Nonempty
    · have hz0 : Z.min' hZ ∈ Z := Z.min'_mem hZ
      rw [wickF_nonempty S b hZ]
      conv_lhs => rw [← insert_erase hz0, prod_insert (notMem_erase (Z.min' hZ) Z), gaussExp_linF_mul_prod hS]
      refine sum_congr rfl fun y hy => ?_
      congr 1
      refine ih _ ?_ _ rfl
      have h1 := card_erase_lt_of_mem hy
      have h2 := card_erase_lt_of_mem hz0
      omega
    · rw [not_nonempty_iff_eq_empty] at hZ
      subst hZ
      rw [prod_empty, gaussExp_one, wickF_empty]

end CumAux

end RegularSampling.IM
