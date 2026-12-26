/-
  Certified numerics on the machine: the cumulants and the exponent of `F_p` (layout `HS 96 24`).

  From the moments `μ s` in array `13`, the table `19` of the cumulants `cumZ μ r` (`kapEnt`, by the cumulant
  recursion with binomials `n!/(k!(n−k)!)`), and the exponent's numerator `numE` (`numEE`) and denominator `denE`
  (`denEE`) with `denM = D^{ℓ₀/2} ℓ₀!`.
-/
import RegularSampling.Machine.RM.FpMomP

namespace RegularSampling

namespace RM

namespace HL

open Num Finset IM.CumAux

/-! ### Expressions -/

section Exprs

variable (ℓ₀ r₀ : ℕ)

/-- `n!` for the value `n` of `e`. -/
def factE (e : E) : E := qP e (qa (qL 0) (qc 1))

/-- `C(n, k) = n!/(k!(n − k)!)`. -/
def binE (n k : E) : E := qdv (factE n) (qm (factE k) (factE (qs n k)))

/-- **An entry of the cumulant table** at `r` (local `0`): `μ r − Σ_{s < r−1} C(r−1, s) κ(s+1) μ(r−1−s)`. -/
def kapEnt : E :=
  qI (qL 0)
    (qT (qs (qL 0) (qc 1))
      (qs (qg 13 (qL 1))
        (qS (qL 0) (qm (qm (binE (qL 1) (qL 0)) (qg 19 (qa (qL 0) (qc 1)))) (qg 13 (qs (qL 1) (qL 0)))))))
    (qc 0)

/-- `denM = D^{ℓ₀/2} ℓ₀!`. -/
def denME : E := qm (qP (qc ((ℓ₀ / 2 : ℕ) : ℤ)) (qv 43)) (factE (qc ℓ₀))

/-- **The exponent's numerator** `Σ_{i < r₀} κ(i+1) denM^{r₀−1−i} r₀^{(r₀−1−i)}` (falling). -/
def numEE : E :=
  qT (denME ℓ₀)
    (qS (qc r₀) (qm (qm (qg 19 (qa (qL 0) (qc 1))) (qP (qs (qs (qc r₀) (qL 0)) (qc 1)) (qL 2)))
      (qP (qs (qs (qc r₀) (qL 0)) (qc 1)) (qs (qc r₀) (qL 0)))))

/-- **The exponent's denominator** `denM^{r₀} r₀!`. -/
def denEE : E := qT (denME ℓ₀) (qm (qP (qc r₀) (qL 1)) (factE (qc r₀)))

end Exprs

/-! ### Values -/

section Values

variable {ℓ₀ r₀ : ℕ} {ρ : List ℤ} {σ : St 96 24}

theorem ev_factE {e : E} {n : ℕ} (he : e.ev ρ σ = n) : (factE e).ev ρ σ = (n.factorial : ℤ) := by
  simp only [factE, ev_qP, ev_qa, ev_qL, ev_qc, List.getD_cons_zero, he, Int.toNat_natCast]
  rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl

theorem ev_binE {n k : E} {N Kk : ℕ} (hn : n.ev ρ σ = N) (hk : k.ev ρ σ = Kk) (hKN : Kk ≤ N) :
    (binE n k).ev ρ σ = (N.choose Kk : ℤ) := by
  have hs : (qs n k).ev ρ σ = ((N - Kk : ℕ) : ℤ) := by simp only [ev_qs, hn, hk]; push_cast [Nat.cast_sub hKN]; ring
  simp only [binE, ev_qdv, ev_qm, ev_factE hn, ev_factE hk, ev_factE hs]
  have h := Nat.choose_mul_factorial_mul_factorial hKN
  have hpos : (0 : ℤ) < (Kk.factorial : ℤ) * ((N - Kk).factorial : ℤ) := by positivity
  rw [← h]; push_cast
  rw [mul_assoc, Int.mul_ediv_cancel _ hpos.ne']

theorem ev_denME (hD : σ.s 43 = D) : (denME ℓ₀).ev ρ σ = denM D ℓ₀ := by
  simp only [denME, ev_qm, ev_qP, ev_qc, ev_qv, hD, Int.toNat_natCast, prod_const, card_range, denM]
  rw [ev_factE (n := ℓ₀) (by simp)]

/-- **An entry of the cumulant table** is `cumZ μ r`. -/
theorem ev_kapEnt (μ : ℕ → ℤ) {r : ℕ} (hMU : ∀ s ≤ r, σ.A 13 s = μ s)
    (hprev : ∀ i < r, σ.A 19 i = cumZ μ i) : (kapEnt).ev [(r : ℤ)] σ = cumZ μ r := by
  rcases r with _ | r
  · simp [kapEnt, cumZ]
  simp only [kapEnt, ev_qI, ev_qL, List.getD_cons_zero]
  rw [if_pos (by positivity), ev_qT]
  have hr' : (qs (qL 0) (qc 1)).ev [((r + 1 : ℕ) : ℤ)] σ = (r : ℤ) := by
    simp only [ev_qs, ev_qL, ev_qc, List.getD_cons_zero]; push_cast; ring
  rw [hr', cumZ]
  simp only [ev_qs, ev_qg, ev_qL, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast, ev_qS, ev_qm,
    ev_qa, ev_qc]
  rw [hMU _ le_rfl, ← Fin.sum_univ_eq_sum_range (fun s => (binE (qL 1) (qL 0)).ev [(s : ℤ), (r : ℤ), ((r + 1 : ℕ) : ℤ)] σ *
    σ.A 19 ((s : ℤ) + 1).toNat * σ.A 13 ((r : ℤ) - s).toNat)]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  have hs := s.2
  rw [ev_binE (N := r) (Kk := s) rfl rfl hs.le, show ((s : ℕ) : ℤ) + 1 = (((s : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring,
    Int.toNat_natCast, hprev _ (by omega), show (r : ℤ) - (s : ℕ) = ((r - s : ℕ) : ℤ) by
      rw [Nat.cast_sub hs.le], Int.toNat_natCast, hMU _ (by omega)]

/-- **The exponent's numerator.** -/
theorem ev_numEE (μ : ℕ → ℤ) (hD : σ.s 43 = D) (hK : ∀ i < r₀ + 1, σ.A 19 i = cumZ μ i) :
    (numEE ℓ₀ r₀).ev [] σ = ∑ r ∈ Icc 1 r₀, cumZ μ r * denM D ℓ₀ ^ (r₀ - r) * (r₀.descFactorial (r₀ - r) : ℤ) := by
  simp only [numEE, ev_qT, ev_denME hD, ev_qS, ev_qc, Int.toNat_natCast]
  rw [show Icc 1 r₀ = Ico 1 (r₀ + 1) from rfl, sum_Ico_eq_sum_range, show r₀ + 1 - 1 = r₀ by omega]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  simp only [ev_qm, ev_qg, ev_qa, ev_qL, ev_qc, ev_qP, ev_qs, List.getD_cons_zero, List.getD_cons_succ]
  rw [show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast, hK _ (by omega),
    show ((r₀ : ℤ) - i - 1) = ((r₀ - (1 + i) : ℕ) : ℤ) by rw [Nat.cast_sub (by omega)]; push_cast; ring,
    Int.toNat_natCast, prod_const, card_range, Nat.descFactorial_eq_prod_range, Nat.add_comm 1 i]
  push_cast
  congr 1
  refine prod_congr rfl fun k hk => ?_
  rw [Nat.cast_sub (by have := mem_range.1 hk; omega)]

/-- **The exponent's denominator.** -/
theorem ev_denEE (hD : σ.s 43 = D) : (denEE ℓ₀ r₀).ev [] σ = denE D ℓ₀ r₀ := by
  simp only [denEE, ev_qT, ev_denME hD, ev_qm, ev_qP, ev_qc, ev_qL, List.getD_cons_zero, List.getD_cons_succ,
    Int.toNat_natCast, prod_const, card_range, denE]
  rw [ev_factE (n := r₀) (by simp)]

end Values

end HL

end RM

end RegularSampling
