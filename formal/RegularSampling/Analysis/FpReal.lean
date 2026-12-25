/-
  Certified numerics: the moments of `R` at a solution are real.

  Pairing sums of real linear forms under a real covariance are real, and vanish on an odd number of slots
  (`wickF_im`, `wickF_odd`). At a solution (`δ = 0`) each term tuple of `E[R^s]` carries `i^{Σℓ}` times a real
  number (`taylorCoeff_poly`); odd `Σℓ` gives an odd number of slots. Hence the moments, and so the cumulants, are
  real (`gaussExp_polyR_pow_im`, `cumulant_im`).
-/
import RegularSampling.Analysis.WickSum
import RegularSampling.Analysis.TaylorPoly

namespace RegularSampling.IM

namespace CumAux

open Finset MvPolynomial Complex

variable {n : ℕ}

theorem covL_im (S : Matrix (Fin n) (Fin n) ℝ) {a b : Fin n → ℂ} (ha : ∀ j, (a j).im = 0) (hb : ∀ j, (b j).im = 0) :
    (covL S a b).im = 0 := by
  unfold covL
  rw [im_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [im_sum]
  refine sum_eq_zero fun k _ => ?_
  simp [mul_im, ha j, hb k]

theorem wickF_im (S : Matrix (Fin n) (Fin n) ℝ) (b : ℕ → Fin n → ℂ) (hb : ∀ z j, (b z j).im = 0) :
    ∀ Z : Finset ℕ, (wickF S b Z).im = 0 := by
  intro Z
  induction h : Z.card using Nat.strong_induction_on generalizing Z with
  | _ k ih =>
    by_cases hZ : Z.Nonempty
    · rw [wickF_nonempty S b hZ, im_sum]
      refine sum_eq_zero fun y hy => ?_
      have hz0 := Z.min'_mem hZ
      have hrec := ih ((Z.erase (Z.min' hZ)).erase y).card
        (by have h1 := card_erase_lt_of_mem hy; have h2 := card_erase_lt_of_mem hz0; omega) _ rfl
      rw [mul_im, covL_im S (hb _) (hb _), hrec]
      simp
    · rw [not_nonempty_iff_eq_empty] at hZ
      subst hZ
      rw [wickF_empty]; simp

theorem wickF_odd (S : Matrix (Fin n) (Fin n) ℝ) (b : ℕ → Fin n → ℂ) :
    ∀ Z : Finset ℕ, Odd Z.card → wickF S b Z = 0 := by
  intro Z
  induction h : Z.card using Nat.strong_induction_on generalizing Z with
  | _ k ih =>
    intro hodd
    have hZ : Z.Nonempty := by
      rw [← card_pos, h]; obtain ⟨t, rfl⟩ := hodd; omega
    rw [wickF_nonempty S b hZ]
    refine sum_eq_zero fun y hy => ?_
    have hz0 := Z.min'_mem hZ
    have h1 := card_erase_of_mem hy
    have h2 := card_erase_of_mem hz0
    have hc : ((Z.erase (Z.min' hZ)).erase y).card = k - 2 := by omega
    have hk2' : 2 ≤ k := by have := card_pos.2 ⟨y, hy⟩; omega
    have hk2 : k - 2 < k := by omega
    have hodd2 : Odd (k - 2) := by obtain ⟨t, ht⟩ := hodd; exact ⟨t - 1, by omega⟩
    rw [ih (k - 2) hk2 _ hc hodd2, mul_zero]

variable {m : ℕ}

theorem edgeF_im (p : Fin m × Fin m) (j : Fin m) : (edgeF p j).im = 0 := by
  unfold edgeF; split_ifs <;> simp

theorem bOf_im (ℓ₀ s : ℕ) (f : Fin s → ℕ × (Fin m × Fin m)) (z : ℕ) (j : Fin m) : (bOf ℓ₀ s f z j).im = 0 := by
  unfold bOf; split_ifs
  · exact edgeF_im _ _
  · simp

theorem card_slotsOf (ℓ₀ s : ℕ) (f : Fin s → ℕ × (Fin m × Fin m)) (hf : ∀ i, (f i).1 ≤ ℓ₀) :
    (slotsOf ℓ₀ s f).card = ∑ i, (f i).1 := by
  classical
  unfold slotsOf
  rw [card_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    rw [card_image_of_injective _ (fun r r' h => by simpa using h), card_range]
  · intro i _ i' _ hii'
    simp only [Function.onFun]
    rw [disjoint_left]
    intro z hz hz'
    simp only [mem_image, mem_range] at hz hz'
    obtain ⟨r, hr, rfl⟩ := hz
    obtain ⟨r', hr', he⟩ := hz'
    have h1 : r < ℓ₀ + 1 := by have := hf i; omega
    have h2 : r' < ℓ₀ + 1 := by have := hf i'; omega
    apply hii'
    have e1 : ((i' : ℕ) * (ℓ₀ + 1) + r') / (ℓ₀ + 1) = i' := by
      rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h2, zero_add]
    have e2 : ((i : ℕ) * (ℓ₀ + 1) + r) / (ℓ₀ + 1) = i := by
      rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h1, zero_add]
    rw [he] at e1
    exact Fin.ext (e2.symm.trans e1)

theorem I_pow_im_mul (k : ℕ) (x : ℝ) (hk : Even k) : (I ^ k * (x : ℂ)).im = 0 := by
  obtain ⟨t, rfl⟩ := hk
  rw [← two_mul, pow_mul, I_sq]
  rcases neg_one_pow_eq_or ℂ t with h | h <;> rw [h] <;> simp

/-- **The moments of `R` at a solution are real.** -/
theorem gaussExp_polyR_pow_im {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (y : Fin m → ℕ) (β : Fin m → ℝ)
    (ℓ₀ s : ℕ) (hδ : ∀ j, delta (completeHost m) y β j = 0) :
    (gaussExp S (polyR (completeHost m) y β ℓ₀ ^ s)).im = 0 := by
  classical
  rw [gaussExp_polyR_pow hS y β ℓ₀ s hδ, im_sum]
  refine sum_eq_zero fun f hf => ?_
  have hmem : ∀ i, (f i).1 ∈ Icc 3 ℓ₀ := fun i => (mem_product.1 (Fintype.mem_piFinset.1 hf i)).1
  have hle : ∀ i, (f i).1 ≤ ℓ₀ := fun i => (mem_Icc.1 (hmem i)).2
  by_cases hpar : Even (∑ i, (f i).1)
  · -- each coefficient is `i^ℓ` times a real
    have hc : ∀ i, ∃ x : ℝ, taylorCoeff (f i).1 (lam β (f i).2.1 (f i).2.2) = I ^ (f i).1 * x := by
      intro i
      obtain ⟨k, hk⟩ : ∃ k, (f i).1 = k + 1 := ⟨(f i).1 - 1, by have := (mem_Icc.1 (hmem i)).1; omega⟩
      have hl := logistic_pos' ((β (f i).2.1) + β (f i).2.2)
      have hl1 : logistic (β (f i).2.1 + β (f i).2.2) < 1 := by
        rw [MVAux.logistic_eq, div_lt_one (by positivity)]; linarith
      rw [hk, show lam β (f i).2.1 (f i).2.2 = logistic (β (f i).2.1 + β (f i).2.2) from rfl,
        ElemAux.taylorCoeff_poly hl hl1 k]
      refine ⟨(Polynomial.eval₂ (Int.castRingHom ℝ) (logistic (β (f i).2.1 + β (f i).2.2)) (ElemAux.bp k)) /
        ((k + 1).factorial : ℝ), ?_⟩
      push_cast; ring
    choose x hx using hc
    rw [prod_congr rfl fun i _ => hx i, prod_mul_distrib, prod_pow_eq_pow_sum, ← ofReal_prod]
    have hw := wickF_im S (bOf ℓ₀ s f) (fun z j => bOf_im ℓ₀ s f z j) (slotsOf ℓ₀ s f)
    rw [mul_im, I_pow_im_mul _ _ hpar, hw]
    simp
  · rw [Nat.not_even_iff_odd] at hpar
    rw [wickF_odd S _ _ (by rw [card_slotsOf ℓ₀ s f hle]; exact hpar), mul_zero, zero_im]

/-- **Cumulants of real moments are real.** -/
theorem cumulant_im (μ : ℕ → ℂ) (hμ : ∀ s, (μ s).im = 0) : ∀ r, (cumulant μ r).im = 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases r with _ | r
    · simp [cumulant]
    · rw [cumulant, sub_im, hμ, zero_sub, neg_eq_zero, im_sum]
      refine sum_eq_zero fun s _ => ?_
      rw [mul_im, mul_im, ih _ (by omega), hμ]
      simp

end CumAux

end RegularSampling.IM
