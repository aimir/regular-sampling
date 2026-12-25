/-
  Certified numerics: Gaussian moments of products of linear forms as finite pairing sums.

  `wickF S b Z` pairs the least slot of `Z` with each other slot and recurses (Wick's formula over slots); it equals
  `E[Π_{y ∈ Z} L_y]` for the linear forms `L_y = Σ_j b_y(j) X_j` under covariance `S` (`gaussExp_prod_linF_slots`, from
  the Stein recursion `gaussExp_linF_mul_prod` of the [IM] formalization).
-/
import RegularSampling.Analysis.IMProof.Wick
import RegularSampling.Analysis.MVProof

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
theorem gaussExp_prod_linF_slots {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (b : ℕ → Fin n → ℂ) :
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

/-! ### The moments of `R` -/

variable {m : ℕ}

/-- The nonlinear terms of `R`: orders `ℓ ∈ [3, ℓ₀]` and edges `j < k` of `K_m`. -/
def termIdx (m ℓ₀ : ℕ) : Finset (ℕ × (Fin m × Fin m)) :=
  (Icc 3 ℓ₀) ×ˢ (univ.filter fun p : Fin m × Fin m => p.1 < p.2)

/-- The edge form `e_j + e_k`. -/
noncomputable def edgeF (p : Fin m × Fin m) : Fin m → ℂ := fun x => if x = p.1 ∨ x = p.2 then 1 else 0

theorem linF_edge (p : Fin m × Fin m) (h : p.1 ≠ p.2) : linF (edgeF p) = X p.1 + X p.2 := by
  classical
  unfold linF edgeF
  rw [← add_sum_erase _ _ (mem_univ p.1), ← add_sum_erase _ _ (mem_erase.2 ⟨h.symm, mem_univ p.2⟩)]
  rw [sum_eq_zero fun x hx => by
    have h1 := ne_of_mem_erase hx
    have h2 := ne_of_mem_erase (mem_of_mem_erase hx)
    rw [if_neg (by tauto), C_0, zero_mul]]
  simp [h.symm]

/-- **`R` at a solution** (`δ = 0`) is the sum of its nonlinear terms. -/
theorem polyR_eq (y : Fin m → ℕ) (β : Fin m → ℝ) (ℓ₀ : ℕ) (hδ : ∀ j, delta (completeHost m) y β j = 0) :
    polyR (completeHost m) y β ℓ₀ =
      ∑ t ∈ termIdx m ℓ₀, C (taylorCoeff t.1 (lam β t.2.1 t.2.2)) * linF (edgeF t.2) ^ t.1 := by
  classical
  unfold polyR termIdx
  rw [sum_eq_zero fun j _ => by rw [hδ j]; simp, zero_add, sum_product]
  refine sum_congr rfl fun ℓ _ => ?_
  have hf : (univ.filter fun p : Fin m × Fin m => p.1 < p.2 ∧ (completeHost m).adj p.1 p.2 = true) =
      univ.filter fun p : Fin m × Fin m => p.1 < p.2 := by
    ext p
    simp only [mem_filter, mem_univ, true_and, completeHost, decide_eq_true_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, ne_of_lt h⟩⟩
  rw [hf]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_filter] at hp
  rw [linF_edge p (ne_of_lt hp.2)]

/-- The slots of a term tuple: slot `i (ℓ₀ + 1) + r` for `r < ℓ_i`. -/
def slotsOf (ℓ₀ s : ℕ) (f : Fin s → ℕ × (Fin m × Fin m)) : Finset ℕ :=
  univ.biUnion fun i : Fin s => (range (f i).1).image fun r => (i : ℕ) * (ℓ₀ + 1) + r

/-- The linear form at a slot. -/
noncomputable def bOf (ℓ₀ s : ℕ) (f : Fin s → ℕ × (Fin m × Fin m)) (z : ℕ) : Fin m → ℂ :=
  if h : z / (ℓ₀ + 1) < s then edgeF (f ⟨z / (ℓ₀ + 1), h⟩).2 else 0

theorem prod_slots (ℓ₀ s : ℕ) (f : Fin s → ℕ × (Fin m × Fin m)) (hf : ∀ i, (f i).1 ≤ ℓ₀) :
    ∏ z ∈ slotsOf ℓ₀ s f, linF (bOf ℓ₀ s f z) = ∏ i : Fin s, linF (edgeF (f i).2) ^ (f i).1 := by
  classical
  unfold slotsOf
  rw [prod_biUnion]
  · refine prod_congr rfl fun i _ => ?_
    rw [prod_image fun r hr r' hr' h => by simpa using h]
    rw [show linF (edgeF (f i).2) ^ (f i).1 = ∏ _r ∈ range (f i).1, linF (edgeF (f i).2) by
      rw [prod_const, card_range]]
    · refine prod_congr rfl fun r hr => ?_
      rw [mem_range] at hr
      have hr' : r < ℓ₀ + 1 := by have := hf i; omega
      have hq : ((i : ℕ) * (ℓ₀ + 1) + r) / (ℓ₀ + 1) = i := by
        rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr', zero_add]
      have hfi : ∀ (z : ℕ) (h : z / (ℓ₀ + 1) < s), z / (ℓ₀ + 1) = i → f ⟨z / (ℓ₀ + 1), h⟩ = f i := by
        intro z h e; congr 1; exact Fin.ext e
      unfold bOf
      rw [dif_pos (by rw [hq]; exact i.2), hfi _ _ hq]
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

/-- **The moments of `R`** at a solution, as sums over term tuples of slot pairing sums. -/
theorem gaussExp_polyR_pow {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) (y : Fin m → ℕ) (β : Fin m → ℝ) (ℓ₀ s : ℕ)
    (hδ : ∀ j, delta (completeHost m) y β j = 0) :
    gaussExp S (polyR (completeHost m) y β ℓ₀ ^ s) =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin s => termIdx m ℓ₀),
        (∏ i, taylorCoeff (f i).1 (lam β (f i).2.1 (f i).2.2)) * wickF S (bOf ℓ₀ s f) (slotsOf ℓ₀ s f) := by
  classical
  rw [polyR_eq y β ℓ₀ hδ, sum_pow', gaussExp_sum]
  refine sum_congr rfl fun f hf => ?_
  rw [prod_mul_distrib, ← map_prod, gaussExp_C_mul, ← prod_slots ℓ₀ s f, gaussExp_prod_linF_slots hS]
  intro i
  have := Fintype.mem_piFinset.1 hf i
  unfold termIdx at this
  exact (mem_Icc.1 (mem_product.1 this).1).2

end CumAux

end RegularSampling.IM
