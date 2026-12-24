/-
  [IM] layer L4: Wick's formula for products of linear forms. For positive definite `S`, `wick S` is invariant under
  permutations (it is a Gaussian moment by Isserlis' theorem), and `gaussExp S` satisfies the algebraic Stein identity
  `E[X_i P] = Σ_k S_ik E[∂_k P]`.
-/
import RegularSampling.Analysis.IMProof.Gauss

namespace RegularSampling.IM

namespace CumAux

open Finset MvPolynomial GaussAux

variable {n : ℕ}

/-! ### Linearity of `gaussExp` -/

theorem gaussExp_eq_sum (S : Matrix (Fin n) (Fin n) ℝ) (P : MvPolynomial (Fin n) ℂ) (s : Finset (Fin n →₀ ℕ))
    (hs : P.support ⊆ s) :
    gaussExp S P = ∑ e ∈ s, P.coeff e *
      wick S ((Finset.univ : Finset (Fin n)).toList.flatMap fun j => List.replicate (e j) j) := by
  unfold gaussExp
  refine sum_subset hs fun e _ he => ?_
  rw [MvPolynomial.notMem_support_iff.1 he, zero_mul]

theorem gaussExp_add (S : Matrix (Fin n) (Fin n) ℝ) (P Q : MvPolynomial (Fin n) ℂ) :
    gaussExp S (P + Q) = gaussExp S P + gaussExp S Q := by
  classical
  rw [gaussExp_eq_sum S (P + Q) (P.support ∪ Q.support) support_add,
    gaussExp_eq_sum S P (P.support ∪ Q.support) subset_union_left,
    gaussExp_eq_sum S Q (P.support ∪ Q.support) subset_union_right, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [show (P + Q).coeff e = P.coeff e + Q.coeff e from rfl, add_mul]

theorem gaussExp_zero (S : Matrix (Fin n) (Fin n) ℝ) : gaussExp S 0 = 0 := by simp [gaussExp]

theorem gaussExp_C_mul (S : Matrix (Fin n) (Fin n) ℝ) (c : ℂ) (P : MvPolynomial (Fin n) ℂ) :
    gaussExp S (C c * P) = c * gaussExp S P := by
  classical
  rw [gaussExp_eq_sum S (C c * P) P.support (fun e he => by
      rw [MvPolynomial.mem_support_iff, coeff_C_mul] at he
      exact MvPolynomial.mem_support_iff.2 fun h => he (by rw [h, mul_zero])),
    gaussExp_eq_sum S P P.support subset_rfl, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [coeff_C_mul]; ring

theorem gaussExp_sum (S : Matrix (Fin n) (Fin n) ℝ) {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℂ) :
    gaussExp S (∑ i ∈ s, f i) = ∑ i ∈ s, gaussExp S (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussExp_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, gaussExp_add, ih]

theorem gaussExp_monomial (S : Matrix (Fin n) (Fin n) ℝ) (e : Fin n →₀ ℕ) (c : ℂ) :
    gaussExp S (monomial e c) = c * wick S (flat e) := by
  classical
  rw [gaussExp_eq_sum S _ {e} (support_monomial_subset), sum_singleton, coeff_monomial, if_pos rfl]
  rfl

/-! ### Permutation invariance of `wick` -/

theorem wick_perm {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {l l' : List (Fin n)} (h : l.Perm l') :
    wick S l = wick S l' := by
  have hQ : (S⁻¹).PosDef := hS.inv
  have hinv : (S⁻¹)⁻¹ = S := Matrix.nonsing_inv_nonsing_inv S (isUnit_iff_ne_zero.2 hS.det_pos.ne')
  have h1 := isserlis hQ l
  have h2 := isserlis hQ l'
  rw [hinv] at h1 h2
  have hm : (fun x => mono l x * gw S⁻¹ x) = fun x => mono l' x * gw S⁻¹ x := by
    funext x; unfold mono; rw [(h.map x).prod_eq]
  rw [hm, h2] at h1
  have hZ : ((∫ x, gw S⁻¹ x : ℝ) : ℂ) ≠ 0 := by
    rw [integral_gw hQ]
    have : 0 < (S⁻¹).det := hQ.det_pos
    exact_mod_cast (by positivity : (0 : ℝ) < (2 * Real.pi) ^ ((n : ℝ) / 2) * (S⁻¹).det ^ (-(1 : ℝ) / 2)).ne'
  exact (mul_right_cancel₀ hZ h1).symm

/-! ### The list `flat e` -/

theorem count_flat (e : Fin n →₀ ℕ) (k : Fin n) : (flat e).count k = e k := by
  classical
  unfold flat
  rw [List.count_flatMap]
  have h : (List.map (List.count k ∘ fun j => List.replicate (e j) j) (Finset.univ : Finset (Fin n)).toList).sum =
      ∑ j, List.count k (List.replicate (e j) j) := by
    rw [← Finset.sum_map_toList]; rfl
  rw [h]
  simp [List.count_replicate]

theorem flat_add_single (e : Fin n →₀ ℕ) (i : Fin n) : (flat (e + Finsupp.single i 1)).Perm (i :: flat e) := by
  classical
  rw [List.perm_iff_count]
  intro k
  rw [count_flat, List.count_cons, count_flat, Finsupp.add_apply, Finsupp.single_apply]
  by_cases h : i = k
  · subst h; simp
  · simp [h, Ne.symm h]

theorem flat_erase (e : Fin n →₀ ℕ) (k : Fin n) : ((flat e).erase k).Perm (flat (e - Finsupp.single k 1)) := by
  classical
  rw [List.perm_iff_count]
  intro a
  rw [List.count_erase, count_flat, count_flat, Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases h : k = a
  · subst h; simp
  · simp [h, Ne.symm h]

theorem perm_get_eraseIdx {α : Type*} (l : List α) (p : Fin l.length) : l.Perm (l.get p :: l.eraseIdx p) := by
  rw [List.eraseIdx_eq_take_drop_succ]
  have e : l = List.take p l ++ l.get p :: List.drop (p + 1) l := by
    simp
  conv_lhs => rw [e]
  exact List.perm_middle

/-- Sums over positions of a list, grouped by value. -/
theorem sum_get_eraseIdx {α : Type*} [DecidableEq α] (l : List α) (G : α → List α → ℂ)
    (hG : ∀ a l₁ l₂, l₁.Perm l₂ → G a l₁ = G a l₂) :
    ∑ p : Fin l.length, G (l.get p) (l.eraseIdx p) = ∑ k ∈ l.toFinset, (l.count k : ℂ) * G k (l.erase k) := by
  have h1 : ∀ p : Fin l.length, G (l.get p) (l.eraseIdx p) = G (l.get p) (l.erase (l.get p)) := fun p => by
    apply hG
    have ha := perm_get_eraseIdx l p
    have hb := List.perm_cons_erase (List.get_mem l p)
    exact List.Perm.cons_inv (ha.symm.trans hb)
  simp_rw [h1]
  have h2 : ∑ p : Fin l.length, G (l.get p) (l.erase (l.get p)) = (l.map fun k => G k (l.erase k)).sum := by
    rw [← List.sum_ofFn]; congr 1; simp only [List.get_eq_getElem]; exact List.ofFn_getElem_eq_map l (fun k => G k (l.erase k))
  rw [h2, Finset.sum_list_map_count]
  simp [nsmul_eq_mul]

/-! ### The algebraic Stein identity -/

theorem gaussExp_X_mul_monomial {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (i : Fin n) (e : Fin n →₀ ℕ)
    (c : ℂ) : gaussExp S (X i * monomial e c) = ∑ k, (S i k : ℂ) * gaussExp S (pderiv k (monomial e c)) := by
  classical
  have hX : X i * monomial e c = monomial (e + Finsupp.single i 1) c := by
    rw [X, monomial_mul_monomial, one_mul, add_comm]
  rw [hX, gaussExp_monomial, wick_perm hS (flat_add_single e i), wick_cons]
  rw [sum_get_eraseIdx (flat e) (fun k l' => (S i k : ℂ) * wick S l')
    (fun a l₁ l₂ h => by rw [wick_perm hS h])]
  simp_rw [pderiv_monomial, gaussExp_monomial]
  rw [mul_sum]
  have hsub : (flat e).toFinset ⊆ univ := subset_univ _
  rw [← sum_subset hsub (fun k _ hk => by
    rw [List.mem_toFinset, ← List.count_pos_iff, count_flat] at hk
    have : e k = 0 := by omega
    simp [this])]
  refine sum_congr rfl fun k _ => ?_
  rw [count_flat, wick_perm hS (flat_erase e k)]
  ring

theorem stein_alg {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (i : Fin n) (P : MvPolynomial (Fin n) ℂ) :
    gaussExp S (X i * P) = ∑ k, (S i k : ℂ) * gaussExp S (pderiv k P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial e c => exact gaussExp_X_mul_monomial hS i e c
  | add p q hp hq =>
    rw [mul_add, gaussExp_add, hp, hq, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [map_add, gaussExp_add, mul_add]

/-! ### Linear forms -/

/-- The linear form `Σ_j a_j X_j`. -/
noncomputable def linF (a : Fin n → ℂ) : MvPolynomial (Fin n) ℂ := ∑ j, C (a j) * X j

/-- The covariance `Σ_{j,k} a_j S_jk b_k` of two linear forms. -/
noncomputable def covL (S : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℂ) : ℂ := ∑ j, ∑ k, a j * (S j k : ℂ) * b k

theorem pderiv_linF (a : Fin n → ℂ) (k : Fin n) : pderiv k (linF a) = C (a k) := by
  classical
  unfold linF
  rw [map_sum]
  simp_rw [Derivation.leibniz, pderiv_C, pderiv_X]
  simp [Pi.single_apply, smul_eq_mul]

theorem gaussExp_one (S : Matrix (Fin n) (Fin n) ℝ) : gaussExp S 1 = 1 := by
  have h : (1 : MvPolynomial (Fin n) ℂ) = monomial 0 1 := rfl
  rw [h, gaussExp_monomial, one_mul]
  have : flat (0 : Fin n →₀ ℕ) = [] := by
    unfold flat; simp
  rw [this, wick]

theorem stein_linF {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (a : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ) :
    gaussExp S (linF a * P) = ∑ k, (∑ j, a j * (S j k : ℂ)) * gaussExp S (pderiv k P) := by
  unfold linF
  rw [sum_mul, gaussExp_sum]
  simp_rw [mul_assoc, gaussExp_C_mul, stein_alg hS, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

/-- Leibniz's rule for a product over a finset. -/
theorem pderiv_prod {ι : Type*} [DecidableEq ι] (k : Fin n) (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℂ) :
    pderiv k (∏ i ∈ s, f i) = ∑ i ∈ s, pderiv k (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, Derivation.leibniz, ih, sum_insert ha, erase_insert ha, smul_eq_mul, smul_eq_mul, mul_sum]
    rw [add_comm]
    congr 1
    · ring
    · refine sum_congr rfl fun i hi => ?_
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      rw [erase_insert_of_ne hia.symm, prod_insert (fun h => ha (mem_of_mem_erase h))]
      ring

/-- **Wick's recursion for linear forms**: `E[L₀ Π_{y ∈ Z} L_y] = Σ_{y ∈ Z} Cov(L₀, L_y) E[Π_{Z − y} L]`. -/
theorem gaussExp_linF_mul_prod {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {ι : Type*} [DecidableEq ι]
    (a : Fin n → ℂ) (b : ι → Fin n → ℂ) (Z : Finset ι) :
    gaussExp S (linF a * ∏ y ∈ Z, linF (b y)) =
      ∑ y ∈ Z, covL S a (b y) * gaussExp S (∏ z ∈ Z.erase y, linF (b z)) := by
  rw [stein_linF hS]
  simp_rw [pderiv_prod, pderiv_linF, gaussExp_sum, gaussExp_C_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  unfold covL
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

end CumAux

end RegularSampling.IM
