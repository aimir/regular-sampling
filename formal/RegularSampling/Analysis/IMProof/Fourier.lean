/-
  [IM] §1.2 (outline of the method): the Cauchy/Fourier representation
  `N(G, y) = (2π)^{−m} M(G, y, β) ∫_{[−π,π]^m} F_β(θ) dθ`, with
  `F_β(θ) = Π_{jk∈G} (1 + λ_jk (e^{i(θ_j+θ_k)} − 1)) · e^{−i Σ_j y_j θ_j}`.
  Proof: expand `Π_{jk∈G}(1 + e^{β_j+β_k+i(θ_j+θ_k)})` over edge subsets `S`; the box integral of `e^{i Σ_j (deg_S j − y_j) θ_j}`
  is `(2π)^m [deg_S = y]`, and edge subsets with degrees `y` are the `y`-factors of `G`.
-/
import RegularSampling.Analysis.BetaModel

namespace RegularSampling.IM

open Finset MeasureTheory

namespace FourierAux

variable {m : ℕ}

/-- The edges of `G`, as ordered pairs `p.1 < p.2`. -/
def edges (G : Host m) : Finset (Fin m × Fin m) := univ.filter fun p => p.1 < p.2 ∧ G.adj p.1 p.2 = true

/-- The box `[−π, π]^m`. -/
noncomputable def box : Set (Fin m → ℝ) := Set.univ.pi fun _ => Set.Icc (-Real.pi) Real.pi

/-! ### One-dimensional and box integrals of characters -/

theorem integral_char (k : ℤ) :
    ∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp (Complex.I * k * t) = if k = 0 then 2 * Real.pi else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with hk
  · subst hk; simp; ring
  · have hc : Complex.I * k ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk)
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (Complex.I * k * Real.pi) = Complex.exp (Complex.I * k * (-Real.pi : ℝ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨k, ?_⟩
      push_cast; ring
    rw [h1, sub_self, zero_div]; simp

theorem integral_box_prod (g : Fin m → ℝ → ℂ) :
    ∫ θ in box, ∏ j, g j (θ j) = ∏ j, ∫ t in Set.Icc (-Real.pi) Real.pi, g j t := by
  unfold box
  rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (fun j t => g j t)

theorem integral_box_char (k : Fin m → ℤ) :
    ∫ θ in box, Complex.exp (Complex.I * ∑ j, (k j : ℂ) * θ j) = if k = 0 then (2 * Real.pi : ℂ) ^ m else 0 := by
  have h : ∀ θ : Fin m → ℝ, Complex.exp (Complex.I * ∑ j, (k j : ℂ) * θ j) =
      ∏ j, Complex.exp (Complex.I * k j * θ j) := by
    intro θ; rw [mul_sum, Complex.exp_sum]; exact prod_congr rfl fun j _ => by ring_nf
  simp_rw [h]
  rw [integral_box_prod (fun j t => Complex.exp (Complex.I * k j * t))]
  simp_rw [integral_char]
  split_ifs with hk
  · subst hk; simp
  · obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by by_contra h'; push_neg at h'; exact hk (funext h')
    exact prod_eq_zero (mem_univ j) (by simp [hj])

/-! ### Edge subsets -/

/-- The degree of `j` in a set `S` of (ordered) edges. -/
def deg (S : Finset (Fin m × Fin m)) (j : Fin m) : ℕ := (S.filter fun p => p.1 = j ∨ p.2 = j).card

theorem sum_pairs (S : Finset (Fin m × Fin m)) (hS : ∀ p ∈ S, p.1 ≠ p.2) (f : Fin m → ℂ) :
    ∑ p ∈ S, (f p.1 + f p.2) = ∑ j, (deg S j : ℂ) * f j := by
  have h : ∀ p ∈ S, f p.1 + f p.2 = ∑ j, (if p.1 = j ∨ p.2 = j then f j else 0) := by
    intro p hp
    rw [sum_ite, sum_const_zero, add_zero]
    have : (univ.filter fun j => p.1 = j ∨ p.2 = j) = {p.1, p.2} := by ext j; simp [eq_comm]
    rw [this, sum_pair (hS p hp)]
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  unfold deg
  rw [← sum_filter, sum_const, nsmul_eq_mul]

/-- The adjacency matrix of an edge set. -/
def adjOf (S : Finset (Fin m × Fin m)) (i j : Fin m) : Bool := decide ((i, j) ∈ S ∨ (j, i) ∈ S)

/-- The edge set of an adjacency matrix inside `G`. -/
def edgesOf (G : Host m) (A : Fin m → Fin m → Bool) : Finset (Fin m × Fin m) :=
  (edges G).filter fun p => A p.1 p.2 = true

theorem mem_edges {G : Host m} {p : Fin m × Fin m} : p ∈ edges G ↔ p.1 < p.2 ∧ G.adj p.1 p.2 = true := by
  simp [edges]

theorem edgesOf_adjOf {G : Host m} {S : Finset (Fin m × Fin m)} (hS : S ⊆ edges G) : edgesOf G (adjOf S) = S := by
  ext p
  simp only [edgesOf, adjOf, mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hp, h | h⟩
    · exact h
    · exact absurd (mem_edges.1 (hS h)).1 (not_lt.2 (mem_edges.1 hp).1.le)
  · intro h; exact ⟨hS h, Or.inl h⟩

theorem adjOf_edgesOf {G : Host m} {A : Fin m → Fin m → Bool} (hs : ∀ j k, A j k = A k j)
    (hsub : ∀ j k, A j k = true → G.adj j k = true) : adjOf (edgesOf G A) = A := by
  funext i j
  simp only [adjOf, edgesOf, mem_filter, mem_edges]
  rcases lt_trichotomy i j with h | h | h
  · have h' : ¬ j < i := not_lt.2 h.le
    cases hA : A i j
    · simp [h', hA, hs j i]
    · simp [h, hA, hsub i j hA]
  · subst h
    cases hA : A i i
    · simp [hA]
    · have := hsub i i hA; rw [G.loopless] at this; exact absurd this Bool.false_ne_true
  · have h' : ¬ i < j := not_lt.2 h.le
    cases hA : A i j
    · simp [h', hA, hs j i]
    · have hA' : A j i = true := by rw [hs]; exact hA
      simp [h, hA', hsub j i hA']

theorem row_card {G : Host m} {S : Finset (Fin m × Fin m)} (hS : S ⊆ edges G) (i : Fin m) :
    (univ.filter fun k => adjOf S i k = true).card = deg S i := by
  unfold deg
  refine card_bij (fun k _ => if i < k then (i, k) else (k, i)) ?_ ?_ ?_
  · intro k hk
    simp only [mem_filter, mem_univ, true_and, adjOf, decide_eq_true_eq] at hk
    rcases hk with h | h
    · have hlt := (mem_edges.1 (hS h)).1
      simp only [hlt, ↓reduceIte, mem_filter, true_or, and_true]; exact h
    · have hlt := (mem_edges.1 (hS h)).1
      simp only [not_lt.2 hlt.le, ↓reduceIte, mem_filter, or_true, and_true]; exact h
  · intro k₁ _ k₂ _ he
    by_cases h1 : i < k₁ <;> by_cases h2 : i < k₂ <;> simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at he
    · exact he.2
    · exfalso; rw [he.2] at h1; exact lt_irrefl _ h1
    · exfalso; rw [← he.2] at h2; exact lt_irrefl _ h2
    · exact he.1
  · intro p hp
    obtain ⟨hpS, hpi⟩ := mem_filter.1 hp
    have hlt := (mem_edges.1 (hS hpS)).1
    rcases hpi with h | h
    · refine ⟨p.2, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and, adjOf, decide_eq_true_eq]; left; rw [← h]; exact hpS
      · rw [← h]; simp [hlt]
    · refine ⟨p.1, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and, adjOf, decide_eq_true_eq]; right; rw [← h]; exact hpS
      · rw [← h]; simp [not_lt.2 hlt.le]

open Classical in
/-- Edge subsets of `G` with degrees `y` are the `y`-factors of `G`. -/
theorem card_edgeSubsets (G : Host m) (y : Fin m → ℕ) :
    ((edges G).powerset.filter fun S => ∀ j, deg S j = y j).card = count G y := by
  unfold count
  refine card_nbij' adjOf (edgesOf G) ?_ ?_ ?_ ?_
  · intro S hS
    rw [mem_coe, mem_filter, mem_powerset] at hS
    obtain ⟨hSE, hdeg⟩ := hS
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, fun i j => by simp [adjOf, or_comm], fun i j hij => ?_, fun i => ?_⟩
    · simp only [adjOf, decide_eq_true_eq] at hij
      rcases hij with h | h
      · exact (mem_edges.1 (hSE h)).2
      · rw [G.symm]; exact (mem_edges.1 (hSE h)).2
    · rw [row_card hSE, hdeg i]
  · intro A hA
    rw [mem_coe, mem_filter] at hA
    obtain ⟨-, hs, hsub, hdeg⟩ := hA
    rw [mem_coe, mem_filter, mem_powerset]
    refine ⟨filter_subset _ _, fun i => ?_⟩
    rw [← row_card (S := edgesOf G A) (filter_subset _ _), adjOf_edgesOf hs hsub, hdeg i]
  · intro S hS
    rw [mem_coe, mem_filter, mem_powerset] at hS
    exact edgesOf_adjOf hS.1
  · intro A hA
    rw [mem_coe, mem_filter] at hA
    exact adjOf_edgesOf hA.2.1 hA.2.2.1

/-! ### The representation -/

/-- `F_β(θ) = Π_{jk∈G} (1 + λ_jk (e^{i(θ_j+θ_k)} − 1)) e^{−i Σ_j y_j θ_j}`. -/
noncomputable def Fbeta (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (θ : Fin m → ℝ) : ℂ :=
  (∏ p ∈ edges G, (1 + (lam β p.1 p.2 : ℂ) * (Complex.exp (Complex.I * (θ p.1 + θ p.2)) - 1))) *
    Complex.exp (-(Complex.I * ∑ j, (y j : ℂ) * θ j))

theorem factor_edge (s φ : ℝ) :
    ((1 + Real.exp s : ℝ) : ℂ) * (1 + (logistic s : ℂ) * (Complex.exp (Complex.I * φ) - 1)) =
      1 + Complex.exp (s + Complex.I * φ) := by
  unfold logistic
  have h : (1 + Real.exp s) ≠ 0 := by positivity
  push_cast
  rw [Complex.exp_add]
  have h' : (1 + Complex.exp s) ≠ 0 := by exact_mod_cast h
  field_simp
  ring

theorem bigM_mul_Fbeta (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (θ : Fin m → ℝ) :
    (bigM G y β : ℂ) * Fbeta G y β θ =
      ∑ S ∈ (edges G).powerset, Complex.exp (∑ j, ((deg S j : ℂ) - y j) * β j) *
        Complex.exp (Complex.I * ∑ j, (((deg S j : ℤ) - y j : ℤ) : ℂ) * θ j) := by
  have hE : ∀ p ∈ edges G, p.1 ≠ p.2 := fun p hp => ne_of_lt (mem_edges.1 hp).1
  unfold bigM Fbeta
  push_cast
  have h1 : (∏ p ∈ edges G, ((1 + Real.exp (β p.1 + β p.2) : ℝ) : ℂ)) *
      ∏ p ∈ edges G, (1 + (lam β p.1 p.2 : ℂ) * (Complex.exp (Complex.I * (θ p.1 + θ p.2)) - 1)) =
      ∏ p ∈ edges G, (1 + Complex.exp ((β p.1 + β p.2 : ℝ) + Complex.I * (θ p.1 + θ p.2 : ℝ))) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    have := factor_edge (β p.1 + β p.2) (θ p.1 + θ p.2)
    unfold lam
    push_cast at this ⊢
    exact this
  have h1' : (∏ p ∈ edges G, (1 + Complex.exp (↑(β p.1) + ↑(β p.2)))) *
      ∏ p ∈ edges G, (1 + (lam β p.1 p.2 : ℂ) * (Complex.exp (Complex.I * (↑(θ p.1) + ↑(θ p.2))) - 1)) =
      ∏ p ∈ edges G, (1 + Complex.exp ((β p.1 + β p.2 : ℝ) + Complex.I * (θ p.1 + θ p.2 : ℝ))) := by
    rw [← h1]; push_cast; rfl
  calc (∏ p ∈ edges G, (1 + Complex.exp (↑(β p.1) + ↑(β p.2)))) * Complex.exp (-∑ j, ↑(y j) * ↑(β j)) *
        ((∏ p ∈ edges G, (1 + (lam β p.1 p.2 : ℂ) * (Complex.exp (Complex.I * (↑(θ p.1) + ↑(θ p.2))) - 1))) *
          Complex.exp (-(Complex.I * ∑ j, ↑(y j) * ↑(θ j))))
      = Complex.exp (-∑ j, ↑(y j) * ↑(β j)) * Complex.exp (-(Complex.I * ∑ j, ↑(y j) * ↑(θ j))) *
          ∏ p ∈ edges G, (1 + Complex.exp ((β p.1 + β p.2 : ℝ) + Complex.I * (θ p.1 + θ p.2 : ℝ))) := by
        rw [← h1']; ring
    _ = _ := by
        rw [prod_one_add, mul_sum]
        refine sum_congr rfl fun S hS => ?_
        have hSE : ∀ p ∈ S, p.1 ≠ p.2 := fun p hp => hE p (mem_powerset.1 hS hp)
        rw [← Complex.exp_sum]
        have h2 : ∑ p ∈ S, ((β p.1 + β p.2 : ℝ) + Complex.I * (θ p.1 + θ p.2 : ℝ)) =
            ∑ p ∈ S, ((fun j => (β j : ℂ) + Complex.I * θ j) p.1 + (fun j => (β j : ℂ) + Complex.I * θ j) p.2) := by
          refine sum_congr rfl fun p _ => ?_; push_cast; ring
        rw [h2, sum_pairs S hSE (fun j => (β j : ℂ) + Complex.I * θ j), ← Complex.exp_add, ← Complex.exp_add,
          ← Complex.exp_add]
        congr 1
        rw [mul_sum, mul_sum, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib,
          ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        ring

theorem integrable_term (k : Fin m → ℤ) (c : ℂ) :
    IntegrableOn (fun θ : Fin m → ℝ => c * Complex.exp (Complex.I * ∑ j, (k j : ℂ) * θ j)) box := by
  refine ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc) ?_
  refine Continuous.continuousOn ?_
  fun_prop

/-- **The Cauchy/Fourier representation:** `∫_{[−π,π]^m} M(G, y, β) F_β(θ) dθ = (2π)^m N(G, y)`. -/
theorem integral_bigM_Fbeta (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) :
    ∫ θ in box, (bigM G y β : ℂ) * Fbeta G y β θ = (2 * Real.pi : ℂ) ^ m * count G y := by
  simp_rw [bigM_mul_Fbeta]
  rw [integral_finsetSum _ fun S _ => integrable_term _ _]
  simp_rw [integral_const_mul, integral_box_char]
  rw [← card_edgeSubsets, card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : ∀ j, deg S j = y j
  · have hk : (fun j => ((deg S j : ℤ) - y j : ℤ)) = 0 := by funext j; simp [h j]
    rw [if_pos hk, if_pos h]
    have : ∑ j, ((deg S j : ℂ) - y j) * β j = 0 := by
      refine sum_eq_zero fun j _ => ?_; rw [h j]; ring
    rw [this, Complex.exp_zero]; simp
  · have hk : (fun j => ((deg S j : ℤ) - y j : ℤ)) ≠ 0 := by
      intro h'; apply h; intro j
      have := congrFun h' j; simp only [Pi.zero_apply, sub_eq_zero] at this; exact_mod_cast this
    rw [if_neg hk, if_neg h]; simp

end FourierAux

end RegularSampling.IM
