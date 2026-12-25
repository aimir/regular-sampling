/-
  Certified numerics: the moments of `R` as a function of the covariance and the coefficients, and their
  perturbation bound.

  `momF S c ℓ₀ s = Σ_{tuples f} (Π_i c(f_i)) wickF S (slots of f)`, so `E[R^s] = momF (Q_w⁻¹) c` at a solution
  (`gaussExp_polyR_pow`). With edge covariances at most `K` (`covL_edge_le`), coefficients at most `Kc`, and
  perturbations `ε`, `εc`, the change is at most
  `|I|^s ((Kc + εc)^s D + s (Kc + εc)^{s−1} εc B)` with `B = (sℓ₀)! (K+1)^{sℓ₀}`, `D = B sℓ₀ ε` (`momF_pert`).
-/
import RegularSampling.Analysis.WickPert
import RegularSampling.Analysis.FpReal

namespace RegularSampling.IM

namespace CumAux

open Finset

variable {m : ℕ}

/-- The moment formula. -/
noncomputable def momF (S : Matrix (Fin m) (Fin m) ℝ) (c : ℕ × (Fin m × Fin m) → ℂ) (ℓ₀ s : ℕ) : ℂ :=
  ∑ f ∈ Fintype.piFinset (fun _ : Fin s => termIdx m ℓ₀), (∏ i, c (f i)) * wickF S (bOf ℓ₀ s f) (slotsOf ℓ₀ s f)

theorem covL_edge (S : Matrix (Fin m) (Fin m) ℝ) (p q : Fin m × Fin m) :
    covL S (edgeF p) (edgeF q) = ∑ j, ∑ k, edgeF p j * (S j k : ℂ) * edgeF q k := rfl

/-- Edge covariances are bounded by `4 max |S|`. -/
theorem covL_edge_le (S : Matrix (Fin m) (Fin m) ℝ) (K : ℝ) (hK : ∀ j k, |S j k| ≤ K) (p q : Fin m × Fin m) :
    ‖covL S (edgeF p) (edgeF q)‖ ≤ 4 * K := by
  classical
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK p.1 p.1)
  unfold covL
  -- the sum has at most 4 nonzero terms, each of modulus at most `K`
  have hrow : ∀ j, ‖∑ k, edgeF p j * (S j k : ℂ) * edgeF q k‖ ≤ ‖edgeF p j‖ * (2 * K) := by
    intro j
    have : ∑ k, edgeF p j * (S j k : ℂ) * edgeF q k = edgeF p j * ∑ k, (S j k : ℂ) * edgeF q k := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    rw [this, norm_mul]
    gcongr
    calc ‖∑ k, (S j k : ℂ) * edgeF q k‖ ≤ ∑ k, ‖(S j k : ℂ) * edgeF q k‖ := norm_sum_le _ _
      _ = ∑ k ∈ univ.filter (fun k => k = q.1 ∨ k = q.2), ‖(S j k : ℂ) * edgeF q k‖ := by
          rw [sum_filter_of_ne]; intro k _ hk; by_contra h; apply hk; unfold edgeF; rw [if_neg h, mul_zero, norm_zero]
      _ ≤ ∑ k ∈ univ.filter (fun k => k = q.1 ∨ k = q.2), K := sum_le_sum fun k _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have he : ‖edgeF q k‖ ≤ 1 := by unfold edgeF; split_ifs <;> simp
          nlinarith [hK j k, abs_nonneg (S j k), norm_nonneg (edgeF q k)]
      _ ≤ 2 * K := by
          rw [sum_const, nsmul_eq_mul]
          have : (univ.filter (fun k : Fin m => k = q.1 ∨ k = q.2)).card ≤ 2 := by
            refine (card_le_card (show univ.filter (fun k : Fin m => k = q.1 ∨ k = q.2) ⊆ {q.1, q.2} from
              fun k hk => by simp at hk; simp [hk])).trans (card_insert_le _ _)
          have : ((univ.filter (fun k : Fin m => k = q.1 ∨ k = q.2)).card : ℝ) ≤ 2 := by exact_mod_cast this
          nlinarith
  calc ‖∑ j, ∑ k, edgeF p j * (S j k : ℂ) * edgeF q k‖ ≤ ∑ j, ‖∑ k, edgeF p j * (S j k : ℂ) * edgeF q k‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j, ‖edgeF p j‖ * (2 * K) := sum_le_sum fun j _ => hrow j
    _ = ∑ j ∈ univ.filter (fun j => j = p.1 ∨ j = p.2), ‖edgeF p j‖ * (2 * K) := by
        rw [sum_filter_of_ne]; intro j _ hj; by_contra h; apply hj; unfold edgeF; rw [if_neg h, norm_zero, zero_mul]
    _ ≤ ∑ j ∈ univ.filter (fun j => j = p.1 ∨ j = p.2), 1 * (2 * K) := sum_le_sum fun j _ => by
        gcongr; unfold edgeF; split_ifs <;> simp
    _ ≤ 4 * K := by
        rw [sum_const, nsmul_eq_mul]
        have : (univ.filter (fun j : Fin m => j = p.1 ∨ j = p.2)).card ≤ 2 := by
          refine (card_le_card (show univ.filter (fun j : Fin m => j = p.1 ∨ j = p.2) ⊆ {p.1, p.2} from
            fun j hj => by simp at hj; simp [hj])).trans (card_insert_le _ _)
        have : ((univ.filter (fun j : Fin m => j = p.1 ∨ j = p.2)).card : ℝ) ≤ 2 := by exact_mod_cast this
        nlinarith

theorem covL_sub (S S' : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m → ℂ) :
    covL S a b - covL S' a b = covL (S - S') a b := by
  unfold covL
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [Matrix.sub_apply]; push_cast; ring

theorem bOf_edge (ℓ₀ s : ℕ) (f : Fin s → ℕ × (Fin m × Fin m)) (z : ℕ) :
    ∃ p : Option (Fin m × Fin m), bOf ℓ₀ s f z = p.elim 0 edgeF := by
  unfold bOf
  split_ifs
  · exact ⟨some _, rfl⟩
  · exact ⟨none, rfl⟩

theorem covL_bOf_le (S : Matrix (Fin m) (Fin m) ℝ) (K : ℝ) (hK0' : 0 ≤ K) (hK : ∀ j k, |S j k| ≤ K)
    (ℓ₀ s : ℕ) (f : Fin s → ℕ × (Fin m × Fin m)) (x y : ℕ) :
    ‖covL S (bOf ℓ₀ s f x) (bOf ℓ₀ s f y)‖ ≤ 4 * K := by
  have hK0 : 0 ≤ 4 * K := by linarith
  obtain ⟨p, hp⟩ := bOf_edge ℓ₀ s f x
  obtain ⟨q, hq⟩ := bOf_edge ℓ₀ s f y
  rw [hp, hq]
  rcases p with _ | p <;> rcases q with _ | q
  · simp [covL]; exact hK0'
  · simp [covL]; exact hK0'
  · simp [covL]; exact hK0'
  · exact covL_edge_le S K hK p q

theorem norm_prod_le' {s : ℕ} (a : Fin s → ℂ) (K : ℝ) (ha : ∀ i, ‖a i‖ ≤ K) : ‖∏ i, a i‖ ≤ K ^ s := by
  rw [norm_prod]
  calc ∏ i, ‖a i‖ ≤ ∏ _i : Fin s, K := Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ha i)
    _ = K ^ s := by simp

/-- Telescoping bound for products. -/
theorem norm_prod_sub_le {s : ℕ} (a b : Fin s → ℂ) (K ε : ℝ) (hK : 0 ≤ K)
    (ha : ∀ i, ‖a i‖ ≤ K) (hb : ∀ i, ‖b i‖ ≤ K) (hd : ∀ i, ‖a i - b i‖ ≤ ε) :
    ‖∏ i, a i - ∏ i, b i‖ ≤ s * K ^ (s - 1) * ε := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have e : a 0 * ∏ i : Fin s, a i.succ - b 0 * ∏ i : Fin s, b i.succ =
        (a 0 - b 0) * ∏ i : Fin s, a i.succ + b 0 * (∏ i : Fin s, a i.succ - ∏ i : Fin s, b i.succ) := by ring
    rw [e]
    have hε : 0 ≤ ε := (norm_nonneg _).trans (hd 0)
    have h1 : ‖∏ i : Fin s, a i.succ‖ ≤ K ^ s := norm_prod_le' _ K fun i => ha _
    have h2 := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha _) (fun i => hb _) (fun i => hd _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc ‖a 0 - b 0‖ * ‖∏ i : Fin s, a i.succ‖ + ‖b 0‖ * ‖∏ i : Fin s, a i.succ - ∏ i : Fin s, b i.succ‖
        ≤ ε * K ^ s + K * (s * K ^ (s - 1) * ε) := by
          gcongr
          · exact hd 0
          · exact hb 0
      _ = ((s + 1 : ℕ) : ℝ) * K ^ (s + 1 - 1) * ε := by
          rcases s with _ | s
          · simp
          · simp only [Nat.add_sub_cancel]; push_cast; rw [pow_succ]; ring


/-- **Perturbation of the moment formula.** -/
theorem momF_pert (S S' : Matrix (Fin m) (Fin m) ℝ) (c c' : ℕ × (Fin m × Fin m) → ℂ) (ℓ₀ s : ℕ)
    (K ε Kc εc : ℝ) (hK0 : 0 ≤ K) (hε : 0 ≤ ε) (hKc : 0 ≤ Kc) (hεc : 0 ≤ εc)
    (hS : ∀ j k, |S j k| ≤ K) (hS' : ∀ j k, |S' j k| ≤ K) (hd : ∀ j k, |S j k - S' j k| ≤ ε)
    (hc : ∀ t, ‖c t‖ ≤ Kc) (hc' : ∀ t, ‖c' t‖ ≤ Kc) (hdc : ∀ t, ‖c t - c' t‖ ≤ εc) :
    ‖momF S c ℓ₀ s - momF S' c' ℓ₀ s‖ ≤ ((termIdx m ℓ₀).card : ℝ) ^ s *
      (Kc ^ s * ((s * ℓ₀).factorial * (s * ℓ₀ : ℕ) * (4 * K + 1) ^ (s * ℓ₀) * (4 * ε)) +
        s * Kc ^ (s - 1) * εc * ((s * ℓ₀).factorial * (4 * K + 1) ^ (s * ℓ₀))) := by
  classical
  unfold momF
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hcard : ((Fintype.piFinset (fun _ : Fin s => termIdx m ℓ₀)).card : ℝ) = ((termIdx m ℓ₀).card : ℝ) ^ s := by
    rw [Fintype.card_piFinset]; simp
  rw [← hcard, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun f hf => ?_
  have hle : ∀ i, (f i).1 ≤ ℓ₀ := fun i =>
    (mem_Icc.1 (mem_product.1 (Fintype.mem_piFinset.1 hf i)).1).2
  set Z := slotsOf ℓ₀ s f
  have hZ : Z.card ≤ s * ℓ₀ := by
    rw [card_slotsOf ℓ₀ s f hle]
    calc ∑ i, (f i).1 ≤ ∑ _i : Fin s, ℓ₀ := sum_le_sum fun i _ => hle i
      _ = s * ℓ₀ := by simp
  have hK1 : 1 ≤ 4 * K + 1 := by linarith
  have hcovS := covL_bOf_le S K hK0 hS ℓ₀ s f
  have hcovS' := covL_bOf_le S' K hK0 hS' ℓ₀ s f
  have hcovd : ∀ x y, ‖covL S (bOf ℓ₀ s f x) (bOf ℓ₀ s f y) - covL S' (bOf ℓ₀ s f x) (bOf ℓ₀ s f y)‖ ≤ 4 * ε :=
    fun x y => by rw [covL_sub]; exact covL_bOf_le (S - S') ε hε (fun j k => by simpa using hd j k) ℓ₀ s f x y
  have hW := wickF_bound S (bOf ℓ₀ s f) (4 * K) (by linarith) hcovS Z
  have hWd := wickF_pert S S' (bOf ℓ₀ s f) (4 * K) (4 * ε) (by linarith) (by linarith) hcovS hcovS' hcovd Z
  have hWb : ‖wickF S (bOf ℓ₀ s f) Z‖ ≤ (s * ℓ₀).factorial * (4 * K + 1) ^ (s * ℓ₀) := by
    refine hW.trans ?_
    gcongr
  have hWdb : ‖wickF S (bOf ℓ₀ s f) Z - wickF S' (bOf ℓ₀ s f) Z‖ ≤
      (s * ℓ₀).factorial * (s * ℓ₀ : ℕ) * (4 * K + 1) ^ (s * ℓ₀) * (4 * ε) := by
    refine hWd.trans ?_
    gcongr
  have e : (∏ i, c (f i)) * wickF S (bOf ℓ₀ s f) Z - (∏ i, c' (f i)) * wickF S' (bOf ℓ₀ s f) Z =
      (∏ i, c' (f i)) * (wickF S (bOf ℓ₀ s f) Z - wickF S' (bOf ℓ₀ s f) Z) +
        (∏ i, c (f i) - ∏ i, c' (f i)) * wickF S (bOf ℓ₀ s f) Z := by ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact mul_le_mul (norm_prod_le' _ Kc fun i => hc' _) hWdb (norm_nonneg _) (by positivity)
  · rw [norm_mul]
    exact mul_le_mul (norm_prod_sub_le _ _ Kc εc hKc (fun i => hc _) (fun i => hc' _) fun i => hdc _) hWb
      (norm_nonneg _) (by positivity)

end CumAux

end RegularSampling.IM
