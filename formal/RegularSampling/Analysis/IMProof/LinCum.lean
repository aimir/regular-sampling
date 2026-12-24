/-
  [IM] layer L4, generalized for Corollary `Ibound` (IBOUND_PLAN.md): polynomials in arbitrary linear forms
  `b_p · X` (`p ∈ Fin n × Fin n`), with the coefficient layout of `pairPoly`. The bound of [IM] Theorem `maxcumcor`
  only needs `|Cov(b_p · X, b_q · X)| ≤ A gK(p, q)`.
-/
import RegularSampling.Analysis.IMProof.Cumulants

namespace RegularSampling.IM

namespace CumAux

open Finset MvPolynomial

/-- `Σ_{ℓ, p} c_ℓ(p) (b_p · X)^ℓ` with `pairPoly`'s coefficient layout (`coefW`). -/
noncomputable def linPoly {n : ℕ} (b : Fin n × Fin n → Fin n → ℂ) (ℓhat : ℕ) (c : ℕ → Fin n → Fin n → ℂ) :
    MvPolynomial (Fin n) ℂ :=
  ∑ t : Fin (max ℓhat 2 + 1) × (Fin n × Fin n), C (coefW ℓhat c t.1 t.2) * linF (b t.2) ^ (t.1 : ℕ)

theorem pairPoly_eq_linPoly {n : ℕ} (τ : ℝ) (ℓhat : ℕ) (c : ℕ → Fin n → Fin n → ℂ) :
    pairPoly τ ℓhat c = linPoly (bvec τ) ℓhat c := by
  rw [pairPoly_eq_sum, linPoly]
  refine sum_congr rfl fun t _ => ?_
  rw [Yv_eq_linF]

theorem monomial_eq_prod_lin {n r L : ℕ} (b : Fin n × Fin n → Fin n → ℂ) (α : Fin r → Fin L × (Fin n × Fin n)) (i : Fin r) :
    linF (b (α i).2) ^ ((α i).1 : ℕ) =
      ∏ x ∈ (halfE fun j => (α j).1).filter (fun x => vlab x = i), linF (b (α (vlab x)).2) := by
  rw [fiber_halfE, prod_image (fun a _ b _ h => by simpa using h)]
  simp only [vlab, ofLex_toLex]
  rw [prod_const, Fin.card_filter_val_lt, min_eq_right (α i).1.isLt.le]


/-- **The expansion** ([IM] Theorem `maxcumcor`, step 1): `κ_r(pairPoly) = Σ_α (Π_i c_{α_i}) W_conn(α)`. -/
theorem kappaLin_expand {n r : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hr : 1 ≤ r)
    (b : Fin n × Fin n → Fin n → ℂ) (ℓhat : ℕ)
    (c : ℕ → Fin n → Fin n → ℂ) :
    kappaPoly S (linPoly b ℓhat c) r =
      ∑ α : Fin r → Fin (max ℓhat 2 + 1) × (Fin n × Fin n), (∏ i, coefW ℓhat c (α i).1 (α i).2) *
        ConnW (fun x y => covL S (b (α (vlab x)).2) (b (α (vlab y)).2)) (halfE fun i => (α i).1) vlab
          univ := by
  classical
  have h1 : kappaPoly S (linPoly b ℓhat c) r = jkML S (fun _ : Fin r => linPoly b ℓhat c) := by
    show _ = jk S (fun _ : Fin r => linPoly b ℓhat c) univ
    rw [jk_const, card_univ, Fintype.card_fin]; rfl
  rw [h1, show linPoly b ℓhat c = ∑ t : Fin (max ℓhat 2 + 1) × (Fin n × Fin n),
      C (coefW ℓhat c t.1 t.2) * linF (b t.2) ^ (t.1 : ℕ) from rfl, MultilinearMap.map_sum_finset, Fintype.piFinset_univ]
  refine sum_congr rfl fun α _ => ?_
  have h2 : (fun i => C (coefW ℓhat c (α i).1 (α i).2) * linF (b (α i).2) ^ ((α i).1 : ℕ)) =
      fun i => coefW ℓhat c (α i).1 (α i).2 • linF (b (α i).2) ^ ((α i).1 : ℕ) := by
    funext i; rw [smul_eq_C_mul]
  rw [h2, MultilinearMap.map_smul_univ, smul_eq_mul]
  simp only [RingHom.id_apply]
  congr 1
  show jk S (fun i => linF (b (α i).2) ^ ((α i).1 : ℕ)) univ = _
  have hne : (univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, mem_univ _⟩
  exact jk_eq_ConnW hS (halfE fun i => (α i).1) vlab (fun x => b (α (vlab x)).2) _ (monomial_eq_prod_lin b α) univ
    hne

/-- The bound for a fixed degree vector: the tree bound summed over the connected pairings. -/
theorem fixed_deg_bound_lin {n r' L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) {S : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n × Fin n → Fin n → ℂ} {A : ℝ} (hA : 0 ≤ A) (hcov : ∀ p q, ‖covL S (b p) (b q)‖ ≤ A * gK p q) (ℓv : Fin (r' + 1) → Fin L) (w : Fin (r' + 1) → Fin n × Fin n → ℝ)
    (hw : ∀ i p, 0 ≤ w i p) (ρ : Fin (r' + 1)) (Bρ : ℝ) (Bo : Fin (r' + 1) → ℝ)
    (hBρ : ∑ p, w ρ p ≤ Bρ) (hBo : ∀ i, i ≠ ρ → ∀ q, ∑ p, w i p * gK p q ≤ Bo i) :
    ∑ f : Fin (r' + 1) → Fin n × Fin n, (∏ i, w i (f i)) *
        ‖ConnW (fun x y => covL S (b (f (vlab x))) (b (f (vlab y)))) (halfE ℓv) vlab univ‖ ≤
      ((connPairs (halfE ℓv) vlab univ).card : ℝ) *
        (max 1 A ^ ((r' + 1) * L) * (Bρ * ∏ i, (if i = ρ then 1 else Bo i))) := by
  classical
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  have : Nonempty (Fin (r' + 1) ×ₗ Fin L) := ⟨toLex (0, ⟨0, hL⟩)⟩
  have hB0 : 0 ≤ Bρ * ∏ i, (if i = ρ then 1 else Bo i) := by
    refine mul_nonneg ((sum_nonneg fun p _ => hw ρ p).trans hBρ) (prod_nonneg fun i _ => ?_)
    split_ifs with h
    · exact zero_le_one
    · exact (sum_nonneg fun p _ => mul_nonneg (hw i p) (gK_nonneg p _)).trans
        (hBo i h (Classical.arbitrary _))
  calc _ ≤ ∑ f : Fin (r' + 1) → Fin n × Fin n, ∑ σ ∈ connPairs (halfE ℓv) vlab univ, (∏ i, w i (f i)) *
          ‖pw (fun x y => covL S (b (f (vlab x))) (b (f (vlab y)))) σ‖ := by
        refine sum_le_sum fun f _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (prod_nonneg fun i _ => hw i _)
    _ = ∑ σ ∈ connPairs (halfE ℓv) vlab univ, ∑ f : Fin (r' + 1) → Fin n × Fin n, (∏ i, w i (f i)) *
          ‖pw (fun x y => covL S (b (f (vlab x))) (b (f (vlab y)))) σ‖ := sum_comm
    _ ≤ ∑ σ ∈ connPairs (halfE ℓv) vlab univ,
          max 1 A ^ ((r' + 1) * L) * (Bρ * ∏ i, (if i = ρ then 1 else Bo i)) := by
        refine sum_le_sum fun σ hσ => ?_
        obtain ⟨hσp, hσc⟩ := mem_filter.1 hσ
        refine (conn_sum_bound (mem_pairings.1 hσp) hσc ρ (fun p q => covL S (b p) (b q)) gK A hA
          gK_nonneg (gK_le_one hn) gK_symm hcov w hw Bρ Bo hBρ hBo).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ hB0
        calc A ^ _ ≤ max 1 A ^ _ := pow_le_pow_left₀ hA (le_max_right _ _) _
          _ ≤ max 1 A ^ ((r' + 1) * L) := pow_le_pow_right₀ (le_max_left _ _) (by
              calc _ ≤ Fintype.card (Fin (r' + 1) ×ₗ Fin L) := card_le_univ _
                _ = (r' + 1) * L := by simp)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- **[IM] Theorem `maxcumcor` for arbitrary linear forms**: `|κ_r(Y)| = O(n^{r+1}) max_{ℓ⃗} C_{ℓ_1} ⋯ C_{ℓ_r}`, the maximum over `ℓ⃗ ∈ [1, ℓ̂]^r` with
even sum; the constant depends only on `r`, `ℓ̂` and the covariance constant `A`. -/
theorem maxcumcor_lin (r ℓhat : ℕ) (hr : 1 ≤ r) (A : ℝ) :
    ∃ K : ℝ, ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (b : Fin n × Fin n → Fin n → ℂ) (c : ℕ → Fin n → Fin n → ℂ)
      (Cb : ℕ → ℝ) (M : ℝ), 1 ≤ n → S.PosDef → 0 ≤ A → (∀ p q, ‖covL S (b p) (b q)‖ ≤ A * gK p q) →
        (∀ ℓ, 0 ≤ Cb ℓ) → CoefBounds ℓhat c Cb → ProdBound r (max ℓhat 2) Cb (fun _ => 1) M →
          ‖kappaPoly S (linPoly b ℓhat c) r‖ ≤ K * (n : ℝ) ^ (r + 1) * M := by
  classical
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  set L := max ℓhat 2 + 1 with hL
  refine ⟨(L : ℝ) ^ (r' + 1) * (((r' + 1) * L).factorial : ℝ) * max 1 A ^ ((r' + 1) * L) * (2 * 10 ^ r'), ?_⟩
  intro n S b c Cb M hn hS hA hcov hCb hc hM
  have hM0 : 0 ≤ M := by
    have h := hM (fun _ => 2) (fun _ => ⟨by norm_num, le_max_right _ _⟩)
      (even_iff_two_dvd.2 (dvd_sum fun _ _ => dvd_refl 2))
    exact (mul_nonneg (prod_nonneg fun _ _ => hCb 2) zero_le_one).trans h
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set X := max 1 A ^ ((r' + 1) * L) with hX
  have hX0 : 0 ≤ X := pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  set Fc := (((r' + 1) * L).factorial : ℝ) with hFc
  -- the bound for a fixed degree vector
  have hdeg : ∀ ℓv : Fin (r' + 1) → Fin L,
      ∑ f : Fin (r' + 1) → Fin n × Fin n, (∏ i, ‖coefW ℓhat c (ℓv i) (f i)‖) *
        ‖ConnW (fun x y => covL S (b (f (vlab x))) (b (f (vlab y)))) (halfE ℓv) vlab univ‖ ≤
      Fc * (X * (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * M)) := by
    intro ℓv
    refine (fixed_deg_bound_lin hn (by omega) hA hcov ℓv (fun i p => ‖coefW ℓhat c (ℓv i) p‖)
      (fun _ _ => norm_nonneg _) 0 _ (fun i => 10 * (n : ℝ) * Cval ℓhat Cb (ℓv i))
      (root_bound hn hCb hc (ℓv 0)) (fun i _ q => other_bound hn hCb hc (ℓv i) q)).trans ?_
    have e : 2 * (n : ℝ) ^ 2 * Cval ℓhat Cb (ℓv 0) *
        ∏ i, (if i = 0 then 1 else 10 * (n : ℝ) * Cval ℓhat Cb (ℓv i)) =
        2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * ∏ i, Cval ℓhat Cb (ℓv i) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun i => Cval ℓhat Cb (ℓv i))]
      simp only [if_pos rfl, if_true, Fin.succ_ne_zero, if_false, prod_mul_distrib, prod_const, card_univ,
        Fintype.card_fin]
      ring
    rw [e]
    have hP0 : 0 ≤ ∏ i, Cval ℓhat Cb (ℓv i) := prod_nonneg fun i _ => Cval_nonneg hCb _
    rcases (connPairs (halfE ℓv) vlab univ).eq_empty_or_nonempty with h0 | ⟨σ, hσ⟩
    · rw [h0, card_empty, Nat.cast_zero, zero_mul]
      positivity
    · have hP := prod_Cval_le hM0 hM ℓv (even_of_connPairs hσ)
      have hcard : ((connPairs (halfE ℓv) vlab univ).card : ℝ) ≤ Fc := by
        rw [hFc]; exact_mod_cast card_connPairs_le ℓv
      gcongr
  rw [kappaLin_expand hS (by omega) b ℓhat c]
  calc _ ≤ ∑ α : Fin (r' + 1) → Fin L × (Fin n × Fin n), (∏ i, ‖coefW ℓhat c (α i).1 (α i).2‖) *
          ‖ConnW (fun x y => covL S (b (α (vlab x)).2) (b (α (vlab y)).2)) (halfE fun i => (α i).1)
            vlab univ‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun α _ => ?_))
        rw [norm_mul, norm_prod]
    _ = ∑ ℓv : Fin (r' + 1) → Fin L, ∑ f : Fin (r' + 1) → Fin n × Fin n,
          (∏ i, ‖coefW ℓhat c (ℓv i) (f i)‖) *
          ‖ConnW (fun x y => covL S (b (f (vlab x))) (b (f (vlab y)))) (halfE ℓv) vlab univ‖ := by
        rw [← Fintype.sum_prod_type']
        exact (Equiv.sum_comp (Equiv.arrowProdEquivProdArrow _ _ _).symm _).symm
    _ ≤ ∑ _ℓv : Fin (r' + 1) → Fin L, Fc * (X * (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * M)) := sum_le_sum fun ℓv _ => hdeg ℓv
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring


/-- **[IM] Theorem `cumdiff`** for a common covariance, arbitrary linear forms (`μ = 0` there): if the coefficients of `Y` and `Ỹ` differ by
`Σ_j |Δc¹_jj| ≤ μ₁ n² C₁`, `Σ_j |Δc²_jj| ≤ μ₂ n² C₂` and `Σ_{j<k} |Δc^{(ℓ)}_jk| ≤ μ_ℓ n² C_ℓ` (`2 ≤ ℓ ≤ ℓ̂`), then
`|κ_r(Y) − κ_r(Ỹ)| = O(n^{r+1}) max_{ℓ⃗} C_{ℓ_1} ⋯ C_{ℓ_r} Σ_i μ_{ℓ_i}`. -/
theorem cumdiff_coef_lin (r ℓhat : ℕ) (hr : 1 ≤ r) (hℓ : 2 ≤ ℓhat) (A : ℝ) :
    ∃ K : ℝ, ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (b : Fin n × Fin n → Fin n → ℂ) (c c' : ℕ → Fin n → Fin n → ℂ)
      (Cb μ : ℕ → ℝ) (M : ℝ), 1 ≤ n → S.PosDef → 0 ≤ A → (∀ p q, ‖covL S (b p) (b q)‖ ≤ A * gK p q) →
        (∀ ℓ, 0 ≤ Cb ℓ) → (∀ ℓ, 0 ≤ μ ℓ) →
        CoefBounds ℓhat c Cb → CoefBounds ℓhat c' Cb →
        ∑ j, ‖c 1 j j - c' 1 j j‖ ≤ μ 1 * (n : ℝ) ^ 2 * Cb 1 →
        ∑ j, ‖c 2 j j - c' 2 j j‖ ≤ μ 2 * (n : ℝ) ^ 2 * Cb 2 →
        (∀ ℓ ∈ Icc 2 ℓhat, ∑ j, ∑ k ∈ univ.filter (j < ·), ‖c ℓ j k - c' ℓ j k‖ ≤ μ ℓ * (n : ℝ) ^ 2 * Cb ℓ) →
        ProdBound r (max ℓhat 2) Cb (fun ℓv => ∑ i, μ (ℓv i)) M →
          ‖kappaPoly S (linPoly b ℓhat c) r - kappaPoly S (linPoly b ℓhat c') r‖ ≤
            K * (n : ℝ) ^ (r + 1) * M := by
  classical
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  set L := max ℓhat 2 + 1 with hL
  refine ⟨(L : ℝ) ^ (r' + 1) * (((r' + 1) * L).factorial : ℝ) * max 1 A ^ ((r' + 1) * L) * (2 * 10 ^ r'), ?_⟩
  intro n S b c c' Cb μ M hn hS hA hcov hCb hμ hc hc' d1 d2 d3 hM
  have hM0 : 0 ≤ M := by
    have h := hM (fun _ => 2) (fun _ => ⟨by norm_num, le_max_right _ _⟩)
      (even_iff_two_dvd.2 (dvd_sum fun _ _ => dvd_refl 2))
    exact (mul_nonneg (prod_nonneg fun _ _ => hCb 2) (sum_nonneg fun _ _ => hμ _)).trans h
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set X := max 1 A ^ ((r' + 1) * L) with hX
  have hX0 : 0 ≤ X := pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  set Fc := (((r' + 1) * L).factorial : ℝ) with hFc
  set U : ℕ → Fin n × Fin n → ℝ := fun ℓ p => (if p.1 = p.2 then (n : ℝ) else 1) * Cval ℓhat Cb ℓ with hU
  have hU0 : ∀ ℓ p, 0 ≤ U ℓ p := fun ℓ p => mul_nonneg (by split_ifs <;> simp) (Cval_nonneg hCb ℓ)
  set Wt : Fin (r' + 1) → (Fin (r' + 1) → Fin L) → Fin (r' + 1) → Fin n × Fin n → ℝ := fun i₀ ℓv i p =>
    if i = i₀ then ‖coefW ℓhat c (ℓv i) p - coefW ℓhat c' (ℓv i) p‖ else U (ℓv i) p with hWt
  -- the bound for a fixed degree vector
  have hdeg : ∀ ℓv : Fin (r' + 1) → Fin L,
      ∑ f : Fin (r' + 1) → Fin n × Fin n, ∑ i₀, (∏ i, Wt i₀ ℓv i (f i)) *
        ‖ConnW (fun x y => covL S (b (f (vlab x))) (b (f (vlab y)))) (halfE ℓv) vlab univ‖ ≤
      Fc * (X * (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * M)) := by
    intro ℓv
    set N := ((connPairs (halfE ℓv) vlab univ).card : ℝ) with hN
    calc _ = ∑ i₀, ∑ f : Fin (r' + 1) → Fin n × Fin n, (∏ i, Wt i₀ ℓv i (f i)) *
          ‖ConnW (fun x y => covL S (b (f (vlab x))) (b (f (vlab y)))) (halfE ℓv) vlab univ‖ := sum_comm
      _ ≤ ∑ i₀, N * (X * (2 * μ (ℓv i₀) * (n : ℝ) ^ 2 * Cval ℓhat Cb (ℓv i₀) *
            ∏ i, (if i = i₀ then 1 else 10 * (n : ℝ) * Cval ℓhat Cb (ℓv i)))) := by
          refine sum_le_sum fun i₀ _ => fixed_deg_bound_lin hn (by omega) hA hcov ℓv (Wt i₀ ℓv)
            (fun i p => by simp only [hWt]; split_ifs; exacts [norm_nonneg _, hU0 _ _]) i₀ _
            (fun i => 10 * (n : ℝ) * Cval ℓhat Cb (ℓv i)) ?_ ?_
          · simp only [hWt, if_pos rfl]
            exact root_bound_diff hℓ hCb hμ d1 d2 d3 (ℓv i₀)
          · intro i hi q
            simp only [hWt, if_neg hi]
            exact other_bound_U hn hCb (ℓv i) q
      _ = N * (X * (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) *
            ((∏ i, Cval ℓhat Cb (ℓv i)) * ∑ i₀, μ (ℓv i₀)))) := by
          rw [mul_sum, mul_sum, mul_sum, mul_sum]
          refine sum_congr rfl fun i₀ _ => ?_
          have e := prod_ite_root i₀ (10 * (n : ℝ)) (fun i => Cval ℓhat Cb (ℓv i))
          calc N * (X * (2 * μ (ℓv i₀) * (n : ℝ) ^ 2 * Cval ℓhat Cb (ℓv i₀) *
                ∏ i, (if i = i₀ then 1 else 10 * (n : ℝ) * Cval ℓhat Cb (ℓv i))))
              = N * (X * (2 * μ (ℓv i₀) * (n : ℝ) ^ 2 * (Cval ℓhat Cb (ℓv i₀) *
                ∏ i, (if i = i₀ then 1 else 10 * (n : ℝ) * Cval ℓhat Cb (ℓv i))))) := by ring
            _ = _ := by rw [e]; ring
      _ ≤ Fc * (X * (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * M)) := by
          have hP0 : 0 ≤ (∏ i, Cval ℓhat Cb (ℓv i)) * ∑ i₀, μ (ℓv i₀) :=
            mul_nonneg (prod_nonneg fun i _ => Cval_nonneg hCb _) (sum_nonneg fun _ _ => hμ _)
          rcases (connPairs (halfE ℓv) vlab univ).eq_empty_or_nonempty with h0 | ⟨σ, hσ⟩
          · rw [hN, h0, card_empty, Nat.cast_zero, zero_mul]
            positivity
          · have hP := prod_Cval_mul_le hM0 hM ℓv (even_of_connPairs hσ)
            have hcard : N ≤ Fc := by
              rw [hN, hFc]; exact_mod_cast card_connPairs_le ℓv
            gcongr
  rw [kappaLin_expand hS (by omega) b ℓhat c, kappaLin_expand hS (by omega) b ℓhat c', ← sum_sub_distrib]
  calc _ ≤ ∑ α : Fin (r' + 1) → Fin L × (Fin n × Fin n), ∑ i₀, (∏ i, Wt i₀ (fun j => (α j).1) i (α i).2) *
          ‖ConnW (fun x y => covL S (b (α (vlab x)).2) (b (α (vlab y)).2)) (halfE fun i => (α i).1)
            vlab univ‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun α _ => ?_)
        rw [← sub_mul, norm_mul, ← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact norm_prod_sub_prod_le univ _ _ (fun i => U (α i).1 (α i).2)
          (fun i => coefW_norm_le hCb hc _ _) (fun i => coefW_norm_le hCb hc' _ _)
    _ = ∑ ℓv : Fin (r' + 1) → Fin L, ∑ f : Fin (r' + 1) → Fin n × Fin n, ∑ i₀, (∏ i, Wt i₀ ℓv i (f i)) *
          ‖ConnW (fun x y => covL S (b (f (vlab x))) (b (f (vlab y)))) (halfE ℓv) vlab univ‖ := by
        conv_rhs => rw [← Fintype.sum_prod_type']
        exact (Equiv.sum_comp (Equiv.arrowProdEquivProdArrow _ _ _).symm _).symm
    _ ≤ ∑ _ℓv : Fin (r' + 1) → Fin L, Fc * (X * (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * M)) :=
        sum_le_sum fun ℓv _ => hdeg ℓv
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end CumAux

end RegularSampling.IM

namespace RegularSampling.IM

namespace CumAux

open Finset MvPolynomial

/-! ### Changing the linear forms: symmetrization over relabelings -/

/-- `Σ_π 1[π v ∈ J] = n! |J| / n` over `π ∈ Perm(Fin n)`. -/
theorem sum_perm_mem {n : ℕ} (hn : 0 < n) (J : Finset (Fin n)) (v : Fin n) :
    ∑ π : Equiv.Perm (Fin n), (if π v ∈ J then (1 : ℝ) else 0) = (n.factorial : ℝ) * J.card / n := by
  classical
  have hc : ∀ v' : Fin n, ∑ π : Equiv.Perm (Fin n), (if π v ∈ J then (1 : ℝ) else 0) =
      ∑ π : Equiv.Perm (Fin n), (if π v' ∈ J then (1 : ℝ) else 0) := fun v' =>
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap v v')) _ _ fun π => by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have hrow : ∀ π : Equiv.Perm (Fin n), ∑ v' : Fin n, (if π v' ∈ J then (1 : ℝ) else 0) = J.card := fun π => by
    rw [Equiv.sum_comp π (fun w => if w ∈ J then (1 : ℝ) else 0)]
    simp
  have hsum : (n : ℝ) * ∑ π : Equiv.Perm (Fin n), (if π v ∈ J then (1 : ℝ) else 0) = n.factorial * J.card := by
    calc (n : ℝ) * ∑ π : Equiv.Perm (Fin n), (if π v ∈ J then (1 : ℝ) else 0)
        = ∑ v' : Fin n, ∑ π : Equiv.Perm (Fin n), (if π v' ∈ J then (1 : ℝ) else 0) := by
          rw [← sum_congr rfl fun v' _ => hc v']; simp
      _ = ∑ π : Equiv.Perm (Fin n), ∑ v' : Fin n, (if π v' ∈ J then (1 : ℝ) else 0) := sum_comm
      _ = n.factorial * J.card := by
          rw [sum_congr rfl fun π _ => hrow π]; simp [Fintype.card_perm]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  linarith [hsum]

/-- The relabeling action on label vectors. -/
def relab {r n : ℕ} (π : Equiv.Perm (Fin n)) (f : Fin r → Fin n × Fin n) : Fin r → Fin n × Fin n :=
  fun i => (π (f i).1, π (f i).2)

/-- The relabeling as an equivalence. -/
def relabE {r n : ℕ} (π : Equiv.Perm (Fin n)) : (Fin r → Fin n × Fin n) ≃ (Fin r → Fin n × Fin n) :=
  (Equiv.refl (Fin r)).arrowCongr (π.prodCongr π)

theorem relabE_apply {r n : ℕ} (π : Equiv.Perm (Fin n)) (f : Fin r → Fin n × Fin n) : relabE π f = relab π f := by
  funext i; rfl

/-- **Symmetrization**: for a relabeling-invariant weight `G` and an equivariant slot `s`,
`Σ_f G(f) 1[s(f) ∈ J] = (|J|/n) Σ_f G(f)`. -/
theorem sum_slot_mem {r n : ℕ} (hn : 0 < n) (G : (Fin r → Fin n × Fin n) → ℝ)
    (hG : ∀ (π : Equiv.Perm (Fin n)) f, G (relab π f) = G f) (s : (Fin r → Fin n × Fin n) → Fin n)
    (hs : ∀ (π : Equiv.Perm (Fin n)) f, s (relab π f) = π (s f)) (J : Finset (Fin n)) :
    ∑ f, G f * (if s f ∈ J then (1 : ℝ) else 0) = J.card / n * ∑ f, G f := by
  classical
  have hπ : ∀ π : Equiv.Perm (Fin n), ∑ f, G f * (if s f ∈ J then (1 : ℝ) else 0) =
      ∑ f, G f * (if π (s f) ∈ J then (1 : ℝ) else 0) := fun π => by
    rw [← Equiv.sum_comp (relabE π)]
    refine sum_congr rfl fun f _ => ?_
    rw [relabE_apply, hG, hs]
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : (n.factorial : ℝ) * ∑ f, G f * (if s f ∈ J then (1 : ℝ) else 0) =
      (n.factorial : ℝ) * (J.card / n * ∑ f, G f) := by
    calc (n.factorial : ℝ) * ∑ f, G f * (if s f ∈ J then (1 : ℝ) else 0)
        = ∑ π : Equiv.Perm (Fin n), ∑ f, G f * (if π (s f) ∈ J then (1 : ℝ) else 0) := by
          rw [← sum_congr rfl fun π _ => hπ π]; simp [Fintype.card_perm]
      _ = ∑ f, G f * ∑ π : Equiv.Perm (Fin n), (if π (s f) ∈ J then (1 : ℝ) else 0) := by
          rw [sum_comm]; simp_rw [mul_sum]
      _ = ∑ f, G f * ((n.factorial : ℝ) * J.card / n) := by
          simp_rw [sum_perm_mem hn J]
      _ = (n.factorial : ℝ) * (J.card / n * ∑ f, G f) := by
          rw [← sum_mul]; ring
  exact mul_left_cancel₀ hfac.ne' key

theorem gK_relab {n : ℕ} (π : Equiv.Perm (Fin n)) (p q : Fin n × Fin n) :
    gK (π p.1, π p.2) (π q.1, π q.2) = gK p q := by
  unfold gK; simp only [π.injective.eq_iff]


/-- `Σ_p U(p) ≤ 2n² C_ℓ` for the relabeling-invariant coefficient bound `U(p) = (n if p₁ = p₂ else 1) C_ℓ`. -/
theorem root_bound_U {n : ℕ} {ℓhat : ℕ} {Cb : ℕ → ℝ} (hCb : ∀ ℓ, 0 ≤ Cb ℓ) (ℓ : ℕ) :
    ∑ p : Fin n × Fin n, (if p.1 = p.2 then (n : ℝ) else 1) * Cval ℓhat Cb ℓ ≤ 2 * (n : ℝ) ^ 2 * Cval ℓhat Cb ℓ := by
  have hC := Cval_nonneg (ℓhat := ℓhat) hCb ℓ
  calc ∑ p : Fin n × Fin n, (if p.1 = p.2 then (n : ℝ) else 1) * Cval ℓhat Cb ℓ
      ≤ ∑ p : Fin n × Fin n, ((if p.1 = p.2 then (n : ℝ) else 0) + 1) * Cval ℓhat Cb ℓ :=
        sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (by split_ifs <;> simp) hC
    _ = (∑ j : Fin n, ∑ k : Fin n, ((if j = k then (n : ℝ) else 0) + 1)) * Cval ℓhat Cb ℓ := by
        rw [← sum_mul, Fintype.sum_prod_type]
    _ = 2 * (n : ℝ) ^ 2 * Cval ℓhat Cb ℓ := by
        congr 1
        simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        ring

/-- **[IM] Theorem `cumdiff`, covariance part** (IBOUND_PLAN.md): the same coefficients with two families of linear
forms whose covariances differ by at most `A gK(p, q) (Σ_{v ∈ p ∪ q} 1[v ∈ J] + |J|/n)`. Then the cumulants differ by
`O(n^{r+1}) M |J|/n`. The proof telescopes the products of covariances and symmetrizes over relabelings. -/
theorem cumdiff_forms (r ℓhat : ℕ) (hr : 1 ≤ r) (A : ℝ) :
    ∃ K : ℝ, ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (b b' : Fin n × Fin n → Fin n → ℂ) (c : ℕ → Fin n → Fin n → ℂ)
      (Cb : ℕ → ℝ) (M : ℝ) (J : Finset (Fin n)), 1 ≤ n → S.PosDef → 0 ≤ A →
        (∀ p q, ‖covL S (b p) (b q)‖ ≤ A * gK p q) → (∀ p q, ‖covL S (b' p) (b' q)‖ ≤ A * gK p q) →
        (∀ p q, ‖covL S (b p) (b q) - covL S (b' p) (b' q)‖ ≤ A * gK p q *
          ((if p.1 ∈ J then 1 else 0) + (if p.2 ∈ J then 1 else 0) + (if q.1 ∈ J then 1 else 0) +
            (if q.2 ∈ J then 1 else 0) + J.card / n)) →
        (∀ ℓ, 0 ≤ Cb ℓ) → CoefBounds ℓhat c Cb → ProdBound r (max ℓhat 2) Cb (fun _ => 1) M →
          ‖kappaPoly S (linPoly b ℓhat c) r - kappaPoly S (linPoly b' ℓhat c) r‖ ≤
            K * (n : ℝ) ^ (r + 1) * M * (J.card / n) := by
  classical
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  set L := max ℓhat 2 + 1 with hL
  refine ⟨(L : ℝ) ^ (r' + 1) * (((r' + 1) * L).factorial : ℝ) * ((r' + 1) * L : ℕ) * max 1 A ^ ((r' + 1) * L) *
    (10 * 10 ^ r'), ?_⟩
  intro n S b b' c Cb M J hn hS hA hcov hcov' hD hCb hc hM
  have hM0 : 0 ≤ M := by
    have h := hM (fun _ => 2) (fun _ => ⟨by norm_num, le_max_right _ _⟩)
      (even_iff_two_dvd.2 (dvd_sum fun _ _ => dvd_refl 2))
    exact (mul_nonneg (prod_nonneg fun _ _ => hCb 2) zero_le_one).trans h
  have hnpos : 0 < n := hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hJ0 : (0 : ℝ) ≤ J.card / n := by positivity
  set X := max 1 A ^ ((r' + 1) * L) with hX
  have hX0 : 0 ≤ X := pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  set Fc := (((r' + 1) * L).factorial : ℝ) with hFc
  set NH := (((r' + 1) * L : ℕ) : ℝ) with hNH
  set U : ℕ → Fin n × Fin n → ℝ := fun ℓ p => (if p.1 = p.2 then (n : ℝ) else 1) * Cval ℓhat Cb ℓ with hU
  have hU0 : ∀ ℓ p, 0 ≤ U ℓ p := fun ℓ p => mul_nonneg (by split_ifs <;> simp) (Cval_nonneg hCb ℓ)
  set ind : Fin n → ℝ := fun v => if v ∈ J then 1 else 0 with hind
  -- one pairing, one marked pair: the symmetrized tree bound
  have hmark : ∀ (ℓv : Fin (r' + 1) → Fin L) (σ : Equiv.Perm (Fin (r' + 1) ×ₗ Fin L)),
      σ ∈ connPairs (halfE ℓv) vlab univ → ∀ x₀ : Fin (r' + 1) ×ₗ Fin L,
      ∑ f : Fin (r' + 1) → Fin n × Fin n, (∏ i, U (ℓv i) (f i)) *
        ((∏ x ∈ univ.filter (fun x => x < σ x), gK (f (vlab x)) (f (vlab (σ x)))) *
          (ind (f (vlab x₀)).1 + ind (f (vlab x₀)).2 + ind (f (vlab (σ x₀))).1 + ind (f (vlab (σ x₀))).2 +
            J.card / n)) ≤
        5 * (J.card / n) * (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * ∏ i, Cval ℓhat Cb (ℓv i)) := by
    intro ℓv σ hσ x₀
    set G : (Fin (r' + 1) → Fin n × Fin n) → ℝ := fun f =>
      (∏ i, U (ℓv i) (f i)) * ∏ x ∈ univ.filter (fun x => x < σ x), gK (f (vlab x)) (f (vlab (σ x))) with hG
    have hGinv : ∀ (π : Equiv.Perm (Fin n)) f, G (relab π f) = G f := fun π f => by
      simp only [hG, relab]
      congr 1
      · refine prod_congr rfl fun i _ => ?_
        simp only [hU, π.injective.eq_iff]
      · refine prod_congr rfl fun x _ => ?_
        exact gK_relab π _ _
    have hslot : ∀ (g : (Fin (r' + 1) → Fin n × Fin n) → Fin n),
        (∀ (π : Equiv.Perm (Fin n)) f, g (relab π f) = π (g f)) →
        ∑ f, G f * ind (g f) = J.card / n * ∑ f, G f := fun g hg =>
      sum_slot_mem hnpos G hGinv g hg J
    have e : ∀ f : Fin (r' + 1) → Fin n × Fin n, (∏ i, U (ℓv i) (f i)) *
        ((∏ x ∈ univ.filter (fun x => x < σ x), gK (f (vlab x)) (f (vlab (σ x)))) *
          (ind (f (vlab x₀)).1 + ind (f (vlab x₀)).2 + ind (f (vlab (σ x₀))).1 + ind (f (vlab (σ x₀))).2 +
            J.card / n)) =
        G f * ind (f (vlab x₀)).1 + G f * ind (f (vlab x₀)).2 + G f * ind (f (vlab (σ x₀))).1 +
          G f * ind (f (vlab (σ x₀))).2 + J.card / n * G f := fun f => by simp only [hG]; ring
    simp_rw [e, sum_add_distrib]
    rw [hslot (fun f => (f (vlab x₀)).1) (fun π f => rfl), hslot (fun f => (f (vlab x₀)).2) (fun π f => rfl),
      hslot (fun f => (f (vlab (σ x₀))).1) (fun π f => rfl), hslot (fun f => (f (vlab (σ x₀))).2) (fun π f => rfl),
      ← mul_sum]
    -- the tree bound for `Σ_f G f`
    have hpair := (mem_pairings.1 (mem_filter.1 hσ).1)
    have hconn := (mem_filter.1 hσ).2
    have : Nonempty (Fin (r' + 1) ×ₗ Fin L) := ⟨toLex (0, ⟨0, by omega⟩)⟩
    have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
    have htree := conn_sum_bound hpair hconn 0 (fun p q => ((gK p q : ℝ) : ℂ)) gK 1 zero_le_one gK_nonneg
      (gK_le_one hn) gK_symm (fun p q => by rw [Complex.norm_real, Real.norm_of_nonneg (gK_nonneg p q), one_mul])
      (fun i p => U (ℓv i) p) (fun i p => hU0 _ _) (2 * (n : ℝ) ^ 2 * Cval ℓhat Cb (ℓv 0))
      (fun i => 10 * (n : ℝ) * Cval ℓhat Cb (ℓv i)) (root_bound_U hCb (ℓv 0))
      (fun i _ q => other_bound_U hn hCb (ℓv i) q)
    have hGeq : ∑ f, G f = ∑ f : Fin (r' + 1) → Fin n × Fin n, (∏ i, U (ℓv i) (f i)) *
        ‖pw (fun x y => ((gK (f (vlab x)) (f (vlab y)) : ℝ) : ℂ)) σ‖ := by
      refine sum_congr rfl fun f _ => ?_
      simp only [hG, pw, norm_prod, Complex.norm_real, Real.norm_of_nonneg (gK_nonneg _ _)]
    have hfin : ∑ f, G f ≤ 2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * ∏ i, Cval ℓhat Cb (ℓv i) := by
      rw [hGeq]
      refine htree.trans (le_of_eq ?_)
      rw [one_pow, one_mul]
      have e2 := prod_ite_root (0 : Fin (r' + 1)) (10 * (n : ℝ)) (fun i => Cval ℓhat Cb (ℓv i))
      calc 2 * (n : ℝ) ^ 2 * Cval ℓhat Cb (ℓv 0) *
            ∏ i, (if i = 0 then (1 : ℝ) else 10 * (n : ℝ) * Cval ℓhat Cb (ℓv i))
          = 2 * (n : ℝ) ^ 2 * (Cval ℓhat Cb (ℓv 0) *
            ∏ i, (if i = 0 then (1 : ℝ) else 10 * (n : ℝ) * Cval ℓhat Cb (ℓv i))) := by ring
        _ = 2 * (n : ℝ) ^ 2 * ((10 * (n : ℝ)) ^ r' * ∏ i, Cval ℓhat Cb (ℓv i)) := by rw [e2]
        _ = _ := by ring
    have hG0 : 0 ≤ ∑ f, G f := sum_nonneg fun f _ =>
      mul_nonneg (prod_nonneg fun i _ => hU0 _ _) (prod_nonneg fun x _ => gK_nonneg _ _)
    nlinarith [mul_le_mul_of_nonneg_left hfin hJ0]
  -- the summand for fixed degrees and labels
  set T : (Fin (r' + 1) → Fin L) → (Fin (r' + 1) → Fin n × Fin n) → ℝ := fun ℓv f =>
    (∏ i, U (ℓv i) (f i)) * ∑ σ ∈ connPairs (halfE ℓv) vlab univ, ∑ x₀ ∈ univ.filter (fun x => x < σ x),
      A ^ (univ.filter (fun x => x < σ x)).card *
        ((∏ x ∈ univ.filter (fun x => x < σ x), gK (f (vlab x)) (f (vlab (σ x)))) *
          (ind (f (vlab x₀)).1 + ind (f (vlab x₀)).2 + ind (f (vlab (σ x₀))).1 + ind (f (vlab (σ x₀))).2 +
            J.card / n)) with hT
  -- one degree/label vector
  have hα : ∀ α : Fin (r' + 1) → Fin L × (Fin n × Fin n),
      ‖(∏ i, coefW ℓhat c (α i).1 (α i).2) *
          ConnW (fun x y => covL S (b (α (vlab x)).2) (b (α (vlab y)).2)) (halfE fun i => (α i).1) vlab univ -
        (∏ i, coefW ℓhat c (α i).1 (α i).2) *
          ConnW (fun x y => covL S (b' (α (vlab x)).2) (b' (α (vlab y)).2)) (halfE fun i => (α i).1) vlab univ‖ ≤
      T (fun i => (α i).1) (fun i => (α i).2) := by
    intro α
    rw [← mul_sub, norm_mul, norm_prod, hT]
    refine mul_le_mul (prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => coefW_norm_le hCb hc _ _) ?_
      (norm_nonneg _) (prod_nonneg fun i _ => hU0 _ _)
    unfold ConnW
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun σ hσ => ?_)
    unfold pw
    refine (norm_prod_sub_prod_le _ _ _ (fun x => A * gK (α (vlab x)).2 (α (vlab (σ x))).2)
      (fun x => hcov _ _) (fun x => hcov' _ _)).trans (sum_le_sum fun x₀ hx₀ => ?_)
    have hgk0 : ∀ x, 0 ≤ A * gK (α (vlab x)).2 (α (vlab (σ x))).2 := fun x => mul_nonneg hA (gK_nonneg _ _)
    have hη0 : 0 ≤ ind (α (vlab x₀)).2.1 + ind (α (vlab x₀)).2.2 + ind (α (vlab (σ x₀))).2.1 +
        ind (α (vlab (σ x₀))).2.2 + J.card / n := by
      have hi0 : ∀ v, 0 ≤ ind v := fun v => by simp only [hind]; split_ifs <;> norm_num
      have := hi0 (α (vlab x₀)).2.1; have := hi0 (α (vlab x₀)).2.2
      have := hi0 (α (vlab (σ x₀))).2.1; have := hi0 (α (vlab (σ x₀))).2.2
      linarith
    calc ∏ x ∈ univ.filter (fun x => x < σ x), (if x = x₀ then
          ‖covL S (b (α (vlab x)).2) (b (α (vlab (σ x))).2) - covL S (b' (α (vlab x)).2) (b' (α (vlab (σ x))).2)‖
          else A * gK (α (vlab x)).2 (α (vlab (σ x))).2)
        ≤ ∏ x ∈ univ.filter (fun x => x < σ x), (if x = x₀ then
            A * gK (α (vlab x)).2 (α (vlab (σ x))).2 * (ind (α (vlab x₀)).2.1 + ind (α (vlab x₀)).2.2 +
              ind (α (vlab (σ x₀))).2.1 + ind (α (vlab (σ x₀))).2.2 + J.card / n)
            else A * gK (α (vlab x)).2 (α (vlab (σ x))).2) := by
          refine prod_le_prod₀ (fun x _ => by split_ifs; exacts [norm_nonneg _, hgk0 x]) fun x _ => ?_
          split_ifs with h
          · subst h; exact hD _ _
          · exact le_rfl
      _ = (∏ x ∈ univ.filter (fun x => x < σ x), A * gK (α (vlab x)).2 (α (vlab (σ x))).2) *
            (ind (α (vlab x₀)).2.1 + ind (α (vlab x₀)).2.2 + ind (α (vlab (σ x₀))).2.1 +
              ind (α (vlab (σ x₀))).2.2 + J.card / n) := by
          rw [← mul_prod_erase _ _ hx₀, ← mul_prod_erase _ (fun x => A * gK (α (vlab x)).2 (α (vlab (σ x))).2) hx₀,
            if_pos rfl, prod_congr rfl fun x hx => if_neg (ne_of_mem_erase hx)]
          ring
      _ = A ^ (univ.filter (fun x => x < σ x)).card *
            ((∏ x ∈ univ.filter (fun x => x < σ x), gK (α (vlab x)).2 (α (vlab (σ x))).2) *
              (ind (α (vlab x₀)).2.1 + ind (α (vlab x₀)).2.2 + ind (α (vlab (σ x₀))).2.1 +
                ind (α (vlab (σ x₀))).2.2 + J.card / n)) := by
          rw [prod_mul_distrib, prod_const]; ring
  -- one degree vector
  have hdeg : ∀ ℓv : Fin (r' + 1) → Fin L, ∑ f, T ℓv f ≤
      Fc * NH * X * (5 * (J.card / n) * (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * M)) := by
    intro ℓv
    have hP0 : 0 ≤ ∏ i, Cval ℓhat Cb (ℓv i) := prod_nonneg fun i _ => Cval_nonneg hCb _
    calc ∑ f, T ℓv f = ∑ σ ∈ connPairs (halfE ℓv) vlab univ, ∑ x₀ ∈ univ.filter (fun x => x < σ x),
          A ^ (univ.filter (fun x => x < σ x)).card * ∑ f : Fin (r' + 1) → Fin n × Fin n, (∏ i, U (ℓv i) (f i)) *
            ((∏ x ∈ univ.filter (fun x => x < σ x), gK (f (vlab x)) (f (vlab (σ x)))) *
              (ind (f (vlab x₀)).1 + ind (f (vlab x₀)).2 + ind (f (vlab (σ x₀))).1 + ind (f (vlab (σ x₀))).2 +
                J.card / n)) := by
          simp only [hT, mul_sum]
          rw [sum_comm]; refine sum_congr rfl fun σ _ => ?_
          rw [sum_comm]; refine sum_congr rfl fun x₀ _ => ?_
          refine sum_congr rfl fun f _ => by ring
      _ ≤ ∑ σ ∈ connPairs (halfE ℓv) vlab univ, ∑ _x₀ ∈ univ.filter (fun x => x < σ x),
          X * (5 * (J.card / n) * (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * M)) := by
          refine sum_le_sum fun σ hσ => sum_le_sum fun x₀ _ => ?_
          have hP := prod_Cval_le hM0 hM ℓv (even_of_connPairs hσ)
          have hAX : A ^ (univ.filter (fun x => x < σ x)).card ≤ X :=
            (pow_le_pow_left₀ hA (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _)
              ((card_le_univ _).trans (by simp)))
          have hm := hmark ℓv σ hσ x₀
          have h1 : 5 * (J.card / n) * (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * ∏ i, Cval ℓhat Cb (ℓv i)) ≤
              5 * (J.card / n) * (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * M) := by gcongr
          have h0 : 0 ≤ ∑ f : Fin (r' + 1) → Fin n × Fin n, (∏ i, U (ℓv i) (f i)) *
              ((∏ x ∈ univ.filter (fun x => x < σ x), gK (f (vlab x)) (f (vlab (σ x)))) *
                (ind (f (vlab x₀)).1 + ind (f (vlab x₀)).2 + ind (f (vlab (σ x₀))).1 + ind (f (vlab (σ x₀))).2 +
                  J.card / n)) := by
            refine sum_nonneg fun f _ => mul_nonneg (prod_nonneg fun i _ => hU0 _ _)
              (mul_nonneg (prod_nonneg fun x _ => gK_nonneg _ _) ?_)
            have hi0 : ∀ v, 0 ≤ ind v := fun v => by simp only [hind]; split_ifs <;> norm_num
            have := hi0 (f (vlab x₀)).1; have := hi0 (f (vlab x₀)).2
            have := hi0 (f (vlab (σ x₀))).1; have := hi0 (f (vlab (σ x₀))).2
            linarith
          calc A ^ (univ.filter (fun x => x < σ x)).card * _ ≤ X * (5 * (J.card / n) *
                (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * ∏ i, Cval ℓhat Cb (ℓv i))) :=
                mul_le_mul hAX hm h0 hX0
            _ ≤ _ := mul_le_mul_of_nonneg_left h1 hX0
      _ ≤ Fc * NH * X * (5 * (J.card / n) * (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * M)) := by
          have hY : 0 ≤ X * (5 * (J.card / n) * (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * M)) := by positivity
          calc ∑ σ ∈ connPairs (halfE ℓv) vlab univ, ∑ _x₀ ∈ univ.filter (fun x => x < σ x),
                X * (5 * (J.card / n) * (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * M))
              ≤ ∑ _σ ∈ connPairs (halfE ℓv) vlab univ, NH * (X * (5 * (J.card / n) *
                  (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * M))) := by
                refine sum_le_sum fun σ _ => ?_
                rw [sum_const, nsmul_eq_mul]
                refine mul_le_mul_of_nonneg_right ?_ hY
                rw [hNH]
                exact_mod_cast (card_le_univ _).trans (by simp)
            _ ≤ Fc * (NH * (X * (5 * (J.card / n) * (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * M)))) := by
                rw [sum_const, nsmul_eq_mul]
                refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) hY)
                rw [hFc]; exact_mod_cast card_connPairs_le ℓv
            _ = _ := by ring
  rw [kappaLin_expand hS (by omega) b ℓhat c, kappaLin_expand hS (by omega) b' ℓhat c, ← sum_sub_distrib]
  calc _ ≤ ∑ α : Fin (r' + 1) → Fin L × (Fin n × Fin n), T (fun i => (α i).1) (fun i => (α i).2) :=
        (norm_sum_le _ _).trans (sum_le_sum fun α _ => hα α)
    _ = ∑ ℓv : Fin (r' + 1) → Fin L, ∑ f : Fin (r' + 1) → Fin n × Fin n, T ℓv f := by
        rw [← Fintype.sum_prod_type']
        exact (Equiv.sum_comp (Equiv.arrowProdEquivProdArrow _ _ _).symm _).symm
    _ ≤ ∑ _ℓv : Fin (r' + 1) → Fin L, Fc * NH * X * (5 * (J.card / n) * (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * M)) :=
        sum_le_sum fun ℓv _ => hdeg ℓv
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end CumAux

end RegularSampling.IM
