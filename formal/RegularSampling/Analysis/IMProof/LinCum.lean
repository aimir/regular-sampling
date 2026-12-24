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

end CumAux

end RegularSampling.IM
