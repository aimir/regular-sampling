/-
  [IM]'s general exponent `R̃` (§3, (Fdef); Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731) with complex
  coefficients:
    `R̃(θ) = Σ_j ℓ_j θ_j + Σ_{j,k} γ_jk (θ_j + θ_k)² + Σ_{q∈E} f₃(μ_q, θ_{q₁} + θ_{q₂})`,
  where `f₃(μ, z) = log(1 + μ(e^{iz} − 1)) − iμz + μ(1 − μ)z²/2` (`FlC.lean`). `R` itself is the case `ℓ = iδ`,
  `γ = 0`, `μ = λ`; the shifted tiles of §4.3 have `μ = λ̃` and redistributed `ℓ`, `γ`.
  * `rg_derivs`: smoothness on `U₀` and the derivative sums `max_{u₁} Σ_{u₂,…} sup |∂^t R̃| ≤ MRG t X` ((diff1),
    (diff2));
  * `rg_poly_bounds`: `|R̃| ≤ RmaxG` and `|R̃ − R̃_ℓ| ≤ RdeltaG ℓ` on `|θ_j| ≤ X`;
  * `evalR_polyRG_le`: polynomial growth of `R̃_ℓ(T′φ)`.
-/
import RegularSampling.Analysis.IMProof.FlC
import RegularSampling.Analysis.IMProof.GenDeriv
import RegularSampling.Analysis.IMProof.TruncSum

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix FlCAux DaughterAux

variable {m : ℕ}

/-- `R̃(θ) = Σ_j ℓ_j θ_j + Σ_{j,k} γ_jk (θ_j + θ_k)² + Σ_{q∈E} f₃(μ_q, θ_{q₁} + θ_{q₂})`. -/
noncomputable def RG (E : Finset (Fin m × Fin m)) (lin : Fin m → ℂ) (γ : Fin m → Fin m → ℂ)
    (μ : Fin m × Fin m → ℂ) (θ : Fin m → ℝ) : ℂ :=
  ∑ j, lin j * θ j + ∑ p : Fin m × Fin m, γ p.1 p.2 * ((θ p.1 : ℂ) + θ p.2) ^ 2 +
    ∑ q ∈ E, f3c (μ q) ((θ q.1 + θ q.2 : ℝ) : ℂ)

/-- The truncation `R̃_ℓ(θ) = Σ_j ℓ_j θ_j + Σ_{j,k} γ_jk (θ_j + θ_k)² + Σ_{q∈E} Σ_{k=3}^{ℓ} c_k(μ_q)(θ_{q₁} + θ_{q₂})^k`. -/
noncomputable def polyRG (E : Finset (Fin m × Fin m)) (lin : Fin m → ℂ) (γ : Fin m → Fin m → ℂ)
    (μ : Fin m × Fin m → ℂ) (ℓ : ℕ) : MvPolynomial (Fin m) ℂ :=
  ∑ j, MvPolynomial.C (lin j) * MvPolynomial.X j +
    ∑ p : Fin m × Fin m, MvPolynomial.C (γ p.1 p.2) * (MvPolynomial.X p.1 + MvPolynomial.X p.2) ^ 2 +
    ∑ q ∈ E, ∑ k ∈ Icc 3 ℓ, MvPolynomial.C (tcC k (μ q)) * (MvPolynomial.X q.1 + MvPolynomial.X q.2) ^ k

/-- The hypotheses on the data of `R̃`: edges are pairs `j < k`, `|ℓ_j| ≤ a_L`, the row and column sums of `|γ|` are
`≤ γ_L`, every `μ_q` is good, and `|c_k(μ_q)| ≤ c_L` for `k ≥ 3`. -/
structure RGHyp (E : Finset (Fin m × Fin m)) (lin : Fin m → ℂ) (γ : Fin m → Fin m → ℂ) (μ : Fin m × Fin m → ℂ)
    (aL γL cL : ℝ) : Prop where
  lt : ∀ q ∈ E, q.1 < q.2
  lin : ∀ j, ‖lin j‖ ≤ aL
  row : ∀ j, ∑ k, ‖γ j k‖ ≤ γL
  col : ∀ k, ∑ j, ‖γ j k‖ ≤ γL
  good : ∀ q ∈ E, GoodMu (μ q)
  coef : ∀ q ∈ E, ∀ k, 3 ≤ k → ‖tcC k (μ q)‖ ≤ cL
  cL0 : 0 ≤ cL

/-- The derivative-sum bound for `R̃`. -/
noncomputable def MRG (m : ℕ) (aL γL cL X : ℝ) (t : ℕ) : ℝ :=
  (if t = 1 then aL + 8 * γL * X else 0) + (if t = 2 then 8 * γL else 0) + m * 2 ^ (t - 1) * cL * Fser t (2 * X)

/-- `|R̃(θ)| ≤ RmaxG` for `|θ_j| ≤ X`. -/
noncomputable def RmaxG (m : ℕ) (aL γL cL X : ℝ) : ℝ :=
  m * aL * X + 4 * m * γL * X ^ 2 + (m : ℝ) ^ 2 * cL * (2 * X) ^ 3 / (1 - 2 * X)

/-- `|R̃(θ) − R̃_ℓ(θ)| ≤ RdeltaG ℓ` for `|θ_j| ≤ X`. -/
noncomputable def RdeltaG (m : ℕ) (cL X : ℝ) (ℓ : ℕ) : ℝ :=
  (m : ℝ) ^ 2 * cL * (2 * X) ^ (ℓ + 1) / (1 - 2 * X)

theorem RGHyp.aL0 {E lin γ μ} {aL γL cL : ℝ} (h : RGHyp (m := m) E lin γ μ aL γL cL) (hm : 0 < m) : 0 ≤ aL :=
  (norm_nonneg _).trans (h.lin ⟨0, hm⟩)

theorem RGHyp.γL0 {E lin γ μ} {aL γL cL : ℝ} (h : RGHyp (m := m) E lin γ μ aL γL cL) (hm : 0 < m) : 0 ≤ γL :=
  (sum_nonneg fun _ _ => norm_nonneg _).trans (h.row ⟨0, hm⟩)

theorem RGHyp.coefLe {E lin γ μ} {aL γL cL : ℝ} (h : RGHyp (m := m) E lin γ μ aL γL cL) {q} (hq : q ∈ E) :
    CoefLe (a3c (μ q)) cL := fun n => by
  unfold a3c
  split_ifs with hn
  · simpa using h.coef q hq n hn
  · simp

/-- `f₃(μ_q, ·)` restricted to the reals is given by its power series on `(−1, 1)`. -/
theorem f3c_real_hasSum {μ : ℂ} (hμ : GoodMu μ) (y : ℝ) (hy : |y| < 1) :
    HasSum (fun n => a3c μ n * (y : ℂ) ^ n) (f3c μ y) :=
  f3c_hasSum hμ (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hy)

/-- Each vertex lies in at most `m` pairs `j < k` of `E`. -/
theorem deg_le_of_lt (E : Finset (Fin m × Fin m)) (hE : ∀ q ∈ E, q.1 < q.2) (v : Fin m) :
    ∑ q ∈ E, ((if q.1 = v then (1 : ℝ) else 0) + (if q.2 = v then 1 else 0)) ≤ m := by
  have hpt : ∀ q ∈ E, ((if q.1 = v then (1 : ℝ) else 0) + (if q.2 = v then 1 else 0)) =
      if q.1 = v ∨ q.2 = v then 1 else 0 := fun q hq => by
    have hlt := hE q hq
    by_cases h1 : q.1 = v <;> by_cases h2 : q.2 = v
    · exact absurd (h1.trans h2.symm) hlt.ne
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [sum_congr rfl hpt, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hinj : Set.InjOn (fun q : Fin m × Fin m => if q.1 = v then q.2 else q.1)
      ↑(E.filter fun q => q.1 = v ∨ q.2 = v) := by
    intro q hq q' hq' heq
    rw [Finset.mem_coe, Finset.mem_filter] at hq hq'
    have hlt := hE q hq.1
    have hlt' := hE q' hq'.1
    simp only at heq
    by_cases h1 : q.1 = v <;> by_cases h1' : q'.1 = v <;> simp only [h1, h1', ↓reduceIte] at heq
    · exact Prod.ext (h1.trans h1'.symm) heq
    · have h2' : q'.2 = v := hq'.2.resolve_left h1'
      have : q'.1 < q'.1 := calc
        q'.1 < q'.2 := hlt'
        _ = q.1 := h2'.trans h1.symm
        _ < q.2 := hlt
        _ = q'.1 := heq
      exact absurd this (lt_irrefl _)
    · have h2 : q.2 = v := hq.2.resolve_left h1
      have : q.1 < q.1 := calc
        q.1 < q.2 := hlt
        _ = q'.1 := h2.trans h1'.symm
        _ < q'.2 := hlt'
        _ = q.1 := heq.symm
      exact absurd this (lt_irrefl _)
    · have h2 : q.2 = v := hq.2.resolve_left h1
      have h2' : q'.2 = v := hq'.2.resolve_left h1'
      exact Prod.ext heq (h2.trans h2'.symm)
  have hcard : (E.filter fun q => q.1 = v ∨ q.2 = v).card ≤ (univ : Finset (Fin m)).card :=
    card_le_card_of_injOn _ (fun q _ => mem_coe.mpr (mem_univ _)) hinj
  rw [card_univ, Fintype.card_fin] at hcard
  exact_mod_cast hcard

theorem iteratedDeriv_const_mul_ofReal (c : ℂ) (n : ℕ) (x : ℝ) :
    iteratedDeriv (n + 1) (fun s : ℝ => c * s) x = if n = 0 then c else 0 := by
  have hd : deriv (fun s : ℝ => c * s) = fun _ => c := by
    funext s
    have := ((hasDerivAt_id s).ofReal_comp).const_mul c
    simpa using this.deriv
  rw [iteratedDeriv_succ', hd, iteratedDeriv_const]

theorem iteratedDeriv_const_mul_sq (c : ℂ) (n : ℕ) (x : ℝ) :
    iteratedDeriv (n + 1) (fun s : ℝ => c * (s : ℂ) ^ 2) x =
      if n = 0 then 2 * c * x else if n = 1 then 2 * c else 0 := by
  have hd : deriv (fun s : ℝ => c * (s : ℂ) ^ 2) = fun s : ℝ => (2 * c) * (s : ℂ) := by
    funext s
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := (hasDerivAt_id s).ofReal_comp
    have h2 : HasDerivAt (fun s : ℝ => c * (s : ℂ) ^ 2) (2 * c * s) s := by
      have := (h1.pow 2).const_mul c
      convert this using 1
      simp; ring
    exact h2.deriv
  rw [iteratedDeriv_succ', hd]
  rcases n with _ | n
  · simp
  · rw [iteratedDeriv_const_mul_ofReal]
    simp

/-- The `n`-th derivative of a finite sum of compositions with linear forms. -/
theorem iteratedFDeriv_sum_forms {ι : Type*} (s : Finset ι) (H : ι → ℝ → ℂ) (S : ι → Set ℝ)
    (hS : ∀ i, IsOpen (S i)) (hH : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (H i) (S i))
    (E : ι → (Fin m → ℝ) →L[ℝ] ℝ) {θ : Fin m → ℝ} (hθ : ∀ i ∈ s, E i θ ∈ S i) (n : ℕ)
    (v : Fin n → (Fin m → ℝ)) :
    iteratedFDeriv ℝ n (fun φ => ∑ i ∈ s, H i (E i φ)) θ v =
      ∑ i ∈ s, (∏ t, E i (v t)) • iteratedDeriv n (H i) (E i θ) := by
  have hca : ∀ i ∈ s, ContDiffAt ℝ n (fun φ => H i (E i φ)) θ := fun i hi =>
    (((hH i hi).contDiffAt ((hS i).mem_nhds (hθ i hi))).of_le (by exact_mod_cast le_top)).comp θ
      ((E i).contDiff.of_le le_top).contDiffAt
  rw [iteratedFDeriv_fun_sum_apply hca, ContinuousMultilinearMap.sum_apply]
  exact sum_congr rfl fun i hi =>
    iteratedFDeriv_comp_form_apply (hS i) (hH i hi) (E i) (hθ i hi) n v

theorem contDiffAt_sum_forms {ι : Type*} (s : Finset ι) (H : ι → ℝ → ℂ) (S : ι → Set ℝ)
    (hS : ∀ i, IsOpen (S i)) (hH : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (H i) (S i))
    (E : ι → (Fin m → ℝ) →L[ℝ] ℝ) {θ : Fin m → ℝ} (hθ : ∀ i ∈ s, E i θ ∈ S i) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun φ => ∑ i ∈ s, H i (E i φ)) θ :=
  ContDiffAt.sum fun i hi =>
    ((hH i hi).contDiffAt ((hS i).mem_nhds (hθ i hi))).comp θ ((E i).contDiff.of_le le_top).contDiffAt

/-- **[IM] (diff1), (diff2) for `R̃`**: `R̃` is smooth on `U₀`, and on `|θ_j| ≤ X ≤ 1/8` its partial derivatives obey
`max_{u₁} Σ_{u₂,…,u_t} |∂^t R̃| ≤ MRG t X`. -/
theorem rg_derivs {E : Finset (Fin m × Fin m)} {lin : Fin m → ℂ} {γ : Fin m → Fin m → ℂ} {μ : Fin m × Fin m → ℂ}
    {aL γL cL : ℝ} (h : RGHyp E lin γ μ aL γL cL) (hm : 0 < m) :
    ContDiffOn ℝ (⊤ : ℕ∞) (RG E lin γ μ) (U0 m) ∧
      ∀ X : ℝ, 0 ≤ X → X ≤ 1 / 8 → ∀ t : ℕ, ∃ dB : (Fin (t + 1) → Fin m) → ℝ,
        (∀ u θ, (∀ j, |θ j| ≤ X) → ‖pderiv (RG E lin γ μ) θ u‖ ≤ dB u) ∧
          (∀ u (π : Equiv.Perm (Fin (t + 1))), dB (u ∘ π) = dB u) ∧
          ∀ u₁, ∑ u ∈ univ.filter (fun u : Fin (t + 1) → Fin m => u 0 = u₁), dB u ≤ MRG m aL γL cL X (t + 1) := by
  have hcL0 := h.cL0
  have haL0 := h.aL0 hm
  have hγL0 := h.γL0 hm
  -- the three families of forms
  set P : Fin m → (Fin m → ℝ) →L[ℝ] ℝ := fun j => ContinuousLinearMap.proj j with hP
  set Ef : Fin m × Fin m → (Fin m → ℝ) →L[ℝ] ℝ := fun q =>
    (ContinuousLinearMap.proj q.1 : (Fin m → ℝ) →L[ℝ] ℝ) + ContinuousLinearMap.proj q.2 with hEf
  have hPapp : ∀ j θ, P j θ = θ j := fun j θ => rfl
  have hEapp : ∀ q θ, Ef q θ = θ q.1 + θ q.2 := fun q θ => by simp [hEf]
  set HL : Fin m → ℝ → ℂ := fun j s => lin j * s with hHL
  set HQ : Fin m × Fin m → ℝ → ℂ := fun p s => γ p.1 p.2 * (s : ℂ) ^ 2 with hHQ
  set H : Fin m × Fin m → ℝ → ℂ := fun q s => f3c (μ q) (s : ℂ) with hH
  have hRdec : RG E lin γ μ = fun θ => ∑ j ∈ univ, HL j (P j θ) +
      ∑ p ∈ univ, HQ p (Ef p θ) + ∑ q ∈ E, H q (Ef q θ) := by
    funext θ
    simp only [RG, hHL, hHQ, hH, hPapp, hEapp]
    push_cast
    rfl
  have hHLc : ∀ j ∈ (univ : Finset (Fin m)), ContDiffOn ℝ (⊤ : ℕ∞) (HL j) Set.univ := fun j _ =>
    (contDiff_const.mul Complex.ofRealCLM.contDiff).contDiffOn
  have hHQc : ∀ p ∈ (univ : Finset (Fin m × Fin m)), ContDiffOn ℝ (⊤ : ℕ∞) (HQ p) Set.univ := fun p _ =>
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2)).contDiffOn
  have hHan : ∀ q ∈ E, ∀ x : ℝ, |x| < 1 → AnalyticAt ℝ (H q) x := fun q hq x hx =>
    serG_analyticAt (h.coefLe hq) hcL0 (f3c_real_hasSum (h.good q hq)) hx
  have hHc : ∀ q ∈ E, ContDiffOn ℝ (⊤ : ℕ∞) (H q) (Metric.ball 0 1) := fun q hq x hx =>
    (hHan q hq x (by simpa [Real.dist_eq] using hx)).contDiffAt.contDiffWithinAt
  have hEball : ∀ q θ, (∀ j, |θ j| < 1 / 2) → Ef q θ ∈ Metric.ball (0 : ℝ) 1 := fun q θ hθ => by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, hEapp]
    exact (abs_add_le _ _).trans_lt (by linarith [hθ q.1, hθ q.2])
  have hiter : ∀ (n : ℕ) θ, (∀ j, |θ j| < 1 / 2) → ∀ v : Fin n → (Fin m → ℝ),
      iteratedFDeriv ℝ n (RG E lin γ μ) θ v =
        ∑ j ∈ univ, (∏ i, P j (v i)) • iteratedDeriv n (HL j) (P j θ) +
          ∑ p ∈ univ, (∏ i, Ef p (v i)) • iteratedDeriv n (HQ p) (Ef p θ) +
          ∑ q ∈ E, (∏ i, Ef q (v i)) • iteratedDeriv n (H q) (Ef q θ) := fun n θ hθ v => by
    have c1 := contDiffAt_sum_forms univ HL (fun _ => Set.univ) (fun _ => isOpen_univ) hHLc P
      (θ := θ) (fun _ _ => Set.mem_univ _)
    have c2 := contDiffAt_sum_forms univ HQ (fun _ => Set.univ) (fun _ => isOpen_univ) hHQc Ef
      (θ := θ) (fun _ _ => Set.mem_univ _)
    have c3 := contDiffAt_sum_forms E H (fun _ => Metric.ball 0 1) (fun _ => Metric.isOpen_ball) hHc Ef
      (θ := θ) (fun q _ => hEball q θ hθ)
    rw [hRdec, fun_iteratedFDeriv_add_apply ((c1.add c2).of_le (by exact_mod_cast le_top))
      (c3.of_le (by exact_mod_cast le_top)), ContinuousMultilinearMap.add_apply,
      fun_iteratedFDeriv_add_apply (c1.of_le (by exact_mod_cast le_top)) (c2.of_le (by exact_mod_cast le_top)),
      ContinuousMultilinearMap.add_apply,
      iteratedFDeriv_sum_forms univ HL (fun _ => Set.univ) (fun _ => isOpen_univ) hHLc P (fun _ _ => Set.mem_univ _),
      iteratedFDeriv_sum_forms univ HQ (fun _ => Set.univ) (fun _ => isOpen_univ) hHQc Ef (fun _ _ => Set.mem_univ _),
      iteratedFDeriv_sum_forms E H (fun _ => Metric.ball 0 1) (fun _ => Metric.isOpen_ball) hHc Ef
        (fun q _ => hEball q θ hθ)]
  refine ⟨fun θ hθ => ?_, fun X hX0 hX1 t => ?_⟩
  · have hθ' : ∀ j, |θ j| < 1 / 2 := fun j => (hθ j).trans (by norm_num)
    rw [hRdec]
    refine (((contDiffAt_sum_forms univ HL (fun _ => Set.univ) (fun _ => isOpen_univ) hHLc P
      (θ := θ) (fun _ _ => Set.mem_univ _)).add (contDiffAt_sum_forms univ HQ (fun _ => Set.univ)
      (fun _ => isOpen_univ) hHQc Ef (θ := θ) (fun _ _ => Set.mem_univ _))).add
      (contDiffAt_sum_forms E H (fun _ => Metric.ball 0 1) (fun _ => Metric.isOpen_ball) hHc Ef (θ := θ)
        (fun q _ => hEball q θ hθ'))).contDiffWithinAt
  set F := Fser (t + 1) (2 * X) with hF
  have hF0 : 0 ≤ F := by
    have hs := fser_hasSum (t := t + 1) (by omega) (by linarith) (by linarith : 2 * X < 1)
    have h0 := hs.nonneg fun l => by
      have : (0 : ℝ) ≤ (if 3 ≤ t + 1 + l then 1 else 0) := by split_ifs <;> norm_num
      positivity
    have h1 := mul_nonneg h0 (Nat.cast_nonneg (t + 1).factorial)
    rwa [div_mul_cancel₀ _ (by positivity)] at h1
  set ind : Fin m × Fin m → Fin m → ℝ := fun q v => (if q.1 = v then 1 else 0) + (if q.2 = v then 1 else 0)
    with hind
  have hind0 : ∀ q v, 0 ≤ ind q v := fun q v => by simp only [hind]; split_ifs <;> norm_num
  have hED : ∀ q (u : Fin (t + 1) → Fin m) i, Ef q (Pi.single (u i) 1) = ind q (u i) := fun q u i => by
    simp [hEapp, hind, Pi.single_apply]
  set cq : ℝ := if t = 0 then 4 * X else if t = 1 then 2 else 0 with hcq
  have hcq0 : 0 ≤ cq := by simp only [hcq]; split_ifs <;> linarith
  refine ⟨fun u => (if t = 0 then aL else 0) +
      ∑ p : Fin m × Fin m, (∏ i, ind p (u i)) * (‖γ p.1 p.2‖ * cq) +
      ∑ q ∈ E, (∏ i, ind q (u i)) * (cL * F), fun u θ hθ => ?_, fun u π => ?_, fun u₁ => ?_⟩
  · have hθ' : ∀ j, |θ j| < 1 / 2 := fun j => (hθ j).trans_lt (by linarith)
    unfold pderiv
    rw [hiter (t + 1) θ hθ' _]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · -- the linear part
      simp only [hHL, iteratedDeriv_const_mul_ofReal]
      split_ifs with ht
      · subst ht
        have : ∑ j ∈ univ, (∏ i : Fin 1, P j (Pi.single (u i) (1 : ℝ))) • lin j = lin (u 0) := by
          simp only [Fin.prod_univ_one, hPapp, Pi.single_apply]
          simp
        rw [this]; exact h.lin _
      · simp
    · -- the quadratic part
      refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
      rw [norm_smul]
      simp only [hED]
      rw [Real.norm_eq_abs, abs_of_nonneg (prod_nonneg fun i _ => hind0 p (u i))]
      refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hind0 p (u i))
      simp only [hHQ, iteratedDeriv_const_mul_sq]
      have hx : |Ef p θ| ≤ 2 * X := by
        rw [hEapp]; exact (abs_add_le _ _).trans (by linarith [hθ p.1, hθ p.2])
      simp only [hcq]
      split_ifs with h0 h1
      · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by norm_num]
        nlinarith [norm_nonneg (γ p.1 p.2), abs_nonneg (Ef p θ)]
      · rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith [norm_nonneg (γ p.1 p.2)]
      · simp
    · -- the edges
      refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
      rw [norm_smul]
      simp only [hED]
      rw [Real.norm_eq_abs, abs_of_nonneg (prod_nonneg fun i _ => hind0 q (u i))]
      refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hind0 q (u i))
      have hx : |Ef q θ| ≤ 2 * X := by
        rw [hEapp]; exact (abs_add_le _ _).trans (by linarith [hθ q.1, hθ q.2])
      exact serG_iteratedDeriv_le (h.coefLe hq) hcL0 (f3c_real_hasSum (h.good q hq)) (by linarith) hx
        (t + 1) (by omega)
  · simp only [Function.comp_apply]
    congr 1
    · congr 1
      exact sum_congr rfl fun p _ => by rw [Equiv.prod_comp π (fun i => ind p (u i))]
    · exact sum_congr rfl fun q _ => by rw [Equiv.prod_comp π (fun i => ind q (u i))]
  · rw [sum_filter_head u₁, sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, sum_comm (f := fun x y => (∏ i, ind y _) * _),
      sum_comm (s := (univ : Finset (Fin t → Fin m))) (t := E)]
    have hprod : ∀ q : Fin m × Fin m, ∑ w : Fin t → Fin m, (∏ i, ind q ((Fin.cons u₁ w : Fin (t + 1) → Fin m) i)) =
        ind q u₁ * 2 ^ t := fun q => by
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [← mul_sum, ← Fintype.prod_sum (fun (_ : Fin t) v => ind q v)]
      have h2 : ∑ v, ind q v = 2 := by
        simp only [hind, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]; norm_num
      rw [h2, prod_const, card_univ, Fintype.card_fin]
    simp only [← sum_mul, hprod]
    have hdeg := deg_le_of_lt E h.lt u₁
    have hγsum : ∑ p : Fin m × Fin m, ind p u₁ * 2 ^ t * (‖γ p.1 p.2‖ * cq) ≤ 2 * γL * 2 ^ t * cq := by
      have e : ∑ p : Fin m × Fin m, ind p u₁ * 2 ^ t * (‖γ p.1 p.2‖ * cq) =
          (∑ p : Fin m × Fin m, ind p u₁ * ‖γ p.1 p.2‖) * (2 ^ t * cq) := by
        rw [sum_mul]; exact sum_congr rfl fun p _ => by ring
      have e2 : ∑ p : Fin m × Fin m, ind p u₁ * ‖γ p.1 p.2‖ = ∑ k, ‖γ u₁ k‖ + ∑ j, ‖γ j u₁‖ := by
        rw [Fintype.sum_prod_type]
        simp only [hind, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
        rw [sum_comm]
        simp only [sum_ite_eq', mem_univ, ↓reduceIte]
      rw [e, e2]
      have := add_le_add (h.row u₁) (h.col u₁)
      have h2t : 0 ≤ 2 ^ t * cq := by positivity
      nlinarith
    have hfirst : ((m ^ t : ℕ) : ℝ) * (if t = 0 then aL else 0) = if t + 1 = 1 then aL else 0 := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp
      · simp [show t ≠ 0 by omega]
    unfold MRG
    rw [hfirst, show t + 1 - 1 = t by omega, ← hF]
    have hdeg' : ∑ q ∈ E, ind q u₁ ≤ m := hdeg
    have hedge : (∑ q ∈ E, ind q u₁) * 2 ^ t * (cL * F) ≤ (m : ℝ) * 2 ^ t * cL * F := by
      have := mul_le_mul_of_nonneg_right hdeg' (by positivity : (0 : ℝ) ≤ 2 ^ t * (cL * F))
      calc (∑ q ∈ E, ind q u₁) * 2 ^ t * (cL * F) = (∑ q ∈ E, ind q u₁) * (2 ^ t * (cL * F)) := by ring
        _ ≤ m * (2 ^ t * (cL * F)) := this
        _ = _ := by ring
    have hq : 2 * γL * 2 ^ t * cq = (if t + 1 = 1 then 8 * γL * X else 0) + (if t + 1 = 2 then 8 * γL else 0) := by
      simp only [hcq]
      rcases Nat.lt_or_ge t 2 with ht | ht
      · interval_cases t <;> simp <;> ring
      · simp [show t ≠ 0 by omega, show t ≠ 1 by omega, show t + 1 ≠ 2 by omega]
    have hsplit : (if t + 1 = 1 then aL + 8 * γL * X else 0) =
        (if t + 1 = 1 then aL else 0) + (if t + 1 = 1 then 8 * γL * X else 0) := by split_ifs <;> ring
    rw [hsplit]
    linarith

theorem norm_f3c_sub_le {μ : ℂ} (hμ : GoodMu μ) {z : ℂ} (hz : ‖z‖ < 1) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) {M : ℝ}
    (hM : ∀ k, 3 ≤ k → ‖tcC k μ‖ ≤ M) :
    ‖f3c μ z - ∑ k ∈ Icc 3 ℓ, tcC k μ * z ^ k‖ ≤ M * ‖z‖ ^ (ℓ + 1) / (1 - ‖z‖) := by
  have hg : HasSum (fun k : ℕ => M * ‖z‖ ^ (ℓ + 1) * ‖z‖ ^ k) (M * ‖z‖ ^ (ℓ + 1) * (1 - ‖z‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg _) hz).mul_left _
  rw [div_eq_mul_inv]
  refine (f3c_sub_hasSum hμ hz ℓ hℓ).norm_le_of_bounded hg fun k => ?_
  rw [norm_mul, norm_pow, show M * ‖z‖ ^ (ℓ + 1) * ‖z‖ ^ k = M * ‖z‖ ^ (k + (ℓ + 1)) by ring]
  exact mul_le_mul_of_nonneg_right (hM _ (by omega)) (pow_nonneg (norm_nonneg _) _)

theorem evalR_polyRG (E : Finset (Fin m × Fin m)) (lin : Fin m → ℂ) (γ : Fin m → Fin m → ℂ)
    (μ : Fin m × Fin m → ℂ) (ℓ : ℕ) (θ : Fin m → ℝ) :
    evalR θ (polyRG E lin γ μ ℓ) = ∑ j, lin j * θ j + ∑ p : Fin m × Fin m, γ p.1 p.2 * ((θ p.1 : ℂ) + θ p.2) ^ 2 +
      ∑ q ∈ E, ∑ k ∈ Icc 3 ℓ, tcC k (μ q) * ((θ q.1 : ℂ) + θ q.2) ^ k := by
  unfold evalR polyRG
  simp only [map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]

theorem card_le_sq (E : Finset (Fin m × Fin m)) : (E.card : ℝ) ≤ (m : ℝ) ^ 2 := by
  have : E.card ≤ m ^ 2 := by
    calc E.card ≤ (univ : Finset (Fin m × Fin m)).card := card_le_univ _
      _ = m ^ 2 := by simp [sq]
  exact_mod_cast this

theorem sum_gamma_le {γ : Fin m → Fin m → ℂ} {γL : ℝ} (hrow : ∀ j, ∑ k, ‖γ j k‖ ≤ γL) :
    ∑ p : Fin m × Fin m, ‖γ p.1 p.2‖ ≤ m * γL := by
  rw [Fintype.sum_prod_type]
  calc ∑ j, ∑ k, ‖γ j k‖ ≤ ∑ _j : Fin m, γL := sum_le_sum fun j _ => hrow j
    _ = m * γL := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Series truncation for `R̃`**: for `|θ_j| ≤ X ≤ 1/8`, `|R̃(θ)| ≤ RmaxG` and `|R̃(θ) − R̃_ℓ(θ)| ≤ RdeltaG ℓ`. -/
theorem rg_poly_bounds {E : Finset (Fin m × Fin m)} {lin : Fin m → ℂ} {γ : Fin m → Fin m → ℂ}
    {μ : Fin m × Fin m → ℂ} {aL γL cL : ℝ} (h : RGHyp E lin γ μ aL γL cL) (hm : 0 < m) {X : ℝ} (hX0 : 0 ≤ X)
    (hX1 : X ≤ 1 / 8) (θ : Fin m → ℝ) (hθ : ∀ j, |θ j| ≤ X) (ℓ : ℕ) (hℓ : 3 ≤ ℓ) :
    ‖RG E lin γ μ θ‖ ≤ RmaxG m aL γL cL X ∧
      ‖RG E lin γ μ θ - evalR θ (polyRG E lin γ μ ℓ)‖ ≤ RdeltaG m cL X ℓ := by
  have hcL0 := h.cL0
  have haL0 := h.aL0 hm
  have hγL0 := h.γL0 hm
  have hX2 : 2 * X < 1 := by linarith
  have h12 : 0 < 1 - 2 * X := by linarith
  have hz : ∀ q : Fin m × Fin m, ‖((θ q.1 : ℂ) + θ q.2)‖ ≤ 2 * X := fun q => by
    rw [show ((θ q.1 : ℂ) + θ q.2) = ((θ q.1 + θ q.2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by linarith [hθ q.1, hθ q.2])
  have hedge : ∀ q ∈ E, ∀ ℓ', 2 ≤ ℓ' →
      ‖f3c (μ q) ((θ q.1 + θ q.2 : ℝ) : ℂ) - ∑ k ∈ Icc 3 ℓ', tcC k (μ q) * ((θ q.1 : ℂ) + θ q.2) ^ k‖ ≤
        cL * (2 * X) ^ (ℓ' + 1) / (1 - 2 * X) := fun q hq ℓ' hℓ' => by
    have hzq := hz q
    push_cast
    refine (norm_f3c_sub_le (h.good q hq) (by linarith) ℓ' hℓ' fun k hk => h.coef q hq k hk).trans ?_
    rw [mul_div_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hcL0
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hzq _) h12 (by linarith)
  have hnn : ∀ ℓ', 0 ≤ cL * (2 * X) ^ (ℓ' + 1) / (1 - 2 * X) := fun ℓ' => by positivity
  have hsum_edges : ∀ ℓ', 2 ≤ ℓ' →
      ‖∑ q ∈ E, (f3c (μ q) ((θ q.1 + θ q.2 : ℝ) : ℂ) -
          ∑ k ∈ Icc 3 ℓ', tcC k (μ q) * ((θ q.1 : ℂ) + θ q.2) ^ k)‖ ≤
        (m : ℝ) ^ 2 * (cL * (2 * X) ^ (ℓ' + 1) / (1 - 2 * X)) := fun ℓ' hℓ' => by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun q hq => hedge q hq ℓ' hℓ').trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_le_sq E) (hnn ℓ')
  constructor
  · have hlin : ‖∑ j, lin j * (θ j : ℂ)‖ ≤ m * aL * X := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j, ‖lin j * (θ j : ℂ)‖ ≤ ∑ _j : Fin m, aL * X := sum_le_sum fun j _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (h.lin j) (hθ j) (abs_nonneg _) haL0
        _ = m * aL * X := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hquad : ‖∑ p : Fin m × Fin m, γ p.1 p.2 * ((θ p.1 : ℂ) + θ p.2) ^ 2‖ ≤ 4 * m * γL * X ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ p : Fin m × Fin m, ‖γ p.1 p.2 * ((θ p.1 : ℂ) + θ p.2) ^ 2‖
          ≤ ∑ p : Fin m × Fin m, ‖γ p.1 p.2‖ * (2 * X) ^ 2 := sum_le_sum fun p _ => by
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hz p) 2) (norm_nonneg _)
        _ = (∑ p : Fin m × Fin m, ‖γ p.1 p.2‖) * (2 * X) ^ 2 := by rw [sum_mul]
        _ ≤ (m * γL) * (2 * X) ^ 2 := mul_le_mul_of_nonneg_right (sum_gamma_le h.row) (by positivity)
        _ = 4 * m * γL * X ^ 2 := by ring
    have hf3 := hsum_edges 2 le_rfl
    simp only [show Icc 3 2 = (∅ : Finset ℕ) by rfl, sum_empty, sub_zero] at hf3
    unfold RG RmaxG
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) hf3).trans ?_
    have : (m : ℝ) ^ 2 * (cL * (2 * X) ^ (2 + 1) / (1 - 2 * X)) = (m : ℝ) ^ 2 * cL * (2 * X) ^ 3 / (1 - 2 * X) := by
      ring
    linarith
  · rw [evalR_polyRG]
    unfold RG RdeltaG
    rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
    refine (hsum_edges ℓ (by omega)).trans (le_of_eq ?_)
    ring

/-- **Growth of `R̃_ℓ(T′φ)`**: `|R̃_ℓ(T′φ)| ≤ m² (a_L K + 4γ_L K² + c_L ℓ (2K + 1)^ℓ)(1 + ‖φ‖_∞)^ℓ` for `ℓ ≥ 2`. -/
theorem evalR_polyRG_le {E : Finset (Fin m × Fin m)} {lin : Fin m → ℂ} {γ : Fin m → Fin m → ℂ}
    {μ : Fin m × Fin m → ℂ} {aL γL cL : ℝ} (h : RGHyp E lin γ μ aL γL cL) (hm : 0 < m)
    {T : Matrix (Fin m) (Fin m) ℝ} {K : ℝ} (hK : 0 ≤ K) (hrow : ∀ j, ∑ k, |T j k| ≤ K) (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (φ : Fin m → ℝ) :
    ‖evalR (T *ᵥ φ) (polyRG E lin γ μ ℓ)‖ ≤
      (m : ℝ) ^ 2 * (aL * K + 4 * γL * K ^ 2 + cL * ℓ * (2 * K + 1) ^ ℓ) * (1 + ‖φ‖) ^ ℓ := by
  have hcL := h.cL0
  have haL0 := h.aL0 hm
  have hγL0 := h.γL0 hm
  set M := ‖φ‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hθ : ∀ j, |(T *ᵥ φ) j| ≤ K * M := fun j => by
    calc |(T *ᵥ φ) j| = |∑ k, T j k * φ k| := rfl
      _ ≤ ∑ k, |T j k| * M := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm φ k) (abs_nonneg _))
      _ = (∑ k, |T j k|) * M := by rw [sum_mul]
      _ ≤ K * M := mul_le_mul_of_nonneg_right (hrow j) hM0
  have hbase : 1 ≤ (2 * K + 1) * (1 + M) := by nlinarith
  have h1M : 1 ≤ 1 + M := by linarith
  have hpowM : (1 + M) ≤ (1 + M) ^ ℓ := le_self_pow₀ h1M (by omega)
  have hpowM2 : (1 + M) ^ 2 ≤ (1 + M) ^ ℓ := pow_le_pow_right₀ h1M hℓ
  have hz : ∀ q : Fin m × Fin m, ‖(((T *ᵥ φ) q.1 : ℂ) + (T *ᵥ φ) q.2)‖ ≤ 2 * K * M := fun q => by
    rw [show (((T *ᵥ φ) q.1 : ℂ) + (T *ᵥ φ) q.2) = (((T *ᵥ φ) q.1 + (T *ᵥ φ) q.2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    calc |(T *ᵥ φ) q.1 + (T *ᵥ φ) q.2| ≤ K * M + K * M := (abs_add_le _ _).trans (add_le_add (hθ _) (hθ _))
      _ = 2 * K * M := by ring
  rw [evalR_polyRG]
  have hlin : ‖∑ j, lin j * ((T *ᵥ φ) j : ℂ)‖ ≤ m * (aL * (K * M)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖lin j * ((T *ᵥ φ) j : ℂ)‖ ≤ ∑ _j : Fin m, aL * (K * M) := sum_le_sum fun j _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (h.lin j) (hθ j) (abs_nonneg _) haL0
      _ = m * (aL * (K * M)) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hquad : ‖∑ p : Fin m × Fin m, γ p.1 p.2 * (((T *ᵥ φ) p.1 : ℂ) + (T *ᵥ φ) p.2) ^ 2‖ ≤
      m * γL * (2 * K * M) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p : Fin m × Fin m, ‖γ p.1 p.2 * (((T *ᵥ φ) p.1 : ℂ) + (T *ᵥ φ) p.2) ^ 2‖
        ≤ ∑ p : Fin m × Fin m, ‖γ p.1 p.2‖ * (2 * K * M) ^ 2 := sum_le_sum fun p _ => by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hz p) 2) (norm_nonneg _)
      _ = (∑ p : Fin m × Fin m, ‖γ p.1 p.2‖) * (2 * K * M) ^ 2 := by rw [sum_mul]
      _ ≤ m * γL * (2 * K * M) ^ 2 := mul_le_mul_of_nonneg_right (sum_gamma_le h.row) (by positivity)
  have hterm : ∀ q ∈ E, ∀ k ∈ Icc 3 ℓ,
      ‖tcC k (μ q) * (((T *ᵥ φ) q.1 : ℂ) + (T *ᵥ φ) q.2) ^ k‖ ≤ cL * ((2 * K + 1) ^ ℓ * (1 + M) ^ ℓ) :=
    fun q hq k hk => by
    have hk := mem_Icc.mp hk
    rw [norm_mul, norm_pow]
    have hz' : ‖(((T *ᵥ φ) q.1 : ℂ) + (T *ᵥ φ) q.2)‖ ≤ (2 * K + 1) * (1 + M) :=
      (hz q).trans (by nlinarith)
    calc ‖tcC k (μ q)‖ * ‖(((T *ᵥ φ) q.1 : ℂ) + (T *ᵥ φ) q.2)‖ ^ k
        ≤ cL * ((2 * K + 1) * (1 + M)) ^ k := mul_le_mul (h.coef q hq k hk.1)
          (pow_le_pow_left₀ (norm_nonneg _) hz' _) (by positivity) hcL
      _ ≤ cL * ((2 * K + 1) * (1 + M)) ^ ℓ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hk.2) hcL
      _ = cL * ((2 * K + 1) ^ ℓ * (1 + M) ^ ℓ) := by rw [mul_pow]
  have hcardI : ((Icc 3 ℓ).card : ℝ) ≤ ℓ := by
    have : (Icc 3 ℓ).card ≤ ℓ := by rw [Nat.card_Icc]; omega
    exact_mod_cast this
  have hedges : ‖∑ q ∈ E, ∑ k ∈ Icc 3 ℓ, tcC k (μ q) * (((T *ᵥ φ) q.1 : ℂ) + (T *ᵥ φ) q.2) ^ k‖ ≤
      (m : ℝ) ^ 2 * (ℓ * (cL * ((2 * K + 1) ^ ℓ * (1 + M) ^ ℓ))) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ q ∈ E, ‖∑ k ∈ Icc 3 ℓ, tcC k (μ q) * (((T *ᵥ φ) q.1 : ℂ) + (T *ᵥ φ) q.2) ^ k‖
        ≤ ∑ _q ∈ E, (ℓ * (cL * ((2 * K + 1) ^ ℓ * (1 + M) ^ ℓ))) := sum_le_sum fun q hq => by
          refine (norm_sum_le _ _).trans ?_
          refine (sum_le_sum fun k hk => hterm q hq k hk).trans ?_
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcardI (by positivity)
      _ ≤ (m : ℝ) ^ 2 * (ℓ * (cL * ((2 * K + 1) ^ ℓ * (1 + M) ^ ℓ))) := by
          rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (card_le_sq E) (by positivity)
  have hm2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hlin hquad)) hedges).trans ?_)
  have e1 : (m : ℝ) * (aL * (K * M)) ≤ (m : ℝ) ^ 2 * (aL * K) * (1 + M) ^ ℓ := by
    have : aL * (K * M) ≤ aL * K * (1 + M) ^ ℓ := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg haL0 hK)
    calc (m : ℝ) * (aL * (K * M)) ≤ (m : ℝ) ^ 2 * (aL * (K * M)) :=
          mul_le_mul_of_nonneg_right hm2 (by positivity)
      _ ≤ (m : ℝ) ^ 2 * (aL * K * (1 + M) ^ ℓ) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have e2 : (m : ℝ) * γL * (2 * K * M) ^ 2 ≤ (m : ℝ) ^ 2 * (4 * γL * K ^ 2) * (1 + M) ^ ℓ := by
    have hMM : M ^ 2 ≤ (1 + M) ^ ℓ := (pow_le_pow_left₀ hM0 (by linarith) 2).trans hpowM2
    calc (m : ℝ) * γL * (2 * K * M) ^ 2 = (m : ℝ) * (4 * γL * K ^ 2) * M ^ 2 := by ring
      _ ≤ (m : ℝ) ^ 2 * (4 * γL * K ^ 2) * (1 + M) ^ ℓ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hm2 (by positivity)) hMM (by positivity) (by positivity)
  nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + M) ℓ, sq_nonneg (m : ℝ)]

end MainAux

end RegularSampling.IM
