/-
  [IM] layer L4 (§2): cumulants of polynomials in Gaussian variables.
  `Y ~ N(0, S)` on `Fin n`, `Y_jk = τ^{1/2}(Y_j + Y_k)` (so `Y_jj = 2τ^{1/2} Y_j`), and
  `P = Σ_j c¹_jj Y_jj + Σ_{j≤k} c²_jk Y_jk² + Σ_{ℓ=3}^{ℓ̂} Σ_{j<k} c^{(ℓ)}_jk Y_jk^ℓ` (`pairPoly`).
  The cumulants `κ_r(P(Y))` are computed from the Wick moments `gaussExp S (P^s)` (which are the Gaussian moments,
  `GaussAux.gaussExp_mul_integral`).
  Leaves: [IM] Theorem `maxcumcor` (via Theorem `cums` and Lemma `exactcum`) and Theorem `cumdiff` for a common
  covariance (`μ = 0`), with existential constants (explicit ones: notes/im_explicit.md, Lemmas EC and ECD).
-/
import RegularSampling.Analysis.IMProof.Gauss

namespace RegularSampling.IM

namespace CumAux

open Finset MvPolynomial

/-- The cumulants `κ_r(P(Y))`, `Y ~ N(0, S)`, from the Wick moments `gaussExp S (P^s)`. -/
noncomputable def kappaPoly {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (P : MvPolynomial (Fin n) ℂ) : ℕ → ℂ :=
  cumulant fun s => gaussExp S (P ^ s)

/-- [IM] (covarbounds) for `Y_jk = τ^{1/2}(Y_j + Y_k)` with `Cov(Y) = S`: `|Cov(Y_jk, Y_uv)| ≤ A` if
`{j, k} ∩ {u, v} ≠ ∅`, and `≤ A/n` otherwise. -/
def CovBounds {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (τ A : ℝ) : Prop :=
  ∀ j k u v : Fin n, |τ * (S j u + S j v + S k u + S k v)| ≤ if j = u ∨ j = v ∨ k = u ∨ k = v then A else A / n

/-- `Y_jk = τ^{1/2}(X_j + X_k)`. -/
noncomputable def Yv {n : ℕ} (τ : ℝ) (j k : Fin n) : MvPolynomial (Fin n) ℂ :=
  C ((Real.sqrt τ : ℝ) : ℂ) * (X j + X k)

/-- [IM]'s `Y = Σ_j c¹_jj Y_jj + Σ_{j≤k} c²_jk Y_jk² + Σ_{ℓ=3}^{ℓ̂} Σ_{j<k} c^{(ℓ)}_jk Y_jk^ℓ` (Theorem `maxcumcor`). -/
noncomputable def pairPoly {n : ℕ} (τ : ℝ) (ℓhat : ℕ) (c : ℕ → Fin n → Fin n → ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ j, C (c 1 j j) * Yv τ j j + ∑ j, ∑ k ∈ univ.filter (j ≤ ·), C (c 2 j k) * Yv τ j k ^ 2 +
    ∑ ℓ ∈ Icc 3 ℓhat, ∑ j, ∑ k ∈ univ.filter (j < ·), C (c ℓ j k) * Yv τ j k ^ ℓ

/-- The coefficient bounds of [IM] Theorem `maxcumcor`: `|c¹_jj| ≤ n C₁`, `|c²_jj| ≤ n C₂`, `|c²_jk| ≤ C₂` and
`|c^{(ℓ)}_jk| ≤ C_ℓ` for `j < k`, `3 ≤ ℓ ≤ ℓ̂`. -/
def CoefBounds {n : ℕ} (ℓhat : ℕ) (c : ℕ → Fin n → Fin n → ℂ) (Cb : ℕ → ℝ) : Prop :=
  (∀ j, ‖c 1 j j‖ ≤ n * Cb 1) ∧ (∀ j, ‖c 2 j j‖ ≤ n * Cb 2) ∧ (∀ j k, j < k → ‖c 2 j k‖ ≤ Cb 2) ∧
    ∀ ℓ ∈ Icc 3 ℓhat, ∀ j k, j < k → ‖c ℓ j k‖ ≤ Cb ℓ

/-- `M` bounds `(Π_i C_{ℓ_i}) · w(ℓ⃗)` over all `ℓ⃗ ∈ [1, ℓ̂]^r` with `Σ_i ℓ_i` even. -/
def ProdBound (r ℓhat : ℕ) (Cb : ℕ → ℝ) (w : (Fin r → ℕ) → ℝ) (M : ℝ) : Prop :=
  ∀ ℓv : Fin r → ℕ, (∀ i, 1 ≤ ℓv i ∧ ℓv i ≤ ℓhat) → Even (∑ i, ℓv i) → (∏ i, Cb (ℓv i)) * w ℓv ≤ M

/-- **[IM] Theorem `maxcumcor`**: `|κ_r(Y)| = O(n^{r+1}) max_{ℓ⃗} C_{ℓ_1} ⋯ C_{ℓ_r}`, the maximum over `ℓ⃗ ∈ [1, ℓ̂]^r` with
even sum; the constant depends only on `r`, `ℓ̂` and the covariance constant `A`. -/
theorem maxcumcor (r ℓhat : ℕ) (hr : 1 ≤ r) (A : ℝ) :
    ∃ K : ℝ, ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (c : ℕ → Fin n → Fin n → ℂ) (Cb : ℕ → ℝ) (M : ℝ),
      1 ≤ n → S.PosDef → 0 < τ → CovBounds S τ A → (∀ ℓ, 0 ≤ Cb ℓ) → CoefBounds ℓhat c Cb →
        ProdBound r (max ℓhat 2) Cb (fun _ => 1) M →
          ‖kappaPoly S (pairPoly τ ℓhat c) r‖ ≤ K * (n : ℝ) ^ (r + 1) * M := by
  sorry

/-- **[IM] Theorem `cumdiff`** for a common covariance (`μ = 0` there): if the coefficients of `Y` and `Ỹ` differ by
`Σ_j |Δc¹_jj| ≤ μ₁ n² C₁`, `Σ_j |Δc²_jj| ≤ μ₂ n² C₂` and `Σ_{j<k} |Δc^{(ℓ)}_jk| ≤ μ_ℓ n² C_ℓ` (`2 ≤ ℓ ≤ ℓ̂`), then
`|κ_r(Y) − κ_r(Ỹ)| = O(n^{r+1}) max_{ℓ⃗} C_{ℓ_1} ⋯ C_{ℓ_r} Σ_i μ_{ℓ_i}`. -/
theorem cumdiff_coef (r ℓhat : ℕ) (hr : 1 ≤ r) (A : ℝ) :
    ∃ K : ℝ, ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (c c' : ℕ → Fin n → Fin n → ℂ) (Cb μ : ℕ → ℝ)
      (M : ℝ), 1 ≤ n → S.PosDef → 0 < τ → CovBounds S τ A → (∀ ℓ, 0 ≤ Cb ℓ) → (∀ ℓ, 0 ≤ μ ℓ) →
        CoefBounds ℓhat c Cb → CoefBounds ℓhat c' Cb →
        ∑ j, ‖c 1 j j - c' 1 j j‖ ≤ μ 1 * (n : ℝ) ^ 2 * Cb 1 →
        ∑ j, ‖c 2 j j - c' 2 j j‖ ≤ μ 2 * (n : ℝ) ^ 2 * Cb 2 →
        (∀ ℓ ∈ Icc 2 ℓhat, ∑ j, ∑ k ∈ univ.filter (j < ·), ‖c ℓ j k - c' ℓ j k‖ ≤ μ ℓ * (n : ℝ) ^ 2 * Cb ℓ) →
        ProdBound r (max ℓhat 2) Cb (fun ℓv => ∑ i, μ (ℓv i)) M →
          ‖kappaPoly S (pairPoly τ ℓhat c) r - kappaPoly S (pairPoly τ ℓhat c') r‖ ≤
            K * (n : ℝ) ^ (r + 1) * M := by
  sorry

/-- Bounds for the moment–cumulant recursion, by induction on `r`: `|κ'_s| ≤ A M^s` and `|κ_s − κ'_s| ≤ c δ M^s` for
`s ≤ r`, from `κ_{r+1} = μ_{r+1} − Σ_{i<r} C(r,i) κ_{i+1} μ_{r−i}` and `C(r,i) ≤ 2^r`. -/
theorem cumulant_bounds (r : ℕ) : ∃ A c : ℝ, 0 ≤ A ∧ 0 ≤ c ∧ ∀ (μ μ' : ℕ → ℂ) (M δ : ℝ), 1 ≤ M → 0 ≤ δ →
    (∀ s ∈ Finset.Icc 1 r, ‖μ s‖ ≤ M ^ s) → (∀ s ∈ Finset.Icc 1 r, ‖μ' s‖ ≤ M ^ s) →
    (∀ s ∈ Finset.Icc 1 r, ‖μ s - μ' s‖ ≤ δ * M ^ s) →
      ∀ s ≤ r, ‖cumulant μ' s‖ ≤ A * M ^ s ∧ ‖cumulant μ s - cumulant μ' s‖ ≤ c * δ * M ^ s := by
  induction r with
  | zero =>
    refine ⟨0, 0, le_rfl, le_rfl, fun μ μ' M δ _ _ _ _ _ s hs => ?_⟩
    obtain rfl : s = 0 := by omega
    simp [cumulant]
  | succ r ih =>
    obtain ⟨A, c, hA, hc, h⟩ := ih
    refine ⟨max A (1 + r * 2 ^ r * A), max c (1 + r * 2 ^ r * (c + A)), le_max_of_le_left hA,
      le_max_of_le_left hc, fun μ μ' M δ hM hδ h1 h2 h3 s hs => ?_⟩
    have hsub : ∀ s ∈ Finset.Icc 1 r, s ∈ Finset.Icc 1 (r + 1) := fun s hs => by
      simp only [Finset.mem_Icc] at hs ⊢; omega
    have hr := h μ μ' M δ hM hδ (fun s hs => h1 s (hsub s hs)) (fun s hs => h2 s (hsub s hs))
      (fun s hs => h3 s (hsub s hs))
    have hM0 : 0 ≤ M := by linarith
    rcases Nat.lt_or_ge s (r + 1) with hs' | hs'
    · obtain ⟨hb, hd⟩ := hr s (by omega)
      refine ⟨hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hM0 _)), hd.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ) (pow_nonneg hM0 _)
    · obtain rfl : s = r + 1 := by omega
      have hmem : ∀ i : Fin r, r - (i : ℕ) ∈ Finset.Icc 1 (r + 1) := fun i => by
        simp only [Finset.mem_Icc]; omega
      have hlast : r + 1 ∈ Finset.Icc 1 (r + 1) := by simp
      have hpow : ∀ i : Fin r, M ^ ((i : ℕ) + 1) * M ^ (r - (i : ℕ)) = M ^ (r + 1) := fun i => by
        rw [← pow_add]; congr 1; omega
      have hchn : ∀ i : Fin r, ‖(Nat.choose r i : ℂ)‖ ≤ 2 ^ r := fun i => by
        rw [Complex.norm_natCast]; exact_mod_cast Nat.choose_le_two_pow r i
      have hMr : 0 ≤ M ^ (r + 1) := pow_nonneg hM0 _
      rw [cumulant, cumulant]
      constructor
      · have hterm : ∀ i : Fin r, ‖(Nat.choose r i : ℂ) * cumulant μ' (i + 1) * μ' (r - i)‖ ≤
            2 ^ r * A * M ^ (r + 1) := fun i => by
          rw [norm_mul, norm_mul, ← hpow i]
          have hk := (hr (i + 1) (by omega)).1
          have hm := h2 (r - i) (hmem i)
          calc ‖(Nat.choose r i : ℂ)‖ * ‖cumulant μ' (i + 1)‖ * ‖μ' (r - i)‖
              ≤ 2 ^ r * (A * M ^ ((i : ℕ) + 1)) * M ^ (r - (i : ℕ)) := by
                gcongr
                · exact hchn i
              _ = 2 ^ r * A * (M ^ ((i : ℕ) + 1) * M ^ (r - (i : ℕ))) := by ring
        calc _ ≤ ‖μ' (r + 1)‖ + ‖∑ i : Fin r, (Nat.choose r i : ℂ) * cumulant μ' (i + 1) * μ' (r - i)‖ :=
              norm_sub_le _ _
          _ ≤ M ^ (r + 1) + ∑ _i : Fin r, 2 ^ r * A * M ^ (r + 1) :=
              add_le_add (h2 (r + 1) hlast) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hterm i))
          _ = (1 + r * 2 ^ r * A) * M ^ (r + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hMr
      · have hterm : ∀ i : Fin r, ‖(Nat.choose r i : ℂ) * cumulant μ (i + 1) * μ (r - i) -
            (Nat.choose r i : ℂ) * cumulant μ' (i + 1) * μ' (r - i)‖ ≤ 2 ^ r * (c + A) * δ * M ^ (r + 1) := fun i => by
          have e : (Nat.choose r i : ℂ) * cumulant μ (i + 1) * μ (r - i) -
              (Nat.choose r i : ℂ) * cumulant μ' (i + 1) * μ' (r - i) =
              (Nat.choose r i : ℂ) * ((cumulant μ (i + 1) - cumulant μ' (i + 1)) * μ (r - i) +
                cumulant μ' (i + 1) * (μ (r - i) - μ' (r - i))) := by ring
          rw [e, norm_mul]
          have hk := hr (i + 1) (by omega)
          have hm := h1 (r - i) (hmem i)
          have hm3 := h3 (r - i) (hmem i)
          have h4 : ‖(cumulant μ (i + 1) - cumulant μ' (i + 1)) * μ (r - i) +
              cumulant μ' (i + 1) * (μ (r - i) - μ' (r - i))‖ ≤ (c + A) * δ * M ^ (r + 1) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, ← hpow i]
            have e1 := mul_le_mul hk.2 hm (norm_nonneg _) (by positivity)
            have e2 := mul_le_mul hk.1 hm3 (norm_nonneg _) (by positivity)
            nlinarith
          calc _ ≤ 2 ^ r * ((c + A) * δ * M ^ (r + 1)) := mul_le_mul (hchn i) h4 (norm_nonneg _) (by positivity)
            _ = _ := by ring
        rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
        calc _ ≤ ‖μ (r + 1) - μ' (r + 1)‖ + ‖∑ i : Fin r, ((Nat.choose r i : ℂ) * cumulant μ (i + 1) * μ (r - i) -
              (Nat.choose r i : ℂ) * cumulant μ' (i + 1) * μ' (r - i))‖ := norm_sub_le _ _
          _ ≤ δ * M ^ (r + 1) + ∑ _i : Fin r, 2 ^ r * (c + A) * δ * M ^ (r + 1) :=
              add_le_add (h3 (r + 1) hlast) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hterm i))
          _ = (1 + r * 2 ^ r * (c + A)) * δ * M ^ (r + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **Cumulants are Lipschitz in the moments**: if `|μ_s|, |μ'_s| ≤ M^s` and `|μ_s − μ'_s| ≤ δ M^s` for `1 ≤ s ≤ r`
(`M ≥ 1`), then `|κ_r − κ'_r| ≤ c_r δ M^r`. (Each `κ_r` is a polynomial of weighted degree `r` in `μ_1, …, μ_r`.) -/
theorem cumulant_lip (r : ℕ) :
    ∃ c : ℝ, ∀ (μ μ' : ℕ → ℂ) (M δ : ℝ), 1 ≤ M → 0 ≤ δ → (∀ s ∈ Finset.Icc 1 r, ‖μ s‖ ≤ M ^ s) →
      (∀ s ∈ Finset.Icc 1 r, ‖μ' s‖ ≤ M ^ s) → (∀ s ∈ Finset.Icc 1 r, ‖μ s - μ' s‖ ≤ δ * M ^ s) →
        ‖cumulant μ r - cumulant μ' r‖ ≤ c * δ * M ^ r := by
  obtain ⟨A, c, -, -, h⟩ := cumulant_bounds r
  exact ⟨c, fun μ μ' M δ hM hδ h1 h2 h3 => (h μ μ' M δ hM hδ h1 h2 h3 r le_rfl).2⟩

/-! ### Linearity of `gaussExp`; the first cumulant -/

theorem gaussExp_eq_sum {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (P : MvPolynomial (Fin n) ℂ) (s : Finset (Fin n →₀ ℕ))
    (hs : P.support ⊆ s) :
    gaussExp S P = ∑ e ∈ s, P.coeff e *
      wick S ((Finset.univ : Finset (Fin n)).toList.flatMap fun j => List.replicate (e j) j) := by
  unfold gaussExp
  refine sum_subset hs fun e _ he => ?_
  rw [MvPolynomial.notMem_support_iff.1 he, zero_mul]

theorem gaussExp_add {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (P Q : MvPolynomial (Fin n) ℂ) :
    gaussExp S (P + Q) = gaussExp S P + gaussExp S Q := by
  classical
  rw [gaussExp_eq_sum S (P + Q) (P.support ∪ Q.support) support_add,
    gaussExp_eq_sum S P (P.support ∪ Q.support) subset_union_left,
    gaussExp_eq_sum S Q (P.support ∪ Q.support) subset_union_right, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [show (P + Q).coeff e = P.coeff e + Q.coeff e from rfl, add_mul]

theorem length_flat {n : ℕ} (e : Fin n →₀ ℕ) :
    ((Finset.univ : Finset (Fin n)).toList.flatMap fun j => List.replicate (e j) j).length = ∑ j, e j := by
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  exact Finset.sum_map_toList _ _

theorem gaussExp_C_mul_X {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (c : ℂ) (j : Fin n) :
    gaussExp S (C c * X j) = 0 := by
  classical
  rw [gaussExp_eq_sum S _ {Finsupp.single j 1} (by
    intro e he
    rw [mem_singleton]
    by_contra h
    rw [MvPolynomial.mem_support_iff, coeff_C_mul, coeff_X] at he
    simp [h] at he), sum_singleton]
  have hl : ((Finset.univ : Finset (Fin n)).toList.flatMap fun k => List.replicate (Finsupp.single j 1 k) k).length
      = 1 := by
    rw [length_flat]; simp
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hl
  rw [hx, GaussAux.wick_cons]
  simp

theorem kappaPoly_one {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (P : MvPolynomial (Fin n) ℂ) :
    kappaPoly S P 1 = gaussExp S P := by
  rw [kappaPoly, cumulant]; simp

end CumAux

end RegularSampling.IM
