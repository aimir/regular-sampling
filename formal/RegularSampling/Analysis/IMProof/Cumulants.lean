/-
  [IM] layer L4 (§2): cumulants of polynomials in Gaussian variables.
  `Y ~ N(0, S)` on `Fin n`, `Y_jk = τ^{1/2}(Y_j + Y_k)` (so `Y_jj = 2τ^{1/2} Y_j`), and
  `P = Σ_j c¹_jj Y_jj + Σ_{j≤k} c²_jk Y_jk² + Σ_{ℓ=3}^{ℓ̂} Σ_{j<k} c^{(ℓ)}_jk Y_jk^ℓ` (`pairPoly`).
  The cumulants `κ_r(P(Y))` are computed from the Wick moments `gaussExp S (P^s)` (which are the Gaussian moments,
  `GaussAux.gaussExp_mul_integral`).
  Leaves: [IM] Theorem `maxcumcor` (via Theorem `cums` and Lemma `exactcum`) and Theorem `cumdiff` for a common
  covariance (`μ = 0`), with existential constants (explicit ones: notes/im_explicit.md, Lemmas EC and ECD).
-/
import RegularSampling.Analysis.IMProof.CumBound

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

/-! ### `pairPoly` as a sum of products of linear forms -/

/-- The coefficient vector of `Y_jk = τ^{1/2}(X_j + X_k)`. -/
noncomputable def bvec {n : ℕ} (τ : ℝ) (p : Fin n × Fin n) : Fin n → ℂ :=
  fun m => ((Real.sqrt τ : ℝ) : ℂ) * ((if m = p.1 then 1 else 0) + (if m = p.2 then 1 else 0))

theorem Yv_eq_linF {n : ℕ} (τ : ℝ) (j k : Fin n) : Yv τ j k = linF (bvec τ (j, k)) := by
  unfold Yv linF bvec
  simp only [map_mul, map_add, mul_add, add_mul, sum_add_distrib, apply_ite C, map_one, map_zero]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]

theorem covL_bvec {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (p q : Fin n × Fin n) :
    covL S (bvec τ p) (bvec τ q) = ((τ * (S p.1 q.1 + S p.1 q.2 + S p.2 q.1 + S p.2 q.2) : ℝ) : ℂ) := by
  unfold covL bvec
  have hs : ((Real.sqrt τ : ℝ) : ℂ) * ((Real.sqrt τ : ℝ) : ℂ) = (τ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hτ]
  simp only [mul_add, add_mul, sum_add_distrib, ite_mul, mul_ite, mul_one, one_mul, mul_zero, zero_mul,
    sum_ite_eq', sum_ite_eq, mem_univ, if_true]
  push_cast
  linear_combination ((S p.1 q.1 : ℂ) + S p.1 q.2 + S p.2 q.1 + S p.2 q.2) * hs

/-- The coefficient of `Y_p^ℓ` in `pairPoly` (zero for pairs or degrees that do not occur). -/
def coefW {n : ℕ} (ℓhat : ℕ) (c : ℕ → Fin n → Fin n → ℂ) (ℓ : ℕ) (p : Fin n × Fin n) : ℂ :=
  if ℓ = 1 then (if p.1 = p.2 then c 1 p.1 p.2 else 0)
  else if ℓ = 2 then (if p.1 ≤ p.2 then c 2 p.1 p.2 else 0)
  else if 3 ≤ ℓ ∧ ℓ ≤ ℓhat then (if p.1 < p.2 then c ℓ p.1 p.2 else 0) else 0

theorem coefW_one {n : ℕ} (ℓhat : ℕ) (c : ℕ → Fin n → Fin n → ℂ) (p : Fin n × Fin n) :
    coefW ℓhat c 1 p = if p.1 = p.2 then c 1 p.1 p.2 else 0 := by simp [coefW]

theorem coefW_two {n : ℕ} (ℓhat : ℕ) (c : ℕ → Fin n → Fin n → ℂ) (p : Fin n × Fin n) :
    coefW ℓhat c 2 p = if p.1 ≤ p.2 then c 2 p.1 p.2 else 0 := by simp [coefW]

theorem coefW_high {n : ℕ} {ℓhat ℓ : ℕ} (c : ℕ → Fin n → Fin n → ℂ) (hℓ : ℓ ∈ Icc 3 ℓhat) (p : Fin n × Fin n) :
    coefW ℓhat c ℓ p = if p.1 < p.2 then c ℓ p.1 p.2 else 0 := by
  obtain ⟨h3, h4⟩ := mem_Icc.1 hℓ
  simp [coefW, show ℓ ≠ 1 by omega, show ℓ ≠ 2 by omega, h3, h4]

theorem coefW_zero {n : ℕ} {ℓhat ℓ : ℕ} (c : ℕ → Fin n → Fin n → ℂ) (h1 : ℓ ≠ 1) (h2 : ℓ ≠ 2)
    (h3 : ℓ ∉ Icc 3 ℓhat) (p : Fin n × Fin n) : coefW ℓhat c ℓ p = 0 := by
  have h3' : ¬ (3 ≤ ℓ ∧ ℓ ≤ ℓhat) := fun h => h3 (mem_Icc.2 h)
  simp [coefW, h1, h2, h3']

theorem sum_C_ite {n : ℕ} {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P] (a : ι → ℂ)
    (Y : ι → MvPolynomial (Fin n) ℂ) :
    ∑ i ∈ s, C (if P i then a i else 0) * Y i = ∑ i ∈ s.filter P, C (a i) * Y i := by
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem pairPoly_eq_sum {n : ℕ} (τ : ℝ) (ℓhat : ℕ) (c : ℕ → Fin n → Fin n → ℂ) :
    pairPoly τ ℓhat c = ∑ t : Fin (max ℓhat 2 + 1) × (Fin n × Fin n),
      C (coefW ℓhat c t.1 t.2) * Yv τ t.2.1 t.2.2 ^ (t.1 : ℕ) := by
  classical
  rw [Fintype.sum_prod_type, Fin.sum_univ_eq_sum_range
    (fun ℓ => ∑ p : Fin n × Fin n, C (coefW ℓhat c ℓ p) * Yv τ p.1 p.2 ^ ℓ) (max ℓhat 2 + 1)]
  have hS : insert 1 (insert 2 (Icc 3 ℓhat)) ⊆ range (max ℓhat 2 + 1) := by
    intro ℓ hℓ
    simp only [mem_insert, mem_Icc, mem_range] at hℓ ⊢
    omega
  rw [← sum_subset hS (fun ℓ _ hℓ => by
    simp only [mem_insert, not_or] at hℓ
    simp [coefW_zero c hℓ.1 hℓ.2.1 hℓ.2.2])]
  rw [sum_insert (by simp), sum_insert (by simp), pairPoly, add_assoc]
  congr 1
  · simp_rw [coefW_one, pow_one]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_C_ite univ (fun k => j = k) (fun k => c 1 j k) (fun k => Yv τ j k), filter_eq, if_pos (mem_univ _),
      sum_singleton]
  · congr 1
    · simp_rw [coefW_two]
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_C_ite univ (fun k => j ≤ k) (fun k => c 2 j k) (fun k => Yv τ j k ^ 2)]
    · refine sum_congr rfl fun ℓ hℓ => ?_
      simp_rw [coefW_high c hℓ]
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_C_ite univ (fun k => j < k) (fun k => c ℓ j k) (fun k => Yv τ j k ^ ℓ)]

/-! ### The expansion of `κ_r(pairPoly)` into connected Wick sums -/

/-- The half-edges of a degree vector `ℓv`: `(i, h)` with `h < ℓ_i`. -/
def halfE {r L : ℕ} (ℓv : Fin r → Fin L) : Finset (Fin r ×ₗ Fin L) :=
  univ.filter fun x => ((ofLex x).2 : ℕ) < (ℓv (ofLex x).1 : ℕ)

/-- The vertex of a half-edge. -/
def vlab {r L : ℕ} (x : Fin r ×ₗ Fin L) : Fin r := (ofLex x).1

theorem fiber_halfE {r L : ℕ} (ℓv : Fin r → Fin L) (i : Fin r) :
    (halfE ℓv).filter (fun x => vlab x = i) =
      (univ.filter fun h : Fin L => (h : ℕ) < (ℓv i : ℕ)).image (fun h => toLex (i, h)) := by
  ext x
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ((ofLex x).2 : ℕ) < (ℓv (ofLex x).1 : ℕ) := (mem_filter.1 h1).2
    have h2' : (ofLex x).1 = i := h2
    refine ⟨(ofLex x).2, mem_filter.2 ⟨mem_univ _, by rw [← h2']; exact h1'⟩, ?_⟩
    rw [← h2']; rfl
  · rintro ⟨h, hh, rfl⟩
    refine ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    exact (mem_filter.1 hh).2

theorem card_halfE {r L : ℕ} (ℓv : Fin r → Fin L) : (halfE ℓv).card = ∑ i, (ℓv i : ℕ) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := vlab) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  refine sum_congr rfl fun i _ => ?_
  rw [fiber_halfE, card_image_of_injective _ (fun a b h => by simpa using h), Fin.card_filter_val_lt,
    min_eq_right (ℓv i).isLt.le]

theorem monomial_eq_prod {n r L : ℕ} (τ : ℝ) (α : Fin r → Fin L × (Fin n × Fin n)) (i : Fin r) :
    Yv τ (α i).2.1 (α i).2.2 ^ ((α i).1 : ℕ) =
      ∏ x ∈ (halfE fun j => (α j).1).filter (fun x => vlab x = i), linF (bvec τ (α (vlab x)).2) := by
  rw [fiber_halfE, prod_image (fun a _ b _ h => by simpa using h)]
  simp only [vlab, ofLex_toLex]
  rw [prod_const, Fin.card_filter_val_lt, min_eq_right (α i).1.isLt.le, Yv_eq_linF]

/-- **The expansion** ([IM] Theorem `maxcumcor`, step 1): `κ_r(pairPoly) = Σ_α (Π_i c_{α_i}) W_conn(α)`. -/
theorem kappaPoly_expand {n r : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hr : 1 ≤ r) (τ : ℝ) (ℓhat : ℕ)
    (c : ℕ → Fin n → Fin n → ℂ) :
    kappaPoly S (pairPoly τ ℓhat c) r =
      ∑ α : Fin r → Fin (max ℓhat 2 + 1) × (Fin n × Fin n), (∏ i, coefW ℓhat c (α i).1 (α i).2) *
        ConnW (fun x y => covL S (bvec τ (α (vlab x)).2) (bvec τ (α (vlab y)).2)) (halfE fun i => (α i).1) vlab
          univ := by
  classical
  have h1 : kappaPoly S (pairPoly τ ℓhat c) r = jkML S (fun _ : Fin r => pairPoly τ ℓhat c) := by
    show _ = jk S (fun _ : Fin r => pairPoly τ ℓhat c) univ
    rw [jk_const, card_univ, Fintype.card_fin]; rfl
  rw [h1, pairPoly_eq_sum, MultilinearMap.map_sum_finset, Fintype.piFinset_univ]
  refine sum_congr rfl fun α _ => ?_
  have h2 : (fun i => C (coefW ℓhat c (α i).1 (α i).2) * Yv τ (α i).2.1 (α i).2.2 ^ ((α i).1 : ℕ)) =
      fun i => coefW ℓhat c (α i).1 (α i).2 • Yv τ (α i).2.1 (α i).2.2 ^ ((α i).1 : ℕ) := by
    funext i; rw [smul_eq_C_mul]
  rw [h2, MultilinearMap.map_smul_univ, smul_eq_mul]
  simp only [RingHom.id_apply]
  congr 1
  show jk S (fun i => Yv τ (α i).2.1 (α i).2.2 ^ ((α i).1 : ℕ)) univ = _
  have hne : (univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, mem_univ _⟩
  exact jk_eq_ConnW hS (halfE fun i => (α i).1) vlab (fun x => bvec τ (α (vlab x)).2) _ (monomial_eq_prod τ α) univ
    hne

/-! ### Per-vertex bounds -/

/-- `C_ℓ` for the degrees that occur in `pairPoly`, and `0` otherwise. -/
def Cval (ℓhat : ℕ) (Cb : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  if ℓ = 1 ∨ ℓ = 2 ∨ (3 ≤ ℓ ∧ ℓ ≤ ℓhat) then Cb ℓ else 0

/-- The tree kernel: `1` if the index pairs meet, `1/n` otherwise. -/
noncomputable def gK {n : ℕ} (p q : Fin n × Fin n) : ℝ :=
  if p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2 then 1 else 1 / n

theorem coefW_norm_le {n : ℕ} {ℓhat : ℕ} {c : ℕ → Fin n → Fin n → ℂ} {Cb : ℕ → ℝ} (hCb : ∀ ℓ, 0 ≤ Cb ℓ)
    (hc : CoefBounds ℓhat c Cb) (ℓ : ℕ) (p : Fin n × Fin n) :
    ‖coefW ℓhat c ℓ p‖ ≤ (if p.1 = p.2 then (n : ℝ) else 1) * Cval ℓhat Cb ℓ := by
  obtain ⟨h1, h2, h2', h3⟩ := hc
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold coefW Cval
  by_cases hl1 : ℓ = 1
  · subst hl1
    simp only [if_true, true_or]
    split_ifs with hp
    · obtain ⟨j, k⟩ := p; simp only at hp; subst hp; exact h1 j
    · simp only [norm_zero]; exact mul_nonneg (by positivity) (hCb _)
  by_cases hl2 : ℓ = 2
  · subst hl2
    simp only [show (2 : ℕ) ≠ 1 by norm_num, if_false, if_true, true_or, or_true]
    split_ifs with hle heq heq
    · obtain ⟨j, k⟩ := p; simp only at heq; subst heq; exact h2 j
    · exact (h2' p.1 p.2 (lt_of_le_of_ne hle heq)).trans (by simp)
    · simp only [norm_zero]; exact mul_nonneg (by positivity) (hCb _)
    · simp only [norm_zero]; exact mul_nonneg (by positivity) (hCb _)
  by_cases hl3 : 3 ≤ ℓ ∧ ℓ ≤ ℓhat
  · simp only [hl1, hl2, if_false, hl3, and_self, if_true, or_true]
    split_ifs with hlt heq
    · exact absurd heq (ne_of_lt hlt)
    · exact (h3 ℓ (mem_Icc.2 hl3) p.1 p.2 hlt).trans (by simp)
    · simp only [norm_zero]; exact mul_nonneg (by positivity) (hCb _)
    · simp only [norm_zero]; exact mul_nonneg (by positivity) (hCb _)
  · simp [hl1, hl2, hl3]

theorem Cval_nonneg {ℓhat : ℕ} {Cb : ℕ → ℝ} (hCb : ∀ ℓ, 0 ≤ Cb ℓ) (ℓ : ℕ) : 0 ≤ Cval ℓhat Cb ℓ := by
  unfold Cval; split_ifs <;> simp [hCb]

theorem root_bound {n : ℕ} (hn : 1 ≤ n) {ℓhat : ℕ} {c : ℕ → Fin n → Fin n → ℂ} {Cb : ℕ → ℝ}
    (hCb : ∀ ℓ, 0 ≤ Cb ℓ) (hc : CoefBounds ℓhat c Cb) (ℓ : ℕ) :
    ∑ p : Fin n × Fin n, ‖coefW ℓhat c ℓ p‖ ≤ 2 * (n : ℝ) ^ 2 * Cval ℓhat Cb ℓ := by
  have hC := Cval_nonneg (ℓhat := ℓhat) hCb ℓ
  calc ∑ p : Fin n × Fin n, ‖coefW ℓhat c ℓ p‖
      ≤ ∑ p : Fin n × Fin n, (if p.1 = p.2 then (n : ℝ) else 1) * Cval ℓhat Cb ℓ :=
        sum_le_sum fun p _ => coefW_norm_le hCb hc ℓ p
    _ ≤ ∑ p : Fin n × Fin n, ((if p.1 = p.2 then (n : ℝ) else 0) + 1) * Cval ℓhat Cb ℓ :=
        sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (by split_ifs <;> simp) hC
    _ = (∑ j : Fin n, ∑ k : Fin n, ((if j = k then (n : ℝ) else 0) + 1)) * Cval ℓhat Cb ℓ := by
        rw [← sum_mul, Fintype.sum_prod_type]
    _ = 2 * (n : ℝ) ^ 2 * Cval ℓhat Cb ℓ := by
        congr 1
        simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        ring

theorem gK_le {n : ℕ} (p q : Fin n × Fin n) :
    gK p q ≤ (if p.1 = q.1 then 1 else 0) + (if p.1 = q.2 then 1 else 0) + (if p.2 = q.1 then 1 else 0) +
      (if p.2 = q.2 then 1 else 0) + 1 / (n : ℝ) := by
  have hi : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then 1 else 0 := fun P _ => by split_ifs <;> simp
  have h0 : (0 : ℝ) ≤ 1 / n := by positivity
  have a1 := hi (p.1 = q.1); have a2 := hi (p.1 = q.2); have a3 := hi (p.2 = q.1); have a4 := hi (p.2 = q.2)
  unfold gK
  by_cases h : p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2
  · rw [if_pos h]
    rcases h with h | h | h | h
    · rw [if_pos h]; linarith
    · rw [if_pos h]; linarith
    · rw [if_pos h]; linarith
    · rw [if_pos h]; linarith
  · rw [if_neg h]; linarith

theorem gK_nonneg {n : ℕ} (p q : Fin n × Fin n) : 0 ≤ gK p q := by
  unfold gK; split_ifs <;> positivity

theorem gK_le_one {n : ℕ} (hn : 1 ≤ n) (p q : Fin n × Fin n) : gK p q ≤ 1 := by
  unfold gK
  split_ifs
  · exact le_rfl
  · rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast hn

theorem gK_symm {n : ℕ} (p q : Fin n × Fin n) : gK p q = gK q p := by
  unfold gK
  congr 1
  apply propext
  constructor <;> rintro (h | h | h | h) <;> simp_all

/-- The kernel sum around a vertex: `Σ_p U_ℓ(p) g(p, q) ≤ 10 n C_ℓ`, `U_ℓ(p) = (n if p₁ = p₂, else 1) C_ℓ`. -/
theorem other_bound_U {n : ℕ} (hn : 1 ≤ n) {ℓhat : ℕ} {Cb : ℕ → ℝ} (hCb : ∀ ℓ, 0 ≤ Cb ℓ) (ℓ : ℕ)
    (q : Fin n × Fin n) :
    ∑ p : Fin n × Fin n, (if p.1 = p.2 then (n : ℝ) else 1) * Cval ℓhat Cb ℓ * gK p q ≤
      10 * (n : ℝ) * Cval ℓhat Cb ℓ := by
  have hC := Cval_nonneg (ℓhat := ℓhat) hCb ℓ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- the diagonal and the off-diagonal sums of the kernel
  have hdiag : ∑ j : Fin n, gK (j, j) q ≤ 5 := by
    calc ∑ j : Fin n, gK (j, j) q ≤ ∑ j : Fin n, ((if j = q.1 then 1 else 0) + (if j = q.2 then 1 else 0) +
          (if j = q.1 then 1 else 0) + (if j = q.2 then 1 else 0) + 1 / (n : ℝ)) :=
          sum_le_sum fun j _ => gK_le (j, j) q
      _ = 5 := by
          simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          field_simp; ring
  have hall : ∑ p : Fin n × Fin n, gK p q ≤ 5 * n := by
    calc ∑ p : Fin n × Fin n, gK p q ≤ ∑ p : Fin n × Fin n, ((if p.1 = q.1 then 1 else 0) +
          (if p.1 = q.2 then 1 else 0) + (if p.2 = q.1 then 1 else 0) + (if p.2 = q.2 then 1 else 0) + 1 / (n : ℝ)) :=
          sum_le_sum fun p _ => gK_le p q
      _ = 5 * n := by
          have e1 : ∀ a : Fin n, ∑ p : Fin n × Fin n, (if p.1 = a then (1 : ℝ) else 0) = n := fun a => by
            rw [Fintype.sum_prod_type]
            show ∑ x : Fin n, ∑ _y : Fin n, (if x = a then (1 : ℝ) else 0) = n
            have : ∀ x : Fin n, (∑ _y : Fin n, (if x = a then (1 : ℝ) else 0)) = (n : ℝ) * (if x = a then 1 else 0) :=
              fun x => by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [sum_congr rfl fun x _ => this x, ← mul_sum, sum_ite_eq']; simp
          have e2 : ∀ a : Fin n, ∑ p : Fin n × Fin n, (if p.2 = a then (1 : ℝ) else 0) = n := fun a => by
            rw [Fintype.sum_prod_type]; simp
          have e3 : ∑ _p : Fin n × Fin n, 1 / (n : ℝ) = n := by
            rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, e1, e1, e2, e2, e3]; ring
  calc ∑ p : Fin n × Fin n, (if p.1 = p.2 then (n : ℝ) else 1) * Cval ℓhat Cb ℓ * gK p q
      ≤ ∑ p : Fin n × Fin n, ((if p.1 = p.2 then (n : ℝ) else 0) * gK p q + gK p q) * Cval ℓhat Cb ℓ := by
        refine sum_le_sum fun p _ => ?_
        have hg := gK_nonneg p q
        split_ifs
        · nlinarith [mul_nonneg hg hC]
        · nlinarith [mul_nonneg hg hC]
    _ = ((n : ℝ) * ∑ j : Fin n, gK (j, j) q + ∑ p : Fin n × Fin n, gK p q) * Cval ℓhat Cb ℓ := by
        rw [← sum_mul, sum_add_distrib, Fintype.sum_prod_type (fun p => (if p.1 = p.2 then (n : ℝ) else 0) * gK p q),
          mul_sum]
        congr 2
        refine sum_congr rfl fun j _ => ?_
        simp only [ite_mul, zero_mul]
        rw [sum_ite_eq]; simp
    _ ≤ ((n : ℝ) * 5 + 5 * n) * Cval ℓhat Cb ℓ := by
        gcongr
    _ = 10 * (n : ℝ) * Cval ℓhat Cb ℓ := by ring

theorem other_bound {n : ℕ} (hn : 1 ≤ n) {ℓhat : ℕ} {c : ℕ → Fin n → Fin n → ℂ} {Cb : ℕ → ℝ}
    (hCb : ∀ ℓ, 0 ≤ Cb ℓ) (hc : CoefBounds ℓhat c Cb) (ℓ : ℕ) (q : Fin n × Fin n) :
    ∑ p : Fin n × Fin n, ‖coefW ℓhat c ℓ p‖ * gK p q ≤ 10 * (n : ℝ) * Cval ℓhat Cb ℓ :=
  (sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (coefW_norm_le hCb hc ℓ p) (gK_nonneg p q)).trans
    (other_bound_U hn hCb ℓ q)

/-- The root sum for a coefficient difference: `Σ_p |Δ coefW_ℓ(p)| ≤ 2 μ_ℓ n² C_ℓ`. -/
theorem root_bound_diff {n : ℕ} {ℓhat : ℕ} (hℓ : 2 ≤ ℓhat) {c c' : ℕ → Fin n → Fin n → ℂ} {Cb μ : ℕ → ℝ}
    (hCb : ∀ ℓ, 0 ≤ Cb ℓ) (hμ : ∀ ℓ, 0 ≤ μ ℓ)
    (d1 : ∑ j, ‖c 1 j j - c' 1 j j‖ ≤ μ 1 * (n : ℝ) ^ 2 * Cb 1)
    (d2 : ∑ j, ‖c 2 j j - c' 2 j j‖ ≤ μ 2 * (n : ℝ) ^ 2 * Cb 2)
    (d3 : ∀ ℓ ∈ Icc 2 ℓhat, ∑ j, ∑ k ∈ univ.filter (j < ·), ‖c ℓ j k - c' ℓ j k‖ ≤ μ ℓ * (n : ℝ) ^ 2 * Cb ℓ)
    (ℓ : ℕ) :
    ∑ p : Fin n × Fin n, ‖coefW ℓhat c ℓ p - coefW ℓhat c' ℓ p‖ ≤ 2 * μ ℓ * (n : ℝ) ^ 2 * Cval ℓhat Cb ℓ := by
  classical
  have hsub : ∀ (P : Prop) [Decidable P] (x y : ℂ),
      ‖(if P then x else 0) - (if P then y else 0)‖ = if P then ‖x - y‖ else 0 := by
    intro P _ x y; split_ifs <;> simp
  have hpos : ∀ ℓ, 0 ≤ μ ℓ * (n : ℝ) ^ 2 * Cb ℓ := fun ℓ => by have := hμ ℓ; have := hCb ℓ; positivity
  by_cases hl1 : ℓ = 1
  · subst hl1
    simp only [coefW_one, hsub]
    rw [Fintype.sum_prod_type]
    simp only [sum_ite_eq, mem_univ, if_true]
    have : Cval ℓhat Cb 1 = Cb 1 := by simp [Cval]
    rw [this]; linarith [hpos 1]
  by_cases hl2 : ℓ = 2
  · subst hl2
    simp only [coefW_two, hsub]
    rw [Fintype.sum_prod_type]
    have e : ∀ j : Fin n, ∑ k : Fin n, (if j ≤ k then ‖c 2 j k - c' 2 j k‖ else 0) =
        ‖c 2 j j - c' 2 j j‖ + ∑ k ∈ univ.filter (j < ·), ‖c 2 j k - c' 2 j k‖ := fun j => by
      rw [sum_filter]
      have h := sum_ite_eq (univ : Finset (Fin n)) j (fun k => ‖c 2 j k - c' 2 j k‖)
      simp only [mem_univ, if_true] at h
      rw [← h, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rcases lt_trichotomy j k with hjk | hjk | hjk
      · rw [if_pos hjk.le, if_neg hjk.ne, if_pos hjk, zero_add]
      · subst hjk; simp
      · rw [if_neg (not_le.2 hjk), if_neg hjk.ne', if_neg (not_lt.2 hjk.le), add_zero]
    simp only [e, sum_add_distrib]
    have : Cval ℓhat Cb 2 = Cb 2 := by simp [Cval]
    rw [this]
    linarith [d3 2 (mem_Icc.2 ⟨le_rfl, hℓ⟩)]
  by_cases hl3 : ℓ ∈ Icc 3 ℓhat
  · simp only [coefW_high c hl3, coefW_high c' hl3, hsub]
    rw [Fintype.sum_prod_type]
    simp only [← sum_filter]
    have : Cval ℓhat Cb ℓ = Cb ℓ := by
      unfold Cval; rw [if_pos (Or.inr (Or.inr (mem_Icc.1 hl3)))]
    rw [this]
    have h3 := mem_Icc.1 hl3
    linarith [d3 ℓ (mem_Icc.2 ⟨by omega, h3.2⟩), hpos ℓ]
  · simp only [coefW_zero c hl1 hl2 hl3, coefW_zero c' hl1 hl2 hl3, sub_self, norm_zero, sum_const_zero]
    have : Cval ℓhat Cb ℓ = 0 := by
      unfold Cval; rw [if_neg]; rintro (h | h | h)
      · exact hl1 h
      · exact hl2 h
      · exact hl3 (mem_Icc.2 h)
    rw [this, mul_zero]

/-- Telescoping: `|Π a − Π b| ≤ Σ_{i₀} |a_{i₀} − b_{i₀}| Π_{i ≠ i₀} m_i` when `|a_i|, |b_i| ≤ m_i`. -/
theorem norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℂ) (m : ι → ℝ)
    (ha : ∀ i, ‖a i‖ ≤ m i) (hb : ∀ i, ‖b i‖ ≤ m i) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i₀ ∈ s, ∏ i ∈ s, (if i = i₀ then ‖a i - b i‖ else m i) := by
  have hm : ∀ i, 0 ≤ m i := fun i => (norm_nonneg _).trans (ha i)
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj, prod_insert hj, if_pos rfl]
    have e1 : ∏ i ∈ s, (if i = j then ‖a i - b i‖ else m i) = ∏ i ∈ s, m i :=
      prod_congr rfl fun i hi => if_neg (ne_of_mem_of_not_mem hi hj)
    have e2 : ∑ i₀ ∈ s, ∏ i ∈ insert j s, (if i = i₀ then ‖a i - b i‖ else m i) =
        m j * ∑ i₀ ∈ s, ∏ i ∈ s, (if i = i₀ then ‖a i - b i‖ else m i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i₀ hi₀ => ?_
      rw [prod_insert hj, if_neg (ne_of_mem_of_not_mem hi₀ hj).symm]
    rw [e1, e2]
    have hpa : ‖∏ i ∈ s, a i‖ ≤ ∏ i ∈ s, m i := by
      rw [norm_prod]; exact prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ha i)
    calc ‖a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i‖
        = ‖(a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ := by congr 1; ring
      _ ≤ ‖a j - b j‖ * ∏ i ∈ s, m i + m j * ∑ i₀ ∈ s, ∏ i ∈ s, (if i = i₀ then ‖a i - b i‖ else m i) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hpa (norm_nonneg _)
        · rw [norm_mul]; exact mul_le_mul (hb j) ih (norm_nonneg _) (hm j)

theorem prod_ite_root {r' : ℕ} (i₀ : Fin (r' + 1)) (x : ℝ) (C : Fin (r' + 1) → ℝ) :
    C i₀ * ∏ i, (if i = i₀ then 1 else x * C i) = x ^ r' * ∏ i, C i := by
  rw [← mul_prod_erase univ (fun i => if i = i₀ then 1 else x * C i) (mem_univ i₀), if_pos rfl, one_mul,
    prod_congr rfl fun i hi => if_neg (ne_of_mem_erase hi), prod_mul_distrib, prod_const,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel,
    ← mul_prod_erase univ C (mem_univ i₀)]
  ring

/-! ### Assembly -/

theorem CovBounds.nonneg {n : ℕ} (hn : 1 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ} {τ A : ℝ} (hcov : CovBounds S τ A) :
    0 ≤ A := by
  have h := hcov ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hn⟩ ⟨0, hn⟩
  rw [if_pos (Or.inl rfl)] at h
  exact (abs_nonneg _).trans h

theorem covL_le {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {τ A : ℝ} (hτ : 0 ≤ τ) (hcov : CovBounds S τ A)
    (p q : Fin n × Fin n) : ‖covL S (bvec τ p) (bvec τ q)‖ ≤ A * gK p q := by
  rw [covL_bvec S hτ, Complex.norm_real, Real.norm_eq_abs]
  refine (hcov p.1 p.2 q.1 q.2).trans (le_of_eq ?_)
  unfold gK
  split_ifs <;> ring

/-- The bound for a fixed degree vector: the tree bound summed over the connected pairings. -/
theorem fixed_deg_bound {n r' L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) {S : Matrix (Fin n) (Fin n) ℝ} {τ A : ℝ}
    (hτ : 0 ≤ τ) (hcov : CovBounds S τ A) (ℓv : Fin (r' + 1) → Fin L) (w : Fin (r' + 1) → Fin n × Fin n → ℝ)
    (hw : ∀ i p, 0 ≤ w i p) (ρ : Fin (r' + 1)) (Bρ : ℝ) (Bo : Fin (r' + 1) → ℝ)
    (hBρ : ∑ p, w ρ p ≤ Bρ) (hBo : ∀ i, i ≠ ρ → ∀ q, ∑ p, w i p * gK p q ≤ Bo i) :
    ∑ f : Fin (r' + 1) → Fin n × Fin n, (∏ i, w i (f i)) *
        ‖ConnW (fun x y => covL S (bvec τ (f (vlab x))) (bvec τ (f (vlab y)))) (halfE ℓv) vlab univ‖ ≤
      ((connPairs (halfE ℓv) vlab univ).card : ℝ) *
        (max 1 A ^ ((r' + 1) * L) * (Bρ * ∏ i, (if i = ρ then 1 else Bo i))) := by
  classical
  have hA := hcov.nonneg hn
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  have : Nonempty (Fin (r' + 1) ×ₗ Fin L) := ⟨toLex (0, ⟨0, hL⟩)⟩
  have hB0 : 0 ≤ Bρ * ∏ i, (if i = ρ then 1 else Bo i) := by
    refine mul_nonneg ((sum_nonneg fun p _ => hw ρ p).trans hBρ) (prod_nonneg fun i _ => ?_)
    split_ifs with h
    · exact zero_le_one
    · exact (sum_nonneg fun p _ => mul_nonneg (hw i p) (gK_nonneg p _)).trans
        (hBo i h (Classical.arbitrary _))
  calc _ ≤ ∑ f : Fin (r' + 1) → Fin n × Fin n, ∑ σ ∈ connPairs (halfE ℓv) vlab univ, (∏ i, w i (f i)) *
          ‖pw (fun x y => covL S (bvec τ (f (vlab x))) (bvec τ (f (vlab y)))) σ‖ := by
        refine sum_le_sum fun f _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (prod_nonneg fun i _ => hw i _)
    _ = ∑ σ ∈ connPairs (halfE ℓv) vlab univ, ∑ f : Fin (r' + 1) → Fin n × Fin n, (∏ i, w i (f i)) *
          ‖pw (fun x y => covL S (bvec τ (f (vlab x))) (bvec τ (f (vlab y)))) σ‖ := sum_comm
    _ ≤ ∑ σ ∈ connPairs (halfE ℓv) vlab univ,
          max 1 A ^ ((r' + 1) * L) * (Bρ * ∏ i, (if i = ρ then 1 else Bo i)) := by
        refine sum_le_sum fun σ hσ => ?_
        obtain ⟨hσp, hσc⟩ := mem_filter.1 hσ
        refine (conn_sum_bound (mem_pairings.1 hσp) hσc ρ (fun p q => covL S (bvec τ p) (bvec τ q)) gK A hA
          gK_nonneg (gK_le_one hn) gK_symm (covL_le hτ hcov) w hw Bρ Bo hBρ hBo).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ hB0
        calc A ^ _ ≤ max 1 A ^ _ := pow_le_pow_left₀ hA (le_max_right _ _) _
          _ ≤ max 1 A ^ ((r' + 1) * L) := pow_le_pow_right₀ (le_max_left _ _) (by
              calc _ ≤ Fintype.card (Fin (r' + 1) ×ₗ Fin L) := card_le_univ _
                _ = (r' + 1) * L := by simp)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- The number of connected pairings is at most `|H|!`. -/
theorem card_connPairs_le {r L : ℕ} (ℓv : Fin r → Fin L) :
    (connPairs (halfE ℓv) vlab univ).card ≤ (r * L).factorial := by
  classical
  calc _ ≤ (univ : Finset (Equiv.Perm (Fin r ×ₗ Fin L))).card := card_le_card (subset_univ _)
    _ = (r * L).factorial := by rw [card_univ, Fintype.card_perm]; simp

/-- A degree vector with a connected pairing has even degree sum. -/
theorem even_of_connPairs {r L : ℕ} {ℓv : Fin r → Fin L} {σ : Equiv.Perm (Fin r ×ₗ Fin L)}
    (hσ : σ ∈ connPairs (halfE ℓv) vlab univ) : Even (∑ i, (ℓv i : ℕ)) := by
  have h := (mem_pairings.1 (mem_filter.1 hσ).1).even_card
  have hz' : hz (halfE ℓv) vlab univ = halfE ℓv := filter_true_of_mem fun _ _ => mem_univ _
  rwa [hz', card_halfE] at h

/-- `(Π_i C_{ℓ_i}) w(ℓ⃗) ≤ M` for an even degree vector. -/
theorem prod_Cval_mul_le {r ℓhat L : ℕ} {Cb : ℕ → ℝ} {w : (Fin r → ℕ) → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ProdBound r (max ℓhat 2) Cb w M) (ℓv : Fin r → Fin L) (hev : Even (∑ i, (ℓv i : ℕ))) :
    (∏ i, Cval ℓhat Cb (ℓv i)) * w (fun i => ℓv i) ≤ M := by
  classical
  by_cases hall : ∀ i, (ℓv i : ℕ) = 1 ∨ (ℓv i : ℕ) = 2 ∨ (3 ≤ (ℓv i : ℕ) ∧ (ℓv i : ℕ) ≤ ℓhat)
  · have e : ∏ i, Cval ℓhat Cb (ℓv i) = ∏ i, Cb (ℓv i) :=
      prod_congr rfl fun i _ => by unfold Cval; rw [if_pos (hall i)]
    rw [e]
    exact hM (fun i => ℓv i) (fun i => by have := hall i; constructor <;> (try simp only [le_max_iff]) <;> omega)
      hev
  · push_neg at hall
    obtain ⟨i, h1, h2, h3⟩ := hall
    rw [prod_eq_zero (mem_univ i) (by unfold Cval; rw [if_neg (by omega)]), zero_mul]
    exact hM0

/-- `Π_i C_{ℓ_i} ≤ M` for an even degree vector. -/
theorem prod_Cval_le {r ℓhat L : ℕ} {Cb : ℕ → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ProdBound r (max ℓhat 2) Cb (fun _ => 1) M) (ℓv : Fin r → Fin L) (hev : Even (∑ i, (ℓv i : ℕ))) :
    ∏ i, Cval ℓhat Cb (ℓv i) ≤ M := by
  simpa using prod_Cval_mul_le hM0 hM ℓv hev

/-- **[IM] Theorem `maxcumcor`**: `|κ_r(Y)| = O(n^{r+1}) max_{ℓ⃗} C_{ℓ_1} ⋯ C_{ℓ_r}`, the maximum over `ℓ⃗ ∈ [1, ℓ̂]^r` with
even sum; the constant depends only on `r`, `ℓ̂` and the covariance constant `A`. -/
theorem maxcumcor (r ℓhat : ℕ) (hr : 1 ≤ r) (A : ℝ) :
    ∃ K : ℝ, ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (c : ℕ → Fin n → Fin n → ℂ) (Cb : ℕ → ℝ) (M : ℝ),
      1 ≤ n → S.PosDef → 0 < τ → CovBounds S τ A → (∀ ℓ, 0 ≤ Cb ℓ) → CoefBounds ℓhat c Cb →
        ProdBound r (max ℓhat 2) Cb (fun _ => 1) M →
          ‖kappaPoly S (pairPoly τ ℓhat c) r‖ ≤ K * (n : ℝ) ^ (r + 1) * M := by
  classical
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  set L := max ℓhat 2 + 1 with hL
  refine ⟨(L : ℝ) ^ (r' + 1) * (((r' + 1) * L).factorial : ℝ) * max 1 A ^ ((r' + 1) * L) * (2 * 10 ^ r'), ?_⟩
  intro n S τ c Cb M hn hS hτ hcov hCb hc hM
  have hA := hcov.nonneg hn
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
        ‖ConnW (fun x y => covL S (bvec τ (f (vlab x))) (bvec τ (f (vlab y)))) (halfE ℓv) vlab univ‖ ≤
      Fc * (X * (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * M)) := by
    intro ℓv
    refine (fixed_deg_bound hn (by omega) hτ.le hcov ℓv (fun i p => ‖coefW ℓhat c (ℓv i) p‖)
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
  rw [kappaPoly_expand hS (by omega) τ ℓhat c]
  calc _ ≤ ∑ α : Fin (r' + 1) → Fin L × (Fin n × Fin n), (∏ i, ‖coefW ℓhat c (α i).1 (α i).2‖) *
          ‖ConnW (fun x y => covL S (bvec τ (α (vlab x)).2) (bvec τ (α (vlab y)).2)) (halfE fun i => (α i).1)
            vlab univ‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun α _ => ?_))
        rw [norm_mul, norm_prod]
    _ = ∑ ℓv : Fin (r' + 1) → Fin L, ∑ f : Fin (r' + 1) → Fin n × Fin n,
          (∏ i, ‖coefW ℓhat c (ℓv i) (f i)‖) *
          ‖ConnW (fun x y => covL S (bvec τ (f (vlab x))) (bvec τ (f (vlab y)))) (halfE ℓv) vlab univ‖ := by
        rw [← Fintype.sum_prod_type']
        exact (Equiv.sum_comp (Equiv.arrowProdEquivProdArrow _ _ _).symm _).symm
    _ ≤ ∑ _ℓv : Fin (r' + 1) → Fin L, Fc * (X * (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * M)) := sum_le_sum fun ℓv _ => hdeg ℓv
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **[IM] Theorem `cumdiff`** for a common covariance (`μ = 0` there): if the coefficients of `Y` and `Ỹ` differ by
`Σ_j |Δc¹_jj| ≤ μ₁ n² C₁`, `Σ_j |Δc²_jj| ≤ μ₂ n² C₂` and `Σ_{j<k} |Δc^{(ℓ)}_jk| ≤ μ_ℓ n² C_ℓ` (`2 ≤ ℓ ≤ ℓ̂`), then
`|κ_r(Y) − κ_r(Ỹ)| = O(n^{r+1}) max_{ℓ⃗} C_{ℓ_1} ⋯ C_{ℓ_r} Σ_i μ_{ℓ_i}`. -/
theorem cumdiff_coef (r ℓhat : ℕ) (hr : 1 ≤ r) (hℓ : 2 ≤ ℓhat) (A : ℝ) :
    ∃ K : ℝ, ∀ (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (c c' : ℕ → Fin n → Fin n → ℂ) (Cb μ : ℕ → ℝ)
      (M : ℝ), 1 ≤ n → S.PosDef → 0 < τ → CovBounds S τ A → (∀ ℓ, 0 ≤ Cb ℓ) → (∀ ℓ, 0 ≤ μ ℓ) →
        CoefBounds ℓhat c Cb → CoefBounds ℓhat c' Cb →
        ∑ j, ‖c 1 j j - c' 1 j j‖ ≤ μ 1 * (n : ℝ) ^ 2 * Cb 1 →
        ∑ j, ‖c 2 j j - c' 2 j j‖ ≤ μ 2 * (n : ℝ) ^ 2 * Cb 2 →
        (∀ ℓ ∈ Icc 2 ℓhat, ∑ j, ∑ k ∈ univ.filter (j < ·), ‖c ℓ j k - c' ℓ j k‖ ≤ μ ℓ * (n : ℝ) ^ 2 * Cb ℓ) →
        ProdBound r (max ℓhat 2) Cb (fun ℓv => ∑ i, μ (ℓv i)) M →
          ‖kappaPoly S (pairPoly τ ℓhat c) r - kappaPoly S (pairPoly τ ℓhat c') r‖ ≤
            K * (n : ℝ) ^ (r + 1) * M := by
  classical
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  set L := max ℓhat 2 + 1 with hL
  refine ⟨(L : ℝ) ^ (r' + 1) * (((r' + 1) * L).factorial : ℝ) * max 1 A ^ ((r' + 1) * L) * (2 * 10 ^ r'), ?_⟩
  intro n S τ c c' Cb μ M hn hS hτ hcov hCb hμ hc hc' d1 d2 d3 hM
  have hA := hcov.nonneg hn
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
        ‖ConnW (fun x y => covL S (bvec τ (f (vlab x))) (bvec τ (f (vlab y)))) (halfE ℓv) vlab univ‖ ≤
      Fc * (X * (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * M)) := by
    intro ℓv
    set N := ((connPairs (halfE ℓv) vlab univ).card : ℝ) with hN
    calc _ = ∑ i₀, ∑ f : Fin (r' + 1) → Fin n × Fin n, (∏ i, Wt i₀ ℓv i (f i)) *
          ‖ConnW (fun x y => covL S (bvec τ (f (vlab x))) (bvec τ (f (vlab y)))) (halfE ℓv) vlab univ‖ := sum_comm
      _ ≤ ∑ i₀, N * (X * (2 * μ (ℓv i₀) * (n : ℝ) ^ 2 * Cval ℓhat Cb (ℓv i₀) *
            ∏ i, (if i = i₀ then 1 else 10 * (n : ℝ) * Cval ℓhat Cb (ℓv i)))) := by
          refine sum_le_sum fun i₀ _ => fixed_deg_bound hn (by omega) hτ.le hcov ℓv (Wt i₀ ℓv)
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
  rw [kappaPoly_expand hS (by omega) τ ℓhat c, kappaPoly_expand hS (by omega) τ ℓhat c', ← sum_sub_distrib]
  calc _ ≤ ∑ α : Fin (r' + 1) → Fin L × (Fin n × Fin n), ∑ i₀, (∏ i, Wt i₀ (fun j => (α j).1) i (α i).2) *
          ‖ConnW (fun x y => covL S (bvec τ (α (vlab x)).2) (bvec τ (α (vlab y)).2)) (halfE fun i => (α i).1)
            vlab univ‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun α _ => ?_)
        rw [← sub_mul, norm_mul, ← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact norm_prod_sub_prod_le univ _ _ (fun i => U (α i).1 (α i).2)
          (fun i => coefW_norm_le hCb hc _ _) (fun i => coefW_norm_le hCb hc' _ _)
    _ = ∑ ℓv : Fin (r' + 1) → Fin L, ∑ f : Fin (r' + 1) → Fin n × Fin n, ∑ i₀, (∏ i, Wt i₀ ℓv i (f i)) *
          ‖ConnW (fun x y => covL S (bvec τ (f (vlab x))) (bvec τ (f (vlab y)))) (halfE ℓv) vlab univ‖ := by
        conv_rhs => rw [← Fintype.sum_prod_type']
        exact (Equiv.sum_comp (Equiv.arrowProdEquivProdArrow _ _ _).symm _).symm
    _ ≤ ∑ _ℓv : Fin (r' + 1) → Fin L, Fc * (X * (2 * 10 ^ r' * (n : ℝ) ^ (r' + 2) * M)) :=
        sum_le_sum fun ℓv _ => hdeg ℓv
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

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
