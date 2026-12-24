/-
  [IM] (arXiv:2508.18731) Lemma `thirdcut`, the quartic step (notes/im_explicit.md, Lemma CUT3 (2)): for `K_N` minus at
  most two edges with weights `w_jk ∈ [e^{−6C}L, e^{6C}L]`,
  `∫_{[−r,r]^N} exp(−θᵀQθ/2 + Σ_{jk} w_jk (θ_j + θ_k)⁴/24) ≤ e^{K/L} ∫ exp(−θᵀQθ/2)` once `L N r⁴` is small.
  Proof: change variables `θ = (LN)^{−1/2} T ψ` with `T` from [IM] Theorem A.1 (`goodT_of_weights`), so the quadratic form
  becomes `|ψ|²`, the quartic term is `≤ a Σ ψ_j⁴` with `a = O(1/(LN))` (row and column sums of `T`), and the box lies in
  `[−R, R]^N` with `a R⁴ ≤ 1` (row sums of `T⁻¹`); then `e^y ≤ 1 + 2y` coordinatewise.
-/
import RegularSampling.Analysis.IMProof.GoodT
import RegularSampling.Analysis.IMProof.Inbox

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MeasureTheory

/-! ### One dimension -/

/-- `u² e^{−u} ≤ 4e^{−2}` for `u ≥ 0`. -/
theorem sq_mul_exp_neg_le {u : ℝ} (hu : 0 ≤ u) : u ^ 2 * Real.exp (-u) ≤ 4 * Real.exp (-2) := by
  have h1 : u / 2 ≤ Real.exp (u / 2 - 1) := by linarith [Real.add_one_le_exp (u / 2 - 1)]
  have h2 : (u / 2) ^ 2 ≤ Real.exp (u - 2) := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (u / 2 - 1) = u - 2 by push_cast; ring] at this
  have h3 : Real.exp (u - 2) * Real.exp (-u) = Real.exp (-2) := by rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos (-u)]

/-- `x⁴ e^{−x²/2} ≤ 10 e^{−x²/4}`. -/
theorem pow_four_mul_exp_le (x : ℝ) : x ^ 4 * Real.exp (-(x ^ 2) / 2) ≤ 10 * Real.exp (-(x ^ 2) / 4) := by
  have hu := sq_mul_exp_neg_le (sq_nonneg (x / 2))
  have he2 : Real.exp (-2) ≤ 1 / 7 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), one_div, inv_inv]
    have h := Real.exp_one_gt_d9
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have e1 : Real.exp (-(x ^ 2) / 2) = Real.exp (-(x / 2) ^ 2) * Real.exp (-(x ^ 2) / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1]
  have e2 : x ^ 4 * (Real.exp (-(x / 2) ^ 2) * Real.exp (-(x ^ 2) / 4)) =
      16 * (((x / 2) ^ 2) ^ 2 * Real.exp (-(x / 2) ^ 2)) * Real.exp (-(x ^ 2) / 4) := by ring
  rw [e2]
  have hpos := Real.exp_pos (-(x ^ 2) / 4)
  have : 16 * (((x / 2) ^ 2) ^ 2 * Real.exp (-(x / 2) ^ 2)) ≤ 10 := by nlinarith
  nlinarith

theorem integrable_exp_neg_sq_div {c : ℝ} (hc : 0 < c) : MeasureTheory.Integrable fun x : ℝ => Real.exp (-(x ^ 2) / c) := by
  have h := integrable_exp_neg_mul_sq (b := 1 / c) (by positivity)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only; congr 1; ring

theorem integral_exp_neg_sq_div {c : ℝ} (hc : 0 < c) : ∫ x : ℝ, Real.exp (-(x ^ 2) / c) = Real.sqrt (Real.pi * c) := by
  have h := integral_gaussian (1 / c)
  have e : (fun x : ℝ => Real.exp (-(x ^ 2) / c)) = fun x => Real.exp (-(1 / c) * x ^ 2) := by
    funext x; congr 1; ring
  rw [e, h]; congr 1; field_simp

/-- **One coordinate**: `∫_{−R}^{R} e^{−x²/2 + a x⁴} ≤ √(2π)(1 + 30a)` when `a R⁴ ≤ 1`. -/
theorem integral_quartic_1d {a R : ℝ} (ha : 0 ≤ a) (haR : a * R ^ 4 ≤ 1) :
    ∫ x in Set.Icc (-R) R, Real.exp (-(x ^ 2) / 2 + a * x ^ 4) ≤ Real.sqrt (2 * Real.pi) * (1 + 30 * a) := by
  have hg : ∀ x ∈ Set.Icc (-R) R, Real.exp (-(x ^ 2) / 2 + a * x ^ 4) ≤
      Real.exp (-(x ^ 2) / 2) + 20 * a * Real.exp (-(x ^ 2) / 4) := by
    intro x hx
    have hxR : x ^ 4 ≤ R ^ 4 := by
      have : |x| ≤ |R| := by rw [abs_le]; constructor <;> cases abs_cases R <;> linarith [hx.1, hx.2]
      have h4 := pow_le_pow_left₀ (abs_nonneg x) this 4
      rwa [pow_abs, pow_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 4),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ R ^ 4)] at h4
    set y := a * x ^ 4 with hy
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hxR ha) haR
    have hey : Real.exp y ≤ 1 + 2 * y := by
      have := Real.abs_exp_sub_one_sub_id_le (x := y) (by rw [abs_of_nonneg hy0]; exact hy1)
      have := (abs_le.mp this).2
      nlinarith
    rw [Real.exp_add]
    have h10 := pow_four_mul_exp_le x
    have hp := Real.exp_pos (-(x ^ 2) / 2)
    calc Real.exp (-(x ^ 2) / 2) * Real.exp y ≤ Real.exp (-(x ^ 2) / 2) * (1 + 2 * y) :=
          mul_le_mul_of_nonneg_left hey hp.le
      _ = Real.exp (-(x ^ 2) / 2) + 2 * a * (x ^ 4 * Real.exp (-(x ^ 2) / 2)) := by rw [hy]; ring
      _ ≤ Real.exp (-(x ^ 2) / 2) + 2 * a * (10 * Real.exp (-(x ^ 2) / 4)) := by gcongr
      _ = Real.exp (-(x ^ 2) / 2) + 20 * a * Real.exp (-(x ^ 2) / 4) := by ring
  have hint2 := integrable_exp_neg_sq_div (c := 2) (by norm_num)
  have hint4 := integrable_exp_neg_sq_div (c := 4) (by norm_num)
  have hsum : Integrable fun x : ℝ => Real.exp (-(x ^ 2) / 2) + 20 * a * Real.exp (-(x ^ 2) / 4) :=
    hint2.add (hint4.const_mul _)
  calc ∫ x in Set.Icc (-R) R, Real.exp (-(x ^ 2) / 2 + a * x ^ 4)
      ≤ ∫ x in Set.Icc (-R) R, (Real.exp (-(x ^ 2) / 2) + 20 * a * Real.exp (-(x ^ 2) / 4)) :=
        setIntegral_mono_on ((Continuous.integrableOn_Icc (by fun_prop))) hsum.integrableOn measurableSet_Icc hg
    _ ≤ ∫ x, (Real.exp (-(x ^ 2) / 2) + 20 * a * Real.exp (-(x ^ 2) / 4)) :=
        setIntegral_le_integral hsum (Filter.Eventually.of_forall fun x => by positivity)
    _ = Real.sqrt (Real.pi * 2) + 20 * a * Real.sqrt (Real.pi * 4) := by
        rw [integral_add hint2 (hint4.const_mul _), integral_const_mul, integral_exp_neg_sq_div (by norm_num),
          integral_exp_neg_sq_div (by norm_num)]
    _ ≤ Real.sqrt (2 * Real.pi) * (1 + 30 * a) := by
        have e4 : Real.sqrt (Real.pi * 4) = Real.sqrt 2 * Real.sqrt (2 * Real.pi) := by
          rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
        have e2 : Real.sqrt (Real.pi * 2) = Real.sqrt (2 * Real.pi) := by rw [mul_comm]
        rw [e4, e2]
        have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hsp : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left hs2 (mul_nonneg ha hsp)]

/-! ### Power sums -/

/-- Weighted Cauchy–Schwarz: `(Σ c x)² ≤ (Σ c)(Σ c x²)` for `c ≥ 0`. -/
theorem sq_wsum_le {ι : Type*} (s : Finset ι) (c x : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) :
    (∑ i ∈ s, c i * x i) ^ 2 ≤ (∑ i ∈ s, c i) * ∑ i ∈ s, c i * x i ^ 2 := by
  have h : 0 ≤ ∑ b ∈ s, ∑ d ∈ s, c b * c d * (x b - x d) ^ 2 :=
    sum_nonneg fun b hb => sum_nonneg fun d hd => mul_nonneg (mul_nonneg (hc b hb) (hc d hd)) (sq_nonneg _)
  have e : ∑ b ∈ s, ∑ d ∈ s, c b * c d * (x b - x d) ^ 2 =
      2 * ((∑ i ∈ s, c i) * ∑ i ∈ s, c i * x i ^ 2 - (∑ i ∈ s, c i * x i) ^ 2) := by
    have : ∀ b d, c b * c d * (x b - x d) ^ 2 =
        c d * (c b * x b ^ 2) + c b * (c d * x d ^ 2) - 2 * ((c b * x b) * (c d * x d)) := fun b d => by ring
    simp only [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    ring
  linarith

theorem pow_four_wsum_le {ι : Type*} (s : Finset ι) (c x : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) :
    (∑ i ∈ s, c i * x i) ^ 4 ≤ (∑ i ∈ s, c i) ^ 3 * ∑ i ∈ s, c i * x i ^ 4 := by
  have h1 := sq_wsum_le s c x hc
  have h2 := sq_wsum_le s c (fun i => x i ^ 2) hc
  simp only [← pow_mul] at h2
  calc (∑ i ∈ s, c i * x i) ^ 4 = ((∑ i ∈ s, c i * x i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, c i) * ∑ i ∈ s, c i * x i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (∑ i ∈ s, c i) ^ 2 * (∑ i ∈ s, c i * x i ^ 2) ^ 2 := by ring
    _ ≤ (∑ i ∈ s, c i) ^ 2 * ((∑ i ∈ s, c i) * ∑ i ∈ s, c i * x i ^ 4) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

variable {N : ℕ}

/-- `Σ_a (Tψ)_a⁴ ≤ K⁴ Σ ψ⁴` when the row and column sums of `|T|` are `≤ K`. -/
theorem sum_pow_four_mulVec_le {T : Matrix (Fin N) (Fin N) ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hrow : ∀ a, ∑ b, |T a b| ≤ K) (hcol : ∀ b, ∑ a, |T a b| ≤ K) (ψ : Fin N → ℝ) :
    ∑ a, (T *ᵥ ψ) a ^ 4 ≤ K ^ 4 * ∑ b, ψ b ^ 4 := by
  have h1 : ∀ a, (T *ᵥ ψ) a ^ 4 ≤ K ^ 3 * ∑ b, |T a b| * ψ b ^ 4 := fun a => by
    have habs : |(T *ᵥ ψ) a| ≤ ∑ b, |T a b| * |ψ b| := by
      simp only [mulVec, dotProduct]
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun b _ => abs_mul _ _))
    have h4 : (T *ᵥ ψ) a ^ 4 ≤ (∑ b, |T a b| * |ψ b|) ^ 4 := by
      rw [show (T *ᵥ ψ) a ^ 4 = |(T *ᵥ ψ) a| ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)]]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 4
    refine h4.trans ((pow_four_wsum_le univ (fun b => |T a b|) (fun b => |ψ b|) fun b _ => abs_nonneg _).trans ?_)
    simp only [pow_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ψ _ ^ 4)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sum_nonneg fun b _ => abs_nonneg _) (hrow a) 3)
      (sum_nonneg fun b _ => mul_nonneg (abs_nonneg _) (by positivity))
  calc ∑ a, (T *ᵥ ψ) a ^ 4 ≤ ∑ a, K ^ 3 * ∑ b, |T a b| * ψ b ^ 4 := sum_le_sum fun a _ => h1 a
    _ = K ^ 3 * ∑ b, (∑ a, |T a b|) * ψ b ^ 4 := by
        rw [← mul_sum, sum_comm]; simp only [sum_mul]
    _ ≤ K ^ 3 * ∑ b, K * ψ b ^ 4 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hcol b) (by positivity))
          (by positivity)
    _ = K ^ 4 * ∑ b, ψ b ^ 4 := by rw [← mul_sum]; ring

/-- `|(Mφ)_a| ≤ K r` when the row sums of `|M|` are `≤ K` and `|φ_b| ≤ r`. -/
theorem abs_mulVec_le {M : Matrix (Fin N) (Fin N) ℝ} {K r : ℝ} (hr : 0 ≤ r) (hrow : ∀ a, ∑ b, |M a b| ≤ K)
    {φ : Fin N → ℝ} (hφ : ∀ b, |φ b| ≤ r) (a : Fin N) : |(M *ᵥ φ) a| ≤ K * r := by
  simp only [mulVec, dotProduct]
  calc |∑ b, M a b * φ b| ≤ ∑ b, |M a b| * |φ b| :=
        (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun b _ => abs_mul _ _))
    _ ≤ ∑ b, |M a b| * r := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hφ b) (abs_nonneg _)
    _ = (∑ b, |M a b|) * r := by rw [sum_mul]
    _ ≤ K * r := mul_le_mul_of_nonneg_right (hrow a) hr

/-- The quartic part `Σ_{jk∈G} w_jk (θ_j + θ_k)⁴ / 24` of [IM] Lemma `boring` (b). -/
noncomputable def Vq (G : Host N) (β : Fin N → ℝ) (θ : Fin N → ℝ) : ℝ :=
  ∑ p ∈ FourierAux.edges G, lam β p.1 p.2 * (1 - lam β p.1 p.2) * (θ p.1 + θ p.2) ^ 4 / 24

theorem Vq_le (G : Host N) (β : Fin N → ℝ) {whi : ℝ} (hwhi : ∀ j k, lam β j k * (1 - lam β j k) ≤ whi)
    (θ : Fin N → ℝ) : Vq G β θ ≤ whi * (2 * N / 3) * ∑ a, θ a ^ 4 := by
  have hw0 : ∀ j k, 0 ≤ lam β j k * (1 - lam β j k) := fun j k =>
    mul_nonneg (lam_mem β j k).1.le (by linarith [(lam_mem β j k).2])
  have h8 : ∀ x y : ℝ, (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := fun x y => by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + y), sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x * y)]
  unfold Vq
  calc ∑ p ∈ FourierAux.edges G, lam β p.1 p.2 * (1 - lam β p.1 p.2) * (θ p.1 + θ p.2) ^ 4 / 24
      ≤ ∑ p : Fin N × Fin N, whi / 3 * (θ p.1 ^ 4 + θ p.2 ^ 4) := by
        refine (sum_le_sum fun p _ => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => ?_)
        · have hw := hwhi p.1 p.2
          have := mul_le_mul hw (h8 (θ p.1) (θ p.2)) (by positivity) ((hw0 _ _).trans hw)
          nlinarith
        · have := (hw0 p.1 p.2).trans (hwhi p.1 p.2)
          positivity
    _ = whi * (2 * N / 3) * ∑ a, θ a ^ 4 := by
        rw [← mul_sum, Fintype.sum_prod_type]
        simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_sum]
        ring

/-! ### The bound -/

theorem setIntegral_pi_prod (I : Set ℝ) (hI : MeasurableSet I) (h : ℝ → ℝ) :
    ∫ ψ in Set.univ.pi (fun _ : Fin N => I), ∏ a, h (ψ a) = (∫ x in I, h x) ^ N := by
  rw [← integral_indicator (MeasurableSet.univ_pi fun _ => hI)]
  have e : (Set.univ.pi fun _ : Fin N => I).indicator (fun ψ => ∏ a, h (ψ a)) =
      fun ψ => ∏ a, I.indicator h (ψ a) := by
    funext ψ
    by_cases hψ : ψ ∈ Set.univ.pi fun _ : Fin N => I
    · rw [Set.indicator_of_mem hψ]
      exact prod_congr rfl fun a _ => (Set.indicator_of_mem (hψ a (Set.mem_univ _)) h).symm
    · rw [Set.indicator_of_notMem hψ]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hψ
      obtain ⟨a, ha⟩ := hψ
      exact (prod_eq_zero (mem_univ a) (Set.indicator_of_notMem ha h)).symm
  rw [e, integral_fintype_prod_volume_eq_prod (fun _ => I.indicator h), integral_indicator hI, prod_const,
    card_univ, Fintype.card_fin]

theorem integral_exp_sumsq : ∫ ψ : Fin N → ℝ, Real.exp (-(∑ a, ψ a ^ 2) / 2) = Real.sqrt (2 * Real.pi) ^ N := by
  have e : (fun ψ : Fin N → ℝ => Real.exp (-(∑ a, ψ a ^ 2) / 2)) = fun ψ => ∏ a, Real.exp (-(ψ a ^ 2) / 2) := by
    funext ψ; rw [← Real.exp_sum]; congr 1; rw [neg_div, sum_div, ← sum_neg_distrib]; simp [neg_div]
  rw [e, integral_fintype_prod_volume_eq_prod (fun _ x => Real.exp (-(x ^ 2) / 2)), prod_const, card_univ,
    Fintype.card_fin, integral_exp_neg_sq_div (by norm_num), mul_comm]

theorem qf_mulVec_of_diag {Q T : Matrix (Fin N) (Fin N) ℝ} (h : Tᵀ * Q * T = 1) (ψ : Fin N → ℝ) :
    GaussAux.qf Q (T *ᵥ ψ) = ∑ a, ψ a ^ 2 := by
  unfold GaussAux.qf
  rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← Matrix.mul_assoc, h, vecMul_one]
  simp [dotProduct, sq]

/-- **The quartic bound** (notes/im_explicit.md, Lemma CUT3 (2)). -/
theorem quartic_bound (C : ℝ) : ∃ N₀ : ℕ, ∃ cQ KQ : ℝ, 0 ≤ cQ ∧ 0 ≤ KQ ∧ ∀ N ≥ N₀, ∀ (G : Host N)
    (β : Fin N → ℝ) (L r : ℝ), 0 < L → 0 ≤ r → G.IsNearComplete 2 →
    (∀ j k, Real.exp (-(6 * C)) * L ≤ lam β j k * (1 - lam β j k) ∧
      lam β j k * (1 - lam β j k) ≤ Real.exp (6 * C) * L) →
    cQ * L * N * r ^ 4 ≤ 1 →
    ∫ φ in Set.univ.pi (fun _ : Fin N => Set.Icc (-r) r), Real.exp (-(GaussAux.qf (Qw G β) φ) / 2 + Vq G β φ) ≤
      Real.exp (KQ / L) * ∫ φ, GaussAux.gw (Qw G β) φ := by
  obtain ⟨N₀, K, hgood⟩ := goodT_of_weights C
  set e6 := Real.exp (6 * C) with he6
  have he6p : 0 < e6 := Real.exp_pos _
  set K' := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  refine ⟨max N₀ 1, 2 / 3 * e6 * K' ^ 8, 20 * e6 * K' ^ 4, by positivity, by positivity,
    fun N hN G β L r hL hr hG hw hcond => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨T, hT⟩ := hgood N (le_of_max_le_left hN) G β L hL hG hw
  set Q := Qw G β with hQ
  set s := L * N with hs
  have hs0 : 0 < s := mul_pos hL hNr
  have hrow : ∀ a, ∑ b, |T a b| ≤ K' := fun a => (hT.row a).trans (le_max_left _ _)
  have hcol : ∀ b, ∑ a, |T a b| ≤ K' := fun b => (hT.col b).trans (le_max_left _ _)
  have hrowI : ∀ a, ∑ b, |T⁻¹ a b| ≤ K' := fun a => (hT.rowInv a).trans (le_max_left _ _)
  set c := s ^ (-(1 : ℝ) / 2) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hs0 _
  have hcc : c * c = s⁻¹ := by
    rw [hc, ← Real.rpow_add hs0, ← Real.rpow_neg_one]; norm_num
  set T' := c • T with hT'
  have hdiag : T'ᵀ * Q * T' = 1 := by
    have h := hT.diag
    rw [hT', transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcc]
    rw [Matrix.mul_smul, Matrix.smul_mul] at h
    exact h
  have hdetT : T.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hT.diag
    rw [det_mul, det_mul, det_one, h0, mul_zero] at h
    exact zero_ne_one h
  have hdet : T'.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hdiag
    rw [det_mul, det_mul, det_one, h0, mul_zero] at h
    exact zero_ne_one h
  have hinv : T'⁻¹ = c⁻¹ • T⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hT', Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc0.ne',
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetT), one_smul]
  set R := c⁻¹ * K' * r with hR
  set a := 2 * e6 * K' ^ 4 / (3 * L * N) with ha
  have ha0 : 0 ≤ a := by positivity
  have hc4 : c⁻¹ ^ 4 = s ^ 2 := by
    have : c⁻¹ * c⁻¹ = s := by rw [← mul_inv, hcc, inv_inv]
    calc c⁻¹ ^ 4 = (c⁻¹ * c⁻¹) * (c⁻¹ * c⁻¹) := by ring
      _ = s ^ 2 := by rw [this]; ring
  have haR : a * R ^ 4 ≤ 1 := by
    have e : a * R ^ 4 = 2 / 3 * e6 * K' ^ 8 * L * N * r ^ 4 := by
      rw [ha, hR, mul_pow, mul_pow, hc4, hs]; field_simp
    rw [e]; exact hcond
  -- the integrands
  set g : (Fin N → ℝ) → ℝ := fun φ => Real.exp (-(GaussAux.qf Q φ) / 2 + Vq G β φ) with hg
  set H : (Fin N → ℝ) → ℝ := fun ψ => ∏ b, Real.exp (-(ψ b ^ 2) / 2 + a * ψ b ^ 4) with hH
  set box : Set (Fin N → ℝ) := Set.univ.pi fun _ : Fin N => Set.Icc (-r) r with hbox
  set boxR : Set (Fin N → ℝ) := Set.univ.pi fun _ : Fin N => Set.Icc (-R) R with hboxR
  set pre := (fun ψ => T' *ᵥ ψ) ⁻¹' box with hpre
  have hcontT : Continuous fun ψ : Fin N → ℝ => T' *ᵥ ψ := Continuous.matrix_mulVec continuous_const continuous_id
  have hboxm : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hprem : MeasurableSet pre := hcontT.measurable hboxm
  have hpreR : pre ⊆ boxR := fun ψ hψ b _ => by
    have hφ : ∀ d, |(T' *ᵥ ψ) d| ≤ r := fun d => abs_le.2 (hψ d (Set.mem_univ _))
    have e : ψ = T'⁻¹ *ᵥ (T' *ᵥ ψ) := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
    have hrow' : ∀ d, ∑ e, |T'⁻¹ d e| ≤ c⁻¹ * K' := fun d => by
      rw [hinv]
      simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hc0), ← mul_sum]
      exact mul_le_mul_of_nonneg_left (hrowI d) (inv_pos.mpr hc0).le
    have := abs_mulVec_le hr hrow' hφ b
    rw [← e] at this
    exact abs_le.1 this
  have hpoint : ∀ ψ ∈ pre, g (T' *ᵥ ψ) ≤ H ψ := fun ψ _ => by
    simp only [hg, hH]
    rw [← Real.exp_sum, Real.exp_le_exp, qf_mulVec_of_diag hdiag, sum_add_distrib, ← mul_sum]
    have hV := Vq_le G β (fun j k => (hw j k).2) (T' *ᵥ ψ)
    have hT4 := sum_pow_four_mulVec_le hK'0 hrow hcol ψ
    have hsc : ∑ b, (T' *ᵥ ψ) b ^ 4 = c ^ 4 * ∑ b, (T *ᵥ ψ) b ^ 4 := by
      rw [hT', smul_mulVec, mul_sum]; simp only [Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun b _ => by ring
    have hc4' : c ^ 4 = (s ^ 2)⁻¹ := by rw [← hc4, inv_pow, inv_inv]
    have hVa : Vq G β (T' *ᵥ ψ) ≤ a * ∑ b, ψ b ^ 4 := by
      refine hV.trans ?_
      rw [hsc, hc4']
      have h1 : e6 * L * (2 * N / 3) * ((s ^ 2)⁻¹ * ∑ b, (T *ᵥ ψ) b ^ 4) ≤
          e6 * L * (2 * N / 3) * ((s ^ 2)⁻¹ * (K' ^ 4 * ∑ b, ψ b ^ 4)) := by gcongr
      refine h1.trans (le_of_eq ?_)
      rw [ha, hs]; field_simp
    have e2 : -(∑ b, ψ b ^ 2) / 2 = ∑ b, -(ψ b ^ 2) / 2 := by
      rw [neg_div, sum_div, ← sum_neg_distrib]; simp [neg_div]
    linarith
  have hHc : Continuous H := by simp only [hH]; fun_prop
  have hgc : Continuous g := by
    simp only [hg, Vq, GaussAux.qf]; fun_prop
  have hboxRc : IsCompact boxR := isCompact_univ_pi fun _ => isCompact_Icc
  have hHint : IntegrableOn H boxR := hHc.continuousOn.integrableOn_compact hboxRc
  -- change of variables
  have hcov := MainAux.setIntegral_comp_mulVec hdet hboxm hgc.aestronglyMeasurable
  have hcov2 := MainAux.setIntegral_comp_mulVec hdet MeasurableSet.univ
    (GaussAux.continuous_gw Q).aestronglyMeasurable
  simp only [Set.preimage_univ, Measure.restrict_univ, smul_eq_mul] at hcov hcov2
  have hgw : ∫ φ, GaussAux.gw Q φ = |T'.det| * Real.sqrt (2 * Real.pi) ^ N := by
    have e : (fun ψ => GaussAux.gw Q (T' *ᵥ ψ)) = fun ψ : Fin N → ℝ => Real.exp (-(∑ a, ψ a ^ 2) / 2) := by
      funext ψ; simp only [GaussAux.gw, qf_mulVec_of_diag hdiag]
    rw [e, integral_exp_sumsq] at hcov2
    have hd0 : 0 < |T'.det| := abs_pos.mpr hdet
    field_simp at hcov2
    linarith
  have hd0 : 0 < |T'.det| := abs_pos.mpr hdet
  have hbox_eq : ∫ φ in box, g φ = |T'.det| * ∫ ψ in pre, g (T' *ᵥ ψ) := by
    rw [hcov]; field_simp
  have hstep : ∫ ψ in pre, g (T' *ᵥ ψ) ≤ (Real.sqrt (2 * Real.pi) * (1 + 30 * a)) ^ N := by
    calc ∫ ψ in pre, g (T' *ᵥ ψ) ≤ ∫ ψ in pre, H ψ :=
          setIntegral_mono_on ((hgc.comp hcontT).continuousOn.integrableOn_compact hboxRc |>.mono_set hpreR)
            (hHint.mono_set hpreR) hprem hpoint
      _ ≤ ∫ ψ in boxR, H ψ :=
          setIntegral_mono_set hHint (Filter.Eventually.of_forall fun ψ => by positivity)
            (Filter.Eventually.of_forall hpreR)
      _ = (∫ x in Set.Icc (-R) R, Real.exp (-(x ^ 2) / 2 + a * x ^ 4)) ^ N :=
          setIntegral_pi_prod _ measurableSet_Icc (fun x => Real.exp (-(x ^ 2) / 2 + a * x ^ 4))
      _ ≤ (Real.sqrt (2 * Real.pi) * (1 + 30 * a)) ^ N :=
          pow_le_pow_left₀ (setIntegral_nonneg measurableSet_Icc fun x _ => by positivity)
            (integral_quartic_1d ha0 haR) N
  have hexp : (1 + 30 * a) ^ N ≤ Real.exp (20 * e6 * K' ^ 4 / L) := by
    calc (1 + 30 * a) ^ N ≤ Real.exp (30 * a) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (30 * a)]) N
      _ = Real.exp (20 * e6 * K' ^ 4 / L) := by
          rw [← Real.exp_nat_mul]; congr 1; rw [ha]; field_simp; ring
  calc ∫ φ in box, g φ = |T'.det| * ∫ ψ in pre, g (T' *ᵥ ψ) := hbox_eq
    _ ≤ |T'.det| * (Real.sqrt (2 * Real.pi) * (1 + 30 * a)) ^ N := mul_le_mul_of_nonneg_left hstep hd0.le
    _ = (1 + 30 * a) ^ N * (|T'.det| * Real.sqrt (2 * Real.pi) ^ N) := by rw [mul_pow]; ring
    _ ≤ Real.exp (20 * e6 * K' ^ 4 / L) * (|T'.det| * Real.sqrt (2 * Real.pi) ^ N) :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = Real.exp (20 * e6 * K' ^ 4 / L) * ∫ φ, GaussAux.gw Q φ := by rw [hgw]

end MainAux

end RegularSampling.IM
