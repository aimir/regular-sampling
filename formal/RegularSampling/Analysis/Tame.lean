/-
  Part II of full_proof.md: β-model estimates on the complete host `K_m`, stated as leaves.
  * II.1: [IM] Theorem 1.2 for tame sequences (`im1_tame`), with `F_p` real and positive;
  * II.2 QINV: the inverse of a weighted signless Laplacian of `K_m` (`qinv`);
  * II.3 MV: mean-value control of the β-model solution (`mv`), and uniqueness of solutions (`sol_unique`);
  * II.4 TAME-λ: near-regular sequences with few bounded outliers are tame (`tame_lambda`, in `TameLambda.lean`);
  * II.5 SWAP: the exact switching identity (`swap_identity`) and its asymptotic form (`swap_asymp`);
  * the Poisson-binomial mode bound used by RD (IV.2) (`pb_mode`, [Da]).
  The node-level lemmas TILT and RD are in `Full/Tilt.lean`.
-/
import RegularSampling.Analysis.IM
import RegularSampling.Analysis.Qinv
import RegularSampling.Analysis.MVProof
import RegularSampling.Analysis.TameDefs
import RegularSampling.Analysis.TamePair
import RegularSampling.Analysis.SwapProof
import RegularSampling.Analysis.PoissonBinomial

namespace RegularSampling.IM

open scoped BigOperators

variable {m : ℕ}

/-! Definitions and the proof of SWAP (i) are in `Analysis/TameDefs.lean`.

### Leaves -/

/-- **II.1 (IM1)**: [IM] Theorem 1.2 on `K_m` at `β = β*(y)` (so `δ = 0`). `F_p` is real and positive (the
cumulants are real because `c_ℓ ∈ iˡℝ` and `Y`, `−Y` have the same law), and `N = F_p (1 + θ)` with
`|θ| ≤ c m^{−p}`. Follows from `count_formula`. -/
theorem im1_tame (p : ℕ) (hp : 1 ≤ p) (σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ y : Fin m → ℕ, IIone σ B C y →
      0 < FpSeq p σ y ∧ |(count (completeHost m) y : ℝ) - FpSeq p σ y| ≤ c * (m : ℝ) ^ (-(p : ℝ)) * FpSeq p σ y := by
  sorry

/-- **QINV (II.2).** A weighted signless Laplacian of `K_m` (`m ≥ 6`) with weights in `[w_min, w_max]` is invertible,
and `‖Q⁻¹‖_{∞→∞} ≤ Ξ(w_min/w_max) / ((m − 1) w_min)`. -/
theorem qinv (hm : 6 ≤ m) (w : Fin m → Fin m → ℝ) (wmin wmax : ℝ) (hmin : 0 < wmin)
    (hsymm : ∀ j k, w j k = w k j) (hw : ∀ j k, j ≠ k → wmin ≤ w j k ∧ w j k ≤ wmax) :
    IsUnit (slap w).det ∧
      ∀ j, ∑ k, |(slap w)⁻¹ j k| ≤ xi (wmin / wmax) / (((m : ℝ) - 1) * wmin) :=
  QinvAux.qinv_main hm w wmin wmax hmin hsymm hw

/-- **MV (II.3).** Let `w ∈ [w̲, w̄]` within `2T` of every pair sum `β_j + β_k`. If `‖Δ‖_∞ ≤ a` and
`ρ := a Ξ(w̲/w̄) / ((m − 1) w̲) < T`, then `F(β + η) = F(β) + Δ` for some `η` with `‖η‖_∞ ≤ ρ` and
`‖η‖₁ ≤ ‖Δ‖₁ Ξ / ((m − 1) w̲)`. (Continuation in `θ ∈ [0, 1]`, QINV for the averaged Jacobian.) -/
theorem mv (hm : 6 ≤ m) (β Δ : Fin m → ℝ) (a T wlo whi : ℝ) (hT : 0 < T) (hwlo : 0 < wlo)
    (hw : ∀ j k, j ≠ k → ∀ x, |x - (β j + β k)| ≤ 2 * T → wlo ≤ logisticDeriv x ∧ logisticDeriv x ≤ whi)
    (hΔ : ∀ j, |Δ j| ≤ a) (hρ : a * xi (wlo / whi) / (((m : ℝ) - 1) * wlo) < T) :
    ∃ η : Fin m → ℝ, (∀ j, degMap (β + η) j = degMap β j + Δ j) ∧
      (∀ j, |η j| ≤ a * xi (wlo / whi) / (((m : ℝ) - 1) * wlo)) ∧
      ∑ j, |η j| ≤ (∑ j, |Δ j|) * xi (wlo / whi) / (((m : ℝ) - 1) * wlo) :=
  MVAux.mv_main hm β Δ a T wlo whi hT hwlo hw hΔ hρ

/-- **Uniqueness of the β-model solution** on `K_m` (`m ≥ 3`): the Jacobian `Q_w` is positive definite, so `F` is
injective; hence any solution of `F(β) = y` is `β*(y)`. -/
theorem sol_unique (hm : 3 ≤ m) (y : Fin m → ℕ) (β : Fin m → ℝ) (h : ∀ j, degMap β j = y j) :
    betaStar y = β :=
  MVAux.sol_unique_main hm y β h

/-! TAME-λ (II.4) is proved in `Analysis/TameLambda.lean`. -/

/-- **SWAP (i) (II.5), the exact identity.** For `x′ = x + e_a − e_b` (`x_b ≥ 1`), double counting the switchings
`G ↦ G − bv + av` gives `N(x) E_x[x_b − codeg(a, b) − 1{ab}] = N(x′) E_{x′}[x′_a − codeg(a, b) − 1{ab}]`. -/
theorem swap_identity (x : Fin m → ℕ) (a b : Fin m) (hab : a ≠ b) (hb : 1 ≤ x b) :
    ∑ A ∈ factors (completeHost m) x, ((x b : ℤ) - codeg A a b - if A a b = true then 1 else 0) =
      ∑ A ∈ factors (completeHost m) (swapSeq x a b),
        ((swapSeq x a b a : ℤ) - codeg A a b - if A a b = true then 1 else 0) :=
  swap_identity_aux x a b hab hb

/-- **SWAP (ii) (II.5), the asymptotic form.** If `x` and `x′ = x + e_a − e_b` both satisfy II.1, then
`N(x′)/N(x) = e^{β_b − β_a}(1 + θ)` with `|θ| ≤ c₁/(λ_res m)` and `β = β*(x)`. Uses [IM] Theorem 1.4 twice (at
`K_m` and at `K_m − av` with `β*(x)`) and MV (b). -/
theorem swap_asymp (σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ c₁ : ℝ, ∀ m ≥ m₀, ∀ x : Fin m → ℕ, ∀ a b : Fin m, a ≠ b → 1 ≤ x b →
      IIone σ B C x → IIone σ B C (swapSeq x a b) →
        |(count (completeHost m) (swapSeq x a b) : ℝ) / count (completeHost m) x -
            Real.exp (betaStar x b - betaStar x a)| ≤
          c₁ / (density (completeHost m) x * m) * Real.exp (betaStar x b - betaStar x a) :=
  SwapAux.swap_main σ B C hσ0 hσ1 hB hC

/-- **Poisson-binomial mode bound** (used in RD, IV.2 (ii)). If `Σ p_i = μ ∈ ℕ`, then `μ` is a mode ([Da]), and
Chebyshev gives `P(X = μ) ≥ (3/4) / (4√V + 1)` with `V = Σ p_i (1 − p_i)`. -/
theorem pb_mode {N : ℕ} (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (μ : ℕ) (hμ : ∑ i, p i = μ) :
    (3 / 4) / (4 * Real.sqrt (∑ i, p i * (1 - p i)) + 1) ≤ pbProb p μ :=
  PBAux.pb_mode p hp μ hμ

end RegularSampling.IM
