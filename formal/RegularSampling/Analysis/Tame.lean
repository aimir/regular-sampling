/-
  Part II of full_proof.md: β-model estimates on the complete host `K_m`, stated as leaves.
  * II.1: [IM] Theorem 1.2 for tame sequences (`im1_tame`), with `F_p` real and positive;
  * II.2 QINV: the inverse of a weighted signless Laplacian of `K_m` (`qinv`);
  * II.3 MV: mean-value control of the β-model solution (`mv`), and uniqueness of solutions (`sol_unique`);
  * II.4 TAME-λ: near-regular sequences with few bounded outliers are tame (`tame_lambda`);
  * II.5 SWAP: the exact switching identity (`swap_identity`) and its asymptotic form (`swap_asymp`);
  * the Poisson-binomial mode bound used by RD (IV.2) (`pb_mode`, [Da]).
  The node-level lemmas TILT and RD are in `Full/Tilt.lean`.
-/
import RegularSampling.Analysis.IM

namespace RegularSampling.IM

open scoped BigOperators

variable {m : ℕ}

/-! ### Definitions -/

/-- The β-model degree map on `K_m`: `F_j(β) = Σ_{k ≠ j} λ(β_j + β_k)`. -/
noncomputable def degMap (β : Fin m → ℝ) (j : Fin m) : ℝ := ∑ k ∈ Finset.univ.erase j, logistic (β j + β k)

/-- `w(x) = λ′(x) = λ(x)(1 − λ(x))`. -/
noncomputable def logisticDeriv (x : ℝ) : ℝ := logistic x * (1 - logistic x)

/-- `y` is **`C`-tame**: `β*(y)` solves the degree equations on `K_m` and has spread at most `C`. -/
def Tame (C : ℝ) (y : Fin m → ℕ) : Prop :=
  (∀ j, delta (completeHost m) y (betaStar y) j = 0) ∧ ∀ j k, |betaStar y j - betaStar y k| ≤ C

/-- The hypotheses of II.1 on `K_m`: even sum, `C`-tame, density `≤ 3/5` and `Λ ≥ B m^{σ−1}`. (Positivity and
`y_j ≤ m − 1` follow from tameness.) -/
def IIone (σ B C : ℝ) (y : Fin m → ℕ) : Prop :=
  Even (∑ j, y j) ∧ Tame C y ∧ density (completeHost m) y ≤ 3 / 5 ∧
    B * (m : ℝ) ^ (σ - 1) ≤ bigLambda (completeHost m) y

/-- `F_p(y)` on `K_m` at `β*(y)` with [IM]'s truncation orders (real part; it is real, II.1). -/
noncomputable def FpSeq (p : ℕ) (σ : ℝ) (y : Fin m → ℕ) : ℝ :=
  (formulaF (completeHost m) y (betaStar y) (ell0 p σ) (ell0 p σ - 2)).re

/-- The weighted signless Laplacian of `K_m` with weights `w`: `Q_jk = w_jk` (`j ≠ k`), `Q_jj = Σ_{l ≠ j} w_jl`. -/
def slap (w : Fin m → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun j k => if j = k then ∑ l ∈ Finset.univ.erase j, w j l else w j k

/-- QINV's constant `Ξ(α) = 1 + 2/α + 3/α²` (for `m ≥ 6`). -/
noncomputable def xi (α : ℝ) : ℝ := 1 + 2 / α + 3 / α ^ 2

open Classical in
/-- The `y`-factors of `G` (so `count G y` is their number). -/
noncomputable def factors (G : Host m) (y : Fin m → ℕ) : Finset (Fin m → Fin m → Bool) :=
  Finset.univ.filter (fun A : Fin m → Fin m → Bool =>
    (∀ j k, A j k = A k j) ∧ (∀ j k, A j k = true → G.adj j k = true) ∧
      ∀ j, (Finset.univ.filter (fun k => A j k = true)).card = y j)

/-- The codegree of `a` and `b` in `A`. -/
def codeg (A : Fin m → Fin m → Bool) (a b : Fin m) : ℕ :=
  (Finset.univ.filter fun v => A a v = true ∧ A b v = true).card

/-- `x + e_a − e_b`. -/
def swapSeq (x : Fin m → ℕ) (a b : Fin m) : Fin m → ℕ :=
  Function.update (Function.update x a (x a + 1)) b (x b - 1)

/-- `P(Σ_i Bernoulli(p_i) = k)` for independent Bernoulli variables. -/
noncomputable def pbProb {N : ℕ} (p : Fin N → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun S => S.card = k),
    (∏ i ∈ S, p i) * ∏ i ∈ Sᶜ, (1 - p i)

/-! ### Leaves -/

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
      ∀ j, ∑ k, |(slap w)⁻¹ j k| ≤ xi (wmin / wmax) / (((m : ℝ) - 1) * wmin) := by
  sorry

/-- **MV (II.3).** Let `w ∈ [w̲, w̄]` within `2T` of every pair sum `β_j + β_k`. If `‖Δ‖_∞ ≤ a` and
`ρ := a Ξ(w̲/w̄) / ((m − 1) w̲) < T`, then `F(β + η) = F(β) + Δ` for some `η` with `‖η‖_∞ ≤ ρ` and
`‖η‖₁ ≤ ‖Δ‖₁ Ξ / ((m − 1) w̲)`. (Continuation in `θ ∈ [0, 1]`, QINV for the averaged Jacobian.) -/
theorem mv (hm : 6 ≤ m) (β Δ : Fin m → ℝ) (a T wlo whi : ℝ) (hT : 0 < T) (hwlo : 0 < wlo)
    (hw : ∀ j k, j ≠ k → ∀ x, |x - (β j + β k)| ≤ 2 * T → wlo ≤ logisticDeriv x ∧ logisticDeriv x ≤ whi)
    (hΔ : ∀ j, |Δ j| ≤ a) (hρ : a * xi (wlo / whi) / (((m : ℝ) - 1) * wlo) < T) :
    ∃ η : Fin m → ℝ, (∀ j, degMap (β + η) j = degMap β j + Δ j) ∧
      (∀ j, |η j| ≤ a * xi (wlo / whi) / (((m : ℝ) - 1) * wlo)) ∧
      ∑ j, |η j| ≤ (∑ j, |Δ j|) * xi (wlo / whi) / (((m : ℝ) - 1) * wlo) := by
  sorry

/-- **Uniqueness of the β-model solution** on `K_m` (`m ≥ 3`): the Jacobian `Q_w` is positive definite, so `F` is
injective; hence any solution of `F(β) = y` is `β*(y)`. -/
theorem sol_unique (hm : 3 ≤ m) (y : Fin m → ℕ) (β : Fin m → ℝ) (h : ∀ j, degMap β j = y j) :
    betaStar y = β := by
  sorry

/-- **TAME-λ (II.4, two-sided form).** Let `D = λ(m − 1)` and `D̄ = (1 − λ)(m − 1)` with `0 < λ ≤ 1/2`. If a bulk
`Bk` of at least `(1 − δ)m` vertices has `|y_j − D| ≤ ηD`, every other vertex has `ε′ ≤ y_j/D ≤ K′` and
`(m − 1 − y_j)/D̄ ≥ ε′`, and `δ ≤ ε′/8`, `η ≤ 1/4`, `1/m ≤ ε′/16`, `ζ · 2¹⁰ e^{10C₁+10} < 1` with
`ζ = 2η + 2δ + 3δe^{2C₁}` and `C₁ = log(K′/ε′) + log(1/ε′) + 2`, then `y` is `(2C₁ + 2)`-tame. -/
theorem tame_lambda (hm : 6 ≤ m) (y : Fin m → ℕ) (lam ε' K' η δ : ℝ) (hlam0 : 0 < lam) (hlam : lam ≤ 1 / 2)
    (hε'0 : 0 < ε') (hε' : ε' ≤ 1 / 2) (hK' : 1 ≤ K') (Bk : Finset (Fin m))
    (hcard : (1 - δ) * m ≤ Bk.card)
    (hbulk : ∀ j ∈ Bk, |(y j : ℝ) - lam * ((m : ℝ) - 1)| ≤ η * (lam * ((m : ℝ) - 1)))
    (hout : ∀ j ∉ Bk, ε' ≤ (y j : ℝ) / (lam * ((m : ℝ) - 1)) ∧ (y j : ℝ) / (lam * ((m : ℝ) - 1)) ≤ K' ∧
      ε' ≤ (((m : ℝ) - 1) - y j) / ((1 - lam) * ((m : ℝ) - 1)))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε' / 8) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4) (hm' : 1 / (m : ℝ) ≤ ε' / 16)
    (hζ : (2 * η + 2 * δ + 3 * δ * Real.exp (2 * (Real.log (K' / ε') + Real.log (1 / ε') + 2))) * 2 ^ 10 *
      Real.exp (10 * (Real.log (K' / ε') + Real.log (1 / ε') + 2) + 10) < 1) :
    Tame (2 * (Real.log (K' / ε') + Real.log (1 / ε') + 2) + 2) y := by
  sorry

/-- **SWAP (i) (II.5), the exact identity.** For `x′ = x + e_a − e_b` (`x_b ≥ 1`), double counting the switchings
`G ↦ G − bv + av` gives `N(x) E_x[x_b − codeg(a, b) − 1{ab}] = N(x′) E_{x′}[x′_a − codeg(a, b) − 1{ab}]`. -/
theorem swap_identity (x : Fin m → ℕ) (a b : Fin m) (hab : a ≠ b) (hb : 1 ≤ x b) :
    ∑ A ∈ factors (completeHost m) x, ((x b : ℤ) - codeg A a b - if A a b = true then 1 else 0) =
      ∑ A ∈ factors (completeHost m) (swapSeq x a b),
        ((swapSeq x a b a : ℤ) - codeg A a b - if A a b = true then 1 else 0) := by
  sorry

/-- **SWAP (ii) (II.5), the asymptotic form.** If `x` and `x′ = x + e_a − e_b` both satisfy II.1, then
`N(x′)/N(x) = e^{β_b − β_a}(1 + θ)` with `|θ| ≤ c₁/(λ_res m)` and `β = β*(x)`. Uses [IM] Theorem 1.4 twice (at
`K_m` and at `K_m − av` with `β*(x)`) and MV (b). -/
theorem swap_asymp (σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ c₁ : ℝ, ∀ m ≥ m₀, ∀ x : Fin m → ℕ, ∀ a b : Fin m, a ≠ b → 1 ≤ x b →
      IIone σ B C x → IIone σ B C (swapSeq x a b) →
        |(count (completeHost m) (swapSeq x a b) : ℝ) / count (completeHost m) x -
            Real.exp (betaStar x b - betaStar x a)| ≤
          c₁ / (density (completeHost m) x * m) * Real.exp (betaStar x b - betaStar x a) := by
  sorry

/-- **Poisson-binomial mode bound** (used in RD, IV.2 (ii)). If `Σ p_i = μ ∈ ℕ`, then `μ` is a mode ([Da]), and
Chebyshev gives `P(X = μ) ≥ (3/4) / (4√V + 1)` with `V = Σ p_i (1 − p_i)`. -/
theorem pb_mode {N : ℕ} (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (μ : ℕ) (hμ : ∑ i, p i = μ) :
    (3 / 4) / (4 * Real.sqrt (∑ i, p i * (1 - p i)) + 1) ≤ pbProb p μ := by
  sorry

end RegularSampling.IM
