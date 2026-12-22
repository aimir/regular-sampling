/-
  The β-model and the Isaev–McKay formula F_p ([IM] = M. Isaev, B. D. McKay, Asymptotic enumeration of graph factors
  by cumulant expansion, arXiv:2508.18731, Theorem 1.2), for a host graph `G` on `Fin m` and degrees `y`.
  Gaussian expectations of polynomials are defined algebraically through Wick's (Isserlis') formula, so no measure
  theory is needed.
-/
import Mathlib

namespace RegularSampling.IM

open scoped BigOperators

variable {m : ℕ}

/-- A host graph on `Fin m`: a symmetric, loopless adjacency relation. -/
structure Host (m : ℕ) where
  adj : Fin m → Fin m → Bool
  symm : ∀ j k, adj j k = adj k j
  loopless : ∀ j, adj j j = false

/-- The complete graph minus at most `e` edges. -/
def Host.IsNearComplete (G : Host m) (e : ℕ) : Prop :=
  ((Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ G.adj p.1 p.2 = false)).card ≤ e)

/-- The complete graph `K_m`. -/
def completeHost (m : ℕ) : Host m where
  adj j k := decide (j ≠ k)
  symm j k := by simp [eq_comm]
  loopless j := by simp

open Classical in
/-- `N(G, y)`: the number of spanning subgraphs of `G` with degree sequence `y`. -/
noncomputable def count (G : Host m) (y : Fin m → ℕ) : ℕ :=
  (Finset.univ.filter (fun A : Fin m → Fin m → Bool =>
    (∀ j k, A j k = A k j) ∧ (∀ j k, A j k = true → G.adj j k = true) ∧
      ∀ j, (Finset.univ.filter (fun k => A j k = true)).card = y j)).card

/-- The logistic function `λ(x) = eˣ/(1 + eˣ)`. -/
noncomputable def logistic (x : ℝ) : ℝ := Real.exp x / (1 + Real.exp x)

/-- `λ_jk = λ(β_j + β_k)`. -/
noncomputable def lam (β : Fin m → ℝ) (j k : Fin m) : ℝ := logistic (β j + β k)

/-- Host degree `g_j`. -/
def hostDeg (G : Host m) (j : Fin m) : ℕ := (Finset.univ.filter (fun k => G.adj j k = true)).card

/-- `δ_j = Σ_{k : jk ∈ G} λ_jk − y_j`: the error of `β` as a solution of the degree equations. -/
noncomputable def delta (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (j : Fin m) : ℝ :=
  (∑ k ∈ Finset.univ.filter (fun k => G.adj j k = true), lam β j k) - y j

open Classical in
/-- The β-model estimate `β*(y)` on `K_m`: a solution of `Σ_{k ≠ j} λ(β_j + β_k) = y_j` (all `δ_j = 0`) if one exists
(it is then unique), and `0` otherwise. -/
noncomputable def betaStar (y : Fin m → ℕ) : Fin m → ℝ :=
  if h : ∃ β, ∀ j, delta (completeHost m) y β j = 0 then h.choose else 0

/-- Density `λ = Σ y / Σ g` and `Λ = λ(1 − λ)`. -/
noncomputable def density (G : Host m) (y : Fin m → ℕ) : ℝ :=
  (∑ j, (y j : ℝ)) / ∑ j, (hostDeg G j : ℝ)

noncomputable def bigLambda (G : Host m) (y : Fin m → ℕ) : ℝ := density G y * (1 - density G y)

/-- The weighted signless Laplacian `Q_w`, with `w_jk = λ_jk (1 − λ_jk)` on the edges of `G`. Its inverse is the
covariance of the Gaussian `Y` in [IM, Thm 1.2] (there written `(Λ n A)⁻¹`). -/
noncomputable def Qw (G : Host m) (β : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun j k =>
    if j = k then ∑ l ∈ Finset.univ.filter (fun l => G.adj j l = true), lam β j l * (1 - lam β j l)
    else if G.adj j k = true then lam β j k * (1 - lam β j k) else 0

/-- `M(G, y) = Π_{jk ∈ G} (1 + e^{β_j + β_k}) · e^{−Σ y_j β_j}`. -/
noncomputable def bigM (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) : ℝ :=
  (∏ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ G.adj p.1 p.2 = true),
      (1 + Real.exp (β p.1 + β p.2))) * Real.exp (-(∑ j, (y j : ℝ) * β j))

/-- Taylor coefficients `c_ℓ(λ)` of `f_λ(z) = log(1 + λ(e^{iz} − 1))` at `z = 0`. -/
noncomputable def taylorCoeff (ℓ : ℕ) (lamv : ℝ) : ℂ :=
  iteratedDeriv ℓ (fun z : ℂ => Complex.log (1 + lamv * (Complex.exp (Complex.I * z) - 1))) 0 / ℓ.factorial

/-- Wick's formula: `E[Y_{i₁} ⋯ Y_{i_L}]` for a centred Gaussian vector with covariance `S`, as the sum over perfect
matchings of the positions of the product of the matched covariances (zero for odd `L`). -/
noncomputable def wick (S : Matrix (Fin m) (Fin m) ℝ) : List (Fin m) → ℂ
  | [] => 1
  | i :: rest => ∑ p : Fin rest.length, (S i (rest.get p) : ℂ) * wick S (rest.eraseIdx p)
termination_by l => l.length
decreasing_by simp [List.length_eraseIdx]

/-- The Gaussian expectation of a polynomial, extended linearly from monomials by Wick's formula. -/
noncomputable def gaussExp (S : Matrix (Fin m) (Fin m) ℝ) (P : MvPolynomial (Fin m) ℂ) : ℂ :=
  ∑ e ∈ P.support, P.coeff e * wick S ((Finset.univ : Finset (Fin m)).toList.flatMap fun j => List.replicate (e j) j)

/-- Cumulants from moments: `κ_r = μ_r − Σ_{s=1}^{r−1} C(r−1, s−1) κ_s μ_{r−s}`. -/
noncomputable def cumulant (μ : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | r + 1 => μ (r + 1) - ∑ s : Fin r, (Nat.choose r s : ℂ) * cumulant μ (s + 1) * μ (r - s)
termination_by r => r
decreasing_by omega

/-- The polynomial `R_{ℓ₀}(θ) = i Σ_j δ_j θ_j + Σ_{ℓ=3}^{ℓ₀} Σ_{jk ∈ G} c_ℓ(λ_jk) (θ_j + θ_k)^ℓ` of [IM, Thm 1.2]. -/
noncomputable def polyR (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (ℓ₀ : ℕ) : MvPolynomial (Fin m) ℂ :=
  (∑ j, MvPolynomial.C (Complex.I * delta G y β j) * MvPolynomial.X j) +
    ∑ ℓ ∈ Finset.Icc 3 ℓ₀, ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ G.adj p.1 p.2 = true),
      MvPolynomial.C (taylorCoeff ℓ (lam β p.1 p.2)) * (MvPolynomial.X p.1 + MvPolynomial.X p.2) ^ ℓ

/-- The formula `F_p(G, y, β) = 2 M (2π)^{−m/2} |Q_w|^{−1/2} exp(Σ_{r=1}^{r₀} κ_r / r!)`, where `κ_r` are the
cumulants of `R_{ℓ₀}(Y)` for `Y ~ N(0, Q_w⁻¹)`. It is complex in general, and real when `δ = 0`. -/
noncomputable def formulaF (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (ℓ₀ r₀ : ℕ) : ℂ :=
  let S := (Qw G β)⁻¹
  let R := polyR G y β ℓ₀
  let κ := cumulant (fun s => gaussExp S (R ^ s))
  (2 * bigM G y β * (2 * Real.pi) ^ (-(m : ℝ) / 2) * (Qw G β).det ^ (-(1 : ℝ) / 2) : ℝ) *
    Complex.exp (∑ r ∈ Finset.Icc 1 r₀, κ r / r.factorial)

end RegularSampling.IM
