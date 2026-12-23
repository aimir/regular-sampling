/-
  [IM] Appendix B (Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731): Theorem `MishaMagic`, a bound for
  `|∫_{B − U_n(ρ)} H|` for a lattice-periodic `H`, in the appendix's own notation (independent of the rest of the paper).
  Leaf: `mishaMagic`. Explicit smallness conditions (Z0–Z6′, R1–R3) and Corrections 9, 10 are in
  `notes/im_explicit.md`, Step 5b.
-/
import Mathlib

namespace RegularSampling.IM

namespace MishaAux

open Finset Matrix MeasureTheory

variable {n : ℕ}

/-- `(M_property)` with one constant `κ ≥ 1`: the diagonal entries of `M` and `M⁻¹` lie in `[κ⁻¹, κ]`, and the
off-diagonal entries are at most `κ/n` in absolute value. -/
structure MProp (κ : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : Prop where
  det_ne : M.det ≠ 0
  diag : ∀ j, κ⁻¹ ≤ M j j ∧ M j j ≤ κ
  off : ∀ j k, j ≠ k → |M j k| ≤ κ / n
  diagInv : ∀ j, κ⁻¹ ≤ M⁻¹ j j ∧ M⁻¹ j j ≤ κ
  offInv : ∀ j k, j ≠ k → |M⁻¹ j k| ≤ κ / n

/-- The basic cell `B = {Σ_j t_j f_j : t ∈ (−½, ½]^n}` of the lattice `𝓛 = M ℤ^n` (`f_j` the columns of `M`). -/
def cellB (M : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ j, (M⁻¹ *ᵥ x) j ∈ Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)}

/-- `τ_B(x)`: the point of `B` congruent to `x` modulo `𝓛`. -/
noncomputable def wrapB (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  M *ᵥ fun j => (M⁻¹ *ᵥ x) j - ⌈(M⁻¹ *ᵥ x) j - 1 / 2⌉

/-- `U_n(t) = {x : ‖x‖_∞ ≤ t}`. -/
def Ucube (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) := {x | ∀ j, |x j| ≤ t}

/-- `U_J(t) = {x ∈ U_n(t) : x_j = 0 for j ∈ J}`. -/
def UJ (J : Finset (Fin n)) (t : ℝ) : Set (Fin n → ℝ) := {x | (∀ j, |x j| ≤ t) ∧ ∀ j ∈ J, x j = 0}

/-- Extend `y`, given on the coordinates outside `J`, by `0` on `J`. -/
def extJ (J : Finset (Fin n)) (y : {j // j ∉ J} → ℝ) : Fin n → ℝ := fun j => if h : j ∈ J then 0 else y ⟨j, h⟩

/-- `∫_W H(w + y) dy` over the cuboid `W = Π_{j ∉ J} [lo_j, hi_j]` of the coordinate subspace `{y : y_J = 0}`
(Lebesgue measure on the coordinates outside `J`). -/
noncomputable def sliceInt (H : (Fin n → ℝ) → ℂ) (J : Finset (Fin n)) (lo hi w : Fin n → ℝ) : ℂ :=
  ∫ y in Set.univ.pi (fun j : {j // j ∉ J} => Set.Icc (lo j) (hi j)), H (w + extJ J y)

/-- The tiles of Theorem `MishaMagic`: a set `J`, an axis-aligned cuboid `W` with `U_J(ρ/3) ⊆ W ⊆ U_J(4ρ/3)`, and a
base point `w ∈ (B + U_n(ρ/3)) ∩ span{e_j : j ∈ J}` with
(i) `|w_j| > ρ m_jj / (9 max_i m_ii)` for `j ∈ J`, and (ii) `τ_B(w + U_J(2ρ)) ∩ (B − B_abs) ≠ ∅`. -/
structure Tile (M : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) (Babs : Set (Fin n → ℝ)) (J : Finset (Fin n))
    (lo hi w : Fin n → ℝ) : Prop where
  cuboid : ∀ j, j ∉ J → -(4 / 3 * ρ) ≤ lo j ∧ lo j ≤ -(ρ / 3) ∧ ρ / 3 ≤ hi j ∧ hi j ≤ 4 / 3 * ρ
  near : ∃ x ∈ cellB M, ∀ j, |w j - x j| ≤ ρ / 3
  supp : ∀ j, j ∉ J → w j = 0
  big : ∀ j ∈ J, ρ * M j j / (9 * ⨆ i, M i i) < |w j|
  hit : ∃ y ∈ UJ J (2 * ρ), wrapB M (w + y) ∈ cellB M \ Babs

/-- **[IM] Theorem `MishaMagic`** (Appendix B). If `M` satisfies `(M_property)` and `ζ, ρ` are small enough
(depending only on `κ`), `H` is bounded, measurable and `𝓛`-periodic, `B_abs ⊆ B` contains every `x ∈ B` with
`Σ_j |x_j| 1_{|x_j| > ρ/3} > ζnρ/3` (`(S_property)`), and every tile integral is at most `L(|J|)`, then
`|∫_{B − U_n(ρ)} H| ≤ ∫_{B_abs} |H| + Σ_{j=1}^n (n ‖M‖_∞)^j L(j)`; here `‖M‖_∞ ≤ 2κ`. -/
theorem mishaMagic (κ : ℝ) (hκ : 1 ≤ κ) : ∃ ζs > 0, ∃ ρs > 0, ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
    MProp κ M → ∀ ζ ρ : ℝ, 0 < ζ → ζ ≤ ζs → 0 < ρ → ρ ≤ ρs →
    ∀ H : (Fin n → ℝ) → ℂ, Measurable H → (∃ C, ∀ x, ‖H x‖ ≤ C) →
      (∀ x (k : Fin n → ℤ), H (x + M *ᵥ fun j => (k j : ℝ)) = H x) →
    ∀ Babs : Set (Fin n → ℝ), MeasurableSet Babs → Babs ⊆ cellB M →
      {x | x ∈ cellB M ∧ ζ * n * ρ / 3 < ∑ j, if ρ / 3 < |x j| then |x j| else 0} ⊆ Babs →
    ∀ L : ℕ → ℝ, (∀ j, 0 ≤ L j) →
      (∀ J lo hi w, 1 ≤ J.card → Tile M ρ Babs J lo hi w → ‖sliceInt H J lo hi w‖ ≤ L J.card) →
        ‖∫ x in cellB M \ Ucube n ρ, H x‖ ≤ (∫ x in Babs, ‖H x‖) + ∑ j ∈ Icc 1 n, (2 * κ * n) ^ j * L j := by
  sorry

end MishaAux

end RegularSampling.IM
