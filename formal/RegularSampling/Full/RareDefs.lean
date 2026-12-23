/-
  Definitions for Part IV of full_proof.md (rare events of the exposure process), and the basic facts about them used
  by HYP and RD: fixed suffixes `R_k`, `y_j(k)`, `D_k`, typicality, extreme vertices, counts of graphs.
-/
import RegularSampling.Full.Design
import RegularSampling.Full.Exact
import RegularSampling.Full.Tilt
import RegularSampling.Full.Queue
import RegularSampling.Graph.NbhdSymm

namespace RegularSampling

namespace Rare

open FullParams

/-! ### Definitions -/

/-- The suffix `R_k`: the `k` vertices with the largest indices. -/
def suffix (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => n - k ≤ (i : ℕ)

/-- `y_j(k) = e(j, R_k ∖ j)` in the graph `A`. -/
def yk {n : ℕ} (A : Fin n → Fin n → Bool) (j : Fin n) (k : ℕ) : ℕ :=
  ((suffix n k).filter fun i => i ≠ j ∧ A j i = true).card

/-- `D_k = λ(k − 1)` and `D̄_k = (1 − λ)(k − 1)` with `λ = d/(n − 1)`. -/
noncomputable def Dk (n d k : ℕ) : ℝ := (lam n d : ℝ) * ((k - 1 : ℕ) : ℝ)
noncomputable def Dbk (n d k : ℕ) : ℝ := (1 - (lam n d : ℝ)) * ((k - 1 : ℕ) : ℝ)

/-- The ratio `r_j(k) = y_j(k)/D_k` and co-ratio `r̄_j(k) = (k − 1 − y_j(k))/D̄_k`. -/
noncomputable def rk {n : ℕ} (d : ℕ) (A : Fin n → Fin n → Bool) (j : Fin n) (k : ℕ) : ℝ := yk A j k / Dk n d k
noncomputable def rbk {n : ℕ} (d : ℕ) (A : Fin n → Fin n → Bool) (j : Fin n) (k : ℕ) : ℝ :=
  (((k - 1 : ℕ) : ℝ) - yk A j k) / Dbk n d k

/-- `j` is `(θ_lo, θ_hi)`-extreme at `k`: `r_j(k) < θ_lo`, `r_j(k) > θ_hi` or `r̄_j(k) < θ_lo`. -/
def Extreme {n : ℕ} (d : ℕ) (θlo θhi : ℝ) (A : Fin n → Fin n → Bool) (j : Fin n) (k : ℕ) : Prop :=
  rk d A j k < θlo ∨ θhi < rk d A j k ∨ rbk d A j k < θlo

/-- `Typ_s`: every `j ∈ R_s` has `|y_j(s) − D_s| ≤ η₁ D_s`. -/
def Typ {n : ℕ} (d : ℕ) (η₁ : ℝ) (s : ℕ) (A : Fin n → Fin n → Bool) : Prop :=
  ∀ j ∈ suffix n s, |(yk A j s : ℝ) - Dk n d s| ≤ η₁ * Dk n d s

open Classical in
/-- The number of d-regular graphs with property `E`. -/
noncomputable def cnt (n d : ℕ) (E : (Fin n → Fin n → Bool) → Prop) : ℕ := ((regAdj n d).filter E).card

/-- The Poisson rate `h(x) = x log x − x + 1`. -/
noncomputable def hRate (x : ℝ) : ℝ := x * Real.log x - x + 1

/-- `v` lies on the path of `A` in SAR-FULL: visitable, and `A` is one of its completions. -/
def OnPath (Θ : FullParams) (n d : ℕ) (A : Fin n → Fin n → Bool) (v : RegNode n) : Prop :=
  Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v ∧ A ∈ v.completions d

/-- The out-of-order set `X = {a, …, n − 1} ∖ R` of a node with residual set `R` and least residual vertex `a`. -/
def outOfOrder {n : ℕ} (v : RegNode n) : Finset (Fin n) :=
  if h : v.residual.Nonempty then (Finset.univ.filter fun i => v.residual.min' h ≤ i) \ v.residual else ∅

/-- `𝒢_m`: every node of the path at stage `≥ m` has `|X| ≤ η₁ D`. -/
def OrderGood (Θ : FullParams) (n d : ℕ) (η₁ : ℝ) (m : ℕ) (A : Fin n → Fin n → Bool) : Prop :=
  ∀ v, OnPath Θ n d A v → m ≤ v.m → ((outOfOrder v).card : ℝ) ≤ η₁ * Dk n d v.m


section HypAux
open Finset

theorem yk_eq_nbhd {n : ℕ} (A : Fin n → Fin n → Bool) (j : Fin n) (k : ℕ) :
    yk A j k = (nbhd A j ∩ (suffix n k).erase j).card := by
  unfold yk nbhd; congr 1; ext i
  simp only [mem_filter, mem_inter, mem_erase, mem_univ, true_and]
  tauto

theorem card_suffix {n k : ℕ} (hk : k ≤ n) : (suffix n k).card = k := by
  have h : (suffix n k).map Fin.valEmbedding = Finset.Ico (n - k) n := by
    ext x
    simp only [suffix, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨a, h, rfl⟩; exact ⟨h, a.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← card_map Fin.valEmbedding, h, Nat.card_Ico]; omega

/-- Transfer a tail bound for a uniform `d`-subset of `V ∖ j` to `y_j(k)` in a uniform d-regular graph. -/
theorem hyp_transfer (n d k : ℕ) (j : Fin n) (hd : d ≤ n - 1) (Q : ℕ → Prop) [DecidablePred Q] (X : ℝ)
    (hX : ((((univ.erase j).powersetCard d).filter fun S => Q (S ∩ (suffix n k).erase j).card).card : ℝ) ≤
      ((n - 1).choose d : ℝ) * X) :
    (cnt n d (fun A => Q (yk A j k)) : ℝ) ≤ X * (regAdj n d).card := by
  classical
  have h := card_nbhd_prop n d j (fun S => Q (S ∩ (suffix n k).erase j).card)
  have hc : cnt n d (fun A => Q (yk A j k)) =
      ((regAdj n d).filter fun A => Q (nbhd A j ∩ (suffix n k).erase j).card).card := by
    unfold cnt; congr 1; ext A; simp only [mem_filter, yk_eq_nbhd]
  have hC : (0 : ℝ) < (n - 1).choose d := by exact_mod_cast Nat.choose_pos hd
  rw [hc]
  have h' : (((regAdj n d).filter fun A => Q (nbhd A j ∩ (suffix n k).erase j).card).card : ℝ) *
      ((n - 1).choose d) = ((((univ.erase j).powersetCard d).filter fun S => Q (S ∩ (suffix n k).erase j).card).card : ℝ) *
      (regAdj n d).card := by exact_mod_cast h
  have hN : (0 : ℝ) ≤ (regAdj n d).card := by positivity
  rw [← mul_le_mul_iff_of_pos_right hC, h']
  calc _ ≤ ((n - 1).choose d : ℝ) * X * (regAdj n d).card := mul_le_mul_of_nonneg_right hX hN
    _ = _ := by ring

/-- The setting of HYP: `U = V ∖ j`, `T = R_k ∖ j`. -/
theorem hyp_setting (n k : ℕ) (hk : k ≤ n) (j : Fin n) (hj : j ∈ suffix n k) :
    (univ.erase j).card = n - 1 ∧ ((suffix n k).erase j).card = k - 1 ∧
      (suffix n k).erase j ⊆ univ.erase j := by
  refine ⟨?_, ?_, erase_subset_erase _ (subset_univ _)⟩
  · rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
  · rw [card_erase_of_mem hj, card_suffix hk]

theorem Dk_eq (n d k : ℕ) : Dk n d k = (d : ℝ) / ((n - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) := by
  unfold Dk FullParams.lam; push_cast; ring

theorem Dbk_eq (n d k : ℕ) (hd : d ≤ n - 1) (hn : 0 < n - 1) :
    Dbk n d k = ((n - 1 - d : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) := by
  unfold Dbk FullParams.lam
  have : ((n - 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub hd]; push_cast; field_simp

theorem cnt_le (n d : ℕ) (E : (Fin n → Fin n → Bool) → Prop) : (cnt n d E : ℝ) ≤ (regAdj n d).card := by
  classical
  unfold cnt; exact_mod_cast card_filter_le _ _

theorem Dk_nonneg (n d k : ℕ) : 0 ≤ Dk n d k := by rw [Dk_eq]; positivity

end HypAux

end Rare

end RegularSampling
