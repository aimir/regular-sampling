/-
  [IM] layer L4: Wick's formula as a sum over pairings. A pairing of a finset `Z` of half-edges is a fixed-point-free
  involution of `Z` (extended by the identity); its weight is the product of `c x (σ x)` over its pairs `x < σ x`.
  `E[Π_{x ∈ Z} L_x] = Σ_{pairings σ of Z} Π Cov(L_x, L_{σ x})`.
-/
import RegularSampling.Analysis.IMProof.Wick

namespace RegularSampling.IM

namespace CumAux

open Finset MvPolynomial

variable {H : Type*} [Fintype H] [DecidableEq H] [LinearOrder H]

/-- `σ` is a perfect matching of `Z`: an involution whose fixed points are exactly the points outside `Z`. -/
def IsPairing (Z : Finset H) (σ : Equiv.Perm H) : Prop := (∀ x, σ (σ x) = x) ∧ ∀ x, (σ x = x ↔ x ∉ Z)

instance (Z : Finset H) : DecidablePred (IsPairing Z) := fun _ => by unfold IsPairing; infer_instance

/-- The pairings of `Z`. -/
def pairings (Z : Finset H) : Finset (Equiv.Perm H) := univ.filter (IsPairing Z)

/-- The weight `Π_{x < σ x} c x (σ x)`. -/
def pw (c : H → H → ℂ) (σ : Equiv.Perm H) : ℂ := ∏ x ∈ univ.filter (fun x => x < σ x), c x (σ x)

/-- Wick's sum over the pairings of `Z`. -/
def Wsum (c : H → H → ℂ) (Z : Finset H) : ℂ := ∑ σ ∈ pairings Z, pw c σ

omit [LinearOrder H] in
theorem mem_pairings {Z : Finset H} {σ : Equiv.Perm H} : σ ∈ pairings Z ↔ IsPairing Z σ := by
  simp [pairings]

theorem Wsum_empty (c : H → H → ℂ) : Wsum c ∅ = 1 := by
  have h : pairings (∅ : Finset H) = {1} := by
    ext σ
    rw [mem_pairings, mem_singleton]
    constructor
    · rintro ⟨-, h⟩; ext x; simp [(h x).2 (notMem_empty x)]
    · rintro rfl; exact ⟨fun x => rfl, fun x => by simp⟩
  rw [Wsum, h, sum_singleton, pw]
  simp

omit [LinearOrder H] in
theorem IsPairing.mem_iff {Z : Finset H} {σ : Equiv.Perm H} (h : IsPairing Z σ) (x : H) : σ x ∈ Z ↔ x ∈ Z := by
  constructor
  · intro hx; by_contra hn; have := (h.2 x).2 hn; rw [this] at hx; exact hn hx
  · intro hx; by_contra hn; have := (h.2 (σ x)).2 hn; rw [h.1 x] at this; exact (h.2 x).1 this.symm hx

omit [LinearOrder H] in
theorem IsPairing.ne {Z : Finset H} {σ : Equiv.Perm H} (h : IsPairing Z σ) {x : H} (hx : x ∈ Z) : σ x ≠ x :=
  fun he => ((h.2 x).1 he) hx

omit [LinearOrder H] in
/-- Removing the pair `{x₀, σ x₀}`. -/
theorem IsPairing.swap {Z : Finset H} {σ : Equiv.Perm H} (h : IsPairing Z σ) {x₀ : H} (hx₀ : x₀ ∈ Z) :
    IsPairing ((Z.erase x₀).erase (σ x₀)) (Equiv.swap x₀ (σ x₀) * σ) ∧
      ∀ x, x ≠ x₀ → x ≠ σ x₀ → (Equiv.swap x₀ (σ x₀) * σ) x = σ x := by
  set y := σ x₀ with hy
  have hyx : y ≠ x₀ := h.ne hx₀
  have hσy : σ y = x₀ := h.1 x₀
  have hoth : ∀ x, x ≠ x₀ → x ≠ y → σ x ≠ x₀ ∧ σ x ≠ y := fun x h1 h2 => by
    constructor
    · intro he; apply h2
      calc x = σ (σ x) := (h.1 x).symm
        _ = σ x₀ := by rw [he]
        _ = y := hy.symm
    · intro he; apply h1; exact σ.injective (he.trans hy)
  have hτ : ∀ x, x ≠ x₀ → x ≠ y → (Equiv.swap x₀ y * σ) x = σ x := fun x h1 h2 => by
    obtain ⟨a, b⟩ := hoth x h1 h2
    simp only [Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_of_ne_of_ne a b
  have hx0 : (Equiv.swap x₀ y * σ) x₀ = x₀ := by simp [Equiv.Perm.mul_apply, ← hy]
  have hy0 : (Equiv.swap x₀ y * σ) y = y := by simp [Equiv.Perm.mul_apply, hσy]
  refine ⟨⟨fun x => ?_, fun x => ?_⟩, hτ⟩
  · by_cases h1 : x = x₀
    · subst h1; rw [hx0, hx0]
    by_cases h2 : x = y
    · subst h2; rw [hy0, hy0]
    obtain ⟨a, b⟩ := hoth x h1 h2
    rw [hτ x h1 h2, hτ (σ x) a b, h.1 x]
  · by_cases h1 : x = x₀
    · subst h1; simp [hx0]
    by_cases h2 : x = y
    · subst h2; simp [hy0]
    rw [hτ x h1 h2, h.2 x]
    simp [h1, h2]

omit [LinearOrder H] in
/-- Adding the pair `{x₀, y}`. -/
theorem IsPairing.unswap {Z : Finset H} {x₀ y : H} {τ : Equiv.Perm H}
    (h : IsPairing ((Z.erase x₀).erase y) τ) (hx₀ : x₀ ∈ Z) (hy : y ∈ Z) (hne : y ≠ x₀) :
    IsPairing Z (Equiv.swap x₀ y * τ) ∧ (Equiv.swap x₀ y * τ) x₀ = y := by
  have hτx : τ x₀ = x₀ := (h.2 x₀).2 (by simp)
  have hτy : τ y = y := (h.2 y).2 (by simp)
  have hoth : ∀ x, x ≠ x₀ → x ≠ y → τ x ≠ x₀ ∧ τ x ≠ y := fun x h1 h2 => by
    constructor
    · intro he; apply h1; rw [← h.1 x, he, hτx]
    · intro he; apply h2; rw [← h.1 x, he, hτy]
  have hσ : ∀ x, x ≠ x₀ → x ≠ y → (Equiv.swap x₀ y * τ) x = τ x := fun x h1 h2 => by
    obtain ⟨a, b⟩ := hoth x h1 h2
    simp only [Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_of_ne_of_ne a b
  have hx0 : (Equiv.swap x₀ y * τ) x₀ = y := by simp [Equiv.Perm.mul_apply, hτx]
  have hy0 : (Equiv.swap x₀ y * τ) y = x₀ := by simp [Equiv.Perm.mul_apply, hτy]
  refine ⟨⟨fun x => ?_, fun x => ?_⟩, hx0⟩
  · by_cases h1 : x = x₀
    · subst h1; rw [hx0, hy0]
    by_cases h2 : x = y
    · subst h2; rw [hy0, hx0]
    obtain ⟨a, b⟩ := hoth x h1 h2
    rw [hσ x h1 h2, hσ (τ x) a b, h.1 x]
  · by_cases h1 : x = x₀
    · subst h1; rw [hx0]; simp [hne, hx₀]
    by_cases h2 : x = y
    · subst h2; rw [hy0]; simp [hne.symm, hy]
    rw [hσ x h1 h2, h.2 x]
    simp [h1, h2]

/-- The weight of a pairing whose least point `x₀` is paired with `y`. -/
theorem pw_swap (c : H → H → ℂ) {Z : Finset H} {σ : Equiv.Perm H} (h : IsPairing Z σ) {x₀ : H} (hx₀ : x₀ ∈ Z)
    (hlt : x₀ < σ x₀) : pw c σ = c x₀ (σ x₀) * pw c (Equiv.swap x₀ (σ x₀) * σ) := by
  obtain ⟨hτ, hτσ⟩ := h.swap hx₀
  set y := σ x₀ with hy
  set τ := Equiv.swap x₀ y * σ with hτdef
  have hτx : τ x₀ = x₀ := (hτ.2 x₀).2 (by simp)
  have hτy : τ y = y := (hτ.2 y).2 (by simp)
  have hσy : σ y = x₀ := h.1 x₀
  have hfil : univ.filter (fun x => x < σ x) = insert x₀ (univ.filter (fun x => x < τ x)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases h1 : x = x₀
    · subst h1; simp only [true_or, iff_true]; exact hlt
    by_cases h2 : x = y
    · subst h2; rw [hσy, hτy]; simp [h1, le_of_lt hlt]
    rw [hτσ x h1 h2]; simp [h1]
  have hx0n : x₀ ∉ univ.filter (fun x => x < τ x) := by simp [hτx]
  rw [pw, hfil, prod_insert hx0n, pw]
  congr 1
  refine prod_congr rfl fun x hx => ?_
  have hxτ : x < τ x := (mem_filter.1 hx).2
  have h1 : x ≠ x₀ := fun he => by rw [he, hτx] at hxτ; exact lt_irrefl _ hxτ
  have h2 : x ≠ y := fun he => by rw [he, hτy] at hxτ; exact lt_irrefl _ hxτ
  rw [hτσ x h1 h2]

/-- **Wick's recursion for pairings**: pair the least point `x₀` of `Z` with each `y`. -/
theorem Wsum_rec (c : H → H → ℂ) {Z : Finset H} (hZ : Z.Nonempty) :
    Wsum c Z = ∑ y ∈ Z.erase (Z.min' hZ), c (Z.min' hZ) y * Wsum c ((Z.erase (Z.min' hZ)).erase y) := by
  set x₀ := Z.min' hZ with hx₀def
  have hx₀ : x₀ ∈ Z := min'_mem Z hZ
  have hmaps : ∀ σ ∈ pairings Z, σ x₀ ∈ Z.erase x₀ := fun σ hσ => by
    have h := mem_pairings.1 hσ
    exact mem_erase.2 ⟨h.ne hx₀, (h.mem_iff x₀).2 hx₀⟩
  rw [Wsum, ← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨hyx, hyZ⟩ := mem_erase.1 hy
  have hlt : x₀ < y := lt_of_le_of_ne (min'_le Z y hyZ) (Ne.symm hyx)
  rw [Wsum, mul_sum]
  refine sum_nbij' (fun σ => Equiv.swap x₀ y * σ) (fun τ => Equiv.swap x₀ y * τ) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨hσ, hσy⟩ := mem_filter.1 hσ
    have h := (mem_pairings.1 hσ).swap hx₀
    rw [hσy] at h
    exact mem_pairings.2 h.1
  · intro τ hτ
    obtain ⟨h1, h2⟩ := (mem_pairings.1 hτ).unswap hx₀ hyZ hyx
    exact mem_filter.2 ⟨mem_pairings.2 h1, h2⟩
  · intro σ _; simp [← mul_assoc]
  · intro τ _; simp [← mul_assoc]
  · intro σ hσ
    obtain ⟨hσ, hσy⟩ := mem_filter.1 hσ
    have := pw_swap c (mem_pairings.1 hσ) hx₀ (by rw [hσy]; exact hlt)
    rw [hσy] at this
    exact this

/-- **Wick's formula for linear forms**: `E[Π_{x ∈ Z} L_x] = Σ_{pairings σ} Π_{x < σ x} Cov(L_x, L_{σ x})`. -/
theorem gaussExp_prod_linF {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (b : H → Fin n → ℂ) (Z : Finset H) :
    gaussExp S (∏ x ∈ Z, linF (b x)) = Wsum (fun x y => covL S (b x) (b y)) Z := by
  induction h : Z.card using Nat.strong_induction_on generalizing Z with
  | _ k ih =>
    rcases Z.eq_empty_or_nonempty with rfl | hZ
    · rw [prod_empty, gaussExp_one, Wsum_empty]
    rw [Wsum_rec _ hZ, ← mul_prod_erase Z _ (min'_mem Z hZ), gaussExp_linF_mul_prod hS]
    refine sum_congr rfl fun y hy => ?_
    have hy' := mem_erase.1 hy
    rw [ih ((Z.erase (Z.min' hZ)).erase y).card (by
      rw [← h, card_erase_of_mem hy, card_erase_of_mem (min'_mem Z hZ)]; have := hZ.card_pos; omega) _ rfl]

/-- A finset with a pairing has even size. -/
theorem IsPairing.even_card {Z : Finset H} {σ : Equiv.Perm H} (h : IsPairing Z σ) : Even Z.card := by
  have hsplit : Z = Z.filter (fun x => x < σ x) ∪ Z.filter (fun x => σ x < x) := by
    ext x
    simp only [mem_union, mem_filter]
    constructor
    · intro hx
      rcases lt_or_gt_of_ne (h.ne hx) with h1 | h1
      · exact Or.inr ⟨hx, h1⟩
      · exact Or.inl ⟨hx, h1⟩
    · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
  have hdisj : Disjoint (Z.filter (fun x => x < σ x)) (Z.filter (fun x => σ x < x)) := by
    rw [disjoint_filter]; intro x _ h1 h2; exact lt_asymm h1 h2
  have hcard : (Z.filter (fun x => σ x < x)).card = (Z.filter (fun x => x < σ x)).card := by
    refine card_nbij' σ σ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxZ, hlt⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨(h.mem_iff x).2 hxZ, by rw [h.1 x]; exact hlt⟩
    · intro x hx
      obtain ⟨hxZ, hlt⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨(h.mem_iff x).2 hxZ, by rw [h.1 x]; exact hlt⟩
    · intro x _; exact h.1 x
    · intro x _; exact h.1 x
  rw [hsplit, card_union_of_disjoint hdisj, hcard]
  exact ⟨_, rfl⟩

end CumAux

end RegularSampling.IM
