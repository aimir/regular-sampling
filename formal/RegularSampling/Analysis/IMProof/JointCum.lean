/-
  [IM] layer L4: joint cumulants of polynomials in a Gaussian vector, on subsets of a finite vertex set. They are
  defined from the joint moments by the recursion `κ(U) = m(U) − Σ_{a ∈ T ⊊ U} κ(T) m(U ∖ T)` (`a = min U`). They are
  local and multilinear; for products of linear forms they are the connected Wick sums; for equal polynomials they are
  the cumulants of `kappaPoly`.
-/
import RegularSampling.Analysis.IMProof.Connected

namespace RegularSampling.IM

namespace CumAux

open Finset MvPolynomial

variable {n : ℕ} {V : Type*} [DecidableEq V] [LinearOrder V]

/-- The joint moment `E[Π_{i ∈ U} Q_i]`. -/
noncomputable def jm (S : Matrix (Fin n) (Fin n) ℝ) (Q : V → MvPolynomial (Fin n) ℂ) (U : Finset V) : ℂ :=
  gaussExp S (∏ i ∈ U, Q i)

/-- The subsets `T ⊊ U` containing `min U`. -/
def subMin (U : Finset V) (h : U.Nonempty) : Finset (Finset V) :=
  U.powerset.filter fun T => U.min' h ∈ T ∧ T ≠ U

theorem ssubset_of_mem_subMin {U : Finset V} {h : U.Nonempty} {T : Finset V} (hT : T ∈ subMin U h) : T ⊂ U := by
  rw [subMin, mem_filter, mem_powerset] at hT
  exact _root_.ssubset_iff_subset_ne.2 ⟨hT.1, hT.2.2⟩

/-- The joint cumulant `κ(Q_i : i ∈ U)`. -/
noncomputable def jk (S : Matrix (Fin n) (Fin n) ℝ) (Q : V → MvPolynomial (Fin n) ℂ) (U : Finset V) : ℂ :=
  Finset.strongInduction (p := fun _ => ℂ) (fun U ih => if h : U.Nonempty then
    jm S Q U - ∑ T ∈ (subMin U h).attach, ih T.1 (ssubset_of_mem_subMin T.2) * jm S Q (U \ T.1) else 0) U

theorem jk_eq (S : Matrix (Fin n) (Fin n) ℝ) (Q : V → MvPolynomial (Fin n) ℂ) (U : Finset V) :
    jk S Q U = if h : U.Nonempty then jm S Q U - ∑ T ∈ subMin U h, jk S Q T * jm S Q (U \ T) else 0 := by
  rw [jk, Finset.strongInduction_eq]
  split_ifs with h
  · congr 1
    exact sum_attach (subMin U h) (fun T => jk S Q T * jm S Q (U \ T))
  · rfl

theorem jk_empty (S : Matrix (Fin n) (Fin n) ℝ) (Q : V → MvPolynomial (Fin n) ℂ) : jk S Q ∅ = 0 := by
  rw [jk_eq, dif_neg Finset.not_nonempty_empty]

/-- Locality: `κ(Q_i : i ∈ U)` depends only on the `Q_i` with `i ∈ U`. -/
theorem jk_congr (S : Matrix (Fin n) (Fin n) ℝ) {Q Q' : V → MvPolynomial (Fin n) ℂ} :
    ∀ U : Finset V, (∀ i ∈ U, Q i = Q' i) → jk S Q U = jk S Q' U := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hQ
    have hm : ∀ W ⊆ U, jm S Q W = jm S Q' W := fun W hW => by
      unfold jm; rw [prod_congr rfl fun i hi => hQ i (hW hi)]
    rw [jk_eq S Q U, jk_eq S Q' U]
    by_cases h : U.Nonempty
    · have hs : ∑ T ∈ subMin U h, jk S Q T * jm S Q (U \ T) = ∑ T ∈ subMin U h, jk S Q' T * jm S Q' (U \ T) :=
        sum_congr rfl fun T hT => by
          have hTU := ssubset_of_mem_subMin hT
          rw [ih T hTU (fun i hi => hQ i (hTU.1 hi)), hm (U \ T) sdiff_subset]
      rw [dif_pos h, dif_pos h, hm U subset_rfl, hs]
    · rw [dif_neg h, dif_neg h]

/-! ### Multilinearity -/

theorem jm_update_of_not_mem (S : Matrix (Fin n) (Fin n) ℝ) (Q : V → MvPolynomial (Fin n) ℂ) {i : V}
    (z : MvPolynomial (Fin n) ℂ) {W : Finset V} (hi : i ∉ W) : jm S (Function.update Q i z) W = jm S Q W := by
  unfold jm
  rw [prod_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) z Q]

theorem jk_update_of_not_mem (S : Matrix (Fin n) (Fin n) ℝ) (Q : V → MvPolynomial (Fin n) ℂ) {i : V}
    (z : MvPolynomial (Fin n) ℂ) {W : Finset V} (hi : i ∉ W) : jk S (Function.update Q i z) W = jk S Q W :=
  jk_congr S W fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) z Q

theorem prod_update (Q : V → MvPolynomial (Fin n) ℂ) {i : V} (z : MvPolynomial (Fin n) ℂ) {W : Finset V}
    (hi : i ∈ W) : ∏ j ∈ W, Function.update Q i z j = z * ∏ j ∈ W.erase i, Q j := by
  rw [← mul_prod_erase W _ hi, Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_erase hj) z Q

theorem jm_update_add (S : Matrix (Fin n) (Fin n) ℝ) (Q : V → MvPolynomial (Fin n) ℂ) {i : V}
    (x y : MvPolynomial (Fin n) ℂ) {W : Finset V} (hi : i ∈ W) :
    jm S (Function.update Q i (x + y)) W = jm S (Function.update Q i x) W + jm S (Function.update Q i y) W := by
  unfold jm
  rw [prod_update Q _ hi, prod_update Q _ hi, prod_update Q _ hi, add_mul, gaussExp_add]

theorem jm_update_smul (S : Matrix (Fin n) (Fin n) ℝ) (Q : V → MvPolynomial (Fin n) ℂ) {i : V} (c : ℂ)
    (x : MvPolynomial (Fin n) ℂ) {W : Finset V} (hi : i ∈ W) :
    jm S (Function.update Q i (c • x)) W = c * jm S (Function.update Q i x) W := by
  unfold jm
  rw [prod_update Q _ hi, prod_update Q _ hi, smul_eq_C_mul, mul_assoc, gaussExp_C_mul]

theorem jk_update_add (S : Matrix (Fin n) (Fin n) ℝ) (Q : V → MvPolynomial (Fin n) ℂ) (i : V)
    (x y : MvPolynomial (Fin n) ℂ) :
    ∀ U : Finset V, i ∈ U → jk S (Function.update Q i (x + y)) U =
      jk S (Function.update Q i x) U + jk S (Function.update Q i y) U := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hi
    have h : U.Nonempty := ⟨i, hi⟩
    rw [jk_eq S _ U, jk_eq S _ U, jk_eq S _ U, dif_pos h, dif_pos h, dif_pos h, jm_update_add S Q x y hi]
    have hs : ∑ T ∈ subMin U h, jk S (Function.update Q i (x + y)) T * jm S (Function.update Q i (x + y)) (U \ T) =
        ∑ T ∈ subMin U h, jk S (Function.update Q i x) T * jm S (Function.update Q i x) (U \ T) +
        ∑ T ∈ subMin U h, jk S (Function.update Q i y) T * jm S (Function.update Q i y) (U \ T) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun T hT => ?_
      have hTU := ssubset_of_mem_subMin hT
      by_cases hiT : i ∈ T
      · have hn : i ∉ U \ T := fun h' => (mem_sdiff.1 h').2 hiT
        rw [ih T hTU hiT, jm_update_of_not_mem S Q _ hn, jm_update_of_not_mem S Q _ hn,
          jm_update_of_not_mem S Q _ hn]
        ring
      · have hm : i ∈ U \ T := mem_sdiff.2 ⟨hi, hiT⟩
        rw [jk_update_of_not_mem S Q _ hiT, jk_update_of_not_mem S Q _ hiT, jk_update_of_not_mem S Q _ hiT,
          jm_update_add S Q x y hm]
        ring
    rw [hs]; ring

theorem jk_update_smul (S : Matrix (Fin n) (Fin n) ℝ) (Q : V → MvPolynomial (Fin n) ℂ) (i : V) (c : ℂ)
    (x : MvPolynomial (Fin n) ℂ) :
    ∀ U : Finset V, i ∈ U → jk S (Function.update Q i (c • x)) U = c * jk S (Function.update Q i x) U := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hi
    have h : U.Nonempty := ⟨i, hi⟩
    rw [jk_eq S _ U, jk_eq S _ U, dif_pos h, dif_pos h, jm_update_smul S Q c x hi]
    have hs : ∑ T ∈ subMin U h, jk S (Function.update Q i (c • x)) T * jm S (Function.update Q i (c • x)) (U \ T) =
        c * ∑ T ∈ subMin U h, jk S (Function.update Q i x) T * jm S (Function.update Q i x) (U \ T) := by
      rw [mul_sum]
      refine sum_congr rfl fun T hT => ?_
      have hTU := ssubset_of_mem_subMin hT
      by_cases hiT : i ∈ T
      · have hn : i ∉ U \ T := fun h' => (mem_sdiff.1 h').2 hiT
        rw [ih T hTU hiT, jm_update_of_not_mem S Q _ hn, jm_update_of_not_mem S Q _ hn]
        ring
      · have hm : i ∈ U \ T := mem_sdiff.2 ⟨hi, hiT⟩
        rw [jk_update_of_not_mem S Q _ hiT, jk_update_of_not_mem S Q _ hiT, jm_update_smul S Q c x hm]
        ring
    rw [hs]; ring

/-- The joint cumulant over all vertices, as a multilinear map. -/
noncomputable def jkML [Fintype V] (S : Matrix (Fin n) (Fin n) ℝ) :
    (Π _ : V, MvPolynomial (Fin n) ℂ) →ₘₗ[ℂ] ℂ where
  toFun Q := jk S Q univ
  map_update_add' := by
    intro _ Q i x y
    convert jk_update_add S Q i x y univ (mem_univ i)
  map_update_smul' := by
    intro _ Q i c x
    rw [RingHom.id_apply, smul_eq_mul]
    convert jk_update_smul S Q i c x univ (mem_univ i)

/-! ### Products of linear forms: the connected Wick sum -/

theorem prod_hz {H : Type*} [DecidableEq H] (A : Finset H) (vl : H → V) (f : H → MvPolynomial (Fin n) ℂ)
    (W : Finset V) : ∏ i ∈ W, ∏ x ∈ A.filter (fun x => vl x = i), f x = ∏ x ∈ hz A vl W, f x := by
  rw [← prod_fiberwise_of_maps_to (s := hz A vl W) (g := vl) (t := W)
    (fun x hx => (mem_filter.1 (show x ∈ A.filter fun x => vl x ∈ W from hx)).2)]
  refine prod_congr rfl fun i hi => prod_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter, hz]
  constructor
  · rintro ⟨hx, rfl⟩; exact ⟨⟨hx, hi⟩, rfl⟩
  · rintro ⟨⟨hx, -⟩, rfl⟩; exact ⟨hx, rfl⟩

theorem subMin_insert {U : Finset V} (h : U.Nonempty) :
    U.powerset.filter (fun T => U.min' h ∈ T) = insert U (subMin U h) := by
  ext T
  simp only [mem_filter, mem_powerset, mem_insert, subMin]
  constructor
  · rintro ⟨hTU, ha⟩
    by_cases hT : T = U
    · exact Or.inl hT
    · exact Or.inr ⟨hTU, ha, hT⟩
  · rintro (hT | ⟨hTU, ha, -⟩)
    · rw [hT]; exact ⟨subset_rfl, min'_mem U h⟩
    · exact ⟨hTU, ha⟩

theorem not_mem_subMin {U : Finset V} (h : U.Nonempty) : U ∉ subMin U h := by
  simp [subMin]

/-- **Joint cumulants of products of linear forms are connected Wick sums** ([IM] Theorem `cums`). -/
theorem jk_eq_ConnW {H : Type*} [Fintype H] [DecidableEq H] [LinearOrder H] [Fintype V]
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (A : Finset H) (vl : H → V) (b : H → Fin n → ℂ)
    (Q : V → MvPolynomial (Fin n) ℂ) (hQ : ∀ i, Q i = ∏ x ∈ A.filter (fun x => vl x = i), linF (b x)) :
    ∀ U : Finset V, U.Nonempty → jk S Q U = ConnW (fun x y => covL S (b x) (b y)) A vl U := by
  have hjm : ∀ W : Finset V, jm S Q W = Wsum (fun x y => covL S (b x) (b y)) (hz A vl W) := fun W => by
    unfold jm
    simp_rw [hQ]
    rw [prod_hz, gaussExp_prod_linF hS]
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro h
    rw [jk_eq, dif_pos h, hjm U, Wsum_decomp _ (min'_mem U h), subMin_insert h, sum_insert (not_mem_subMin h)]
    have hs : ∑ T ∈ subMin U h, jk S Q T * jm S Q (U \ T) =
        ∑ T ∈ subMin U h, ConnW (fun x y => covL S (b x) (b y)) A vl T *
          Wsum (fun x y => covL S (b x) (b y)) (hz A vl (U \ T)) := sum_congr rfl fun T hT => by
      have hTU := ssubset_of_mem_subMin hT
      have haT : U.min' h ∈ T := by simp only [subMin, mem_filter] at hT; exact hT.2.1
      rw [ih T hTU ⟨_, haT⟩, hjm]
    rw [hs, Finset.sdiff_self]
    have h0 : hz A vl (∅ : Finset V) = ∅ := by ext x; simp [hz]
    rw [h0, Wsum_empty]
    ring

/-! ### Equal polynomials: the cumulants of `kappaPoly` -/

theorem sum_subMin_card {U : Finset V} (h : U.Nonempty) (f : ℕ → ℂ) :
    ∑ T ∈ subMin U h, f T.card = ∑ s ∈ range (U.card - 1), ((U.card - 1).choose s : ℂ) * f (s + 1) := by
  set a := U.min' h
  have ha : a ∈ U := min'_mem U h
  have hcard : (U.erase a).card = U.card - 1 := card_erase_of_mem ha
  have hbij : ∑ T ∈ subMin U h, f T.card = ∑ W ∈ (U.erase a).powerset.erase (U.erase a), f (W.card + 1) := by
    refine sum_nbij' (fun T => T.erase a) (fun W => insert a W) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [subMin, mem_filter, mem_powerset] at hT
      refine mem_erase.2 ⟨fun he => hT.2.2 ?_, mem_powerset.2 (erase_subset_erase a hT.1)⟩
      rw [← insert_erase hT.2.1, he, insert_erase ha]
    · intro W hW
      obtain ⟨hne, hW⟩ := mem_erase.1 hW
      rw [mem_powerset] at hW
      simp only [subMin, mem_filter, mem_powerset]
      refine ⟨insert_subset ha (hW.trans (erase_subset a U)), mem_insert_self a W, fun he => hne ?_⟩
      rw [← he, erase_insert (fun h' => (notMem_erase a U) (hW h'))]
    · intro T hT
      simp only [subMin, mem_filter] at hT
      exact insert_erase hT.2.1
    · intro W hW
      have hW' := mem_powerset.1 (mem_erase.1 hW).2
      exact erase_insert (fun h' => (notMem_erase a U) (hW' h'))
    · intro T hT
      simp only [subMin, mem_filter] at hT
      rw [card_erase_of_mem hT.2.1, Nat.sub_add_cancel (card_pos.2 ⟨a, hT.2.1⟩)]
  rw [hbij, sum_erase_eq_sub (mem_powerset_self _), sum_powerset_apply_card (fun k => f (k + 1)), hcard,
    sum_range_succ, Nat.choose_self]
  simp [nsmul_eq_mul]

theorem jk_const (S : Matrix (Fin n) (Fin n) ℝ) (P : MvPolynomial (Fin n) ℂ) :
    ∀ U : Finset V, jk S (fun _ => P) U = cumulant (fun s => gaussExp S (P ^ s)) U.card := by
  have hjm : ∀ W : Finset V, jm S (fun _ => P) W = gaussExp S (P ^ W.card) := fun W => by
    unfold jm; rw [prod_const]
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    rw [jk_eq]
    by_cases h : U.Nonempty
    · rw [dif_pos h, hjm]
      obtain ⟨r, hr⟩ : ∃ r, U.card = r + 1 := ⟨U.card - 1, by have := h.card_pos; omega⟩
      have hs : ∑ T ∈ subMin U h, jk S (fun _ => P) T * jm S (fun _ => P) (U \ T) =
          ∑ T ∈ subMin U h, cumulant (fun s => gaussExp S (P ^ s)) T.card * gaussExp S (P ^ (U.card - T.card)) :=
        sum_congr rfl fun T hT => by
          have hTU := ssubset_of_mem_subMin hT
          rw [ih T hTU, hjm, card_sdiff_of_subset hTU.1]
      rw [hs, sum_subMin_card h (fun t => cumulant (fun s => gaussExp S (P ^ s)) t * gaussExp S (P ^ (U.card - t))),
        hr, cumulant, Nat.add_sub_cancel, ← Fin.sum_univ_eq_sum_range]
      congr 1
      refine sum_congr rfl fun s _ => ?_
      rw [show r + 1 - (s + 1) = r - s by omega]
      ring
    · rw [dif_neg h, not_nonempty_iff_eq_empty.1 h, card_empty, cumulant]

end CumAux

end RegularSampling.IM
