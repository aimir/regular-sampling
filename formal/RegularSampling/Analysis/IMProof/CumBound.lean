/-
  [IM] layer L4: Lemma EC (`maxcumcor`) and Lemma ECD (`cumdiff`), with the spanning-tree count in place of [IM]'s
  pattern count. A connected pairing gives an order of the vertices (from any root) in which every later vertex is
  paired with an earlier one; `tree_sum` then bounds the sum over index choices by `n² (6n)^{r−1}`.
-/
import RegularSampling.Analysis.IMProof.JointCum
import RegularSampling.Analysis.IMProof.TreeSum

namespace RegularSampling.IM

namespace CumAux

open Finset

variable {H V : Type*} [Fintype H] [DecidableEq H] [LinearOrder H] [Fintype V] [DecidableEq V]
variable {A : Finset H} {vl : H → V}

omit [LinearOrder H] in
/-- **Greedy order**: a connected pairing of all vertices lets us list `m` distinct vertices from any root, each
later one paired with an earlier one. -/
theorem greedy {σ : Equiv.Perm H} (hσ : IsPairing (hz A vl univ) σ) (hc : Conn A vl univ σ) (ρ : V) :
    ∀ m, 1 ≤ m → m ≤ Fintype.card V → ∃ s : Fin m → V, Function.Injective s ∧ (∀ h : 0 < m, s ⟨0, h⟩ = ρ) ∧
      ∀ k : Fin m, k.val ≠ 0 → ∃ k' : Fin m, k' < k ∧ ∃ x ∈ A, vl x = s k ∧ vl (σ x) = s k' := by
  intro m hm1 hmV
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨fun _ => ρ, fun a b _ => Fin.ext (by omega), fun _ => rfl, fun k hk => ?_⟩
      exact absurd (by omega) hk
    obtain ⟨s, hinj, hroot, hpar⟩ := ih hm (by omega)
    set I := univ.image s with hI
    have hIcard : I.card = m := by rw [hI, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    -- `I` is not closed
    have hnc : ¬ Closed A vl σ I := by
      intro hcl
      have := hc I (subset_univ _) ⟨s ⟨0, hm⟩, mem_image_of_mem _ (mem_univ _)⟩ hcl
      have h2 := congrArg card this
      rw [hIcard, card_univ] at h2
      omega
    simp only [Closed, not_forall, exists_prop] at hnc
    obtain ⟨x, hx, hxo⟩ := hnc
    obtain ⟨hxA, hxI⟩ := mem_hz.1 hx
    obtain ⟨j₀, -, hj₀⟩ := mem_image.1 hxI
    refine ⟨Fin.snoc (α := fun _ => V) s (vl (σ x)), ?_, ?_, ?_⟩
    · intro a b hab
      induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last => rfl
        | cast b =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd (hab ▸ mem_image_of_mem s (mem_univ b)) hxo
      | cast a =>
        induction b using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact absurd (hab.symm ▸ mem_image_of_mem s (mem_univ a)) hxo
        | cast b =>
          simp only [Fin.snoc_castSucc] at hab
          rw [hinj hab]
    · intro h
      have : (⟨0, h⟩ : Fin (m + 1)) = Fin.castSucc ⟨0, hm⟩ := rfl
      rw [this, Fin.snoc_castSucc, hroot]
    · intro k hk
      induction k using Fin.lastCases with
      | last =>
        refine ⟨j₀.castSucc, Fin.castSucc_lt_last _, σ x, ?_, ?_, ?_⟩
        · exact (mem_hz.1 ((hσ.mem_iff x).2 (mem_hz.2 ⟨hxA, mem_univ _⟩))).1
        · simp
        · rw [hσ.1 x, Fin.snoc_castSucc, hj₀]
      | cast k =>
        obtain ⟨k', hk', y, hyA, hy1, hy2⟩ := hpar k hk
        refine ⟨k'.castSucc, Fin.castSucc_lt_castSucc_iff.2 hk', y, hyA, ?_, ?_⟩
        · rw [Fin.snoc_castSucc, hy1]
        · rw [Fin.snoc_castSucc, hy2]

/-! ### The weight of a connected pairing along a spanning tree -/

/-- The representative `min(y, σ y)` of the pair of `y`. -/
def rep (σ : Equiv.Perm H) (y : H) : H := min y (σ y)

theorem rep_mem_F {Z : Finset H} {σ : Equiv.Perm H} (h : IsPairing Z σ) {y : H} (hy : y ∈ Z) :
    rep σ y ∈ univ.filter (fun x => x < σ x) := by
  have hne := h.ne hy
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  unfold rep
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · rw [min_eq_right hlt.le, h.1 y]; exact hlt
  · rw [min_eq_left hlt.le]; exact hlt

theorem rep_pair {σ : Equiv.Perm H} (h : ∀ x, σ (σ x) = x) (y : H) :
    (rep σ y = y ∧ σ (rep σ y) = σ y) ∨ (rep σ y = σ y ∧ σ (rep σ y) = y) := by
  unfold rep
  rcases le_total y (σ y) with hle | hle
  · left; rw [min_eq_left hle]; exact ⟨rfl, rfl⟩
  · right; rw [min_eq_right hle, h y]; exact ⟨rfl, rfl⟩

/-- **The weight along a tree**: if each later vertex `k` of an ordering `s` is joined by the pair of the half-edge
`e k` to `s (par k)`, and `|c| ≤ A g` with `0 ≤ g ≤ 1` symmetric, then
`|pw c σ| ≤ A^{#pairs} Π_{k ≠ 0} g(s k, s (par k))` (for `c` depending on the vertex labels only). -/
theorem pw_le_tree {r : ℕ} {σ : Equiv.Perm H} {Z : Finset H} (hσ : IsPairing Z σ) (vl : H → V)
    (s : Fin (r + 1) → V) (hinj : Function.Injective s) (par : Fin (r + 1) → Fin (r + 1))
    (hpar : ∀ k : Fin (r + 1), k ≠ 0 → par k < k) (e : Fin (r + 1) → H)
    (he : ∀ k : Fin (r + 1), k ≠ 0 → e k ∈ Z ∧ vl (e k) = s k ∧ vl (σ (e k)) = s (par k))
    (cv : V → V → ℂ) (g : V → V → ℝ) (Ac : ℝ) (hAc : 0 ≤ Ac) (hg0 : ∀ p q, 0 ≤ g p q) (hg1 : ∀ p q, g p q ≤ 1)
    (hgs : ∀ p q, g p q = g q p) (hcv : ∀ p q, ‖cv p q‖ ≤ Ac * g p q) :
    ‖pw (fun x y => cv (vl x) (vl y)) σ‖ ≤
      Ac ^ (univ.filter (fun x => x < σ x)).card * ∏ k, (if k = 0 then 1 else g (s k) (s (par k))) := by
  classical
  set F := univ.filter (fun x => x < σ x) with hF
  set K := (univ : Finset (Fin (r + 1))).filter (fun k => k ≠ 0) with hK
  set G : H → ℝ := fun x => g (vl x) (vl (σ x)) with hG
  -- the tree pairs are distinct
  have hrepinj : Set.InjOn (fun k => rep σ (e k)) K := by
    intro k hk k' hk' hkk
    have hk0 : k ≠ 0 := (mem_filter.1 hk).2
    have hk0' : k' ≠ 0 := (mem_filter.1 hk').2
    obtain ⟨-, h1, h2⟩ := he k hk0
    obtain ⟨-, h1', h2'⟩ := he k' hk0'
    simp only at hkk
    rcases rep_pair hσ.1 (e k) with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases rep_pair hσ.1 (e k') with ⟨a', b'⟩ | ⟨a', b'⟩
    · have h3 : e k = e k' := by rw [← a, ← a', hkk]
      exact hinj (show s k = s k' by rw [← h1, ← h1', h3])
    · have h3 : e k = σ (e k') := by rw [← a, ← a', hkk]
      have e1 : k = par k' := hinj (show s k = s (par k') by rw [← h1, h3, h2'])
      have h5 : σ (e k) = e k' := by rw [h3, hσ.1]
      have e2 : par k = k' := hinj (show s (par k) = s k' by rw [← h2, h5, h1'])
      have h7 := hpar k hk0; have h8 := hpar k' hk0'
      rw [e2] at h7; rw [← e1] at h8
      exact absurd (lt_trans h8 h7) (lt_irrefl _)
    · have h3 : σ (e k) = e k' := by rw [← a, ← a', hkk]
      have e2 : par k = k' := hinj (show s (par k) = s k' by rw [← h2, h3, h1'])
      have h5 : e k = σ (e k') := by rw [← h3, hσ.1]
      have e1 : k = par k' := hinj (show s k = s (par k') by rw [← h1, h5, h2'])
      have h7 := hpar k hk0; have h8 := hpar k' hk0'
      rw [e2] at h7; rw [← e1] at h8
      exact absurd (lt_trans h8 h7) (lt_irrefl _)
    · have h3 : σ (e k) = σ (e k') := by rw [← a, ← a', hkk]
      exact hinj (show s k = s k' by rw [← h1, ← h1', σ.injective h3])
  have hsub : K.image (fun k => rep σ (e k)) ⊆ F := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
    exact rep_mem_F hσ (he k (mem_filter.1 hk).2).1
  have hGrep : ∀ k ∈ K, G (rep σ (e k)) = g (s k) (s (par k)) := fun k hk => by
    obtain ⟨-, h1, h2⟩ := he k (mem_filter.1 hk).2
    rcases rep_pair hσ.1 (e k) with ⟨a, b⟩ | ⟨a, b⟩
    · simp only [hG]; rw [b, a, h1, h2]
    · simp only [hG]; rw [b, a, h2, h1, hgs]
  calc ‖pw (fun x y => cv (vl x) (vl y)) σ‖ = ∏ x ∈ F, ‖cv (vl x) (vl (σ x))‖ := by
        rw [pw, norm_prod]
    _ ≤ ∏ x ∈ F, Ac * G x := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun x _ => hcv _ _
    _ = Ac ^ F.card * ∏ x ∈ F, G x := by rw [prod_mul_distrib, prod_const]
    _ ≤ Ac ^ F.card * ∏ x ∈ K.image (fun k => rep σ (e k)), G x := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hAc _)
        rw [← prod_sdiff hsub]
        have h1 : ∏ x ∈ F \ K.image (fun k => rep σ (e k)), G x ≤ 1 :=
          Finset.prod_le_one₀ (fun x _ => hg0 _ _) (fun x _ => hg1 _ _)
        have h2 : 0 ≤ ∏ x ∈ K.image (fun k => rep σ (e k)), G x := prod_nonneg fun x _ => hg0 _ _
        nlinarith
    _ = Ac ^ F.card * ∏ k ∈ K, g (s k) (s (par k)) := by
        rw [prod_image hrepinj]
        congr 1
        exact prod_congr rfl hGrep
    _ = Ac ^ F.card * ∏ k, (if k = 0 then 1 else g (s k) (s (par k))) := by
        congr 1
        rw [hK, prod_filter]
        refine prod_congr rfl fun k _ => ?_
        by_cases hk : k = 0 <;> simp [hk]

theorem prod_ite_zero {M : Type*} [CommMonoid M] {r : ℕ} (b : M) :
    ∏ k : Fin (r + 1), (if k = 0 then 1 else b) = b ^ r := by
  rw [Fin.prod_univ_succ, if_pos rfl, one_mul]
  simp [Fin.succ_ne_zero]

/-- **The sum over index choices of a connected pairing** (Lemma EC, step 5–6): with the root `ρ` bounded by `B_ρ`
and every other vertex by `B_o` against the tree kernel `g`, the total is `≤ A^{#pairs} B_ρ B_o^r`. -/
theorem conn_sum_bound [Nonempty H] {X : Type*} [Fintype X] [Nonempty X] {r : ℕ} {σ : Equiv.Perm H}
    {vl : H → Fin (r + 1)} (hσ : IsPairing (hz A vl univ) σ) (hc : Conn A vl univ σ) (ρ : Fin (r + 1))
    (cv : X → X → ℂ) (g : X → X → ℝ) (Ac : ℝ) (hAc : 0 ≤ Ac) (hg0 : ∀ p q, 0 ≤ g p q) (hg1 : ∀ p q, g p q ≤ 1)
    (hgs : ∀ p q, g p q = g q p) (hcv : ∀ p q, ‖cv p q‖ ≤ Ac * g p q)
    (w : Fin (r + 1) → X → ℝ) (hw : ∀ i p, 0 ≤ w i p) (Bρ : ℝ) (Bo : Fin (r + 1) → ℝ)
    (hBρ : ∑ p, w ρ p ≤ Bρ) (hBo : ∀ i, i ≠ ρ → ∀ q, ∑ p, w i p * g p q ≤ Bo i) :
    ∑ f : Fin (r + 1) → X, (∏ i, w i (f i)) * ‖pw (fun x y => cv (f (vl x)) (f (vl y))) σ‖ ≤
      Ac ^ (univ.filter (fun x => x < σ x)).card * (Bρ * ∏ i, (if i = ρ then 1 else Bo i)) := by
  classical
  set F := univ.filter (fun x => x < σ x) with hF
  obtain ⟨s, hinj, hroot, hpar⟩ := greedy hσ hc ρ (r + 1) (by omega) (by simp)
  have hs0 : s 0 = ρ := hroot (by omega)
  have hbij : Function.Bijective s := (Fintype.bijective_iff_injective_and_card s).2 ⟨hinj, rfl⟩
  have hpar' : ∀ k : Fin (r + 1), k ≠ 0 → ∃ k', k' < k ∧ ∃ x, x ∈ A ∧ vl x = s k ∧ vl (σ x) = s k' :=
    fun k hk => by
      obtain ⟨k', hk', x, hxA, h1, h2⟩ := hpar k (fun h => hk (Fin.ext (by simpa using h)))
      exact ⟨k', hk', x, hxA, h1, h2⟩
  choose! par hparlt e he using hpar'
  -- the bound on one pairing weight
  have hpw : ∀ f : Fin (r + 1) → X, ‖pw (fun x y => cv (f (vl x)) (f (vl y))) σ‖ ≤
      Ac ^ F.card * ∏ k, (if k = 0 then 1 else g (f (s k)) (f (s (par k)))) := fun f =>
    pw_le_tree hσ vl s hinj par hparlt e
      (fun k hk => ⟨mem_hz.2 ⟨(he k hk).1, mem_univ _⟩, (he k hk).2.1, (he k hk).2.2⟩)
      (fun p q => cv (f p) (f q)) (fun p q => g (f p) (f q)) Ac hAc (fun _ _ => hg0 _ _) (fun _ _ => hg1 _ _)
      (fun _ _ => hgs _ _) (fun _ _ => hcv _ _)
  -- reindex by the order `s`
  set es : Fin (r + 1) ≃ Fin (r + 1) := Equiv.ofBijective s hbij with hes
  have hreidx : ∀ G : (Fin (r + 1) → X) → ℝ, ∑ f : Fin (r + 1) → X, G f = ∑ q : Fin (r + 1) → X, G (q ∘ es.symm) :=
    fun G => (Equiv.sum_comp ((Equiv.refl (Fin (r + 1))).arrowCongr (Equiv.refl X) |>.trans
      (es.arrowCongr (Equiv.refl X))) G).symm.trans (by rfl)
  have hcomp : ∀ (q : Fin (r + 1) → X) (k : Fin (r + 1)), (q ∘ es.symm) (s k) = q k := fun q k => by
    simp only [Function.comp_apply]
    congr 1
    exact es.symm_apply_apply k
  have hwprod : ∀ q : Fin (r + 1) → X, ∏ i, w i ((q ∘ es.symm) i) = ∏ k, w (s k) (q k) := fun q => by
    rw [← es.prod_comp]
    exact prod_congr rfl fun k _ => by rw [show es k = s k from rfl, hcomp]
  calc ∑ f : Fin (r + 1) → X, (∏ i, w i (f i)) * ‖pw (fun x y => cv (f (vl x)) (f (vl y))) σ‖
      ≤ ∑ f : Fin (r + 1) → X, (∏ i, w i (f i)) *
          (Ac ^ F.card * ∏ k, (if k = 0 then 1 else g (f (s k)) (f (s (par k))))) :=
        sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hpw f) (prod_nonneg fun i _ => hw _ _)
    _ = Ac ^ F.card * ∑ q : Fin (r + 1) → X, w ρ (q 0) *
          ∏ k, (if k = 0 then 1 else w (s k) (q k) * g (q k) (q (par k))) := by
        rw [hreidx, mul_sum]
        refine sum_congr rfl fun q _ => ?_
        rw [hwprod]
        simp only [hcomp]
        rw [Fin.prod_univ_succ (fun k => w (s k) (q k)), hs0]
        have : ∏ k : Fin (r + 1), (if k = 0 then 1 else w (s k) (q k) * g (q k) (q (par k))) =
            (∏ i : Fin r, w (s i.succ) (q i.succ)) * ∏ k, (if k = 0 then 1 else g (q k) (q (par k))) := by
          rw [Fin.prod_univ_succ, if_pos rfl, one_mul, Fin.prod_univ_succ (fun k => if k = 0 then (1 : ℝ) else _),
            if_pos rfl, one_mul, ← prod_mul_distrib]
          refine prod_congr rfl fun i _ => ?_
          rw [if_neg (Fin.succ_ne_zero i), if_neg (Fin.succ_ne_zero i)]
        rw [this]; ring
    _ ≤ Ac ^ F.card * (Bρ * ∏ k : Fin (r + 1), (if k = 0 then 1 else Bo (s k))) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hAc _)
        refine tree_sum r par (fun k hk => hparlt k hk) (w ρ) (fun k x y => w (s k) x * g x y) (hw ρ)
          (fun k x y => mul_nonneg (hw _ _) (hg0 _ _)) Bρ (fun k => Bo (s k)) hBρ (fun k hk y => hBo _ ?_ y)
        intro h; apply hk; rw [← hs0] at h; exact hinj h
    _ = Ac ^ F.card * (Bρ * ∏ i, (if i = ρ then 1 else Bo i)) := by
        congr 2
        rw [← es.prod_comp (fun i => if i = ρ then (1 : ℝ) else Bo i)]
        refine prod_congr rfl fun k _ => ?_
        have : (es k = ρ) ↔ k = 0 := by
          rw [show es k = s k from rfl, ← hs0]; exact hinj.eq_iff
        by_cases hk : k = 0
        · rw [if_pos hk, if_pos (this.2 hk)]
        · rw [if_neg hk, if_neg (fun h => hk (this.1 h))]; rfl

end CumAux

end RegularSampling.IM
