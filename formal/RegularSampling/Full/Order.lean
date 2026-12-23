/-
  ORDER (full_proof.md IV.6), deterministic part: along SAR-FULL's path, a vertex exposed out of order was exposed
  at an OUT-OF-BAND node while out of band, and under the cap `|X| ≤ η₁ D` it is then extreme at a fixed suffix.
  The first failure of the cap gives `⌊η₁ D_m̂⌋` such vertices.
-/
import RegularSampling.Full.Joint

namespace RegularSampling

namespace Rare

open Finset RegNode FullParams

variable {n : ℕ}

/-! ### Paths -/

section Path

variable (Θ : FullParams) (d : ℕ)

theorem completions_child_subset {u c : RegNode n} (hc : c ∈ (Θ.tree n d).children u) :
    c.completions d ⊆ u.completions d := by
  have h := ((Θ.tree n d).leaves_partition u ⟨c, hc⟩).2
  have : (Θ.tree n d).leaves c ⊆ (Θ.tree n d).leaves u := by
    rw [h]; exact subset_biUnion_of_mem _ hc
  exact this

theorem completions_visitable_subset {u v : RegNode n} (h : Visitable (Θ.tree n d) (Θ.programs n d) u v) :
    v.completions d ⊆ u.completions d := by
  induction h with
  | root => exact subset_rfl
  | child _ _ hc ih => exact (completions_child_subset Θ d hc).trans ih

/-- Every exposed vertex left the residual set at some node of the path. -/
theorem exposed_ancestor {v : RegNode n} (h : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v) :
    ∀ x ∉ v.residual, ∃ u c, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) u ∧
      (Θ.programs n d).isTerminal u = false ∧ c ∈ (Θ.tree n d).children u ∧
      Visitable (Θ.tree n d) (Θ.programs n d) c v ∧ x ∈ u.residual ∧ c.residual = u.residual.erase x := by
  induction h with
  | root => intro x hx; exact absurd (by simp [RegNode.residual, RegNode.root]) hx
  | @child p c hv hnt hc ih =>
    intro x hx
    obtain ⟨y, hy, he⟩ := child_residual Θ hc
    by_cases hxy : x = y
    · subst hxy; exact ⟨p, c, hv, hnt, hc, Visitable.root, hy, he⟩
    · have hxp : x ∉ p.residual := fun hxp => hx (by rw [he]; exact mem_erase.2 ⟨hxy, hxp⟩)
      obtain ⟨u, c', hu, hnt', hc', hvis, hxu, he'⟩ := ih x hxp
      exact ⟨u, c', hu, hnt', hc', Visitable.child hvis hnt hc, hxu, he'⟩

/-- The vertex missing from a child is the exposed vertex. -/
theorem eq_exposed {u c : RegNode n} (hc : c ∈ (Θ.tree n d).children u) {x : Fin n} (hx : x ∈ u.residual)
    (he : c.residual = u.residual.erase x) (hne : u.residual.Nonempty) :
    x = RegNode.exposed (Θ.rule d) u hne := by
  have hc' : c ∈ RegNode.children d (Θ.rule d) u := hc
  unfold RegNode.children at hc'
  simp only [hne, ↓reduceDIte] at hc'
  obtain ⟨S, -, rfl⟩ := mem_image.1 hc'
  have hxw := RegNode.exposed_mem (Θ.rule d) u hne
  rw [RegNode.residual_expose hxw] at he
  by_contra hneq
  have h1 : RegNode.exposed (Θ.rule d) u hne ∈ u.residual.erase x := by
    rw [mem_erase]; exact ⟨fun h' => hneq h'.symm, hxw⟩
  rw [← he, mem_erase] at h1
  exact h1.1 rfl

/-- **Out-of-order exposures are out of band.** If a formula node exposes `x` while a smaller vertex is residual,
then the node is OUT-OF-BAND and `x` is out of band there. -/
theorem oob_of_not_min (hε : 0 < Θ.ε) (hK : 0 < Θ.K) {u c : RegNode n}
    (hform : (Θ.nodeType d u).isFormula = true) (hc : c ∈ (Θ.tree n d).children u) {x : Fin n}
    (hx : x ∈ u.residual) (he : c.residual = u.residual.erase x) {b : Fin n} (hb : b ∈ u.residual)
    (hbx : b < x) :
    ratio d u x < Θ.ε ∨ Θ.K < ratio d u x ∨ coratio d u x < Θ.ε := by
  classical
  by_cases hoob : ∃ j ∈ u.residual, Θ.inBand d u j = false
  · obtain ⟨j, hj, hjb⟩ := hoob
    refine exposed_oob Θ hε hK hform hc hx he hj ?_
    unfold inBand at hjb
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at hjb
    rcases hjb with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · exfalso
    have hne : u.residual.Nonempty := ⟨x, hx⟩
    have htype : Θ.nodeType d u = .tame := by rw [nodeType_of_formula Θ hform, if_neg hoob]
    have hrule : Θ.rule d u = none := by unfold rule; simp [htype]
    have hxe := eq_exposed Θ d hc hx he hne
    have : RegNode.exposed (Θ.rule d) u hne = u.residual.min' hne := by
      unfold RegNode.exposed; rw [hrule]
    rw [this] at hxe
    have := u.residual.min'_le b hb
    rw [← hxe] at this
    exact absurd hbx (not_lt.2 this)

end Path

/-! ### Out-of-order sets -/

theorem mem_outOfOrder {v : RegNode n} (hne : v.residual.Nonempty) {x : Fin n} :
    x ∈ outOfOrder v ↔ v.residual.min' hne ≤ x ∧ x ∉ v.residual := by
  unfold outOfOrder; simp [hne]

/-- The residual set and the out-of-order set make up the fixed suffix `R_{m + |X|}`. -/
theorem suffix_outOfOrder {v : RegNode n} (hne : v.residual.Nonempty) :
    suffix n (v.m + (outOfOrder v).card) = v.residual ∪ outOfOrder v ∧ Disjoint v.residual (outOfOrder v) := by
  classical
  set a := v.residual.min' hne with ha
  have hS : univ.filter (fun i : Fin n => a ≤ i) = v.residual ∪ outOfOrder v := by
    ext x; rw [mem_union, mem_outOfOrder hne, mem_filter]
    constructor
    · rintro ⟨-, hx⟩; by_cases hxr : x ∈ v.residual
      · exact Or.inl hxr
      · exact Or.inr ⟨hx, hxr⟩
    · rintro (hx | ⟨hx, -⟩)
      · exact ⟨mem_univ _, v.residual.min'_le x hx⟩
      · exact ⟨mem_univ _, hx⟩
  have hdisj : Disjoint v.residual (outOfOrder v) :=
    disjoint_left.2 fun x hx hx' => ((mem_outOfOrder hne).1 hx').2 hx
  have hcard : (v.residual ∪ outOfOrder v).card = v.m + (outOfOrder v).card := by
    rw [card_union_of_disjoint hdisj]; rfl
  have hsuf : univ.filter (fun i : Fin n => a ≤ i) = suffix n (n - (a : ℕ)) := by
    ext x; simp only [suffix, mem_filter, mem_univ, true_and]
    have := a.2
    constructor
    · intro h; have : (a : ℕ) ≤ x := h; omega
    · intro h; show (a : ℕ) ≤ x; omega
  have hk : n - (a : ℕ) = v.m + (outOfOrder v).card := by
    rw [← hcard, ← hS, hsuf, card_suffix (Nat.sub_le _ _)]
  refine ⟨?_, hdisj⟩
  rw [← hk, ← hsuf, hS]

/-- `y_x` at the suffix `R_{m + |X|}` of a node: the residual degree plus the edges to `X`. -/
theorem yk_outOfOrder {d : ℕ} {u : RegNode n} {G : Fin n → Fin n → Bool} (hG : G ∈ u.completions d)
    (hne : u.residual.Nonempty) {x : Fin n} (hx : x ∈ u.residual) :
    yk G x (u.m + (outOfOrder u).card) = u.resDeg d x + (nbhd G x ∩ outOfOrder u).card := by
  classical
  obtain ⟨hsuf, hdisj⟩ := suffix_outOfOrder hne
  obtain ⟨hGr, hGA⟩ := RowDom.mem_completions.1 hG
  have hG' : IsRegAdj n d G := by simpa [regAdj] using hGr
  obtain ⟨hs, hdg, hdeg⟩ := hG'
  have hxE : x ∉ u.E := by simpa [RegNode.residual] using hx
  -- `resDeg = |N(x) ∩ (R ∖ x)|`
  have hres : u.resDeg d x = (nbhd G x ∩ u.residual.erase x).card := by
    have hsplit := card_row_split u.E (fun j => G x j = true)
    rw [hdeg x] at hsplit
    have h1 : (u.E.filter fun j => G x j = true) = u.E.filter fun e => u.A e x = true :=
      filter_congr fun e he => by rw [hs, hGA e x (Or.inl he)]
    have h2 : ((univ \ u.E).filter fun j => G x j = true) = nbhd G x ∩ u.residual.erase x := by
      ext j; simp only [mem_filter, mem_sdiff, mem_univ, true_and, nbhd, mem_inter, mem_erase, RegNode.residual]
      constructor
      · rintro ⟨hj, hG⟩; exact ⟨hG, fun e => by rw [e, hdg] at hG; exact Bool.false_ne_true hG, hj⟩
      · rintro ⟨hG, -, hj⟩; exact ⟨hj, hG⟩
    unfold RegNode.resDeg; rw [h1] at hsplit; rw [h2] at hsplit; omega
  rw [yk_eq_nbhd, hsuf, hres]
  have hxX : x ∉ outOfOrder u := disjoint_left.1 hdisj hx
  have he : (u.residual ∪ outOfOrder u).erase x = u.residual.erase x ∪ outOfOrder u := by
    rw [erase_union_distrib, erase_eq_of_notMem hxX]
  rw [he, inter_union_distrib_left, card_union_of_disjoint]
  exact Disjoint.mono inter_subset_right inter_subset_right
    (Disjoint.mono_left (erase_subset _ _) hdisj)

/-! ### Relaxed events -/

/-- Under the cap `ξ ≤ η₁ D_u`, an out-of-band vertex at the adaptive residual set is
`(17ε/16, K − 1/16)`-extreme at the fixed suffix of size `m_u + ξ`. -/
theorem relaxed_real {l mu xi yu e ε K η₁ : ℝ} (hl0 : 0 < l) (hl : l ≤ 1 / 2) (hmu : 1 < mu) (hxi0 : 0 ≤ xi)
    (hxi : xi ≤ η₁ * (l * (mu - 1))) (he0 : 0 ≤ e) (he : e ≤ xi) (hε : 0 < ε)
    (hη1 : η₁ ≤ ε / 16) (hηK : η₁ * K ≤ 1 / 16) (hη0 : 0 ≤ η₁) (hK : 1 / 16 ≤ K)
    (hoob : yu / (l * (mu - 1)) < ε ∨ K < yu / (l * (mu - 1)) ∨ ((mu - 1) - yu) / ((1 - l) * (mu - 1)) < ε) :
    (yu + e) / (l * (mu - 1 + xi)) < 17 * ε / 16 ∨ K - 1 / 16 < (yu + e) / (l * (mu - 1 + xi)) ∨
      ((mu - 1 + xi) - (yu + e)) / ((1 - l) * (mu - 1 + xi)) < 17 * ε / 16 := by
  have hm1 : 0 < mu - 1 := by linarith
  have hDu : 0 < l * (mu - 1) := mul_pos hl0 hm1
  have hDk : 0 < l * (mu - 1 + xi) := mul_pos hl0 (by linarith)
  have h1l : 0 < 1 - l := by linarith
  have hDbk : 0 < (1 - l) * (mu - 1 + xi) := mul_pos h1l (by linarith)
  rcases hoob with h | h | h
  · left
    rw [div_lt_iff₀ hDu] at h
    rw [div_lt_iff₀ hDk]
    have : l * xi ≥ 0 := mul_nonneg hl0.le hxi0
    nlinarith
  · right; left
    rw [lt_div_iff₀ hDu] at h
    rw [lt_div_iff₀ hDk]
    have hlx : l * xi ≤ η₁ * (l * (mu - 1)) := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hlx (by linarith : (0 : ℝ) ≤ K - 1 / 16)
    have h2 := mul_le_mul_of_nonneg_right hηK hDu.le
    have h3 : (K - 1 / 16) * (l * (mu - 1 + xi)) = (K - 1 / 16) * (l * (mu - 1)) + (K - 1 / 16) * (l * xi) := by
      ring
    nlinarith
  · right; right
    rw [div_lt_iff₀ (mul_pos h1l hm1)] at h
    rw [div_lt_iff₀ hDbk]
    have : l * (mu - 1) ≤ (1 - l) * (mu - 1) := by nlinarith
    have : (1 - l) * xi ≥ 0 := mul_nonneg h1l.le hxi0
    nlinarith

section Det

variable (Θ : FullParams) (d : ℕ)

theorem residual_visitable_subset {u v : RegNode n} (h : Visitable (Θ.tree n d) (Θ.programs n d) u v) :
    v.residual ⊆ u.residual := by
  induction h with
  | root => exact subset_rfl
  | child _ _ hc ih =>
    obtain ⟨y, -, he⟩ := child_residual Θ hc
    rw [he]; exact (erase_subset _ _).trans ih

/-- A node and its out-of-order set fit in `Fin n`. -/
theorem m_add_outOfOrder_le {u : RegNode n} (hne : u.residual.Nonempty) : u.m + (outOfOrder u).card ≤ n := by
  have h := (suffix_outOfOrder hne).1
  have : (suffix n (u.m + (outOfOrder u).card)).card ≤ n := by
    simpa using card_le_univ (suffix n (u.m + (outOfOrder u).card))
  rw [h, card_union_of_disjoint (suffix_outOfOrder hne).2] at this
  exact this

/-- **Relaxed event at a node.** At a node `u` on the path of `G` with the cap `|X_u| ≤ η₁ D_{m_u}`, a vertex that is
out of band at `u` is `(17ε/16, K − 1/16)`-extreme at the fixed suffix `R_{m_u + |X_u|}`. -/
theorem extreme_of_oob {η₁ : ℝ} (hε : 0 < Θ.ε) (hK : 2 ≤ Θ.K) (hη0 : 0 ≤ η₁) (hη1 : η₁ ≤ (Θ.ε : ℝ) / 16)
    (hηK : η₁ * Θ.K ≤ 1 / 16) (h2 : 2 * d ≤ n - 1) (hl0 : 0 < lamR n d) {u : RegNode n} (hum : 2 ≤ u.m)
    {G : Fin n → Fin n → Bool} (hG : G ∈ u.completions d) {x : Fin n} (hx : x ∈ u.residual)
    (hcap : ((outOfOrder u).card : ℝ) ≤ η₁ * Dk n d u.m)
    (hoob : ratio d u x < Θ.ε ∨ Θ.K < ratio d u x ∨ coratio d u x < Θ.ε) :
    Extreme d (17 * (Θ.ε : ℝ) / 16) ((Θ.K : ℝ) - 1 / 16) G x (u.m + (outOfOrder u).card) := by
  have hne : u.residual.Nonempty := ⟨x, hx⟩
  have hyk := yk_outOfOrder hG hne hx
  set xi := (outOfOrder u).card with hxi
  set e := (nbhd G x ∩ outOfOrder u).card with he
  have hexi : e ≤ xi := card_le_card inter_subset_right
  have hu1 : 1 ≤ u.m := by omega
  have hk1 : ((u.m + xi - 1 : ℕ) : ℝ) = (u.m : ℝ) - 1 + xi := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hu1' : ((u.m - 1 : ℕ) : ℝ) = (u.m : ℝ) - 1 := by rw [Nat.cast_sub hu1]; simp
  have hcap' : (xi : ℝ) ≤ η₁ * (lamR n d * ((u.m : ℝ) - 1)) := by
    rw [Dk_eq_lam, hu1'] at hcap; exact hcap
  -- the node ratios as reals
  have hr : ((ratio d u x : ℚ) : ℝ) = (u.resDeg d x : ℝ) / (lamR n d * ((u.m : ℝ) - 1)) := by
    unfold ratio Dm; push_cast; rw [hu1']
  have hrb : ((coratio d u x : ℚ) : ℝ) = (((u.m : ℝ) - 1) - u.resDeg d x) / ((1 - lamR n d) * ((u.m : ℝ) - 1)) := by
    unfold coratio Dbar; push_cast; rw [hu1']
  have hoob' : (u.resDeg d x : ℝ) / (lamR n d * ((u.m : ℝ) - 1)) < Θ.ε ∨
      (Θ.K : ℝ) < (u.resDeg d x : ℝ) / (lamR n d * ((u.m : ℝ) - 1)) ∨
      (((u.m : ℝ) - 1) - u.resDeg d x) / ((1 - lamR n d) * ((u.m : ℝ) - 1)) < Θ.ε := by
    rw [← hr, ← hrb]
    rcases hoob with h | h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (Or.inl (by exact_mod_cast h))
    · exact Or.inr (Or.inr (by exact_mod_cast h))
  have hum' : (2 : ℝ) ≤ u.m := by exact_mod_cast hum
  have hmu : (1 : ℝ) < u.m := by linarith
  have hK2 : (2 : ℝ) ≤ Θ.K := by exact_mod_cast hK
  have := relaxed_real hl0 (lamR_le_half h2) hmu (Nat.cast_nonneg xi) hcap' (Nat.cast_nonneg e)
    (by exact_mod_cast hexi) (by exact_mod_cast hε) hη1 hηK hη0 (by linarith) hoob'
  unfold Extreme rk rbk Dk Dbk
  rw [hyk, hk1]; push_cast
  exact this

theorem m_le_n (v : RegNode n) : v.m ≤ n := by
  unfold RegNode.m; simpa using card_le_univ v.residual

open Classical in
/-- **ORDER, deterministic part (first failure).** If the cap `|X| ≤ η₁ D` fails on the path of `G` at some stage
`≥ m`, then at the largest failing stage `m̂` there are `⌊η₁ D_m̂⌋` vertices `x`, each `(17ε/16, K − 1/16)`-extreme at
some fixed suffix `R_{k_x}` with `m̂ < k_x ≤ n` and `x ∈ R_{k_x}` (where it was exposed, under the cap). -/
theorem order_det (hε : 0 < Θ.ε) (hK : 2 ≤ Θ.K) {η₁ : ℝ} (hη0 : 0 ≤ η₁) (hη1 : η₁ ≤ (Θ.ε : ℝ) / 16)
    (hηK : η₁ * Θ.K ≤ 1 / 16) (h2 : 2 * d ≤ n - 1) (hl0 : 0 < lamR n d) {m : ℕ} (hm2 : 2 ≤ m)
    {G : Fin n → Fin n → Bool} (hfail : ¬ OrderGood Θ n d η₁ m G) :
    ∃ mh, m ≤ mh ∧ mh < n ∧ ∃ J : Finset (Fin n), J.card = ⌊η₁ * Dk n d mh⌋₊ ∧
      ∀ x ∈ J, ∃ k, mh < k ∧ k ≤ n ∧ x ∈ suffix n k ∧
        Extreme d (17 * (Θ.ε : ℝ) / 16) ((Θ.K : ℝ) - 1 / 16) G x k := by
  unfold OrderGood at hfail
  push Not at hfail
  obtain ⟨v₀, hv₀, hm₀, hX₀⟩ := hfail
  set P : ℕ → Prop := fun k => ∃ v, OnPath Θ n d G v ∧ v.m = k ∧ m ≤ k ∧
    η₁ * Dk n d k < ((outOfOrder v).card : ℝ) with hP
  have hP₀ : P v₀.m := ⟨v₀, hv₀, rfl, hm₀, hX₀⟩
  set mh := Nat.findGreatest P n with hmh
  obtain ⟨v, hv, hvm, hmv, hXv⟩ := Nat.findGreatest_spec (m_le_n v₀) hP₀
  rw [← hmh] at hvm hmv hXv
  have hmax : ∀ u, OnPath Θ n d G u → mh < u.m → ((outOfOrder u).card : ℝ) ≤ η₁ * Dk n d u.m := by
    intro u hu hlt
    by_contra hc; push Not at hc
    exact Nat.findGreatest_is_greatest hlt (m_le_n u) ⟨u, hu, rfl, by omega, hc⟩
  have hD0 : 0 ≤ η₁ * Dk n d mh := mul_nonneg hη0 (Dk_nonneg n d mh)
  have hXpos : 0 < (outOfOrder v).card := by
    have : (0 : ℝ) < (outOfOrder v).card := lt_of_le_of_lt hD0 hXv
    exact_mod_cast this
  obtain ⟨x₀, hx₀⟩ := card_pos.1 hXpos
  have hne : v.residual.Nonempty := by
    by_contra h
    unfold outOfOrder at hx₀; simp [h] at hx₀
  -- `m̂ < n`: some vertex is exposed
  have hmn : mh < n := by
    have hx₀r : x₀ ∉ v.residual := ((mem_outOfOrder hne).1 hx₀).2
    have : v.residual ⊂ univ := Finset.ssubset_iff_subset_ne.2 ⟨subset_univ _, fun h => hx₀r (h ▸ mem_univ _)⟩
    have := card_lt_card this
    rw [card_univ, Fintype.card_fin] at this
    rw [← hvm]; exact this
  -- choose `⌊η₁ D⌋` out-of-order vertices
  have hk : ⌊η₁ * Dk n d mh⌋₊ ≤ (outOfOrder v).card := by
    have := Nat.floor_le hD0
    have : ((⌊η₁ * Dk n d mh⌋₊ : ℕ) : ℝ) ≤ (outOfOrder v).card := by linarith
    exact_mod_cast this
  obtain ⟨J, hJX, hJc⟩ := exists_subset_card_eq hk
  refine ⟨mh, hmv, hmn, J, hJc, fun x hxJ => ?_⟩
  have hxX := hJX hxJ
  obtain ⟨ha, hxr⟩ := (mem_outOfOrder hne).1 hxX
  obtain ⟨u, c, hu, hnt, hc, hcv, hxu, he⟩ := exposed_ancestor Θ d hv.1 x hxr
  have hGu : G ∈ u.completions d :=
    (completions_child_subset Θ d hc) (completions_visitable_subset Θ d hcv hv.2)
  have huOn : OnPath Θ n d G u := ⟨hu, hGu⟩
  have hum : mh < u.m := by
    have h1 := m_le_of_visitable Θ hcv
    have h2' : c.m = u.m - 1 := by unfold RegNode.m; rw [he, card_erase_of_mem hxu]
    have : 1 ≤ u.m := card_pos.2 ⟨x, hxu⟩
    omega
  have hcap := hmax u huOn hum
  -- `x` was out of band at `u`
  have hb : v.residual.min' hne ∈ u.residual := by
    have := residual_visitable_subset Θ d hcv (v.residual.min'_mem hne)
    rw [he] at this; exact (mem_erase.1 this).2
  have hbx : v.residual.min' hne < x :=
    lt_of_le_of_ne ha fun h => hxr (h ▸ v.residual.min'_mem hne)
  have hK0 : (0 : ℚ) < Θ.K := by linarith
  have hoob := oob_of_not_min Θ d hε hK0 (isFormula_of_not_terminal Θ hnt) hc hxu he hb hbx
  have hune : u.residual.Nonempty := ⟨x, hxu⟩
  refine ⟨u.m + (outOfOrder u).card, by omega, m_add_outOfOrder_le hune, ?_,
    extreme_of_oob Θ d hε hK hη0 hη1 hηK h2 hl0 (by omega) hGu hxu hcap hoob⟩
  rw [(suffix_outOfOrder hune).1]; exact mem_union_left _ hxu

end Det

end Rare

end RegularSampling
