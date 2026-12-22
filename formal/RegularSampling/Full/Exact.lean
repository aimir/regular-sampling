/-
  Generic exactness of SAR-FULL (B4, full_proof.md V.3): the per-node conditions (E1)–(E4) give the SAR hypotheses.
  Terminal nodes use Lemmas BASE, LEAF-COIN (a) and HANDOFF (the switching samplers' per-graph laws, transported to
  completions by `fill`); formula nodes use Lemma SAR-BF with the proposal law and the base coins (LEAF-COIN (b)).
-/
import RegularSampling.Full.Algorithm

namespace RegularSampling

open scoped ENNReal

namespace FullParams

variable (Θ : FullParams) {n : ℕ} (d : ℕ)

theorem visitable_consistent {v : RegNode n}
    (h : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v) : v.Consistent d := by
  induction h with
  | root => exact RegNode.consistent_root d
  | child _ _ hc ih => exact RegNode.consistent_child d (Θ.rule d) _ ih _ hc

theorem resDS_graphs (v : RegNode n) : (resDS d v).graphs = DegSeqGraphs v.residual (v.resDeg d) := rfl

/-- Pushing a sampler of the residual graphs through `fill`: it outputs each completion with the per-graph
probability. -/
theorem dist_map_fill (v : RegNode n) (hv : v.Consistent d) (X : Rand (Option (Fin n → Fin n → Bool))) (c : ℝ≥0∞)
    (hX : ∀ H, X.dist (some H) = if H ∈ (resDS d v).graphs then c else 0) (b : Fin n → Fin n → Bool) :
    (Rand.map (Option.map v.fill) X).dist (some b) = if b ∈ v.completions d then c else 0 := by
  classical
  obtain ⟨hcomp, hinj⟩ := completions_eq_fill d v hv
  rw [Rand.dist_map_eq, tsum_option]
  simp only [Option.map_none, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq, zero_add]
  simp_rw [hX]
  rw [resDS_graphs] at *
  by_cases hb : b ∈ v.completions d
  · rw [if_pos hb]
    rw [hcomp] at hb
    obtain ⟨H₀, hH₀, rfl⟩ := Finset.mem_image.1 hb
    rw [tsum_eq_single H₀]
    · simp [hH₀]
    · intro H hH
      by_cases hg : H ∈ DegSeqGraphs v.residual (v.resDeg d)
      · have : v.fill H ≠ v.fill H₀ := fun he => hH (hinj hg hH₀ he)
        simp [this]
      · simp [hg]
  · rw [if_neg hb]
    refine ENNReal.tsum_eq_zero.2 fun H => ?_
    by_cases hg : H ∈ DegSeqGraphs v.residual (v.resDeg d)
    · have : v.fill H ≠ b := fun he => hb (by rw [hcomp]; exact Finset.mem_image.2 ⟨H, hg, he⟩)
      simp [this]
    · simp [hg]

/-- The success probability of a sampler of the residual graphs. -/
theorem tsum_some_graphs (v : RegNode n) (hv : v.Consistent d) (X : Rand (Option (Fin n → Fin n → Bool)))
    (c : ℝ≥0∞) (hX : ∀ H, X.dist (some H) = if H ∈ (resDS d v).graphs then c else 0) :
    ∑' H, X.dist (some H) = (v.completions d).card * c := by
  classical
  obtain ⟨hcomp, hinj⟩ := completions_eq_fill d v hv
  simp_rw [hX]
  rw [tsum_fintype, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hcomp,
    Finset.card_image_of_injOn hinj]
  rfl

theorem Ureal_nonneg (v : RegNode n) : 0 ≤ Θ.Ureal d v := by
  unfold Ureal
  split
  · positivity
  · positivity
  · positivity
  · split_ifs with h
    · exact le_rfl
    · have := (resDS d v).cFBp_nonneg
      have : (0 : ℝ) ≤ (resDS d v).cFBp := by exact_mod_cast this
      positivity
  · exact le_max_left _ _
  · exact le_max_left _ _

theorem dist_map_some_some {α β : Type} (f : α → β) (X : Rand (Option α)) (b : β) :
    (Rand.map (fun o => (o.map f).map some) X).dist (some (some b)) = (Rand.map (Option.map f) X).dist (some b) := by
  classical
  rw [Rand.dist_map_eq, Rand.dist_map_eq]
  refine tsum_congr fun o => ?_
  cases o <;> simp

theorem dist_map_some_none {α β : Type} (f : α → β) (X : Rand (Option α)) :
    (Rand.map (fun o => (o.map f).map some) X).dist none = X.dist none := by
  classical
  rw [Rand.dist_map_eq, tsum_option]
  simp

/-- **Terminal laws (Lemmas BASE, LEAF-COIN (a), HANDOFF).** -/
theorem term_props (v : RegNode n) (hv : v.Consistent d) (hc : Θ.ExactConds n d v) (hU : 0 < Θ.U n d v)
    (ht : (Θ.programs n d).isTerminal v = true) :
    (∀ b, (Θ.termProg d v).dist (some b) = if b ∈ v.completions d then (Θ.U n d v)⁻¹ else 0) ∧
    (Θ.termProg d v).mass = 1 := by
  classical
  have hU' : 0 < Θ.Ureal d v := ENNReal.ofReal_pos.1 hU
  simp only [programs] at ht
  unfold U at hU ⊢
  cases hty : Θ.nodeType d v with
  | outOfBand => simp [hty, NodeType.isFormula] at ht
  | tame => simp [hty, NodeType.isFormula] at ht
  | base | baseFallback =>
    all_goals
      have hUe : Θ.Ureal d v = ((v.completions d).card : ℝ) := by simp only [Ureal, hty]
      rw [hUe] at hU' ⊢
      have hne : (v.completions d).Nonempty := Finset.card_pos.1 (by exact_mod_cast hU')
      rw [ENNReal.ofReal_natCast]
      simp only [termProg, hty]
      refine ⟨fun b => ?_, ?_⟩
      · rw [Rand.dist_bind_work, Rand.map_dist_injective some (Option.some_injective _), Rand.uniform_dist _ hne]
      · rw [Rand.mass_bind _ _ (fun _ => by rw [Rand.mass_map]; exact Rand.uniform_mass _ hne), Rand.mass_work]
  | fbFallback =>
    have hUe : Θ.Ureal d v = ((v.completions d).card : ℝ) := by simp only [Ureal, hty]
    rw [hUe] at hU' ⊢
    rw [ENNReal.ofReal_natCast]
    have hcard : 0 < (v.completions d).card := by exact_mod_cast hU'
    have hcFB : 0 < (resDS d v).cFB := by
      have := hc; simp only [ExactConds, hty] at this; exact this hcard
    have hcFB' : (0 : ℝ) < (resDS d v).cFB := by exact_mod_cast hcFB
    set X := (resDS d v).fbGraph
    have hX := (resDS d v).fbGraph_dist
    have hsucc := tsum_some_graphs d v hv X _ hX
    have hm := (resDS d v).fbGraph_mass
    have hnone : 1 - X.dist none = (v.completions d).card * ENNReal.ofReal (resDS d v).cFB := by
      rw [Rand.mass, tsum_option] at hm
      rw [← hsucc]
      exact ENNReal.sub_eq_of_eq_add (ne_top_of_le_ne_top ENNReal.one_ne_top (hm ▸ le_self_add)) (by rw [add_comm]; exact hm.symm)
    have hpos : 0 < ((v.completions d).card : ℝ≥0∞) * ENNReal.ofReal (resDS d v).cFB :=
      ENNReal.mul_pos (by exact_mod_cast hcard.ne') (ENNReal.ofReal_pos.2 hcFB').ne'
    simp only [termProg, hty]
    refine ⟨fun b => ?_, ?_⟩
    · rw [Rand.dist_loop, dist_map_some_some, dist_map_some_none, dist_map_fill d v hv X _ hX, hnone]
      split_ifs with hb
      · rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast hcard.ne')) (Or.inl (by simp)), mul_comm, mul_assoc,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hcFB').ne' ENNReal.ofReal_ne_top, mul_one]
      · rw [zero_mul]
    · refine Rand.mass_loop _ (by rw [Rand.mass_map]; exact hm) ?_
      rw [dist_map_some_none]
      have hle : X.dist none ≤ 1 := Rand.dist_le_one X none
      by_contra hge
      have h1 : X.dist none = 1 := le_antisymm hle (not_lt.1 hge)
      rw [h1, tsub_self] at hnone
      exact hpos.ne' hnone.symm
  | handoff =>
    have hcne : (resDS d v).cFBp ≠ 0 := by
      intro h0; simp [Ureal, hty, h0] at hU'
    have hcp : (0 : ℝ) < (resDS d v).cFBp := by
      have := (resDS d v).cFBp_nonneg
      exact_mod_cast lt_of_le_of_ne this (Ne.symm hcne)
    have hUe : Θ.Ureal d v = 1 / ((resDS d v).cFBp : ℝ) := by simp [Ureal, hty, hcne]
    rw [hUe, one_div, ENNReal.ofReal_inv_of_pos hcp, inv_inv]
    simp only [termProg, hty]
    refine ⟨fun b => dist_map_fill d v hv _ _ (resDS d v).fbpGraph_dist b, ?_⟩
    rw [Rand.mass_map]; exact (resDS d v).fbpGraph_mass

/-! ### Formula nodes -/

theorem residual_nonempty_of_formula (v : RegNode n) (h : (Θ.nodeType d v).isFormula = true) : v.residual.Nonempty := by
  have hm : ¬ v.m ≤ Θ.m0 n := by
    intro hle
    have : Θ.nodeType d v = .base := by simp [nodeType, hle]
    rw [this] at h; simp [NodeType.isFormula] at h
  have h3 : 3 ≤ Θ.m0 n := le_trans (by omega) (le_max_right _ _)
  exact Finset.card_pos.1 (by unfold RegNode.m at hm; omega)

theorem esymm_eq_sum_nbhds (v : RegNode n) (u : Fin n) :
    ((((v.cands d u).sort (· ≤ ·)).map (weight d v) : Multiset ℝ)).esymm (v.resDeg d u) =
      ∑ S ∈ v.nbhds d u, ∏ j ∈ S, weight d v j := by
  rw [← Multiset.map_coe, Finset.sort_eq, Finset.esymm_map_val]
  rfl

theorem proposal_dist (v : RegNode n) (u : Fin n) (hk : v.resDeg d u ≤ (v.cands d u).card)
    (S : Finset (Fin n)) : (proposal d v u).dist S = ENNReal.ofReal (qp d v u S) := by
  classical
  have hne : (v.nbhds d u).Nonempty := Finset.powersetCard_nonempty.2 hk
  have hcard : (0 : ℝ) < (v.nbhds d u).card := by exact_mod_cast hne.card_pos
  have hw : ∀ j, 0 < weight d v j := fun j => Real.exp_pos _
  have hmem : (S ⊆ ((v.cands d u).sort (· ≤ ·)).toFinset ∧ S.card = v.resDeg d u) ↔ S ∈ v.nbhds d u := by
    rw [Finset.sort_toFinset, RegNode.nbhds, Finset.mem_powersetCard]
  rw [proposal, Rand.dist_bind, Rand.tsum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Rand.bernoulli_dist _ (by norm_num) (by norm_num), Rand.bernoulli_dist _ (by norm_num) (by norm_num),
    Rand.uniform_dist _ hne, Rand.condBernoulli_dist _ (Finset.sort_nodup _ _) _ hw _
      (by rw [Finset.length_sort]; exact hk)]
  simp only [Bool.false_eq_true, ↓reduceIte, hmem]
  unfold qp
  by_cases hS : S ∈ v.nbhds d u
  · simp only [hS, ↓reduceIte]
    have hq0 : 0 ≤ (∏ j ∈ S, weight d v j) /
        ((((v.cands d u).sort (· ≤ ·)).map (weight d v) : Multiset ℝ)).esymm (v.resDeg d u) :=
      div_nonneg (Finset.prod_nonneg fun j _ => (hw j).le)
        (Rand.esymm_nonneg _ (fun y hy => by
          obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact (hw j).le) _)
    have e1 : ENNReal.ofReal (1 / 20 / ((v.nbhds d u).card : ℝ)) =
        ENNReal.ofReal (1 / 20) * ((v.nbhds d u).card : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos hcard, ENNReal.ofReal_natCast, div_eq_mul_inv]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num), e1]
    have e2 : (((19 / 20 : ℚ) : ℝ)) = 19 / 20 := by norm_num
    have e3 : (1 : ℝ) - (((19 / 20 : ℚ) : ℝ)) = 1 / 20 := by norm_num
    simp only [e2]
    ring
  · simp [hS]

theorem proposal_mass (v : RegNode n) (u : Fin n) (hk : v.resDeg d u ≤ (v.cands d u).card) :
    (proposal d v u).mass = 1 := by
  classical
  have hne : (v.nbhds d u).Nonempty := Finset.powersetCard_nonempty.2 hk
  have hcard : (0 : ℝ) < (v.nbhds d u).card := by exact_mod_cast hne.card_pos
  have hw : ∀ j, 0 < weight d v j := fun j => Real.exp_pos _
  have hE : 0 < ((((v.cands d u).sort (· ≤ ·)).map (weight d v) : Multiset ℝ)).esymm (v.resDeg d u) := by
    refine Rand.esymm_pos _ (fun y hy => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact hw j) _ ?_
    simp [Finset.length_sort, hk]
  rw [Rand.mass]
  simp_rw [proposal_dist d v u hk]
  rw [tsum_eq_sum (s := v.nbhds d u) (fun S hS => by simp [qp, hS]),
    ← ENNReal.ofReal_sum_of_nonneg (fun S hS => by
      simp only [qp, hS, ↓reduceIte]
      exact add_nonneg (mul_nonneg (by norm_num) (div_nonneg (Finset.prod_nonneg fun j _ => (hw j).le) hE.le))
        (by positivity))]
  rw [← ENNReal.ofReal_one]
  congr 1
  have hq : ∀ S ∈ v.nbhds d u, qp d v u S = 19 / 20 * ((∏ j ∈ S, weight d v j) /
      ((((v.cands d u).sort (· ≤ ·)).map (weight d v) : Multiset ℝ)).esymm (v.resDeg d u)) +
        1 / 20 / ((v.nbhds d u).card : ℝ) := fun S hS => by simp only [qp, hS, ↓reduceIte]
  rw [Finset.sum_congr rfl hq, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_div, ← esymm_eq_sum_nbhds, div_self hE.ne', Finset.sum_const, nsmul_eq_mul]
  field_simp
  norm_num

theorem expose_injOn (v : RegNode n) (u : Fin n) : Set.InjOn (v.expose u) (v.nbhds d u) := by
  intro S₁ h₁ S₂ h₂ he
  simp only [Finset.mem_coe, RegNode.nbhds, Finset.mem_powersetCard] at h₁ h₂
  ext j
  by_cases hj : j ∈ v.cands d u
  · have hj' : j ∉ v.E ∧ j ≠ u := by
      simp only [RegNode.cands, Finset.mem_filter, Finset.mem_erase, RegNode.residual, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hj
      exact ⟨hj.1.2, hj.1.1⟩
    have := congrArg (fun c : RegNode n => c.A u j) he
    simp only [RegNode.expose, true_and, hj'.1, not_false_eq_true, hj'.2, ne_eq, ↓reduceIte] at this
    simpa using this
  · exact ⟨fun h => absurd (h₁.1 h) hj, fun h => absurd (h₂.1 h) hj⟩

theorem realCoin_mass' (z : ℝ) (c : ℕ) : (Rand.realCoin z c).mass = 1 := by
  rw [Rand.mass, Rand.tsum_bool, add_comm]; exact Rand.realCoin_mass c z

theorem coinFor_mass (v : RegNode n) (u : Fin n) (S : Finset (Fin n)) : (Θ.coinFor d v u S).mass = 1 := by
  unfold coinFor
  dsimp only
  split_ifs
  · rw [Rand.mass_bind _ _ (fun o => by split_ifs; exacts [realCoin_mass' _ _, Rand.mass_pure _])]
    exact (resDS d _).fbGraph_mass
  · exact realCoin_mass' _ _

theorem expose_mem_children (v : RegNode n) (h : v.residual.Nonempty) (S : Finset (Fin n))
    (hS : S ∈ v.nbhds d (RegNode.exposed (Θ.rule d) v h)) :
    v.expose (RegNode.exposed (Θ.rule d) v h) S ∈ RegNode.children d (Θ.rule d) v := by
  unfold RegNode.children; rw [dif_pos h]; exact Finset.mem_image_of_mem _ hS

/-- **The base coins** (V.2, Lemma LEAF-COIN (b)): `P(heads) · q(S) · B̃ = U(c_S) / U(v)`. -/
theorem coinFor_true (v : RegNode n) (h : v.residual.Nonempty) (hv : v.Consistent d)
    (S : Finset (Fin n)) (hS : S ∈ v.nbhds d (RegNode.exposed (Θ.rule d) v h))
    (hU : 0 < Θ.Ureal d v) (hBt : 0 < Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h))
    (hq : 0 < qp d v (RegNode.exposed (Θ.rule d) v h) S)
    (hE23 : Θ.nodeType d (v.expose (RegNode.exposed (Θ.rule d) v h) S) ≠ .fbFallback →
      Θ.Ureal d (v.expose (RegNode.exposed (Θ.rule d) v h) S) ≤
        qp d v (RegNode.exposed (Θ.rule d) v h) S * Θ.Ureal d v * Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h))
    (hE4 : Θ.nodeType d (v.expose (RegNode.exposed (Θ.rule d) v h) S) = .fbFallback →
      0 < ((v.expose (RegNode.exposed (Θ.rule d) v h) S).completions d).card →
        0 < (resDS d (v.expose (RegNode.exposed (Θ.rule d) v h) S)).cFB ∧
        1 ≤ ((resDS d (v.expose (RegNode.exposed (Θ.rule d) v h) S)).cFB : ℝ) *
          qp d v (RegNode.exposed (Θ.rule d) v h) S * Θ.Ureal d v * Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h)) :
    (Θ.coinFor d v (RegNode.exposed (Θ.rule d) v h) S).dist true *
        ENNReal.ofReal (qp d v (RegNode.exposed (Θ.rule d) v h) S) *
        ENNReal.ofReal (Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h)) =
      ENNReal.ofReal (Θ.Ureal d (v.expose (RegNode.exposed (Θ.rule d) v h) S) / Θ.Ureal d v) := by
  classical
  set u := RegNode.exposed (Θ.rule d) v h
  set c := v.expose u S
  set Bt : ℝ := (Θ.Btilde d v u : ℝ) with hBtdef
  have hBt' : 0 < Bt := by rw [hBtdef]; exact_mod_cast hBt
  set q := qp d v u S
  have hden : 0 < q * Θ.Ureal d v * Bt := by positivity
  have hcU := Θ.Ureal_nonneg d c
  unfold coinFor
  dsimp only
  by_cases hfb : Θ.nodeType d c = .fbFallback
  · rw [if_pos hfb]
    have hc : c.Consistent d := RegNode.consistent_child d (Θ.rule d) v hv c (expose_mem_children Θ d v h S hS)
    have hUc : Θ.Ureal d c = ((c.completions d).card : ℝ) := by simp only [Ureal, hfb]
    set y : ℝ := 1 / (((resDS d c).cFB : ℝ) * q * Θ.Ureal d v * Bt)
    have htrue : (Rand.bind (resDS d c).fbGraph fun o =>
        if o.isSome = true then Rand.realCoin y (formulaWork v) else Rand.pure false).dist true =
        (c.completions d).card * ENNReal.ofReal (resDS d c).cFB * (Rand.realCoin y (formulaWork v)).dist true := by
      rw [Rand.dist_bind, tsum_option]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
      rw [Rand.dist_pure, if_neg (by simp), mul_zero, zero_add, ENNReal.tsum_mul_right,
        tsum_some_graphs d c hc _ _ (resDS d c).fbGraph_dist]
    rw [htrue, hUc]
    rcases Nat.eq_zero_or_pos (c.completions d).card with h0 | hpos
    · simp [h0]
    · obtain ⟨hcFB, hge⟩ := hE4 hfb hpos
      have hcFB' : (0 : ℝ) < (resDS d c).cFB := by exact_mod_cast hcFB
      have hy0 : 0 ≤ y := by positivity
      have hy1 : y ≤ 1 := by rw [div_le_one (by positivity)]; exact hge
      rw [(Rand.realCoin_dist y hy0 hy1 _).1, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [y]
      field_simp
  · rw [if_neg hfb]
    set x : ℝ := Θ.Ureal d c / (q * Θ.Ureal d v * Bt)
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by rw [div_le_one hden]; exact hE23 hfb
    rw [(Rand.realCoin_dist x hx0 hx1 _).1, ← ENNReal.ofReal_mul hx0, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [x]
    field_simp

theorem formula_conds (v : RegNode n) (hform : (Θ.nodeType d v).isFormula = true) (hc : Θ.ExactConds n d v) :
    (0 < (v.completions d).card ↔ 0 < Θ.Ureal d v) ∧
    (0 < Θ.Ureal d v → ∀ h : v.residual.Nonempty,
      2 ≤ Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h) ∧
      ∑ S ∈ v.nbhds d (RegNode.exposed (Θ.rule d) v h),
          Θ.Ureal d (v.expose (RegNode.exposed (Θ.rule d) v h) S) ≤ (1 - (slack v : ℝ)) * Θ.Ureal d v ∧
      (∀ S ∈ v.nbhds d (RegNode.exposed (Θ.rule d) v h),
        Θ.nodeType d (v.expose (RegNode.exposed (Θ.rule d) v h) S) ≠ .fbFallback →
        Θ.Ureal d (v.expose (RegNode.exposed (Θ.rule d) v h) S) ≤
          qp d v (RegNode.exposed (Θ.rule d) v h) S * Θ.Ureal d v * Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h)) ∧
      (∀ S ∈ v.nbhds d (RegNode.exposed (Θ.rule d) v h),
        Θ.nodeType d (v.expose (RegNode.exposed (Θ.rule d) v h) S) = .fbFallback →
        0 < ((v.expose (RegNode.exposed (Θ.rule d) v h) S).completions d).card →
          0 < (resDS d (v.expose (RegNode.exposed (Θ.rule d) v h) S)).cFB ∧
          1 ≤ ((resDS d (v.expose (RegNode.exposed (Θ.rule d) v h) S)).cFB : ℝ) *
            qp d v (RegNode.exposed (Θ.rule d) v h) S * Θ.Ureal d v *
              Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h))) := by
  unfold ExactConds at hc
  cases hty : Θ.nodeType d v with
  | outOfBand => rw [hty] at hc; exact hc
  | tame => rw [hty] at hc; exact hc
  | _ => rw [hty] at hform; simp [NodeType.isFormula] at hform

/-- **The SAR-BF step at a formula node** (Lemma SAR-BF with (E1)–(E4)): it moves to each child with probability
`U(c)/U(v)`, terminates almost surely, and the children cover the completions. -/
theorem step_props (v : RegNode n) (hv : v.Consistent d) (hc : Θ.ExactConds n d v) (hU : 0 < Θ.U n d v)
    (ht : (Θ.programs n d).isTerminal v = false) :
    (∀ c, (Θ.stepProg d v).dist (some c) =
      if c ∈ RegNode.children d (Θ.rule d) v then Θ.U n d c / Θ.U n d v else 0) ∧
    (Θ.stepProg d v).mass = 1 ∧
    v.completions d ⊆ (RegNode.children d (Θ.rule d) v).biUnion (RegNode.completions d) := by
  classical
  have hU' : 0 < Θ.Ureal d v := ENNReal.ofReal_pos.1 hU
  have hform : (Θ.nodeType d v).isFormula = true := by
    simp only [programs, Bool.not_eq_false'] at ht; exact ht
  have h := residual_nonempty_of_formula Θ d v hform
  obtain ⟨hiff, hrest⟩ := formula_conds Θ d v hform hc
  obtain ⟨hBt2, hE1, hE23, hE4⟩ := hrest hU' h
  have hcover := (RegNode.completions_partition d (Θ.rule d) v h).2
  set u := RegNode.exposed (Θ.rule d) v h with hu
  have hch : RegNode.children d (Θ.rule d) v = (v.nbhds d u).image (v.expose u) := by
    unfold RegNode.children; rw [dif_pos h]
  have hcard : 0 < (v.completions d).card := hiff.2 hU'
  have hnb : (v.nbhds d u).Nonempty := by
    obtain ⟨G, hG⟩ := Finset.card_pos.1 hcard
    rw [hcover, hch] at hG
    obtain ⟨c, hc', -⟩ := Finset.mem_biUnion.1 hG
    obtain ⟨S, hS, -⟩ := Finset.mem_image.1 hc'
    exact ⟨S, hS⟩
  have hk : v.resDeg d u ≤ (v.cands d u).card := Finset.powersetCard_nonempty.1 hnb
  have hm4 : 4 ≤ v.m := by
    have hm : ¬ v.m ≤ Θ.m0 n := by
      intro hle
      have : Θ.nodeType d v = .base := by simp [nodeType, hle]
      rw [this] at hform; simp [NodeType.isFormula] at hform
    have h3 : 3 ≤ Θ.m0 n := le_trans (by omega) (le_max_right _ _)
    omega
  have hsl0 : 0 < slack v := by unfold slack; positivity
  have hsl1 : slack v < 1 := by
    unfold slack
    rw [div_lt_one (by positivity)]
    have : (4 : ℚ) ≤ v.m := by exact_mod_cast hm4
    nlinarith
  have hBt0 : (0 : ℚ) < Θ.Btilde d v u := by linarith
  -- the SAR-BF data
  set target : Finset (Fin n) → ℝ≥0∞ := fun S =>
    if S ∈ v.nbhds d u then ENNReal.ofReal (Θ.Ureal d (v.expose u S) / Θ.Ureal d v) else 0 with htarget
  have hqp : ∀ S ∈ v.nbhds d u, 0 < qp d v u S := by
    intro S hS
    have hw : ∀ j, 0 < weight d v j := fun j => Real.exp_pos _
    have hE : 0 ≤ ((((v.cands d u).sort (· ≤ ·)).map (weight d v) : Multiset ℝ)).esymm (v.resDeg d u) :=
      Rand.esymm_nonneg _ (fun y hy => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact (hw j).le) _
    have hc0 : (0 : ℝ) < (v.nbhds d u).card := by exact_mod_cast hnb.card_pos
    simp only [qp, hS, ↓reduceIte]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (by norm_num) (div_nonneg (Finset.prod_nonneg fun j _ => (hw j).le) hE)) (by positivity)
  have hcoin : ∀ S, (Θ.coinFor d v u S).dist true * ENNReal.ofReal (qp d v u S) *
      ENNReal.ofReal (Θ.Btilde d v u) = target S := by
    intro S
    by_cases hS : S ∈ v.nbhds d u
    · rw [htarget]; simp only [hS, ↓reduceIte]
      exact coinFor_true Θ d v h hv S hS hU' hBt0 (hqp S hS) (hE23 S hS) (hE4 S hS)
    · have : qp d v u S = 0 := by simp [qp, hS]
      simp [this, htarget, hS]
  have hsum : ∑' S, target S ≤ ENNReal.ofReal (1 - (slack v : ℝ)) := by
    have hoff : ∀ S ∉ v.nbhds d u, target S = 0 := fun S hS => by simp only [htarget, hS, ↓reduceIte]
    rw [tsum_eq_sum (f := target) (s := v.nbhds d u) hoff]
    rw [Finset.sum_congr rfl (g := fun S => ENNReal.ofReal (Θ.Ureal d (v.expose u S) / Θ.Ureal d v))
        (fun S hS => by simp only [htarget, hS, ↓reduceIte]),
      ← ENNReal.ofReal_sum_of_nonneg (fun S _ => div_nonneg (Θ.Ureal_nonneg d _) hU'.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.sum_div, div_le_iff₀ hU']
    exact hE1
  have hdistS := fun S => sarbfStep_dist (proposal d v u) (fun S => ENNReal.ofReal (qp d v u S))
    (proposal_dist d v u hk) (proposal_mass d v u hk) (Θ.coinFor d v u) (coinFor_mass Θ d v u) target
    (Θ.Btilde d v u) (slack v) hBt2 hsl0 hsl1 hcoin hsum S
  have hpbase : ENNReal.ofReal (Θ.Btilde d v u) * (Rand.bind (proposal d v u) (Θ.coinFor d v u)).dist true ≤
      ENNReal.ofReal (1 - (slack v : ℚ)) := by
    rw [Rand.dist_bind, ← ENNReal.tsum_mul_left]
    have : ∀ S, ENNReal.ofReal (Θ.Btilde d v u) * ((proposal d v u).dist S * (Θ.coinFor d v u S).dist true) =
        target S := fun S => by rw [proposal_dist d v u hk, ← hcoin S]; ring
    simp_rw [this]
    refine hsum.trans (le_of_eq ?_)
    push_cast; rfl
  have hmassS := sarbfStep_mass (proposal d v u) (Θ.coinFor d v u) (Θ.Btilde d v u) (slack v)
    (proposal_mass d v u hk) (coinFor_mass Θ d v u) hBt2 hsl0 hsl1 hpbase
  have hstep : Θ.stepProg d v = .bind (.work (formulaWork v) (formulaWork v)) fun _ =>
      Rand.map (Option.map (v.expose u))
        (sarbfStep (proposal d v u) (Θ.coinFor d v u) (Θ.Btilde d v u) (slack v)) := by
    unfold stepProg; rw [dif_pos h]
  refine ⟨fun c => ?_, ?_, ?_⟩
  · rw [hstep, Rand.dist_bind_work, Rand.dist_map_eq, tsum_option]
    simp only [Option.map_none, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq, zero_add]
    simp_rw [hdistS]
    by_cases hc' : c ∈ RegNode.children d (Θ.rule d) v
    · rw [if_pos hc']
      rw [hch] at hc'
      obtain ⟨S₀, hS₀, rfl⟩ := Finset.mem_image.1 hc'
      rw [tsum_eq_single S₀]
      · simp only [↓reduceIte, htarget, hS₀]
        unfold U
        rw [ENNReal.ofReal_div_of_pos hU']
      · intro S hS
        by_cases hSn : S ∈ v.nbhds d u
        · have : v.expose u S ≠ v.expose u S₀ := fun he => hS (expose_injOn d v u hSn hS₀ he)
          simp [this]
        · simp [htarget, hSn]
    · rw [if_neg hc']
      refine ENNReal.tsum_eq_zero.2 fun S => ?_
      by_cases he : v.expose u S = c
      · have hSn : S ∉ v.nbhds d u := fun hSn => hc' (by rw [hch, ← he]; exact Finset.mem_image_of_mem _ hSn)
        simp [he, htarget, hSn]
      · simp [he]
  · rw [hstep, Rand.mass_bind _ _ (fun _ => by rw [Rand.mass_map]; exact hmassS), Rand.mass_work]
  · rw [hcover]

/-- **Generic exactness of SAR-FULL (B4).** -/
theorem exact_of_conds' (n d : ℕ)
    (h : ∀ v, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → Θ.ExactConds n d v) :
    SARHyp (Θ.tree n d) (Θ.programs n d) (Θ.U n d) (RegNode.root n) where
  U_lt_top _ _ := ENNReal.ofReal_lt_top
  U_pos v hv hne := by
    have hc := h v hv
    have hcard : 0 < (v.completions d).card := Finset.card_pos.2 hne
    unfold U
    refine ENNReal.ofReal_pos.2 ?_
    cases hty : Θ.nodeType d v with
    | base | baseFallback | fbFallback => simp only [Ureal, hty]; exact_mod_cast hcard
    | handoff =>
      have hcp : 0 < (resDS d v).cFBp := by simp only [ExactConds, hty] at hc; exact hc hcard
      have hcp' : (0 : ℝ) < (resDS d v).cFBp := by exact_mod_cast hcp
      simp only [Ureal, hty, hcp.ne', ↓reduceIte]
      positivity
    | outOfBand | tame =>
      exact (formula_conds Θ d v (by simp [hty, NodeType.isFormula]) hc).1.1 hcard
  term_law v hv hU ht b := (term_props Θ d v (visitable_consistent Θ d hv) (h v hv) hU ht).1 b
  step_law v hv hU ht c := by
    have := (step_props Θ d v (visitable_consistent Θ d hv) (h v hv) hU ht).1 c
    convert this using 2
    · rfl
    · rfl
  term_mass v hv hU ht := (term_props Θ d v (visitable_consistent Θ d hv) (h v hv) hU ht).2
  step_mass v hv hU ht := (step_props Θ d v (visitable_consistent Θ d hv) (h v hv) hU ht).2.1
  step_cover v hv hU ht := (step_props Θ d v (visitable_consistent Θ d hv) (h v hv) hU ht).2.2

end FullParams

end RegularSampling
