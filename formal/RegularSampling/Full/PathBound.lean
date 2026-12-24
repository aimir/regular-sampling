/-
  V.5: the path of a uniform d-regular graph through SAR-FULL. Expensive nodes (formula nodes that may have a fallback
  child, and the fallback nodes themselves) only occur next to near-severe or near-Z2 formula nodes, and the cost along
  a path is at most a sum over the stages.
-/
import RegularSampling.Full.NodeCost
import RegularSampling.Full.Rare
import RegularSampling.Sampler.PathCost

namespace RegularSampling

namespace PathBound

open Finset RegNode FullParams

open scoped ENNReal

variable {n : ℕ}

/-- A formula node with a near-severe vertex or near-Z2 (the event of `Rare.near_rare`). -/
def NearNode (Θ : FullParams) (d : ℕ) (v : RegNode n) : Prop :=
  (Θ.nodeType d v).isFormula = true ∧ ((∃ j ∈ v.residual, Θ.nearSevere d v j = true) ∨ Θ.nearZ2 d v = true)

/-- The path of `G` has a near node at stage `m`. -/
def NearAt (Θ : FullParams) (n d : ℕ) (G : Fin n → Fin n → Bool) (m : ℕ) : Prop :=
  ∃ v, Rare.OnPath Θ n d G v ∧ v.m = m ∧ NearNode Θ d v

theorem near_of_mayFB (Θ : FullParams) (d : ℕ) {v : RegNode n} (hf : (Θ.nodeType d v).isFormula = true) {u : Fin n}
    (h : Θ.mayFB d v u = true) : NearNode Θ d v := by
  refine ⟨hf, ?_⟩
  unfold mayFB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.2 with ⟨j, hj, hns⟩ | hz
  · exact Or.inl ⟨j, (mem_erase.1 hj).2, hns⟩
  · exact Or.inr hz

/-- A formula node with a fallback child is near (V.2: the computable superset condition). -/
theorem near_of_fallback_child (Θ : FullParams) {d : ℕ} (h2 : 2 * d ≤ n - 1) {v : RegNode n}
    (hf : (Θ.nodeType d v).isFormula = true) {u : Fin n} (hu : u ∈ v.residual) {S : Finset (Fin n)}
    (hS : S ⊆ v.cands d u) (hm : 3 ≤ v.m) (hl0 : 0 < lam n d) (hε : 0 < Θ.ε) (hK : 2 ≤ Θ.K) (hη0 : 0 ≤ Θ.ηZ)
    (hη1 : Θ.ηZ ≤ 1)
    (hfb : Θ.nodeType d (v.expose u S) = .fbFallback ∨ Θ.nodeType d (v.expose u S) = .baseFallback) :
    NearNode Θ d v := by
  classical
  have hsz : (∃ j ∈ (v.expose u S).residual, Θ.severe d (v.expose u S) j = true) ∨
      Θ.z2 d (v.expose u S) = true := by
    rcases hfb with h | h <;>
    · unfold nodeType at h
      split_ifs at h with h1 h2
      exact h2
  refine ⟨hf, ?_⟩
  rcases hsz with ⟨j, hj, hsev⟩ | hz
  · obtain ⟨hjr, -, -⟩ := ExactDesign.child_resDeg hu hS hj
    exact Or.inl ⟨j, hjr, ExactDesign.nearSevere_of_child Θ h2 hu hS hm hl0 hε hK hj hsev⟩
  · right
    unfold z2 at hz; unfold nearZ2
    simp only [decide_eq_true_eq] at hz ⊢
    have hsub := card_le_card (ExactDesign.deviants_child_subset (S := S) h2 hu hS (by omega) hη0 hη1)
    have e2 : (((v.expose u S).m : ℕ) : ℚ) = ((v.m - 1 : ℕ) : ℚ) := by rw [m_expose hu]
    rw [e2] at hz
    calc Θ.δZ * ((v.m - 1 : ℕ) : ℚ) ≤ ((deviants d (v.expose u S) Θ.ηZ 0).card : ℚ) := hz
      _ ≤ ((deviants d v Θ.ηZ 2).card : ℚ) := by exact_mod_cast hsub

/-! ### The cost along a path -/

/-- The cost of the program run at node `v`. -/
noncomputable def nodeCost (Θ : FullParams) (e n d : ℕ) (v : RegNode n) : ℝ≥0∞ :=
  if (Θ.programs n d).isTerminal v then ((Θ.programs n d).term v).cost e else ((Θ.programs n d).step v).cost e

/-- **The cost along a path is a sum over the stages**: if every node on the path of `G` costs at most `f(m)` at
stage `m`, the path below `v` costs at most `Σ_{m ≤ v.m} f(m)`. -/
theorem pathCost_le_sum (Θ : FullParams) (e n d : ℕ) (G : Fin n → Fin n → Bool) (f : ℕ → ℝ≥0∞)
    (hnode : ∀ w, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) w → G ∈ w.completions d →
      nodeCost Θ e n d w ≤ f w.m) :
    ∀ v, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v →
      pathCost e (Θ.tree n d) (Θ.programs n d) G v ≤ ∑ m ∈ range (v.m + 1), f m := by
  classical
  suffices h : ∀ k, ∀ v, v.m = k → Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v →
      pathCost e (Θ.tree n d) (Θ.programs n d) G v ≤ ∑ m ∈ range (v.m + 1), f m from
    fun v hv => h _ v rfl hv
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro v hk hv
  by_cases hG : G ∈ (Θ.tree n d).leaves v
  swap
  · rw [pathCost_of_not_mem e _ _ hG]; exact zero_le
  have hG' : G ∈ v.completions d := hG
  have hcost := hnode v hv hG'
  unfold nodeCost at hcost
  have hle : f v.m ≤ ∑ m ∈ range (v.m + 1), f m :=
    Finset.single_le_sum (fun i _ => bot_le) (Finset.self_mem_range_succ v.m)
  by_cases ht : (Θ.programs n d).isTerminal v = true
  · rw [pathCost_terminal e _ _ hG ht]
    rw [if_pos ht] at hcost
    exact hcost.trans hle
  · have ht' : (Θ.programs n d).isTerminal v = false := by simpa using ht
    rw [pathCost_step e _ _ hG ht']
    rw [if_neg ht] at hcost
    rw [Finset.sum_range_succ, add_comm]
    gcongr
    -- at most one child contains `G`
    by_cases hch : ((Θ.tree n d).children v).Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.1 hch, Finset.sum_empty]; exact zero_le
    have hres : v.residual.Nonempty := RegNode.residual_nonempty_of_children d (Θ.rule d) v hch
    obtain ⟨hdisj, -⟩ := RegNode.completions_partition d (Θ.rule d) v hres
    have hzero : ∀ c ∈ (Θ.tree n d).children v, G ∉ c.completions d →
        pathCost e (Θ.tree n d) (Θ.programs n d) G c = 0 := fun c _ hc => pathCost_of_not_mem e _ _ hc
    rw [← Finset.sum_filter_of_ne (p := fun c => G ∈ c.completions d)
      (fun c hc hne => by by_contra h; exact hne (hzero c hc h))]
    have hone : ((Θ.tree n d).children v |>.filter fun c => G ∈ c.completions d).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      by_contra hab
      exact Finset.disjoint_left.1 (hdisj a ha.1 b hb.1 hab) ha.2 hb.2
    set F := (Θ.tree n d).children v |>.filter fun c => G ∈ c.completions d with hF
    by_cases hFe : F = ∅
    · rw [hFe, Finset.sum_empty]; exact bot_le
    obtain ⟨c, hcF⟩ := Finset.nonempty_iff_ne_empty.2 hFe
    have hsub : F ⊆ {c} := fun x hx => Finset.mem_singleton.2 (Finset.card_le_one.1 hone x hx c hcF)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => bot_le)).trans ?_
    rw [Finset.sum_singleton]
    have hcm : c ∈ (Θ.tree n d).children v := (Finset.mem_filter.1 hcF).1
    obtain ⟨x, hx, hcr⟩ := Θ.child_residual hcm
    have hcm' : c.m = v.m - 1 := by
      unfold RegNode.m; rw [hcr, Finset.card_erase_of_mem hx]
    have hv1 : 1 ≤ v.m := card_pos.2 ⟨x, hx⟩
    have := ih c.m (by omega) c rfl (Visitable.child hv ht' hcm)
    rw [hcm', show v.m - 1 + 1 = v.m by omega] at this
    exact this

/-! ### Children of a formula node satisfy FB-SUCC′'s degree hypotheses -/

/-- At a formula node above the thresholds, every child `c` has `8/ε ≤ D′ ≤ D`, average degree in
`[εD′/4, 4KD′]`, `Δ ≤ (16K/ε) D̄` and `M₂ ≥ (ε/32K) M D̄`. -/
theorem child_degseq (Θ : FullParams) (hD : Design Θ.ε Θ.K Θ.ηZ Θ.δZ Θ.B) {d : ℕ} (h2 : 2 * d ≤ n - 1)
    {v : RegNode n} (hform : (Θ.nodeType d v).isFormula = true) (hm3 : 3 ≤ v.m)
    (hX : 2 / (Θ.ηZ : ℝ) + 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε + 1 ≤ 6 * (Θ.B : ℝ) * (v.m : ℝ) ^ ((1 : ℝ) / 8))
    (h : v.residual.Nonempty) {S : Finset (Fin n)} (hS : S ∈ v.nbhds d (exposed (Θ.rule d) v h)) :
    0 < Dm d (v.expose (exposed (Θ.rule d) v h) S) ∧
    (Dm d (v.expose (exposed (Θ.rule d) v h) S) : ℝ) ≤ Dm d v ∧
    (8 : ℝ) / Θ.ε ≤ Dm d (v.expose (exposed (Θ.rule d) v h) S) ∧
    (Θ.ε : ℝ) / 4 * Dm d (v.expose (exposed (Θ.rule d) v h) S) ≤
      (resDS d (v.expose (exposed (Θ.rule d) v h) S)).avgDeg ∧
    (resDS d (v.expose (exposed (Θ.rule d) v h) S)).avgDeg ≤ 4 * Θ.K * Dm d (v.expose (exposed (Θ.rule d) v h) S) ∧
    ((resDS d (v.expose (exposed (Θ.rule d) v h) S)).maxDeg : ℝ) ≤
      4 * Θ.K / (Θ.ε / 4) * (resDS d (v.expose (exposed (Θ.rule d) v h) S)).avgDeg ∧
    (Θ.ε : ℝ) / 4 / (2 * (4 * Θ.K)) * (resDS d (v.expose (exposed (Θ.rule d) v h) S)).M *
      (resDS d (v.expose (exposed (Θ.rule d) v h) S)).avgDeg ≤ (resDS d (v.expose (exposed (Θ.rule d) v h) S)).M2 := by
  classical
  have hεq : 0 < Θ.ε := hD.ε_pos
  have hε : (0 : ℝ) < Θ.ε := by exact_mod_cast hεq
  have hε8 : (Θ.ε : ℝ) ≤ 1 / 8 := by
    have h := (Rat.cast_le (K := ℝ)).2 hD.ε_le; push_cast at h; exact h
  have hK : (2 : ℝ) ≤ Θ.K := by exact_mod_cast hD.K_ge
  have hη0 : (0 : ℝ) < Θ.ηZ := by exact_mod_cast hD.ηZ_pos
  have hB0 : (0 : ℝ) < Θ.B := by exact_mod_cast hD.B_pos
  obtain ⟨-, hpow⟩ := Rare.formula_facts Θ d hform
  have hDv0 : (0 : ℝ) ≤ (Dm d v : ℝ) := by
    have : 0 ≤ Dm d v := mul_nonneg (lam_bounds h2).1 (Nat.cast_nonneg _)
    exact_mod_cast this
  have hXv : 2 / (Θ.ηZ : ℝ) + 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε + 1 ≤ (Dm d v : ℝ) :=
    hX.trans (Rare.eighth_of_pow hB0.le hDv0 (by exact_mod_cast hpow))
  have hlam2 : lam n d ≤ 1 / 2 := (lam_bounds h2).2
  have hlam0 : (0 : ℝ) ≤ (lam n d : ℝ) := by exact_mod_cast (lam_bounds h2).1
  have hlamr : (lam n d : ℝ) ≤ 1 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).2 hlam2; push_cast at h; exact h
  set u := exposed (Θ.rule d) v h with hu_def
  have hu : u ∈ v.residual := exposed_mem (Θ.rule d) v h
  have hcm : (v.expose u S).m = v.m - 1 := m_expose hu
  have hDc : Dm d (v.expose u S) = Dm d v - lam n d := by
    unfold Dm; rw [ExactDesign.child_cm hu (by omega)]; ring
  have hDcr : ((Dm d (v.expose u S) : ℚ) : ℝ) = (Dm d v : ℝ) - (lam n d : ℝ) := by rw [hDc]; push_cast; ring
  have hp1 : 0 ≤ 2 / (Θ.ηZ : ℝ) := by positivity
  have hDcpos : 0 < Dm d (v.expose u S) := by
    have : (0 : ℝ) < ((Dm d (v.expose u S) : ℚ) : ℝ) := by
      rw [hDcr]; have : 0 ≤ 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε := by positivity
      linarith
    exact_mod_cast this
  have hcKr : (2 + 4 * (Θ.K : ℝ)) / (Dm d (v.expose u S) : ℝ) ≤ Θ.ε / 4 := by
    have hpos : (0 : ℝ) < (Dm d (v.expose u S) : ℝ) := by exact_mod_cast hDcpos
    rw [div_le_iff₀ hpos, hDcr]
    have h1 : 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε * (Θ.ε / 4) = 2 + 4 * Θ.K := by field_simp
    have h3 : 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε + 1 / 2 ≤ (Dm d v : ℝ) - lam n d := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ Θ.ε / 4 by positivity)
    have e : (4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε + 1 / 2) * (Θ.ε / 4) =
        4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε * (Θ.ε / 4) + Θ.ε / 8 := by ring
    rw [e, h1] at h4
    linarith
  have hDc8 : (8 : ℝ) / Θ.ε ≤ (Dm d (v.expose u S) : ℝ) := by
    rw [hDcr]
    have h1 : (8 : ℝ) / Θ.ε ≤ 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε := by
      apply div_le_div_of_nonneg_right _ hε.le; linarith
    linarith
  have hband : ∀ j ∈ (resDS d (v.expose u S)).R,
      (Θ.ε : ℝ) / 4 * (Dm d (v.expose u S) : ℝ) ≤ ((resDS d (v.expose u S)).y j : ℝ) ∧
      ((resDS d (v.expose u S)).y j : ℝ) ≤ 4 * Θ.K * (Dm d (v.expose u S) : ℝ) := fun j hj => by
    have hcK : (2 + 4 * Θ.K) / Dm d (v.expose u S) ≤ Θ.ε / 4 := by exact_mod_cast hcKr
    obtain ⟨a, b⟩ := ExactDesign.child_band Θ h2 hεq hform (Θ.expose_mem_children d v h S hS) hDcpos hcK j hj
    exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  obtain ⟨d1, d2, d3, d4⟩ := ExactDesign.degseq_band (resDS d (v.expose u S)) (Dm d (v.expose u S) : ℝ)
    (Θ.ε / 4) (4 * Θ.K) (by show 0 < (v.expose u S).m; rw [hcm]; omega) (by positivity) (by linarith)
    (by rw [div_le_iff₀ hε] at hDc8; linarith) hband
  exact ⟨hDcpos, by rw [hDcr]; linarith, hDc8, d1, d2, d3, d4⟩

/-! ### The root, and FB with all degrees at most one -/

/-- With `d > 0` the root is not a fallback node: all its ratios are `1`, and no vertex deviates. -/
theorem root_not_fallback (Θ : FullParams) {d : ℕ} (h2 : 2 * d ≤ n - 1) (hd : 0 < d) (hε : Θ.ε ≤ 1)
    (hK : 1 ≤ Θ.K) (hη : 0 ≤ Θ.ηZ) (hδ : 0 < Θ.δZ) :
    Θ.nodeType d (RegNode.root n) ≠ .fbFallback ∧ Θ.nodeType d (RegNode.root n) ≠ .baseFallback := by
  classical
  have hn : 0 < n := by omega
  have hsev : ∀ j ∈ (RegNode.root n).residual, Θ.severe d (RegNode.root n) j = false := by
    intro j _
    obtain ⟨h1, h3⟩ := Rare.root_ratio d h2 hd j
    unfold severe
    simp only [h1, h3, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
    refine ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hDm : Dm d (RegNode.root n) = d := by
    have hm : (RegNode.root n).m = n := by simp [RegNode.m, RegNode.residual, RegNode.root]
    unfold Dm lam; rw [hm]
    have : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < n - 1 by omega)
    field_simp
  have hz : Θ.z2 d (RegNode.root n) = false := by
    have hdev : deviants d (RegNode.root n) Θ.ηZ 0 = ∅ := by
      ext j
      simp only [deviants, mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
      intro _
      have hres : (RegNode.root n).resDeg d j = d := by simp [RegNode.resDeg, RegNode.root]
      rw [hres, hDm, sub_self, abs_zero, sub_zero]
      exact mul_nonneg hη (by exact_mod_cast (Nat.cast_nonneg d))
    unfold z2
    rw [hdev, card_empty, Nat.cast_zero, decide_eq_false_iff_not, not_le]
    have hm : (RegNode.root n).m = n := by simp [RegNode.m, RegNode.residual, RegNode.root]
    rw [hm]; exact mul_pos hδ (by exact_mod_cast hn)
  have hns : ¬ ((∃ j ∈ (RegNode.root n).residual, Θ.severe d (RegNode.root n) j = true) ∨
      Θ.z2 d (RegNode.root n) = true) := by
    rintro (⟨j, hj, h⟩ | h)
    · rw [hsev j hj] at h; exact Bool.false_ne_true h
    · rw [hz] at h; exact Bool.false_ne_true h
  constructor <;>
  · intro h
    unfold nodeType at h
    split_ifs at h with h1 h3

theorem fbStratum_zero_all (D : DegSeq n) (hy : ∀ j ∈ D.R, D.y j ≤ 1) : D.fbStratum 0 = D.pairings := by
  classical
  have hnd : D.ownerList.Nodup := by
    unfold DegSeq.ownerList
    refine List.nodup_flatMap.2 ⟨fun j hj => ?_, ?_⟩
    · have : D.y j ≤ 1 := hy j (by simpa using hj)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [h]
    · refine List.Pairwise.imp (fun {a b} hab => ?_) (Finset.sort_nodup D.R fun x1 x2 => x1 ≤ x2)
      show List.Disjoint (List.replicate (D.y a) a) (List.replicate (D.y b) b)
      rw [List.disjoint_left]
      intro x hx hx'
      rw [List.eq_of_mem_replicate hx] at hx'
      exact hab (List.eq_of_mem_replicate hx')
  have hinj : Function.Injective D.owner := fun p q h => by
    unfold DegSeq.owner at h
    exact (List.Nodup.get_inj_iff hnd).1 h
  ext π
  rw [DegSeq.mem_fbStratum]
  refine ⟨fun h => h.1, fun hπ => ⟨hπ, ?_⟩⟩
  have hπ' := (Finset.mem_filter.1 hπ).2
  have hloops : D.loops π = 0 := by
    unfold DegSeq.loops
    have : (Finset.univ.filter fun p => D.owner p = D.owner (π p)) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; exact (hπ' p).2 (hinj h).symm
    rw [this]; simp
  have hmult : ∀ u w, D.mult π u w ≤ 1 := by
    intro u w
    unfold DegSeq.mult
    calc (Finset.univ.filter fun p => D.owner p = u ∧ D.owner (π p) = w).card
        ≤ (Finset.univ.filter fun p => D.owner p = u).card := card_le_card (fun p hp => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.1)
      _ ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact hinj (ha.trans hb.symm)
  have hdoubles : D.doubles π = 0 := by
    unfold DegSeq.doubles
    rw [Finset.card_eq_zero]
    ext uv; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    intro _ h; have := hmult uv.1 uv.2; omega
  show (if D.loops π = 0 ∧ ∀ u w, D.mult π u w ≤ 2 then some (D.doubles π) else none) = some 0
  have hc : D.loops π = 0 ∧ ∀ u w, D.mult π u w ≤ 2 := ⟨hloops, fun u w => (hmult u w).trans (by norm_num)⟩
  rw [if_pos hc, hdoubles]

/-- With all degrees at most one every pairing is simple, so FB succeeds: `c_FB N ≥ 1`. -/
theorem cFB_graphs_ge_one (D : DegSeq n) (hy : ∀ j ∈ D.R, D.y j ≤ 1) (hgr : D.graphs.Nonempty) :
    1 ≤ (D.cFB : ℝ) * D.graphs.card := by
  have hp : (0 : ℚ) < D.pairings.card := by exact_mod_cast DegSeq.pairings_pos hgr
  have hσ := ExactDesign.sigma_ge_init D.fbSystem (some 0) (by simp [DegSeq.fbSystem])
  have hst : D.fbSystem.states = D.pairings := rfl
  rw [hst] at hσ
  rw [DegSeq.fb_success_eq, fbStratum_zero_all D hy]
  have hσr : (1 : ℝ) / D.pairings.card ≤ (D.fbSystem.sigma (some 0) : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 hσ; push_cast at h; exact h
  have hpr : (0 : ℝ) < D.pairings.card := by exact_mod_cast hp
  rw [div_le_iff₀ hpr] at hσr
  linarith

/-! ### FB and FB′ at any node cost at most `FBpoly n` -/

/-- A common polynomial bound for one run of FB or FB′ on a residual sequence of `K_n`. -/
def FBpoly (e n : ℕ) : ℕ := 4 * (n * n * (n * n) + 2) ^ (e + 1) + (4 * (n * n) ^ 2 + 2 * n + 4) * DegSeq.stepBound e (n * n)

theorem stepBound_mono (e : ℕ) {a b : ℕ} (h : a ≤ b) : DegSeq.stepBound e a ≤ DegSeq.stepBound e b := by
  unfold DegSeq.stepBound
  have h1 : a * a + 9 * a + 4 ≤ b * b + 9 * b + 4 := by nlinarith
  gcongr

theorem fb_cost_poly (e : ℕ) (D : DegSeq n) (hM : D.M ≤ n * n) (hR : D.R.card ≤ n) :
    D.fbGraph.cost e ≤ FBpoly e n ∧ D.fbpGraph.cost e ≤ FBpoly e n := by
  have hs := stepBound_mono e hM
  have hMM : D.M * D.M ≤ n * n * (n * n) := Nat.mul_le_mul hM hM
  have hM2 : D.M ^ 2 ≤ (n * n) ^ 2 := Nat.pow_le_pow_left hM 2
  have hA : 4 * (D.M * D.M + 2) ^ (e + 1) ≤ 4 * (n * n * (n * n) + 2) ^ (e + 1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  constructor
  · refine (D.fbGraph_cost_le e).trans ?_
    unfold FBpoly
    have : (D.M ^ 2 + D.R.card + 3) * DegSeq.stepBound e D.M ≤
        (4 * (n * n) ^ 2 + 2 * n + 4) * DegSeq.stepBound e (n * n) := Nat.mul_le_mul (by omega) hs
    exact_mod_cast (by omega : 4 * (D.M * D.M + 2) ^ (e + 1) + (D.M ^ 2 + D.R.card + 3) * DegSeq.stepBound e D.M ≤
      4 * (n * n * (n * n) + 2) ^ (e + 1) + (4 * (n * n) ^ 2 + 2 * n + 4) * DegSeq.stepBound e (n * n))
  · refine (D.fbpGraph_cost_le e).trans ?_
    unfold FBpoly
    have : (4 * D.M ^ 2 + 2 * D.R.card + 4) * DegSeq.stepBound e D.M ≤
        (4 * (n * n) ^ 2 + 2 * n + 4) * DegSeq.stepBound e (n * n) := Nat.mul_le_mul (by omega) hs
    exact_mod_cast (by omega : 4 * (D.M * D.M + 2) ^ (e + 1) + (4 * D.M ^ 2 + 2 * D.R.card + 4) * DegSeq.stepBound e D.M ≤
      4 * (n * n * (n * n) + 2) ^ (e + 1) + (4 * (n * n) ^ 2 + 2 * n + 4) * DegSeq.stepBound e (n * n))

theorem resDS_size {d : ℕ} (hd : d ≤ n) (v : RegNode n) : (resDS d v).M ≤ n * n ∧ (resDS d v).R.card ≤ n := by
  have hR : (resDS d v).R.card ≤ n := by
    show v.residual.card ≤ n; exact (card_le_univ _).trans (by simp)
  refine ⟨?_, hR⟩
  rw [DegSeq.M_eq_sum]
  calc ∑ j ∈ (resDS d v).R, (resDS d v).y j ≤ ∑ j ∈ (resDS d v).R, n :=
        sum_le_sum fun j _ => (show v.resDeg d j ≤ n from (Nat.sub_le _ _).trans hd)
    _ = (resDS d v).R.card * n := by rw [sum_const, smul_eq_mul]
    _ ≤ n * n := Nat.mul_le_mul_right _ hR

end PathBound

end RegularSampling
