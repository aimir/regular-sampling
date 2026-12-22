/-
  Generic sequential acceptance–rejection (SAR) over an exposure tree (full_proof.md I.2, I.3, I.7, I.8).
  The tree, the per-node programs and the upper bounds `U` are abstract here; `Concrete/` instantiates them.
-/
import RegularSampling.Prob.Calculus

namespace RegularSampling

open scoped ENNReal

/-- An exposure tree with nodes `ν` and leaf objects `β`.
* `children v`: the children of `v` (empty at leaves);
* `leaves v`: the objects in the subtree of `v`;
* `rank`: strictly decreases from a node to each of its children, so every descent is finite. -/
structure ExpTree (ν β : Type) [DecidableEq β] where
  children : ν → Finset ν
  leaves : ν → Finset β
  rank : ν → ℕ
  rank_lt : ∀ v, ∀ c ∈ children v, rank c < rank v
  /-- The children's subtrees partition the subtree of an internal node. -/
  leaves_partition : ∀ v, (children v).Nonempty →
    (∀ c₁ ∈ children v, ∀ c₂ ∈ children v, c₁ ≠ c₂ → Disjoint (leaves c₁) (leaves c₂)) ∧
    leaves v = (children v).biUnion leaves

/-- How a node is handled: by a terminal sampler (BASE, FB-fallback, HAND-OFF), or by one SAR step to a child. -/
structure NodePrograms (ν β : Type) where
  isTerminal : ν → Bool
  /-- Terminal sampler: returns a completed object, or `none` (the whole attempt is rejected). -/
  term : ν → Rand (Option β)
  /-- One SAR step: returns a child, or `none` (the whole attempt is rejected). -/
  step : ν → Rand (Option ν)

/-- One attempt: descend from `v` until a terminal node, then run its sampler. -/
def attempt {ν β : Type} (P : NodePrograms ν β) (root : ν) : Rand (Option β) :=
  .iter root fun v =>
    if P.isTerminal v then .bind (P.term v) fun o => .pure (.inr o)
    else .bind (P.step v) fun o => .pure (match o with | none => .inr none | some c => .inl c)

/-- The sampler: repeat attempts until one succeeds. -/
def sampler {ν β : Type} (P : NodePrograms ν β) (root : ν) : Rand β :=
  Rand.loop (attempt P root)

/-- Nodes the SAR process can visit: the root, and the children of visited step (non-terminal) nodes. -/
inductive Visitable {ν β : Type} [DecidableEq β] (T : ExpTree ν β) (P : NodePrograms ν β) (root : ν) : ν → Prop
  | root : Visitable T P root root
  | child {v c : ν} : Visitable T P root v → P.isTerminal v = false → c ∈ T.children v → Visitable T P root c

open Classical in
/-- The SAR hypotheses at the nodes the process can visit from `root`, with upper bounds `U : ν → ℝ≥0∞`.
* `U v < ∞` everywhere, and `0 < U v` wherever the subtree of `v` is nonempty;
* terminal nodes with `0 < U v` output each object of their subtree with probability exactly `1 / U v`, and nothing
  else;
* step nodes with `0 < U v` move to each child `c` with probability exactly `U c / U v`, and nowhere else;
* the programs at such nodes terminate almost surely, and at step nodes every object of the subtree lies below
  some child.
Nodes with `U v = 0` are reached with probability 0, so nothing is required of them. Superadditivity (E1) is implicit:
the step probabilities are probabilities, so `Σ_c U c ≤ U v`. -/
structure SARHyp {ν β : Type} [DecidableEq β] (T : ExpTree ν β) (P : NodePrograms ν β) (U : ν → ℝ≥0∞)
    (root : ν) : Prop where
  U_lt_top : ∀ v, Visitable T P root v → U v < ⊤
  U_pos : ∀ v, Visitable T P root v → (T.leaves v).Nonempty → 0 < U v
  term_law : ∀ v, Visitable T P root v → 0 < U v → P.isTerminal v = true →
    ∀ b, (P.term v).dist (some b) = if b ∈ T.leaves v then (U v)⁻¹ else 0
  step_law : ∀ v, Visitable T P root v → 0 < U v → P.isTerminal v = false →
    ∀ c, (P.step v).dist (some c) = if c ∈ T.children v then U c / U v else 0
  term_mass : ∀ v, Visitable T P root v → 0 < U v → P.isTerminal v = true → (P.term v).mass = 1
  step_mass : ∀ v, Visitable T P root v → 0 < U v → P.isTerminal v = false → (P.step v).mass = 1
  step_cover : ∀ v, Visitable T P root v → 0 < U v → P.isTerminal v = false →
    T.leaves v ⊆ (T.children v).biUnion T.leaves

/-! ### Proofs (milestone M2) -/

theorem tsum_option {β : Type} (f : Option β → ℝ≥0∞) : ∑' o, f o = f none + ∑' b, f (some b) := by
  classical
  rw [tsum_eq_add_tsum_ite none]
  congr 1
  have h := (Option.some_injective β).tsum_eq (f := fun o => if o = none then 0 else f o) (by
    intro o ho
    cases o with
    | none => simp at ho
    | some b => exact ⟨b, rfl⟩)
  simp only [reduceCtorEq, ↓reduceIte] at h
  rw [h]
  exact tsum_congr fun o => by congr

section SAR
variable {ν β : Type} (P : NodePrograms ν β) (root : ν)

/-- The body of an attempt at `v`. -/
def attemptBody (v : ν) : Rand (ν ⊕ Option β) :=
  if P.isTerminal v then .bind (P.term v) fun o => .pure (.inr o)
  else .bind (P.step v) fun o => .pure (match o with | none => .inr none | some c => .inl c)

/-- Its one-step law. -/
noncomputable def attemptD (v : ν) (x : ν ⊕ Option β) : ℝ≥0∞ := (attemptBody P v).dist x

theorem attempt_eq : attempt P root = .iter root (attemptBody P) := rfl

theorem attemptD_inl (v c : ν) : attemptD P v (.inl c) = if P.isTerminal v then 0 else (P.step v).dist (some c) := by
  classical
  unfold attemptD attemptBody
  split_ifs with h
  · rw [Rand.dist_bind]; simp [Rand.dist_pure]
  · rw [Rand.dist_bind, tsum_option]
    simp only [Rand.dist_pure]
    rw [tsum_eq_single c (fun c' hc' => by simp [hc'])]
    simp

theorem attemptD_inr (v : ν) (o : Option β) :
    attemptD P v (.inr o) = if P.isTerminal v then (P.term v).dist o
      else if o = none then (P.step v).dist none else 0 := by
  classical
  unfold attemptD attemptBody
  split_ifs with h h'
  · rw [Rand.dist_bind, tsum_eq_single o (fun o' ho' => by simp [Rand.dist_pure, ho'])]; simp [Rand.dist_pure]
  · subst h'; rw [Rand.dist_bind, tsum_option]; simp [Rand.dist_pure]
  · rw [Rand.dist_bind, tsum_option]
    cases o with
    | none => exact absurd rfl h'
    | some b => simp [Rand.dist_pure]

theorem attemptD_mass (v : ν) : ∑' x, attemptD P v x = if P.isTerminal v then (P.term v).mass else (P.step v).mass := by
  rw [tsum_sum_type]
  by_cases h : P.isTerminal v
  · simp only [attemptD_inl, attemptD_inr, h, ↓reduceIte, tsum_zero, zero_add, Rand.mass]
  · simp only [attemptD_inl, attemptD_inr, h, Bool.false_eq_true, ↓reduceIte, Rand.mass]
    rw [tsum_option, tsum_option]
    simp only [↓reduceIte, reduceCtorEq, tsum_zero, add_zero]
    rw [add_comm]

end SAR
section Main
variable {ν β : Type} [DecidableEq β] (T : ExpTree ν β) (P : NodePrograms ν β) (U : ν → ℝ≥0∞) (root : ν)

/-- States an attempt can reach with positive probability. -/
def SARGood (v : ν) : Prop := Visitable T P root v ∧ 0 < U v

theorem sar_good_step (h : SARHyp T P U root) : ∀ v c, SARGood T P U root v → attemptD P v (.inl c) ≠ 0 →
    SARGood T P U root c ∧ T.rank c < T.rank v := by
  intro v c ⟨hv, hU⟩ hD
  rw [attemptD_inl] at hD
  by_cases ht : P.isTerminal v
  · simp [ht] at hD
  · have ht' : P.isTerminal v = false := by simpa using ht
    rw [if_neg ht, h.step_law v hv hU ht'] at hD
    by_cases hc : c ∈ T.children v
    · refine ⟨⟨Visitable.child hv ht' hc, ?_⟩, T.rank_lt v c hc⟩
      rcases eq_or_ne (U c) 0 with h0 | h0
      · simp [hc, h0] at hD
      · exact pos_iff_ne_zero.2 h0
    · simp [hc] at hD

/-- **Lemma SAR (B1).** Under the SAR hypotheses, one attempt outputs each object of the root's subtree with
probability exactly `1 / U root`, and nothing else. -/
theorem attempt_dist (h : SARHyp T P U root) (hroot : 0 < U root) (b : β) :
    (attempt P root).dist (some b) = if b ∈ T.leaves root then (U root)⁻¹ else 0 := by
  classical
  let V : ν → Option β → ℝ≥0∞ := fun v o => if o = some b ∧ b ∈ T.leaves v then (U v)⁻¹ else 0
  have hV : ∀ v, SARGood T P U root v → V v (some b) = Rand.stepOp (attemptD P) V v (some b) := by
    intro v ⟨hv, hU⟩
    unfold Rand.stepOp
    rw [tsum_sum_type]
    by_cases ht : P.isTerminal v
    · simp only [attemptD_inl, attemptD_inr, ht, ↓reduceIte, zero_mul, tsum_zero, zero_add, Sum.elim_inr]
      rw [tsum_eq_single (some b) (fun o ho => by simp [ho])]
      simp only [↓reduceIte, mul_one]
      rw [h.term_law v hv hU ht]
      simp [V]
    · have ht' : P.isTerminal v = false := by simpa using ht
      simp only [attemptD_inl, attemptD_inr, ht', Bool.false_eq_true, ↓reduceIte, Sum.elim_inl, Sum.elim_inr]
      have h2 : ∀ f : Option β → ℝ≥0∞, (∀ o, f o = 0) → ∑' o, f o = 0 := fun f hf => tsum_eq_zero_iff.2 hf
      rw [h2 _ (fun o => by cases o <;> simp), add_zero]
      simp only [h.step_law v hv hU ht']
      rw [tsum_eq_sum (s := T.children v) (fun c hc => by simp [hc])]
      have hterm : ∀ c ∈ T.children v, (if c ∈ T.children v then U c / U v else 0) * V c (some b) =
          if b ∈ T.leaves c then (U v)⁻¹ else 0 := by
        intro c hc
        simp only [hc, ↓reduceIte, V, true_and]
        split_ifs with hb
        · have hUc : 0 < U c := h.U_pos c (Visitable.child hv ht' hc) ⟨b, hb⟩
          have hUct : U c < ⊤ := h.U_lt_top c (Visitable.child hv ht' hc)
          rw [div_eq_mul_inv, mul_comm (U c), mul_assoc, ENNReal.mul_inv_cancel hUc.ne' hUct.ne, mul_one]
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul]
      simp only [V, true_and]
      by_cases hb : b ∈ T.leaves v
      · obtain ⟨c, hc, hbc⟩ := Finset.mem_biUnion.1 (h.step_cover v hv hU ht' hb)
        have : (T.children v).filter (fun c => b ∈ T.leaves c) = {c} := by
          ext c'
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hc', hbc'⟩
            by_contra hne
            exact Finset.disjoint_left.1 ((T.leaves_partition v ⟨c, hc⟩).1 c' hc' c hc hne) hbc' hbc
          · rintro rfl; exact ⟨hc, hbc⟩
        rw [this]; simp [hb]
      · have : (T.children v).filter (fun c => b ∈ T.leaves c) = ∅ := by
          refine Finset.filter_false_of_mem fun c hc hbc => hb ?_
          rw [(T.leaves_partition v ⟨c, hc⟩).2]
          exact Finset.mem_biUnion.2 ⟨c, hc, hbc⟩
        rw [this]; simp [hb]
  have key := Rand.iterLim_eq_of_ranked_on (attemptD P) (SARGood T P U root) T.rank (some b)
    (sar_good_step T P U root h) V hV root ⟨Visitable.root, hroot⟩
  rw [attempt_eq, Rand.dist_iter]
  exact key.trans (by simp [V])

theorem attempt_mass (h : SARHyp T P U root) (hroot : 0 < U root) : (attempt P root).mass = 1 := by
  rw [Rand.mass, attempt_eq]
  simp only [Rand.dist_iter]
  refine Rand.iterLim_mass_of_ranked_on (attemptD P) (SARGood T P U root) T.rank (sar_good_step T P U root h)
    (fun v ⟨hv, hU⟩ => ?_) root ⟨Visitable.root, hroot⟩
  rw [attemptD_mass]
  by_cases ht : P.isTerminal v
  · rw [if_pos ht]; exact h.term_mass v hv hU ht
  · rw [if_neg ht]; exact h.step_mass v hv hU (by simpa using ht)

/-- `1 − P(attempt fails) = #leaves / U root`. -/
theorem attempt_success (h : SARHyp T P U root) (hroot : 0 < U root) :
    1 - (attempt P root).dist none = ((T.leaves root).card : ℝ≥0∞) * (U root)⁻¹ := by
  classical
  have hm := attempt_mass T P U root h hroot
  rw [Rand.mass, tsum_option] at hm
  have hs : ∑' b, (attempt P root).dist (some b) = ((T.leaves root).card : ℝ≥0∞) * (U root)⁻¹ := by
    simp_rw [attempt_dist T P U root h hroot]
    rw [tsum_eq_sum (s := T.leaves root) (fun b hb => by simp [hb])]
    rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
  rw [hs] at hm
  exact ENNReal.sub_eq_of_eq_add (ne_top_of_le_ne_top ENNReal.one_ne_top (hm ▸ le_add_right le_rfl))
    (by rw [add_comm]; exact hm.symm)

/-- **Exactness of the sampler.** If the root's subtree is nonempty, the sampler outputs every object of it with the
same probability, and these probabilities sum to 1. -/
theorem sampler_uniform (h : SARHyp T P U root) (hne : (T.leaves root).Nonempty) :
    (∀ b₁ ∈ T.leaves root, ∀ b₂ ∈ T.leaves root, (sampler P root).dist b₁ = (sampler P root).dist b₂) ∧
      ∑ b ∈ T.leaves root, (sampler P root).dist b = 1 := by
  have hroot : 0 < U root := h.U_pos root Visitable.root hne
  have hrt : U root ≠ ⊤ := (h.U_lt_top root Visitable.root).ne
  have hN : ((T.leaves root).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hne).ne'
  have hval : ∀ b ∈ T.leaves root, (sampler P root).dist b = ((T.leaves root).card : ℝ≥0∞)⁻¹ := by
    intro b hb
    rw [sampler, Rand.dist_loop, attempt_dist T P U root h hroot, if_pos hb, attempt_success T P U root h hroot,
      ENNReal.mul_inv (Or.inl hN) (Or.inr (ENNReal.inv_ne_zero.2 hrt)), inv_inv, mul_comm _ (U root),
      ← mul_assoc, ENNReal.inv_mul_cancel hroot.ne' hrt, one_mul]
  refine ⟨fun b₁ h₁ b₂ h₂ => by rw [hval b₁ h₁, hval b₂ h₂], ?_⟩
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul,
    ENNReal.mul_inv_cancel hN (ENNReal.natCast_ne_top _)]

end Main

/-- `U`-weighted cost (size exponent `e`) of the subtree of `v`: `U v · cost(v)`, plus `Σ_c (weighted cost of c)` at
step nodes. By Lemma SAR, an attempt
reaches `w` with probability `U w / U root`, so the expected cost of one attempt is (this quantity at the root) /
`U root`. -/
noncomputable def weightedCost {ν β : Type} [DecidableEq β] (e : ℕ) (T : ExpTree ν β) (P : NodePrograms ν β)
    (U : ν → ℝ≥0∞) (v : ν) : ℝ≥0∞ :=
  if P.isTerminal v then U v * (P.term v).cost e
  else U v * (P.step v).cost e + ∑ c ∈ (T.children v).attach, weightedCost e T P U c
termination_by T.rank v
decreasing_by exact T.rank_lt v c.1 c.2

section Cost
variable {ν β : Type} [DecidableEq β] (T : ExpTree ν β) (P : NodePrograms ν β) (U : ν → ℝ≥0∞) (root : ν)

omit [DecidableEq β] in
theorem attemptBody_cost (e : ℕ) (v : ν) :
    (attemptBody P v).cost e = if P.isTerminal v then (P.term v).cost e else (P.step v).cost e := by
  unfold attemptBody
  split_ifs <;> simp [Rand.cost_bind, Rand.cost_pure]

/-- **Cost of the sampler (B5).** Expected attempts are `U root / #leaves`, so the expected cost is at most
(weighted cost at the root) / #leaves. -/
theorem sampler_cost (e : ℕ) (h : SARHyp T P U root) (hne : (T.leaves root).Nonempty) :
    (sampler P root).cost e ≤ weightedCost e T P U root / (T.leaves root).card := by
  classical
  have hroot : 0 < U root := h.U_pos root Visitable.root hne
  have hrt : U root ≠ ⊤ := (h.U_lt_top root Visitable.root).ne
  have hN : ((T.leaves root).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hne).ne'
  let Φ : ν → ℝ≥0∞ := fun v => if SARGood T P U root v then weightedCost e T P U v / U v else ⊤
  have hΦ : ∀ v, Rand.costOp (attemptD P) (fun v => (attemptBody P v).cost e) Φ v ≤ Φ v := by
    intro v
    by_cases hg : SARGood T P U root v
    · have hg' := hg
      obtain ⟨hv, hU⟩ := hg
      have hUt : U v ≠ ⊤ := (h.U_lt_top v hv).ne
      unfold Rand.costOp
      rw [tsum_sum_type]
      beta_reduce
      rw [attemptBody_cost]
      simp only [Φ, hg', ↓reduceIte]
      simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, tsum_zero, add_zero]
      by_cases ht : P.isTerminal v
      · simp only [ht, ↓reduceIte, attemptD_inl, zero_mul, tsum_zero, add_zero]
        rw [weightedCost, if_pos ht, mul_comm, ENNReal.mul_div_cancel_right hU.ne' hUt]
      · have ht' : P.isTerminal v = false := by simpa using ht
        simp only [ht', Bool.false_eq_true, ↓reduceIte, attemptD_inl]
        rw [weightedCost, if_neg ht, Finset.sum_attach (T.children v) (fun c => weightedCost e T P U c)]
        rw [tsum_eq_sum (s := T.children v) (fun c hc => by simp [h.step_law v hv hU ht', hc])]
        rw [ENNReal.add_div, mul_comm, ENNReal.mul_div_cancel_right hU.ne' hUt, div_eq_mul_inv, Finset.sum_mul]
        refine add_le_add le_rfl (Finset.sum_le_sum fun c hc => ?_)
        rw [h.step_law v hv hU ht', if_pos hc]
        rcases eq_or_ne (U c) 0 with h0 | h0
        · simp [h0]
        · have hgc : SARGood T P U root c := ⟨Visitable.child hv ht' hc, pos_iff_ne_zero.2 h0⟩
          have hct : U c ≠ ⊤ := (h.U_lt_top c hgc.1).ne
          simp only [hgc, ↓reduceIte]
          rw [div_eq_mul_inv, div_eq_mul_inv,
            show U c * (U v)⁻¹ * (weightedCost e T P U c * (U c)⁻¹) =
              weightedCost e T P U c * (U v)⁻¹ * (U c * (U c)⁻¹) by ring,
            ENNReal.mul_inv_cancel h0 hct, mul_one]
    · simp [Φ, hg]
  have hc := Rand.iterCost_le_of_super (attemptD P) (fun v => (attemptBody P v).cost e) Φ hΦ root
  have hca : (attempt P root).cost e ≤ weightedCost e T P U root / U root := by
    rw [attempt_eq, Rand.cost_iter]
    refine hc.trans (le_of_eq ?_)
    simp [Φ, SARGood, Visitable.root, hroot]
  rw [sampler, Rand.cost_loop, attempt_success T P U root h hroot,
    ENNReal.mul_inv (Or.inl hN) (Or.inr (ENNReal.inv_ne_zero.2 hrt)), inv_inv]
  calc (attempt P root).cost e * (((T.leaves root).card : ℝ≥0∞)⁻¹ * U root)
      ≤ weightedCost e T P U root / U root * (((T.leaves root).card : ℝ≥0∞)⁻¹ * U root) := by gcongr
    _ = weightedCost e T P U root / (T.leaves root).card := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm ((T.leaves root).card : ℝ≥0∞)⁻¹, ← mul_assoc, mul_assoc _ _ (U root),
        ENNReal.inv_mul_cancel hroot.ne' hrt, mul_one]

end Cost

end RegularSampling
