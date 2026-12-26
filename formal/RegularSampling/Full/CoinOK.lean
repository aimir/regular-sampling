/-
  The coin biases' programs at a node: the facts the blocks' hypotheses rest on.

  At a coin (`CoinAt`): the neighbourhood is one of the exposed vertex's neighbourhoods, the child is visitable, and
  the `F_p` program's input hypotheses hold at every visitable formula node (`nodeI_inp`), for the parent and for a
  formula child.
-/
import RegularSampling.Full.CoinHL
import RegularSampling.Full.CoinFB
import RegularSampling.Machine.RM.FpPoly

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp Num

noncomputable section

variable (Θ : FullParams)

/-! ### The coin's neighbourhood and child -/

/-- The neighbourhood of a coin is a neighbourhood of the exposed vertex. -/
theorem CoinAt.mem_nbhds (hex : Θ.ExactAll) {n d : ℕ} {v : RegNode n} {h : v.residual.Nonempty}
    {S : Finset (Fin n)} (hc : CoinAt Θ n d v h S) : S ∈ v.nbhds d (RegNode.exposed (Θ.rule d) v h) := by
  classical
  have hv := Θ.visitable_consistent d hc.hvis
  obtain ⟨hiff, -⟩ := Θ.formula_conds d v hc.hform (hex n d hc.h2 hc.hne v hc.hvis)
  have hU' : 0 < Θ.Ureal d v := by
    have := hc.hU; unfold FullParams.U at this; exact ENNReal.ofReal_pos.1 this
  have hcard : 0 < (v.completions d).card := hiff.2 hU'
  set u := RegNode.exposed (Θ.rule d) v h with hu
  have hcover := (RegNode.completions_partition d (Θ.rule d) v h).2
  have hch : RegNode.children d (Θ.rule d) v = (v.nbhds d u).image (v.expose u) := by
    unfold RegNode.children; rw [dif_pos h]
  have hnb : (v.nbhds d u).Nonempty := by
    obtain ⟨G, hG⟩ := Finset.card_pos.1 hcard
    rw [hcover, hch] at hG
    obtain ⟨c, hc', -⟩ := Finset.mem_biUnion.1 hG
    obtain ⟨S, hS, -⟩ := Finset.mem_image.1 hc'
    exact ⟨S, hS⟩
  have hk : v.resDeg d u ≤ (v.cands d u).card := Finset.powersetCard_nonempty.1 hnb
  by_contra hS'
  apply hc.hS
  rw [proposal_dist d v u hk, NodeCost.qp_eq_zero d v hS', ENNReal.ofReal_zero]

/-- The coin's child is visitable. -/
theorem CoinAt.child_vis (hex : Θ.ExactAll) {n d : ℕ} {v : RegNode n} {h : v.residual.Nonempty}
    {S : Finset (Fin n)} (hc : CoinAt Θ n d v h S) :
    Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) (cChild Θ d v h S) :=
  Visitable.child hc.hvis (by simp [programs, hc.hform]) (Θ.expose_mem_children d v h S (hc.mem_nbhds Θ hex))

/-! ### The `F_p` program's inputs at a formula node -/

/-- **The `F_p` program's input hypotheses** at a visitable formula node. -/
theorem nodeI_inp (hΘ : Θ.Supported) {n d : ℕ} (h2 : 2 * d ≤ n - 1) (hne : (regAdj n d).Nonempty) {w : RegNode n}
    (hvis : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) w) (hform : (Θ.nodeType d w).isFormula = true)
    {c₀ c₁ p₀ : ℕ} (hc₀ : Θ.formC + 2 ≤ c₀)
    (hK : ∀ m, 7 ≤ m → 2 * Kall Θ.formC m 64 62 ≤ 2 ^ (c₁ + p₀ * Nat.size m)) {u : ℕ} (hu : u < n) (p : ℕ) :
    (nodeI c₀ c₁ p₀ d w u p).Inp Θ.formC := by
  obtain ⟨-, -, ht⟩ := formula_node_facts Θ hΘ h2 hne hvis hform
  have hm7 := Θ.formula_m7 hΘ hform
  set I := nodeI c₀ c₁ p₀ d w u p with hI
  have hIm : I.m = w.m := mOf_enc w
  have ht' : IM.Tame Θ.formC I.yF := tame_cast (mOf_enc w) (fun q => yOf_enc w d q) ht
  have hm7' : 7 ≤ I.m := hIm ▸ hm7
  have hL : 2 * Kall Θ.formC I.m I.ℓ₀ I.r₀ ≤ 2 ^ I.Lf := by
    refine (hK I.m hm7').trans (pow_le_pow_right₀ (by norm_num) ?_)
    have := HL.size_le_self I.m
    show c₁ + p₀ * Nat.size I.m ≤ p₀ * I.m + c₁ + I.m + 6
    have := Nat.mul_le_mul_left p₀ this
    omega
  exact ⟨by show 1 ≤ n; omega, by show d ≤ n; omega, encE_lt w.E, encA_lt w.A, hu, hm7', ht', hc₀,
    by show Even 64; decide, by show 3 ≤ 64; norm_num, by show 1 ≤ 62; norm_num, hL⟩


/-! ### The `q` block -/

section QBlock

variable {I : HL.FpIn} {C : ℝ} (H : I.Inp C)
include H

theorem Ew_pos : 1 ≤ I.Ew := I.bW_pos.trans H.bW_le

/-- The `q` block's fold bound. -/
def qK (I : HL.FpIn) : ℕ := I.n + 1

/-- The `q` block's value exponent. -/
def qμ (I : HL.FpIn) : ℕ := I.n * Nat.size I.Ew + Nat.size I.Ew + I.n + 5

omit H in
theorem qBit_le (rv : ℕ → ℕ) (S c : ℕ) : HL.qBit rv S c ≤ 1 := by
  unfold HL.qBit; have := Nat.mod_lt (S / 2 ^ rv c) (show 0 < 2 by norm_num); omega

omit H in
theorem qKv_le (cl : List ℕ) (rv : ℕ → ℕ) (S : ℕ) : HL.qKv cl rv S ≤ cl.length := by
  unfold HL.qKv
  have h := List.sum_le_card_nsmul (cl.map (HL.qBit rv S)) 1 (fun x hx => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx; exact qBit_le rv S c)
  simpa using h

theorem clL_len : (HL.clL I.n I.d I.E I.A I.u).length ≤ I.n := (HL.clL_length_le _ _ _ _ _).trans H.hmn

theorem w_le_Ew {c : ℕ} (hc : c ∈ HL.clL I.n I.d I.E I.A I.u) : I.w c ≤ I.Ew := H.w_le c (HL.mem_clL_lt hc)

theorem qPv_le (S : ℕ) : HL.qPv (HL.clL I.n I.d I.E I.A I.u) (HL.resR I.E I.n) I.w S ≤ I.Ew ^ I.n := by
  unfold HL.qPv
  have hE1 := Ew_pos H
  refine (List.prod_le_pow_card _ I.Ew fun x hx => ?_).trans ?_
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    split_ifs
    · exact w_le_Ew H hc
    · exact hE1
  · rw [List.length_map]; exact Nat.pow_le_pow_right hE1 (clL_len H)

omit H in
theorem Ew_pow_lt (k : ℕ) : I.Ew ^ k < 2 ^ (k * Nat.size I.Ew + 1) := by
  calc I.Ew ^ k ≤ (2 ^ Nat.size I.Ew) ^ k := Nat.pow_le_pow_left (Nat.lt_size_self _).le _
    _ = 2 ^ (k * Nat.size I.Ew) := by rw [← pow_mul, mul_comm]
    _ < _ := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem qBv_le : HL.qBv (HL.clL I.n I.d I.E I.A I.u) I.w ≤ 2 ^ (I.n * Nat.size I.Ew + 1) := by
  unfold HL.qBv
  have hp : ((HL.clL I.n I.d I.E I.A I.u).map fun c => 1 + I.w c).prod ≤ 2 ^ (I.n * Nat.size I.Ew) := by
    refine (List.prod_le_pow_card _ (2 ^ Nat.size I.Ew) fun x hx => ?_).trans ?_
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      have := (w_le_Ew H hc).trans_lt (Nat.lt_size_self I.Ew); omega
    · rw [List.length_map, ← pow_mul, mul_comm]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (clL_len H))
  have h1 : 1 ≤ 2 ^ (I.n * Nat.size I.Ew) := Nat.one_le_two_pow
  rw [pow_succ]; omega

theorem qEv_le (S : ℕ) : HL.qEv (HL.clL I.n I.d I.E I.A I.u) (HL.resR I.E I.n) I.w S < 2 ^ (I.n * Nat.size I.Ew + 1) := by
  unfold HL.qEv
  have hB : 0 < HL.qBv (HL.clL I.n I.d I.E I.A I.u) I.w := by unfold HL.qBv; omega
  exact (Nat.mod_lt _ hB).trans_le (qBv_le H)

theorem qCv_le (S : ℕ) : HL.qCv (HL.clL I.n I.d I.E I.A I.u) (HL.resR I.E I.n) S ≤ 2 ^ I.n := by
  rw [HL.qCv_eq _ _ _ (qKv_le _ _ _)]
  exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (clL_len H))

/-- **The `q` block's size hypotheses** at a node. -/
theorem qB_node {S L : ℕ} (hS : S < 2 ^ I.n) (hL : I.n < L) :
    HL.QB (HL.clL I.n I.d I.E I.A I.u) (HL.resR I.E I.n) I.w S (qK I) (qμ I) L := by
  have hlen := clL_len H
  have hm := H.hmn
  have h2 : ∀ k, k ≤ I.n + 5 → k ≤ 2 ^ qμ I := fun k hk =>
    hk.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by unfold qμ; omega)))
  have hEw : I.Ew ≤ 2 ^ qμ I :=
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by norm_num) (by unfold qμ; omega))
  refine ⟨by unfold qμ; omega, h2 _ (by unfold qK; omega), by unfold qK; omega, by omega,
    fun c hc => by have := HL.mem_clL_lt hc; have : HL.mOf I.E I.n ≤ I.n := H.hmn; omega,
    fun c hc => h2 _ (by have := HL.mem_clL_lt hc; have : HL.mOf I.E I.n ≤ I.n := H.hmn; omega),
    fun c hc => by unfold qK; have := HL.resR_lt (HL.mem_clL_lt hc); omega,
    fun c hc => (w_le_Ew H hc).trans hEw,
    hS.le.trans (Nat.pow_le_pow_right (by norm_num) (by unfold qμ; omega)),
    (show 20 ≤ 2 ^ 5 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by unfold qμ; omega)),
    (qKv_le _ _ _).trans le_rfl, ?_, ?_, ?_⟩
  · refine (qPv_le H S).trans ((Ew_pow_lt I.n).le.trans (Nat.pow_le_pow_right (by norm_num) ?_))
    unfold qμ; omega
  · exact (qEv_le H S).le.trans (Nat.pow_le_pow_right (by norm_num) (by unfold qμ; omega))
  · exact (qCv_le H S).trans (Nat.pow_le_pow_right (by norm_num) (by unfold qμ; omega))

end QBlock

end

end FullParams

end RegularSampling
