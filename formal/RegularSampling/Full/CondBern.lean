/-
  The conditional-Bernoulli law `q_β` and the product law of an exposed row (full_proof.md II.6, IV.2 (ii)), and the
  comparison `q_β(E) ≤ 2 (4√y_u + 1) P_prod(E)` used by RD:
  * at a node whose residual sequence solves the β-model equations, the product law has mean `y_u` (`mean_pEdge`);
  * `P_prod(row = S) = Z e^{y_u β_u} Π_{j∈S} e^{β_j}` for `|S| = y_u`, so `q_β = P_prod( · | |row| = y_u)`;
  * `P_prod(|row| = y_u) ≥ (3/4)/(4√V + 1)` with `V ≤ y_u` (`IM.pb_mode`, Darroch's mode theorem plus Chebyshev).
-/
import RegularSampling.Analysis.Tame
import RegularSampling.Full.Algorithm

namespace RegularSampling

namespace FullParams

open Finset

variable {n : ℕ} (d : ℕ) (v : RegNode n)

/-- The conditional-Bernoulli law `q_β(S) = Π_{j∈S} e^{β*_j} / e_{y_u}(e^{β*})` of `u`'s row at `v`. -/
noncomputable def qBeta (u : Fin n) (S : Finset (Fin n)) : ℝ :=
  (∏ j ∈ S, weight d v j) / (((v.cands d u).sort (· ≤ ·)).map (weight d v) : Multiset ℝ).esymm (v.resDeg d u)

/-- The edge probabilities `p_uj = λ(β*_u + β*_j)` of the product law at `v`. -/
noncomputable def pEdge (u j : Fin n) : ℝ := IM.logistic (betaAt d v u + betaAt d v j)

/-- The product law of `u`'s row at `v`: independent `Bernoulli(p_uj)` over the candidates `j`, evaluated on a set
`E` of rows. -/
noncomputable def prodLaw (u : Fin n) (E : Finset (Finset (Fin n))) : ℝ :=
  ∑ S ∈ E, ∏ j ∈ v.cands d u, if j ∈ S then pEdge d v u j else 1 - pEdge d v u j

namespace CBAux

variable {d v}

theorem logistic_pos (x : ℝ) : 0 < IM.logistic x := by unfold IM.logistic; positivity

theorem logistic_lt_one (x : ℝ) : IM.logistic x < 1 := by
  unfold IM.logistic; rw [div_lt_one (by positivity)]; linarith

theorem logistic_odds (x : ℝ) : IM.logistic x / (1 - IM.logistic x) = Real.exp x := by
  unfold IM.logistic
  have h : (1 + Real.exp x) ≠ 0 := by positivity
  have h2 : 1 - Real.exp x / (1 + Real.exp x) = 1 / (1 + Real.exp x) := by field_simp; ring
  rw [h2]
  field_simp

/-! ### The β-model equations at a node -/

theorem betaAt_iso (i : Fin v.m) :
    betaAt d v ((v.residual.orderIsoOfFin (k := v.m) rfl) i) = IM.betaStar (resSeq d v) i := by
  unfold betaAt
  rw [dif_pos (coe_mem _)]
  exact congrArg _ ((v.residual.orderIsoOfFin (k := v.m) rfl).symm_apply_apply i)

theorem resSeq_iso (i : Fin v.m) : resSeq d v i = v.resDeg d ((v.residual.orderIsoOfFin (k := v.m) rfl) i) := rfl

theorem sum_residual (f : Fin n → ℝ) :
    ∑ j ∈ v.residual, f j = ∑ i : Fin v.m, f ((v.residual.orderIsoOfFin (k := v.m) rfl) i) := by
  rw [← sum_coe_sort v.residual]
  exact (Fintype.sum_equiv (v.residual.orderIsoOfFin (k := v.m) rfl).toEquiv _ _ fun i => rfl).symm

/-- At a node whose residual sequence solves the β-model equations, `Σ_{j ∈ R ∖ u} p_uj = y_u`. -/
theorem mean_pEdge (hsol : ∀ j, IM.delta (IM.completeHost v.m) (resSeq d v) (IM.betaStar (resSeq d v)) j = 0)
    {u : Fin n} (hu : u ∈ v.residual) : ∑ j ∈ v.residual.erase u, pEdge d v u j = v.resDeg d u := by
  obtain ⟨i, hi⟩ : ∃ i : Fin v.m, ((v.residual.orderIsoOfFin (k := v.m) rfl) i : Fin n) = u :=
    ⟨(v.residual.orderIsoOfFin (k := v.m) rfl).symm ⟨u, hu⟩, by simp⟩
  have h : IM.degMap (IM.betaStar (resSeq d v)) i = resSeq d v i := by
    have := (IM.MVAux.delta_complete' (resSeq d v) (IM.betaStar (resSeq d v)) i).symm.trans (hsol i)
    linarith
  have hres : (resSeq d v i : ℝ) = v.resDeg d u := by rw [resSeq_iso, hi]
  have hs := sum_residual (v := v) (fun j => pEdge d v u j)
  rw [← add_sum_erase _ _ hu, ← add_sum_erase _ _ (mem_univ i), hi] at hs
  have hterm : ∀ k, pEdge d v u ((v.residual.orderIsoOfFin (k := v.m) rfl) k) =
      IM.logistic (IM.betaStar (resSeq d v) i + IM.betaStar (resSeq d v) k) := by
    intro k; unfold pEdge; rw [← hi, betaAt_iso, betaAt_iso]
  rw [sum_congr rfl fun k _ => hterm k] at hs
  unfold IM.degMap at h
  linarith

/-- Under the β-model equations (`m ≥ 2`), every residual degree is positive, so the candidates of `u` are all other
residual vertices. -/
theorem cands_eq (hm : 2 ≤ v.m)
    (hsol : ∀ j, IM.delta (IM.completeHost v.m) (resSeq d v) (IM.betaStar (resSeq d v)) j = 0) (u : Fin n) :
    v.cands d u = v.residual.erase u := by
  unfold RegNode.cands
  refine filter_true_of_mem fun j hj => ?_
  have hjr := (mem_erase.1 hj).2
  obtain ⟨i, hi⟩ : ∃ i : Fin v.m, ((v.residual.orderIsoOfFin (k := v.m) rfl) i : Fin n) = j :=
    ⟨(v.residual.orderIsoOfFin (k := v.m) rfl).symm ⟨j, hjr⟩, by simp⟩
  have h : IM.degMap (IM.betaStar (resSeq d v)) i = resSeq d v i := by
    have := (IM.MVAux.delta_complete' (resSeq d v) (IM.betaStar (resSeq d v)) i).symm.trans (hsol i)
    linarith
  have hpos : 0 < IM.degMap (IM.betaStar (resSeq d v)) i := by
    unfold IM.degMap
    refine sum_pos (fun k _ => logistic_pos _) ?_
    have : 1 < (univ : Finset (Fin v.m)).card := by rw [card_univ, Fintype.card_fin]; omega
    obtain ⟨a, -, b, -, hab⟩ := one_lt_card.1 this
    by_cases hai : a = i
    · exact ⟨b, mem_erase.2 ⟨fun h => hab (hai.trans h.symm), mem_univ _⟩⟩
    · exact ⟨a, mem_erase.2 ⟨hai, mem_univ _⟩⟩
  rw [h, resSeq_iso, hi] at hpos
  exact_mod_cast hpos

/-! ### `q_β` versus the product law -/

theorem prod_ite_eq {C S : Finset (Fin n)} (hS : S ⊆ C) (p : Fin n → ℝ) (hp : ∀ j ∈ C, p j < 1) :
    ∏ j ∈ C, (if j ∈ S then p j else 1 - p j) = (∏ j ∈ C, (1 - p j)) * ∏ j ∈ S, (p j / (1 - p j)) := by
  have h1 : ∏ j ∈ S, (p j / (1 - p j)) = ∏ j ∈ C, (if j ∈ S then p j / (1 - p j) else 1) := by
    rw [prod_ite_mem, inter_eq_right.2 hS]
  rw [h1, ← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  have hj1 : (1 - p j) ≠ 0 := (sub_pos.2 (hp j hj)).ne'
  split_ifs
  · field_simp
  · ring

/-- Darroch + Chebyshev on a finite set of candidates: if `Σ_{j∈C} p_j = y`, then the product law gives `|row| = y`
probability at least `(3/4)/(4√y + 1)`. -/
theorem pb_transport (C : Finset (Fin n)) (p : Fin n → ℝ) (hp : ∀ j ∈ C, 0 ≤ p j ∧ p j ≤ 1) (y : ℕ)
    (hμ : ∑ j ∈ C, p j = y) :
    (3 / 4) / (4 * Real.sqrt y + 1) ≤ ∑ T ∈ C.powersetCard y, ∏ j ∈ C, (if j ∈ T then p j else 1 - p j) := by
  set emb := (C.orderEmbOfFin rfl).toEmbedding with hemb
  set p' : Fin C.card → ℝ := fun i => p (emb i) with hp'def
  have hC : univ.map emb = C := map_orderEmbOfFin_univ C rfl
  have hmem : ∀ i, emb i ∈ C := fun i => C.orderEmbOfFin_mem rfl i
  have hp' : ∀ i, 0 ≤ p' i ∧ p' i ≤ 1 := fun i => hp _ (hmem i)
  have hμ' : ∑ i, p' i = y := by
    rw [← hμ]
    conv_rhs => rw [← hC]
    rw [sum_map]
  have hmode := IM.pb_mode p' hp' y hμ'
  have hV : Real.sqrt (∑ i, p' i * (1 - p' i)) ≤ Real.sqrt y := by
    refine Real.sqrt_le_sqrt ?_
    rw [← hμ']
    exact sum_le_sum fun i _ => by nlinarith [hp' i]
  have heq : IM.pbProb p' y = ∑ T ∈ C.powersetCard y, ∏ j ∈ C, (if j ∈ T then p j else 1 - p j) := by
    unfold IM.pbProb
    have hf : (univ : Finset (Finset (Fin C.card))).filter (fun S => S.card = y) = univ.powersetCard y := by
      ext S; simp
    rw [hf]
    conv_rhs => rw [← hC, powersetCard_map, sum_map]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_map]
    simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_map' emb]
    rw [prod_ite]
    congr 1
    · congr 1; ext i; simp
    · congr 1; ext i; simp
  have h1 : (3 / 4) / (4 * Real.sqrt (∑ i, p' i * (1 - p' i)) + 1) ≥ (3 / 4) / (4 * Real.sqrt y + 1) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith
  rw [← heq]
  linarith

/-- **`q_β` is dominated by the product law** (IV.2 (ii)): if the product law has mean `y_u`, then
`q_β(E) ≤ 2 (4√y_u + 1) P_prod(E)` for every set `E` of candidate rows. -/
theorem qBeta_le {u : Fin n} (hmean : ∑ j ∈ v.cands d u, pEdge d v u j = v.resDeg d u)
    (E : Finset (Finset (Fin n))) (hE : E ⊆ v.nbhds d u) :
    ∑ S ∈ E, qBeta d v u S ≤ 2 * (4 * Real.sqrt (v.resDeg d u) + 1) * prodLaw d v u E := by
  set C := v.cands d u with hCdef
  set y := v.resDeg d u with hydef
  set p := pEdge d v u with hpdef
  set w := weight d v with hwdef
  set a := Real.exp (betaAt d v u) with hadef
  set Z := ∏ j ∈ C, (1 - p j) with hZdef
  have hp1 : ∀ j, p j < 1 := fun j => logistic_lt_one _
  have hp0 : ∀ j, 0 < p j := fun j => logistic_pos _
  have hZ : 0 < Z := prod_pos fun j _ => sub_pos.2 (hp1 j)
  have hodds : ∀ j, p j / (1 - p j) = a * w j := fun j => by
    simp only [hpdef, pEdge, hadef, hwdef, weight]; rw [logistic_odds, Real.exp_add]
  have hrow : ∀ S ⊆ C, S.card = y → ∏ j ∈ C, (if j ∈ S then p j else 1 - p j) = Z * a ^ y * ∏ j ∈ S, w j := by
    intro S hS hcard
    rw [prod_ite_eq hS p (fun j _ => hp1 j), prod_congr rfl fun j _ => hodds j, prod_mul_distrib, prod_const,
      hcard]
    ring
  have hesymm : ((C.sort (· ≤ ·)).map w : Multiset ℝ).esymm y = ∑ T ∈ C.powersetCard y, ∏ j ∈ T, w j := by
    rw [← Multiset.map_coe, Finset.sort_eq, Finset.esymm_map_val]
  have hPlow := pb_transport C p (fun j _ => ⟨(hp0 j).le, (hp1 j).le⟩) y hmean
  have hP : ∑ T ∈ C.powersetCard y, ∏ j ∈ C, (if j ∈ T then p j else 1 - p j) =
      Z * a ^ y * ∑ T ∈ C.powersetCard y, ∏ j ∈ T, w j := by
    rw [mul_sum]
    exact sum_congr rfl fun T hT => hrow T (mem_powersetCard.1 hT).1 (mem_powersetCard.1 hT).2
  have hprod : prodLaw d v u E = Z * a ^ y * ∑ S ∈ E, ∏ j ∈ S, w j := by
    unfold prodLaw
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    have := mem_powersetCard.1 (hE hS)
    exact hrow S this.1 this.2
  have hq : ∑ S ∈ E, qBeta d v u S = (∑ S ∈ E, ∏ j ∈ S, w j) / ∑ T ∈ C.powersetCard y, ∏ j ∈ T, w j := by
    unfold qBeta
    rw [sum_div]
    refine sum_congr rfl fun S _ => ?_
    rw [← hesymm]
  set X := ∑ T ∈ C.powersetCard y, ∏ j ∈ T, w j
  set W := ∑ S ∈ E, ∏ j ∈ S, w j
  have hK : 0 < Z * a ^ y := by positivity
  have hW : 0 ≤ W := sum_nonneg fun S _ => prod_nonneg fun j _ => (Real.exp_pos _).le
  have hc : 0 < (3 / 4) / (4 * Real.sqrt y + 1) := by positivity
  rw [hP] at hPlow
  have hX : 0 < X := by
    by_contra h
    push_neg at h
    have : Z * a ^ y * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK.le h
    linarith
  rw [hq, hprod, div_le_iff₀ hX]
  have hs : 0 ≤ Real.sqrt y := Real.sqrt_nonneg _
  have h4 : 3 / 4 ≤ (4 * Real.sqrt y + 1) * (Z * a ^ y * X) := by
    rw [div_le_iff₀ (by positivity)] at hPlow; linarith
  have h5 : W * (3 / 4) ≤ W * ((4 * Real.sqrt y + 1) * (Z * a ^ y * X)) := mul_le_mul_of_nonneg_left h4 hW
  nlinarith

end CBAux

end FullParams

end RegularSampling
